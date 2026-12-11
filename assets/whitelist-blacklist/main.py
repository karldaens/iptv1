#!/usr/bin/env python3
# -*- coding: utf-8 -*-

"""
直播源检测工具（两级检测：HEAD 粗筛 + 分片深查）
功能：检测远程直播源是否真正可播
两级检测：
- 一级 HEAD：快速筛掉不通的地址（10 秒超时，与 GET 同超时，避免慢源被误判），只做粗筛
- 二级 GET：对 HEAD 通过的地址拉列表验 #EXTM3U，再取分片验真视频字节
  （TS/FLV/MP4 头 + >10KB），跟随跳转，分片按跳转后地址解析
结果三态：
- ok：可播，进白名单
- dead：已证实不可播（空内容、HTTP 错误、分片 404/空/内网/嵌套列表、非视频），进黑名单
- unknown：待定（超时、连不上、地域限制），不进黑名单也不进白名单，记入 pending.txt
特点：
- 已在blacklist_auto中的链接直接判定失败，不检测
- 白名单失败不再记 0.00ms：死的进待定（不进黑名单），待定的进 pending
- 新的失败链接追加到blacklist_auto
- 支持手动输入多个URL，空格/换行/逗号分隔
- 黑名单写入模式：BLACKLIST_MERGE = True 合并 / False 复写
"""

import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
import time
from datetime import datetime, timedelta, timezone
import os
from urllib.parse import urlparse, quote, unquote, urljoin
import socket
import ssl
import re
import gzip
from typing import List, Tuple, Set, Dict
import logging
import sys

# 获取文件路径
def get_file_paths():
    current_dir = os.path.dirname(os.path.abspath(__file__))
    parent_dir = os.path.dirname(current_dir)
    return {
        "urls": os.path.join(parent_dir, 'urls.txt'),
        "blacklist_auto": os.path.join(current_dir, 'blacklist_auto.txt'),
        "whitelist_manual": os.path.join(current_dir, 'whitelist_manual.txt'),
        "whitelist_auto": os.path.join(current_dir, 'whitelist_auto.txt'),
        "whitelist_respotime": os.path.join(current_dir, 'whitelist_respotime.txt'),
        "pending": os.path.join(current_dir, 'pending.txt'),
        "log": os.path.join(current_dir, 'log.txt')
    }

FILE_PATHS = get_file_paths()

# 日志配置
logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s - %(message)s',
    handlers=[
        logging.FileHandler(FILE_PATHS["log"], mode='w', encoding='utf-8'),
        logging.StreamHandler()
    ]
)
logger = logging.getLogger(__name__)

class Config:
    USER_AGENT = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"
    USER_AGENT_URL = "okhttp/3.14.9"

    TIMEOUT_FETCH = 5
    TIMEOUT_CHECK = 2.5
    TIMEOUT_CONNECT = 1.5
    TIMEOUT_READ = 1.5
    # 二级 GET（拉列表 / 取分片）超时，与全量扫描一致
    TIMEOUT_GET = 10
    # 拉列表最多读 1MB；取分片最多读 64KB（验 >10KB + 视频头足够）
    MAX_PLAYLIST_READ = 1048576
    MAX_SEGMENT_READ = 65536
    # 分片是真视频的最小字节数，与全量扫描一致
    MIN_VIDEO_BYTES = 10 * 1024

    # 并发线程数：30 跑 6 小时超时未完成，提到 100 兼顾速度和准确
    # （300 虽然更快，但同站并发过高可能触发限流、把活地址误判进黑名单）
    MAX_WORKERS = 100

    # 黑名单写入模式（bool）：
    #   True  = 合并（保留旧黑名单 + 追加新失败）
    #   False = 复写（只保留本次检测失败的链接）
    BLACKLIST_MERGE = False


# ---- 视频字节判定（与全量扫描 scan.py 同一套规则）----
def is_ts(b):
    return len(b) > 0 and b[0:1] == b"\x47"


def is_flv(b):
    return b[:3] == b"FLV"


def is_mp4(b):
    return len(b) >= 8 and b[4:8] == b"ftyp"


def is_playlist_bytes(b):
    return b[:7] == b"#EXTM3U"


def is_private_host(host):
    """分片指向内网地址时判死（与扫描一致，只看字面 IP，不做 DNS 解析）。"""
    if not host:
        return False
    h = host.lower()
    if h.startswith("10.") or h.startswith("192.168.") or h.startswith("127."):
        return True
    m = re.match(r"172\.(\d+)\.", h)
    if m and 16 <= int(m.group(1)) <= 31:
        return True
    return False


def segment_lines(text, base_url):
    """从列表文本取分片地址（非 # 行），相对地址按跳转后最终 URL 补全。"""
    out = []
    for ln in text.splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        out.append(urljoin(base_url, s))
    return out


class StreamChecker:
    def __init__(self, manual_urls=None):
        self.start_time = datetime.now()
        self.ipv6_available = self._check_ipv6()
        self.blacklist_urls = self._load_blacklist()
        self.whitelist_urls = set()
        self.whitelist_lines = []
        self.new_failed_urls = set()
        self.manual_urls = manual_urls or []

    def _check_ipv6(self):
        try:
            sock = socket.socket(socket.AF_INET6, socket.SOCK_STREAM)
            sock.settimeout(1)
            result = sock.connect_ex(('2001:4860:4860::8888', 53))
            sock.close()
            return result == 0
        except:
            return False

    def _load_blacklist(self) -> Set[str]:
        # 复写模式：不加载旧黑名单
        if not Config.BLACKLIST_MERGE:
            logger.info("复写模式：跳过加载旧黑名单")
            return set()

        blacklist = set()
        try:
            if os.path.exists(FILE_PATHS["blacklist_auto"]):
                with open(FILE_PATHS["blacklist_auto"], 'r', encoding='utf-8') as f:
                    for line in f:
                        line = line.strip()
                        if not line or line.startswith('更新时间') or line.startswith('blacklist'):
                            continue
                        if ',' in line:
                            parts = line.split(',')
                            url = parts[-1].strip()
                        else:
                            url = line
                        if '://' in url:
                            blacklist.add(url)
                logger.info(f"加载黑名单: {len(blacklist)} 个链接")
        except Exception as e:
            logger.error(f"加载黑名单失败: {e}")
        return blacklist

    def _save_blacklist(self):
        # 复写模式：无论本次是否有新失败，都重写黑名单文件
        if not Config.BLACKLIST_MERGE:
            self._write_blacklist_file(self.new_failed_urls)
            logger.info(f"黑名单已复写: {len(self.new_failed_urls)} 个")
            return

        # 合并模式：没有新失败就不动文件
        if not self.new_failed_urls:
            return

        try:
            existing_lines = []
            has_header = False
            if os.path.exists(FILE_PATHS["blacklist_auto"]):
                with open(FILE_PATHS["blacklist_auto"], 'r', encoding='utf-8') as f:
                    existing_lines = [line.rstrip('\n') for line in f]
                    for line in existing_lines[:3]:
                        if line.startswith('更新时间') or line.startswith('blacklist'):
                            has_header = True

            all_content = []
            if not has_header:
                bj_time = datetime.now(timezone.utc) + timedelta(hours=8)
                version = f"{bj_time.strftime('%Y%m%d %H:%M')},url"
                all_content.extend(["更新时间,#genre#", version, "", "blacklist,#genre#"])

            existing_urls = set()
            for line in existing_lines:
                if line and not line.startswith('更新时间') and not line.startswith('blacklist') and line.strip():
                    url = line.split(',')[-1].strip() if ',' in line else line.strip()
                    if url and '://' in url and url not in existing_urls:
                        existing_urls.add(url)
                        all_content.append(line)

            for url in self.new_failed_urls:
                if url not in existing_urls:
                    existing_urls.add(url)
                    all_content.append(url)

            os.makedirs(os.path.dirname(FILE_PATHS["blacklist_auto"]), exist_ok=True)
            with open(FILE_PATHS["blacklist_auto"], 'w', encoding='utf-8') as f:
                f.write('\n'.join(all_content))

            logger.info(f"黑名单已更新: 新增 {len(self.new_failed_urls)} 个")
        except Exception as e:
            logger.error(f"保存黑名单失败: {e}")

    def _write_blacklist_file(self, urls: Set[str]):
        """按标准格式重写黑名单文件（复写模式使用）"""
        bj_time = datetime.now(timezone.utc) + timedelta(hours=8)
        version = f"{bj_time.strftime('%Y%m%d %H:%M')},url"
        all_content = ["更新时间,#genre#", version, "", "blacklist,#genre#"]
        all_content.extend(sorted(urls))
        os.makedirs(os.path.dirname(FILE_PATHS["blacklist_auto"]), exist_ok=True)
        with open(FILE_PATHS["blacklist_auto"], 'w', encoding='utf-8') as f:
            f.write('\n'.join(all_content))

    def read_file(self, file_path):
        try:
            with open(file_path, 'r', encoding='utf-8') as f:
                return [line.strip() for line in f if line.strip()]
        except:
            return []

    def create_ssl_context(self):
        context = ssl.create_default_context()
        context.check_hostname = False
        context.verify_mode = ssl.CERT_NONE
        return context

    @staticmethod
    def _classify_exc(e):
        """把无响应的异常分成 timeout / dns / conn_refused / ssl / other。
        URLError 会把底层异常包在 .reason 里，直接抛出的 socket 异常则没有这层。"""
        if isinstance(e, (socket.timeout, TimeoutError)):
            return "timeout"
        reason = getattr(e, "reason", e)
        if isinstance(reason, (socket.timeout, TimeoutError)):
            return "timeout"
        if isinstance(reason, socket.gaierror):
            return "dns"
        if isinstance(reason, ConnectionRefusedError):
            return "conn_refused"
        if isinstance(reason, ConnectionResetError):
            # 服务器接了连接却不回包就断开（curl exit 52 的等价情形），扫描里判死
            return "conn_reset"
        if isinstance(reason, ssl.SSLError):
            return "ssl"
        if isinstance(e, socket.gaierror):
            return "dns"
        if isinstance(e, ConnectionRefusedError):
            return "conn_refused"
        if isinstance(e, ConnectionResetError):
            return "conn_reset"
        if isinstance(e, ssl.SSLError):
            return "ssl"
        return "other"

    def check_http(self, url, timeout):
        """一级 HEAD 粗筛。返回 (ok, 毫秒, http状态码或None, 异常分类或None)。
        ok 只表示 HEAD 通了，不表示能播；能不能播由 check_playable 判定。
        收到 HTTP 状态码时 exc_kind 为 None；没收到响应时 code 为 None。"""
        start = time.perf_counter()
        try:
            headers = {"User-Agent": Config.USER_AGENT, "Connection": "close", "Range": "bytes=0-512"}
            req = urllib.request.Request(url, headers=headers, method="HEAD")
            opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=self.create_ssl_context()))
            with opener.open(req, timeout=timeout) as resp:
                code = resp.getcode()
                elapsed = round((time.perf_counter() - start) * 1000, 2)
                return (200 <= code < 400 or code in (301, 302)), elapsed, code, None
        except urllib.error.HTTPError as e:
            elapsed = round((time.perf_counter() - start) * 1000, 2)
            return (200 <= e.code < 400 or e.code in (301, 302)), elapsed, e.code, None
        except (urllib.error.URLError, socket.timeout, TimeoutError, OSError) as e:
            elapsed = round((time.perf_counter() - start) * 1000, 2)
            return False, elapsed, None, self._classify_exc(e)
        except Exception:
            elapsed = round((time.perf_counter() - start) * 1000, 2)
            return False, elapsed, None, "other"

    def _get(self, url, timeout, max_read):
        """GET 并跟随跳转。返回 (状态码, 最终URL, body字节串，最多读 max_read+1 字节）。
        没收到 HTTP 响应时抛异常，由调用方按 _classify_exc 分类。"""
        req = urllib.request.Request(url, headers={"User-Agent": Config.USER_AGENT, "Connection": "close"})
        opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=self.create_ssl_context()))
        with opener.open(req, timeout=timeout) as resp:
            return resp.getcode(), resp.geturl(), resp.read(max_read + 1)

    def check_playable(self, url, timeout=Config.TIMEOUT_GET):
        """二级 GET 深查。返回 (verdict, 毫秒, 原因)，verdict ∈ ok / dead / unknown。
        逻辑与全量扫描 scan.py 的 check_url 一致（curl 换成 urllib）：拉列表验
        #EXTM3U，再取分片验真视频字节；超时/地域限制判 unknown，不判死。"""
        start = time.perf_counter()
        try:
            code, final_url, body = self._get(url, timeout, Config.MAX_PLAYLIST_READ)
        except urllib.error.HTTPError as e:
            return "dead", round((time.perf_counter() - start) * 1000, 2), f"http_{e.code}"
        except (urllib.error.URLError, socket.timeout, TimeoutError, OSError) as e:
            kind = self._classify_exc(e)
            elapsed = round((time.perf_counter() - start) * 1000, 2)
            if kind == "timeout":
                return "unknown", elapsed, "get_timeout"
            if kind == "dns":
                return "dead", elapsed, "get_dns"
            if kind == "conn_refused":
                return "dead", elapsed, "get_conn_refused"
            if kind == "conn_reset":
                return "dead", elapsed, "get_conn_reset"
            return "unknown", elapsed, "get_error"
        except Exception:
            return "unknown", round((time.perf_counter() - start) * 1000, 2), "get_error"
        elapsed = round((time.perf_counter() - start) * 1000, 2)
        if not body:
            return "dead", elapsed, "empty"
        if body[:2] == b"\x1f\x8b":
            try:
                body = gzip.decompress(body)
            except Exception:
                pass
        if is_playlist_bytes(body):
            return self._check_playlist(body, final_url, start)
        if is_ts(body) or is_flv(body) or is_mp4(body):
            if len(body) > Config.MIN_VIDEO_BYTES:
                return "ok", elapsed, "direct_media"
            return "dead", elapsed, "direct_media_too_small"
        head_text = body[:400].decode("utf-8", "replace").lower()
        if "not available in your area" in head_text:
            return "unknown", elapsed, "geo_blocked"
        if body[:1] == b"<" or "<html" in head_text or "<!doctype" in head_text:
            return "dead", elapsed, "html_page"
        return "dead", elapsed, "non_video"

    def _check_playlist(self, body, base_url, start):
        """列表已确认是 #EXTM3U：取末分片先测，失败再试首分片；分片本身是列表时追一层。
        返回 (verdict, 毫秒, 原因)，毫秒从 check_playable 的 start 起算。
        两次都失败时以末分片的结果为准（variant 视同 dead）。"""
        try:
            text = body.decode("utf-8", "replace")
        except Exception:
            text = ""
        segs = segment_lines(text, base_url)
        if not segs:
            return "dead", round((time.perf_counter() - start) * 1000, 2), "playlist_empty"
        # 先测末分片（直播边缘，播放器实际起播位置）
        verdict, reason = self._try_segment_with_variant(segs[-1])
        if verdict == "ok":
            return "ok", round((time.perf_counter() - start) * 1000, 2), reason
        first_verdict, first_reason = verdict, reason
        # 再试首分片
        if len(segs) > 1 and segs[0] != segs[-1]:
            verdict, reason = self._try_segment_with_variant(segs[0])
            if verdict == "ok":
                return "ok", round((time.perf_counter() - start) * 1000, 2), reason
        if first_verdict == "variant":
            first_verdict, first_reason = "dead", "nested_playlist"
        return first_verdict, round((time.perf_counter() - start) * 1000, 2), first_reason

    def _try_segment_with_variant(self, seg_url):
        """测一个分片；分片本身是列表时追一层取其末分片再测。
        返回 (verdict, 原因)，verdict ∈ ok / dead / unknown / variant
        （variant 表示分片是列表但取不到下级分片）。"""
        verdict, reason = self._fetch_segment(seg_url)
        if verdict != "variant":
            return verdict, reason
        sub = self._fetch_variant(seg_url)
        if not sub:
            return "variant", "nested_playlist_unreachable"
        return self._fetch_segment(sub[-1])

    def _fetch_segment(self, seg_url):
        """测一个分片。返回 (verdict, 原因)，verdict ∈ ok / dead / unknown / variant。
        variant 表示分片内容本身是列表文本（主列表套变体列表）。"""
        host = urlparse(seg_url).hostname or ""
        if is_private_host(host):
            return "dead", "seg_private_ip"
        try:
            code, _, body = self._get(seg_url, Config.TIMEOUT_GET, Config.MAX_SEGMENT_READ)
        except urllib.error.HTTPError as e:
            return "dead", f"seg_http_{e.code}"
        except (urllib.error.URLError, socket.timeout, TimeoutError, OSError) as e:
            kind = self._classify_exc(e)
            if kind == "timeout":
                return "unknown", "seg_timeout"
            if kind == "dns":
                return "dead", "seg_dns"
            if kind == "conn_refused":
                return "dead", "seg_conn_refused"
            if kind == "conn_reset":
                return "dead", "seg_conn_reset"
            return "unknown", "seg_error"
        except Exception:
            return "unknown", "seg_error"
        if not body:
            return "dead", "seg_empty"
        if body[:2] == b"\x1f\x8b":
            try:
                body = gzip.decompress(body)
            except Exception:
                pass
        if is_playlist_bytes(body):
            return "variant", "seg_is_playlist"
        if body[:1] == b"<":
            return "dead", "seg_html"
        if is_ts(body) or is_flv(body) or is_mp4(body):
            if len(body) > Config.MIN_VIDEO_BYTES:
                return "ok", "seg_ok"
            return "dead", "seg_too_small"
        return "dead", "seg_non_video"

    def _fetch_variant(self, seg_url):
        """分片地址本身是列表时，取它的分片地址列表；取不到返回 None。"""
        try:
            code, final_url, body = self._get(seg_url, Config.TIMEOUT_GET, Config.MAX_PLAYLIST_READ)
        except Exception:
            return None
        if not body:
            return None
        if body[:2] == b"\x1f\x8b":
            try:
                body = gzip.decompress(body)
            except Exception:
                pass
        if not is_playlist_bytes(body):
            return None
        try:
            text = body.decode("utf-8", "replace")
        except Exception:
            return None
        segs = segment_lines(text, final_url)
        return segs or None

    def check_rtmp_rtsp(self, url, timeout):
        start = time.perf_counter()
        try:
            parsed = urlparse(url)
            if not parsed.hostname: return False, 0
            port = parsed.port or (1935 if url.startswith('rtmp') else 554)
            ips = []
            try:
                addrs = socket.getaddrinfo(parsed.hostname, port, socket.AF_UNSPEC, socket.SOCK_STREAM)
                ips = [(a[4][0], a[0]) for a in addrs[:2]]
            except: pass
            for ip, af in ips:
                s = None
                try:
                    s = socket.socket(af, socket.SOCK_STREAM)
                    s.settimeout(timeout)
                    s.connect((ip, port))
                    if url.startswith('rtmp'):
                        s.send(b'\x03')
                        s.settimeout(Config.TIMEOUT_READ)
                        return bool(s.recv(1)), round((time.perf_counter()-start)*1000,2)
                    else:
                        return True, round((time.perf_counter()-start)*1000,2)
                except: continue
                finally:
                    if s: s.close()
            return False, round((time.perf_counter()-start)*1000,2)
        except:
            return False, round((time.perf_counter()-start)*1000,2)

    def check_url(self, url, is_whitelist=False):
        """两级检测，返回 (verdict, 毫秒, 原因)，verdict ∈ ok / dead / unknown。
        http(s)：先 HEAD 粗筛，通过（或收到 HTTP 状态码）再 GET 深查；HEAD 无响应时
        按异常分类：超时判 unknown，DNS/连接被拒/服务器断连判 dead。
        HEAD 与 GET 用同一超时（10 秒）：慢源首字节常在 2.5 秒以上，HEAD 短超时会
        把可播的源误判成 unknown。rtmp/rtsp 与其他协议：沿用原有 TCP 连通性判定
        （成功 ok，失败 dead）。"""
        try:
            u = quote(unquote(url), safe=':/?&=#')
            if url.startswith(('http://', 'https://')):
                # HEAD 与 GET 同超时，避免慢源被 HEAD 短超时误判
                head_ok, head_ms, head_code, head_exc = self.check_http(u, Config.TIMEOUT_GET)
                if head_ok or head_code is not None:
                    # HEAD 通了，或服务器有响应但 HEAD 被拒（如 405）：用 GET 深查定论
                    return self.check_playable(u)
                # HEAD 无响应：超时判 unknown，DNS/连接被拒/服务器断连判 dead，其余判 unknown
                if head_exc == "timeout":
                    return "unknown", head_ms, "head_timeout"
                if head_exc == "dns":
                    return "dead", head_ms, "head_dns"
                if head_exc == "conn_refused":
                    return "dead", head_ms, "head_conn_refused"
                if head_exc == "conn_reset":
                    return "dead", head_ms, "head_conn_reset"
                return "unknown", head_ms, "head_error"
            elif url.startswith(('rtmp://', 'rtsp://')):
                t = Config.TIMEOUT_CHECK * 1.5 if is_whitelist else Config.TIMEOUT_CHECK
                ok, ms = self.check_rtmp_rtsp(u, t)
                return ("ok", ms, "rtmp_ok") if ok else ("dead", ms, "rtmp_fail")
            else:
                start = time.perf_counter()
                parsed = urlparse(url)
                if not parsed.hostname:
                    return "dead", 0, "no_host"
                p = parsed.port or 80
                try:
                    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                    s.settimeout(Config.TIMEOUT_CONNECT)
                    s.connect((parsed.hostname, p))
                    s.close()
                except Exception:
                    return "dead", round((time.perf_counter() - start) * 1000, 2), "tcp_fail"
                return "ok", round((time.perf_counter() - start) * 1000, 2), "tcp_ok"
        except Exception:
            return "unknown", 0, "check_error"

    def fetch_remote(self, urls):
        all_lines = []
        for url in urls:
            try:
                req = urllib.request.Request(quote(unquote(url), safe=':/?&=#'), headers={"User-Agent":Config.USER_AGENT_URL})
                with urllib.request.urlopen(req, timeout=Config.TIMEOUT_FETCH) as r:
                    c = r.read().decode('utf-8','replace')
                    if "#EXTM3U" in c:
                        lines = self.parse_m3u(c)
                    else:
                        lines = [l.strip() for l in c.split('\n') if l.strip() and '://' in l and ',' in l]
                    all_lines.extend(lines)
                    logger.info(f"获取 {url} → {len(lines)} 条")
            except Exception as e:
                logger.error(f"拉取失败 {url}: {e}")
        return all_lines

    def parse_m3u(self, content):
        lines, name = [], ""
        for l in content.split('\n'):
            l = l.strip()
            if l.startswith("#EXTINF"):
                m = re.search(r',(.+)$', l)
                if m: name = m.group(1).strip()
            elif l.startswith(('http://','https://','rtmp://','rtsp://')) and name:
                lines.append(f"{name},{l}")
                name = ""
        return lines

    def load_whitelist(self):
        for line in self.read_file(FILE_PATHS["whitelist_manual"]):
            if ',' in line and '://' in line:
                n, u = line.split(',',1)
                self.whitelist_urls.add(u.strip())
                self.whitelist_lines.append(line)
        logger.info(f"白名单: {len(self.whitelist_urls)} 个")

    def prepare_lines(self, lines):
        to_check, pre_fail, url2line = [], [], {}
        skip = 0
        for line in lines:
            if ',' not in line or '://' not in line: continue
            n, u = line.split(',',1)
            u = u.strip().split('#')[0].split('$')[0]
            full = f"{n},{u}"
            url2line[u] = full
            if u in self.blacklist_urls and u not in self.whitelist_urls:
                pre_fail.append(full)
                skip += 1
            else:
                to_check.append((u, full))
        logger.info(f"黑名单跳过: {skip} | 待检测: {len(to_check)}")
        return to_check, pre_fail, url2line

    def batch_check(self, to_check, url2line):
        """两级检测 + 三态分流。返回 (ok, bad, pending)。
        ok：可播，进白名单。bad：已证实不可播，进黑名单。
        pending：待定（超时/地域限制/白名单死的），不进黑名单也不进白名单。
        白名单失败不再记 0.00ms：白名单里死的进 pending，不进黑名单（防跑者 IP 误判）。"""
        ok, bad, pending = [], [], []
        total = len(to_check)
        logger.info(f"开始检测 {total} 个")
        with ThreadPoolExecutor(Config.MAX_WORKERS) as e:
            fut = {}
            for u, l in to_check:
                wl = u in self.whitelist_urls
                fut[e.submit(self.check_url, u, wl)] = (u, l, wl)
            cnt = 0
            for f in as_completed(fut):
                u, l, wl = fut[f]
                cnt += 1
                try:
                    verdict, t, reason = f.result()
                except Exception:
                    verdict, t, reason = "unknown", 0, "check_error"
                if verdict == "ok":
                    ok.append((l, t))
                elif verdict == "dead":
                    if wl:
                        pending.append(f"{reason},{l}")
                        logger.warning(f"白名单链接已证实不可播，进待定（不进黑名单）：{l} [{reason}]")
                    else:
                        bad.append(l)
                        self.new_failed_urls.add(u)
                else:  # unknown
                    pending.append(f"{reason},{l}")
                if cnt % 50 == 0:
                    logger.info(f"进度 {cnt}/{total} | 有效 {len(ok)} | 失败 {len(bad)} | 待定 {len(pending)}")
        ok.sort(key=lambda x: x[1])
        logger.info(f"完成 | 有效 {len(ok)} | 新增失败 {len(bad)} | 待定 {len(pending)}")
        return ok, bad, pending

    def save_results(self, ok, bad, pre_fail, pending):
        t = datetime.now(timezone.utc) + timedelta(hours=8)
        ver = f"{t.strftime('%Y%m%d %H:%M')},url"
        resp = ["更新时间,#genre#", ver, "", "响应时间,名称,URL,#genre#"]
        for l, rt in ok:
            resp.append(f"{rt:.2f}ms,{l}")
        clean = ["更新时间,#genre#", ver, "", "直播源,#genre#"]
        clean.extend(l for l, _ in ok)
        fail = ["更新时间,#genre#", ver, "", "失败链接,#genre#"]
        fail.extend(bad + pre_fail)
        pend = ["更新时间,#genre#", ver, "", "待定链接,#genre#"]
        pend.extend(pending)
        self._write(FILE_PATHS["whitelist_respotime"], resp)
        self._write(FILE_PATHS["whitelist_auto"], clean)
        self._write(FILE_PATHS["blacklist_auto"], fail)
        self._write(FILE_PATHS["pending"], pend)
        logger.info(f"保存成功：白名单{len(ok)}条，黑名单{len(bad + pre_fail)}条，待定{len(pending)}条")

    def _write(self, p, lines):
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p,'w',encoding='utf-8') as f: f.write('\n'.join(lines))

    def run(self):
        logger.info("="*50)
        logger.info("直播源检测工具")
        logger.info("="*50)
        self.load_whitelist()
        if self.manual_urls:
            logger.info(f"✅ 使用手动输入URL：{len(self.manual_urls)} 个")
            all_lines = self.fetch_remote(self.manual_urls)
        else:
            logger.info("ℹ️ 使用默认 urls.txt")
            ru = self.read_file(FILE_PATHS["urls"])
            if not ru:
                logger.error("未找到 urls.txt")
                return
            all_lines = self.fetch_remote(ru)
        all_lines.extend(self.whitelist_lines)
        tc, pf, ul = self.prepare_lines(all_lines)
        s, f, p = self.batch_check(tc, ul)
        self._save_blacklist()
        self.save_results(s, f, pf, p)
        logger.info(f"总耗时：{(datetime.now()-self.start_time).total_seconds():.1f}s")
        logger.info("="*50)

# ================= 多URL解析 =================
def parse_input_urls(text):
    if not text: return []
    text = text.replace('\n',' ').replace(',',' ').strip()
    return [u.strip() for u in text.split() if u.strip() and '://' in u]

# ================= 命令行参数解析 =================
def parse_args(argv):
    """
    --merge / -m        合并（默认）
    --overwrite / -o    复写
    --no-merge          复写
    也支持环境变量 BLACKLIST_MERGE=0/1/true/false
    """
    manual_urls = []
    merge = Config.BLACKLIST_MERGE

    env = os.environ.get("BLACKLIST_MERGE", "").strip().lower()
    if env in ("0", "false", "no", "off"):
        merge = False
    elif env in ("1", "true", "yes", "on"):
        merge = True

    i = 1
    while i < len(argv):
        arg = argv[i]
        if arg in ("--merge", "-m"):
            merge = True
        elif arg in ("--overwrite", "-o", "--no-merge"):
            merge = False
        elif arg.startswith("--"):
            pass  # 忽略未知参数
        else:
            manual_urls.extend(parse_input_urls(arg))
        i += 1

    Config.BLACKLIST_MERGE = merge
    return manual_urls

if __name__ == "__main__":
    manual_urls = parse_args(sys.argv)
    logger.info(f"黑名单模式：{'合并' if Config.BLACKLIST_MERGE else '复写'}")
    checker = StreamChecker(manual_urls=manual_urls)
    try:
        checker.run()
    except KeyboardInterrupt:
        logger.info("用户中断")
    except Exception as e:
        logger.error(f"错误：{e}")
