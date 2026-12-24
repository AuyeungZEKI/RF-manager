#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
参考文献管理器 · 本地助手（refmgr bridge）

作用：
  1. 在本机 http://127.0.0.1:23121/ 打开参考文献管理器；
  2. 只读匹配本机 Zotero 文献库（含茉莉花 Jasminum 抓取的中文元数据），
     供管理器生成 GB/T 7714 著录、自动勾选“已导入 Zotero”；
  3. 按茉莉花插件的知网（CNKI）检索流程尝试获取 GB/T 7714 引文。

安全：只监听 127.0.0.1；复制 zotero.sqlite 快照后读取，不写入、不锁定 Zotero；
      仅允许本机页面（file:// 、127.0.0.1、localhost）跨域调用。
仅使用 Python 3.7+ 标准库，无需安装任何依赖。
"""
import difflib
import glob
import html as htmlmod
import http.cookiejar
import json
import os
import re
import shutil
import sqlite3
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

VERSION = 2
PORT = int(os.environ.get("REFMGR_PORT", "23121"))
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
HTML_NAME = "index.html"
ALLOWED_ORIGIN = re.compile(r"^(null|https?://(127\.0\.0\.1|localhost)(:\d+)?)$")
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:109.0) Gecko/20100101 Firefox/133.0"


# ---------------------------------------------------------------- 工具
def norm(s):
    s = unicodedata.normalize("NFKC", str(s or "")).lower()
    s = re.sub(r"<[^>]+>", "", s)
    return re.sub(r"[^0-9a-z\u4e00-\u9fff]+", "", s)


def find_html():
    if len(sys.argv) > 1 and sys.argv[1].lower().endswith(".html") and os.path.exists(sys.argv[1]):
        return os.path.abspath(sys.argv[1])
    p = os.path.join(ROOT, HTML_NAME)
    if os.path.exists(p):
        return p
    for f in sorted(glob.glob(os.path.join(ROOT, "*.html"))):
        try:
            with open(f, encoding="utf-8", errors="ignore") as h:
                if "window.RefCore" in h.read():
                    return f
        except OSError:
            pass
    return None


# ---------------------------------------------------------------- Zotero（只读）
def zotero_data_dir():
    env = os.environ.get("ZOTERO_DATA_DIR")
    if env:
        return env
    home = os.path.expanduser("~")
    prefs = glob.glob(os.path.join(home, "Library/Application Support/Zotero/Profiles/*/prefs.js"))
    prefs += glob.glob(os.path.join(home, ".zotero/zotero/*/prefs.js"))
    if os.environ.get("APPDATA"):
        prefs += glob.glob(os.path.join(os.environ["APPDATA"], "Zotero", "Zotero", "Profiles", "*", "prefs.js"))
    for p in prefs:
        try:
            with open(p, encoding="utf-8", errors="ignore") as h:
                m = re.search(r'user_pref\("extensions\.zotero\.dataDir",\s*"([^"]+)"\)', h.read())
            if m:
                d = m.group(1).replace("\\\\", "\\")
                if os.path.exists(os.path.join(d, "zotero.sqlite")):
                    return d
        except OSError:
            pass
    return os.path.join(home, "Zotero")


_cache = {"sig": None, "items": []}
_lock = threading.Lock()


def _read_library(con):
    items = {}
    q = (
        "SELECT i.itemID, i.key, it.typeName FROM items i "
        "JOIN itemTypesCombined it ON it.itemTypeID = i.itemTypeID "
        "WHERE it.typeName NOT IN ('attachment','note','annotation') "
        "AND i.itemID NOT IN (SELECT itemID FROM deletedItems) "
        "AND i.itemID NOT IN (SELECT itemID FROM feedItems)"
    )
    for item_id, key, typ in con.execute(q):
        items[item_id] = {"key": key, "itemType": typ, "fields": {}, "creators": [], "attachments": 0}
    # 独立附件（未建父条目的 PDF/CAJ，茉莉花常从这里抓取元数据）：只用于判断“已导入 Zotero”
    q = (
        "SELECT i.itemID, i.key, ia.path FROM items i JOIN itemAttachments ia ON ia.itemID = i.itemID "
        "WHERE ia.parentItemID IS NULL AND i.itemID NOT IN (SELECT itemID FROM deletedItems)"
    )
    for item_id, key, path in con.execute(q):
        items[item_id] = {"key": key, "itemType": "attachment", "fields": {}, "creators": [], "attachments": 1,
                          "_file": re.sub(r"^storage:", "", path or "")}
    q = (
        "SELECT d.itemID, f.fieldName, v.value FROM itemData d "
        "JOIN fieldsCombined f ON f.fieldID = d.fieldID "
        "JOIN itemDataValues v ON v.valueID = d.valueID"
    )
    for item_id, name, value in con.execute(q):
        if item_id in items:
            items[item_id]["fields"][name] = value
    q = (
        "SELECT ic.itemID, c.firstName, c.lastName, c.fieldMode, ct.creatorType FROM itemCreators ic "
        "JOIN creators c ON c.creatorID = ic.creatorID "
        "JOIN creatorTypes ct ON ct.creatorTypeID = ic.creatorTypeID "
        "ORDER BY ic.itemID, ic.orderIndex"
    )
    for item_id, first, last, mode, ctype in con.execute(q):
        if item_id in items:
            items[item_id]["creators"].append({"type": ctype, "first": first or "", "last": last or "", "single": mode == 1})
    q = "SELECT parentItemID, COUNT(*) FROM itemAttachments WHERE parentItemID IS NOT NULL GROUP BY parentItemID"
    for pid, n in con.execute(q):
        if pid in items:
            items[pid]["attachments"] = n
    out = []
    for it in items.values():
        f = it["fields"]
        doi = f.get("DOI", "")
        if not doi:
            m = re.search(r"DOI:\s*(10\.\S+)", f.get("extra", ""), re.I)
            doi = m.group(1) if m else ""
        it["doi"] = doi.strip()
        title = f.get("title", "")
        if it["itemType"] == "attachment":
            base = re.sub(r"\.(pdf|caj|kdh|nh|epub)$", "", it.pop("_file", ""), flags=re.I)
            base = re.sub(r"_[^_]{1,12}$", "", base)  # 去掉知网文件名末尾的“_作者”
            title = title if title and not re.search(r"\.(pdf|caj)$", title, re.I) else base
            f["title"] = title
        it["_nt"] = norm(title)
        out.append(it)
    return out


def _file_sig(path):
    try:
        st = os.stat(path)
        return (st.st_mtime_ns, st.st_size)
    except OSError:
        return None


def load_library(force=False):
    """读取 Zotero 库的最新快照。

    Zotero 运行时以 WAL 模式写库：新导入的条目先写在 zotero.sqlite-wal 中，
    主文件要等检查点才更新；且 Zotero 独占锁定数据库，无法直接只读打开。
    因此这里把 zotero.sqlite 与 zotero.sqlite-wal 复制到临时目录后再读取——
    既能读到刚导入的文献，又完全不触碰 Zotero 的原始文件。
    """
    db = os.path.join(zotero_data_dir(), "zotero.sqlite")
    if not os.path.exists(db):
        raise FileNotFoundError("未找到 Zotero 数据库：" + db)
    wal = db + "-wal"
    sig = (db, _file_sig(db), _file_sig(wal))
    with _lock:
        if not force and _cache["sig"] == sig:
            return _cache["items"]
        last = None
        for _ in range(3):
            tmp = tempfile.mkdtemp(prefix="refmgr-zotero-")
            try:
                snap = os.path.join(tmp, "zotero.sqlite")
                shutil.copyfile(db, snap)
                if os.path.exists(wal):
                    shutil.copyfile(wal, snap + "-wal")
                con = sqlite3.connect(snap, timeout=5)
                try:
                    items = _read_library(con)
                finally:
                    con.close()
                _cache.update(sig=sig, items=items, loadedAt=time.strftime("%H:%M:%S"))
                return items
            except (sqlite3.DatabaseError, OSError) as e:
                last = e
                time.sleep(0.4)
            finally:
                shutil.rmtree(tmp, ignore_errors=True)
        raise last


def zotero_running():
    try:
        with urllib.request.urlopen("http://127.0.0.1:23119/connector/ping", timeout=1.5) as r:
            return r.status == 200
    except Exception:
        return False


KEEP_FIELDS = {
    "title", "publicationTitle", "bookTitle", "proceedingsTitle", "websiteTitle", "blogTitle", "forumTitle",
    "date", "volume", "issue", "pages", "publisher", "university", "institution", "place", "edition",
    "url", "accessDate", "language", "thesisType", "conferenceName", "reportType", "reportNumber", "number",
    "section", "issuingAuthority", "patentNumber", "series",
}


def public_item(it, score, by):
    fields = {k: v for k, v in it["fields"].items() if k in KEEP_FIELDS}
    return {
        "key": it["key"], "itemType": it["itemType"], "fields": fields, "creators": it["creators"],
        "doi": it["doi"], "attachments": it["attachments"], "score": round(score, 3), "matchBy": by,
    }


def match_one(items, title, doi):
    doi = (doi or "").strip().lower()
    if doi:
        for it in items:
            if it["doi"] and it["doi"].lower() == doi:
                return public_item(it, 1.0, "DOI")
    nt = norm(title)
    if len(nt) < 4:
        return None
    for it in items:
        if it["_nt"] == nt:
            return public_item(it, 1.0, "标题")
    best, best_score = None, 0.0
    sm = difflib.SequenceMatcher(autojunk=False)
    sm.set_seq2(nt)
    for it in items:
        ni = it["_nt"]
        if not ni:
            continue
        if len(nt) >= 8 and ni.startswith(nt) and len(nt) / len(ni) >= 0.4:
            s = 0.93
        else:
            sm.set_seq1(ni)
            if sm.real_quick_ratio() < 0.9 or sm.quick_ratio() < 0.9:
                continue
            s = sm.ratio()
        if s > best_score:
            best, best_score = it, s
    if best and best_score >= 0.9:
        return public_item(best, best_score, "标题相似")
    return None


# ---------------------------------------------------------------- 知网（移植自茉莉花 Jasminum 1.1.20）
CNKI_KUAKU = "YSTT4HG0,LSTPFY1C,JUP3MUPD,MPMFIG1A,WQ0UVIAA,BLZOG7CK,PWFIRAGL,EMRPGLPA,NLBO1Z6R,NN3FJMUV"
CNKI_PRODUCTS = ("YSTT4HG0,LSTPFY1C,RMJLXHZ3,JQIRZIYA,JUP3MUPD,1UR4K4HZ,BPBAFJ5S,R79MZMCB,MPMFIG1A,WQ0UVIAA,"
                 "NB3BWEHK,XVLO76FD,HR1YT1Z9,BLZOG7CK,PWFIRAGL,EMRPGLPA,J708GVCE,ML4DRIDX,NLBO1Z6R,NN3FJMUV,")


def cnki_search_url(title):
    return "https://kns.cnki.net/kns8s/defaultresult/index?korder=TI&kw=" + urllib.parse.quote(title)


def _strip(s):
    return htmlmod.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", s or ""))).strip()


def cnki_lookup(title, author=""):
    title = (title or "").strip()
    if not title:
        return {"ok": False, "reason": "empty"}
    safe = title.replace("'", "")
    if " " in safe:
        parts = [p for p in safe.split(" ") if len(p) > 4] or [safe]
        exp = "(TI %= " + " % ".join("'" + p + "'" for p in parts) + " OR SU %= " + "+".join(parts) + ")"
    else:
        exp = "TI %= '" + safe + "'"
    if author:
        exp += " AND AU='" + author.replace("'", "") + "'"
    query = {
        "Platform": "", "Resource": "CROSSDB", "Classid": "WD0FTY92", "Products": "",
        "QNode": {"QGroup": [
            {"Key": "Subject", "Title": "", "Logic": 0, "Items": [
                {"Key": "Expert", "Title": "", "Logic": 0, "Field": "EXPERT", "Operator": 0, "Value": exp, "Value2": ""}],
             "ChildItems": []},
            {"Key": "ControlGroup", "Title": "", "Logic": 0, "Items": [], "ChildItems": []}]},
        "ExScope": "1", "SearchType": 4, "Rlang": "CHINESE", "KuaKuCode": CNKI_KUAKU, "SearchFrom": 1,
    }
    form = {
        "boolSearch": "true", "QueryJson": json.dumps(query, ensure_ascii=False), "pageNum": "1", "pageSize": "20",
        "sortField": "", "sortType": "", "dstyle": "listmode", "productStr": CNKI_PRODUCTS,
        "aside": "(" + exp.replace("'", "&#39;") + ")",
        "searchFrom": "资源范围：总库;++中英文扩展;++时间范围：更新时间：不限;++", "CurPage": "1",
    }
    headers = {
        "User-Agent": UA, "Accept": "*/*", "Accept-Language": "zh-CN,en-US;q=0.7,en;q=0.3",
        "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8", "Origin": "https://kns.cnki.net",
        "Referer": "https://kns.cnki.net/kns8s/AdvSearch?crossids=" + urllib.parse.quote(CNKI_KUAKU),
    }
    opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
    base = {"searchUrl": cnki_search_url(title)}
    try:
        req = urllib.request.Request("https://kns.cnki.net/kns8s/brief/grid",
                                     data=urllib.parse.urlencode(form).encode("utf-8"), headers=headers)
        with opener.open(req, timeout=15) as r:
            page = r.read().decode("utf-8", "ignore")
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", "ignore")
        if "verify" in body or e.code == 403:
            return dict(base, ok=False, reason="captcha")
        return dict(base, ok=False, reason="http", detail=e.code)
    except Exception as e:
        return dict(base, ok=False, reason="network", detail=str(e))
    if "安全验证" in page or "captcha" in page.lower():
        return dict(base, ok=False, reason="captcha")
    rows = []
    for tr in re.findall(r"<tr[^>]*>([\s\S]*?)</tr>", page):
        m_id = re.search(r'<td class="seq">[\s\S]*?value="([^"]+)"', tr)
        m_name = re.search(r'class="fz14"[^>]*>([\s\S]*?)</a>', tr)
        if m_id and m_name:
            rows.append({"exportID": m_id.group(1), "title": _strip(m_name.group(1))})
    if not rows:
        return dict(base, ok=False, reason="notfound")
    nt = norm(title)
    rows.sort(key=lambda r: difflib.SequenceMatcher(None, nt, norm(r["title"])).ratio(), reverse=True)
    best = rows[0]
    if difflib.SequenceMatcher(None, nt, norm(best["title"])).ratio() < 0.85 and not norm(best["title"]).startswith(nt):
        return dict(base, ok=False, reason="notfound")
    try:
        h2 = dict(headers, **{"Content-Type": "application/x-www-form-urlencoded", "Accept": "text/plain, */*; q=0.01"})
        body = urllib.parse.urlencode({"filename": best["exportID"], "uniplatform": "NZKPT",
                                       "displaymode": "GBTREFER,elearning,EndNote"}).encode("utf-8")
        req = urllib.request.Request("https://kns.cnki.net/dm8/API/GetExport", data=body, headers=h2)
        with opener.open(req, timeout=15) as r:
            data = json.loads(r.read().decode("utf-8", "ignore"))
    except urllib.error.HTTPError:
        return dict(base, ok=False, reason="captcha")
    except Exception as e:
        return dict(base, ok=False, reason="network", detail=str(e))
    if data.get("code") != 1:
        return dict(base, ok=False, reason="export")
    gbt = next((d for d in data.get("data", []) if d.get("key") == "GBTREFER"), None)
    if not gbt or not gbt.get("value"):
        return dict(base, ok=False, reason="export")
    ref = _strip(gbt["value"][0].replace("<br>", " "))
    ref = re.sub(r"^\[\d+\]\s*", "", ref)
    return dict(base, ok=True, gbt=ref, title=best["title"])


# ---------------------------------------------------------------- HTTP 服务
class Handler(BaseHTTPRequestHandler):
    server_version = "RefMgrBridge/%d" % VERSION

    def log_message(self, fmt, *args):
        pass

    def _origin_ok(self):
        o = self.headers.get("Origin")
        return (not o) or bool(ALLOWED_ORIGIN.match(o))

    def _cors(self):
        o = self.headers.get("Origin")
        if o and ALLOWED_ORIGIN.match(o):
            self.send_header("Access-Control-Allow-Origin", o)
            self.send_header("Vary", "Origin")
            self.send_header("Access-Control-Allow-Private-Network", "true")

    def _send(self, code, body, ctype):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self._cors()
        self.end_headers()
        self.wfile.write(body)

    def _json(self, code, obj):
        self._send(code, json.dumps(obj, ensure_ascii=False).encode("utf-8"), "application/json; charset=utf-8")

    def do_OPTIONS(self):
        self.send_response(204)
        self._cors()
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Access-Control-Max-Age", "600")
        self.end_headers()

    def do_GET(self):
        try:
            self._get()
        except Exception as e:
            self._json(500, {"ok": False, "error": str(e)})

    def do_POST(self):
        try:
            self._post()
        except Exception as e:
            self._json(500, {"ok": False, "error": str(e)})

    def _get(self):
        u = urllib.parse.urlparse(self.path)
        if u.path in ("/", "/index.html"):
            path = find_html()
            if not path:
                return self._send(404, "未找到管理器 HTML 文件".encode("utf-8"), "text/plain; charset=utf-8")
            with open(path, "rb") as h:
                return self._send(200, h.read(), "text/html; charset=utf-8")
        if not self._origin_ok():
            return self._json(403, {"ok": False, "error": "origin not allowed"})
        if u.path == "/api/status":
            info = {"dataDir": zotero_data_dir(), "running": zotero_running()}
            try:
                items = load_library()
                info["items"] = sum(1 for it in items if it["itemType"] != "attachment")
                info["available"] = True
                info["loadedAt"] = _cache.get("loadedAt")
            except Exception as e:
                info["available"] = False
                info["error"] = str(e)
            return self._json(200, {"ok": True, "app": "refmgr-bridge", "version": VERSION, "zotero": info})
        if u.path == "/api/cnki":
            q = urllib.parse.parse_qs(u.query)
            return self._json(200, cnki_lookup((q.get("title") or [""])[0], (q.get("author") or [""])[0]))
        return self._json(404, {"ok": False, "error": "not found"})

    def _post(self):
        u = urllib.parse.urlparse(self.path)
        if not self._origin_ok():
            return self._json(403, {"ok": False, "error": "origin not allowed"})
        n = int(self.headers.get("Content-Length") or 0)
        if n > 4 * 1024 * 1024:
            return self._json(413, {"ok": False, "error": "too large"})
        try:
            payload = json.loads(self.rfile.read(n).decode("utf-8") or "{}")
        except ValueError:
            return self._json(400, {"ok": False, "error": "invalid json"})
        if u.path == "/api/shutdown":
            # 仅供新版助手替换旧实例：必须无 Origin（非浏览器）且带专用请求头
            if self.headers.get("Origin") or self.headers.get("X-Refmgr-Shutdown") != "1":
                return self._json(403, {"ok": False, "error": "forbidden"})
            self._json(200, {"ok": True})
            threading.Thread(target=self.server.shutdown, daemon=True).start()
            return
        if u.path == "/api/zotero/match":
            try:
                items = load_library(force=bool(payload.get("refresh")))
            except Exception as e:
                return self._json(200, {"ok": False, "error": str(e)})
            out = [match_one(items, q.get("title", ""), q.get("doi", "")) for q in payload.get("queries", [])[:2000]]
            return self._json(200, {"ok": True, "results": out})
        return self._json(404, {"ok": False, "error": "not found"})


def _running_version(url):
    try:
        with urllib.request.urlopen(url + "api/status", timeout=2) as r:
            j = json.loads(r.read().decode("utf-8"))
        return j.get("version", 1) if j.get("app") == "refmgr-bridge" else None
    except Exception:
        return None


def _bind(url):
    try:
        return ThreadingHTTPServer(("127.0.0.1", PORT), Handler)
    except OSError:
        pass
    old = _running_version(url)
    if old is None:
        print("端口 %d 被其他程序占用。可设置环境变量 REFMGR_PORT 换一个端口。" % PORT)
        return None
    if old >= VERSION:
        print("本地助手已经在运行（版本 %d）。正在直接打开管理器…" % old)
        return False
    print("检测到旧版助手（版本 %d）正在运行，正在替换为版本 %d…" % (old, VERSION))
    try:
        req = urllib.request.Request(url + "api/shutdown", data=b"{}", method="POST",
                                     headers={"Content-Type": "application/json", "X-Refmgr-Shutdown": "1"})
        urllib.request.urlopen(req, timeout=3).close()
    except Exception:
        pass
    for _ in range(20):
        time.sleep(0.25)
        try:
            return ThreadingHTTPServer(("127.0.0.1", PORT), Handler)
        except OSError:
            continue
    print("无法自动关闭旧版助手：请先关闭旧的助手终端窗口，再重新双击启动脚本。")
    return None


def main():
    url = "http://127.0.0.1:%d/" % PORT
    srv = _bind(url)
    if not srv:
        if srv is False and "--no-browser" not in sys.argv:
            webbrowser.open(url)
        if srv is None and "--no-browser" not in sys.argv:
            try:
                input("按回车键关闭…")
            except EOFError:
                pass
        return
    print("=" * 56)
    print(" 参考文献管理器 · 本地助手 已启动")
    print(" 管理器地址：" + url)
    print(" Zotero 数据目录：" + zotero_data_dir())
    print(" 关闭本窗口（或按 Ctrl+C）即可停止。")
    print("=" * 56)
    if "--no-browser" not in sys.argv:
        threading.Timer(0.6, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
