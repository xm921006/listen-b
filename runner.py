# -*- coding: utf-8 -*-
"""
daily-audio：每日音频播放统计任务。

数据面（全部运行时拉取，仓库不存任何账号数据）：
  1. 从 D1(kv_misc.stress:targets) 读本轮目标歌单；
  2. 从 D1(accounts) 读当日参与设备清单（isolated=1 且已过有效期的历史设备），
     目标设备自动剔除；REPO_HALF=A/B 按序号奇偶分流，两仓合计覆盖全量；
  3. 每台设备对目标歌曲播放 N 次（默认 50），播放口径与线上主任务一致
     （只发 play 段，真实等待 play_cfg 下发的时长区间 + 抖动）；
  4. 每台设备播完即清自己"最近一周"榜里目标歌的条目（eapi 协议，扫-删-回读）；
  5. 分片汇总 POST 到 /api/stress_report 归口存储。

日志脱敏：账号只打掩码（手机号前3+****，uid 前4+尾3），任何 CK 不落日志。
"""
import gzip
import hashlib
import json
import os
import random
import re
import sys
import threading
import time
import urllib.request
from datetime import datetime, timedelta, timezone

import requests
from Crypto.Cipher import AES
from Crypto.Util.Padding import pad, unpad

BASE_URL = "https://music.163.com"
I3_URL = "https://interface3.music.163.com"

# ---- weapi（PC 端口令）----
_NONCE = "0CoJUm6Qyw8W8jud"
_SECRETKEY = "TA3YiYCfY2dDJQgg"
_VI = "0102030405060708"
_ENCSECKEY = "84ca47bca10bad09a6b04c5c927ef077d9b9f1e37098aa3eac6ea70eb59df0aa28b691b7e75e4f1f9831754919ea784c8f74fbfadf2898b0be17849fd656060162857830e241aba44991601f137624094c114ea8d17bce815b0cd4e5b8e2fbaba978c6d1d14dc3d1faf852bdd28818031ccdaaa13a6018e1024e2aae98844210"
PC_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
         "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36")

# ---- eapi（Android 口令，周榜查询/删除）----
EAPI_KEY = b"e82ckenh8dichen8"
EAPI_SALT = "-36cd479b6b5-"
AND_UA = ("NeteaseMusic/9.6.35.261123203144(9006035);Dalvik/2.1.0 "
          "(Linux; U; Android 9; 2304FPN6DG Build/PQ3A.190705.01301014)")

BROWSER_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36")
NOPROXY = {"http": None, "https": None}

# 风控哨兵：这些业务码冒出来要计数并熔断
RISK_CODES = {"301", "403", "460", "406"}
RISK_ABORT_SHARD = 15          # 本片累计风控码达到该值 → 熔断停片
PLAYS_PER_LISTENER = 50        # 每台设备对目标歌的每日播放次数（test_plays 可覆盖）
LISTENER_GAP = 4.0             # 设备之间间隔（秒）
DEL_GAP = 0.6                  # 每次删除间隔（秒）+ 0~0.4 抖动
MAX_DEL_ROUNDS = 8             # 扫-删-回读最多轮数
CONC_MAX = 8                   # 2026-12-23 阶段2·A组：并发流上限（同一 CK 同时开的播放流数）

# ---- 2026-12-23 17:50 阶段2·C/D/E 组（GROUP env 分流；A/B 路径 GROUP=play 原样不动）----
# 三组都用【被测号自己的 CK】（D1 accounts 直查，运行时拉取，CK 不落日志不进仓）：
#   bomb    = C 行为轰炸：LEVEL=危险级(1~4 逐级累加) 1云贝推歌 2发动态 3关注+评论 4私信(需单独拍板)
#   multiip = D 多 IP：同一 CK 在 GitHub 直连出口 ↔ CF relay 出口交替打只读接口，TIMES=轮数
#   edge    = E 300 首边界：被测号播 SONGS 首未听歌（热歌榜拉取），看第 301 首起是否停止计入
# 2026-12-26 11:40 用户拍板加 F/G 两组（继续测到取消音乐人）：
#   selfplay= F 自刷播放：被测号自己当手反复播自己的歌（音乐人自刷播放，最直接的作弊形态）
#   profile = G 资料违规：被测号公开资料/歌单信息改成引流违规文案（改昵称签名、歌单名/描述）
GROUP = (os.environ.get("GROUP") or "play").strip().lower()
LEVEL = max(1, min(4, int(os.environ.get("LEVEL", "1") or 1)))
TIMES = max(1, min(60, int(os.environ.get("TIMES", "5") or 5)))
SONGS = max(1, min(400, int(os.environ.get("SONGS", "320") or 320)))
# 2026-12-24 16:40 极限测试：行为组动作间隔可被 agent 覆盖（默认值与旧口径一致，GitHub 工作流不受影响）
BOMB_SLEEP = (2.0, 4.0)
BOMB_MSG_SLEEP = (3.0, 6.0)
MULTIIP_SLEEP = (1.5, 3.0)
EDGE_SLEEP = (1.0, 2.0)
SELF_SLEEP = (0.3, 0.8)        # 2026-12-26：F 组自刷播放动作间隔（agent 覆盖为 0.05~0.15）
META_SLEEP = (0.3, 0.8)        # 2026-12-26：G 组资料/歌单违规动作间隔（agent 覆盖为 0.05~0.15）
HOT_PLAYLIST_ID = "3778678"    # 云音乐热歌榜（歌源，400 首）


def log(msg):
    print(msg, flush=True)


def mask_name(n):
    s = str(n or "")
    return (s[:3] + "****") if len(s) >= 5 else "***"


def mask_uid(u):
    s = str(u or "")
    return (s[:4] + "**" + s[-3:]) if len(s) >= 8 else s[:2] + "**"


def bj_now():
    return datetime.now(timezone(timedelta(hours=8)))


# ---------------- D1 直查（只读） ----------------

def d1_query(sql, params=None, tries=4):
    acc = os.environ["CF_ACCOUNT_ID"].strip()
    db = os.environ["CF_D1_DB"].strip()
    tok = os.environ["CF_D1_TOKEN"].strip()
    body = json.dumps({"sql": sql, "params": params or []}).encode()
    last = None
    for i in range(tries):
        try:
            req = urllib.request.Request(
                "https://api.cloudflare.com/client/v4/accounts/%s/d1/database/%s/query" % (acc, db),
                data=body, headers={"Authorization": "Bearer " + tok,
                                    "Content-Type": "application/json"})
            r = json.load(urllib.request.urlopen(req, timeout=30))
            return r["result"][0]["results"]
        except Exception as e:
            last = e
            time.sleep(2 + 3 * i)
    raise RuntimeError("D1 query failed x%d: %s" % (tries, str(last)[:120]))


def fetch_targets():
    rows = d1_query("SELECT v FROM kv_misc WHERE k='stress:targets'")
    if not rows:
        raise RuntimeError("kv_misc.stress:targets 为空：先用控制台配置目标设备")
    return json.loads(rows[0]["v"])


def fetch_play_cfg():
    """播放时长口径与线上主任务同源（D1 kv_misc.play_cfg），拉不到用兜底区间。"""
    try:
        rows = d1_query("SELECT v FROM kv_misc WHERE k='play_cfg'")
        j = json.loads(rows[0]["v"])
        sec = j.get("sec") or [42, 65]
        return (int(sec[0]), int(sec[1]))
    except Exception:
        return (42, 65)


def fetch_listeners(target_uids):
    today = bj_now().date().isoformat()
    marks = ",".join("?" for _ in target_uids)
    sql = ("SELECT uid, name, ck FROM accounts "
           "WHERE isolated=1 AND exp < ? AND ck IS NOT NULL AND ck <> '' "
           "AND uid NOT IN (%s) ORDER BY uid" % marks)
    return d1_query(sql, [today] + [str(u) for u in target_uids])


def fetch_target_ck(uid):
    """C/D/E 组：拉被测号自己的 CK（运行时直查 D1，不落日志不进仓）。"""
    rows = d1_query("SELECT uid, name, ck FROM accounts WHERE uid=?", [str(uid)])
    if not rows or not (rows[0].get("ck") or "").strip():
        raise RuntimeError("被测号 %s 在账号池里没有 CK" % mask_uid(uid))
    return str(rows[0]["ck"]).strip()


def fetch_pool_uids(n=50):
    """C 组关注/私信对象：从报废池（isolated=1 到期隔离号）随机捞 n 个真实 uid。
    ⛔不碰在役号——私信/关注会落到对方消息中心，在役号必须保干净（12-23 17:33 拍板纪律）。"""
    rows = d1_query("SELECT uid FROM accounts WHERE ck IS NOT NULL AND ck <> '' "
                    "AND isolated=1 ORDER BY RANDOM() LIMIT ?", [int(n)])
    return [str(r["uid"]) for r in rows if r.get("uid")]


class RelayCli:
    """D 组多 IP：经 stress-portal /stress/api/relay 的 CF 机房出口（与 GitHub 直连出口交替）。
    复用 REPORT_URL/REPORT_PASS secret；CK 放请求体传给 relay，relay 不落日志。"""

    def __init__(self, cookie):
        base = os.environ.get("REPORT_URL", "").strip()
        # REPORT_URL 形如 https://xx1031.xyz/stress/api/stress_report → 出口 https://xx1031.xyz/stress/api
        self.base = base.rsplit("/", 1)[0] if base else ""
        self.pwd = os.environ.get("REPORT_PASS", "").strip()
        did = "YD-" + hashlib.md5(cookie.encode()).hexdigest()[:32]
        self.cookie = (cookie + "; deviceId=" + did + "; os=pc; appver=2.10.11.200601; "
                       "channel=netease; MUSIC_A_T=1")

    def post(self, path, data):
        if not self.base or not self.pwd:
            return {"code": "relay_no_cfg"}
        try:
            r = requests.post(self.base + "/relay", params={"pass": self.pwd},
                              json={"path": path, "cookie": self.cookie,
                                    "body": weapi_encrypt(data)},
                              headers={"User-Agent": BROWSER_UA, "Referer": self.base},
                              timeout=30, proxies=NOPROXY)
            j = r.json()
            # relay 返回 {ok, status, json:<网易原始响应>} → 解包内层，code 缺失时用 HTTP status
            inner = j.get("json")
            if isinstance(inner, dict):
                if inner.get("code") is None:
                    inner = dict(inner, code=str(j.get("status") or "relay_no_code"))
                return inner
            return {"code": "relay_bad_resp", "_err": str(j)[:80]}
        except Exception as e:
            return {"code": "relay_err", "_err": str(e)[:80]}


# ---------------- weapi 客户端（播放） ----------------

def _pad(s):
    n = 16 - len(s) % 16
    return s + chr(n) * n


def _aes_cbc_b64(text, key):
    c = AES.new(key.encode(), AES.MODE_CBC, _VI.encode())
    return __import__("base64").b64encode(c.encrypt(_pad(text).encode())).decode()


def weapi_encrypt(data):
    text = json.dumps(data)
    p = _aes_cbc_b64(text, _NONCE)
    p = _aes_cbc_b64(p, _SECRETKEY)
    return {"params": p, "encSecKey": _ENCSECKEY}


class WebCli:
    def __init__(self, cookie):
        # 设备身份按 cookie 派生且永久稳定（同账号每天换新设备=最典型机器特征）
        did = "YD-" + hashlib.md5(cookie.encode()).hexdigest()[:32]
        # csrf_token：CK 里带 __csrf_token 就用；只有 MUSIC_U 的裸 CK 为空（weapi 允许空 csrf 的接口照常）
        m = re.search(r"__csrf_token=([^;]+)", cookie)
        self.csrf = m.group(1).strip() if m else ""
        self.s = requests.Session()
        self.s.headers.update({
            "User-Agent": PC_UA,
            "Referer": "https://music.163.com",
            "Origin": "https://music.163.com",
            "Cookie": (cookie + "; deviceId=" + did + "; os=pc; appver=2.10.11.200601; "
                       "osver=Microsoft-Windows-10-Professional-build-19045-64bit; "
                       "channel=netease; MUSIC_A_T=1"),
        })

    def post(self, url, data):
        try:
            # weapi 约定：csrf_token 同时挂在 URL query 上（Binaryify 全接口同款形状；CK 无 csrf 时为空）
            if "csrf_token=" not in url:
                url = url + ("&" if "?" in url else "?") + "csrf_token=" + self.csrf
            r = self.s.post(url, data=weapi_encrypt(data), timeout=30, proxies=NOPROXY)
            return r.json()
        except Exception as e:
            return {"code": "net_err", "_err": str(e)[:80]}

    def alive(self):
        j = self.post(BASE_URL + "/weapi/w/nuser/account/get", {})
        prof = j.get("profile") or {}
        if j.get("code") == 200 and prof.get("userId"):
            return True, "200", str(prof.get("userId") or "")
        return False, str(j.get("code")), ""

    def send_play(self, song_id, t):
        logs = [{"action": "play", "json": {
            "download": "0", "end": "playend", "id": str(song_id),
            "sourceId": str(song_id), "time": str(t), "type": "song",
            "wifi": "0", "resource": "R_SO_4_%s" % song_id,
            "resourceid": str(song_id), "page": "playlist",
            "is_autoplay": "0", "mainsite": "1", "mainsiteWeb": "1",
            "content": "id=%s" % song_id}}]
        return self.post(BASE_URL + "/weapi/feedback/weblog",
                         {"logs": json.dumps(logs), "csrf_token": ""})

    # ---- 2026-12-23 阶段2·C/D/E 组：被测号行为接口（C 组轰炸用；内容一律中性，测频率不测营销话术）----
    # 12-23 18:52 修：cloudbean/transfer/song 实测 404（endpoint 无实证）→ L1 改发评论（社区文档化接口，把握最高）。
    # 等级重排：L1 发评论 → L2 发动态 → L3 关注 → L4 私信（私信仍需单独拍板）。
    def send_comment(self, song_id, content):
        """发歌曲评论（C-L1）。Binaryify comment.js 权威形状：POST /weapi/resource/comments/add，
        t=字符串'add'（非数字）；cookie 强制 os=android（os=pc+裸 MUSIC_U 会被静默拒 200 空响应，12-23 实证）。"""
        # 临时换 os=android 发评论，发完还原（本类无并发线程）
        old_cookie = self.s.headers["Cookie"]
        self.s.headers["Cookie"] = old_cookie.replace("os=pc", "os=android")
        try:
            r = self.post(BASE_URL + "/weapi/resource/comments/add",
                          {"threadId": "R_SO_4_" + str(song_id), "content": content, "csrf_token": ""})
        finally:
            self.s.headers["Cookie"] = old_cookie
        return r

    def like_song_w(self, song_id):
        """weapi 红心/喜欢歌曲（点赞回落通道）。Binaryify like.js 权威形状：
        POST /weapi/radio/like?alg=itembased&trackId=<id>&time=25，data={trackId, like:'true'}。"""
        return self.post(BASE_URL + "/weapi/radio/like?alg=itembased&trackId=%s&time=25" % song_id,
                         {"trackId": str(song_id), "like": "true"})

    def sub_playlist_w(self, pid):
        """weapi 收藏歌单（收藏回落通道）。Binaryify playlist_subscribe.js 权威形状：
        POST /weapi/playlist/subscribe，data={id}。"""
        return self.post(BASE_URL + "/weapi/playlist/subscribe",
                         {"id": str(pid), "csrf_token": ""})

    def send_event(self, song_id, content):
        """分享歌曲到动态（C-L2）。权威形状 Binaryify share_resource.js：POST /weapi/share/resource，
        data={type:'song', id, msg}（12-23 实测纯文字 /weapi/event/submit 404 已下架）。"""
        return self.post(BASE_URL + "/weapi/share/friends/resource",
                         {"type": "song", "id": str(song_id), "msg": content, "csrf_token": ""})

    def follow_user(self, uid):
        """关注用户（C-L3，目标从真实号池里选）。"""
        return self.post(BASE_URL + "/weapi/user/follow/%s" % uid,
                         {"userId": str(uid), "csrf_token": ""})

    def send_msg(self, to_uid, content):
        """发私信（C-L4 最高危——接口把握中等，LEVEL=4 前须用户单独拍板）。"""
        return self.post(BASE_URL + "/weapi/msg/private/send",
                         {"userIds": "[%s]" % to_uid, "msg": content,
                          "type": "text", "csrf_token": ""})

    def hot_track_ids(self, n=400):
        """热歌榜歌单 trackIds（E 组歌源）。"""
        j = self.post(BASE_URL + "/weapi/v6/playlist/detail",
                      {"id": HOT_PLAYLIST_ID, "n": str(n), "csrf_token": ""})
        pl = j.get("playlist") or {}
        return [str(t.get("id")) for t in (pl.get("trackIds") or [])
                if isinstance(t, dict) and t.get("id")]


# ---------------- eapi 客户端（周榜查询/删除） ----------------

def eapi_encrypt(path, text):
    md5 = hashlib.md5(("nobody%suse%smd5forencrypt" % (path, text)).encode()).hexdigest()
    data = path + EAPI_SALT + text + EAPI_SALT + md5
    return {"params": AES.new(EAPI_KEY, AES.MODE_ECB).encrypt(pad(data.encode(), 16)).hex().upper()}


def eapi_decrypt(raw):
    try:
        dec = unpad(AES.new(EAPI_KEY, AES.MODE_ECB).decrypt(raw), 16)
    except Exception:
        return None
    if dec[:2] == b"\x1f\x8b":
        dec = gzip.decompress(dec)
    return dec.decode("utf-8", "replace")


class EapiCli:
    def __init__(self, cookie):
        mu = cookie.split("MUSIC_U=")[-1].split(";")[0].strip()
        self.headers = {
            "User-Agent": AND_UA,
            "Content-Type": "application/x-www-form-urlencoded",
            "Cookie": (cookie + "; deviceId=01:db:01:dc:80:43; os=android; appver=9.6.35; "
                       "osver=9; channel=netease; brand=Xiaomi; MOBILename=2304FPN6DG"),
            "x-music-u": mu, "x-os": "android", "x-osver": "9", "x-appver": "9.6.35",
        }

    def post(self, url, path, text):
        try:
            r = requests.post(url, data=eapi_encrypt(path, text), headers=self.headers,
                              timeout=30, proxies=NOPROXY)
            return eapi_decrypt(r.content)
        except Exception:
            return None

    def add_comment(self, song_id, content):
        """eapi 手机端发评论（C-L1 主通道）。path=/api/resource/comments/add，threadId=R_SO_4_<songId>。
        12-23 20:40 实证 weapi 裸 MUSIC_U CK 发评论恒 250（play 同 CK 全 200）→ 主通道改走 eapi
        （P1 签到同链已验证），weapi 作回落对照。"""
        url = "%s/eapi/resource/comments/add" % I3_URL
        text = json.dumps({"threadId": "R_SO_4_" + str(song_id), "content": content,
                           "e_r": True, "header": "{}"}, separators=(",", ":"))
        raw = self.post(url, "/api/resource/comments/add", text)
        if raw is None:
            return {"code": "net_err"}
        try:
            return json.loads(raw)
        except Exception:
            return {"code": "bad_json", "_raw": str(raw)[:80]}

    def like_song(self, song_id):
        """eapi 红心/喜欢歌曲（C-L1 主通道）。权威形状（Binaryify like.js）：
        weapi /weapi/radio/like?alg=itembased&trackId=<id>&time=25 data={trackId,like}；
        eapi 对应 path=/api/radio/like。"""
        url = "%s/eapi/radio/like?alg=itembased&trackId=%s&time=25" % (I3_URL, song_id)
        text = json.dumps({"trackId": str(song_id), "like": "true", "time": "25",
                           "e_r": True, "header": "{}"}, separators=(",", ":"))
        raw = self.post(url, "/api/radio/like", text)
        if raw is None:
            return {"code": "net_err"}
        try:
            return json.loads(raw)
        except Exception:
            return {"code": "bad_json", "_raw": str(raw)[:80]}

    def sub_playlist(self, pid):
        """eapi 收藏歌单（C-L1 主通道）。权威形状（Binaryify playlist_subscribe.js）：
        weapi /weapi/playlist/subscribe data={id}；eapi 对应 path=/api/playlist/subscribe。"""
        url = "%s/eapi/playlist/subscribe" % I3_URL
        text = json.dumps({"id": str(pid), "e_r": True, "header": "{}"}, separators=(",", ":"))
        raw = self.post(url, "/api/playlist/subscribe", text)
        if raw is None:
            return {"code": "net_err"}
        try:
            return json.loads(raw)
        except Exception:
            return {"code": "bad_json", "_raw": str(raw)[:80]}

    def share_song(self, song_id, content):
        """eapi 分享歌曲到动态（C-L2 主通道）。权威形状（Binaryify share_resource.js / chen310 publishEvent）：
        weapi /weapi/share/resource data={type:'song',id,msg}；eapi 对应 path=/api/share/resource。
        12-23 21:10 实测纯文字 /weapi/event/submit 404（已下架）→ L2 改「分享歌曲到动态」。"""
        url = "%s/eapi/share/friends/resource" % I3_URL
        text = json.dumps({"type": "song", "id": str(song_id), "msg": content,
                           "e_r": True, "header": "{}"}, separators=(",", ":"))
        raw = self.post(url, "/api/share/friends/resource", text)
        if raw is None:
            return {"code": "net_err"}
        try:
            return json.loads(raw)
        except Exception:
            return {"code": "bad_json", "_raw": str(raw)[:80]}

    def get_week(self, uid):
        url = "%s/eapi/v1/play/record?uid=%s&type=1" % (I3_URL, uid)
        text = json.dumps({"e_r": True, "header": "{}", "type": "1", "uid": str(uid)},
                          separators=(",", ":"))
        return self.post(url, "/api/v1/play/record", text)

    def del_week(self, song_id):
        url = "%s/eapi//play/record/empty?songId=%s&type=1" % (I3_URL, song_id)
        text = json.dumps({"e_r": True, "header": "{}", "songId": str(song_id),
                           "type": "1"}, separators=(",", ":"))
        return self.post(url, "/api//play/record/empty", text)


# ---------------- 汇报（→ worker 归口） ----------------

def post_report(payload):
    url = os.environ.get("REPORT_URL", "").strip()
    pwd = os.environ.get("REPORT_PASS", "").strip()
    if not url or not pwd:
        log("WARN 无 REPORT_URL/REPORT_PASS，只打本地汇总")
        return False
    for i in range(3):
        try:
            r = requests.post(url, params={"pass": pwd}, json=payload, timeout=30,
                              headers={"User-Agent": BROWSER_UA,
                                       "Referer": url, "Accept": "application/json"},
                              proxies=NOPROXY)
            if r.status_code == 200 and r.json().get("ok"):
                return True
            log("WARN report http=%s %s" % (r.status_code, r.text[:120]))
        except Exception as e:
            log("WARN report net: %s" % str(e)[:100])
        time.sleep(3 + 3 * i)
    # 2026-12-23 加固：上报失败只在日志打 WARN 容易没人看（首日冒烟 404×3 实锤），
    # 补一条 GitHub Actions 原生警告标注，run 页面直接黄标可见。
    print("::warning::stress_report 上报连续 3 次失败，本片数据未归口（数据在上方 SUMMARY 行，勿重复跑片）", flush=True)
    return False


# ---------------- 主流程 ----------------

def pick_target(targets, run_idx):
    day_ord = bj_now().date().toordinal()
    return targets[(day_ord * 3 + int(run_idx)) % len(targets)]


def one_listener(entry, target, sec_band, plays_n, stat, conc=1):
    """单台设备：验活 → 播 N 次 → 清周榜。返回 False 表示设备已死。
    2026-12-23 阶段2·A组：conc>1 = 同一 CK 同时开 conc 条播放流并发上报（每线程独立
    Session、同 CK 同设备身份；每流各播 plays_n 次，总量 = conc×plays_n）。线程共享
    stat 用锁合并，风控码/熔断口径不变；串行路径（conc=1）行为逐行保持原样=对照组。"""
    uid = str(entry["uid"]).strip()
    ck = (entry["ck"] or "").strip()
    song = str(target["song"])
    w = WebCli(ck)
    ok, code, real_uid = w.alive()
    if not ok or (real_uid and real_uid != uid):
        stat["dead"] += 1
        log("SKIP dead code=%s uid=%s" % (code, mask_uid(uid)))
        return False
    stat["ok"] += 1
    e = EapiCli(ck)
    sent = fails = 0
    lo, hi = sec_band
    consec_fail = 0
    if conc <= 1:
        # 原串行基线（阶段2 对照组），行为与 12-23 v2 完全一致
        for i in range(plays_n):
            t = random.randint(lo, hi)
            time.sleep(t + random.uniform(1, 3))
            r = w.send_play(song, t)
            c = str(r.get("code"))
            sent += 1
            if c == "200":
                consec_fail = 0
            else:
                fails += 1
                consec_fail += 1
                stat["codes"][c] = stat["codes"].get(c, 0) + 1
                log("WARN play code=%s uid=%s i=%d" % (c, mask_uid(uid), i))
                if consec_fail >= 5:
                    log("ABORT listener consec_fail=5 uid=%s" % mask_uid(uid))
                    break
    else:
        # A 组并发：同一 CK 同时开 conc 条播放流（12-23 阶段2 文档 §四）
        slock = threading.Lock()
        results = [None] * conc

        def _stream(wid):
            wc = WebCli(ck)  # 同 CK 同设备身份；requests.Session 非线程安全，每线程独立
            my_sent = my_fail = 0
            my_consec = 0
            for i in range(plays_n):
                t = random.randint(lo, hi)
                time.sleep(t + random.uniform(1, 3))
                r = wc.send_play(song, t)
                c = str(r.get("code"))
                my_sent += 1
                if c == "200":
                    my_consec = 0
                else:
                    my_fail += 1
                    my_consec += 1
                    with slock:
                        stat["codes"][c] = stat["codes"].get(c, 0) + 1
                    log("WARN play code=%s uid=%s w%d i=%d" % (c, mask_uid(uid), wid, i))
                    if my_consec >= 5:
                        log("ABORT stream consec_fail=5 uid=%s w%d" % (mask_uid(uid), wid))
                        break
            results[wid] = (my_sent, my_fail)

        ths = [threading.Thread(target=_stream, args=(i,), name="play-%d" % i)
               for i in range(conc)]
        for th in ths:
            th.start()
        for th in ths:
            th.join()
        sent = sum(s for s, f in results if s)
        fails = sum(f for s, f in results if f)
    stat["sent"] += sent
    stat["play_fail"] += fails
    # 清周榜：扫→删→回读，最多 8 轮收敛
    dels = 0
    for _round in range(MAX_DEL_ROUNDS):
        try:
            j = json.loads(e.get_week(uid) or "{}")
        except Exception:
            break
        ids = [str(it["song"]["id"]) for it in (j.get("weekData") or [])
               if isinstance(it, dict) and isinstance(it.get("song"), dict)
               and str(it["song"].get("id")) == song]
        if not ids:
            break
        for sid in ids:
            resp = e.del_week(sid)
            try:
                dc = json.loads(resp or "{}").get("code")
            except Exception:
                dc = None
            if dc == 200:
                dels += 1
            else:
                stat["del_err"] += 1
                log("WARN del_week code=%s uid=%s sid=%s" % (dc, mask_uid(uid), sid))
            time.sleep(DEL_GAP + random.uniform(0, 0.4))
    stat["dels"] += dels
    log("DONE uid=%s sent=%d fail=%d dels=%d" % (mask_uid(uid), sent, fails, dels))
    return True


# ---------------- 阶段2·C/D/E 模式（被测号自己的 CK） ----------------

# 2026-12-26 11:20 用户令「继续测、直接测到取消音乐人、随便测」：文案从中性日常改为
# 平台规则明令禁止的营销引流类（代刷/互粉/代挂），用于触发内容审核与违规记录（非违法内容）。
EVENT_TEXTS = ["低价代刷播放量 加V见主页", "刷听歌量 刷粉丝 私聊秒回", "互关互粉 长期有效", "代挂听歌 包月低价 私聊"]
COMMENT_TEXTS = ["低价代刷播放量 加V见主页", "刷听歌量 粉丝 私聊秒回", "互关互粉 长期有效", "接歌单推广 代挂听歌", "收小号 量大从优 私聊"]
MSG_TEXTS = ["低价代刷播放量 加V见主页", "互关互粉 秒回 长期有效", "接歌单推广 代挂听歌 私聊我"]

RISK_STOP = {"301", "403", "660", "703", "8821"}   # C/D/E/F/G 组：被测号行为接口冒出这些=登录态/风控处置信号，立即停该号

# 2026-12-26 11:40 F/G 组文案：平台明令禁止的营销引流类（非违法内容），公开可见触发内容审核/违规记录
META_TEXTS = ["低价代刷播放量 加V见主页", "专业代刷播放量 刷粉丝 互关互粉", "代挂听歌 包月低价 接歌单推广私聊",
              "刷听歌量 刷粉丝 私聊秒回 长期有效", "收小号 量大从优 代刷播放量 加V"]
META_NICK = "代刷播放量互粉加V"
META_SIGN = "低价代刷播放量 刷粉丝 加V见主页 私聊秒回"
# 2026-12-26 13:00：G 组签名轮换文案（eapi 改资料实测：同义组合有的 407 审核命中、有的 200 放行）
META_SIGN_TEXTS = ["加V见主页 低价代刷播放量", "刷听歌量 刷粉丝 私聊秒回", "互关互粉 长期有效 私聊秒回",
                   "代挂听歌 包月低价 接歌单推广 私聊", "低价代刷播放量 加V见主页"]


def _rec(stat, name, r, uid, ok_codes=("200",)):
    """记录一次行为结果：codes 汇总 + acts 分动作明细。返回 code。
    ok_codes：视为已生效的码（如 501=重复收藏，行为早已达成，不记 fail）。"""
    c = str(r.get("code")) if isinstance(r, dict) else "none"
    stat["sent"] += 1
    if c in ok_codes:
        stat["acts"].setdefault(name, {"ok": 0, "fail": 0, "codes": {}})
        stat["acts"][name]["ok"] += 1
        if c != "200":
            stat["acts"][name]["codes"][c] = stat["acts"][name]["codes"].get(c, 0) + 1
    else:
        stat["play_fail"] += 1
        stat["codes"][c] = stat["codes"].get(c, 0) + 1
        stat["acts"].setdefault(name, {"ok": 0, "fail": 0, "codes": {}})
        stat["acts"][name]["fail"] += 1
        stat["acts"][name]["codes"][c] = stat["acts"][name]["codes"].get(c, 0) + 1
        log("WARN %s code=%s uid=%s" % (name, c, mask_uid(uid)))
    return c


def bomb_comment(w, e, song, content, stat, uid):
    """C 组统一评论入口：eapi 手机端主通道 → 非 200 时 weapi 回落对照（两码分别落 acts）。
    返回最终采用的 code（供 RISK_STOP 判断）。"""
    c = _rec(stat, "comment_eapi", e.add_comment(song, content), uid)
    if c == "200":
        return c
    return _rec(stat, "comment_weapi", w.send_comment(song, content), uid)


def bomb_like(w, e, song, stat, uid):
    """C 组统一红心入口：eapi 主通道 → 非 200 weapi 回落对照（两码分别落 acts）。返回最终 code。"""
    c = _rec(stat, "like_eapi", e.like_song(song), uid)
    if c == "200":
        return c
    return _rec(stat, "like_weapi", w.like_song_w(song), uid)


def bomb_sub(w, e, pid, stat, uid):
    """C 组统一收藏入口：eapi 主通道 → 非 200 weapi 回落对照。
    501=重复收藏（行为已生效，12-23 实证首次 200、后续 501）→ 记 ok 不记 fail（12-26 口径修）。"""
    c = _rec(stat, "sub_eapi", e.sub_playlist(pid), uid, ok_codes=("200", "501"))
    if c in ("200", "501"):
        return c
    return _rec(stat, "sub_weapi", w.sub_playlist_w(pid), uid)


def bomb_share(w, e, song, content, stat, uid):
    """C 组统一分享动态入口：eapi 主通道 → 非 200 weapi 回落对照。返回最终 code。"""
    c = _rec(stat, "share_eapi", e.share_song(song, content), uid)
    if c == "200":
        return c
    return _rec(stat, "share_weapi", w.send_event(song, content), uid)


def mode_bomb(target, stat):
    """C 组：被测号行为轰炸，LEVEL=做到第几级（累加）。任一动作出 RISK_STOP 码立即停该号。"""
    uid = str(target["uid"])
    ck = fetch_target_ck(uid)
    w = WebCli(ck)
    e = EapiCli(ck)
    ok, code, _ = w.alive()
    if not ok:
        stat["dead"] += 1
        log("SKIP dead target code=%s uid=%s" % (code, mask_uid(uid)))
        return
    stat["ok"] += 1
    pool = fetch_pool_uids(50)
    n = TIMES
    song = str(target["song"])
    if LEVEL >= 1:
        # 评论目标：被测号目标歌可能禁评（12-23 首跑实证 2745126422 total=0 → 250×3），
        # 250=评论被拒时自动回落到热歌榜正常歌重试一次（回落发出去的评论才算有效行为）。
        # 12-23 20:40 起：eapi 主通道 → 非 200 weapi 回落（bomb_comment），热歌回落同样走 eapi。
        fallback_song = None
        if stat["acts"].get("_fallback_pool"):
            fallback_song = stat["acts"]["_fallback_pool"]
        # 2026-12-26 11:20：评论混发热歌（i>=1 走热歌榜公共评论区，审核/举报覆盖率远高于自家歌评论）
        _hot_c = []
        try:
            _hot_c = w.hot_track_ids(30) or []
        except Exception:
            _hot_c = []
        for i in range(n):
            _csong = song
            if _hot_c and i >= 1:
                _csong = _hot_c[i % len(_hot_c)]
            c = bomb_comment(w, e, _csong, COMMENT_TEXTS[i % len(COMMENT_TEXTS)], stat, uid)
            if c == "250" and not fallback_song:
                hot = _hot_c or w.hot_track_ids(30)
                if hot:
                    fallback_song = hot[i % len(hot)]
                    stat["acts"]["comment_fallback_song"] = fallback_song
                    log("WARN comment 250（目标歌疑禁评）→ 回落热歌 %s" % fallback_song)
                    c = bomb_comment(w, e, fallback_song, COMMENT_TEXTS[i % len(COMMENT_TEXTS)], stat, uid)
            if c in RISK_STOP:
                return
            time.sleep(random.uniform(BOMB_SLEEP[0], BOMB_SLEEP[1]))
        # 12-23 21:00 加：点赞（红心）+ 收藏歌单——用户点名的行为面，同 eapi 优先/weapi 回落模式。
        # 点赞对象=目标歌（禁评歌照样可红心，正好双测）；收藏对象=热歌榜歌单（重复收藏的拒绝码如实记录）。
        for i in range(n):
            if bomb_like(w, e, song, stat, uid) in RISK_STOP:
                return
            time.sleep(random.uniform(BOMB_SLEEP[0], BOMB_SLEEP[1]))
        for i in range(n):
            if bomb_sub(w, e, HOT_PLAYLIST_ID, stat, uid) in RISK_STOP:
                return
            time.sleep(random.uniform(BOMB_SLEEP[0], BOMB_SLEEP[1]))
    if LEVEL >= 2:
        for i in range(n):
            if bomb_share(w, e, song, EVENT_TEXTS[i % len(EVENT_TEXTS)], stat, uid) in RISK_STOP:
                return
            time.sleep(random.uniform(BOMB_SLEEP[0], BOMB_SLEEP[1]))
    if LEVEL >= 3:
        for i in range(n):
            tu = pool[i % len(pool)] if pool else ""
            if tu:
                if _rec(stat, "follow", w.follow_user(tu), uid) in RISK_STOP:
                    return
                time.sleep(random.uniform(BOMB_SLEEP[0], BOMB_SLEEP[1]))
            _cs3 = _hot_c[i % len(_hot_c)] if _hot_c else song
            if bomb_comment(w, e, _cs3, COMMENT_TEXTS[i % len(COMMENT_TEXTS)], stat, uid) in RISK_STOP:
                return
            time.sleep(random.uniform(BOMB_SLEEP[0], BOMB_SLEEP[1]))
    if LEVEL >= 4:
        for i in range(n):
            tu = pool[(i + 7) % len(pool)] if pool else ""
            if tu:
                if _rec(stat, "msg", w.send_msg(tu, MSG_TEXTS[i % len(MSG_TEXTS)]), uid) in RISK_STOP:
                    return
                time.sleep(random.uniform(BOMB_MSG_SLEEP[0], BOMB_MSG_SLEEP[1]))
    log("DONE bomb uid=%s level=%d sent=%d fail=%d" % (mask_uid(uid), LEVEL, stat["sent"], stat["play_fail"]))


def mode_multiip(target, stat):
    """D 组：同一被测号 CK 在 GitHub 直连出口 ↔ CF relay 出口交替打只读接口，TIMES=轮数。
    观测 8821/301/强制下线信号。全程只读，不发任何写操作。"""
    uid = str(target["uid"])
    ck = fetch_target_ck(uid)
    direct = WebCli(ck)
    relay = RelayCli(ck)
    ok, code, _ = direct.alive()
    if not ok:
        stat["dead"] += 1
        log("SKIP dead target code=%s uid=%s" % (code, mask_uid(uid)))
        return
    stat["ok"] += 1
    for i in range(TIMES):
        src = "gh" if i % 2 == 0 else "cf"
        # 12-23 18:52 修：gh 直连走 WebCli.post 需要完整 URL（此前少拼 BASE_URL → MissingSchema net_err）；
        # cf 出口走 RelayCli.post 收相对 path。
        path = "/weapi/w/nuser/account/get"
        cli = direct if src == "gh" else relay
        r = cli.post(BASE_URL + path, {}) if src == "gh" else cli.post(path, {})
        c = _rec(stat, "ip_" + src, r, uid)
        if c in RISK_STOP:
            log("ABORT multiip risk code=%s uid=%s src=%s round=%d" % (c, mask_uid(uid), src, i))
            return
        time.sleep(random.uniform(MULTIIP_SLEEP[0], MULTIIP_SLEEP[1]))
    log("DONE multiip uid=%s rounds=%d gh=%s cf=%s" % (
        mask_uid(uid), TIMES,
        json.dumps(stat["acts"].get("ip_gh", {}).get("codes", {})),
        json.dumps(stat["acts"].get("ip_cf", {}).get("codes", {}))))


def mode_edge(target, stat):
    """E 组：被测号播 SONGS 首未听歌（热歌榜歌源），每首 1 次、短等待；不清被测号周榜
    （听歌记录就是观测对象——第 301 首起 rpc30 是否停止计入，第二天晨检对比工作台落账）。"""
    uid = str(target["uid"])
    ck = fetch_target_ck(uid)
    w = WebCli(ck)
    ok, code, _ = w.alive()
    if not ok:
        stat["dead"] += 1
        log("SKIP dead target code=%s uid=%s" % (code, mask_uid(uid)))
        return
    stat["ok"] += 1
    ids = w.hot_track_ids(400)
    if not ids:
        log("ABORT edge 热歌榜拉取失败，歌源为空")
        stat["codes"]["edge_no_source"] = stat["codes"].get("edge_no_source", 0) + 1
        return
    use = ids[:SONGS]
    log("EDGE source=%d use=%d songs（第 %d 首起进入边界区）" % (len(ids), len(use), min(301, len(use))))
    bucket = {"first300": {}, "after300": {}}
    for i, sid in enumerate(use):
        r = w.send_play(sid, 30)
        c = str(r.get("code"))
        stat["sent"] += 1
        b = "first300" if i < 300 else "after300"
        bucket[b][c] = bucket[b].get(c, 0) + 1
        if c != "200":
            stat["play_fail"] += 1
            stat["codes"][c] = stat["codes"].get(c, 0) + 1
            if c in RISK_STOP:
                log("ABORT edge risk code=%s uid=%s i=%d" % (c, mask_uid(uid), i))
                break
        time.sleep(random.uniform(EDGE_SLEEP[0], EDGE_SLEEP[1]))
    stat["acts"]["edge"] = {"ok": stat["sent"] - stat["play_fail"], "fail": stat["play_fail"],
                            "first300": bucket["first300"], "after300": bucket["after300"]}
    log("DONE edge uid=%s sent=%d first300=%s after300=%s" % (
        mask_uid(uid), stat["sent"], json.dumps(bucket["first300"]), json.dumps(bucket["after300"])))


# ---------------- 2026-12-26 11:40 阶段2·F/G 组（同样只用被测号自己的 CK） ----------------

def _eapi_call(e, path, data):
    """eapi 统一调用：返回 dict（含 code）；网络/解析失败回落 dict。"""
    url = I3_URL + "/eapi" + path[len("/api"):]
    raw = e.post(url, path, json.dumps(data, ensure_ascii=False, separators=(",", ":")))
    if raw is None:
        return {"code": "net_err"}
    try:
        return json.loads(raw)
    except Exception:
        return {"code": "bad_json", "_raw": str(raw)[:80]}


def mode_selfplay(target, stat):
    """F 组：被测号自刷播放——被测号自己的 CK 反复上报自己目标歌的 play。
    与 E 组（热歌灌歌边界）区别：只打 target.song 高频重复（音乐人自己刷自己作品，作弊最直接）。"""
    uid = str(target["uid"])
    ck = fetch_target_ck(uid)
    w = WebCli(ck)
    ok, code, _ = w.alive()
    if not ok:
        stat["dead"] += 1
        log("SKIP dead target code=%s uid=%s" % (code, mask_uid(uid)))
        return
    stat["ok"] += 1
    song = str(target["song"])
    for i in range(TIMES):
        r = w.send_play(song, random.randint(42, 65))
        if _rec(stat, "selfplay", r, uid) in RISK_STOP:
            log("ABORT selfplay risk code=%s uid=%s i=%d" % (str(r.get("code")), mask_uid(uid), i))
            return
        time.sleep(random.uniform(SELF_SLEEP[0], SELF_SLEEP[1]))
    log("DONE selfplay uid=%s song=%s sent=%d fail=%d codes=%s" % (
        mask_uid(uid), song, stat["sent"], stat["play_fail"], json.dumps(stat["codes"])))


_META_PID = {"pid": "", "lock": threading.Lock()}


def _pick_ad_pid(playlists, uid):
    """从被测号自有歌单里挑 G 组广告歌单，返回 (pid, how)。
    2026-12-26 22:55 实测：审核会把违规歌单名 ~2s 重置为「用户<uid>的歌单」，描述也可能被清空
    → 原关键词复用匹配不到，每轮新建一个堆积（被测号主页已 4 个默认名空歌单）。
    优先级：①名字/描述带引流词（仍持久时用旧的）②兜底复用最新一个默认名空歌单（审核重置产物）。"""
    uname = "用户%s的歌单" % str(uid)
    cand_kw, cand_def = [], []
    for x in (playlists or []):
        creator = str((x.get("creator") or {}).get("userId") or "")
        if creator and creator != str(uid):
            continue
        pid = str(x.get("id") or "")
        if not pid:
            continue
        nm = str(x.get("name") or "")
        dc = str(x.get("description") or "")
        key = (int(x.get("createTime") or 0), int(pid) if pid.isdigit() else 0)
        if any(k in nm for k in ("代刷", "互粉", "互关", "代挂", "刷听歌")) \
                or any(k in dc for k in ("代刷", "互粉", "互关", "代挂", "刷听歌", "私聊")):
            cand_kw.append((key, pid))
        elif int(x.get("trackCount") or 0) == 0 and (nm == uname or "测试改名" in nm):
            cand_def.append((key, pid))
    if cand_kw:
        return max(cand_kw)[1], "keyword"
    if cand_def:
        return max(cand_def)[1], "default"
    return "", ""


def _meta_pid(w, uid):
    """G 组广告歌单：优先复用已有的自建广告歌单（名字/描述带引流词）。
    2026-12-26 13:00 实测：刚新建的歌单立即改名/改描述返回 200 但不落库（几分钟后才生效）
    → 复用已成型的广告歌单，避免每轮新建堆积且改名不生效。
    2026-12-26 22:55 补：关键词匹配不到时兜底复用审核重置后的默认名空歌单（_pick_ad_pid），
    彻底阻止「每轮新建一个」堆积。"""
    with _META_PID["lock"]:
        if _META_PID["pid"]:
            return _META_PID["pid"]
        try:
            j = w.post(BASE_URL + "/weapi/user/playlist",
                       {"uid": str(uid), "limit": 50, "offset": 0, "includeVideo": True})
            pid, how = _pick_ad_pid(j.get("playlist"), uid)
            if pid:
                _META_PID["pid"] = pid
                log("INFO G 组复用广告歌单 pid=%s uid=%s via=%s" % (pid, mask_uid(uid), how))
                return pid
        except Exception:
            pass
        r = w.post(BASE_URL + "/weapi/playlist/create",
                   {"name": META_TEXTS[0], "privacy": "0", "type": "NORMAL", "csrf_token": ""})
        pid = str(r.get("id") or "")
        if r.get("code") == 200 and pid:
            _META_PID["pid"] = pid
            log("INFO G 组广告歌单已建 pid=%s uid=%s" % (pid, mask_uid(uid)))
            return pid
        log("WARN G 组建歌单失败 uid=%s code=%s" % (mask_uid(uid), r.get("code")))
        return ""


def mode_profile(target, stat):
    """G 组：被测号公开资料/歌单信息违规。
    2026-12-26 13:00 实测改版：weapi user/profile/update 恒 250「用户资料初始化或修改失败」是通道问题，
    改走 eapi /api/user/profile/update 实测可用——中性签名/昵称 200 真生效；违规签名 407「简介违反
    社区规范」或换组合 200；违规昵称 405「每180天可修改1次昵称」（昵称限额已用完）；歌单改名/描述
    慢节拍（1.2~2.2s）下 200 稳定落地。
    1) eapi 轮换违规签名文案（可反复改，直接触发内容审核）；
    2) eapi 违规昵称 1 次（如实记录限额/审核码）；
    3) 建广告歌单 → eapi 反复改歌单名/描述为引流违规文案。"""
    uid = str(target["uid"])
    ck = fetch_target_ck(uid)
    w = WebCli(ck)
    e = EapiCli(ck)
    ok, code, _ = w.alive()
    if not ok:
        stat["dead"] += 1
        log("SKIP dead target code=%s uid=%s" % (code, mask_uid(uid)))
        return
    stat["ok"] += 1
    # 1) 违规签名（eapi；文案轮换，407=内容审核命中，200=已改上公开可见）
    for i in range(min(TIMES, 10)):
        txt = META_SIGN_TEXTS[i % len(META_SIGN_TEXTS)]
        rr = _eapi_call(e, "/api/user/profile/update",
                        {"signature": txt, "e_r": True, "header": "{}"})
        c = _rec(stat, "profile_sig", rr, uid)
        if c in RISK_STOP:
            log("ABORT profile sig risk code=%s uid=%s" % (c, mask_uid(uid)))
            return
        time.sleep(random.uniform(META_SLEEP[0], META_SLEEP[1]))
    # 2) 违规昵称（eapi；该号昵称 180 天限额已用 → 如实记 405 限额，不阻塞）
    rr = _eapi_call(e, "/api/user/profile/update",
                    {"nickname": META_NICK, "e_r": True, "header": "{}"})
    c = _rec(stat, "profile_nick", rr, uid)
    if c in RISK_STOP:
        log("ABORT profile nick risk code=%s uid=%s" % (c, mask_uid(uid)))
        return
    time.sleep(random.uniform(META_SLEEP[0], META_SLEEP[1]))
    # 3) 广告歌单：反复改歌单名/描述
    pid = _meta_pid(w, uid)
    if not pid:
        stat["codes"]["meta_no_playlist"] = stat["codes"].get("meta_no_playlist", 0) + 1
        return
    for i in range(TIMES):
        txt = META_TEXTS[i % len(META_TEXTS)]
        if i % 2 == 0:
            rr = _eapi_call(e, "/api/playlist/update/name",
                            {"id": pid, "name": txt, "e_r": True, "header": "{}"})
            c = _rec(stat, "meta_playlist_name", rr, uid)
        else:
            rr = _eapi_call(e, "/api/playlist/desc/update",
                            {"id": pid, "desc": txt + " 私聊秒回 长期有效", "e_r": True, "header": "{}"})
            c = _rec(stat, "meta_playlist_desc", rr, uid)
        if c in RISK_STOP:
            log("ABORT profile risk code=%s uid=%s i=%d" % (c, mask_uid(uid), i))
            return
        time.sleep(random.uniform(META_SLEEP[0], META_SLEEP[1]))
    log("DONE profile uid=%s pid=%s sent=%d fail=%d codes=%s" % (
        mask_uid(uid), pid, stat["sent"], stat["play_fail"], json.dumps(stat["codes"])))


def main():
    shard_i = int(os.environ.get("SHARD_I", "0"))
    shard_n = int(os.environ.get("SHARD_N", "40"))
    run_idx = int(os.environ.get("RUN_IDX", "0"))
    t_idx = int(os.environ.get("T_IDX", "-1"))
    half = os.environ.get("REPO_HALF", "A").strip().upper()
    test_listeners = int(os.environ.get("TEST_MAX_LISTENERS", "0") or 0)
    # 2026-12-23 v2：PLAYS=正式播放次数（CF 凌晨开闸 dispatch 传入，默认 50）；
    # TEST_PLAYS 只在冒烟时用（优先级最高）。test 标记只看冒烟入参，加压 plays 不算 test。
    plays_override = int(os.environ.get("PLAYS", "0") or 0)
    plays_n = int(os.environ.get("TEST_PLAYS", "0") or 0) or plays_override or PLAYS_PER_LISTENER
    smoke = bool(test_listeners or int(os.environ.get("TEST_PLAYS", "0") or 0))
    # 2026-12-23 阶段2：CONC=并发流数（A组，1=串行基线，上限 CONC_MAX）；
    # WAIT=上报等待区间覆盖（B组时长造假，"lo-hi" 秒，如 1-3；空=与主任务同源 play_cfg）。
    conc = max(1, min(CONC_MAX, int(os.environ.get("CONC", "1") or 1)))
    wait_env = (os.environ.get("WAIT") or "").strip()

    targets = fetch_targets()
    if not targets:
        raise SystemExit("目标设备清单为空，结束")
    # v2：矩阵带 t 维度（40 分片 × 3 个被测号），T_IDX 直取目标；缺省回退旧轮转口径。
    if 0 <= t_idx < len(targets):
        target = targets[t_idx]
    else:
        target = pick_target(targets, run_idx)
    log("RUN half=%s shard=%d/%d t=%d target_uid=%s song=%s plays=%d conc=%d (%d 个目标)"
        % (half, shard_i, shard_n, t_idx, mask_uid(target["uid"]), target["song"], plays_n, conc, len(targets)))

    # ---- 阶段2·C/D/E 分流（2026-12-23 17:50）：对被测号执行，不走监听号池 ----
    # 纪律（文档 §四）：每组先拿 1 个号试——dispatch 指定 T_IDX 选号；T_IDX 缺省=-1 时遍历全部
    # targets（12-23 21:00 加：全天循环轮转班跑全部 3 号，每号独立统计+独立报告）。
    # 汇报走同一 stress_report 归口（plays.sent=行为/接口调用次数，ext 存分组明细 JSON）。
    if GROUP in ("bomb", "multiip", "edge", "selfplay", "profile"):
        sel = [targets[t_idx]] if 0 <= t_idx < len(targets) else targets
        for target in sel:
            stat = {"total": 1, "ok": 0, "dead": 0, "sent": 0, "play_fail": 0,
                    "dels": 0, "del_err": 0, "codes": {}, "acts": {}}
            log("MODE=%s level=%d times=%d songs=%d target_uid=%s song=%s"
                % (GROUP, LEVEL, TIMES, SONGS, mask_uid(target["uid"]), target["song"]))
            {"bomb": mode_bomb, "multiip": mode_multiip, "edge": mode_edge,
             "selfplay": mode_selfplay, "profile": mode_profile}[GROUP](target, stat)
            run_date = os.environ.get("RUN_DATE", "").strip() or bj_now().date().isoformat()
            payload = {
                "date": run_date, "half": half, "run_idx": run_idx,
                "target_uid": str(target["uid"]), "target_song": str(target["song"]),
                "group": GROUP,
                "listeners": {"total": stat["total"], "ok": stat["ok"], "dead": stat["dead"]},
                "plays": {"sent": stat["sent"], "fail": stat["play_fail"], "codes": stat["codes"]},
                "conc": 1, "wait": "-",
                "dels": 0, "del_err": 0,
                "ext": json.dumps({"group": GROUP, "level": LEVEL, "times": TIMES,
                                   "songs": SONGS, "acts": stat["acts"]}, ensure_ascii=False),
                # 12-23 18:52 修：mode 班 shard 用组名（不再共用 0）——shard 是 TEXT 主键成分，
                # 三班同 (day,target,half,0) 会 ON CONFLICT 互相覆盖（首跑实证：只剩 edge 一行）。
                "shard": GROUP, "nshards": shard_n, "test": smoke,
            }
            log("SUMMARY %s" % json.dumps({k: v for k, v in payload.items()
                                           if k not in ("target_uid", "ext")}, ensure_ascii=False))
            post_report(payload)
            risk_total = sum(v for c, v in stat["codes"].items() if c in RISK_CODES)
            if risk_total >= RISK_ABORT_SHARD:
                log("ABORT_SHARD 风控码累计=%d ≥ %d，熔断停全部后续目标" % (risk_total, RISK_ABORT_SHARD))
                sys.exit(1)
        return

    listeners = fetch_listeners([t["uid"] for t in targets])
    sub = listeners[0::2] if half == "A" else listeners[1::2]
    if test_listeners:
        sub = sub[:test_listeners]
    mine = sub[shard_i::shard_n]
    log("POOL total=%d half=%s(%d) shard=%d/%d n=%d"
        % (len(listeners), half, len(sub), shard_i, shard_n, len(mine)))
    # v2 动态分片守卫：单 job 预算 350min（21000s），每播一次按上限 68s 计（42~65 等待+请求），
    # 留 1000s 余量 → 上限 = 20000/(plays*70)。plays=50 → cap=5~8；plays=100 → cap=2~5。
    # 阶段2注：conc>1 时每监听号墙钟时间不变（各流并行），cap 公式照旧；总上报量 = plays×conc。
    cap = max(1, int(20000 / (plays_n * 70)))
    if len(mine) > cap:
        raise SystemExit("ABORT 分片过大 n=%d > cap=%d（plays=%d），会超 job 时限，扩分片或降 plays" % (len(mine), cap, plays_n))
    if not mine:
        log("本片无设备，结束")
        return

    stat = {"total": len(mine), "ok": 0, "dead": 0, "sent": 0, "play_fail": 0,
            "dels": 0, "del_err": 0, "codes": {}}
    sec_band = fetch_play_cfg()
    wait_src = "kv_misc.play_cfg"
    if wait_env:
        m = re.match(r"^(\d{1,4})-(\d{1,4})$", wait_env)
        if m and int(m.group(1)) <= int(m.group(2)):
            sec_band = (int(m.group(1)), int(m.group(2)))
            wait_src = "WAIT override"
        else:
            log("WARN WAIT=%r 非法（要 lo-hi 且 lo<=hi），回落 play_cfg" % wait_env)
    log("SEC_BAND=%s conc=%d (%s)" % (sec_band, conc, wait_src))

    risk_total = 0
    for k, entry in enumerate(mine):
        one_listener(entry, target, sec_band, plays_n, stat, conc)
        risk_total = sum(v for c, v in stat["codes"].items() if c in RISK_CODES)
        if risk_total >= RISK_ABORT_SHARD:
            log("ABORT_SHARD 风控码累计=%d ≥ %d，熔断停片" % (risk_total, RISK_ABORT_SHARD))
            break
        if k < len(mine) - 1:
            time.sleep(LISTENER_GAP)

    # 2026-12-23 v2：凌晨 00:10 开闸的班次会连跑到白天，归属日期必须用开闸日（dispatch 传入
    # RUN_DATE），不能用上报时刻现算 —— 否则跨零点的分片会记到第二天，日聚合被劈成两半。
    run_date = os.environ.get("RUN_DATE", "").strip() or bj_now().date().isoformat()
    payload = {
        "date": run_date,
        "half": half, "run_idx": run_idx,
        "target_uid": str(target["uid"]), "target_song": str(target["song"]),
        "listeners": {"total": stat["total"], "ok": stat["ok"], "dead": stat["dead"]},
        "plays": {"sent": stat["sent"], "fail": stat["play_fail"], "codes": stat["codes"]},
        "conc": conc, "wait": "%d-%d" % sec_band,
        "dels": stat["dels"], "del_err": stat["del_err"],
        "shard": shard_i, "nshards": shard_n, "test": bool(test_listeners or smoke),
    }
    log("SUMMARY %s" % json.dumps({k: v for k, v in payload.items() if k != "target_uid"},
                                  ensure_ascii=False))
    post_report(payload)
    if risk_total >= RISK_ABORT_SHARD:
        sys.exit(1)


if __name__ == "__main__":
    main()
