import io
import os
import re
import sys
import html
import json
import time
import zipfile
import hashlib
import warnings
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo

import matplotlib
matplotlib.use("Agg")

import requests
import numpy as np
import pandas as pd
import yfinance as yf
import mplfinance as mpf
from pypdf import PdfReader

warnings.filterwarnings("ignore")

# ================== CONFIG (FROM GITHUB SECRETS) ==================
IST = ZoneInfo("Asia/Kolkata")
TELEGRAM_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "1057479531").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()

DB_FILE = "alerts_db.json"
UNIVERSE_CACHE = "universe_cache.json"
BHAV_CACHE = "bhavcopy_cache.json"
FO_OI_CACHE = "fo_oi_cache.json"

GEMINI_MODELS = [
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
    "gemini-4-hydrogen",
    "gemini-3.1-flash-lite",
]

BSE_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Referer": "https://www.bseindia.com/corporates/ann.html",
    "Origin": "https://www.bseindia.com",
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
}

WEB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}

CATALYST_KEYWORDS = [
    "order", "award", "contract", "bagged", "letter of award", "loa", "work order",
    "usfda", "fda", "approval", "regulatory", "clearance", "patent",
    "commercial production", "commencement of production", "commissioned", "capacity expansion",
    "acquisition", "acquire", "merger", "joint venture", "strategic partnership", "tie-up",
    "preferential", "warrant", "qualified institutional", "qip", "fund raise",
    "credit rating", "upgrade", "downgrade", "migration", "main board",
    "promoter", "acquisition of shares", "sast", "insider", "open market",
    "financial results", "outcome of board meeting",
    "penalty", "fine", "show cause", "sebi", "income tax", "gst", "raid", "search",
    "resignation", "default", "warning letter", "observation", "oai", "ban",
    "termination", "cancellation", "fire", "accident", "shutdown", "suspension", "pledge"
]

NOISE_KEYWORDS = [
    "trading window", "loss of share certificate", "duplicate share",
    "intimation of schedule of analyst", "investor meet", "audio recording",
    "transcript", "newspaper publication", "compliance certificate",
    "reconciliation of share capital", "voting results", "postal ballot",
    "closure of trading", "grievance", "statement of investor complaints",
    "incorporation of wholly owned subsidiary", "incorporation of subsidiary"
]

LAST_GEMINI_ERROR = ""
_BENCHMARK_CACHE = None


# ================== HELPERS ==================
def sanitize_bc(text):
    return re.sub(r"\bbhav\s*copy\b", "BC", str(text or ""), flags=re.IGNORECASE)


def esc(val):
    return html.escape(sanitize_bc(val))


def md_to_tg_html(text):
    s = html.escape(sanitize_bc(text))
    s = re.sub(r"(?m)^#{1,4}\s+(.+)$", r"<b>\1</b>", s)
    s = re.sub(r"(?m)^---+\s*$", "────────────", s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
    s = re.sub(r"(?<!\*)\*(?!\s)([^*\n]+?)(?<!\s)\*(?!\*)", r"<i>\1</i>", s)
    s = re.sub(r"(?m)^\s*[-*]\s+", "• ", s)
    return s.strip()


def format_notes(notes):
    if isinstance(notes, list):
        cleaned = [f"• {esc(str(n).strip().lstrip('•-* '))}" for n in notes if str(n).strip()]
        return "\n".join(cleaned)
    txt = str(notes or "").strip()
    if txt.startswith("[") and txt.endswith("]"):
        try:
            parsed = json.loads(txt.replace("'", '"'))
            if isinstance(parsed, list):
                return "\n".join([f"• {esc(str(n).strip())}" for n in parsed if str(n).strip()])
        except Exception:
            pass
    return esc(txt)


def norm_name(s):
    s = str(s or "").lower()
    s = re.sub(r"\b(limited|ltd|india|industries|enterprises|corporation|corp|private|pvt)\b", "", s)
    s = re.sub(r"[^a-z0-9]", "", s)
    return s


def load_json(path, default):
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return default


def save_json(path, data):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)


def default_db():
    return {
        "sent_ids": [],
        "sent_sym_days": [],
        "daily_log": [],
        "weekend_buffer": [],
        "recent_scans": {},
        "picks_tracker": [],
    }


def save_scan_leaderboard(db, engine_key, date_str, symbols):
    scans = db.setdefault("recent_scans", {})
    scans[engine_key] = {"date": date_str, "symbols": list(dict.fromkeys([s.upper() for s in symbols]))[:15]}


def extract_price_near(text, ref_cmp, fallback):
    nums = re.findall(r"\d+(?:,\d+)*(?:\.\d+)?", str(text or ""))
    for n in nums:
        try:
            val = float(n.replace(",", ""))
            if ref_cmp * 0.5 <= val <= ref_cmp * 1.8:
                return round(val, 2)
        except Exception:
            continue
    return round(float(fallback), 2)


def fmt_oi_num(val):
    v = float(val or 0)
    sign = "+" if v > 0 else ("-" if v < 0 else "")
    av = abs(v)
    if av >= 1e7:
        return f"{sign}{av / 1e7:.2f}Cr"
    if av >= 1e5:
        return f"{sign}{av / 1e5:.2f}L"
    if av >= 1e3:
        return f"{sign}{av / 1e3:.1f}K"
    return f"{sign}{int(av)}"


def compute_base_win_prob(tech, deliv=None, score=7.0, is_super_pick=False, stage2=None):
    prob = 52.0
    if tech:
        if tech["cmp"] > tech["res_20"]:
            prob += 7.0
        elif tech["cmp"] > tech["ema20"] and tech["ema20"] > tech["ema50"]:
            prob += 5.0
        elif tech["cmp"] < tech["ema50"]:
            prob -= 7.0

        if tech.get("red_vol_trap"):
            prob -= 14.0
        elif tech.get("last_candle_green") and tech["vol_ratio"] >= 1.4:
            prob += 5.0
        elif tech["vol_ratio"] < 0.7:
            prob -= 3.0

        if -2.0 <= tech["runup_5d_pct"] <= 10.0:
            prob += 3.0
        elif tech["runup_5d_pct"] > 15.0:
            prob -= 11.0

        if tech["gap_up_pct"] > 5.0:
            prob -= 9.0
        if tech["avg_turnover_cr"] < 5.0:
            prob -= 7.0

        pa = tech.get("pa", {})
        if pa.get("trendline_bo") or pa.get("asc_triangle") or pa.get("vcp"):
            prob += 4.0
        elif pa.get("rising_tl_support") or pa.get("sr_breakout"):
            prob += 3.0

    if deliv:
        if deliv.get("deliv_qty_ratio", 0) >= 1.5:
            prob += 6.0
        if deliv.get("deliv_pct", 0) >= 50.0:
            prob += 3.0

    if stage2:
        if stage2.get("stage2_confirmed"):
            prob += 5.0
        elif not stage2.get("above_30w_ma"):
            prob -= 5.0
        if stage2.get("red_vol_trap"):
            prob -= 12.0
        if stage2.get("is_loss_making"):
            prob -= 10.0
        elif stage2.get("fundamental_ok"):
            prob += 3.0
        rs_val = stage2.get("rs_3m_pct")
        if rs_val is not None:
            if rs_val >= 5.0:
                prob += 4.0
            elif rs_val <= -5.0:
                prob -= 4.0

    if is_super_pick:
        prob += 4.0

    try:
        prob += (float(score) - 6.5) * 2.8
    except Exception:
        pass

    return int(max(38, min(90, round(prob))))


def compute_short_win_prob(tech, deliv=None, score=7.0, is_super_short=False, stage4=None, fo_oi=None):
    prob = 52.0
    if tech:
        if tech["cmp"] < tech["sup_20"]:
            prob += 7.0
        elif tech["cmp"] < tech["ema20"] and tech["ema20"] < tech["ema50"]:
            prob += 5.0
        elif tech["cmp"] > tech["ema50"]:
            prob -= 8.0

        if not tech.get("last_candle_green") and tech["vol_ratio"] >= 1.4:
            prob += 6.0
        elif tech.get("last_candle_green") and tech["vol_ratio"] >= 1.5:
            prob -= 8.0

        if -10.0 <= tech["runup_5d_pct"] <= 2.0:
            prob += 3.0
        elif tech["runup_5d_pct"] < -15.0:
            prob -= 10.0

        if tech["gap_up_pct"] < -5.0:
            prob -= 8.0
        if tech["avg_turnover_cr"] < 10.0:
            prob -= 5.0

    if deliv:
        if deliv.get("deliv_qty_ratio", 0) >= 1.5:
            prob += 5.0
        if deliv.get("deliv_pct", 0) >= 45.0:
            prob += 3.0

    if stage4:
        if stage4.get("stage4_confirmed"):
            prob += 6.0
        elif stage4.get("above_30w_ma"):
            prob -= 6.0
        if stage4.get("red_vol_ratio", 0) >= 1.3:
            prob += 4.0
        rs_val = stage4.get("rs_3m_pct")
        if rs_val is not None:
            if rs_val <= -5.0:
                prob += 4.0
            elif rs_val >= 5.0:
                prob -= 5.0

    if fo_oi:
        if fo_oi.get("pcr", 1.0) <= 0.80:
            prob += 4.0
        elif fo_oi.get("pcr", 1.0) >= 1.25:
            prob -= 4.0
        ce = fo_oi.get("ce_resistance") or {}
        pe = fo_oi.get("pe_support") or {}
        if "Aggressive" in ce.get("buildup_type", ""):
            prob += 4.0
        if "Unwinding" in pe.get("buildup_type", ""):
            prob += 3.0

    if is_super_short:
        prob += 4.0

    try:
        prob += (float(score) - 6.5) * 2.5
    except Exception:
        pass

    return int(max(40, min(90, round(prob))))


def parse_win_prob(ai_val, fallback):
    m = re.search(r"\d+", str(ai_val or ""))
    if m:
        v = int(m.group(0))
        if 30 <= v <= 95:
            return v
    return int(fallback)


def determine_action_verdict(tech=None, stage2=None, win_prob=70, is_weekly_mode=False):
    reasons = []
    if is_weekly_mode and stage2:
        if stage2.get("red_vol_trap"):
            return "⛔ AVOID (Heavy Red Volume Supply)", min(win_prob, 52), ["Heavy red weekly candle distribution volume"]
        if stage2.get("is_loss_making"):
            return "⛔ AVOID (Loss-Making Fundamentals)", min(win_prob, 55), ["Negative ROE / loss-making bottomline"]
        if stage2.get("dist_ma30_pct", 0) > 22.0:
            reasons.append(f"Stretched +{stage2['dist_ma30_pct']}% above 30W-MA")
            return "⏳ WAIT FOR PULLBACK", min(win_prob, 72), reasons
        pa = stage2.get("pa", {})
        if not stage2.get("base_breakout") and not pa.get("trendline_bo") and not pa.get("asc_triangle"):
            if stage2["cmp"] < stage2["base_high"] * 0.97:
                reasons.append(f"Still below base breakout pivot ₹{stage2['base_high']}")
                return f"⏳ WAIT FOR BREAKOUT (>₹{stage2['base_high']})", min(win_prob, 74), reasons
        return "🟢 BUY ON SETUP", win_prob, []

    if tech:
        if tech.get("red_vol_trap"):
            return "⛔ AVOID / WAIT (Red Distribution Vol)", min(win_prob, 55), ["Latest session printed heavy red volume"]
        if tech.get("runup_5d_pct", 0) > 15.0:
            return "⏳ WAIT FOR PULLBACK", min(win_prob, 68), [f"Already ran up +{tech['runup_5d_pct']}% in 5 days"]
        if tech.get("gap_up_pct", 0) > 5.0:
            return "⏳ WAIT FOR VWAP / 15m RETEST", min(win_prob, 70), [f"Gap-up +{tech['gap_up_pct']}% — avoid 9:15 chase"]
        if tech["cmp"] < tech["ema50"]:
            return "⏳ WAIT / CAUTIOUS (Below 50 EMA)", min(win_prob, 65), ["Trading below 50 EMA medium-term trend"]
    return "🟢 BUY ON SETUP", win_prob, []


def determine_short_action_verdict(tech=None, stage4=None, win_prob=70, is_fno=True, is_weekly_mode=False):
    if is_weekly_mode and stage4:
        if stage4.get("dist_ma30_pct", 0) < -24.0:
            return "⏳ WAIT FOR BOUNCE TO SHORT (Oversold)", min(win_prob, 70), [f"Already stretched {stage4['dist_ma30_pct']}% below 30W-MA"]
        if not is_fno:
            return "⚠️ EXIT HOLDING / AVOID LONG (Non-F&O)", min(win_prob, 72), ["Non-F&O cash stock — avoid overnight short"]
        return "🔴 SELL / SHORT (F&O / PE)", win_prob, []

    if tech:
        if tech.get("runup_5d_pct", 0) < -15.0:
            return "⏳ WAIT FOR BOUNCE TO SHORT", min(win_prob, 66), [f"Already fell {tech['runup_5d_pct']}% in 5 days — short-covering risk"]
        if tech.get("gap_up_pct", 0) < -5.0:
            return "⏳ WAIT FOR VWAP RETEST TO SHORT", min(win_prob, 68), [f"Gap-down {tech['gap_up_pct']}% — avoid 9:15 panic short"]
        if not is_fno:
            return "🔴 INTRADAY SHORT / EXIT HOLDING (Non-F&O)", min(win_prob, 76), ["Cash stock: square-off intraday only (no overnight short)"]
        if tech["cmp"] > tech["ema50"] * 1.03:
            return "⚠️ CAUTIOUS SHORT (Still Above 50 EMA)", min(win_prob, 65), ["Trading above 50 EMA — confirm breakdown before shorting"]
    return ("🔴 SELL / SHORT (F&O / PE)" if is_fno else "🔴 INTRADAY SHORT / EXIT (Non-F&O)"), win_prob, []


def record_pick(db, date_str, symbol, source_type, trade_type, entry, sl, t1, win_prob, note="", side="LONG"):
    tracker = db.setdefault("picks_tracker", [])
    cur_dt = datetime.strptime(date_str, "%Y-%m-%d")
    clean_note = sanitize_bc(note)
    for p in tracker:
        if p.get("symbol") == symbol and p.get("source_type") == source_type:
            same_day = p.get("date") == date_str
            near_monday = False
            if source_type in ("MONDAY_MASTER", "MONDAY_MASTER_SHORT"):
                try:
                    p_dt = datetime.strptime(p.get("date", "2000-01-01"), "%Y-%m-%d")
                    near_monday = abs((cur_dt - p_dt).days) <= 3
                except Exception:
                    pass
            if same_day or near_monday:
                p.update({
                    "date": date_str,
                    "side": side,
                    "trade_type": trade_type,
                    "entry": round(float(entry), 2),
                    "sl": round(float(sl), 2),
                    "t1": round(float(t1), 2),
                    "win_prob": int(win_prob),
                    "note": str(clean_note)[:100],
                })
                return
    tracker.append({
        "date": date_str,
        "symbol": symbol,
        "source_type": source_type,
        "side": side,
        "trade_type": trade_type,
        "entry": round(float(entry), 2),
        "sl": round(float(sl), 2),
        "t1": round(float(t1), 2),
        "win_prob": int(win_prob),
        "note": str(clean_note)[:100],
        "status": "OPEN",
        "exit_pct": 0.0,
        "max_gain_pct": 0.0,
        "last_cmp": round(float(entry), 2),
    })
    db["picks_tracker"] = tracker[-400:]


def send_telegram_text(text):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        print("ERROR: TELEGRAM_BOT_TOKEN or TELEGRAM_CHAT_ID missing!")
        return False
    text = sanitize_bc(text)
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    chunks = []
    cur = ""
    for line in str(text).split("\n"):
        if len(cur) + len(line) + 1 > 3900:
            if cur:
                chunks.append(cur)
            cur = line
        else:
            cur = f"{cur}\n{line}" if cur else line
    if cur:
        chunks.append(cur)

    ok = True
    for chunk in chunks:
        resp = requests.post(
            url,
            data={
                "chat_id": TELEGRAM_CHAT_ID,
                "text": chunk,
                "parse_mode": "HTML",
                "disable_web_page_preview": True,
            },
            timeout=25,
        )
        if resp.status_code != 200:
            print(f"Telegram HTML failed ({resp.status_code}): {resp.text}")
            resp2 = requests.post(
                url,
                data={"chat_id": TELEGRAM_CHAT_ID, "text": re.sub(r"<[^>]+>", "", chunk)},
                timeout=25,
            )
            if resp2.status_code != 200:
                print(f"Telegram plain send failed: {resp2.text}")
                ok = False
    return ok


def send_chart_and_report(image_path, short_caption, full_report):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return False
    if image_path and os.path.exists(image_path):
        url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendPhoto"
        cap = sanitize_bc(short_caption)[:950]
        with open(image_path, "rb") as img:
            resp = requests.post(
                url,
                data={"chat_id": TELEGRAM_CHAT_ID, "caption": cap, "parse_mode": "HTML"},
                files={"photo": img},
                timeout=30,
            )
        if resp.status_code != 200:
            print(f"Telegram photo HTML failed ({resp.status_code}): {resp.text}")
            with open(image_path, "rb") as img:
                requests.post(
                    url,
                    data={"chat_id": TELEGRAM_CHAT_ID, "caption": re.sub(r"<[^>]+>", "", cap)},
                    files={"photo": img},
                    timeout=30,
                )
    if full_report:
        send_telegram_text(full_report)
    return True


# ================== F&O OPTION CHAIN OI ENGINE (SILENT vs AGGRESSIVE) ==================
def _classify_oi_buildup(oi, chg_oi, vol, side):
    prev_oi = max(oi - chg_oi, 1.0)
    pct = (chg_oi / prev_oi) * 100.0
    if pct >= 20.0 or (chg_oi > 0 and vol >= oi * 0.55 and pct >= 12.0):
        return f"🔥 Aggressive {side} Buildup", round(pct, 1)
    if 5.0 <= pct < 20.0:
        return f"🕵️‍♂️ Silent {side} Buildup", round(pct, 1)
    if pct <= -10.0:
        return f"⚡ {side} Unwinding (Short Covering)" if side == "CE" else f"⚠️ {side} Unwinding", round(pct, 1)
    return f"🧱 Steady {side} Wall", round(pct, 1)


def _fetch_single_fo_bhavcopy(dt_obj):
    yyyymmdd = dt_obj.strftime("%Y%m%d")
    urls = [
        f"https://nsearchives.nseindia.com/content/fo/BhavCopy_NSE_FO_0_0_0_{yyyymmdd}_F_0000.csv.zip",
        f"https://archives.nseindia.com/content/fo/BhavCopy_NSE_FO_0_0_0_{yyyymmdd}_F_0000.csv.zip",
    ]
    hdrs = dict(WEB_HEADERS, Referer="https://www.nseindia.com/all-reports-derivatives")
    for url in urls:
        try:
            r = requests.get(url, headers=hdrs, timeout=25)
            if r.status_code == 200 and r.content[:2] == b"PK":
                with zipfile.ZipFile(io.BytesIO(r.content)) as zf:
                    csv_name = next((n for n in zf.namelist() if n.lower().endswith(".csv")), None)
                    if not csv_name:
                        continue
                    with zf.open(csv_name) as cf:
                        df = pd.read_csv(cf, low_memory=False)
                df.columns = [c.strip() for c in df.columns]

                if "TckrSymb" in df.columns and "OptnTp" in df.columns:
                    opt_df = df[df["FinInstrmTp"].astype(str).str.upper().isin(["STO", "OPTSTK"])].copy()
                    opt_df = opt_df[opt_df["OptnTp"].astype(str).str.upper().isin(["CE", "PE"])]
                    if opt_df.empty:
                        return None

                    for col in ["StrkPric", "OpnIntrst", "ChngInOpnIntrst", "TtlTradgVol", "UndrlygPric"]:
                        if col in opt_df.columns:
                            opt_df[col] = pd.to_numeric(opt_df[col], errors="coerce").fillna(0.0)

                    opt_df["TckrSymb"] = opt_df["TckrSymb"].astype(str).str.strip().str.upper()
                    opt_df["OptnTp"] = opt_df["OptnTp"].astype(str).str.strip().str.upper()
                    opt_df["XpryDt"] = opt_df["XpryDt"].astype(str).str.strip()

                    fo_map = {}
                    for sym, grp in opt_df.groupby("TckrSymb"):
                        expiries = sorted(grp["XpryDt"].unique())
                        near_exp = expiries[0]
                        sub = grp[grp["XpryDt"] == near_exp]

                        ce_rows = sub[sub["OptnTp"] == "CE"]
                        pe_rows = sub[sub["OptnTp"] == "PE"]
                        tot_ce_oi = float(ce_rows["OpnIntrst"].sum())
                        tot_pe_oi = float(pe_rows["OpnIntrst"].sum())
                        if tot_ce_oi <= 0 and tot_pe_oi <= 0:
                            continue

                        pcr = round(tot_pe_oi / tot_ce_oi, 2) if tot_ce_oi > 0 else 1.0
                        spot = float(sub["UndrlygPric"].iloc[0]) if "UndrlygPric" in sub.columns else 0.0

                        def pack_strikes(rdf):
                            out = []
                            for _, rw in rdf.iterrows():
                                oi = float(rw["OpnIntrst"])
                                choi = float(rw["ChngInOpnIntrst"])
                                if oi <= 0 and choi == 0:
                                    continue
                                out.append({
                                    "k": round(float(rw["StrkPric"]), 2),
                                    "oi": int(oi),
                                    "choi": int(choi),
                                    "v": int(rw["TtlTradgVol"]),
                                })
                            return out

                        fo_map[sym] = {
                            "exp": near_exp,
                            "spot": round(spot, 2),
                            "pcr": pcr,
                            "ce": pack_strikes(ce_rows),
                            "pe": pack_strikes(pe_rows),
                        }
                    if fo_map:
                        print(f"F&O Option Chain loaded ({dt_obj.strftime('%Y-%m-%d')}): {len(fo_map)} F&O stocks")
                        return fo_map
        except Exception as e:
            print(f"F&O OI fetch warning ({yyyymmdd}): {e}")
    return None


def update_fo_oi_cache():
    cache = load_json(FO_OI_CACHE, {})
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")

    if cache.get("date") == today_key and len(cache.get("stocks", {})) > 50:
        return cache
    if cache.get("date") and len(cache.get("stocks", {})) > 50:
        try:
            cached_dt = datetime.strptime(cache["date"], "%Y-%m-%d").replace(tzinfo=IST)
            if now.weekday() >= 5 and (now - cached_dt).days <= 3:
                return cache
            if now.weekday() < 5 and (now.hour < 18 or (now.hour == 18 and now.minute < 30)) and (now - cached_dt).days <= 1:
                return cache
        except Exception:
            pass

    for back in range(0, 10):
        dt = now - timedelta(days=back)
        if dt.weekday() >= 5:
            continue
        if back == 0 and (now.hour < 18 or (now.hour == 18 and now.minute < 30)):
            continue
        date_key = dt.strftime("%Y-%m-%d")
        if cache.get("date") == date_key and len(cache.get("stocks", {})) > 50:
            return cache
        fo_map = _fetch_single_fo_bhavcopy(dt)
        if fo_map:
            new_cache = {"date": date_key, "updated_at": now.isoformat(), "stocks": fo_map}
            save_json(FO_OI_CACHE, new_cache)
            return new_cache
        time.sleep(0.3)

    return cache


def get_symbol_fo_oi_summary(symbol, cmp, fo_cache=None):
    if fo_cache is None:
        fo_cache = load_json(FO_OI_CACHE, {})
    rec = fo_cache.get("stocks", {}).get(symbol.upper())
    if not rec:
        return None

    ref_p = float(cmp or rec.get("spot") or 0)
    if ref_p <= 0:
        return None

    def pick_best_strike(rows, side):
        if not rows:
            return None
        near = [r for r in rows if ref_p * 0.85 <= r["k"] <= ref_p * 1.15]
        if side == "PE":
            pref = [r for r in near if r["k"] <= ref_p * 1.03] or near or rows
        else:
            pref = [r for r in near if r["k"] >= ref_p * 0.97] or near or rows

        wall = max(pref, key=lambda x: x["oi"])
        pos_adds = [r for r in pref if r["choi"] > 0]
        top_add = max(pos_adds, key=lambda x: x["choi"]) if pos_adds else wall

        chosen = top_add if (top_add["oi"] >= wall["oi"] * 0.40 and top_add["choi"] > 0) else wall
        label, pct_chg = _classify_oi_buildup(chosen["oi"], chosen["choi"], chosen["v"], side)
        strike_str = f"₹{int(chosen['k'])}" if chosen["k"] == int(chosen["k"]) else f"₹{chosen['k']}"
        return {
            "strike": chosen["k"],
            "strike_str": strike_str,
            "oi": chosen["oi"],
            "chg_oi": chosen["choi"],
            "pct_chg": pct_chg,
            "buildup_type": label,
        }

    pe_best = pick_best_strike(rec.get("pe", []), "PE")
    ce_best = pick_best_strike(rec.get("ce", []), "CE")
    pcr = float(rec.get("pcr", 1.0))
    pcr_mood = "Bullish" if pcr >= 1.1 else ("Bearish" if pcr <= 0.75 else "Neutral")

    return {
        "fo_date": fo_cache.get("date", ""),
        "expiry": rec.get("exp", ""),
        "pcr": pcr,
        "pcr_mood": pcr_mood,
        "pe_support": pe_best,
        "ce_resistance": ce_best,
    }


def format_fo_oi_line(fo_oi):
    if not fo_oi:
        return ""
    lines = [
        f"⛓️ <b>F&amp;O Option Chain OI ({esc(fo_oi['expiry'])} | PCR: {fo_oi['pcr']} — {esc(fo_oi['pcr_mood'])}):</b>"
    ]
    pe = fo_oi.get("pe_support")
    ce = fo_oi.get("ce_resistance")
    if pe:
        lines.append(
            f"   • <b>PE Support:</b> {esc(pe['strike_str'])} PE "
            f"({fmt_oi_num(pe['chg_oi'])} OI / {pe['pct_chg']:+.0f}% | <b>{esc(pe['buildup_type'])}</b>)"
        )
    if ce:
        lines.append(
            f"   • <b>CE Resistance:</b> {esc(ce['strike_str'])} CE "
            f"({fmt_oi_num(ce['chg_oi'])} OI / {ce['pct_chg']:+.0f}% | <b>{esc(ce['buildup_type'])}</b>)"
        )
    return "\n".join(lines) + "\n"


# ================== FULL PRICE ACTION & TRENDLINE ENGINE ==================
def detect_price_action_patterns(df, plot_window=65, pivot_order=3):
    res = {
        "patterns": [],
        "major_support": None,
        "major_resistance": None,
        "sr_breakout": False,
        "sr_bounce": False,
        "trendline_bo": False,
        "rising_tl_support": False,
        "asc_triangle": False,
        "vcp": False,
        "cup_handle": False,
        "bull_flag": False,
        "w_pattern": False,
        "alines": [],
        "alines_colors": [],
    }
    if df is None or len(df) < 25:
        return res

    work = df.dropna(subset=["Open", "High", "Low", "Close", "Volume"]).iloc[-min(len(df), 90):].copy()
    n = len(work)
    if n < 25:
        return res

    highs = work["High"].values.astype(float)
    lows = work["Low"].values.astype(float)
    closes = work["Close"].values.astype(float)
    vols = work["Volume"].values.astype(float)
    dates = work.index
    cmp = closes[-1]
    prev_close = closes[-2]
    min_p, max_p = float(np.min(lows)), float(np.max(highs))
    plot_start_idx = max(0, n - plot_window)

    sh, sl = [], []
    ord_n = pivot_order
    for i in range(ord_n, n - ord_n):
        if highs[i] == np.max(highs[i - ord_n:i + ord_n + 1]):
            sh.append((i, highs[i]))
        if lows[i] == np.min(lows[i - ord_n:i + ord_n + 1]):
            sl.append((i, lows[i]))

    def cluster_levels(pivots):
        clusters = []
        for _, p in pivots:
            placed = False
            for c in clusters:
                if abs(p - c["avg"]) / c["avg"] <= 0.025:
                    c["vals"].append(p)
                    c["avg"] = float(np.mean(c["vals"]))
                    placed = True
                    break
            if not placed:
                clusters.append({"vals": [p], "avg": float(p)})
        clusters.sort(key=lambda x: len(x["vals"]), reverse=True)
        return clusters

    res_clusters = [c for c in cluster_levels(sh) if len(c["vals"]) >= 2]
    sup_clusters = [c for c in cluster_levels(sl) if len(c["vals"]) >= 2]

    above_res = [c["avg"] for c in res_clusters if c["avg"] >= cmp * 0.99]
    below_res = [c["avg"] for c in res_clusters if cmp * 0.92 <= c["avg"] < cmp * 0.99]
    below_sup = [c["avg"] for c in sup_clusters if c["avg"] <= cmp * 1.015]

    if above_res:
        res["major_resistance"] = round(min(above_res), 2)
    if below_sup:
        res["major_support"] = round(max(below_sup), 2)
        if abs(cmp - res["major_support"]) / cmp <= 0.035:
            res["sr_bounce"] = True
            res["patterns"].append(f"Major S/R Bounce (₹{res['major_support']})")

    if below_res:
        broken_lvl = round(max(below_res), 2)
        res["sr_breakout"] = True
        res["patterns"].append(f"Major S/R Breakout (₹{broken_lvl})")

    def add_safe_aline(i1, y1, slope, color):
        s_idx = max(i1, plot_start_idx)
        e_idx = n - 1
        if s_idx >= e_idx:
            return False
        ys = y1 + slope * (s_idx - i1)
        ye = y1 + slope * (e_idx - i1)
        if not (np.isfinite(ys) and np.isfinite(ye)):
            return False
        if min_p * 0.7 <= ys <= max_p * 1.25 and min_p * 0.7 <= ye <= max_p * 1.25:
            res["alines"].append([(dates[s_idx], float(ys)), (dates[e_idx], float(ye))])
            res["alines_colors"].append(color)
            return True
        return False

    recent_sh = [p for p in sh if p[0] >= max(0, n - 55)]
    best_desc = None
    for a in range(len(recent_sh)):
        for b in range(a + 1, len(recent_sh)):
            i1, h1 = recent_sh[a]
            i2, h2 = recent_sh[b]
            if i2 - i1 < 4 or h2 >= h1 * 0.992:
                continue
            slope = (h2 - h1) / (i2 - i1)
            clean = True
            for k in range(i1 + 1, i2):
                if highs[k] > (h1 + slope * (k - i1)) * 1.02:
                    clean = False
                    break
            if not clean:
                continue
            tl_now = h1 + slope * ((n - 1) - i1)
            tl_prev = h1 + slope * ((n - 2) - i1)
            if tl_now <= 0:
                continue
            if cmp > tl_now and (prev_close <= tl_prev * 1.03 or cmp <= tl_now * 1.08):
                best_desc = (i1, h1, slope, tl_now)
            elif best_desc is None and cmp * 0.96 <= tl_now <= cmp * 1.08:
                best_desc = (i1, h1, slope, tl_now)

    if best_desc:
        i1, h1, slope, tl_now = best_desc
        add_safe_aline(i1, h1, slope, "#7c3aed")
        if cmp > tl_now:
            res["trendline_bo"] = True
            res["patterns"].append(f"Descending Trendline BO (₹{tl_now:.1f})")
        else:
            res["patterns"].append(f"Near Trendline Resistance (₹{tl_now:.1f})")

    recent_sl = [p for p in sl if p[0] >= max(0, n - 55)]
    best_rise = None
    for a in range(len(recent_sl)):
        for b in range(a + 1, len(recent_sl)):
            i1, l1 = recent_sl[a]
            i2, l2 = recent_sl[b]
            if i2 - i1 < 4 or l2 <= l1 * 1.008:
                continue
            slope = (l2 - l1) / (i2 - i1)
            clean = True
            for k in range(i1 + 1, i2):
                if lows[k] < (l1 + slope * (k - i1)) * 0.98:
                    clean = False
                    break
            if not clean:
                continue
            rtl_now = l1 + slope * ((n - 1) - i1)
            if rtl_now > 0 and cmp >= rtl_now * 0.99:
                best_rise = (i1, l1, slope, rtl_now)

    if best_rise:
        i1, l1, slope, rtl_now = best_rise
        add_safe_aline(i1, l1, slope, "#0d9488")
        if rtl_now * 0.99 <= cmp <= rtl_now * 1.06:
            res["rising_tl_support"] = True
            res["patterns"].append(f"Rising Trendline Support (₹{rtl_now:.1f})")

    if len(recent_sh) >= 2 and len(recent_sl) >= 2:
        h_last2 = [p[1] for p in recent_sh[-2:]]
        l_last2 = [p[1] for p in recent_sl[-2:]]
        flat_top = abs(h_last2[1] - h_last2[0]) / max(h_last2) <= 0.025
        higher_lows = l_last2[1] > l_last2[0] * 1.025
        if flat_top and higher_lows and cmp >= max(h_last2) * 0.975:
            res["asc_triangle"] = True
            res["patterns"].append(f"Ascending Triangle BO (₹{max(h_last2):.1f})")

    if n >= 24:
        s1_h, s1_l = np.max(highs[-24:-16]), np.min(lows[-24:-16])
        s2_h, s2_l = np.max(highs[-16:-8]), np.min(lows[-16:-8])
        s3_h, s3_l = np.max(highs[-8:-1]), np.min(lows[-8:-1])
        d1 = (s1_h - s1_l) / s1_h if s1_h > 0 else 1.0
        d2 = (s2_h - s2_l) / s2_h if s2_h > 0 else 1.0
        d3 = (s3_h - s3_l) / s3_h if s3_h > 0 else 1.0
        if d1 > d2 > d3 and d3 <= 0.11 and cmp >= s3_h * 0.97:
            res["vcp"] = True
            res["patterns"].append("VCP Tight Squeeze")

    if n >= 22:
        cup_h, cup_l = np.max(highs[-22:-5]), np.min(lows[-22:-5])
        han_h, han_l = np.max(highs[-5:-1]), np.min(lows[-5:-1])
        cup_depth = (cup_h - cup_l) / cup_h if cup_h > 0 else 1.0
        han_depth = (han_h - han_l) / han_h if han_h > 0 else 1.0
        if 0.06 <= cup_depth <= 0.25 and han_depth <= 0.09 and han_l >= cup_h * 0.88 and cmp >= han_h * 0.985:
            res["cup_handle"] = True
            res["patterns"].append("Cup & Handle / Flat Base")

    if n >= 16:
        pole_start = closes[-14]
        pole_peak = np.max(highs[-12:-4])
        pole_gain = (pole_peak - pole_start) / pole_start if pole_start > 0 else 0.0
        pull_low = np.min(lows[-5:])
        pull_drop = (pole_peak - pull_low) / pole_peak if pole_peak > 0 else 1.0
        vol_pole = np.mean(vols[-12:-5])
        vol_flag = np.mean(vols[-5:-1])
        if pole_gain >= 0.12 and 0.015 <= pull_drop <= 0.09 and vol_flag < vol_pole * 0.9 and cmp >= pull_low * 1.01:
            res["bull_flag"] = True
            res["patterns"].append("Bull Flag Pullback")

    w_len = min(n - 1, 28)
    if w_len >= 18:
        w_lows = lows[-(w_len + 1):-1]
        w_highs = highs[-(w_len + 1):-1]
        half = len(w_lows) // 2
        i1 = int(np.argmin(w_lows[:half]))
        i2 = half + int(np.argmin(w_lows[half:]))
        l1, l2 = float(w_lows[i1]), float(w_lows[i2])
        if i2 > i1 + 2 and min(l1, l2) > 0:
            mid_peak = float(np.max(w_highs[i1:i2 + 1]))
            bottoms_close = abs(l1 - l2) / min(l1, l2) <= 0.085
            clear_peak = mid_peak >= max(l1, l2) * 1.07
            near_or_above_neck = cmp >= mid_peak * 0.96
            if bottoms_close and clear_peak and near_or_above_neck:
                res["w_pattern"] = True
                res["patterns"].append(f"W-Pattern (Neck ₹{mid_peak:.1f})")

    return res


def format_patterns_line(pa):
    if not pa or not pa.get("patterns"):
        return ""
    return f"📐 <b>Price Action:</b> {esc(' + '.join(pa['patterns'][:4]))}\n"


# ================== BENCHMARK & WEEKLY STAGE-2 / STAGE-4 ENGINE ==================
def get_benchmark_weekly():
    global _BENCHMARK_CACHE
    if _BENCHMARK_CACHE is not None:
        return _BENCHMARK_CACHE

    for sym, label in [("^CRSLDX", "Nifty 500"), ("^NSEI", "Nifty 50")]:
        try:
            df = yf.Ticker(sym).history(period="2y", interval="1wk")
            if df is not None and len(df) >= 30:
                if isinstance(df.columns, pd.MultiIndex):
                    df.columns = df.columns.get_level_values(0)
                df = df.dropna(subset=["Close"])
                c_now = float(df["Close"].iloc[-1])
                c_13w = float(df["Close"].iloc[-14]) if len(df) >= 14 else c_now
                c_26w = float(df["Close"].iloc[-27]) if len(df) >= 27 else c_13w
                ret_13w = ((c_now - c_13w) / c_13w) * 100.0 if c_13w else 0.0
                ret_26w = ((c_now - c_26w) / c_26w) * 100.0 if c_26w else 0.0
                _BENCHMARK_CACHE = {
                    "label": label,
                    "ret_13w": round(ret_13w, 2),
                    "ret_26w": round(ret_26w, 2),
                }
                return _BENCHMARK_CACHE
        except Exception as e:
            print(f"Benchmark warning ({sym}): {e}")

    _BENCHMARK_CACHE = {"label": "Nifty 500", "ret_13w": 0.0, "ret_26w": 0.0}
    return _BENCHMARK_CACHE


def fetch_fundamentals(symbol, tk_obj=None):
    try:
        tk = tk_obj or yf.Ticker(f"{symbol}.NS")
        info = tk.info or {}
        rev_g = info.get("revenueGrowth")
        eps_g = info.get("earningsGrowth")
        if eps_g is None:
            eps_g = info.get("earningsQuarterlyGrowth")
        roe = info.get("returnOnEquity")
        pm = info.get("profitMargins")
        t_eps = info.get("trailingEps")
        mcap = info.get("marketCap")

        rev_pct = round(float(rev_g) * 100.0, 1) if rev_g is not None else None
        eps_pct = round(float(eps_g) * 100.0, 1) if eps_g is not None else None
        roe_pct = round(float(roe) * 100.0, 1) if roe is not None else None
        pm_pct = round(float(pm) * 100.0, 1) if pm is not None else None
        mcap_cr = round(float(mcap) / 1e7, 1) if mcap else None

        is_loss_making = (
            (roe_pct is not None and roe_pct <= 0.0)
            or (pm_pct is not None and pm_pct <= 0.0)
            or (t_eps is not None and float(t_eps) <= 0.0)
        )

        ok = False
        if not is_loss_making:
            if (rev_pct is not None and rev_pct >= 8.0) and (eps_pct is not None and eps_pct >= 5.0):
                ok = True
            elif (eps_pct is not None and eps_pct >= 12.0) and (rev_pct is None or rev_pct >= 0.0):
                ok = True
            elif (rev_pct is not None and rev_pct >= 12.0) and (roe_pct is not None and roe_pct >= 10.0) and (eps_pct is None or eps_pct >= 0.0):
                ok = True

        return {
            "rev_growth_pct": rev_pct,
            "eps_growth_pct": eps_pct,
            "roe_pct": roe_pct,
            "profit_margin_pct": pm_pct,
            "mcap_cr": mcap_cr,
            "is_loss_making": is_loss_making,
            "fundamental_ok": ok,
        }
    except Exception:
        return {
            "rev_growth_pct": None,
            "eps_growth_pct": None,
            "roe_pct": None,
            "profit_margin_pct": None,
            "mcap_cr": None,
            "is_loss_making": False,
            "fundamental_ok": False,
        }


def evaluate_weekly_stage2_df(df_w, bench):
    if df_w is None or len(df_w) < 35:
        return None
    df_w = df_w.dropna(subset=["Open", "High", "Low", "Close", "Volume"]).copy()
    if len(df_w) < 35:
        return None

    df_w["SMA30"] = df_w["Close"].rolling(30).mean()
    df_w["SMA10"] = df_w["Close"].rolling(10).mean()
    if pd.isna(df_w["SMA30"].iloc[-1]) or pd.isna(df_w["SMA30"].iloc[-5]):
        return None

    last = df_w.iloc[-1]
    prev_bar = df_w.iloc[-2]
    cmp = float(last["Close"])
    ma30 = float(df_w["SMA30"].iloc[-1])
    ma30_prev4 = float(df_w["SMA30"].iloc[-5])
    ma10 = float(df_w["SMA10"].iloc[-1])

    above_30w = cmp > ma30
    rising_30w = ma30 > ma30_prev4
    stage2_confirmed = above_30w and rising_30w

    below_30w = cmp < ma30
    falling_30w = ma30 < ma30_prev4
    stage4_confirmed = below_30w and falling_30w
    dist_from_ma30_pct = ((cmp - ma30) / ma30) * 100.0 if ma30 > 0 else 0.0

    base_slice = df_w.iloc[-22:-2]
    base_high = float(base_slice["High"].max())
    base_low = float(base_slice["Low"].min())
    base_depth_pct = ((base_high - base_low) / base_high) * 100.0 if base_high > 0 else 50.0
    base_breakout = cmp >= base_high * 0.985
    base_breakdown = cmp <= base_low * 1.015

    avg_vol_20w = float(df_w["Volume"].iloc[-22:-2].mean())
    last2 = df_w.iloc[-2:]
    green_vols = []
    red_vol_trap = False
    max_red_ratio = 0.0

    for idx_pos in range(len(last2)):
        bar = last2.iloc[idx_pos]
        bo, bh, bl, bc, bv = float(bar["Open"]), float(bar["High"]), float(bar["Low"]), float(bar["Close"]), float(bar["Volume"])
        brange = max(bh - bl, 1e-6)
        c_pos = (bc - bl) / brange
        v_ratio = (bv / avg_vol_20w) if avg_vol_20w > 0 else 1.0

        if bc > bo and c_pos >= 0.45:
            green_vols.append(bv)
        elif bc < bo:
            max_red_ratio = max(max_red_ratio, v_ratio)
            if v_ratio >= 1.5 and c_pos <= 0.55:
                red_vol_trap = True
            if idx_pos == len(last2) - 1 and v_ratio >= 1.25 and ((bo - bc) / max(bo, 1e-6)) >= 0.015:
                red_vol_trap = True

    last_o, last_h, last_l, last_v = float(last["Open"]), float(last["High"]), float(last["Low"]), float(last["Volume"])
    last_c_pos = (cmp - last_l) / max(last_h - last_l, 1e-6)
    last_v_ratio = (last_v / avg_vol_20w) if avg_vol_20w > 0 else 1.0
    if cmp > last_o and last_c_pos >= 0.50 and last_v_ratio >= 1.5 and cmp >= float(prev_bar["High"]):
        red_vol_trap = False

    last_candle_green = cmp > last_o
    raw_vol_exp_w = round(float(last2["Volume"].max()) / avg_vol_20w, 2) if avg_vol_20w > 0 else 1.0
    green_vol_exp_w = round(max(green_vols) / avg_vol_20w, 2) if (green_vols and avg_vol_20w > 0) else 0.0
    avg_wk_turnover_cr = (avg_vol_20w * cmp) / 1e7

    pa = detect_price_action_patterns(df_w, plot_window=75, pivot_order=3)

    c_13w = float(df_w["Close"].iloc[-14]) if len(df_w) >= 14 else cmp
    c_26w = float(df_w["Close"].iloc[-27]) if len(df_w) >= 27 else c_13w
    ret_13w = ((cmp - c_13w) / c_13w) * 100.0 if c_13w > 0 else 0.0
    ret_26w = ((cmp - c_26w) / c_26w) * 100.0 if c_26w > 0 else 0.0
    rs_3m = round(ret_13w - bench["ret_13w"], 2)
    rs_6m = round(ret_26w - bench["ret_26w"], 2)

    recent_6w_low = float(df_w["Low"].iloc[-6:].min())
    wk_sl = round(max(ma30 * 0.97, recent_6w_low * 0.985), 2)
    if wk_sl >= cmp * 0.97:
        wk_sl = round(cmp * 0.92, 2)
    risk = max(cmp - wk_sl, cmp * 0.06)
    wk_t1 = round(cmp + 2.0 * risk, 2)
    wk_t2 = round(cmp + 3.5 * risk, 2)

    recent_6w_high = float(df_w["High"].iloc[-6:].max())
    wk_short_sl = round(min(ma30 * 1.03, recent_6w_high * 1.015), 2)
    if wk_short_sl <= cmp * 1.03:
        wk_short_sl = round(cmp * 1.08, 2)
    s_risk = max(wk_short_sl - cmp, cmp * 0.06)
    wk_short_t1 = round(max(cmp - 2.0 * s_risk, cmp * 0.65), 2)
    wk_short_t2 = round(max(cmp - 3.5 * s_risk, cmp * 0.50), 2)

    return {
        "cmp": round(cmp, 2),
        "ma30_w": round(ma30, 2),
        "ma10_w": round(ma10, 2),
        "above_30w_ma": above_30w,
        "rising_30w_ma": rising_30w,
        "stage2_confirmed": stage2_confirmed,
        "below_30w_ma": below_30w,
        "falling_30w_ma": falling_30w,
        "stage4_confirmed": stage4_confirmed,
        "dist_ma30_pct": round(dist_from_ma30_pct, 1),
        "base_high": round(base_high, 2),
        "base_low": round(base_low, 2),
        "base_depth_pct": round(base_depth_pct, 1),
        "base_breakout": base_breakout,
        "base_breakdown": base_breakdown,
        "w_pattern": pa["w_pattern"],
        "pa": pa,
        "last_candle_green": last_candle_green,
        "red_vol_trap": red_vol_trap,
        "red_vol_ratio": round(max_red_ratio, 2),
        "vol_exp_w": green_vol_exp_w,
        "raw_vol_exp_w": raw_vol_exp_w,
        "avg_wk_turnover_cr": round(avg_wk_turnover_cr, 1),
        "bench_label": bench["label"],
        "rs_3m_pct": rs_3m,
        "rs_6m_pct": rs_6m,
        "wk_sl": wk_sl,
        "wk_t1": wk_t1,
        "wk_t2": wk_t2,
        "wk_short_sl": wk_short_sl,
        "wk_short_t1": wk_short_t1,
        "wk_short_t2": wk_short_t2,
    }


def get_symbol_stage2_and_fundamentals(symbol):
    try:
        bench = get_benchmark_weekly()
        tk = yf.Ticker(f"{symbol}.NS")
        df_w = tk.history(period="2y", interval="1wk")
        if isinstance(df_w.columns, pd.MultiIndex):
            df_w.columns = df_w.columns.get_level_values(0)
        st2 = evaluate_weekly_stage2_df(df_w, bench)
        if not st2:
            return None
        fund = fetch_fundamentals(symbol, tk_obj=tk)
        st2.update(fund)
        return st2
    except Exception as e:
        print(f"Stage-2 single check warning ({symbol}): {e}")
        return None


def format_stage2_booster_line(st2):
    if not st2:
        return ""
    if st2["stage2_confirmed"]:
        s_txt = "✅ <b>Stage-2 Confirmed</b> (Rising 30W-MA)"
    elif st2.get("stage4_confirmed"):
        s_txt = "🔻 <b>Stage-4 Breakdown</b> (Falling 30W-MA)"
    elif st2["above_30w_ma"]:
        s_txt = "🟡 Above Flat 30W-MA"
    else:
        s_txt = "⚠️ Below 30W-MA"

    rs = st2.get("rs_3m_pct", 0.0)
    rs_txt = f"{rs:+.1f}% vs {st2.get('bench_label', 'N500')}"
    rev = st2.get("rev_growth_pct")
    eps = st2.get("eps_growth_pct")
    g_parts = []
    if rev is not None:
        g_parts.append(f"Rev {rev:+.0f}%")
    if eps is not None:
        g_parts.append(f"EPS {eps:+.0f}%")
    if st2.get("is_loss_making"):
        g_parts.append("⚠️Loss-Making")
    g_txt = f" | {' / '.join(g_parts)}" if g_parts else ""
    trap_txt = " | 🚨Red-Vol" if st2.get("red_vol_trap") else ""
    return f"📈 <b>Weekly Check:</b> {s_txt} | RS(3M): <b>{rs_txt}</b>{g_txt}{trap_txt}\n"


def plot_weekly_stage2_chart(symbol, df_w, st2, chart_path, subtitle_tag=""):
    plot_df = df_w.dropna(subset=["Open", "High", "Low", "Close", "Volume"]).copy()
    plot_df["SMA30"] = plot_df["Close"].rolling(30).mean()
    plot_df["SMA10"] = plot_df["Close"].rolling(10).mean()
    plot_df = plot_df.iloc[-75:]

    apds = [
        mpf.make_addplot(plot_df["SMA30"], color="#2563eb", width=1.6),
        mpf.make_addplot(plot_df["SMA10"], color="#16a34a", width=1.1),
    ]
    hlines = dict(
        hlines=[st2["base_high"], st2["wk_sl"], st2["wk_t1"]],
        colors=["#ea580c", "#dc2626", "#059669"],
        linestyle=["--", ":", "-."],
        linewidths=[1.1, 1.1, 1.1],
    )
    mc = mpf.make_marketcolors(up="#16a34a", down="#dc2626", inherit=True)
    style = mpf.make_mpf_style(marketcolors=mc, gridstyle=":", facecolor="#ffffff")

    extra = f" | {subtitle_tag}" if subtitle_tag else ""
    title = (
        f"{symbol} [WEEKLY STAGE-2] | CMP: Rs.{st2['cmp']} | "
        f"30W-MA(Blue): {st2['ma30_w']} | RS(3M): {st2['rs_3m_pct']:+.1f}%{extra}"
    )

    pa = st2.get("pa", {})
    plot_kwargs = dict(
        type="candle",
        volume=True,
        addplot=apds,
        hlines=hlines,
        style=style,
        title=title,
        figsize=(11, 6.5),
        savefig=dict(fname=chart_path, dpi=130, bbox_inches="tight"),
    )
    if pa.get("alines"):
        try:
            mpf.plot(
                plot_df,
                alines=dict(alines=pa["alines"], colors=pa["alines_colors"], linewidths=1.7),
                **plot_kwargs,
            )
            return
        except Exception as e:
            print(f"Weekly alines fallback ({symbol}): {e}")
    mpf.plot(plot_df, **plot_kwargs)


def plot_weekly_stage4_chart(symbol, df_w, st4, chart_path, subtitle_tag=""):
    plot_df = df_w.dropna(subset=["Open", "High", "Low", "Close", "Volume"]).copy()
    plot_df["SMA30"] = plot_df["Close"].rolling(30).mean()
    plot_df["SMA10"] = plot_df["Close"].rolling(10).mean()
    plot_df = plot_df.iloc[-75:]

    apds = [
        mpf.make_addplot(plot_df["SMA30"], color="#2563eb", width=1.6),
        mpf.make_addplot(plot_df["SMA10"], color="#dc2626", width=1.1),
    ]
    hlines = dict(
        hlines=[st4["base_low"], st4["wk_short_sl"], st4["wk_short_t1"]],
        colors=["#ea580c", "#dc2626", "#7c3aed"],
        linestyle=["--", ":", "-."],
        linewidths=[1.1, 1.2, 1.2],
    )
    mc = mpf.make_marketcolors(up="#16a34a", down="#dc2626", inherit=True)
    style = mpf.make_mpf_style(marketcolors=mc, gridstyle=":", facecolor="#ffffff")

    extra = f" | {subtitle_tag}" if subtitle_tag else ""
    title = (
        f"{symbol} [WEEKLY STAGE-4 SHORT] | CMP: Rs.{st4['cmp']} | "
        f"30W-MA(Blue): {st4['ma30_w']} | RS(3M): {st4['rs_3m_pct']:+.1f}%{extra}"
    )
    mpf.plot(
        plot_df,
        type="candle",
        volume=True,
        addplot=apds,
        hlines=hlines,
        style=style,
        title=title,
        figsize=(11, 6.5),
        savefig=dict(fname=chart_path, dpi=130, bbox_inches="tight"),
    )


# ================== GLOBAL CUES & NIFTY 50 REGIME ==================
def fetch_market_cues():
    tickers = [
        ("Nifty 50", "^NSEI", 1),
        ("Bank Nifty", "^NSEBANK", 1),
        ("India VIX", "^INDIAVIX", 2),
        ("Nasdaq", "^IXIC", 1),
        ("S&P 500", "^GSPC", 1),
        ("Brent Crude", "BZ=F", 2),
        ("Gold ($)", "GC=F", 1),
        ("USD/INR", "INR=X", 2),
    ]
    cues = {}
    nifty_regime = "NEUTRAL"

    for label, sym, dec in tickers:
        try:
            period = "2mo" if sym == "^NSEI" else "7d"
            df = yf.Ticker(sym).history(period=period, interval="1d")
            if df is None or len(df) < 2:
                continue
            if isinstance(df.columns, pd.MultiIndex):
                df.columns = df.columns.get_level_values(0)
            df = df.dropna(subset=["Close"])
            last_c = float(df["Close"].iloc[-1])
            prev_c = float(df["Close"].iloc[-2])
            chg_pct = ((last_c - prev_c) / prev_c) * 100.0 if prev_c else 0.0
            cues[label] = {"val": round(last_c, dec), "chg": round(chg_pct, 2)}

            if sym == "^NSEI" and len(df) >= 20:
                ema20 = float(df["Close"].ewm(span=20, adjust=False).mean().iloc[-1])
                if last_c > ema20 and chg_pct >= -0.3:
                    nifty_regime = "BULLISH (Above 20 EMA)"
                elif last_c < ema20 and chg_pct < 0:
                    nifty_regime = "CAUTIOUS / BEARISH (Below 20 EMA)"
                else:
                    nifty_regime = "SIDEWAYS / SELECTIVE"
        except Exception as e:
            print(f"Cue fetch warning ({label}): {e}")

    def fmt(name, prefix=""):
        d = cues.get(name)
        if not d:
            return "N/A"
        return f"{prefix}{d['val']:,.2f}" if name in ("India VIX", "Brent Crude", "USD/INR") else f"{prefix}{d['val']:,.1f}"

    def fmt_chg(name):
        d = cues.get(name)
        return f"({d['chg']:+.2f}%)" if d else ""

    mood_pts = 0
    if cues.get("Nifty 50", {}).get("chg", 0) > 0:
        mood_pts += 1
    if cues.get("Nasdaq", {}).get("chg", 0) > 0.2:
        mood_pts += 1
    elif cues.get("Nasdaq", {}).get("chg", 0) < -0.5:
        mood_pts -= 1
    if cues.get("S&P 500", {}).get("chg", 0) > 0.2:
        mood_pts += 1
    elif cues.get("S&P 500", {}).get("chg", 0) < -0.5:
        mood_pts -= 1
    if cues.get("India VIX", {}).get("val", 15) > 18:
        mood_pts -= 1

    if mood_pts >= 2:
        mood = "🟢 POSITIVE / RISK-ON"
    elif mood_pts <= -1:
        mood = "🔴 CAUTIOUS / VOLATILE"
    else:
        mood = "🟡 NEUTRAL / STOCK-SPECIFIC"

    block = (
        f"🌍 <b>MARKET MOOD &amp; GLOBAL CUES: {mood}</b>\n"
        f"• <b>Nifty 50:</b> {fmt('Nifty 50')} {fmt_chg('Nifty 50')} | <i>{nifty_regime}</i>\n"
        f"• <b>Bank Nifty:</b> {fmt('Bank Nifty')} {fmt_chg('Bank Nifty')} | <b>India VIX:</b> {fmt('India VIX')} {fmt_chg('India VIX')}\n"
        f"• <b>US Close:</b> Nasdaq {fmt_chg('Nasdaq')} | S&amp;P 500 {fmt_chg('S&P 500')}\n"
        f"• <b>Macro:</b> Brent {fmt('Brent Crude', '$')} {fmt_chg('Brent Crude')} | Gold {fmt('Gold ($)', '$')} | USD/INR ₹{fmt('USD/INR')}"
    )
    return block, {"mood": mood, "nifty_regime": nifty_regime, "cues": cues}


# ================== UNIVERSE MAPPER (NIFTY 500 + F&O) ==================
def get_universe_map(force_refresh=False):
    cached = load_json(UNIVERSE_CACHE, {})
    now = datetime.now(IST)
    if not force_refresh and cached.get("updated_at") and len(cached.get("bse_map", {})) > 100:
        try:
            last = datetime.fromisoformat(cached["updated_at"])
            if (now - last).days < 7:
                return cached["bse_map"]
        except Exception:
            pass

    print("Refreshing Nifty 500 + F&O <-> BSE Scrip mapping...")
    n500_by_sym = {}
    fno_symbols = set()

    for url, ref in [
        ("https://www.niftyindices.com/IndexConstituent/ind_nifty500list.csv", "https://www.niftyindices.com/"),
        ("https://nsearchives.nseindia.com/content/indices/ind_nifty500list.csv", "https://www.nseindia.com/"),
    ]:
        try:
            r = requests.get(url, headers=dict(WEB_HEADERS, Referer=ref), timeout=20)
            if r.status_code == 200 and "Symbol" in r.text:
                df500 = pd.read_csv(io.StringIO(r.text))
                for _, row in df500.iterrows():
                    sym = str(row.get("Symbol", "")).strip().upper()
                    isin = str(row.get("ISIN Code", "")).strip().upper()
                    name = str(row.get("Company Name", sym)).strip()
                    if sym:
                        n500_by_sym[sym] = {"symbol": sym, "name": name, "isin": isin}
                break
        except Exception as e:
            print(f"Nifty 500 fetch warning ({url}): {e}")

    bse_map = {}
    angel_bse_by_sym = {}
    try:
        r_ang = requests.get(
            "https://margincalculator.angelbroking.com/OpenAPI_File/files/OpenAPIScripMaster.json",
            headers=WEB_HEADERS,
            timeout=40,
        )
        if r_ang.status_code == 200:
            for item in r_ang.json():
                exch = item.get("exch_seg", "")
                if exch == "NFO" and item.get("instrumenttype") == "FUTSTK":
                    sym = str(item.get("name", "")).strip().upper()
                    if sym and sym not in ("NIFTY", "BANKNIFTY", "FINNIFTY", "MIDCPNIFTY", "NIFTYNXT50"):
                        fno_symbols.add(sym)
                elif exch == "BSE":
                    tok = str(item.get("token", "")).strip()
                    sym = str(item.get("symbol", "")).strip().upper()
                    nm = str(item.get("name", sym)).strip()
                    clean_sym = re.sub(r"-(EQ|BE|BL|T|Z)$", "", sym)
                    if tok.isdigit() and clean_sym:
                        angel_bse_by_sym[clean_sym] = {"code": tok, "name": nm}
                        if nm:
                            angel_bse_by_sym[nm.upper()] = {"code": tok, "name": nm}
    except Exception as e:
        print(f"Angel One CDN warning: {e}")

    all_target_syms = set(n500_by_sym.keys()) | fno_symbols
    for sym in all_target_syms:
        hit = angel_bse_by_sym.get(sym)
        code = hit["code"] if hit else f"NSE_{sym}"
        bse_map[code] = {
            "symbol": sym,
            "name": n500_by_sym.get(sym, {}).get("name", hit["name"] if hit else sym),
            "is_n500": sym in n500_by_sym,
            "is_fno": sym in fno_symbols,
        }

    if bse_map:
        save_json(UNIVERSE_CACHE, {"updated_at": now.isoformat(), "bse_map": bse_map})
        return bse_map
    return cached.get("bse_map", {})


def build_lookup_tables(universe):
    by_code, by_sym, by_norm_name = {}, {}, {}
    for code, meta in universe.items():
        if code.isdigit():
            by_code[code] = meta
        sym = meta["symbol"].upper()
        by_sym[sym] = meta
        nn = norm_name(meta.get("name", ""))
        if len(nn) >= 4:
            by_norm_name[nn] = meta
    return by_code, by_sym, by_norm_name


# ================== BC DELIVERY ENGINE (ACCUMULATION + DISTRIBUTION) ==================
def fetch_single_bhavcopy(dt_obj, allowed_syms):
    ddmmyyyy = dt_obj.strftime("%d%m%Y")
    urls = [
        f"https://nsearchives.nseindia.com/products/content/sec_bhavdata_full_{ddmmyyyy}.csv",
        f"https://archives.nseindia.com/products/content/sec_bhavdata_full_{ddmmyyyy}.csv",
    ]
    hdrs = dict(WEB_HEADERS, Referer="https://www.nseindia.com/all-reports")
    for url in urls:
        try:
            r = requests.get(url, headers=hdrs, timeout=20)
            if r.status_code == 200 and "DELIV_QTY" in r.text[:400]:
                df = pd.read_csv(io.StringIO(r.text))
                df.columns = [c.strip().upper() for c in df.columns]
                df["SYMBOL"] = df["SYMBOL"].astype(str).str.strip().str.upper()
                df["SERIES"] = df["SERIES"].astype(str).str.strip().str.upper()
                df = df[(df["SERIES"].isin(["EQ", "BE"])) & (df["SYMBOL"].isin(allowed_syms))]

                for col in ["PREV_CLOSE", "OPEN_PRICE", "HIGH_PRICE", "LOW_PRICE", "CLOSE_PRICE",
                            "TTL_TRD_QNTY", "DELIV_QTY", "DELIV_PER"]:
                    if col in df.columns:
                        df[col] = pd.to_numeric(df[col], errors="coerce").fillna(0.0)

                day_data = {}
                for _, row in df.iterrows():
                    sym = row["SYMBOL"]
                    c = float(row["CLOSE_PRICE"])
                    dq = float(row["DELIV_QTY"])
                    day_data[sym] = {
                        "o": round(float(row["OPEN_PRICE"]), 2),
                        "h": round(float(row["HIGH_PRICE"]), 2),
                        "l": round(float(row["LOW_PRICE"]), 2),
                        "c": round(c, 2),
                        "pc": round(float(row["PREV_CLOSE"]), 2),
                        "v": int(row["TTL_TRD_QNTY"]),
                        "dq": int(dq),
                        "dp": round(float(row["DELIV_PER"]), 2),
                        "dv_cr": round((dq * c) / 1e7, 2),
                    }
                if day_data:
                    print(f"BC loaded for {dt_obj.strftime('%Y-%m-%d')}: {len(day_data)} stocks")
                    return day_data
        except Exception as e:
            print(f"BC warning ({ddmmyyyy}): {e}")
    return None


def update_bhavcopy_cache(universe, needed_days=6):
    _, by_sym, _ = build_lookup_tables(universe)
    allowed_syms = set(by_sym.keys())

    cache = load_json(BHAV_CACHE, {"days": {}})
    days_map = cache.get("days", {})
    now = datetime.now(IST)
    found_recent = 0

    for back in range(0, 16):
        dt = now - timedelta(days=back)
        if dt.weekday() >= 5:
            continue
        date_key = dt.strftime("%Y-%m-%d")
        if date_key in days_map and len(days_map[date_key]) > 100:
            found_recent += 1
            if found_recent >= needed_days:
                break
            continue

        if back == 0 and (now.hour < 18 or (now.hour == 18 and now.minute < 15)):
            continue

        day_data = fetch_single_bhavcopy(dt, allowed_syms)
        if day_data:
            days_map[date_key] = day_data
            found_recent += 1
            if found_recent >= needed_days:
                break
        time.sleep(0.3)

    sorted_keys = sorted(days_map.keys(), reverse=True)[:7]
    trimmed = {k: days_map[k] for k in sorted_keys}
    if trimmed:
        save_json(BHAV_CACHE, {"updated_at": now.isoformat(), "days": trimmed})
    return trimmed


def get_symbol_delivery_summary(symbol, bhav_days=None):
    if bhav_days is None:
        bhav_days = load_json(BHAV_CACHE, {}).get("days", {})
    if not bhav_days:
        return None
    dates = sorted(bhav_days.keys(), reverse=True)
    latest_dt = dates[0]
    today_row = bhav_days[latest_dt].get(symbol.upper())
    if not today_row:
        return None

    hist_dq, hist_dp = [], []
    streak = 0
    for idx, d in enumerate(dates[:6]):
        row = bhav_days[d].get(symbol.upper())
        if not row:
            continue
        if idx > 0:
            hist_dq.append(row["dq"])
            hist_dp.append(row["dp"])
        if idx < 3 and row["dp"] >= 50.0:
            streak += 1

    avg_dq = float(np.mean(hist_dq)) if hist_dq else float(today_row["dq"])
    avg_dp = float(np.mean(hist_dp)) if hist_dp else float(today_row["dp"])
    dq_ratio = round(today_row["dq"] / avg_dq, 2) if avg_dq > 0 else 1.0

    return {
        "bhav_date": latest_dt,
        "deliv_pct": today_row["dp"],
        "avg_5d_deliv_pct": round(avg_dp, 2),
        "deliv_qty": today_row["dq"],
        "deliv_qty_ratio": dq_ratio,
        "deliv_val_cr": today_row["dv_cr"],
        "streak_50pct_days": streak,
    }


def scan_silent_accumulation(universe, bhav_days):
    _, by_sym, _ = build_lookup_tables(universe)
    dates = sorted(bhav_days.keys(), reverse=True)
    if len(dates) < 2:
        return [], ""

    latest_dt = dates[0]
    latest_map = bhav_days[latest_dt]
    prior_dates = dates[1:6]

    candidates = []
    for sym, row in latest_map.items():
        meta = by_sym.get(sym)
        if not meta:
            continue

        c, pc, o, h, l = row["c"], row["pc"], row["o"], row["h"], row["l"]
        if pc <= 0 or c < 20:
            continue

        chg_1d = ((c - pc) / pc) * 100.0
        day_range = h - l
        close_pos = ((c - l) / day_range) if day_range > 0 else 0.5

        hist_dq, hist_dp = [], []
        for pdt in prior_dates:
            prow = bhav_days[pdt].get(sym)
            if prow and prow["dq"] > 0:
                hist_dq.append(prow["dq"])
                hist_dp.append(prow["dp"])

        if len(hist_dq) < 2:
            continue

        avg_dq = float(np.mean(hist_dq))
        avg_dp = float(np.mean(hist_dp))
        dq_ratio = row["dq"] / avg_dq if avg_dq > 0 else 0.0
        dp_jump = row["dp"] - avg_dp
        dv_cr = row["dv_cr"]

        buildup_days = 0
        for d in dates[:3]:
            dr = bhav_days[d].get(sym)
            if dr and (dr["dp"] >= 50.0 or dr["dq"] >= 1.3 * avg_dq):
                buildup_days += 1

        if not (-1.5 <= chg_1d <= 4.8):
            continue
        if close_pos < 0.45:
            continue
        if dv_cr < 15.0:
            continue
        min_dp = 48.0 if meta["is_fno"] else 55.0
        if row["dp"] < min_dp and dp_jump < 12.0:
            continue
        if dq_ratio < 1.6:
            continue

        acc_score = (min(dq_ratio, 6.0) * 1.8) + (row["dp"] / 18.0) + (buildup_days * 0.8) + (0.6 if meta["is_fno"] else 0.0)
        est_prob = int(max(55, min(85, round(52 + min(dq_ratio, 4.0) * 4.5 + (buildup_days * 3.0) + (row["dp"] - 45) * 0.25))))

        candidates.append({
            "symbol": sym,
            "meta": meta,
            "bhav_date": latest_dt,
            "close": c,
            "chg_1d_pct": round(chg_1d, 2),
            "close_pos_pct": round(close_pos * 100, 1),
            "deliv_pct": row["dp"],
            "avg_5d_deliv_pct": round(avg_dp, 2),
            "deliv_qty": row["dq"],
            "deliv_qty_ratio": round(dq_ratio, 2),
            "deliv_val_cr": dv_cr,
            "buildup_3d_streak": buildup_days,
            "acc_score": round(acc_score, 2),
            "est_win_prob": est_prob,
        })

    candidates.sort(key=lambda x: x["acc_score"], reverse=True)
    return candidates, latest_dt


def scan_silent_distribution(universe, bhav_days):
    """F&O Institutional Distribution (Selling) Scanner: Red weak close + heavy delivery spike."""
    _, by_sym, _ = build_lookup_tables(universe)
    dates = sorted(bhav_days.keys(), reverse=True)
    if len(dates) < 2:
        return [], ""

    latest_dt = dates[0]
    latest_map = bhav_days[latest_dt]
    prior_dates = dates[1:6]

    candidates = []
    for sym, row in latest_map.items():
        meta = by_sym.get(sym)
        if not meta or not meta["is_fno"]:
            continue

        c, pc, o, h, l = row["c"], row["pc"], row["o"], row["h"], row["l"]
        if pc <= 0 or c < 30:
            continue

        chg_1d = ((c - pc) / pc) * 100.0
        day_range = h - l
        close_pos = ((c - l) / day_range) if day_range > 0 else 0.5

        hist_dq, hist_dp = [], []
        for pdt in prior_dates:
            prow = bhav_days[pdt].get(sym)
            if prow and prow["dq"] > 0:
                hist_dq.append(prow["dq"])
                hist_dp.append(prow["dp"])

        if len(hist_dq) < 2:
            continue

        avg_dq = float(np.mean(hist_dq))
        avg_dp = float(np.mean(hist_dp))
        dq_ratio = row["dq"] / avg_dq if avg_dq > 0 else 0.0
        dp_jump = row["dp"] - avg_dp
        dv_cr = row["dv_cr"]

        red_dist_days = 0
        for d in dates[:3]:
            dr = bhav_days[d].get(sym)
            if dr and dr["c"] < dr["pc"] and (dr["dp"] >= 45.0 or dr["dq"] >= 1.25 * avg_dq):
                red_dist_days += 1

        if not (-6.5 <= chg_1d <= -0.8):
            continue
        if c >= o:
            continue
        if close_pos > 0.45:
            continue
        if dv_cr < 15.0:
            continue
        if row["dp"] < 45.0 and dp_jump < 10.0:
            continue
        if dq_ratio < 1.5:
            continue

        dist_score = (min(dq_ratio, 6.0) * 1.9) + (row["dp"] / 18.0) + (abs(chg_1d) * 0.5) + (red_dist_days * 0.8)
        est_prob = int(max(55, min(84, round(52 + min(dq_ratio, 4.0) * 4.2 + (red_dist_days * 2.8) + (row["dp"] - 42) * 0.25))))

        candidates.append({
            "symbol": sym,
            "meta": meta,
            "bhav_date": latest_dt,
            "close": c,
            "chg_1d_pct": round(chg_1d, 2),
            "close_pos_pct": round(close_pos * 100, 1),
            "deliv_pct": row["dp"],
            "avg_5d_deliv_pct": round(avg_dp, 2),
            "deliv_qty": row["dq"],
            "deliv_qty_ratio": round(dq_ratio, 2),
            "deliv_val_cr": dv_cr,
            "dist_3d_streak": red_dist_days,
            "dist_score": round(dist_score, 2),
            "est_win_prob": est_prob,
        })

    candidates.sort(key=lambda x: x["dist_score"], reverse=True)
    return candidates, latest_dt


# ================== MULTI-SOURCE CORPORATE FILINGS FETCHER ==================
def fetch_all_announcements(universe, from_date_str, to_date_str, max_pages=3):
    by_code, by_sym, by_norm_name = build_lookup_tables(universe)
    filings = []
    seen_local = set()
    stats = {"nse_rss": 0, "bse_rss": 0}

    def match_meta(code="", sym="", company_title=""):
        if code and code in by_code:
            return by_code[code]
        if sym and sym.upper() in by_sym:
            return by_sym[sym.upper()]
        if company_title:
            m = re.search(r"\((\d{6})\)", company_title)
            if m and m.group(1) in by_code:
                return by_code[m.group(1)]
            clean_title = re.sub(r"\(\d+\)", "", company_title).strip()
            nn = norm_name(clean_title)
            if nn in by_norm_name:
                return by_norm_name[nn]
            if clean_title.upper() in by_sym:
                return by_sym[clean_title.upper()]
        return None

    for src, url, ref in [
        ("NSE", "https://nsearchives.nseindia.com/content/RSS/Online_announcements.xml", "https://www.nseindia.com/"),
        ("BSE", "https://www.bseindia.com/data/xml/announcements.xml", "https://www.bseindia.com/"),
    ]:
        try:
            r = requests.get(url, headers=dict(WEB_HEADERS, Referer=ref), timeout=20)
            if r.status_code == 200 and "<item>" in r.text:
                root = ET.fromstring(r.content)
                items = root.findall(".//item")
                stats["nse_rss" if src == "NSE" else "bse_rss"] = len(items)
                for it in items:
                    title = (it.findtext("title") or "").strip()
                    desc = (it.findtext("description") or "").strip()
                    link = (it.findtext("link") or "").strip()
                    pub = (it.findtext("pubDate") or "").strip()
                    meta = match_meta(company_title=title)
                    if not meta:
                        continue
                    fid = f"{src}_" + hashlib.md5(f"{meta['symbol']}|{desc}|{link}".encode()).hexdigest()[:14]
                    if fid not in seen_local:
                        seen_local.add(fid)
                        filings.append({
                            "id": fid, "source": src, "meta": meta,
                            "headline": desc or title, "category": "", "time": pub, "pdf_url": link,
                        })
        except Exception as e:
            print(f"{src} RSS warning: {e}")

    print(f"Feed stats: {stats} | Matched Nifty500/F&O filings: {len(filings)}")
    return filings, stats


def extract_pdf_text(pdf_url, max_pages=6):
    if not pdf_url:
        return "", ""
    urls = [pdf_url]
    if "AttachLive/" in pdf_url:
        urls.append(pdf_url.replace("AttachLive/", "AttachHis/"))
    for u in urls:
        try:
            hdrs = BSE_HEADERS if "bseindia.com" in u else dict(WEB_HEADERS, Referer="https://www.nseindia.com/")
            r = requests.get(u, headers=hdrs, timeout=20)
            if r.status_code == 200 and r.content[:4] == b"%PDF":
                reader = PdfReader(io.BytesIO(r.content))
                text = "\n".join([(p.extract_text() or "") for p in reader.pages[:max_pages]]).strip()
                return text[:12000], u
        except Exception:
            continue
    return "", pdf_url


def is_relevant_headline(headline, category=""):
    text = f"{headline} {category}".lower()
    if any(nk in text for nk in NOISE_KEYWORDS):
        return False
    return any(ck in text for ck in CATALYST_KEYWORDS)


# ================== TECHNICAL ANALYSIS & DAILY CHART ENGINE ==================
def analyze_technicals_and_plot(symbol, chart_path=None, subtitle_tag="", side="LONG"):
    tk = yf.Ticker(f"{symbol}.NS")
    df_d = tk.history(period="6mo", interval="1d")
    if df_d is None or len(df_d) < 35:
        return None
    if isinstance(df_d.columns, pd.MultiIndex):
        df_d.columns = df_d.columns.get_level_values(0)

    df_d = df_d.dropna(subset=["Open", "High", "Low", "Close", "Volume"])
    df_d["EMA20"] = df_d["Close"].ewm(span=20, adjust=False).mean()
    df_d["EMA50"] = df_d["Close"].ewm(span=50, adjust=False).mean()

    prev_close = df_d["Close"].shift(1)
    tr = pd.concat([
        df_d["High"] - df_d["Low"],
        (df_d["High"] - prev_close).abs(),
        (df_d["Low"] - prev_close).abs(),
    ], axis=1).max(axis=1)
    df_d["ATR14"] = tr.rolling(14).mean()

    last = df_d.iloc[-1]
    prev = df_d.iloc[-2]
    cmp = float(last["Close"])
    ema20 = float(last["EMA20"])
    ema50 = float(last["EMA50"])
    atr14 = float(last["ATR14"]) if not np.isnan(last["ATR14"]) else cmp * 0.025

    res_20 = float(df_d["High"].iloc[-21:-1].max())
    sup_20 = float(df_d["Low"].iloc[-21:-1].min())
    res_60 = float(df_d["High"].iloc[-61:-1].max()) if len(df_d) >= 62 else res_20
    sup_60 = float(df_d["Low"].iloc[-61:-1].min()) if len(df_d) >= 62 else sup_20

    close_5d_ago = float(df_d["Close"].iloc[-6])
    runup_5d_pct = ((cmp - close_5d_ago) / close_5d_ago) * 100.0
    gap_up_pct = ((float(last["Open"]) - float(prev["Close"])) / float(prev["Close"])) * 100.0

    avg_vol_20 = float(df_d["Volume"].iloc[-21:-1].mean())
    vol_ratio = float(last["Volume"]) / avg_vol_20 if avg_vol_20 > 0 else 1.0
    avg_daily_turnover_cr = (avg_vol_20 * cmp) / 1e7

    last_open = float(last["Open"])
    last_candle_green = cmp > last_open
    last_range = max(float(last["High"]) - float(last["Low"]), 1e-6)
    last_close_pos = (cmp - float(last["Low"])) / last_range
    red_vol_trap = (not last_candle_green) and vol_ratio >= 1.8 and last_close_pos <= 0.40

    pa = detect_price_action_patterns(df_d, plot_window=65, pivot_order=4)

    mcap_cr = None
    try:
        fi = tk.fast_info
        raw_mc = getattr(fi, "market_cap", None)
        if not raw_mc:
            info = tk.info or {}
            raw_mc = info.get("marketCap")
        if raw_mc:
            mcap_cr = round(float(raw_mc) / 1e7, 1)
    except Exception:
        pass

    vwap_15m = None
    if chart_path:
        try:
            df_15 = tk.history(period="2d", interval="15m")
            if df_15 is not None and len(df_15) > 5:
                if isinstance(df_15.columns, pd.MultiIndex):
                    df_15.columns = df_15.columns.get_level_values(0)
                today_date = df_15.index[-1].date()
                df_today = df_15[df_15.index.date == today_date]
                if len(df_today) > 0 and df_today["Volume"].sum() > 0:
                    tp = (df_today["High"] + df_today["Low"] + df_today["Close"]) / 3.0
                    vwap_15m = round(float((tp * df_today["Volume"]).sum() / df_today["Volume"].sum()), 2)
        except Exception:
            pass

    if cmp > res_20:
        structure = "20-Day Consolidation Breakout"
    elif cmp < sup_20:
        structure = "20-Day Support Breakdown (Bearish)"
    elif cmp > ema20 and ema20 > ema50:
        structure = "Bullish Uptrend (Above 20 & 50 EMA)"
    elif cmp < ema20 and ema20 < ema50:
        structure = "Bearish Downtrend (Below 20 & 50 EMA)"
    elif abs(cmp - sup_20) / cmp < 0.03:
        structure = "Near 20-Day Support Zone"
    elif cmp < ema50:
        structure = "Below 50 EMA (Weak)"
    else:
        structure = "Sideways Consolidation"

    suggested_sl = round(max(sup_20 * 0.99, cmp - 1.5 * atr14), 2)
    risk = max(cmp - suggested_sl, atr14)
    suggested_t1 = round(cmp + 1.8 * risk, 2)
    suggested_t2 = round(max(res_60, cmp + 3.0 * risk), 2)

    short_sl = round(min(res_20 * 1.01, cmp + 1.5 * atr14), 2)
    if short_sl <= cmp * 1.01:
        short_sl = round(cmp + 1.5 * atr14, 2)
    s_risk = max(short_sl - cmp, atr14)
    short_t1 = round(max(cmp - 1.8 * s_risk, cmp * 0.72), 2)
    short_t2 = round(max(min(sup_60, cmp - 3.0 * s_risk), cmp * 0.55), 2)

    if chart_path:
        plot_df = df_d.iloc[-65:].copy()
        apds = [
            mpf.make_addplot(plot_df["EMA20"], color="#2563eb", width=1.2),
            mpf.make_addplot(plot_df["EMA50"], color="#ea580c", width=1.2),
        ]
        if side == "SHORT":
            hlines = dict(
                hlines=[res_20, sup_20, short_sl, short_t1],
                colors=["#dc2626", "#16a34a", "#7f1d1d", "#7c3aed"],
                linestyle=["--", "--", ":", "-."],
                linewidths=[1.0, 1.0, 1.2, 1.2],
            )
            side_lbl = " [SHORT]"
        else:
            hlines = dict(
                hlines=[res_20, sup_20, suggested_sl, suggested_t1],
                colors=["#dc2626", "#16a34a", "#7f1d1d", "#059669"],
                linestyle=["--", "--", ":", "-."],
                linewidths=[1.0, 1.0, 1.1, 1.1],
            )
            side_lbl = ""

        mc = mpf.make_marketcolors(up="#16a34a", down="#dc2626", inherit=True)
        style = mpf.make_mpf_style(marketcolors=mc, gridstyle=":", facecolor="#ffffff")

        extra = f" | {subtitle_tag}" if subtitle_tag else ""
        title = (
            f"{symbol}{side_lbl} | CMP: Rs.{cmp:.2f} | 5D: {runup_5d_pct:+.1f}% | "
            f"Vol: {vol_ratio:.1f}x{extra}"
        )
        plot_kwargs = dict(
            type="candle",
            volume=True,
            addplot=apds,
            hlines=hlines,
            style=style,
            title=title,
            figsize=(11, 6.5),
            savefig=dict(fname=chart_path, dpi=130, bbox_inches="tight"),
        )
        if pa.get("alines") and side == "LONG":
            try:
                mpf.plot(
                    plot_df,
                    alines=dict(alines=pa["alines"], colors=pa["alines_colors"], linewidths=1.6),
                    **plot_kwargs,
                )
            except Exception as e:
                print(f"Daily alines fallback ({symbol}): {e}")
                mpf.plot(plot_df, **plot_kwargs)
        else:
            mpf.plot(plot_df, **plot_kwargs)

    return {
        "symbol": symbol,
        "cmp": round(cmp, 2),
        "mcap_cr": mcap_cr,
        "ema20": round(ema20, 2),
        "ema50": round(ema50, 2),
        "atr14": round(atr14, 2),
        "vwap_15m": vwap_15m,
        "res_20": round(res_20, 2),
        "sup_20": round(sup_20, 2),
        "res_60": round(res_60, 2),
        "sup_60": round(sup_60, 2),
        "runup_5d_pct": round(runup_5d_pct, 2),
        "gap_up_pct": round(gap_up_pct, 2),
        "vol_ratio": round(vol_ratio, 2),
        "last_candle_green": last_candle_green,
        "red_vol_trap": red_vol_trap,
        "avg_turnover_cr": round(avg_daily_turnover_cr, 2),
        "structure": structure,
        "pa": pa,
        "base_sl": suggested_sl,
        "base_t1": suggested_t1,
        "base_t2": suggested_t2,
        "short_sl": short_sl,
        "short_t1": short_t1,
        "short_t2": short_t2,
    }


# ================== GEMINI AI ANALYZER ==================
def call_gemini(prompt, expect_json=True):
    global LAST_GEMINI_ERROR
    LAST_GEMINI_ERROR = ""
    if not GEMINI_API_KEY:
        LAST_GEMINI_ERROR = "GEMINI_API_KEY secret is empty"
        return None

    headers = {
        "Content-Type": "application/json",
        "x-goog-api-key": GEMINI_API_KEY,
    }
    payload = {"contents": [{"parts": [{"text": prompt}]}]}
    if expect_json:
        payload["generationConfig"] = {"responseMimeType": "application/json"}

    for model_name in GEMINI_MODELS:
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model_name}:generateContent"
        try:
            r = requests.post(url, headers=headers, json=payload, timeout=45)
            if r.status_code == 200:
                txt = r.json()["candidates"][0]["content"]["parts"][0]["text"].strip()
                if expect_json:
                    txt = re.sub(r"^```json\s*|\s*```$", "", txt, flags=re.IGNORECASE).strip()
                    return json.loads(txt)
                return txt
            else:
                LAST_GEMINI_ERROR = f"{model_name} HTTP {r.status_code}: {r.text[:140]}"
                print(f"Gemini error: {LAST_GEMINI_ERROR}")
        except Exception as e:
            LAST_GEMINI_ERROR = f"{model_name} err: {str(e)[:120]}"
    return None


def slim_tech_for_ai(tech):
    if not tech:
        return {}
    out = {k: v for k, v in tech.items() if k != "pa"}
    out["patterns_detected"] = tech.get("pa", {}).get("patterns", [])
    return out


def slim_stage2_for_ai(st2):
    if not st2:
        return {}
    out = {k: v for k, v in st2.items() if k != "pa"}
    out["patterns_detected"] = st2.get("pa", {}).get("patterns", [])
    return out


def analyze_filing_with_ai(meta, headline, pdf_text, tech, deliv, base_prob, stage2=None, fo_oi=None, is_weekend_deep=False):
    ctx = "Weekend High-Impact Catalyst Deep Analysis for Monday Open" if is_weekend_deep else "Live/After-Market Filing Alert"
    prompt = f"""
You are a senior Indian Equity Momentum, Options OI & Price Action Analyst tracking Nifty 500 & F&O stocks ({ctx}).
Analyze this corporate announcement + Daily technicals + Price Action Patterns + Weekly Stage-2/4/RS/Fundamentals + BC Delivery + F&O Option Chain OI strictly:

STOCK: {meta['symbol']} ({meta['name']}) | F&O: {meta['is_fno']} | Nifty500: {meta['is_n500']}
HEADLINE: {headline}
DAILY TECHNICALS & PATTERNS: {json.dumps(slim_tech_for_ai(tech))}
WEEKLY STAGE-2/4, RS & FUNDAMENTALS: {json.dumps(slim_stage2_for_ai(stage2)) if stage2 else "Not available"}
BC DELIVERY DATA: {json.dumps(deliv) if deliv else "Not available"}
F&O OPTION CHAIN OI (PE Support / CE Resistance / PCR): {json.dumps(fo_oi) if fo_oi else "Non-F&O / Not available"}
QUANT BASELINE WIN PROBABILITY: {base_prob}%
PDF EXCERPT:
{pdf_text[:9000] if pdf_text else "PDF text unavailable; rely strictly on headline."}

STRICT FILTERING & DUAL-SIDE RULES:
1. REJECT ("pass_alert": false) ONLY if routine subsidiary incorporation with tiny capital, procedural compliance, minor tax demand (<0.1% of mcap), off-market family transfer, or MoU without binding value.
2. PASS ("pass_alert": true) for genuine high-impact POSITIVE catalysts (Firm Order Win, USFDA Approval, Production Start, Capex/M&A, Strong Results, Promoter Buy, Rating Upgrade) OR genuine high-impact NEGATIVE catalysts (Major Regulatory/USFDA OAI Warning, Large Penalty/Tax Raid, Order Cancellation, KMP/Auditor Resignation, Credit Downgrade, Weak Results/Loss Shock, Plant Shutdown).
3. DIRECTION RULE:
   - If POSITIVE: Entry for BUY, Stop-Loss BELOW entry, Targets ABOVE entry.
   - If NEGATIVE: Provide a SHORT / SELL plan! Entry for SHORT/SELL, Stop-Loss ABOVE entry (near short_sl / resistance / CE wall), Target 1 & Target 2 BELOW entry (near short_t1 / short_t2 / PE support). Set trade_type to "SHORT / PE" (if F&O) or "INTRADAY SHORT" (if Non-F&O).
4. WARNINGS RULE: Include ONLY genuine RED FLAGS in "warnings". Leave [] if clean!
5. WINNING PROBABILITY: Calibrate realistic "win_probability" (integer 40 to 90).
6. NAMING RULE: Never write the word "Bhavcopy" anywhere in your output — always write "BC" or "Delivery".

Return ONLY valid JSON:
{{
  "pass_alert": true or false,
  "sentiment": "STRONG POSITIVE" | "POSITIVE" | "NEGATIVE" | "STRONG NEGATIVE" | "NEUTRAL",
  "score": 1 to 10 (number),
  "win_probability": 40 to 90 (integer),
  "category": "Order Win / USFDA / Production / Capex / Promoter Buy / M&A / Regulatory Penalty / Resignation / Downgrade / Results",
  "firm_order_or_mou": "Firm Order / MoU-LoI / Negative Event / N/A",
  "order_impact": "Concise impact summary (value vs mcap & execution timeline)",
  "trade_type": "INTRADAY" | "SWING" | "POSITIONAL" | "SHORT / PE" | "INTRADAY SHORT" | "AVOID",
  "entry_zone": "Exact Rs range & trigger condition",
  "stop_loss": "Exact Rs level & technical reason",
  "target_1": "Exact Rs level",
  "target_2": "Exact Rs level",
  "risk_reward": "e.g. 1:2.4",
  "warnings": ["ONLY real red flags; leave [] if none"],
  "summary_tanglish": ["Bullet 1 in crisp Tanglish on catalyst", "Bullet 2 on Price Action / Weekly Trend / F&O OI & BC delivery", "Bullet 3 on exact execution plan"]
}}
"""
    return call_gemini(prompt, expect_json=True)


def analyze_accumulation_with_ai(cand, tech, base_prob, stage2=None, fo_oi=None):
    prompt = f"""
You are a senior Institutional Order-Flow, Options OI & Price Action Strategist for Indian Equities (NSE Nifty 500 & F&O).
This stock passed our strict BC Delivery Volume Scanner AND is trading ABOVE its 50 EMA.

STOCK: {cand['symbol']} ({cand['meta']['name']}) | F&O: {cand['meta']['is_fno']}
BC DELIVERY DATA ({cand['bhav_date']}):
- Delivery %: {cand['deliv_pct']}% (5-Day Avg: {cand['avg_5d_deliv_pct']}%)
- Delivery Quantity Spike: {cand['deliv_qty_ratio']}x of 5-Day Average ({cand['deliv_qty']:,} shares)
- Single-Day Delivery Value: Rs. {cand['deliv_val_cr']} Cr
- 1-Day Price Change: {cand['chg_1d_pct']:+.2f}% | Close Position: {cand['close_pos_pct']}%
- Strong Delivery Streak (Last 3 Days): {cand['buildup_3d_streak']}/3 days
- Quant Baseline Win Probability: {base_prob}%

DAILY TECHNICALS & PATTERNS: {json.dumps(slim_tech_for_ai(tech))}
WEEKLY STAGE-2, RS & FUNDAMENTALS: {json.dumps(slim_stage2_for_ai(stage2)) if stage2 else "Not available"}
F&O OPTION CHAIN OI: {json.dumps(fo_oi) if fo_oi else "Non-F&O / Not available"}

EVALUATION RULES:
1. Confirm GENUINE SILENT ACCUMULATION (mention Trendline BO / S/R / VCP / W-Pattern / Stage-2 & F&O PE/CE OI buildup if available).
2. If red distribution volume or poor risk-reward -> set "pass_alert": false.
3. Calibrate realistic "win_probability" (integer 50 to 90) anchored near {base_prob}%.
4. Put ONLY real red flags in "warnings" (or [] if clean).
5. NAMING RULE: Never write the word "Bhavcopy" anywhere in your output — always write "BC" or "Delivery".

Return ONLY valid JSON:
{{
  "pass_alert": true or false,
  "conviction": "HIGH" | "MEDIUM" | "LOW",
  "score": 1 to 10 (number),
  "win_probability": 50 to 90 (integer),
  "accumulation_type": "Base Accumulation / Support Absorption / Pre-Breakout Buildup / Trendline BO Accumulation",
  "trade_type": "SWING" | "POSITIONAL" | "AVOID",
  "entry_zone": "Exact Rs range & trigger",
  "stop_loss": "Exact Rs level & reason",
  "target_1": "Exact Rs level",
  "target_2": "Exact Rs level",
  "risk_reward": "e.g. 1:2.5",
  "warnings": ["ONLY real red flags, else []"],
  "summary_tanglish": ["Bullet 1 on BC delivery volume buildup", "Bullet 2 on Price Action + Weekly Stage-2 / F&O OI strength", "Bullet 3 on exact entry/SL discipline"]
}}
"""
    return call_gemini(prompt, expect_json=True)


def analyze_distribution_with_ai(cand, tech, base_prob, stage4=None, fo_oi=None):
    prompt = f"""
You are a senior Institutional Short-Selling, Options OI & Distribution Strategist for Indian F&O Equities.
This F&O stock passed our strict BC Institutional Distribution Scanner (Heavy delivery spike on a red weak close + Bearish technical breakdown).

STOCK: {cand['symbol']} ({cand['meta']['name']}) | F&O: True
BC DISTRIBUTION DATA ({cand['bhav_date']}):
- Delivery %: {cand['deliv_pct']}% (5-Day Avg: {cand['avg_5d_deliv_pct']}%)
- Delivery Quantity Spike: {cand['deliv_qty_ratio']}x of 5-Day Average ({cand['deliv_qty']:,} shares)
- Single-Day Delivery Selling Value: Rs. {cand['deliv_val_cr']} Cr
- 1-Day Price Drop: {cand['chg_1d_pct']:+.2f}% | Close Position: {cand['close_pos_pct']}% (Weak close near low)
- Red Distribution Streak (Last 3 Days): {cand['dist_3d_streak']}/3 days
- Quant Baseline Short Win Probability: {base_prob}%

DAILY TECHNICALS (Use short_sl ABOVE entry, short_t1 & short_t2 BELOW entry): {json.dumps(slim_tech_for_ai(tech))}
WEEKLY TREND & RS: {json.dumps(slim_stage2_for_ai(stage4)) if stage4 else "Not available"}
F&O OPTION CHAIN OI: {json.dumps(fo_oi) if fo_oi else "Not available"}

EVALUATION RULES:
1. Confirm GENUINE INSTITUTIONAL DISTRIBUTION / SHORT SETUP (factor bearish structure, heavy CE resistance wall / low PCR if available).
2. Stop-Loss MUST be ABOVE entry (near short_sl / EMA20 / CE resistance). Targets MUST be BELOW entry (near short_t1 / short_t2 / PE support).
3. If stock is already oversold or sitting on strong PE writing support with bad R:R -> set "pass_alert": false.
4. Calibrate realistic "win_probability" (integer 50 to 88) anchored near {base_prob}%.
5. NAMING RULE: Never write the word "Bhavcopy" anywhere — always write "BC" or "Delivery".

Return ONLY valid JSON:
{{
  "pass_alert": true or false,
  "conviction": "HIGH" | "MEDIUM" | "LOW",
  "score": 1 to 10 (number),
  "win_probability": 50 to 88 (integer),
  "distribution_type": "Support Breakdown Selling / Institutional Supply Dump / Lower-High Rejection / Bearish F&O Buildup",
  "trade_type": "SWING SHORT / PE" | "POSITIONAL SHORT" | "AVOID",
  "entry_zone": "Exact Rs short entry range & breakdown trigger",
  "stop_loss": "Exact Rs SL ABOVE entry & reason",
  "target_1": "Exact Rs level BELOW entry",
  "target_2": "Exact Rs level BELOW entry",
  "risk_reward": "e.g. 1:2.2",
  "warnings": ["ONLY real red flags, else []"],
  "summary_tanglish": ["Bullet 1 on BC institutional delivery selling", "Bullet 2 on Chart breakdown + F&O CE/PE OI & PCR confirmation", "Bullet 3 on exact short / PE execution & strict SL"]
}}
"""
    return call_gemini(prompt, expect_json=True)


def analyze_stage2_with_ai(meta, st2, deliv, base_prob, fo_oi=None):
    prompt = f"""
You are a master Stan Weinstein Stage-2, Options OI & Price Action Positional Strategist for NSE Nifty 500 & F&O stocks.
This stock passed ALL strict sniper gates:
- 30-Week MA Rising & Price Above 30W-MA
- GREEN Weekly Volume Expansion (NO red distribution trap!)
- Profitable Fundamental Growth (NO loss-making companies!)
- Outperforming Nifty 500 (Positive Relative Strength)
- Price Action Patterns (Base BO / Trendline BO / Ascending Triangle / VCP / Cup & Handle / Bull Flag / W-Pattern)

STOCK: {meta['symbol']} ({meta['name']}) | F&O: {meta['is_fno']}
WEEKLY STAGE-2, PATTERNS & FUNDAMENTALS:
{json.dumps(slim_stage2_for_ai(st2))}
LATEST BC DELIVERY DATA:
{json.dumps(deliv) if deliv else "Not available"}
F&O OPTION CHAIN OI:
{json.dumps(fo_oi) if fo_oi else "Non-F&O / Not available"}
QUANT BASELINE WIN PROBABILITY: {base_prob}%

EVALUATION RULES:
1. Verify quality of Stage-2 positional setup. If overextended (>22% above 30W-MA) or still waiting below major resistance, clearly instruct to wait for pullback/breakout in entry_zone.
2. Provide Positional Entry Zone, Weekly Closing Stop-Loss (below base / 30W-MA / trendline), and Positional Targets (T1: 12-20%, T2: 25-40%).
3. Calibrate realistic "win_probability" (integer 55 to 90) anchored near {base_prob}%.
4. Put ONLY real red flags in "warnings" (or [] if clean).
5. NAMING RULE: Never write the word "Bhavcopy" anywhere in your output — always write "BC" or "Delivery".

Return ONLY valid JSON:
{{
  "pass_alert": true or false,
  "conviction": "HIGH" | "MEDIUM" | "LOW",
  "score": 1 to 10 (number),
  "win_probability": 55 to 90 (integer),
  "pattern_type": "Concise name combining detected patterns e.g. Stage-2 Base + Trendline BO / VCP / W-Pattern",
  "entry_zone": "Exact Rs range & weekly/daily trigger",
  "stop_loss": "Exact Rs weekly closing SL & technical reason",
  "target_1": "Exact Rs level (Medium-term)",
  "target_2": "Exact Rs level (Positional)",
  "risk_reward": "e.g. 1:2.8",
  "warnings": ["ONLY real red flags, else []"],
  "summary_tanglish": ["Bullet 1 on 30-Week MA & detected Price Action / Trendline breakout", "Bullet 2 on Green Volume, Relative Strength, F&O OI & Profitable Growth", "Bullet 3 on Positional holding plan & Weekly SL rule"]
}}
"""
    return call_gemini(prompt, expect_json=True)


def analyze_stage4_with_ai(meta, st4, deliv, base_prob, fo_oi=None):
    prompt = f"""
You are a master Stan Weinstein Stage-4 Breakdown & F&O Positional Short Strategist for NSE F&O stocks.
This F&O stock passed ALL strict Bearish Stage-4 breakdown gates:
- 30-Week MA Falling & Price Below 30W-MA
- Heavy RED Weekly Distribution Volume
- Underperforming Nifty 500 (Negative Relative Strength)

STOCK: {meta['symbol']} ({meta['name']}) | F&O: True
WEEKLY STAGE-4 BREAKDOWN & FUNDAMENTALS (Use wk_short_sl ABOVE entry, wk_short_t1 & wk_short_t2 BELOW entry):
{json.dumps(slim_stage2_for_ai(st4))}
LATEST BC DELIVERY DATA:
{json.dumps(deliv) if deliv else "Not available"}
F&O OPTION CHAIN OI:
{json.dumps(fo_oi) if fo_oi else "Not available"}
QUANT BASELINE SHORT WIN PROBABILITY: {base_prob}%

EVALUATION RULES:
1. Verify quality of Stage-4 positional short setup. Stop-Loss MUST be ABOVE entry (weekly close above 30W-MA / swing high). Targets MUST be BELOW entry.
2. If overextended (>24% below 30W-MA), instruct to wait for dead-cat bounce / pullback to 10W-MA before shorting.
3. Calibrate realistic "win_probability" (integer 55 to 88) anchored near {base_prob}%.
4. NAMING RULE: Never write the word "Bhavcopy" anywhere — always write "BC" or "Delivery".

Return ONLY valid JSON:
{{
  "pass_alert": true or false,
  "conviction": "HIGH" | "MEDIUM" | "LOW",
  "score": 1 to 10 (number),
  "win_probability": 55 to 88 (integer),
  "pattern_type": "e.g. Stage-4 Base Breakdown / Falling 30W-MA Rejection",
  "entry_zone": "Exact Rs short entry zone & trigger",
  "stop_loss": "Exact Rs weekly closing SL ABOVE entry & reason",
  "target_1": "Exact Rs level BELOW entry",
  "target_2": "Exact Rs level BELOW entry",
  "risk_reward": "e.g. 1:2.4",
  "warnings": ["ONLY real red flags, else []"],
  "summary_tanglish": ["Bullet 1 on Falling 30-Week MA & support breakdown", "Bullet 2 on Heavy Red Volume, weak RS & F&O CE resistance wall", "Bullet 3 on F&O Futures / PE shorting plan & strict weekly SL"]
}}
"""
    return call_gemini(prompt, expect_json=True)


# ================== MODE 0: SELF-TEST MODE ==================
def run_test_mode():
    print("Running Self-Test Mode...")
    now = datetime.now(IST)
    universe = get_universe_map(force_refresh=False)
    fno_cnt = sum(1 for v in universe.values() if v.get("is_fno"))

    cues_block, _ = fetch_market_cues()
    filings, stats = fetch_all_announcements(
        universe, (now - timedelta(days=2)).strftime("%Y%m%d"), now.strftime("%Y%m%d"), max_pages=1
    )
    bhav_days = update_bhavcopy_cache(universe, needed_days=6)
    latest_bhav = sorted(bhav_days.keys(), reverse=True)[0] if bhav_days else "None"
    fo_cache = update_fo_oi_cache()
    fo_cnt = len(fo_cache.get("stocks", {}))
    fo_dt = fo_cache.get("date", "None")

    ai_ping = call_gemini("Reply in 1 short Tanglish line: Full Dual-Side BUY + F&O SHORT Sniper Bot ready!", expect_json=False)
    ai_status = ai_ping if ai_ping else f"FAILED ({LAST_GEMINI_ERROR})"

    chart_file = "/tmp/test_chart.png"
    tech = analyze_technicals_and_plot("RELIANCE", chart_path=chart_file)
    st2 = get_symbol_stage2_and_fundamentals("RELIANCE")
    rel_deliv = get_symbol_delivery_summary("RELIANCE", bhav_days)
    rel_oi = get_symbol_fo_oi_summary("RELIANCE", tech["cmp"] if tech else 0, fo_cache)
    base_prob = compute_base_win_prob(tech, rel_deliv, 7.5, stage2=st2)

    all_ok = len(universe) > 100 and bool(ai_ping) and bool(tech) and len(bhav_days) >= 2 and fo_cnt > 50
    header = "✅ <b>Nse500_live_news_bot — ALL SYSTEMS PASS (BUY + SHORT)</b>" if all_ok else "⚠️ <b>Nse500_live_news_bot — CHECK STATUS</b>"

    report = (
        f"{header}\n\n"
        f"{cues_block}\n\n"
        f"• <b>Time (IST):</b> {now.strftime('%d %b %Y, %I:%M %p')}\n"
        f"• <b>Nifty 500 + F&amp;O Mapped:</b> {len(universe)} stocks (F&amp;O: {fno_cnt})\n"
        f"• <b>News Feeds:</b> NSE RSS: {stats['nse_rss']} | BSE RSS: {stats['bse_rss']} (Matched: {len(filings)})\n"
        f"• <b>BC Cache:</b> {len(bhav_days)} trading days (Latest: {latest_bhav})\n"
        f"• <b>F&amp;O Option Chain Cache:</b> {fo_cnt} stocks (Latest: {fo_dt})\n"
        f"• <b>Gemini AI:</b> {esc(ai_status)}\n"
        f"{format_patterns_line(tech.get('pa') if tech else None)}"
        f"{format_fo_oi_line(rel_oi)}"
        f"{format_stage2_booster_line(st2)}"
        f"• <b>RELIANCE Sample:</b> CMP ₹{tech['cmp'] if tech else 'Err'} | Win Prob: <b>{base_prob}%</b>"
    )
    send_chart_and_report(chart_file, f"📊 RELIANCE Test Chart | {now.strftime('%d %b %Y')}", report)


# ================== MODE 1: LIVE & AFTER-MARKET NEWS (BUY + SELL/SHORT) ==================
def run_live_mode():
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    today_str = now.strftime("%Y%m%d")
    prev_str = (now - timedelta(days=1)).strftime("%Y%m%d")
    is_weekend_window = (now.weekday() == 4 and now.hour >= 15) or now.weekday() in (5, 6)

    universe = get_universe_map()
    if not universe:
        return

    bhav_days = load_json(BHAV_CACHE, {}).get("days", {})
    fo_cache = load_json(FO_OI_CACHE, {})
    db = load_json(DB_FILE, default_db())
    sent_set = set(db.get("sent_ids", []))
    sent_sym_days = set(db.get("sent_sym_days", []))
    daily_log = db.get("daily_log", [])
    wk_buf = db.get("weekend_buffer", [])
    wk_buf_ids = {x.get("id") for x in wk_buf}

    filings, _ = fetch_all_announcements(universe, prev_str, today_str, max_pages=3)
    alerts_sent = 0
    live_pos_syms = []
    live_neg_syms = []

    for f in filings:
        fid = f["id"]
        meta = f["meta"]
        headline = f["headline"]

        if is_weekend_window and is_relevant_headline(headline, f["category"]) and fid not in wk_buf_ids:
            wk_buf.append({
                "id": fid,
                "date": today_key,
                "symbol": meta["symbol"],
                "name": meta["name"],
                "is_fno": meta["is_fno"],
                "is_n500": meta["is_n500"],
                "tag": "F&O" if meta["is_fno"] else "Nifty 500",
                "source": f["source"],
                "time": f["time"],
                "headline": headline[:240],
                "pdf_url": f["pdf_url"],
            })
            wk_buf_ids.add(fid)

        sym_day_key = f"{today_key}:{meta['symbol']}"
        if fid in sent_set or sym_day_key in sent_sym_days:
            continue

        if not is_relevant_headline(headline, f["category"]):
            sent_set.add(fid)
            continue

        print(f"Analyzing [{meta['symbol']}] ({f['source']}): {headline[:80]}")
        deliv = get_symbol_delivery_summary(meta["symbol"], bhav_days)
        st2 = get_symbol_stage2_and_fundamentals(meta["symbol"])
        is_super = bool(deliv and deliv.get("deliv_qty_ratio", 0) >= 1.5 and deliv.get("deliv_pct", 0) >= 50.0)
        deliv_tag = f"Deliv: {deliv['deliv_pct']}% ({deliv['deliv_qty_ratio']}x)" if deliv else ""

        chart_file = f"/tmp/{meta['symbol']}.png"
        tech = analyze_technicals_and_plot(meta["symbol"], chart_path=chart_file, subtitle_tag=deliv_tag, side="LONG")
        if not tech:
            sent_set.add(fid)
            continue

        fo_oi = get_symbol_fo_oi_summary(meta["symbol"], tech["cmp"], fo_cache) if meta["is_fno"] else None
        base_prob = compute_base_win_prob(tech, deliv, 7.5, is_super_pick=is_super, stage2=st2)
        pdf_text, pdf_url = extract_pdf_text(f["pdf_url"])
        ai = analyze_filing_with_ai(meta, headline, pdf_text, tech, deliv, base_prob, stage2=st2, fo_oi=fo_oi)
        sent_set.add(fid)

        if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 7.0:
            continue

        sentiment_str = str(ai.get("sentiment", "")).upper()
        is_negative = "NEGATIVE" in sentiment_str

        if is_negative:
            analyze_technicals_and_plot(meta["symbol"], chart_path=chart_file, subtitle_tag=deliv_tag, side="SHORT")
            short_base = compute_short_win_prob(tech, deliv, ai.get("score", 7.0), is_super_short=is_super, stage4=st2, fo_oi=fo_oi)
            raw_prob = parse_win_prob(ai.get("win_probability"), short_base)
            action_txt, win_prob, gate_warns = determine_short_action_verdict(
                tech=tech, stage4=st2, win_prob=raw_prob, is_fno=meta["is_fno"], is_weekly_mode=False
            )
            icon = "🔴"
            super_badge = " 🔥 <b>SUPER SHORT (Neg News + BC)</b>" if (is_super and meta["is_fno"]) else ""
            plan_hdr = "FULL SHORT / SELL PLAN"
        else:
            raw_prob = parse_win_prob(
                ai.get("win_probability"),
                compute_base_win_prob(tech, deliv, ai.get("score", 7.0), is_super, st2),
            )
            action_txt, win_prob, gate_warns = determine_action_verdict(tech=tech, stage2=st2, win_prob=raw_prob, is_weekly_mode=False)
            icon = "🟢"
            super_badge = " 🔥 <b>SUPER PICK (News + BC)</b>" if is_super else ""
            plan_hdr = "FULL TRADE PLAN"

        tag = "F&O + Nifty 500" if meta["is_fno"] else "Nifty 500"
        mcap_val = tech.get("mcap_cr") or (st2.get("mcap_cr") if st2 else None)
        mcap_txt = f"₹{mcap_val:,.0f} Cr" if mcap_val else "N/A"
        deliv_line = (
            f"📦 <b>BC Delivery ({deliv['bhav_date']}):</b> {deliv['deliv_pct']}% "
            f"(<b>{deliv['deliv_qty_ratio']}x</b> 5D avg | ₹{deliv['deliv_val_cr']} Cr)\n"
            if deliv else ""
        )
        pa_line = format_patterns_line(tech.get("pa")) if not is_negative else ""
        oi_line = format_fo_oi_line(fo_oi)
        st2_line = format_stage2_booster_line(st2)
        warns = [w for w in ai.get("warnings", []) if str(w).strip()] + gate_warns
        warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in dict.fromkeys(warns)]) if warns else "✅ No major red flags"

        short_cap = (
            f"{icon} <b>AI NEWS ALERT: {esc(meta['symbol'])}</b> ({esc(tag)}){super_badge}\n"
            f"<b>ACTION: {esc(action_txt)}</b>\n"
            f"<b>{esc(ai.get('sentiment'))}</b> | Score: <b>{esc(ai.get('score'))}/10</b> | Win Prob: <b>{win_prob}%</b>\n"
            f"CMP: ₹{tech['cmp']} | Mcap: {mcap_txt}"
        )

        full_report = (
            f"{icon} <b>{esc(meta['symbol'])} — {plan_hdr}</b> ({esc(ai.get('category'))}){super_badge}\n"
            f"🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
            f"<b>Event/Impact:</b> {esc(ai.get('order_impact', 'N/A'))} ({esc(ai.get('firm_order_or_mou', 'N/A'))})\n"
            f"<b>Source/Time:</b> {esc(f['source'])} | {esc(f['time'])}\n"
            f"{deliv_line}"
            f"{oi_line}"
            f"{pa_line}"
            f"{st2_line}"
            f"📊 <b>Chart:</b> {esc(tech['structure'])} | 5D: {tech['runup_5d_pct']:+.1f}% | Vol: {tech['vol_ratio']}x | VWAP(15m): ₹{tech['vwap_15m'] or 'N/A'}\n\n"
            f"🎯 <b>Trade Type:</b> <b>{esc(ai.get('trade_type'))}</b> | 🎲 <b>Winning Probability: {win_prob}%</b>\n"
            f"• <b>Entry Zone:</b> {esc(ai.get('entry_zone'))}\n"
            f"• <b>Stop-Loss:</b> {esc(ai.get('stop_loss'))}\n"
            f"• <b>Targets:</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n"
            f"• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
            f"🧠 <b>AI Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
            f"<b>Risk Checks:</b>\n{warn_txt}\n"
            f"📄 <a href=\"{pdf_url}\">Original Exchange Filing PDF</a>"
        )

        send_chart_and_report(chart_file, short_cap, full_report)
        sent_sym_days.add(sym_day_key)

        if "POSITIVE" in sentiment_str and "AVOID" not in action_txt and str(ai.get("trade_type", "")) != "AVOID":
            live_pos_syms.append(meta["symbol"])
            entry_num = extract_price_near(ai.get("entry_zone"), tech["cmp"], tech["cmp"])
            sl_num = extract_price_near(ai.get("stop_loss"), tech["cmp"], tech["base_sl"])
            t1_num = extract_price_near(ai.get("target_1"), tech["cmp"], tech["base_t1"])
            if sl_num >= entry_num:
                sl_num = tech["base_sl"]
            if t1_num <= entry_num:
                t1_num = tech["base_t1"]
            record_pick(db, today_key, meta["symbol"], "LIVE_NEWS", ai.get("trade_type", "SWING"),
                        entry_num, sl_num, t1_num, win_prob, ai.get("category", ""), side="LONG")
        elif is_negative and meta["is_fno"] and str(ai.get("trade_type", "")) != "AVOID":
            live_neg_syms.append(meta["symbol"])
            entry_num = extract_price_near(ai.get("entry_zone"), tech["cmp"], tech["cmp"])
            sl_num = extract_price_near(ai.get("stop_loss"), tech["cmp"], tech["short_sl"])
            t1_num = extract_price_near(ai.get("target_1"), tech["cmp"], tech["short_t1"])
            if sl_num <= entry_num:
                sl_num = tech["short_sl"]
            if t1_num >= entry_num:
                t1_num = tech["short_t1"]
            record_pick(db, today_key, meta["symbol"], "LIVE_NEWS_SHORT", "SHORT / PE",
                        entry_num, sl_num, t1_num, win_prob, ai.get("category", "Neg News"), side="SHORT")

        daily_log.append({
            "date": today_key,
            "time": f["time"],
            "symbol": meta["symbol"],
            "is_fno": meta["is_fno"],
            "sentiment": ai.get("sentiment"),
            "score": ai.get("score"),
            "win_prob": win_prob,
            "action": action_txt,
            "category": ai.get("category"),
            "trade_type": ai.get("trade_type"),
            "entry": ai.get("entry_zone"),
            "sl": ai.get("stop_loss"),
            "t1": ai.get("target_1"),
            "headline": headline[:140],
        })
        alerts_sent += 1
        time.sleep(2)
        if alerts_sent >= 5:
            break

    if live_pos_syms:
        prev_live = db.get("recent_scans", {}).get("LIVE_NEWS", {}).get("symbols", [])
        save_scan_leaderboard(db, "LIVE_NEWS", today_key, live_pos_syms + prev_live)
    if live_neg_syms:
        prev_neg = db.get("recent_scans", {}).get("LIVE_NEWS_SHORT", {}).get("symbols", [])
        save_scan_leaderboard(db, "LIVE_NEWS_SHORT", today_key, live_neg_syms + prev_neg)

    cutoff_4d = (now - timedelta(days=4)).strftime("%Y-%m-%d")
    db["weekend_buffer"] = [x for x in wk_buf if x.get("date", "") >= cutoff_4d][-120:]
    db["sent_ids"] = list(sent_set)[-1500:]
    db["sent_sym_days"] = list(sent_sym_days)[-300:]
    db["daily_log"] = daily_log[-60:]
    save_json(DB_FILE, db)
    print(f"Live run complete. Alerts sent: {alerts_sent}")


# ================== MONDAY MORNING WEEKLY MASTER BUY & SHORT LIST ==================
def run_monday_master_buy_list(cues_block, cues_data):
    print("Generating Monday Weekly Master Buy & F&O Short List (Multi-Engine Confluence)...")
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    cutoff_4d = (now - timedelta(days=4)).strftime("%Y-%m-%d")

    universe = get_universe_map()
    _, by_sym, _ = build_lookup_tables(universe)
    bhav_days = load_json(BHAV_CACHE, {}).get("days", {})
    fo_cache = update_fo_oi_cache()
    db = load_json(DB_FILE, default_db())

    # ---------- 1. LONG SIDE CONFLUENCE ----------
    eng_short = {
        "STAGE2_WEEKLY": "STAGE-2",
        "ACCUMULATION": "BC",
        "WEEKEND_DIGEST": "NEWS-WKND",
        "LIVE_NEWS": "LIVE-NEWS",
    }

    agg = {}
    for p in db.get("picks_tracker", []):
        st = p.get("source_type", "")
        if st not in eng_short or p.get("date", "") < cutoff_4d:
            continue
        if p.get("status") == "LOSS":
            continue
        sym = p["symbol"].upper()
        item = agg.setdefault(sym, {
            "symbol": sym,
            "engines": set(),
            "best_prob": 0,
            "entry": p["entry"],
            "sl": p["sl"],
            "t1": p["t1"],
            "trade_type": p.get("trade_type", "SWING"),
            "notes": [],
            "priority_src": 0,
        })
        item["engines"].add(eng_short[st])
        item["best_prob"] = max(item["best_prob"], int(p.get("win_prob", 65)))
        if p.get("note"):
            item["notes"].append(p["note"])

        src_prio = {"STAGE2_WEEKLY": 4, "ACCUMULATION": 3, "WEEKEND_DIGEST": 2, "LIVE_NEWS": 1}.get(st, 0)
        if src_prio >= item["priority_src"]:
            item["priority_src"] = src_prio
            item["entry"] = p["entry"]
            item["sl"] = p["sl"]
            item["t1"] = p["t1"]
            item["trade_type"] = p.get("trade_type", "SWING")

    scan_overlap_counts = {}
    for eng_key, sc_info in db.get("recent_scans", {}).items():
        if eng_key not in eng_short or sc_info.get("date", "") < cutoff_4d:
            continue
        lbl = eng_short[eng_key]
        for sym in sc_info.get("symbols", []):
            sym = sym.upper()
            scan_overlap_counts.setdefault(sym, set()).add(lbl)
            if sym in agg:
                agg[sym]["engines"].add(lbl)

    for sym, eng_set in scan_overlap_counts.items():
        if len(eng_set) >= 2 and sym not in agg and sym in by_sym:
            tech_q = analyze_technicals_and_plot(sym, chart_path=None)
            if tech_q and tech_q["cmp"] >= tech_q["ema50"] and not tech_q.get("red_vol_trap"):
                dlv = get_symbol_delivery_summary(sym, bhav_days)
                bp = compute_base_win_prob(tech_q, dlv, 7.6, is_super_pick=True)
                agg[sym] = {
                    "symbol": sym,
                    "engines": set(eng_set),
                    "best_prob": bp,
                    "entry": tech_q["cmp"],
                    "sl": tech_q["base_sl"],
                    "t1": tech_q["base_t1"],
                    "trade_type": "SWING / POSITIONAL",
                    "notes": [f"Common across {' + '.join(sorted(eng_set))}"],
                    "priority_src": 3,
                }

    ranked = []
    for sym, item in agg.items():
        n_eng = len(item["engines"])
        boost = 10 if n_eng >= 3 else (6 if n_eng == 2 else 0)
        final_prob = int(min(92, item["best_prob"] + boost))
        if n_eng == 1 and final_prob < 68:
            continue
        item["n_eng"] = n_eng
        item["final_prob"] = final_prob
        item["is_fno"] = bool(by_sym.get(sym, {}).get("is_fno"))
        ranked.append(item)

    ranked.sort(key=lambda x: (1 if x["n_eng"] >= 2 else 0, x["n_eng"], x["final_prob"]), reverse=True)
    final_picks = ranked[:6]
    buy_syms = {x["symbol"] for x in final_picks}

    # ---------- 2. SHORT SIDE CONFLUENCE (F&O ONLY) ----------
    short_eng_map = {
        "STAGE4_WEEKLY": "STAGE-4",
        "DISTRIBUTION": "BC-DIST",
        "WEEKEND_SHORT": "WKND-NEG",
        "LIVE_NEWS_SHORT": "NEWS-NEG",
    }

    agg_short = {}
    for p in db.get("picks_tracker", []):
        st = p.get("source_type", "")
        if st not in short_eng_map or p.get("date", "") < cutoff_4d:
            continue
        if p.get("status") == "LOSS":
            continue
        sym = p["symbol"].upper()
        if sym in buy_syms or not by_sym.get(sym, {}).get("is_fno"):
            continue
        item = agg_short.setdefault(sym, {
            "symbol": sym,
            "engines": set(),
            "best_prob": 0,
            "entry": p["entry"],
            "sl": p["sl"],
            "t1": p["t1"],
            "trade_type": p.get("trade_type", "SHORT / PE"),
            "priority_src": 0,
        })
        item["engines"].add(short_eng_map[st])
        item["best_prob"] = max(item["best_prob"], int(p.get("win_prob", 65)))
        src_prio = {"STAGE4_WEEKLY": 4, "DISTRIBUTION": 3, "WEEKEND_SHORT": 2, "LIVE_NEWS_SHORT": 1}.get(st, 0)
        if src_prio >= item["priority_src"]:
            item["priority_src"] = src_prio
            item["entry"] = p["entry"]
            item["sl"] = p["sl"]
            item["t1"] = p["t1"]
            item["trade_type"] = p.get("trade_type", "SHORT / PE")

    short_overlaps = {}
    for eng_key, sc_info in db.get("recent_scans", {}).items():
        if eng_key not in short_eng_map or sc_info.get("date", "") < cutoff_4d:
            continue
        lbl = short_eng_map[eng_key]
        for sym in sc_info.get("symbols", []):
            sym = sym.upper()
            if sym in buy_syms or not by_sym.get(sym, {}).get("is_fno"):
                continue
            short_overlaps.setdefault(sym, set()).add(lbl)
            if sym in agg_short:
                agg_short[sym]["engines"].add(lbl)

    for sym, eng_set in short_overlaps.items():
        if len(eng_set) >= 2 and sym not in agg_short:
            tech_q = analyze_technicals_and_plot(sym, chart_path=None)
            if tech_q and tech_q["cmp"] <= tech_q["ema50"]:
                dlv = get_symbol_delivery_summary(sym, bhav_days)
                fo_oi = get_symbol_fo_oi_summary(sym, tech_q["cmp"], fo_cache)
                bp = compute_short_win_prob(tech_q, dlv, 7.6, is_super_short=True, fo_oi=fo_oi)
                agg_short[sym] = {
                    "symbol": sym,
                    "engines": set(eng_set),
                    "best_prob": bp,
                    "entry": tech_q["cmp"],
                    "sl": tech_q["short_sl"],
                    "t1": tech_q["short_t1"],
                    "trade_type": "SHORT / PE",
                    "priority_src": 3,
                }

    ranked_shorts = []
    for sym, item in agg_short.items():
        n_eng = len(item["engines"])
        boost = 8 if n_eng >= 2 else 0
        final_prob = int(min(90, item["best_prob"] + boost))
        if n_eng == 1 and final_prob < 70:
            continue
        item["n_eng"] = n_eng
        item["final_prob"] = final_prob
        ranked_shorts.append(item)

    ranked_shorts.sort(key=lambda x: (1 if x["n_eng"] >= 2 else 0, x["n_eng"], x["final_prob"]), reverse=True)
    final_shorts = ranked_shorts[:3]

    if not final_picks and not final_shorts:
        send_telegram_text(
            f"🎯 <b>MONDAY WEEKLY MASTER BUY &amp; SHORT LIST ({now.strftime('%d %b %Y')})</b>\n\n"
            f"{cues_block}\n\n"
            "Last 4 days-la BC / Stage-2 / Stage-4 / Weekend News qualified picks ethuvum illa. Live alerts-a watch pannunga."
        )
        return

    super_picks = [x for x in final_picks if x["n_eng"] >= 2]
    top_singles = [x for x in final_picks if x["n_eng"] == 1]

    def compact_oi_str(sym, entry_p, is_fno):
        if not is_fno:
            return ""
        oi = get_symbol_fo_oi_summary(sym, entry_p, fo_cache)
        if not oi:
            return ""
        pe = oi.get("pe_support")
        ce = oi.get("ce_resistance")
        parts = [f"PCR {oi['pcr']}"]
        if pe:
            parts.append(f"PE {pe['strike_str']} ({pe['buildup_type'].split()[0]} {pe['buildup_type'].split()[1]})")
        if ce:
            parts.append(f"CE {ce['strike_str']} ({ce['buildup_type'].split()[0]} {ce['buildup_type'].split()[1]})")
        return f"\n   ⛓️ {' | '.join(parts)}"

    hdr_title = (
        f"🎯 <b>MONDAY WEEKLY MASTER BUY &amp; SHORT LIST ({now.strftime('%d %b %Y')})</b>"
        if final_shorts else
        f"🎯 <b>MONDAY WEEKLY MASTER BUY LIST ({now.strftime('%d %b %Y')})</b>"
    )
    lines = [
        hdr_title,
        "<i>BC + Stage-2/4 Weekly + Weekend News merge panni indha vaarathukkaana Top Actionable Calls:</i>\n",
        cues_block,
    ]

    if super_picks:
        lines.append("\n────────────\n🔥 <b>SUPER CONFLUENCE BUYS (2+ Engines Matched — Highest Prob):</b>")
        for idx, sp in enumerate(super_picks, 1):
            tag = "F&amp;O" if sp["is_fno"] else "N500"
            eng_str = " + ".join(sorted(sp["engines"]))
            risk = max(sp["entry"] - sp["sl"], 0.01)
            rr = round((sp["t1"] - sp["entry"]) / risk, 1)
            oi_s = compact_oi_str(sp["symbol"], sp["entry"], sp["is_fno"])
            lines.append(
                f"\n{idx}. <b>{esc(sp['symbol'])}</b> [{tag}] — <b>{esc(sp['trade_type'])}</b> | 🎲 <b>{sp['final_prob']}%</b>\n"
                f"   🔗 Matched: <b>{esc(eng_str)}</b>\n"
                f"   🎯 Buy: <b>₹{sp['entry']}</b> | SL: <b>₹{sp['sl']}</b> | T1: <b>₹{sp['t1']}</b> (R:R 1:{rr}){oi_s}"
            )

    if top_singles:
        lines.append("\n────────────\n✅ <b>TOP HIGH-PROBABILITY BUYS (This Week):</b>")
        start_i = len(super_picks) + 1
        for idx, tp in enumerate(top_singles, start_i):
            tag = "F&amp;O" if tp["is_fno"] else "N500"
            eng_str = " + ".join(sorted(tp["engines"]))
            risk = max(tp["entry"] - tp["sl"], 0.01)
            rr = round((tp["t1"] - tp["entry"]) / risk, 1)
            oi_s = compact_oi_str(tp["symbol"], tp["entry"], tp["is_fno"])
            lines.append(
                f"\n{idx}. <b>{esc(tp['symbol'])}</b> [{tag}] — <b>{esc(tp['trade_type'])}</b> | 🎲 <b>{tp['final_prob']}%</b>\n"
                f"   📌 Source: {esc(eng_str)}\n"
                f"   🎯 Buy: <b>₹{tp['entry']}</b> | SL: <b>₹{tp['sl']}</b> | T1: <b>₹{tp['t1']}</b> (R:R 1:{rr}){oi_s}"
            )

    if final_shorts:
        lines.append("\n────────────\n🔻 <b>TOP F&amp;O SHORT PICKS (SELL / PE Watchlist):</b>")
        for idx, sh in enumerate(final_shorts, 1):
            eng_str = " + ".join(sorted(sh["engines"]))
            s_risk = max(sh["sl"] - sh["entry"], 0.01)
            s_rr = round((sh["entry"] - sh["t1"]) / s_risk, 1)
            oi_s = compact_oi_str(sh["symbol"], sh["entry"], True)
            lbl_src = "🔗 Matched" if sh["n_eng"] >= 2 else "📌 Source"
            lines.append(
                f"\n{idx}. <b>{esc(sh['symbol'])}</b> [F&amp;O] — <b>{esc(sh['trade_type'])}</b> | 🎲 <b>{sh['final_prob']}%</b>\n"
                f"   {lbl_src}: <b>{esc(eng_str)}</b>\n"
                f"   🎯 Sell: <b>₹{sh['entry']}</b> | SL: <b>₹{sh['sl']}</b> | T1: <b>₹{sh['t1']}</b> (R:R 1:{s_rr}){oi_s}"
            )

    mood_txt = cues_data.get("mood", "")
    if "CAUTIOUS" in mood_txt:
        exec_tip = "⚠️ Global cues cautious-aa irukkurathala 9:15 AM-la chase pannaatheenga — first 15-min candle / dip-la support hold aana Buy, resistance reject aana F&O Short edunga."
    else:
        exec_tip = "📌 First 15-min Opening Range / VWAP hold confirm aanathum entry edunga; Gap-up/down >4% aana retest-kku wait pannunga."

    lines.append(f"\n────────────\n<b>9:15 AM Execution Rule:</b>\n{exec_tip}")

    for fp in final_picks:
        eng_str = "+".join(sorted(fp["engines"]))
        record_pick(
            db, today_key, fp["symbol"], "MONDAY_MASTER", fp["trade_type"],
            fp["entry"], fp["sl"], fp["t1"], fp["final_prob"], eng_str, side="LONG",
        )
    for sh in final_shorts:
        eng_str = "+".join(sorted(sh["engines"]))
        record_pick(
            db, today_key, sh["symbol"], "MONDAY_MASTER_SHORT", sh["trade_type"],
            sh["entry"], sh["sl"], sh["t1"], sh["final_prob"], eng_str, side="SHORT",
        )

    save_json(DB_FILE, db)
    send_telegram_text("\n".join(lines))
    print(f"Monday Weekly Master List sent (Buys: {len(final_picks)} | F&O Shorts: {len(final_shorts)}).")


# ================== MODE 2: DAILY PRE-MARKET (8:30 AM) ==================
def run_premarket_mode():
    now = datetime.now(IST)
    cues_block, cues_data = fetch_market_cues()

    if now.weekday() in (0, 6):
        run_monday_master_buy_list(cues_block, cues_data)
        return

    db = load_json(DB_FILE, default_db())
    recent_dates = {(now - timedelta(days=i)).strftime("%Y-%m-%d") for i in range(4)}
    items = [x for x in db.get("daily_log", []) if x.get("date") in recent_dates]

    if not items:
        send_telegram_text(
            f"🌅 <b>PRE-MARKET BRIEF ({now.strftime('%d %b %Y')})</b>\n\n"
            f"{cues_block}\n\n"
            "Nifty 500 &amp; F&amp;O-la netru/inru kaalai high-impact corporate filings ethuvum trigger aagala. "
            "Monday Master Buy/Short List &amp; BC Accumulation/Distribution watchlist follow pannunga."
        )
        return

    prompt = f"""
You are an Indian Market Pre-Open Strategist. Today is {now.strftime('%d %b %Y')}.
Market Mood: {cues_data['mood']} | Nifty Regime: {cues_data['nifty_regime']}
Based on these recent Nifty 500 & F&O verified catalyst alerts, prepare a crisp morning briefing in Tanglish + English:
{json.dumps(items, indent=2)}

Include:
1. Top Positive Momentum Buy Picks (Rank by score & Win Probability %, Action verdict, F&O tag, Entry trigger)
2. Negative / Short Watchlist (F&O Short / PE vs Cash Intraday Short / Exit)
3. Exact 9:15 AM execution rule factoring today's market mood.
Never write the word "Bhavcopy" — always use "BC".
Keep it crisp, under 350 words.
"""
    report = call_gemini(prompt, expect_json=False)
    if report:
        send_telegram_text(
            f"🌅 <b>DAILY PRE-MARKET AI BRIEF ({now.strftime('%d %b %Y')})</b>\n\n"
            f"{cues_block}\n\n────────────\n{md_to_tg_html(report)}"
        )


# ================== MODE 3: COMPLETE SUNDAY WEEKEND GAMEPLAN ==================
def run_weekend_mode():
    print("Running Complete Sunday Weekend Gameplan...")
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    fri_str = (now - timedelta(days=2)).strftime("%Y%m%d")
    sun_str = now.strftime("%Y%m%d")
    cutoff_3d = (now - timedelta(days=3)).strftime("%Y-%m-%d")

    universe = get_universe_map()
    _, by_sym, _ = build_lookup_tables(universe)
    bhav_days = update_bhavcopy_cache(universe, needed_days=6)
    fo_cache = update_fo_oi_cache()
    acc_cands, _ = scan_silent_accumulation(universe, bhav_days)
    acc_syms = {c["symbol"] for c in acc_cands}

    cues_block, cues_data = fetch_market_cues()
    db = load_json(DB_FILE, default_db())

    fresh_filings, _ = fetch_all_announcements(universe, fri_str, sun_str, max_pages=6)
    merged_by_id = {}
    filing_lookup_by_sym = {}

    for f in fresh_filings:
        if is_relevant_headline(f["headline"], f["category"]):
            meta = f["meta"]
            rec = {
                "id": f["id"],
                "symbol": meta["symbol"],
                "tag": "F&O" if meta["is_fno"] else "Nifty 500",
                "source": f["source"],
                "time": f["time"],
                "headline": f["headline"][:220],
                "pdf_url": f["pdf_url"],
            }
            merged_by_id[f["id"]] = rec
            filing_lookup_by_sym.setdefault(meta["symbol"], rec)

    for b in db.get("weekend_buffer", []):
        if b.get("date", "") >= cutoff_3d and b.get("id") not in merged_by_id:
            rec = {
                "id": b["id"],
                "symbol": b["symbol"],
                "tag": b.get("tag", "Nifty 500"),
                "source": b.get("source", "NSE"),
                "time": b.get("time", ""),
                "headline": b.get("headline", "")[:220],
                "pdf_url": b.get("pdf_url", ""),
            }
            merged_by_id[b["id"]] = rec
            filing_lookup_by_sym.setdefault(b["symbol"], rec)

    for d in db.get("daily_log", []):
        if d.get("date", "") >= cutoff_3d:
            sym = d.get("symbol", "")
            if sym and sym not in filing_lookup_by_sym:
                rec = {
                    "id": f"LOG_{sym}_{d.get('date')}",
                    "symbol": sym,
                    "tag": "F&O" if d.get("is_fno") else "Nifty 500",
                    "source": "LOG",
                    "time": d.get("time", ""),
                    "headline": d.get("headline", "")[:220],
                    "pdf_url": "",
                }
                merged_by_id[rec["id"]] = rec
                filing_lookup_by_sym[sym] = rec

    weekend_hits = list(merged_by_id.values())
    if not weekend_hits:
        send_telegram_text(
            f"📅 <b>SUNDAY WEEKEND GAMEPLAN ({fri_str} → {sun_str})</b>\n\n"
            f"{cues_block}\n\n"
            "Indha weekend Nifty 500 &amp; F&amp;O stocks-la periya Order Win / Approval / Negative filings ethuvum varala."
        )
        return

    for w in weekend_hits:
        dlv = get_symbol_delivery_summary(w["symbol"], bhav_days)
        if dlv:
            w["fri_deliv_pct"] = dlv["deliv_pct"]
            w["fri_deliv_ratio"] = dlv["deliv_qty_ratio"]
            w["in_silent_acc"] = w["symbol"] in acc_syms

    prompt = f"""
You are a Senior Swing & Momentum Strategist preparing a COMPLETE Sunday Night Gameplan for Monday Morning Indian Market.
Market Mood: {cues_data['mood']} | Nifty Regime: {cues_data['nifty_regime']}
Here are ALL merged Nifty 500 & F&O weekend filings (Fri close -> Sun night, {fri_str} to {sun_str}):
{json.dumps(weekend_hits[:45], indent=2)}

Return ONLY valid JSON:
{{
  "all_positive": [
    {{
      "symbol": "EXACT NSE SYMBOL from input",
      "tag": "F&O or Nifty 500",
      "catalyst": "Short crisp catalyst summary",
      "impact": "1 line market impact",
      "trade_type": "INTRADAY" | "SWING" | "POSITIONAL",
      "ai_win_prob": 50 to 88 (integer)
    }}
  ],
  "negative_catalysts": [
    {{
      "symbol": "EXACT NSE SYMBOL from input",
      "tag": "F&O or Nifty 500",
      "reason": "1 line crisp negative catalyst summary",
      "ai_win_prob": 55 to 85 (integer)
    }}
  ],
  "monday_strategy_tanglish": [
    "Bullet 1 on Monday opening strategy considering current Global Cues & Nifty mood",
    "Bullet 2 on Intraday vs Swing & F&O Short separation",
    "Bullet 3 on strict SL & risk sizing"
  ]
}}
Rank ALL genuine high-impact positive catalysts (up to 10 strongest) in "all_positive" and genuine material negative catalysts (penalties, downgrades, resignations, weak shocks — up to 6) in "negative_catalysts". Do NOT invent symbols or prices. Never write the word "Bhavcopy" — use "BC".
"""
    res = call_gemini(prompt, expect_json=True)
    if not res:
        return

    ranked_positives = []
    seen_syms = set()
    for item in res.get("all_positive", [])[:10]:
        sym = str(item.get("symbol", "")).strip().upper()
        if not sym or sym in seen_syms or sym not in by_sym:
            continue
        seen_syms.add(sym)
        dlv = get_symbol_delivery_summary(sym, bhav_days)
        st2 = get_symbol_stage2_and_fundamentals(sym)
        is_super = (sym in acc_syms) or bool(dlv and dlv.get("deliv_qty_ratio", 0) >= 1.5 and dlv.get("deliv_pct", 0) >= 50.0)
        tech_quick = analyze_technicals_and_plot(sym, chart_path=None)
        if tech_quick:
            base_p = compute_base_win_prob(tech_quick, dlv, 7.5, is_super_pick=is_super, stage2=st2)
            ai_p = parse_win_prob(item.get("ai_win_prob"), base_p)
            win_prob = int(round((base_p + ai_p) / 2.0))
        else:
            win_prob = parse_win_prob(item.get("ai_win_prob"), 65)

        ranked_positives.append({
            "symbol": sym,
            "meta": by_sym[sym],
            "item": item,
            "deliv": dlv,
            "stage2": st2,
            "is_super": is_super,
            "tech_quick": tech_quick,
            "win_prob": win_prob,
            "filing": filing_lookup_by_sym.get(sym, {}),
        })

    ranked_positives.sort(key=lambda x: (1 if x["is_super"] else 0, x["win_prob"]), reverse=True)
    save_scan_leaderboard(db, "WEEKEND_DIGEST", today_key, [x["symbol"] for x in ranked_positives])

    # Track negative F&O weekend catalysts for Monday Short List
    neg_fno_syms = []
    neg_display = []
    for nc in res.get("negative_catalysts", [])[:6]:
        sym = str(nc.get("symbol", "")).strip().upper()
        if not sym or sym not in by_sym:
            continue
        meta = by_sym[sym]
        tag = "F&O" if meta["is_fno"] else "Nifty 500"
        reason = str(nc.get("reason", ""))
        neg_display.append(f"• <b>{esc(sym)}</b> [{tag}]: {esc(reason)}")
        if meta["is_fno"]:
            tq = analyze_technicals_and_plot(sym, chart_path=None)
            if tq:
                dlv = get_symbol_delivery_summary(sym, bhav_days)
                fo_oi = get_symbol_fo_oi_summary(sym, tq["cmp"], fo_cache)
                sp = compute_short_win_prob(tq, dlv, 7.4, fo_oi=fo_oi)
                wp = int(round((sp + parse_win_prob(nc.get("ai_win_prob"), sp)) / 2.0))
                neg_fno_syms.append(sym)
                record_pick(db, today_key, sym, "WEEKEND_SHORT", "SHORT / PE",
                            tq["cmp"], tq["short_sl"], tq["short_t1"], wp, reason[:60], side="SHORT")

    if neg_fno_syms:
        save_scan_leaderboard(db, "WEEKEND_SHORT", today_key, neg_fno_syms)

    lines = [
        f"📅 <b>SUNDAY WEEKEND COMPLETE GAMEPLAN ({fri_str} → {sun_str})</b>\n",
        cues_block,
        "\n────────────",
        f"<b>1. All Valid Positive Catalysts ({len(ranked_positives)} Stocks) 🚀</b>",
    ]
    for idx, rp in enumerate(ranked_positives, 1):
        sym = rp["symbol"]
        tag = "F&O" if rp["meta"]["is_fno"] else "Nifty 500"
        ttype = rp["item"].get("trade_type", "SWING")
        s_badge = " 🔥<b>SUPER PICK</b>" if rp["is_super"] else ""
        tq = rp["tech_quick"]
        dlv = rp["deliv"]
        st2 = rp["stage2"]
        cmp_str = f"CMP ₹{tq['cmp']} | {esc(tq['structure'])}" if tq else "Check 9:15 AM open"
        dlv_str = f" | 📦 {dlv['deliv_pct']}% ({dlv['deliv_qty_ratio']}x)" if dlv else ""
        st2_tag = " | ✅Stage-2" if (st2 and st2["stage2_confirmed"]) else ""
        lines.append(
            f"\n{idx}. <b>{esc(sym)}</b> [{tag}] — <b>{esc(ttype)}</b> | 🎲 <b>{rp['win_prob']}%</b>{s_badge}{st2_tag}\n"
            f"   • {esc(rp['item'].get('catalyst'))}\n"
            f"   📊 {cmp_str}{dlv_str}"
        )

    if neg_display:
        lines.append("\n────────────\n<b>2. Negative / Short Watchlist Filings 🔴</b>")
        lines.extend(neg_display)

    strat = res.get("monday_strategy_tanglish", [])
    if strat:
        lines.append("\n────────────\n<b>3. Monday 9:15 AM Strategy 🎯</b>")
        for s in strat:
            lines.append(f"• {esc(s)}")

    lines.append("\n👇 <i>Keela Top 5 High-Probability Monday picks-kku Original PDF + Trendline Chart PNG + F&amp;O OI + Exact Entry / SL / T1 / T2 varuthu...</i>")
    send_telegram_text("\n".join(lines))
    time.sleep(1.5)

    deep_sent = 0
    for rp in ranked_positives[:5]:
        sym = rp["symbol"]
        meta = rp["meta"]
        dlv = rp["deliv"]
        st2 = rp["stage2"]
        filing = rp["filing"]
        is_super = rp["is_super"]

        deliv_tag = f"Deliv: {dlv['deliv_pct']}% ({dlv['deliv_qty_ratio']}x)" if dlv else ""
        chart_file = f"/tmp/wk_{sym}.png"
        tech = analyze_technicals_and_plot(sym, chart_path=chart_file, subtitle_tag=deliv_tag)
        if not tech:
            continue

        fo_oi = get_symbol_fo_oi_summary(sym, tech["cmp"], fo_cache) if meta["is_fno"] else None
        pdf_url = filing.get("pdf_url", "")
        pdf_text, verified_pdf_url = extract_pdf_text(pdf_url)
        headline = filing.get("headline") or rp["item"].get("catalyst", "")
        base_prob = compute_base_win_prob(tech, dlv, 7.6, is_super_pick=is_super, stage2=st2)
        ai = analyze_filing_with_ai(meta, headline, pdf_text, tech, dlv, base_prob, stage2=st2, fo_oi=fo_oi, is_weekend_deep=True)

        if ai:
            raw_prob = parse_win_prob(ai.get("win_probability"), rp["win_prob"])
            ttype = ai.get("trade_type", rp["item"].get("trade_type", "SWING"))
            entry_zone = ai.get("entry_zone", f"₹{tech['cmp']} (Wait for first 15m sustain)")
            sl_txt = ai.get("stop_loss", f"₹{tech['base_sl']} (Technical base SL)")
            t1_txt = ai.get("target_1", f"₹{tech['base_t1']}")
            t2_txt = ai.get("target_2", f"₹{tech['base_t2']}")
            rr_txt = ai.get("risk_reward", "1:2.0")
            impact_txt = ai.get("order_impact", rp["item"].get("impact", "N/A"))
            cat_txt = ai.get("category", "Catalyst")
            firm_txt = ai.get("firm_order_or_mou", "N/A")
            notes_html = format_notes(ai.get("summary_tanglish"))
            warns = [w for w in ai.get("warnings", []) if str(w).strip()]
        else:
            raw_prob = rp["win_prob"]
            ttype = rp["item"].get("trade_type", "SWING")
            entry_zone = f"₹{tech['cmp']} (First 15m ORB / VWAP retest)"
            sl_txt = f"₹{tech['base_sl']} (Below 20D base / 1.5x ATR)"
            t1_txt = f"₹{tech['base_t1']}"
            t2_txt = f"₹{tech['base_t2']}"
            rr_txt = "1:2.0"
            impact_txt = rp["item"].get("impact", "N/A")
            cat_txt = "Catalyst"
            firm_txt = "N/A"
            notes_html = f"• {esc(rp['item'].get('catalyst'))}\n• {esc(rp['item'].get('impact'))}"
            warns = []

        action_txt, win_prob, gate_warns = determine_action_verdict(tech=tech, stage2=st2, win_prob=raw_prob, is_weekly_mode=False)
        warns = list(dict.fromkeys(warns + gate_warns))

        tag = "F&O + Nifty 500" if meta["is_fno"] else "Nifty 500"
        mcap_val = tech.get("mcap_cr") or (st2.get("mcap_cr") if st2 else None)
        mcap_txt = f"₹{mcap_val:,.0f} Cr" if mcap_val else "N/A"
        s_badge = " 🔥<b>SUPER PICK (News + BC)</b>" if is_super else ""
        deliv_line = (
            f"📦 <b>Friday BC ({dlv['bhav_date']}):</b> {dlv['deliv_pct']}% "
            f"(<b>{dlv['deliv_qty_ratio']}x</b> 5D avg | ₹{dlv['deliv_val_cr']} Cr)\n"
            if dlv else ""
        )
        oi_line = format_fo_oi_line(fo_oi)
        pa_line = format_patterns_line(tech.get("pa"))
        st2_line = format_stage2_booster_line(st2)
        warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean Monday setup"
        pdf_line = f"\n📄 <a href=\"{verified_pdf_url}\">Original Exchange Filing PDF</a>" if verified_pdf_url else ""

        short_cap = (
            f"🚀 <b>MONDAY PICK #{deep_sent + 1}: {esc(sym)}</b> ({esc(tag)}){s_badge}\n"
            f"<b>ACTION: {esc(action_txt)}</b>\n"
            f"<b>{esc(ttype)}</b> | 🎲 Win Prob: <b>{win_prob}%</b> | CMP: ₹{tech['cmp']} | Mcap: {mcap_txt}"
        )

        full_report = (
            f"📅 <b>{esc(sym)} — MONDAY FULL TRADE PLAN</b> ({esc(cat_txt)}){s_badge}\n"
            f"🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
            f"<b>Catalyst/Impact:</b> {esc(impact_txt)} ({esc(firm_txt)})\n"
            f"{deliv_line}"
            f"{oi_line}"
            f"{pa_line}"
            f"{st2_line}"
            f"📊 <b>Stats:</b> 5D: {tech['runup_5d_pct']:+.1f}% | Vol: {tech['vol_ratio']}x | EMA20: ₹{tech['ema20']} | EMA50: ₹{tech['ema50']}\n\n"
            f"🎯 <b>Trade Type:</b> <b>{esc(ttype)}</b> | 🎲 <b>Winning Probability: {win_prob}%</b>\n"
            f"• <b>Entry Zone:</b> {esc(entry_zone)}\n"
            f"• <b>Stop-Loss:</b> {esc(sl_txt)}\n"
            f"• <b>Targets:</b> T1: {esc(t1_txt)} | T2: {esc(t2_txt)}\n"
            f"• <b>Risk-Reward:</b> {esc(rr_txt)}\n\n"
            f"🧠 <b>AI Monday Notes:</b>\n{notes_html}\n\n"
            f"<b>Risk Checks:</b>\n{warn_txt}{pdf_line}"
        )

        send_chart_and_report(chart_file, short_cap, full_report)

        if "AVOID" not in action_txt:
            entry_num = extract_price_near(entry_zone, tech["cmp"], tech["cmp"])
            sl_num = extract_price_near(sl_txt, tech["cmp"], tech["base_sl"])
            t1_num = extract_price_near(t1_txt, tech["cmp"], tech["base_t1"])
            if sl_num >= entry_num:
                sl_num = tech["base_sl"]
            if t1_num <= entry_num:
                t1_num = tech["base_t1"]
            record_pick(db, today_key, sym, "WEEKEND_DIGEST", ttype,
                        entry_num, sl_num, t1_num, win_prob, rp["item"].get("catalyst", ""), side="LONG")

        deep_sent += 1
        time.sleep(2)

    save_json(DB_FILE, db)
    print(f"Complete Sunday Weekend Gameplan sent. Deep chart picks: {deep_sent}")


# ================== MODE 4: BC SILENT ACCUMULATION (BUY) + DISTRIBUTION (F&O SHORT) ==================
def run_accumulation_mode():
    print("Running BC Silent Accumulation (BUY) + Institutional Distribution (F&O SHORT) Scanner...")
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    universe = get_universe_map()
    if not universe:
        return

    bhav_days = update_bhavcopy_cache(universe, needed_days=6)
    fo_cache = update_fo_oi_cache()
    if len(bhav_days) < 2:
        send_telegram_text("⚠️ <b>BC Scanner:</b> BC data fetch aagala (holiday or delay). Later try pannunga.")
        return

    db = load_json(DB_FILE, default_db())

    # ---------- PART A: BUY SIDE (SILENT ACCUMULATION) ----------
    candidates, latest_dt = scan_silent_accumulation(universe, bhav_days)
    uptrend_cands = []
    skipped_downtrend = []
    for cand in candidates[:12]:
        sym = cand["symbol"]
        tech_chk = analyze_technicals_and_plot(sym, chart_path=None)
        if not tech_chk:
            continue
        if tech_chk["cmp"] < tech_chk["ema50"] or tech_chk.get("red_vol_trap"):
            skipped_downtrend.append(sym)
            continue
        cand["tech_pre"] = tech_chk
        uptrend_cands.append(cand)

    if uptrend_cands:
        save_scan_leaderboard(db, "ACCUMULATION", today_key, [c["symbol"] for c in uptrend_cands[:10]])
        lines = [
            f"🕵️‍♂️ <b>BC SILENT ACCUMULATION RADAR ({latest_dt})</b>",
            f"<i>Above 50 EMA Uptrend + Smart Money Delivery Buildup ({len(uptrend_cands)} Qualified Stocks):</i>\n"
        ]
        for idx, c in enumerate(uptrend_cands[:10], 1):
            tag = "F&amp;O" if c["meta"]["is_fno"] else "N500"
            pats = c["tech_pre"].get("pa", {}).get("patterns", [])
            p_txt = f" | 📐 {esc(pats[0])}" if pats else ""
            lines.append(
                f"{idx}. <b>{esc(c['symbol'])}</b> [{tag}] — ₹{c['close']} ({c['chg_1d_pct']:+.1f}%) | 🎲 <b>~{c['est_win_prob']}%</b>\n"
                f"   📦 Deliv: <b>{c['deliv_pct']}%</b> (5D avg {c['avg_5d_deliv_pct']}%) | "
                f"<b>{c['deliv_qty_ratio']}x Qty</b> | ₹{c['deliv_val_cr']} Cr | Streak: {c['buildup_3d_streak']}/3d{p_txt}"
            )
        if skipped_downtrend:
            lines.append(f"\n🛡️ <i>Auto-Skipped (Below 50 EMA / Red Vol): {', '.join(skipped_downtrend)}</i>")
        lines.append("\n👇 <i>Keela Top High-Conviction BUY picks-kku Chart + F&amp;O OI + Weekly Check + Entry / SL / Targets varuthu...</i>")
        send_telegram_text("\n".join(lines))
        time.sleep(1.5)

        sent_count = 0
        for cand in uptrend_cands[:7]:
            if sent_count >= 5:
                break
            sym = cand["symbol"]
            deliv_tag = f"Deliv: {cand['deliv_pct']}% ({cand['deliv_qty_ratio']}x, Rs.{cand['deliv_val_cr']}Cr)"
            chart_file = f"/tmp/acc_{sym}.png"
            tech = analyze_technicals_and_plot(sym, chart_path=chart_file, subtitle_tag=deliv_tag, side="LONG")
            if not tech:
                continue

            fo_oi = get_symbol_fo_oi_summary(sym, tech["cmp"], fo_cache) if cand["meta"]["is_fno"] else None
            st2 = get_symbol_stage2_and_fundamentals(sym)
            base_prob = compute_base_win_prob(tech, cand, 7.2, stage2=st2)
            ai = analyze_accumulation_with_ai(cand, tech, base_prob, stage2=st2, fo_oi=fo_oi)
            if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 6.5:
                continue

            raw_prob = parse_win_prob(ai.get("win_probability"), base_prob)
            action_txt, win_prob, gate_warns = determine_action_verdict(tech=tech, stage2=st2, win_prob=raw_prob, is_weekly_mode=False)

            tag = "F&O + Nifty 500" if cand["meta"]["is_fno"] else "Nifty 500"
            mcap_val = tech.get("mcap_cr") or (st2.get("mcap_cr") if st2 else None)
            mcap_txt = f"₹{mcap_val:,.0f} Cr" if mcap_val else "N/A"
            oi_line = format_fo_oi_line(fo_oi)
            pa_line = format_patterns_line(tech.get("pa"))
            st2_line = format_stage2_booster_line(st2)
            warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + gate_warns))
            warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean accumulation structure (Above 50 EMA)"

            short_cap = (
                f"🕵️‍♂️ <b>SILENT ACCUMULATION: {esc(sym)}</b> ({esc(tag)})\n"
                f"<b>ACTION: {esc(action_txt)}</b>\n"
                f"<b>{esc(ai.get('accumulation_type'))}</b> | Conviction: <b>{esc(ai.get('conviction'))}</b> | Win Prob: <b>{win_prob}%</b>\n"
                f"CMP: ₹{tech['cmp']} | Mcap: {mcap_txt} | Deliv: <b>{cand['deliv_pct']}% ({cand['deliv_qty_ratio']}x)</b>"
            )

            full_report = (
                f"📦 <b>{esc(sym)} — BC DELIVERY BUILDUP &amp; TRADE PLAN ({latest_dt})</b>\n"
                f"🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
                f"• <b>Delivery %:</b> {cand['deliv_pct']}% (5D Avg: {cand['avg_5d_deliv_pct']}%)\n"
                f"• <b>Delivery Qty Buildup:</b> <b>{cand['deliv_qty_ratio']}x</b> ({cand['deliv_qty']:,} shares)\n"
                f"• <b>Delivery Value:</b> <b>₹{cand['deliv_val_cr']} Cr</b> | 3D Streak: {cand['buildup_3d_streak']}/3 days\n"
                f"{oi_line}"
                f"{pa_line}"
                f"{st2_line}"
                f"• <b>Chart Structure:</b> {esc(tech['structure'])} | 1D: {cand['chg_1d_pct']:+.1f}% | 5D: {tech['runup_5d_pct']:+.1f}%\n\n"
                f"🎯 <b>Trade Type:</b> <b>{esc(ai.get('trade_type'))}</b> | 🎲 <b>Winning Probability: {win_prob}%</b>\n"
                f"• <b>Entry Zone:</b> {esc(ai.get('entry_zone'))}\n"
                f"• <b>Stop-Loss:</b> {esc(ai.get('stop_loss'))}\n"
                f"• <b>Targets:</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n"
                f"• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
                f"🧠 <b>AI Smart-Money Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
                f"<b>Risk Checks:</b>\n{warn_txt}"
            )

            send_chart_and_report(chart_file, short_cap, full_report)

            if "AVOID" not in action_txt and str(ai.get("trade_type", "")) != "AVOID":
                entry_num = extract_price_near(ai.get("entry_zone"), tech["cmp"], tech["cmp"])
                sl_num = extract_price_near(ai.get("stop_loss"), tech["cmp"], tech["base_sl"])
                t1_num = extract_price_near(ai.get("target_1"), tech["cmp"], tech["base_t1"])
                if sl_num >= entry_num:
                    sl_num = tech["base_sl"]
                if t1_num <= entry_num:
                    t1_num = tech["base_t1"]
                record_pick(db, today_key, sym, "ACCUMULATION", ai.get("trade_type", "SWING"),
                            entry_num, sl_num, t1_num, win_prob, ai.get("accumulation_type", ""), side="LONG")

            sent_count += 1
            time.sleep(2)
    else:
        send_telegram_text(
            f"📦 <b>BC SILENT ACCUMULATION ({latest_dt})</b>\n\n"
            "Inraikku strict silent delivery accumulation BUY filter pass panna stocks ethuvum illa."
        )

    # ---------- PART B: SELL / SHORT SIDE (F&O INSTITUTIONAL DISTRIBUTION) ----------
    dist_cands, _ = scan_silent_distribution(universe, bhav_days)
    downtrend_dists = []
    for cand in dist_cands[:10]:
        sym = cand["symbol"]
        tech_chk = analyze_technicals_and_plot(sym, chart_path=None)
        if not tech_chk:
            continue
        if tech_chk["cmp"] > tech_chk["ema50"] and tech_chk["cmp"] > tech_chk["sup_20"]:
            continue
        cand["tech_pre"] = tech_chk
        downtrend_dists.append(cand)

    if downtrend_dists:
        save_scan_leaderboard(db, "DISTRIBUTION", today_key, [c["symbol"] for c in downtrend_dists[:8]])
        d_lines = [
            f"🔴 <b>BC INSTITUTIONAL DISTRIBUTION — F&amp;O SHORT RADAR ({latest_dt})</b>",
            f"<i>Heavy Delivery Selling + Weak Close + Below 50 EMA / Breakdown ({len(downtrend_dists)} F&amp;O Stocks):</i>\n"
        ]
        for idx, c in enumerate(downtrend_dists[:8], 1):
            fo_oi = get_symbol_fo_oi_summary(c["symbol"], c["close"], fo_cache)
            pcr_s = f" | PCR {fo_oi['pcr']}" if fo_oi else ""
            d_lines.append(
                f"{idx}. <b>{esc(c['symbol'])}</b> [F&amp;O] — ₹{c['close']} ({c['chg_1d_pct']:+.1f}%) | 🎲 <b>~{c['est_win_prob']}%</b>\n"
                f"   📦 Deliv: <b>{c['deliv_pct']}%</b> (5D avg {c['avg_5d_deliv_pct']}%) | "
                f"<b>{c['deliv_qty_ratio']}x Qty</b> | ₹{c['deliv_val_cr']} Cr{pcr_s}"
            )
        d_lines.append("\n👇 <i>Keela Top F&amp;O SHORT / PE setups-kku Breakdown Chart + F&amp;O OI + Exact Short Entry / SL / Targets varuthu...</i>")
        send_telegram_text("\n".join(d_lines))
        time.sleep(1.5)

        short_sent = 0
        for cand in downtrend_dists[:5]:
            if short_sent >= 3:
                break
            sym = cand["symbol"]
            deliv_tag = f"Dist: {cand['deliv_pct']}% ({cand['deliv_qty_ratio']}x, Rs.{cand['deliv_val_cr']}Cr)"
            chart_file = f"/tmp/dist_{sym}.png"
            tech = analyze_technicals_and_plot(sym, chart_path=chart_file, subtitle_tag=deliv_tag, side="SHORT")
            if not tech:
                continue

            fo_oi = get_symbol_fo_oi_summary(sym, tech["cmp"], fo_cache)
            st4 = get_symbol_stage2_and_fundamentals(sym)
            base_prob = compute_short_win_prob(tech, cand, 7.2, stage4=st4, fo_oi=fo_oi)
            ai = analyze_distribution_with_ai(cand, tech, base_prob, stage4=st4, fo_oi=fo_oi)
            if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 6.5:
                continue

            raw_prob = parse_win_prob(ai.get("win_probability"), base_prob)
            action_txt, win_prob, gate_warns = determine_short_action_verdict(
                tech=tech, stage4=st4, win_prob=raw_prob, is_fno=True, is_weekly_mode=False
            )

            mcap_val = tech.get("mcap_cr") or (st4.get("mcap_cr") if st4 else None)
            mcap_txt = f"₹{mcap_val:,.0f} Cr" if mcap_val else "N/A"
            oi_line = format_fo_oi_line(fo_oi)
            st4_line = format_stage2_booster_line(st4)
            warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + gate_warns))
            warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean bearish distribution structure"

            short_cap = (
                f"🔴 <b>BC DISTRIBUTION SHORT: {esc(sym)}</b> (F&amp;O)\n"
                f"<b>ACTION: {esc(action_txt)}</b>\n"
                f"<b>{esc(ai.get('distribution_type'))}</b> | Conviction: <b>{esc(ai.get('conviction'))}</b> | Win Prob: <b>{win_prob}%</b>\n"
                f"CMP: ₹{tech['cmp']} | Mcap: {mcap_txt} | Deliv: <b>{cand['deliv_pct']}% ({cand['deliv_qty_ratio']}x)</b>"
            )

            full_report = (
                f"🔴 <b>{esc(sym)} — BC DISTRIBUTION &amp; SHORT PLAN ({latest_dt})</b>\n"
                f"🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
                f"• <b>Delivery %:</b> {cand['deliv_pct']}% (5D Avg: {cand['avg_5d_deliv_pct']}%)\n"
                f"• <b>Delivery Selling Spike:</b> <b>{cand['deliv_qty_ratio']}x</b> ({cand['deliv_qty']:,} shares | ₹{cand['deliv_val_cr']} Cr)\n"
                f"{oi_line}"
                f"{st4_line}"
                f"• <b>Chart Structure:</b> {esc(tech['structure'])} | 1D: {cand['chg_1d_pct']:+.1f}% | 5D: {tech['runup_5d_pct']:+.1f}%\n\n"
                f"🎯 <b>Trade Type:</b> <b>{esc(ai.get('trade_type'))}</b> | 🎲 <b>Winning Probability: {win_prob}%</b>\n"
                f"• <b>Short Entry Zone:</b> {esc(ai.get('entry_zone'))}\n"
                f"• <b>Stop-Loss (Above):</b> {esc(ai.get('stop_loss'))}\n"
                f"• <b>Targets (Below):</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n"
                f"• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
                f"🧠 <b>AI Bearish Flow Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
                f"<b>Risk Checks:</b>\n{warn_txt}"
            )

            send_chart_and_report(chart_file, short_cap, full_report)

            if str(ai.get("trade_type", "")) != "AVOID":
                entry_num = extract_price_near(ai.get("entry_zone"), tech["cmp"], tech["cmp"])
                sl_num = extract_price_near(ai.get("stop_loss"), tech["cmp"], tech["short_sl"])
                t1_num = extract_price_near(ai.get("target_1"), tech["cmp"], tech["short_t1"])
                if sl_num <= entry_num:
                    sl_num = tech["short_sl"]
                if t1_num >= entry_num:
                    t1_num = tech["short_t1"]
                record_pick(db, today_key, sym, "DISTRIBUTION", ai.get("trade_type", "SHORT / PE"),
                            entry_num, sl_num, t1_num, win_prob, ai.get("distribution_type", "BC Dist"), side="SHORT")

            short_sent += 1
            time.sleep(2)

    save_json(DB_FILE, db)
    print(f"BC Dual Scan complete (Buys: {len(uptrend_cands)} | F&O Shorts: {len(downtrend_dists)})")


# ================== MODE 5: WEEKLY STAGE-2 (BUY) + STAGE-4 F&O BREAKDOWN (SHORT) ==================
def run_stage2_weekly_mode():
    print("Running Nifty 500 Weekly Stage-2 (BUY) + Stage-4 F&O Breakdown (SHORT) Sniper Scanner...")
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")

    universe = get_universe_map()
    if not universe:
        return
    _, by_sym, _ = build_lookup_tables(universe)
    all_syms = sorted(by_sym.keys())

    bench = get_benchmark_weekly()
    bhav_days = update_bhavcopy_cache(universe, needed_days=6)
    fo_cache = update_fo_oi_cache()
    db = load_json(DB_FILE, default_db())

    batch_size = 80
    raw_hits = []
    stage4_hits = []
    blocked_red_vol = []
    df_cache = {}

    for i in range(0, len(all_syms), batch_size):
        batch = all_syms[i:i + batch_size]
        tickers = [f"{s}.NS" for s in batch]
        print(f"Downloading weekly batch {i // batch_size + 1}/{(len(all_syms) - 1) // batch_size + 1} ({len(batch)} stocks)...")
        try:
            data = yf.download(
                tickers,
                period="2y",
                interval="1wk",
                group_by="ticker",
                auto_adjust=False,
                progress=False,
                threads=True,
            )
        except Exception as e:
            print(f"Batch download error: {e}")
            continue

        for sym in batch:
            tkr = f"{sym}.NS"
            try:
                if len(batch) == 1:
                    df_w = data.copy()
                else:
                    if tkr not in data.columns.get_level_values(0):
                        continue
                    df_w = data[tkr].copy()
            except Exception:
                continue

            st = evaluate_weekly_stage2_df(df_w, bench)
            if not st:
                continue

            meta = by_sym[sym]

            # --- STAGE-4 F&O BREAKDOWN CHECK (SHORT SIDE) ---
            if (
                meta["is_fno"]
                and st["stage4_confirmed"]
                and (-28.0 <= st["dist_ma30_pct"] <= -0.5)
                and st["rs_3m_pct"] <= -4.0
                and st["red_vol_ratio"] >= 1.3
                and (st["base_breakdown"] or st["rs_3m_pct"] <= -8.0)
                and st["avg_wk_turnover_cr"] >= 35.0
            ):
                dlv = get_symbol_delivery_summary(sym, bhav_days)
                fo_oi = get_symbol_fo_oi_summary(sym, st["cmp"], fo_cache)
                pcr_bonus = 2.0 if (fo_oi and fo_oi["pcr"] <= 0.80) else 0.0
                ce_bonus = 1.5 if (fo_oi and fo_oi.get("ce_resistance") and "Aggressive" in fo_oi["ce_resistance"]["buildup_type"]) else 0.0
                s4_score = (
                    min(abs(st["rs_3m_pct"]), 35.0) * 0.25
                    + min(st["red_vol_ratio"], 4.0) * 1.9
                    + (2.0 if st["base_breakdown"] else 0.0)
                    + pcr_bonus + ce_bonus
                )
                est_sp = int(max(58, min(86, round(
                    56 + min(abs(st["rs_3m_pct"]), 25) * 0.4 + min(st["red_vol_ratio"], 3.5) * 3.0
                    + (4 if st["base_breakdown"] else 0) + (3 if pcr_bonus else 0)
                ))))
                stage4_hits.append({
                    "symbol": sym,
                    "meta": meta,
                    "st4": st,
                    "deliv": dlv,
                    "fo_oi": fo_oi,
                    "rank_score": round(s4_score, 2),
                    "est_win_prob": est_sp,
                })
                df_cache[sym] = df_w

            # --- STAGE-2 BUY CHECK ---
            if not st["stage2_confirmed"] or not (0.5 <= st["dist_ma30_pct"] <= 30.0):
                continue

            pa = st["pa"]
            has_pattern = (
                st["base_breakout"] or pa["trendline_bo"] or pa["asc_triangle"]
                or pa["vcp"] or pa["cup_handle"] or pa["bull_flag"] or pa["w_pattern"] or pa["sr_breakout"]
            )
            if not has_pattern:
                continue

            if st["rs_3m_pct"] < 2.0 or st["avg_wk_turnover_cr"] < 25.0:
                continue

            if st["red_vol_trap"] or st["vol_exp_w"] < 1.2:
                if st["red_vol_trap"] and st["red_vol_ratio"] >= 1.25:
                    blocked_red_vol.append(f"{sym} ({st['red_vol_ratio']}x Red)")
                continue

            dlv = get_symbol_delivery_summary(sym, bhav_days)
            dlv_bonus = 1.5 if (dlv and dlv["deliv_pct"] >= 50.0 and dlv["deliv_qty_ratio"] >= 1.3) else 0.0
            pa_bonus = (
                (2.0 if pa["trendline_bo"] else 0.0)
                + (1.8 if pa["asc_triangle"] or pa["vcp"] else 0.0)
                + (1.5 if pa["w_pattern"] or pa["cup_handle"] else 0.0)
                + (1.2 if pa["sr_breakout"] or pa["rising_tl_support"] else 0.0)
            )
            freshness = max(0.0, (22.0 - st["dist_ma30_pct"]) / 8.0)
            rank_score = (
                min(st["rs_3m_pct"], 35.0) * 0.25
                + min(st["vol_exp_w"], 4.0) * 1.8
                + freshness
                + pa_bonus
                + dlv_bonus
            )

            raw_hits.append({
                "symbol": sym,
                "meta": meta,
                "st2": st,
                "deliv": dlv,
                "rank_score": round(rank_score, 2),
            })
            df_cache[sym] = df_w

    print(f"Stage-2 passers: {len(raw_hits)} | Stage-4 F&O breakdowns: {len(stage4_hits)} | Blocked Red-Vol: {len(blocked_red_vol)}")

    # ---------- PART A: STAGE-2 BUY OUTPUT ----------
    if raw_hits:
        raw_hits.sort(key=lambda x: x["rank_score"], reverse=True)
        qualified = []
        blocked_loss = []
        for h in raw_hits[:18]:
            fund = fetch_fundamentals(h["symbol"])
            h["st2"].update(fund)
            if fund["is_loss_making"]:
                roe_s = f"ROE {fund['roe_pct']}%" if fund["roe_pct"] is not None else "Loss"
                blocked_loss.append(f"{h['symbol']} ({roe_s})")
                continue
            if fund["fundamental_ok"]:
                h["rank_score"] += 3.5
            est_p = int(max(60, min(89, round(
                58 + min(h["st2"]["rs_3m_pct"], 25) * 0.4 + min(h["st2"]["vol_exp_w"], 3.5) * 3.0
                + (4 if fund["fundamental_ok"] else 0) + min(len(h["st2"]["pa"]["patterns"]), 3) * 1.8
                - (6 if h["st2"]["dist_ma30_pct"] > 22.0 else 0)
            ))))
            h["est_win_prob"] = est_p
            qualified.append(h)

        if qualified:
            qualified.sort(key=lambda x: (1 if x["st2"]["fundamental_ok"] else 0, x["rank_score"]), reverse=True)
            save_scan_leaderboard(db, "STAGE2_WEEKLY", today_key, [x["symbol"] for x in qualified[:10]])

            top_ov = qualified[:10]
            lines = [
                f"🏆 <b>WEEKLY STAGE-2 &amp; PRICE ACTION SCANNER ({now.strftime('%d %b %Y')})</b>",
                f"<i>30W-MA Rising ✅ | Green Vol ✅ | S/R &amp; Trendline Patterns ✅ | RS vs {bench['label']} ✅ | Profitable Growth ✅</i>\n",
            ]
            for idx, h in enumerate(top_ov, 1):
                sym = h["symbol"]
                st2 = h["st2"]
                tag = "F&amp;O" if h["meta"]["is_fno"] else "N500"
                f_icon = "✅" if st2["fundamental_ok"] else "🟡"
                pats = st2["pa"]["patterns"][:2]
                pat_txt = f"\n   📐 {esc(' + '.join(pats))}" if pats else ""
                rev_s = f"Rev {st2['rev_growth_pct']:+.0f}%" if st2["rev_growth_pct"] is not None else "Rev N/A"
                eps_s = f"EPS {st2['eps_growth_pct']:+.0f}%" if st2["eps_growth_pct"] is not None else "EPS N/A"
                lines.append(
                    f"{idx}. <b>{esc(sym)}</b> [{tag}] — ₹{st2['cmp']} | 🎲 <b>~{h['est_win_prob']}%</b>\n"
                    f"   📈 RS(3M): <b>{st2['rs_3m_pct']:+.1f}%</b> | Green Vol: <b>{st2['vol_exp_w']}x</b> | "
                    f"30W-MA: ₹{st2['ma30_w']} | {f_icon} {rev_s}, {eps_s}{pat_txt}"
                )

            if blocked_red_vol or blocked_loss:
                lines.append("\n────────────")
                if blocked_red_vol:
                    lines.append(f"🛡️ <i>Auto-Blocked Red-Vol Traps: {esc(', '.join(blocked_red_vol[:8]))}</i>")
                if blocked_loss:
                    lines.append(f"🛡️ <i>Auto-Blocked Loss-Making: {esc(', '.join(blocked_loss[:8]))}</i>")

            lines.append("\n👇 <i>Keela Top 5 Stage-2 BUY Picks-kku Weekly Chart + F&amp;O OI + Entry / SL / Targets varuthu...</i>")
            send_telegram_text("\n".join(lines))
            time.sleep(1.5)

            sent_count = 0
            for h in qualified[:7]:
                if sent_count >= 5:
                    break
                sym = h["symbol"]
                meta = h["meta"]
                st2 = h["st2"]
                dlv = h["deliv"]
                df_w = df_cache.get(sym)
                if df_w is None:
                    continue

                fo_oi = get_symbol_fo_oi_summary(sym, st2["cmp"], fo_cache) if meta["is_fno"] else None
                ai = analyze_stage2_with_ai(meta, st2, dlv, h["est_win_prob"], fo_oi=fo_oi)
                if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 6.5:
                    continue

                raw_prob = parse_win_prob(ai.get("win_probability"), h["est_win_prob"])
                action_txt, win_prob, gate_warns = determine_action_verdict(stage2=st2, win_prob=raw_prob, is_weekly_mode=True)

                chart_file = f"/tmp/st2_{sym}.png"
                tag_sub = st2["pa"]["patterns"][0][:22] if st2["pa"]["patterns"] else f"GreenVol: {st2['vol_exp_w']}x"
                plot_weekly_stage2_chart(sym, df_w, st2, chart_file, subtitle_tag=tag_sub)

                tag = "F&O + Nifty 500" if meta["is_fno"] else "Nifty 500"
                mcap_txt = f"₹{st2['mcap_cr']:,.0f} Cr" if st2.get("mcap_cr") else "N/A"
                rev_s = f"{st2['rev_growth_pct']:+.1f}%" if st2.get("rev_growth_pct") is not None else "N/A"
                eps_s = f"{st2['eps_growth_pct']:+.1f}%" if st2.get("eps_growth_pct") is not None else "N/A"
                roe_s = f"{st2['roe_pct']:.1f}%" if st2.get("roe_pct") is not None else "N/A"
                oi_line = format_fo_oi_line(fo_oi)
                pa_line = format_patterns_line(st2.get("pa"))
                dlv_line = (
                    f"• <b>Latest BC Delivery:</b> {dlv['deliv_pct']}% ({dlv['deliv_qty_ratio']}x | ₹{dlv['deliv_val_cr']} Cr)\n"
                    if dlv else ""
                )
                warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + gate_warns))
                warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean Stage-2 Weekly Positional Setup (Green Vol + Profitable)"

                conv_lbl = ai.get("conviction", "HIGH")
                if "WAIT" in action_txt and conv_lbl == "HIGH":
                    conv_lbl = "MEDIUM (Wait Trigger)"

                short_cap = (
                    f"🏆 <b>STAGE-2 POSITIONAL #{sent_count + 1}: {esc(sym)}</b> ({esc(tag)})\n"
                    f"<b>ACTION: {esc(action_txt)}</b>\n"
                    f"<b>{esc(ai.get('pattern_type'))}</b> | Conviction: <b>{esc(conv_lbl)}</b> | Win Prob: <b>{win_prob}%</b>\n"
                    f"CMP: ₹{st2['cmp']} | 30W-MA: ₹{st2['ma30_w']} | RS(3M): <b>{st2['rs_3m_pct']:+.1f}%</b>"
                )

                full_report = (
                    f"📈 <b>{esc(sym)} — WEEKLY STAGE-2 POSITIONAL PLAN</b>\n"
                    f"🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
                    f"{pa_line}"
                    f"{oi_line}"
                    f"• <b>30-Week MA:</b> ₹{st2['ma30_w']} (Rising ✅ | +{st2['dist_ma30_pct']}% above MA)\n"
                    f"• <b>Base Breakout Level:</b> ₹{st2['base_high']} | Green Weekly Vol: <b>{st2['vol_exp_w']}x</b>\n"
                    f"• <b>Relative Strength ({st2['bench_label']}):</b> 3M: <b>{st2['rs_3m_pct']:+.1f}%</b> | 6M: <b>{st2['rs_6m_pct']:+.1f}%</b>\n"
                    f"• <b>Fundamentals:</b> Mcap {mcap_txt} | Rev: {rev_s} | EPS: {eps_s} | ROE: {roe_s}\n"
                    f"{dlv_line}\n"
                    f"🎯 <b>Trade Type:</b> <b>POSITIONAL (1–3 Months)</b> | 🎲 <b>Winning Probability: {win_prob}%</b>\n"
                    f"• <b>Entry Zone:</b> {esc(ai.get('entry_zone'))}\n"
                    f"• <b>Weekly Stop-Loss:</b> {esc(ai.get('stop_loss'))}\n"
                    f"• <b>Targets:</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n"
                    f"• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
                    f"🧠 <b>AI Positional Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
                    f"<b>Risk Checks:</b>\n{warn_txt}"
                )

                send_chart_and_report(chart_file, short_cap, full_report)

                if "AVOID" not in action_txt:
                    entry_num = extract_price_near(ai.get("entry_zone"), st2["cmp"], st2["cmp"])
                    sl_num = extract_price_near(ai.get("stop_loss"), st2["cmp"], st2["wk_sl"])
                    t1_num = extract_price_near(ai.get("target_1"), st2["cmp"], st2["wk_t1"])
                    if sl_num >= entry_num:
                        sl_num = st2["wk_sl"]
                    if t1_num <= entry_num:
                        t1_num = st2["wk_t1"]
                    record_pick(db, today_key, sym, "STAGE2_WEEKLY", "POSITIONAL",
                                entry_num, sl_num, t1_num, win_prob, ai.get("pattern_type", "Stage-2"), side="LONG")

                sent_count += 1
                time.sleep(2)
        else:
            send_telegram_text(
                f"🏆 <b>WEEKLY STAGE-2 POSITIONAL SCANNER ({now.strftime('%d %b %Y')})</b>\n\n"
                f"Technicals pass panna stocks ellame loss-making fundamentals-la filter aagiduchu: {', '.join(blocked_loss)}"
            )
    else:
        trap_note = f"\n🛡️ Auto-Blocked Red-Vol Traps: {', '.join(blocked_red_vol[:8])}" if blocked_red_vol else ""
        send_telegram_text(
            f"🏆 <b>WEEKLY STAGE-2 POSITIONAL SCANNER ({now.strftime('%d %b %Y')})</b>\n\n"
            f"Indha vaaram strict Stage-2 + Green Volume + Price Action checklist pass panna fresh stocks ethuvum illa.{trap_note}"
        )

    # ---------- PART B: STAGE-4 F&O BREAKDOWN OUTPUT (SHORT SIDE) ----------
    if stage4_hits:
        stage4_hits.sort(key=lambda x: x["rank_score"], reverse=True)
        save_scan_leaderboard(db, "STAGE4_WEEKLY", today_key, [x["symbol"] for x in stage4_hits[:8]])

        s4_lines = [
            f"🔻 <b>F&amp;O WEEKLY STAGE-4 BREAKDOWN RADAR ({now.strftime('%d %b %Y')})</b>",
            f"<i>30W-MA Falling 🔻 | Heavy Red Vol 🔻 | Weak RS vs {bench['label']} ({len(stage4_hits)} F&amp;O Stocks):</i>\n",
        ]
        for idx, h in enumerate(stage4_hits[:6], 1):
            st4 = h["st4"]
            pcr_s = f" | PCR {h['fo_oi']['pcr']}" if h.get("fo_oi") else ""
            s4_lines.append(
                f"{idx}. <b>{esc(h['symbol'])}</b> [F&amp;O] — ₹{st4['cmp']} | 🎲 <b>~{h['est_win_prob']}%</b>\n"
                f"   📉 RS(3M): <b>{st4['rs_3m_pct']:+.1f}%</b> | Red Vol: <b>{st4['red_vol_ratio']}x</b> | "
                f"30W-MA: ₹{st4['ma30_w']}{pcr_s}"
            )
        s4_lines.append("\n👇 <i>Keela Top 2 F&amp;O Stage-4 Positional SHORT charts &amp; trade plans varuthu...</i>")
        send_telegram_text("\n".join(s4_lines))
        time.sleep(1.5)

        s4_sent = 0
        for h in stage4_hits[:4]:
            if s4_sent >= 2:
                break
            sym = h["symbol"]
            meta = h["meta"]
            st4 = h["st4"]
            dlv = h["deliv"]
            fo_oi = h["fo_oi"]
            df_w = df_cache.get(sym)
            if df_w is None:
                continue

            st4.update(fetch_fundamentals(sym))
            ai = analyze_stage4_with_ai(meta, st4, dlv, h["est_win_prob"], fo_oi=fo_oi)
            if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 6.5:
                continue

            raw_prob = parse_win_prob(ai.get("win_probability"), h["est_win_prob"])
            action_txt, win_prob, gate_warns = determine_short_action_verdict(
                stage4=st4, win_prob=raw_prob, is_fno=True, is_weekly_mode=True
            )

            chart_file = f"/tmp/st4_{sym}.png"
            plot_weekly_stage4_chart(sym, df_w, st4, chart_file, subtitle_tag=f"RedVol: {st4['red_vol_ratio']}x")

            oi_line = format_fo_oi_line(fo_oi)
            dlv_line = (
                f"• <b>Latest BC Delivery:</b> {dlv['deliv_pct']}% ({dlv['deliv_qty_ratio']}x | ₹{dlv['deliv_val_cr']} Cr)\n"
                if dlv else ""
            )
            warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + gate_warns))
            warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean Stage-4 Breakdown (F&O Short / PE)"

            short_cap = (
                f"🔻 <b>STAGE-4 F&amp;O SHORT #{s4_sent + 1}: {esc(sym)}</b> (F&amp;O)\n"
                f"<b>ACTION: {esc(action_txt)}</b>\n"
                f"<b>{esc(ai.get('pattern_type'))}</b> | Conviction: <b>{esc(ai.get('conviction'))}</b> | Win Prob: <b>{win_prob}%</b>\n"
                f"CMP: ₹{st4['cmp']} | 30W-MA: ₹{st4['ma30_w']} | RS(3M): <b>{st4['rs_3m_pct']:+.1f}%</b>"
            )

            full_report = (
                f"📉 <b>{esc(sym)} — WEEKLY STAGE-4 POSITIONAL SHORT PLAN</b>\n"
                f"🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
                f"{oi_line}"
                f"• <b>30-Week MA:</b> ₹{st4['ma30_w']} (Falling 🔻 | {st4['dist_ma30_pct']}% below MA)\n"
                f"• <b>Support Breakdown:</b> ₹{st4['base_low']} | Red Weekly Vol: <b>{st4['red_vol_ratio']}x</b>\n"
                f"• <b>Relative Strength ({st4['bench_label']}):</b> 3M: <b>{st4['rs_3m_pct']:+.1f}%</b> | 6M: <b>{st4['rs_6m_pct']:+.1f}%</b>\n"
                f"{dlv_line}\n"
                f"🎯 <b>Trade Type:</b> <b>F&amp;O POSITIONAL SHORT / PE</b> | 🎲 <b>Winning Probability: {win_prob}%</b>\n"
                f"• <b>Short Entry Zone:</b> {esc(ai.get('entry_zone'))}\n"
                f"• <b>Weekly Stop-Loss (Above):</b> {esc(ai.get('stop_loss'))}\n"
                f"• <b>Targets (Below):</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n"
                f"• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
                f"🧠 <b>AI Bearish Positional Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
                f"<b>Risk Checks:</b>\n{warn_txt}"
            )

            send_chart_and_report(chart_file, short_cap, full_report)

            entry_num = extract_price_near(ai.get("entry_zone"), st4["cmp"], st4["cmp"])
            sl_num = extract_price_near(ai.get("stop_loss"), st4["cmp"], st4["wk_short_sl"])
            t1_num = extract_price_near(ai.get("target_1"), st4["cmp"], st4["wk_short_t1"])
            if sl_num <= entry_num:
                sl_num = st4["wk_short_sl"]
            if t1_num >= entry_num:
                t1_num = st4["wk_short_t1"]
            record_pick(db, today_key, sym, "STAGE4_WEEKLY", "SHORT / PE",
                        entry_num, sl_num, t1_num, win_prob, ai.get("pattern_type", "Stage-4"), side="SHORT")

            s4_sent += 1
            time.sleep(2)

    save_json(DB_FILE, db)
    print("Weekly Stage-2 & Stage-4 scan complete.")


# ================== MODE 6: SATURDAY WEEKLY PERFORMANCE & WIN % REPORT (LONG + SHORT) ==================
def run_weekly_review_mode():
    print("Running Saturday Weekly Performance & Strategy Win % Report...")
    now = datetime.now(IST)
    week_cutoff = (now - timedelta(days=8)).strftime("%Y-%m-%d")

    db = load_json(DB_FILE, default_db())
    tracker = db.get("picks_tracker", [])

    if not tracker:
        send_telegram_text(
            f"📈 <b>SATURDAY WEEKLY SCORECARD ({now.strftime('%d %b %Y')})</b>\n\n"
            "Innum tracked picks ethuvum illa. Alerts run aanathum next Saturday-la irunthu full performance &amp; Strategy Win % report varum!"
        )
        return

    price_cache = {}
    for p in tracker:
        if p.get("status") != "OPEN" and p.get("date", "") < week_cutoff:
            continue
        sym = p["symbol"]
        if sym not in price_cache:
            try:
                df = yf.Ticker(f"{sym}.NS").history(period="2mo", interval="1d")
                if df is not None and not df.empty:
                    if isinstance(df.columns, pd.MultiIndex):
                        df.columns = df.columns.get_level_values(0)
                    df.index = df.index.tz_localize(None)
                    price_cache[sym] = df
                else:
                    price_cache[sym] = None
            except Exception:
                price_cache[sym] = None

        df = price_cache.get(sym)
        if df is None or df.empty:
            continue

        pick_dt = pd.Timestamp(p["date"])
        if p.get("source_type") in ("MONDAY_MASTER", "MONDAY_MASTER_SHORT"):
            after_df = df[df.index >= pick_dt]
        else:
            after_df = df[df.index > pick_dt]
            if after_df.empty:
                after_df = df[df.index >= pick_dt]
        if after_df.empty:
            continue

        entry = float(p["entry"])
        sl = float(p["sl"])
        t1 = float(p["t1"])
        side = p.get("side", "LONG")
        if entry <= 0:
            continue

        last_close = float(after_df["Close"].iloc[-1])
        p["last_cmp"] = round(last_close, 2)

        if side == "SHORT":
            min_low = float(after_df["Low"].min())
            p["max_gain_pct"] = round(((entry - min_low) / entry) * 100.0, 2)
            if p.get("status") == "OPEN":
                resolved = False
                for _, bar in after_df.iterrows():
                    if float(bar["High"]) >= sl:
                        p["status"] = "LOSS"
                        p["exit_pct"] = round(((entry - sl) / entry) * 100.0, 2)
                        resolved = True
                        break
                    if float(bar["Low"]) <= t1:
                        p["status"] = "WIN"
                        p["exit_pct"] = round(((entry - t1) / entry) * 100.0, 2)
                        resolved = True
                        break
                if not resolved:
                    p["exit_pct"] = round(((entry - last_close) / entry) * 100.0, 2)
        else:
            max_high = float(after_df["High"].max())
            p["max_gain_pct"] = round(((max_high - entry) / entry) * 100.0, 2)
            if p.get("status") == "OPEN":
                resolved = False
                for _, bar in after_df.iterrows():
                    if float(bar["Low"]) <= sl:
                        p["status"] = "LOSS"
                        p["exit_pct"] = round(((sl - entry) / entry) * 100.0, 2)
                        resolved = True
                        break
                    if float(bar["High"]) >= t1:
                        p["status"] = "WIN"
                        p["exit_pct"] = round(((t1 - entry) / entry) * 100.0, 2)
                        resolved = True
                        break
                if not resolved:
                    p["exit_pct"] = round(((last_close - entry) / entry) * 100.0, 2)

    save_json(DB_FILE, db)

    def calc_stats(items):
        wins = sum(1 for x in items if x["status"] == "WIN")
        losses = sum(1 for x in items if x["status"] == "LOSS")
        opens = sum(1 for x in items if x["status"] == "OPEN")
        closed = wins + losses
        green_open = sum(1 for x in items if x["status"] == "OPEN" and x.get("exit_pct", 0) > 0)
        win_rate = round((wins / closed) * 100.0, 1) if closed > 0 else 0.0
        eff_rate = round(((wins + green_open) / len(items)) * 100.0, 1) if items else 0.0
        avg_ret = round(float(np.mean([x.get("exit_pct", 0.0) for x in items])), 2) if items else 0.0
        return {
            "total": len(items), "wins": wins, "losses": losses, "opens": opens,
            "closed": closed, "win_rate": win_rate, "eff_rate": eff_rate, "avg_ret": avg_ret
        }

    mon_week = [p for p in tracker if p.get("source_type") == "MONDAY_MASTER" and p.get("date", "") >= week_cutoff]
    mon_all = [p for p in tracker if p.get("source_type") == "MONDAY_MASTER"]
    mon_short_week = [p for p in tracker if p.get("source_type") == "MONDAY_MASTER_SHORT" and p.get("date", "") >= week_cutoff]
    eng_week = [p for p in tracker if p.get("source_type") not in ("MONDAY_MASTER", "MONDAY_MASTER_SHORT") and p.get("date", "") >= week_cutoff]
    eng_all = [p for p in tracker if p.get("source_type") not in ("MONDAY_MASTER", "MONDAY_MASTER_SHORT")]

    wk = calc_stats(eng_week)
    all_st = calc_stats(eng_all)
    src_labels = {
        "WEEKEND_DIGEST": "SUN",
        "ACCUMULATION": "BC",
        "LIVE_NEWS": "NEWS",
        "STAGE2_WEEKLY": "STAGE2",
        "DISTRIBUTION": "BC-DIST🔴",
        "STAGE4_WEEKLY": "STAGE4🔴",
        "LIVE_NEWS_SHORT": "NEWS🔴",
        "WEEKEND_SHORT": "WKND🔴",
    }

    lines = [
        f"📈 <b>SATURDAY WEEKLY SCORECARD ({now.strftime('%d %b %Y')})</b>",
        "<i>Monday Master Buy/Short List + All Strategy Engines Real Market Performance:</i>\n",
    ]

    if mon_week:
        ms = calc_stats(mon_week)
        ma = calc_stats(mon_all)
        lines.extend([
            f"🎯 <b>MONDAY MASTER BUY LIST RESULT ({ms['total']} Calls):</b>",
            f"• ✅ <b>Success (Target Hit): {ms['wins']}</b> | ❌ <b>Fail (SL Hit): {ms['losses']}</b> | ⏳ Open: <b>{ms['opens']}</b>",
            f"• 🏆 <b>Monday Buy Win %:</b> <b>{ms['win_rate']}%</b> (Green Rate: {ms['eff_rate']}% | Avg: <b>{ms['avg_ret']:+.2f}%</b>)",
            f"• 📚 <i>All-Time Monday Buy: {ma['win_rate']}% ({ma['wins']}W / {ma['losses']}L across {ma['total']} calls)</i>",
        ])
        for p in mon_week:
            st_icon = "✅ SUCCESS" if p["status"] == "WIN" else ("❌ FAIL" if p["status"] == "LOSS" else "⏳ OPEN")
            lines.append(
                f"  • <b>{esc(p['symbol'])}</b> [{esc(p.get('note', 'TOP'))}] ({p['win_prob']}%): "
                f"₹{p['entry']} → ₹{p['last_cmp']} | <b>{st_icon} ({p['exit_pct']:+.1f}%)</b> "
                f"<i>(Max {p['max_gain_pct']:+.1f}%)</i>"
            )
        lines.append("\n────────────")

    if mon_short_week:
        ss = calc_stats(mon_short_week)
        lines.extend([
            f"🔻 <b>MONDAY F&amp;O SHORT LIST RESULT ({ss['total']} Calls):</b>",
            f"• ✅ <b>Target Hit: {ss['wins']}</b> | ❌ <b>SL Hit: {ss['losses']}</b> | ⏳ Open: <b>{ss['opens']}</b>",
            f"• 🎯 <b>Monday Short Win %:</b> <b>{ss['win_rate']}%</b> (Avg: <b>{ss['avg_ret']:+.2f}%</b>)",
        ])
        for p in mon_short_week:
            st_icon = "✅ SUCCESS" if p["status"] == "WIN" else ("❌ FAIL" if p["status"] == "LOSS" else "⏳ OPEN")
            lines.append(
                f"  • <b>{esc(p['symbol'])}</b> [SHORT:{esc(p.get('note', 'F&O'))}] ({p['win_prob']}%): "
                f"₹{p['entry']} → ₹{p['last_cmp']} | <b>{st_icon} ({p['exit_pct']:+.1f}%)</b> "
                f"<i>(Max {p['max_gain_pct']:+.1f}%)</i>"
            )
        lines.append("\n────────────")

    lines.extend([
        f"🏆 <b>ALL ENGINES THIS WEEK ({wk['total']} Picks):</b>",
        f"• ✅ Target Hit: <b>{wk['wins']}</b> | ❌ SL Hit: <b>{wk['losses']}</b> | ⏳ Open: <b>{wk['opens']}</b>",
        f"• 🎯 <b>Closed Strategy Win %:</b> <b>{wk['win_rate']}%</b> (Pos/Green Rate: {wk['eff_rate']}%)",
        f"• 📊 <b>Avg Return (Week):</b> <b>{wk['avg_ret']:+.2f}%</b>",
        f"• 📚 <b>All-Time Cumulative Win %:</b> <b>{all_st['win_rate']}%</b> ({all_st['wins']}W / {all_st['losses']}L across {all_st['total']} picks)\n",
        "────────────",
        "<b>Category-wise Accuracy (All Tracked):</b>",
    ])

    for key, label in [
        ("MONDAY_MASTER", "🎯 Monday Master Buy List"),
        ("MONDAY_MASTER_SHORT", "🔻 Monday F&O Short List"),
        ("STAGE2_WEEKLY", "🏆 Weekly Stage-2 Buy"),
        ("STAGE4_WEEKLY", "📉 Weekly Stage-4 Short"),
        ("ACCUMULATION", "📦 BC Accumulation (Buy)"),
        ("DISTRIBUTION", "🔴 BC Distribution (Short)"),
        ("WEEKEND_DIGEST", "📅 Sunday Digest"),
        ("LIVE_NEWS", "⚡ Live News Buy"),
        ("LIVE_NEWS_SHORT", "🔴 Live News Short"),
    ]:
        sub = [p for p in tracker if p.get("source_type") == key]
        if sub:
            st = calc_stats(sub)
            lines.append(
                f"• {label}: <b>{st['win_rate']}%</b> Win ({st['wins']}W/{st['losses']}L/{st['opens']}O | Avg {st['avg_ret']:+.1f}%)"
            )

    if eng_week:
        lines.append("\n────────────\n<b>Other Engine Picks (This Week):</b>")
        for p in eng_week[:20]:
            st_icon = "✅ WIN" if p["status"] == "WIN" else ("❌ SL" if p["status"] == "LOSS" else "⏳ OPEN")
            stag = src_labels.get(p.get("source_type"), "SWING")
            lines.append(
                f"• <b>{esc(p['symbol'])}</b> [{stag}] ({p['win_prob']}%): "
                f"₹{p['entry']} → ₹{p['last_cmp']} | <b>{st_icon} ({p['exit_pct']:+.1f}%)</b> "
                f"<i>(Max {p['max_gain_pct']:+.1f}%)</i>"
            )

    send_telegram_text("\n".join(lines))
    print("Saturday Weekly Review sent.")


if __name__ == "__main__":
    mode = sys.argv[1].lower() if len(sys.argv) > 1 else "live"
    print(f"Running Momentum Bot in mode: {mode}")
    if mode == "test":
        run_test_mode()
    elif mode == "premarket":
        run_premarket_mode()
    elif mode == "weekend":
        run_weekend_mode()
    elif mode == "accumulation":
        run_accumulation_mode()
    elif mode == "stage2_weekly":
        run_stage2_weekly_mode()
    elif mode == "weekly_review":
        run_weekly_review_mode()
    else:
        run_live_mode()