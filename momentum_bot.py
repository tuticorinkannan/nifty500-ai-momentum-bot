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

# ================== CONFIG ==================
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
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Referer": "https://www.bseindia.com/corporates/ann.html",
    "Origin": "https://www.bseindia.com",
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
}

WEB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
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
        return "\n".join([f"• {esc(str(n).strip().lstrip('•-* '))}" for n in notes if str(n).strip()])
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
    return re.sub(r"[^a-z0-9]", "", s)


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
        "sent_ids": [], "sent_sym_days": [], "daily_log": [],
        "weekend_buffer": [], "recent_scans": {}, "picks_tracker": [],
    }


def save_scan_leaderboard(db, engine_key, date_str, symbols):
    db.setdefault("recent_scans", {})[engine_key] = {
        "date": date_str,
        "symbols": list(dict.fromkeys([s.upper() for s in symbols]))[:15],
    }


def extract_price_near(text, ref_cmp, fallback):
    for n in re.findall(r"\d+(?:,\d+)*(?:\.\d+)?", str(text or "")):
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


# ================== WYCKOFF SOS / JAC + BU / LPS / LPSY ENGINE ==================
def detect_wyckoff_sos_lps(df):
    """Detects Wyckoff BU/LPS (low-vol retest after SOS/JAC), fresh SOS/JAC, and Bearish SOW+LPSY."""
    empty = {
        "status": "NONE",
        "label": "",
        "creek_level": None,
        "lps_level": None,
        "sos_vol_ratio": 0.0,
        "pb_vol_ratio": 0.0,
    }
    if df is None or len(df) < 35:
        return empty

    work = df.dropna(subset=["Open", "High", "Low", "Close", "Volume"]).copy()
    n = len(work)
    if n < 35:
        return empty

    prev_c = work["Close"].shift(1)
    tr = pd.concat([
        work["High"] - work["Low"],
        (work["High"] - prev_c).abs(),
        (work["Low"] - prev_c).abs(),
    ], axis=1).max(axis=1)
    atr_s = tr.rolling(14).mean()
    vol20_s = work["Volume"].shift(1).rolling(20).mean()
    prior_hi20 = work["High"].shift(1).rolling(20).max()
    prior_lo20 = work["Low"].shift(1).rolling(20).min()

    last = work.iloc[-1]
    cmp = float(last["Close"])
    last_o, last_h, last_l, last_v = float(last["Open"]), float(last["High"]), float(last["Low"]), float(last["Volume"])
    last_c_pos = (cmp - last_l) / max(last_h - last_l, 1e-6)
    last_green = cmp > last_o

    # 1. Check for Wyckoff BU / LPS (SOS/JAC occurred 2 to 10 bars ago, now low-vol retest at Creek)
    best_lps = None
    for k in range(n - 3, max(21, n - 11), -1):
        creek = float(prior_hi20.iloc[k]) if not pd.isna(prior_hi20.iloc[k]) else 0.0
        avg_vk = float(vol20_s.iloc[k]) if not pd.isna(vol20_s.iloc[k]) else 0.0
        atr_k = float(atr_s.iloc[k]) if not pd.isna(atr_s.iloc[k]) else cmp * 0.025
        if creek <= 0 or avg_vk <= 0 or atr_k <= 0:
            continue

        bk = work.iloc[k]
        ok, hk, lk, ck, vk = float(bk["Open"]), float(bk["High"]), float(bk["Low"]), float(bk["Close"]), float(bk["Volume"])
        rng_k = max(hk - lk, 1e-6)
        c_pos_k = (ck - lk) / rng_k
        vr_k = vk / avg_vk

        # Valid SOS / JAC breakout bar
        if ck > creek and ck > ok and rng_k >= 1.0 * atr_k and vr_k >= 1.35 and c_pos_k >= 0.55:
            pb = work.iloc[k + 1:]
            pb_low = float(pb["Low"].min())
            pb_avg_v = float(pb["Volume"].mean())
            pb_avg_rng = float((pb["High"] - pb["Low"]).mean())

            retested_creek = (creek * 0.965 <= pb_low <= creek * 1.04)
            holding_support = (cmp >= creek * 0.975) and (cmp <= hk * 1.05)
            dry_vol = (pb_avg_v <= vk * 0.78) and (last_v <= vk * 0.92)
            calm_spread = pb_avg_rng <= rng_k * 0.95

            if retested_creek and holding_support and dry_vol and calm_spread:
                pb_vr = round(pb_avg_v / avg_vk, 2)
                sos_vr = round(vr_k, 2)
                if last_green or last_c_pos >= 0.55:
                    best_lps = {
                        "status": "WYCKOFF_BU_LPS_CONFIRMED",
                        "label": f"🎯 Wyckoff BU / LPS Sniper Retest (Creek ₹{creek:.1f} | LPS ₹{pb_low:.1f} | Dry Vol {pb_vr}x)",
                        "creek_level": round(creek, 2),
                        "lps_level": round(pb_low, 2),
                        "sos_vol_ratio": sos_vr,
                        "pb_vol_ratio": pb_vr,
                    }
                    break
                elif best_lps is None:
                    best_lps = {
                        "status": "WYCKOFF_BU_LPS_WATCH",
                        "label": f"👀 Wyckoff BU Pullback to Creek ₹{creek:.1f} (Dry Vol {pb_vr}x — Watch Bounce)",
                        "creek_level": round(creek, 2),
                        "lps_level": round(pb_low, 2),
                        "sos_vol_ratio": sos_vr,
                        "pb_vol_ratio": pb_vr,
                    }

    if best_lps:
        return best_lps

    # 2. Check for Bearish Wyckoff SOW + LPSY (Breakdown below Ice 2-10 bars ago + weak-vol bounce)
    for k in range(n - 3, max(21, n - 11), -1):
        ice = float(prior_lo20.iloc[k]) if not pd.isna(prior_lo20.iloc[k]) else 0.0
        avg_vk = float(vol20_s.iloc[k]) if not pd.isna(vol20_s.iloc[k]) else 0.0
        atr_k = float(atr_s.iloc[k]) if not pd.isna(atr_s.iloc[k]) else cmp * 0.025
        if ice <= 0 or avg_vk <= 0 or atr_k <= 0:
            continue

        bk = work.iloc[k]
        ok, hk, lk, ck, vk = float(bk["Open"]), float(bk["High"]), float(bk["Low"]), float(bk["Close"]), float(bk["Volume"])
        rng_k = max(hk - lk, 1e-6)
        c_pos_k = (ck - lk) / rng_k
        vr_k = vk / avg_vk

        if ck < ice and ck < ok and rng_k >= 1.0 * atr_k and vr_k >= 1.35 and c_pos_k <= 0.45:
            bn = work.iloc[k + 1:]
            bn_high = float(bn["High"].max())
            bn_avg_v = float(bn["Volume"].mean())
            retested_ice = (ice * 0.96 <= bn_high <= ice * 1.035)
            staying_weak = (cmp <= ice * 1.02) and (cmp >= lk * 0.95)
            weak_vol = (bn_avg_v <= vk * 0.78)

            if retested_ice and staying_weak and weak_vol:
                return {
                    "status": "WYCKOFF_LPSY",
                    "label": f"🔻 Wyckoff SOW + LPSY Retest (Ice ₹{ice:.1f} | LPSY ₹{bn_high:.1f} | Weak Vol)",
                    "creek_level": round(ice, 2),
                    "lps_level": round(bn_high, 2),
                    "sos_vol_ratio": round(vr_k, 2),
                    "pb_vol_ratio": round(bn_avg_v / avg_vk, 2),
                }

    # 3. Check last 2 bars for Fresh Wyckoff SOS / JAC (Jump Across the Creek)
    for k in (n - 1, n - 2):
        creek = float(prior_hi20.iloc[k]) if not pd.isna(prior_hi20.iloc[k]) else 0.0
        avg_vk = float(vol20_s.iloc[k]) if not pd.isna(vol20_s.iloc[k]) else 0.0
        atr_k = float(atr_s.iloc[k]) if not pd.isna(atr_s.iloc[k]) else cmp * 0.025
        if creek <= 0 or avg_vk <= 0 or atr_k <= 0:
            continue

        bk = work.iloc[k]
        ok, hk, lk, ck, vk = float(bk["Open"]), float(bk["High"]), float(bk["Low"]), float(bk["Close"]), float(bk["Volume"])
        rng_k = max(hk - lk, 1e-6)
        c_pos_k = (ck - lk) / rng_k
        vr_k = vk / avg_vk

        if ck > creek and ck > ok and rng_k >= 1.2 * atr_k and vr_k >= 1.5 and c_pos_k >= 0.65 and cmp >= creek:
            return {
                "status": "WYCKOFF_SOS_JAC",
                "label": f"🚀 Wyckoff SOS / JAC Breakout (Creek ₹{creek:.1f} | Vol {vr_k:.1f}x)",
                "creek_level": round(creek, 2),
                "lps_level": round(creek, 2),
                "sos_vol_ratio": round(vr_k, 2),
                "pb_vol_ratio": 0.0,
            }

    return empty


def format_wyckoff_line(wyck):
    if not wyck or wyck.get("status") == "NONE" or not wyck.get("label"):
        return ""
    return f"🏛️ <b>Wyckoff Phase:</b> {esc(wyck['label'])}\n"


# ================== EFFORT vs RESULT ABSORPTION ENGINE ==================
def detect_absorption_effort_result(df, sup_lvl, res_lvl, ema20=None, ema50=None):
    empty = {"status": "NONE", "label": "", "vol_ratio": 0.0, "trigger_price": None, "candle_high": None, "candle_low": None}
    if df is None or len(df) < 25:
        return empty

    work = df.dropna(subset=["Open", "High", "Low", "Close", "Volume"]).copy()
    if len(work) < 25:
        return empty

    prev_c = work["Close"].shift(1)
    tr = pd.concat([
        work["High"] - work["Low"],
        (work["High"] - prev_c).abs(),
        (work["Low"] - prev_c).abs(),
    ], axis=1).max(axis=1)
    atr_s = tr.rolling(14).mean()
    vol20_s = work["Volume"].shift(1).rolling(20).mean()

    n = len(work)
    candidates = []

    for idx in range(max(20, n - 3), n):
        bar = work.iloc[idx]
        o, h, l, c, v = float(bar["Open"]), float(bar["High"]), float(bar["Low"]), float(bar["Close"]), float(bar["Volume"])
        atr = float(atr_s.iloc[idx]) if not pd.isna(atr_s.iloc[idx]) else c * 0.025
        avg_v = float(vol20_s.iloc[idx]) if not pd.isna(vol20_s.iloc[idx]) else v
        if avg_v <= 0 or atr <= 0 or c <= 0:
            continue

        vr = round(v / avg_v, 2)
        if vr < 1.5:
            continue

        rng = max(h - l, 1e-6)
        body = abs(c - o)
        c_pos = (c - l) / rng
        lower_wick_pct = (min(o, c) - l) / rng
        upper_wick_pct = (h - max(o, c)) / rng

        near_sup = (
            (sup_lvl and l <= sup_lvl * 1.035)
            or (ema20 and abs(l - ema20) / c <= 0.025 and c >= ema20 * 0.985)
            or (ema50 and abs(l - ema50) / c <= 0.025 and c >= ema50 * 0.985)
        )
        near_res = bool(res_lvl and h >= res_lvl * 0.965)
        later_closes = [float(work.iloc[j]["Close"]) for j in range(idx + 1, n)]

        buy_effort = (body <= 0.65 * atr and c_pos >= 0.38) or (lower_wick_pct >= 0.42 and c_pos >= 0.48)
        if near_sup and buy_effort:
            bos = any(lc > h for lc in later_closes)
            if bos:
                candidates.append((4, {
                    "status": "BUY_ABSORPTION_BOS",
                    "label": f"🟢 Buying Absorption + BOS Confirmed (Vol {vr}x at Support)",
                    "vol_ratio": vr, "trigger_price": round(h, 2),
                    "candle_high": round(h, 2), "candle_low": round(l, 2),
                }))
            else:
                candidates.append((2, {
                    "status": "BUY_ABSORPTION_BUILDING",
                    "label": f"🕵️‍♂️ Buying Absorption Building (Vol {vr}x | Trigger > ₹{h:.1f})",
                    "vol_ratio": vr, "trigger_price": round(h, 2),
                    "candle_high": round(h, 2), "candle_low": round(l, 2),
                }))

        sell_effort = (body <= 0.65 * atr and c_pos <= 0.62) or (upper_wick_pct >= 0.42 and c_pos <= 0.52)
        if near_res and sell_effort:
            bos_down = any(lc < l for lc in later_closes)
            if bos_down:
                candidates.append((4, {
                    "status": "SELL_ABSORPTION_BOS",
                    "label": f"🔴 Selling Absorption + Breakdown Confirmed (Vol {vr}x at Resistance)",
                    "vol_ratio": vr, "trigger_price": round(l, 2),
                    "candle_high": round(h, 2), "candle_low": round(l, 2),
                }))
            else:
                candidates.append((3, {
                    "status": "SELL_ABSORPTION_WARNING",
                    "label": f"⚠️ Selling Absorption at Resistance (Vol {vr}x | Supply ₹{h:.1f}, Break < ₹{l:.1f})",
                    "vol_ratio": vr, "trigger_price": round(l, 2),
                    "candle_high": round(h, 2), "candle_low": round(l, 2),
                }))

    if not candidates:
        return empty
    candidates.sort(key=lambda x: (x[0], x[1]["vol_ratio"]), reverse=True)
    return candidates[0][1]


def format_absorption_line(abs_info, deliv=None):
    if not abs_info or abs_info.get("status") == "NONE" or not abs_info.get("label"):
        return ""
    bc_tag = ""
    if deliv and deliv.get("deliv_qty_ratio", 0) >= 1.3 and deliv.get("deliv_pct", 0) >= 45.0:
        bc_tag = " | <b>BC Confirmed</b>"
    return f"⚖️ <b>Effort vs Result:</b> {esc(abs_info['label'])}{bc_tag}\n"


# ================== SCORING & VERDICTS ==================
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

        ab_st = tech.get("absorption", {}).get("status", "NONE")
        if ab_st == "BUY_ABSORPTION_BOS":
            prob += 5.0
        elif ab_st == "BUY_ABSORPTION_BUILDING":
            prob += 2.0
        elif ab_st == "SELL_ABSORPTION_BOS":
            prob -= 6.0
        elif ab_st == "SELL_ABSORPTION_WARNING":
            prob -= 4.0

        wk_st = tech.get("wyckoff", {}).get("status", "NONE")
        if wk_st == "WYCKOFF_BU_LPS_CONFIRMED":
            prob += 6.0
        elif wk_st == "WYCKOFF_SOS_JAC":
            prob += 4.0
        elif wk_st == "WYCKOFF_BU_LPS_WATCH":
            prob += 3.0
        elif wk_st == "WYCKOFF_LPSY":
            prob -= 6.0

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
            prob += 4.0 if rs_val >= 5.0 else (-4.0 if rs_val <= -5.0 else 0.0)
        w_ab = stage2.get("absorption", {}).get("status", "NONE")
        if w_ab == "BUY_ABSORPTION_BOS":
            prob += 4.0
        elif w_ab in ("SELL_ABSORPTION_BOS", "SELL_ABSORPTION_WARNING"):
            prob -= 4.0
        w_wy = stage2.get("wyckoff", {}).get("status", "NONE")
        if w_wy == "WYCKOFF_BU_LPS_CONFIRMED":
            prob += 5.0
        elif w_wy == "WYCKOFF_SOS_JAC":
            prob += 3.0

    if is_super_pick:
        prob += 4.0
    try:
        prob += (float(score) - 6.5) * 2.8
    except Exception:
        pass
    return int(max(38, min(92, round(prob))))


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

        ab_st = tech.get("absorption", {}).get("status", "NONE")
        if ab_st == "SELL_ABSORPTION_BOS":
            prob += 5.0
        elif ab_st == "SELL_ABSORPTION_WARNING":
            prob += 2.0
        elif ab_st == "BUY_ABSORPTION_BOS":
            prob -= 6.0
        elif ab_st == "BUY_ABSORPTION_BUILDING":
            prob -= 4.0

        wk_st = tech.get("wyckoff", {}).get("status", "NONE")
        if wk_st == "WYCKOFF_LPSY":
            prob += 6.0
        elif wk_st in ("WYCKOFF_BU_LPS_CONFIRMED", "WYCKOFF_SOS_JAC"):
            prob -= 6.0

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
            prob += 4.0 if rs_val <= -5.0 else (-5.0 if rs_val >= 5.0 else 0.0)
        w_ab = stage4.get("absorption", {}).get("status", "NONE")
        if w_ab == "SELL_ABSORPTION_BOS":
            prob += 4.0
        elif w_ab in ("BUY_ABSORPTION_BOS", "BUY_ABSORPTION_BUILDING"):
            prob -= 4.0
        if stage4.get("wyckoff", {}).get("status") == "WYCKOFF_LPSY":
            prob += 5.0

    if fo_oi:
        if fo_oi.get("pcr", 1.0) <= 0.80:
            prob += 4.0
        elif fo_oi.get("pcr", 1.0) >= 1.25:
            prob -= 4.0
        if "Aggressive" in (fo_oi.get("ce_resistance") or {}).get("buildup_type", ""):
            prob += 4.0
        if "Unwinding" in (fo_oi.get("pe_support") or {}).get("buildup_type", ""):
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
    if m and 30 <= int(m.group(0)) <= 95:
        return int(m.group(0))
    return int(fallback)


def determine_action_verdict(tech=None, stage2=None, win_prob=70, is_weekly_mode=False):
    extra_warns = []
    ab_src = stage2 if (is_weekly_mode and stage2) else tech
    ab_st = (ab_src or {}).get("absorption", {}).get("status", "NONE")
    wk_st = (ab_src or {}).get("wyckoff", {}).get("status", "NONE")

    if ab_st == "SELL_ABSORPTION_BOS":
        extra_warns.append("Selling Absorption Breakdown detected at resistance (Overhead supply trap)")
    elif ab_st == "SELL_ABSORPTION_WARNING":
        extra_warns.append("Selling Absorption warning at resistance — confirm breakout close before buying")

    if is_weekly_mode and stage2:
        if stage2.get("red_vol_trap"):
            return "⛔ AVOID (Heavy Red Volume Supply)", min(win_prob, 52), ["Heavy red weekly candle distribution volume"] + extra_warns
        if stage2.get("is_loss_making"):
            return "⛔ AVOID (Loss-Making Fundamentals)", min(win_prob, 55), ["Negative ROE / loss-making bottomline"] + extra_warns
        if stage2.get("dist_ma30_pct", 0) > 22.0:
            return "⏳ WAIT FOR PULLBACK", min(win_prob, 72), [f"Stretched +{stage2['dist_ma30_pct']}% above 30W-MA"] + extra_warns
        if wk_st == "WYCKOFF_BU_LPS_CONFIRMED":
            return "🟢 SNIPER BUY (Wyckoff BU / LPS Retest)", win_prob, extra_warns
        pa = stage2.get("pa", {})
        if not stage2.get("base_breakout") and not pa.get("trendline_bo") and not pa.get("asc_triangle") and wk_st not in ("WYCKOFF_SOS_JAC", "WYCKOFF_BU_LPS_WATCH"):
            if stage2["cmp"] < stage2["base_high"] * 0.97:
                return f"⏳ WAIT FOR BREAKOUT (>₹{stage2['base_high']})", min(win_prob, 74), [f"Still below base breakout pivot ₹{stage2['base_high']}"] + extra_warns
        return "🟢 BUY ON SETUP", win_prob, extra_warns

    if tech:
        if tech.get("red_vol_trap"):
            return "⛔ AVOID / WAIT (Red Distribution Vol)", min(win_prob, 55), ["Latest session printed heavy red volume"] + extra_warns
        if ab_st == "SELL_ABSORPTION_BOS":
            return "⏳ WAIT / TRAP ALERT (Selling Absorption)", min(win_prob, 62), extra_warns
        if tech.get("runup_5d_pct", 0) > 15.0:
            return "⏳ WAIT FOR PULLBACK", min(win_prob, 68), [f"Already ran up +{tech['runup_5d_pct']}% in 5 days"] + extra_warns
        if tech.get("gap_up_pct", 0) > 5.0:
            return "⏳ WAIT FOR VWAP / 15m RETEST", min(win_prob, 70), [f"Gap-up +{tech['gap_up_pct']}% — avoid 9:15 chase"] + extra_warns
        if tech["cmp"] < tech["ema50"]:
            return "⏳ WAIT / CAUTIOUS (Below 50 EMA)", min(win_prob, 65), ["Trading below 50 EMA medium-term trend"] + extra_warns
        if wk_st == "WYCKOFF_BU_LPS_CONFIRMED":
            return "🟢 SNIPER BUY (Wyckoff BU / LPS Retest)", win_prob, extra_warns
    return "🟢 BUY ON SETUP", win_prob, extra_warns


def determine_short_action_verdict(tech=None, stage4=None, win_prob=70, is_fno=True, is_weekly_mode=False):
    extra_warns = []
    ab_src = stage4 if (is_weekly_mode and stage4) else tech
    ab_st = (ab_src or {}).get("absorption", {}).get("status", "NONE")
    wk_st = (ab_src or {}).get("wyckoff", {}).get("status", "NONE")

    if ab_st in ("BUY_ABSORPTION_BOS", "BUY_ABSORPTION_BUILDING"):
        extra_warns.append("Buying Absorption detected near support — watch for short-covering bounce")

    if is_weekly_mode and stage4:
        if stage4.get("dist_ma30_pct", 0) < -24.0:
            return "⏳ WAIT FOR BOUNCE TO SHORT (Oversold)", min(win_prob, 70), [f"Already stretched {stage4['dist_ma30_pct']}% below 30W-MA"] + extra_warns
        if not is_fno:
            return "⚠️ EXIT HOLDING / AVOID LONG (Non-F&O)", min(win_prob, 72), ["Non-F&O cash stock — avoid overnight short"] + extra_warns
        if wk_st == "WYCKOFF_LPSY":
            return "🔴 SNIPER SHORT (Wyckoff LPSY Retest)", win_prob, extra_warns
        return "🔴 SELL / SHORT (F&O / PE)", win_prob, extra_warns

    if tech:
        if ab_st == "BUY_ABSORPTION_BOS":
            return "⏳ WAIT / CAUTION (Buying Absorption at Support)", min(win_prob, 60), extra_warns
        if tech.get("runup_5d_pct", 0) < -15.0:
            return "⏳ WAIT FOR BOUNCE TO SHORT", min(win_prob, 66), [f"Already fell {tech['runup_5d_pct']}% in 5 days — short-covering risk"] + extra_warns
        if tech.get("gap_up_pct", 0) < -5.0:
            return "⏳ WAIT FOR VWAP RETEST TO SHORT", min(win_prob, 68), [f"Gap-down {tech['gap_up_pct']}% — avoid 9:15 panic short"] + extra_warns
        if not is_fno:
            return "🔴 INTRADAY SHORT / EXIT HOLDING (Non-F&O)", min(win_prob, 76), ["Cash stock: square-off intraday only (no overnight short)"] + extra_warns
        if tech["cmp"] > tech["ema50"] * 1.03:
            return "⚠️ CAUTIOUS SHORT (Still Above 50 EMA)", min(win_prob, 65), ["Trading above 50 EMA — confirm breakdown before shorting"] + extra_warns
        if wk_st == "WYCKOFF_LPSY":
            return "🔴 SNIPER SHORT (Wyckoff LPSY Retest)", win_prob, extra_warns
    return ("🔴 SELL / SHORT (F&O / PE)" if is_fno else "🔴 INTRADAY SHORT / EXIT (Non-F&O)"), win_prob, extra_warns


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
                    near_monday = abs((cur_dt - datetime.strptime(p.get("date", "2000-01-01"), "%Y-%m-%d")).days) <= 3
                except Exception:
                    pass
            if same_day or near_monday:
                p.update({
                    "date": date_str, "side": side, "trade_type": trade_type,
                    "entry": round(float(entry), 2), "sl": round(float(sl), 2),
                    "t1": round(float(t1), 2), "win_prob": int(win_prob),
                    "note": str(clean_note)[:100],
                })
                return
    tracker.append({
        "date": date_str, "symbol": symbol, "source_type": source_type, "side": side,
        "trade_type": trade_type, "entry": round(float(entry), 2), "sl": round(float(sl), 2),
        "t1": round(float(t1), 2), "win_prob": int(win_prob), "note": str(clean_note)[:100],
        "status": "OPEN", "exit_pct": 0.0, "max_gain_pct": 0.0, "last_cmp": round(float(entry), 2),
    })
    db["picks_tracker"] = tracker[-400:]


def send_telegram_text(text):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        print("ERROR: TELEGRAM_BOT_TOKEN or TELEGRAM_CHAT_ID missing!")
        return False
    text = sanitize_bc(text)
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    chunks, cur = [], ""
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
            data={"chat_id": TELEGRAM_CHAT_ID, "text": chunk, "parse_mode": "HTML", "disable_web_page_preview": True},
            timeout=25,
        )
        if resp.status_code != 200:
            resp2 = requests.post(url, data={"chat_id": TELEGRAM_CHAT_ID, "text": re.sub(r"<[^>]+>", "", chunk)}, timeout=25)
            if resp2.status_code != 200:
                ok = False
    return ok


def send_chart_and_report(image_path, short_caption, full_report):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return False
    if image_path and os.path.exists(image_path):
        url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendPhoto"
        cap = sanitize_bc(short_caption)[:950]
        with open(image_path, "rb") as img:
            resp = requests.post(url, data={"chat_id": TELEGRAM_CHAT_ID, "caption": cap, "parse_mode": "HTML"}, files={"photo": img}, timeout=30)
        if resp.status_code != 200:
            with open(image_path, "rb") as img:
                requests.post(url, data={"chat_id": TELEGRAM_CHAT_ID, "caption": re.sub(r"<[^>]+>", "", cap)}, files={"photo": img}, timeout=30)
    if full_report:
        send_telegram_text(full_report)
    return True


# ================== F&O OPTION CHAIN OI ENGINE ==================
def _classify_oi_buildup(oi, chg_oi, vol, side):
    prev_oi = max(oi - chg_oi, 1.0)
    pct = (chg_oi / prev_oi) * 100.0
    if pct >= 20.0 or (chg_oi > 0 and vol >= oi * 0.55 and pct >= 12.0):
        return f"🔥 Aggressive {side} Buildup", round(pct, 1)
    if 5.0 <= pct < 20.0:
        return f"🕵️‍♂️ Silent {side} Buildup", round(pct, 1)
    if pct <= -10.0:
        return (f"⚡ {side} Unwinding (Short Covering)" if side == "CE" else f"⚠️ {side} Unwinding"), round(pct, 1)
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
                        near_exp = sorted(grp["XpryDt"].unique())[0]
                        sub = grp[grp["XpryDt"] == near_exp]
                        ce_rows, pe_rows = sub[sub["OptnTp"] == "CE"], sub[sub["OptnTp"] == "PE"]
                        tot_ce, tot_pe = float(ce_rows["OpnIntrst"].sum()), float(pe_rows["OpnIntrst"].sum())
                        if tot_ce <= 0 and tot_pe <= 0:
                            continue
                        pcr = round(tot_pe / tot_ce, 2) if tot_ce > 0 else 1.0
                        spot = float(sub["UndrlygPric"].iloc[0]) if "UndrlygPric" in sub.columns else 0.0

                        def pack_strikes(rdf):
                            return [
                                {"k": round(float(rw["StrkPric"]), 2), "oi": int(rw["OpnIntrst"]), "choi": int(rw["ChngInOpnIntrst"]), "v": int(rw["TtlTradgVol"])}
                                for _, rw in rdf.iterrows() if float(rw["OpnIntrst"]) > 0 or float(rw["ChngInOpnIntrst"]) != 0
                            ]

                        fo_map[sym] = {"exp": near_exp, "spot": round(spot, 2), "pcr": pcr, "ce": pack_strikes(ce_rows), "pe": pack_strikes(pe_rows)}
                    if fo_map:
                        print(f"F&O Option Chain loaded ({dt_obj.strftime('%Y-%m-%d')}): {len(fo_map)} stocks")
                        return fo_map
        except Exception as e:
            print(f"F&O OI warning ({yyyymmdd}): {e}")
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

    def pick_best(rows, side):
        if not rows:
            return None
        near = [r for r in rows if ref_p * 0.85 <= r["k"] <= ref_p * 1.15]
        pref = ([r for r in near if r["k"] <= ref_p * 1.03] if side == "PE" else [r for r in near if r["k"] >= ref_p * 0.97]) or near or rows
        wall = max(pref, key=lambda x: x["oi"])
        pos_adds = [r for r in pref if r["choi"] > 0]
        top_add = max(pos_adds, key=lambda x: x["choi"]) if pos_adds else wall
        chosen = top_add if (top_add["oi"] >= wall["oi"] * 0.40 and top_add["choi"] > 0) else wall
        label, pct_chg = _classify_oi_buildup(chosen["oi"], chosen["choi"], chosen["v"], side)
        k_str = f"₹{int(chosen['k'])}" if chosen["k"] == int(chosen["k"]) else f"₹{chosen['k']}"
        return {"strike": chosen["k"], "strike_str": k_str, "oi": chosen["oi"], "chg_oi": chosen["choi"], "pct_chg": pct_chg, "buildup_type": label}

    pcr = float(rec.get("pcr", 1.0))
    return {
        "fo_date": fo_cache.get("date", ""),
        "expiry": rec.get("exp", ""),
        "pcr": pcr,
        "pcr_mood": "Bullish" if pcr >= 1.1 else ("Bearish" if pcr <= 0.75 else "Neutral"),
        "pe_support": pick_best(rec.get("pe", []), "PE"),
        "ce_resistance": pick_best(rec.get("ce", []), "CE"),
    }


def format_fo_oi_line(fo_oi):
    if not fo_oi:
        return ""
    lines = [f"⛓️ <b>F&amp;O Option Chain OI ({esc(fo_oi['expiry'])} | PCR: {fo_oi['pcr']} — {esc(fo_oi['pcr_mood'])}):</b>"]
    if fo_oi.get("pe_support"):
        pe = fo_oi["pe_support"]
        lines.append(f"   • <b>PE Support:</b> {esc(pe['strike_str'])} PE ({fmt_oi_num(pe['chg_oi'])} OI / {pe['pct_chg']:+.0f}% | <b>{esc(pe['buildup_type'])}</b>)")
    if fo_oi.get("ce_resistance"):
        ce = fo_oi["ce_resistance"]
        lines.append(f"   • <b>CE Resistance:</b> {esc(ce['strike_str'])} CE ({fmt_oi_num(ce['chg_oi'])} OI / {ce['pct_chg']:+.0f}% | <b>{esc(ce['buildup_type'])}</b>)")
    return "\n".join(lines) + "\n"


# ================== PRICE ACTION & TRENDLINE ENGINE ==================
def detect_price_action_patterns(df, plot_window=65, pivot_order=3):
    res = {
        "patterns": [], "major_support": None, "major_resistance": None,
        "sr_breakout": False, "sr_bounce": False, "trendline_bo": False,
        "rising_tl_support": False, "asc_triangle": False, "vcp": False,
        "cup_handle": False, "bull_flag": False, "w_pattern": False,
        "alines": [], "alines_colors": [],
    }
    if df is None or len(df) < 25:
        return res
    work = df.dropna(subset=["Open", "High", "Low", "Close", "Volume"]).iloc[-min(len(df), 90):].copy()
    n = len(work)
    if n < 25:
        return res

    highs, lows = work["High"].values.astype(float), work["Low"].values.astype(float)
    closes, vols = work["Close"].values.astype(float), work["Volume"].values.astype(float)
    dates, cmp, prev_close = work.index, closes[-1], closes[-2]
    min_p, max_p = float(np.min(lows)), float(np.max(highs))
    plot_start_idx = max(0, n - plot_window)

    sh, sl = [], []
    for i in range(pivot_order, n - pivot_order):
        if highs[i] == np.max(highs[i - pivot_order:i + pivot_order + 1]):
            sh.append((i, highs[i]))
        if lows[i] == np.min(lows[i - pivot_order:i + pivot_order + 1]):
            sl.append((i, lows[i]))

    def cluster_levels(pivots):
        clusters = []
        for _, p in pivots:
            for c in clusters:
                if abs(p - c["avg"]) / c["avg"] <= 0.025:
                    c["vals"].append(p)
                    c["avg"] = float(np.mean(c["vals"]))
                    break
            else:
                clusters.append({"vals": [p], "avg": float(p)})
        return sorted(clusters, key=lambda x: len(x["vals"]), reverse=True)

    res_c = [c for c in cluster_levels(sh) if len(c["vals"]) >= 2]
    sup_c = [c for c in cluster_levels(sl) if len(c["vals"]) >= 2]
    above_res = [c["avg"] for c in res_c if c["avg"] >= cmp * 0.99]
    below_res = [c["avg"] for c in res_c if cmp * 0.92 <= c["avg"] < cmp * 0.99]
    below_sup = [c["avg"] for c in sup_c if c["avg"] <= cmp * 1.015]

    if above_res:
        res["major_resistance"] = round(min(above_res), 2)
    if below_sup:
        res["major_support"] = round(max(below_sup), 2)
        if abs(cmp - res["major_support"]) / cmp <= 0.035:
            res["sr_bounce"] = True
            res["patterns"].append(f"Major S/R Bounce (₹{res['major_support']})")
    if below_res:
        res["sr_breakout"] = True
        res["patterns"].append(f"Major S/R Breakout (₹{round(max(below_res), 2)})")

    def add_aline(i1, y1, slope, color):
        s_idx, e_idx = max(i1, plot_start_idx), n - 1
        if s_idx >= e_idx:
            return
        ys, ye = y1 + slope * (s_idx - i1), y1 + slope * (e_idx - i1)
        if np.isfinite(ys) and np.isfinite(ye) and min_p * 0.7 <= ys <= max_p * 1.25 and min_p * 0.7 <= ye <= max_p * 1.25:
            res["alines"].append([(dates[s_idx], float(ys)), (dates[e_idx], float(ye))])
            res["alines_colors"].append(color)

    recent_sh = [p for p in sh if p[0] >= max(0, n - 55)]
    best_desc = None
    for a in range(len(recent_sh)):
        for b in range(a + 1, len(recent_sh)):
            i1, h1 = recent_sh[a]
            i2, h2 = recent_sh[b]
            if i2 - i1 < 4 or h2 >= h1 * 0.992:
                continue
            slope = (h2 - h1) / (i2 - i1)
            if any(highs[k] > (h1 + slope * (k - i1)) * 1.02 for k in range(i1 + 1, i2)):
                continue
            tl_now, tl_prev = h1 + slope * ((n - 1) - i1), h1 + slope * ((n - 2) - i1)
            if tl_now <= 0:
                continue
            if cmp > tl_now and (prev_close <= tl_prev * 1.03 or cmp <= tl_now * 1.08):
                best_desc = (i1, h1, slope, tl_now)
            elif best_desc is None and cmp * 0.96 <= tl_now <= cmp * 1.08:
                best_desc = (i1, h1, slope, tl_now)

    if best_desc:
        add_aline(best_desc[0], best_desc[1], best_desc[2], "#7c3aed")
        if cmp > best_desc[3]:
            res["trendline_bo"] = True
            res["patterns"].append(f"Descending Trendline BO (₹{best_desc[3]:.1f})")
        else:
            res["patterns"].append(f"Near Trendline Resistance (₹{best_desc[3]:.1f})")

    recent_sl = [p for p in sl if p[0] >= max(0, n - 55)]
    best_rise = None
    for a in range(len(recent_sl)):
        for b in range(a + 1, len(recent_sl)):
            i1, l1 = recent_sl[a]
            i2, l2 = recent_sl[b]
            if i2 - i1 < 4 or l2 <= l1 * 1.008:
                continue
            slope = (l2 - l1) / (i2 - i1)
            if any(lows[k] < (l1 + slope * (k - i1)) * 0.98 for k in range(i1 + 1, i2)):
                continue
            rtl_now = l1 + slope * ((n - 1) - i1)
            if rtl_now > 0 and cmp >= rtl_now * 0.99:
                best_rise = (i1, l1, slope, rtl_now)

    if best_rise:
        add_aline(best_rise[0], best_rise[1], best_rise[2], "#0d9488")
        if best_rise[3] * 0.99 <= cmp <= best_rise[3] * 1.06:
            res["rising_tl_support"] = True
            res["patterns"].append(f"Rising Trendline Support (₹{best_rise[3]:.1f})")

    if len(recent_sh) >= 2 and len(recent_sl) >= 2:
        hl2, ll2 = [p[1] for p in recent_sh[-2:]], [p[1] for p in recent_sl[-2:]]
        if abs(hl2[1] - hl2[0]) / max(hl2) <= 0.025 and ll2[1] > ll2[0] * 1.025 and cmp >= max(hl2) * 0.975:
            res["asc_triangle"] = True
            res["patterns"].append(f"Ascending Triangle BO (₹{max(hl2):.1f})")

    if n >= 24:
        d1 = (np.max(highs[-24:-16]) - np.min(lows[-24:-16])) / max(np.max(highs[-24:-16]), 1e-6)
        d2 = (np.max(highs[-16:-8]) - np.min(lows[-16:-8])) / max(np.max(highs[-16:-8]), 1e-6)
        s3_h = np.max(highs[-8:-1])
        d3 = (s3_h - np.min(lows[-8:-1])) / max(s3_h, 1e-6)
        if d1 > d2 > d3 and d3 <= 0.11 and cmp >= s3_h * 0.97:
            res["vcp"] = True
            res["patterns"].append("VCP Tight Squeeze")

    if n >= 22:
        cup_h, cup_l = np.max(highs[-22:-5]), np.min(lows[-22:-5])
        han_h, han_l = np.max(highs[-5:-1]), np.min(lows[-5:-1])
        if 0.06 <= (cup_h - cup_l) / max(cup_h, 1e-6) <= 0.25 and (han_h - han_l) / max(han_h, 1e-6) <= 0.09 and han_l >= cup_h * 0.88 and cmp >= han_h * 0.985:
            res["cup_handle"] = True
            res["patterns"].append("Cup & Handle / Flat Base")

    if n >= 16:
        pole_peak = np.max(highs[-12:-4])
        pull_low = np.min(lows[-5:])
        if (pole_peak - closes[-14]) / max(closes[-14], 1e-6) >= 0.12 and 0.015 <= (pole_peak - pull_low) / max(pole_peak, 1e-6) <= 0.09 and np.mean(vols[-5:-1]) < np.mean(vols[-12:-5]) * 0.9 and cmp >= pull_low * 1.01:
            res["bull_flag"] = True
            res["patterns"].append("Bull Flag Pullback")

    w_len = min(n - 1, 28)
    if w_len >= 18:
        w_l, w_h = lows[-(w_len + 1):-1], highs[-(w_len + 1):-1]
        half = len(w_l) // 2
        i1, i2 = int(np.argmin(w_l[:half])), half + int(np.argmin(w_l[half:]))
        l1, l2 = float(w_l[i1]), float(w_l[i2])
        if i2 > i1 + 2 and min(l1, l2) > 0:
            mid_peak = float(np.max(w_h[i1:i2 + 1]))
            if abs(l1 - l2) / min(l1, l2) <= 0.085 and mid_peak >= max(l1, l2) * 1.07 and cmp >= mid_peak * 0.96:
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
                _BENCHMARK_CACHE = {
                    "label": label,
                    "ret_13w": round(((c_now - c_13w) / c_13w) * 100.0, 2) if c_13w else 0.0,
                    "ret_26w": round(((c_now - c_26w) / c_26w) * 100.0, 2) if c_26w else 0.0,
                }
                return _BENCHMARK_CACHE
        except Exception:
            pass
    _BENCHMARK_CACHE = {"label": "Nifty 500", "ret_13w": 0.0, "ret_26w": 0.0}
    return _BENCHMARK_CACHE


def fetch_fundamentals(symbol, tk_obj=None):
    try:
        info = (tk_obj or yf.Ticker(f"{symbol}.NS")).info or {}
        rev_g = info.get("revenueGrowth")
        eps_g = info.get("earningsGrowth") if info.get("earningsGrowth") is not None else info.get("earningsQuarterlyGrowth")
        roe, pm, t_eps, mcap = info.get("returnOnEquity"), info.get("profitMargins"), info.get("trailingEps"), info.get("marketCap")

        rev_pct = round(float(rev_g) * 100.0, 1) if rev_g is not None else None
        eps_pct = round(float(eps_g) * 100.0, 1) if eps_g is not None else None
        roe_pct = round(float(roe) * 100.0, 1) if roe is not None else None
        pm_pct = round(float(pm) * 100.0, 1) if pm is not None else None
        mcap_cr = round(float(mcap) / 1e7, 1) if mcap else None

        is_loss = (roe_pct is not None and roe_pct <= 0.0) or (pm_pct is not None and pm_pct <= 0.0) or (t_eps is not None and float(t_eps) <= 0.0)
        ok = (not is_loss) and (
            ((rev_pct or -1) >= 8.0 and (eps_pct or -1) >= 5.0)
            or ((eps_pct or -1) >= 12.0 and (rev_pct is None or rev_pct >= 0.0))
            or ((rev_pct or -1) >= 12.0 and (roe_pct or -1) >= 10.0 and (eps_pct is None or eps_pct >= 0.0))
        )
        return {"rev_growth_pct": rev_pct, "eps_growth_pct": eps_pct, "roe_pct": roe_pct, "profit_margin_pct": pm_pct, "mcap_cr": mcap_cr, "is_loss_making": is_loss, "fundamental_ok": ok}
    except Exception:
        return {"rev_growth_pct": None, "eps_growth_pct": None, "roe_pct": None, "profit_margin_pct": None, "mcap_cr": None, "is_loss_making": False, "fundamental_ok": False}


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

    last, prev_bar = df_w.iloc[-1], df_w.iloc[-2]
    cmp, ma30, ma30_prev4, ma10 = float(last["Close"]), float(df_w["SMA30"].iloc[-1]), float(df_w["SMA30"].iloc[-5]), float(df_w["SMA10"].iloc[-1])
    above_30w, rising_30w = cmp > ma30, ma30 > ma30_prev4
    below_30w, falling_30w = cmp < ma30, ma30 < ma30_prev4
    dist_ma30 = ((cmp - ma30) / ma30) * 100.0 if ma30 > 0 else 0.0

    base_slice = df_w.iloc[-22:-2]
    base_high, base_low = float(base_slice["High"].max()), float(base_slice["Low"].min())
    avg_vol_20w = float(df_w["Volume"].iloc[-22:-2].mean())

    last2 = df_w.iloc[-2:]
    green_vols, red_vol_trap, max_red_ratio = [], False, 0.0
    for idx_pos in range(len(last2)):
        bar = last2.iloc[idx_pos]
        bo, bh, bl, bc, bv = float(bar["Open"]), float(bar["High"]), float(bar["Low"]), float(bar["Close"]), float(bar["Volume"])
        c_pos = (bc - bl) / max(bh - bl, 1e-6)
        vr = (bv / avg_vol_20w) if avg_vol_20w > 0 else 1.0
        if bc > bo and c_pos >= 0.45:
            green_vols.append(bv)
        elif bc < bo:
            max_red_ratio = max(max_red_ratio, vr)
            if (vr >= 1.5 and c_pos <= 0.55) or (idx_pos == len(last2) - 1 and vr >= 1.25 and (bo - bc) / max(bo, 1e-6) >= 0.015):
                red_vol_trap = True

    lo, lh, ll, lv = float(last["Open"]), float(last["High"]), float(last["Low"]), float(last["Volume"])
    if cmp > lo and (cmp - ll) / max(lh - ll, 1e-6) >= 0.50 and (lv / avg_vol_20w if avg_vol_20w > 0 else 0) >= 1.5 and cmp >= float(prev_bar["High"]):
        red_vol_trap = False

    green_vol_exp = round(max(green_vols) / avg_vol_20w, 2) if (green_vols and avg_vol_20w > 0) else 0.0
    pa = detect_price_action_patterns(df_w, plot_window=75, pivot_order=3)
    absorption = detect_absorption_effort_result(df_w, base_low, base_high, ema20=ma10, ema50=ma30)
    wyckoff = detect_wyckoff_sos_lps(df_w)

    c_13w = float(df_w["Close"].iloc[-14]) if len(df_w) >= 14 else cmp
    c_26w = float(df_w["Close"].iloc[-27]) if len(df_w) >= 27 else c_13w
    rs_3m = round((((cmp - c_13w) / c_13w) * 100.0 if c_13w > 0 else 0.0) - bench["ret_13w"], 2)
    rs_6m = round((((cmp - c_26w) / c_26w) * 100.0 if c_26w > 0 else 0.0) - bench["ret_26w"], 2)

    wk_sl = round(max(ma30 * 0.97, float(df_w["Low"].iloc[-6:].min()) * 0.985), 2)
    if wyckoff.get("status") in ("WYCKOFF_BU_LPS_CONFIRMED", "WYCKOFF_BU_LPS_WATCH") and wyckoff.get("lps_level"):
        lps_sl = round(wyckoff["lps_level"] * 0.975, 2)
        if cmp * 0.85 <= lps_sl < cmp * 0.97:
            wk_sl = max(wk_sl, lps_sl)
    if wk_sl >= cmp * 0.97:
        wk_sl = round(cmp * 0.92, 2)
    risk = max(cmp - wk_sl, cmp * 0.06)

    wk_short_sl = round(min(ma30 * 1.03, float(df_w["High"].iloc[-6:].max()) * 1.015), 2)
    if wyckoff.get("status") == "WYCKOFF_LPSY" and wyckoff.get("lps_level"):
        lpsy_sl = round(wyckoff["lps_level"] * 1.025, 2)
        if cmp * 1.03 < lpsy_sl <= cmp * 1.15:
            wk_short_sl = min(wk_short_sl, lpsy_sl)
    if wk_short_sl <= cmp * 1.03:
        wk_short_sl = round(cmp * 1.08, 2)
    s_risk = max(wk_short_sl - cmp, cmp * 0.06)

    return {
        "cmp": round(cmp, 2), "ma30_w": round(ma30, 2), "ma10_w": round(ma10, 2),
        "above_30w_ma": above_30w, "rising_30w_ma": rising_30w, "stage2_confirmed": above_30w and rising_30w,
        "below_30w_ma": below_30w, "falling_30w_ma": falling_30w, "stage4_confirmed": below_30w and falling_30w,
        "dist_ma30_pct": round(dist_ma30, 1), "base_high": round(base_high, 2), "base_low": round(base_low, 2),
        "base_breakout": cmp >= base_high * 0.985, "base_breakdown": cmp <= base_low * 1.015,
        "w_pattern": pa["w_pattern"], "pa": pa, "absorption": absorption, "wyckoff": wyckoff,
        "last_candle_green": cmp > lo, "red_vol_trap": red_vol_trap, "red_vol_ratio": round(max_red_ratio, 2),
        "vol_exp_w": green_vol_exp, "avg_wk_turnover_cr": round((avg_vol_20w * cmp) / 1e7, 1),
        "bench_label": bench["label"], "rs_3m_pct": rs_3m, "rs_6m_pct": rs_6m,
        "wk_sl": wk_sl, "wk_t1": round(cmp + 2.0 * risk, 2), "wk_t2": round(cmp + 3.5 * risk, 2),
        "wk_short_sl": wk_short_sl, "wk_short_t1": round(max(cmp - 2.0 * s_risk, cmp * 0.65), 2),
        "wk_short_t2": round(max(cmp - 3.5 * s_risk, cmp * 0.50), 2),
    }


def get_symbol_stage2_and_fundamentals(symbol):
    try:
        tk = yf.Ticker(f"{symbol}.NS")
        df_w = tk.history(period="2y", interval="1wk")
        if isinstance(df_w.columns, pd.MultiIndex):
            df_w.columns = df_w.columns.get_level_values(0)
        st2 = evaluate_weekly_stage2_df(df_w, get_benchmark_weekly())
        if not st2:
            return None
        st2.update(fetch_fundamentals(symbol, tk_obj=tk))
        return st2
    except Exception:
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

    g_parts = []
    if st2.get("rev_growth_pct") is not None:
        g_parts.append(f"Rev {st2['rev_growth_pct']:+.0f}%")
    if st2.get("eps_growth_pct") is not None:
        g_parts.append(f"EPS {st2['eps_growth_pct']:+.0f}%")
    if st2.get("is_loss_making"):
        g_parts.append("⚠️Loss-Making")
    g_txt = f" | {' / '.join(g_parts)}" if g_parts else ""
    trap_txt = " | 🚨Red-Vol" if st2.get("red_vol_trap") else ""
    rs_str = f"{st2.get('rs_3m_pct', 0.0):+.1f}% vs {st2.get('bench_label', 'N500')}"
    return f"📈 <b>Weekly Check:</b> {s_txt} | RS(3M): <b>{rs_str}</b>{g_txt}{trap_txt}\n"


def plot_weekly_chart(symbol, df_w, st, chart_path, subtitle_tag="", side="LONG"):
    plot_df = df_w.dropna(subset=["Open", "High", "Low", "Close", "Volume"]).copy()
    plot_df["SMA30"] = plot_df["Close"].rolling(30).mean()
    plot_df["SMA10"] = plot_df["Close"].rolling(10).mean()
    plot_df = plot_df.iloc[-75:]

    apds = [
        mpf.make_addplot(plot_df["SMA30"], color="#2563eb", width=1.6),
        mpf.make_addplot(plot_df["SMA10"], color="#dc2626" if side == "SHORT" else "#16a34a", width=1.1),
    ]
    if side == "SHORT":
        hlines = dict(hlines=[st["base_low"], st["wk_short_sl"], st["wk_short_t1"]], colors=["#ea580c", "#dc2626", "#7c3aed"], linestyle=["--", ":", "-."], linewidths=[1.1, 1.2, 1.2])
        title = f"{symbol} [WEEKLY STAGE-4 SHORT] | CMP: Rs.{st['cmp']} | 30W-MA: {st['ma30_w']} | RS(3M): {st['rs_3m_pct']:+.1f}%"
    else:
        hlines = dict(hlines=[st["base_high"], st["wk_sl"], st["wk_t1"]], colors=["#ea580c", "#dc2626", "#059669"], linestyle=["--", ":", "-."], linewidths=[1.1, 1.1, 1.1])
        title = f"{symbol} [WEEKLY STAGE-2] | CMP: Rs.{st['cmp']} | 30W-MA: {st['ma30_w']} | RS(3M): {st['rs_3m_pct']:+.1f}%"
    if subtitle_tag:
        title += f" | {subtitle_tag}"

    mc = mpf.make_marketcolors(up="#16a34a", down="#dc2626", inherit=True)
    style = mpf.make_mpf_style(marketcolors=mc, gridstyle=":", facecolor="#ffffff")
    kwargs = dict(type="candle", volume=True, addplot=apds, hlines=hlines, style=style, title=title, figsize=(11, 6.5), savefig=dict(fname=chart_path, dpi=130, bbox_inches="tight"))

    pa = st.get("pa", {})
    if side == "LONG" and pa.get("alines"):
        try:
            mpf.plot(plot_df, alines=dict(alines=pa["alines"], colors=pa["alines_colors"], linewidths=1.7), **kwargs)
            return
        except Exception:
            pass
    mpf.plot(plot_df, **kwargs)


# ================== GLOBAL CUES ==================
def fetch_market_cues():
    tickers = [
        ("Nifty 50", "^NSEI", 1), ("Bank Nifty", "^NSEBANK", 1), ("India VIX", "^INDIAVIX", 2),
        ("Nasdaq", "^IXIC", 1), ("S&P 500", "^GSPC", 1), ("Brent Crude", "BZ=F", 2),
        ("Gold ($)", "GC=F", 1), ("USD/INR", "INR=X", 2),
    ]
    cues, nifty_regime = {}, "NEUTRAL"
    for label, sym, dec in tickers:
        try:
            df = yf.Ticker(sym).history(period="2mo" if sym == "^NSEI" else "7d", interval="1d")
            if df is None or len(df) < 2:
                continue
            if isinstance(df.columns, pd.MultiIndex):
                df.columns = df.columns.get_level_values(0)
            df = df.dropna(subset=["Close"])
            last_c, prev_c = float(df["Close"].iloc[-1]), float(df["Close"].iloc[-2])
            chg = ((last_c - prev_c) / prev_c) * 100.0 if prev_c else 0.0
            cues[label] = {"val": round(last_c, dec), "chg": round(chg, 2)}
            if sym == "^NSEI" and len(df) >= 20:
                ema20 = float(df["Close"].ewm(span=20, adjust=False).mean().iloc[-1])
                if last_c > ema20 and chg >= -0.3:
                    nifty_regime = "BULLISH (Above 20 EMA)"
                elif last_c < ema20 and chg < 0:
                    nifty_regime = "CAUTIOUS / BEARISH (Below 20 EMA)"
                else:
                    nifty_regime = "SIDEWAYS / SELECTIVE"
        except Exception:
            pass

    def fmt(n, p=""):
        d = cues.get(n)
        if not d:
            return "N/A"
        return f"{p}{d['val']:,.2f}" if n in ("India VIX", "Brent Crude", "USD/INR") else f"{p}{d['val']:,.1f}"

    def fc(n):
        return f"({cues[n]['chg']:+.2f}%)" if n in cues else ""

    pts = 1 if cues.get("Nifty 50", {}).get("chg", 0) > 0 else 0
    pts += 1 if cues.get("Nasdaq", {}).get("chg", 0) > 0.2 else (-1 if cues.get("Nasdaq", {}).get("chg", 0) < -0.5 else 0)
    pts += 1 if cues.get("S&P 500", {}).get("chg", 0) > 0.2 else (-1 if cues.get("S&P 500", {}).get("chg", 0) < -0.5 else 0)
    pts -= 1 if cues.get("India VIX", {}).get("val", 15) > 18 else 0
    mood = "🟢 POSITIVE / RISK-ON" if pts >= 2 else ("🔴 CAUTIOUS / VOLATILE" if pts <= -1 else "🟡 NEUTRAL / STOCK-SPECIFIC")

    block = (
        f"🌍 <b>MARKET MOOD &amp; GLOBAL CUES: {mood}</b>\n"
        f"• <b>Nifty 50:</b> {fmt('Nifty 50')} {fc('Nifty 50')} | <i>{nifty_regime}</i>\n"
        f"• <b>Bank Nifty:</b> {fmt('Bank Nifty')} {fc('Bank Nifty')} | <b>India VIX:</b> {fmt('India VIX')} {fc('India VIX')}\n"
        f"• <b>US Close:</b> Nasdaq {fc('Nasdaq')} | S&amp;P 500 {fc('S&P 500')}\n"
        f"• <b>Macro:</b> Brent {fmt('Brent Crude', '$')} {fc('Brent Crude')} | Gold {fmt('Gold ($)', '$')} | USD/INR ₹{fmt('USD/INR')}"
    )
    return block, {"mood": mood, "nifty_regime": nifty_regime, "cues": cues}


# ================== UNIVERSE MAPPER ==================
def get_universe_map(force_refresh=False):
    cached = load_json(UNIVERSE_CACHE, {})
    now = datetime.now(IST)
    if not force_refresh and cached.get("updated_at") and len(cached.get("bse_map", {})) > 100:
        try:
            if (now - datetime.fromisoformat(cached["updated_at"])).days < 7:
                return cached["bse_map"]
        except Exception:
            pass

    n500_by_sym, fno_symbols, angel_bse = {}, set(), {}
    for url, ref in [
        ("https://www.niftyindices.com/IndexConstituent/ind_nifty500list.csv", "https://www.niftyindices.com/"),
        ("https://nsearchives.nseindia.com/content/indices/ind_nifty500list.csv", "https://www.nseindia.com/"),
    ]:
        try:
            r = requests.get(url, headers=dict(WEB_HEADERS, Referer=ref), timeout=20)
            if r.status_code == 200 and "Symbol" in r.text:
                for _, row in pd.read_csv(io.StringIO(r.text)).iterrows():
                    sym = str(row.get("Symbol", "")).strip().upper()
                    if sym:
                        n500_by_sym[sym] = {"symbol": sym, "name": str(row.get("Company Name", sym)).strip()}
                break
        except Exception:
            pass

    try:
        r_ang = requests.get("https://margincalculator.angelbroking.com/OpenAPI_File/files/OpenAPIScripMaster.json", headers=WEB_HEADERS, timeout=40)
        if r_ang.status_code == 200:
            for item in r_ang.json():
                exch = item.get("exch_seg", "")
                if exch == "NFO" and item.get("instrumenttype") == "FUTSTK":
                    sym = str(item.get("name", "")).strip().upper()
                    if sym and sym not in ("NIFTY", "BANKNIFTY", "FINNIFTY", "MIDCPNIFTY", "NIFTYNXT50"):
                        fno_symbols.add(sym)
                elif exch == "BSE":
                    tok = str(item.get("token", "")).strip()
                    clean_sym = re.sub(r"-(EQ|BE|BL|T|Z)$", "", str(item.get("symbol", "")).strip().upper())
                    nm = str(item.get("name", clean_sym)).strip()
                    if tok.isdigit() and clean_sym:
                        angel_bse[clean_sym] = {"code": tok, "name": nm}
                        if nm:
                            angel_bse[nm.upper()] = {"code": tok, "name": nm}
    except Exception:
        pass

    bse_map = {}
    for sym in set(n500_by_sym.keys()) | fno_symbols:
        hit = angel_bse.get(sym)
        bse_map[hit["code"] if hit else f"NSE_{sym}"] = {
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
    by_code, by_sym, by_norm = {}, {}, {}
    for code, meta in universe.items():
        if code.isdigit():
            by_code[code] = meta
        by_sym[meta["symbol"].upper()] = meta
        nn = norm_name(meta.get("name", ""))
        if len(nn) >= 4:
            by_norm[nn] = meta
    return by_code, by_sym, by_norm


# ================== BC DELIVERY ENGINE ==================
def fetch_single_bhavcopy(dt_obj, allowed_syms):
    ddmmyyyy = dt_obj.strftime("%d%m%Y")
    hdrs = dict(WEB_HEADERS, Referer="https://www.nseindia.com/all-reports")
    for url in [
        f"https://nsearchives.nseindia.com/products/content/sec_bhavdata_full_{ddmmyyyy}.csv",
        f"https://archives.nseindia.com/products/content/sec_bhavdata_full_{ddmmyyyy}.csv",
    ]:
        try:
            r = requests.get(url, headers=hdrs, timeout=20)
            if r.status_code == 200 and "DELIV_QTY" in r.text[:400]:
                df = pd.read_csv(io.StringIO(r.text))
                df.columns = [c.strip().upper() for c in df.columns]
                df["SYMBOL"] = df["SYMBOL"].astype(str).str.strip().str.upper()
                df["SERIES"] = df["SERIES"].astype(str).str.strip().str.upper()
                df = df[(df["SERIES"].isin(["EQ", "BE"])) & (df["SYMBOL"].isin(allowed_syms))]
                for col in ["PREV_CLOSE", "OPEN_PRICE", "HIGH_PRICE", "LOW_PRICE", "CLOSE_PRICE", "TTL_TRD_QNTY", "DELIV_QTY", "DELIV_PER"]:
                    if col in df.columns:
                        df[col] = pd.to_numeric(df[col], errors="coerce").fillna(0.0)
                day_data = {
                    row["SYMBOL"]: {
                        "o": round(float(row["OPEN_PRICE"]), 2), "h": round(float(row["HIGH_PRICE"]), 2),
                        "l": round(float(row["LOW_PRICE"]), 2), "c": round(float(row["CLOSE_PRICE"]), 2),
                        "pc": round(float(row["PREV_CLOSE"]), 2), "v": int(row["TTL_TRD_QNTY"]),
                        "dq": int(row["DELIV_QTY"]), "dp": round(float(row["DELIV_PER"]), 2),
                        "dv_cr": round((float(row["DELIV_QTY"]) * float(row["CLOSE_PRICE"])) / 1e7, 2),
                    }
                    for _, row in df.iterrows()
                }
                if day_data:
                    print(f"BC loaded for {dt_obj.strftime('%Y-%m-%d')}: {len(day_data)} stocks")
                    return day_data
        except Exception:
            pass
    return None


def update_bhavcopy_cache(universe, needed_days=6):
    _, by_sym, _ = build_lookup_tables(universe)
    allowed_syms = set(by_sym.keys())
    days_map = load_json(BHAV_CACHE, {"days": {}}).get("days", {})
    now, found = datetime.now(IST), 0

    for back in range(0, 16):
        dt = now - timedelta(days=back)
        if dt.weekday() >= 5:
            continue
        date_key = dt.strftime("%Y-%m-%d")
        if date_key in days_map and len(days_map[date_key]) > 100:
            found += 1
            if found >= needed_days:
                break
            continue
        if back == 0 and (now.hour < 18 or (now.hour == 18 and now.minute < 15)):
            continue
        day_data = fetch_single_bhavcopy(dt, allowed_syms)
        if day_data:
            days_map[date_key] = day_data
            found += 1
            if found >= needed_days:
                break
        time.sleep(0.3)

    trimmed = {k: days_map[k] for k in sorted(days_map.keys(), reverse=True)[:7]}
    if trimmed:
        save_json(BHAV_CACHE, {"updated_at": now.isoformat(), "days": trimmed})
    return trimmed


def get_symbol_delivery_summary(symbol, bhav_days=None):
    if bhav_days is None:
        bhav_days = load_json(BHAV_CACHE, {}).get("days", {})
    if not bhav_days:
        return None
    dates = sorted(bhav_days.keys(), reverse=True)
    today_row = bhav_days[dates[0]].get(symbol.upper())
    if not today_row:
        return None
    hist_dq, hist_dp, streak = [], [], 0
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
    return {
        "bhav_date": dates[0], "deliv_pct": today_row["dp"], "avg_5d_deliv_pct": round(avg_dp, 2),
        "deliv_qty": today_row["dq"], "deliv_qty_ratio": round(today_row["dq"] / avg_dq, 2) if avg_dq > 0 else 1.0,
        "deliv_val_cr": today_row["dv_cr"], "streak_50pct_days": streak,
    }


def scan_silent_accumulation(universe, bhav_days):
    _, by_sym, _ = build_lookup_tables(universe)
    dates = sorted(bhav_days.keys(), reverse=True)
    if len(dates) < 2:
        return [], ""
    latest_dt, latest_map, prior_dates = dates[0], bhav_days[dates[0]], dates[1:6]
    candidates = []
    for sym, row in latest_map.items():
        meta = by_sym.get(sym)
        if not meta or row["pc"] <= 0 or row["c"] < 20:
            continue
        chg_1d = ((row["c"] - row["pc"]) / row["pc"]) * 100.0
        c_pos = ((row["c"] - row["l"]) / (row["h"] - row["l"])) if row["h"] > row["l"] else 0.5
        hist_dq = [bhav_days[p][sym]["dq"] for p in prior_dates if sym in bhav_days[p] and bhav_days[p][sym]["dq"] > 0]
        hist_dp = [bhav_days[p][sym]["dp"] for p in prior_dates if sym in bhav_days[p] and bhav_days[p][sym]["dq"] > 0]
        if len(hist_dq) < 2:
            continue
        avg_dq, avg_dp = float(np.mean(hist_dq)), float(np.mean(hist_dp))
        dq_ratio = row["dq"] / avg_dq if avg_dq > 0 else 0.0
        if not (-1.5 <= chg_1d <= 4.8) or c_pos < 0.45 or row["dv_cr"] < 15.0 or dq_ratio < 1.6:
            continue
        min_dp = 48.0 if meta["is_fno"] else 55.0
        if row["dp"] < min_dp and (row["dp"] - avg_dp) < 12.0:
            continue
        streak = sum(1 for d in dates[:3] if sym in bhav_days[d] and (bhav_days[d][sym]["dp"] >= 50.0 or bhav_days[d][sym]["dq"] >= 1.3 * avg_dq))
        score = min(dq_ratio, 6.0) * 1.8 + row["dp"] / 18.0 + streak * 0.8 + (0.6 if meta["is_fno"] else 0.0)
        candidates.append({
            "symbol": sym, "meta": meta, "bhav_date": latest_dt, "close": row["c"], "chg_1d_pct": round(chg_1d, 2),
            "close_pos_pct": round(c_pos * 100, 1), "deliv_pct": row["dp"], "avg_5d_deliv_pct": round(avg_dp, 2),
            "deliv_qty": row["dq"], "deliv_qty_ratio": round(dq_ratio, 2), "deliv_val_cr": row["dv_cr"],
            "buildup_3d_streak": streak, "acc_score": round(score, 2),
            "est_win_prob": int(max(55, min(85, round(52 + min(dq_ratio, 4.0) * 4.5 + streak * 3.0 + (row["dp"] - 45) * 0.25)))),
        })
    candidates.sort(key=lambda x: x["acc_score"], reverse=True)
    return candidates, latest_dt


def scan_silent_distribution(universe, bhav_days):
    _, by_sym, _ = build_lookup_tables(universe)
    dates = sorted(bhav_days.keys(), reverse=True)
    if len(dates) < 2:
        return [], ""
    latest_dt, latest_map, prior_dates = dates[0], bhav_days[dates[0]], dates[1:6]
    candidates = []
    for sym, row in latest_map.items():
        meta = by_sym.get(sym)
        if not meta or not meta["is_fno"] or row["pc"] <= 0 or row["c"] < 30:
            continue
        chg_1d = ((row["c"] - row["pc"]) / row["pc"]) * 100.0
        c_pos = ((row["c"] - row["l"]) / (row["h"] - row["l"])) if row["h"] > row["l"] else 0.5
        hist_dq = [bhav_days[p][sym]["dq"] for p in prior_dates if sym in bhav_days[p] and bhav_days[p][sym]["dq"] > 0]
        hist_dp = [bhav_days[p][sym]["dp"] for p in prior_dates if sym in bhav_days[p] and bhav_days[p][sym]["dq"] > 0]
        if len(hist_dq) < 2:
            continue
        avg_dq, avg_dp = float(np.mean(hist_dq)), float(np.mean(hist_dp))
        dq_ratio = row["dq"] / avg_dq if avg_dq > 0 else 0.0
        if not (-6.5 <= chg_1d <= -0.8) or row["c"] >= row["o"] or c_pos > 0.45 or row["dv_cr"] < 15.0 or dq_ratio < 1.5:
            continue
        if row["dp"] < 45.0 and (row["dp"] - avg_dp) < 10.0:
            continue
        streak = sum(1 for d in dates[:3] if sym in bhav_days[d] and bhav_days[d][sym]["c"] < bhav_days[d][sym]["pc"] and (bhav_days[d][sym]["dp"] >= 45.0 or bhav_days[d][sym]["dq"] >= 1.25 * avg_dq))
        score = min(dq_ratio, 6.0) * 1.9 + row["dp"] / 18.0 + abs(chg_1d) * 0.5 + streak * 0.8
        candidates.append({
            "symbol": sym, "meta": meta, "bhav_date": latest_dt, "close": row["c"], "chg_1d_pct": round(chg_1d, 2),
            "close_pos_pct": round(c_pos * 100, 1), "deliv_pct": row["dp"], "avg_5d_deliv_pct": round(avg_dp, 2),
            "deliv_qty": row["dq"], "deliv_qty_ratio": round(dq_ratio, 2), "deliv_val_cr": row["dv_cr"],
            "dist_3d_streak": streak, "dist_score": round(score, 2),
            "est_win_prob": int(max(55, min(84, round(52 + min(dq_ratio, 4.0) * 4.2 + streak * 2.8 + (row["dp"] - 42) * 0.25)))),
        })
    candidates.sort(key=lambda x: x["dist_score"], reverse=True)
    return candidates, latest_dt


# ================== FILINGS FETCHER ==================
def fetch_all_announcements(universe, from_date_str, to_date_str, max_pages=3):
    by_code, by_sym, by_norm = build_lookup_tables(universe)
    filings, seen_local, stats = [], set(), {"nse_rss": 0, "bse_rss": 0}

    def match_meta(title):
        m = re.search(r"\((\d{6})\)", title)
        if m and m.group(1) in by_code:
            return by_code[m.group(1)]
        clean = re.sub(r"\(\d+\)", "", title).strip()
        return by_norm.get(norm_name(clean)) or by_sym.get(clean.upper())

    for src, url, ref in [
        ("NSE", "https://nsearchives.nseindia.com/content/RSS/Online_announcements.xml", "https://www.nseindia.com/"),
        ("BSE", "https://www.bseindia.com/data/xml/announcements.xml", "https://www.bseindia.com/"),
    ]:
        try:
            r = requests.get(url, headers=dict(WEB_HEADERS, Referer=ref), timeout=20)
            if r.status_code == 200 and "<item>" in r.text:
                items = ET.fromstring(r.content).findall(".//item")
                stats["nse_rss" if src == "NSE" else "bse_rss"] = len(items)
                for it in items:
                    title, desc, link, pub = [(it.findtext(k) or "").strip() for k in ("title", "description", "link", "pubDate")]
                    meta = match_meta(title)
                    if not meta:
                        continue
                    fid = f"{src}_" + hashlib.md5(f"{meta['symbol']}|{desc}|{link}".encode()).hexdigest()[:14]
                    if fid not in seen_local:
                        seen_local.add(fid)
                        filings.append({"id": fid, "source": src, "meta": meta, "headline": desc or title, "category": "", "time": pub, "pdf_url": link})
        except Exception as e:
            print(f"{src} RSS warning: {e}")
    print(f"Feed stats: NSE={stats['nse_rss']} | BSE={stats['bse_rss']} | Matched={len(filings)}")
    return filings, stats


def extract_pdf_text(pdf_url, max_pages=6):
    if not pdf_url:
        return "", ""
    urls = [pdf_url] + ([pdf_url.replace("AttachLive/", "AttachHis/")] if "AttachLive/" in pdf_url else [])
    for u in urls:
        try:
            r = requests.get(u, headers=BSE_HEADERS if "bseindia.com" in u else dict(WEB_HEADERS, Referer="https://www.nseindia.com/"), timeout=20)
            if r.status_code == 200 and r.content[:4] == b"%PDF":
                return "\n".join([(p.extract_text() or "") for p in PdfReader(io.BytesIO(r.content)).pages[:max_pages]]).strip()[:12000], u
        except Exception:
            continue
    return "", pdf_url


def is_relevant_headline(headline, category=""):
    t = f"{headline} {category}".lower()
    return (not any(nk in t for nk in NOISE_KEYWORDS)) and any(ck in t for ck in CATALYST_KEYWORDS)


# ================== TECHNICALS & DAILY CHART ENGINE ==================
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

    pc = df_d["Close"].shift(1)
    tr = pd.concat([df_d["High"] - df_d["Low"], (df_d["High"] - pc).abs(), (df_d["Low"] - pc).abs()], axis=1).max(axis=1)
    df_d["ATR14"] = tr.rolling(14).mean()

    last, prev = df_d.iloc[-1], df_d.iloc[-2]
    cmp, ema20, ema50 = float(last["Close"]), float(last["EMA20"]), float(last["EMA50"])
    atr14 = float(last["ATR14"]) if not np.isnan(last["ATR14"]) else cmp * 0.025
    res_20, sup_20 = float(df_d["High"].iloc[-21:-1].max()), float(df_d["Low"].iloc[-21:-1].min())
    res_60 = float(df_d["High"].iloc[-61:-1].max()) if len(df_d) >= 62 else res_20
    sup_60 = float(df_d["Low"].iloc[-61:-1].min()) if len(df_d) >= 62 else sup_20

    runup_5d = ((cmp - float(df_d["Close"].iloc[-6])) / float(df_d["Close"].iloc[-6])) * 100.0
    gap_up = ((float(last["Open"]) - float(prev["Close"])) / float(prev["Close"])) * 100.0
    avg_vol = float(df_d["Volume"].iloc[-21:-1].mean())
    vol_ratio = float(last["Volume"]) / avg_vol if avg_vol > 0 else 1.0

    last_green = cmp > float(last["Open"])
    c_pos = (cmp - float(last["Low"])) / max(float(last["High"]) - float(last["Low"]), 1e-6)
    red_vol_trap = (not last_green) and vol_ratio >= 1.8 and c_pos <= 0.40

    pa = detect_price_action_patterns(df_d, plot_window=65, pivot_order=4)
    absorption = detect_absorption_effort_result(df_d, sup_20, res_20, ema20=ema20, ema50=ema50)
    wyckoff = detect_wyckoff_sos_lps(df_d)

    mcap_cr = None
    try:
        raw_mc = getattr(tk.fast_info, "market_cap", None) or (tk.info or {}).get("marketCap")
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
                df_t = df_15[df_15.index.date == df_15.index[-1].date()]
                if len(df_t) > 0 and df_t["Volume"].sum() > 0:
                    vwap_15m = round(float((((df_t["High"] + df_t["Low"] + df_t["Close"]) / 3.0) * df_t["Volume"]).sum() / df_t["Volume"].sum()), 2)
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

    base_sl = round(max(sup_20 * 0.99, cmp - 1.5 * atr14), 2)
    if wyckoff.get("status") in ("WYCKOFF_BU_LPS_CONFIRMED", "WYCKOFF_BU_LPS_WATCH") and wyckoff.get("lps_level"):
        lps_sl = round(wyckoff["lps_level"] * 0.985, 2)
        if cmp * 0.90 <= lps_sl < cmp * 0.985:
            base_sl = max(base_sl, lps_sl)
    risk = max(cmp - base_sl, atr14)
    base_t1, base_t2 = round(cmp + 1.8 * risk, 2), round(max(res_60, cmp + 3.0 * risk), 2)

    short_sl = round(min(res_20 * 1.01, cmp + 1.5 * atr14), 2)
    if wyckoff.get("status") == "WYCKOFF_LPSY" and wyckoff.get("lps_level"):
        lpsy_sl = round(wyckoff["lps_level"] * 1.015, 2)
        if cmp * 1.015 < lpsy_sl <= cmp * 1.10:
            short_sl = min(short_sl, lpsy_sl)
    if short_sl <= cmp * 1.01:
        short_sl = round(cmp + 1.5 * atr14, 2)
    s_risk = max(short_sl - cmp, atr14)
    short_t1, short_t2 = round(max(cmp - 1.8 * s_risk, cmp * 0.72), 2), round(max(min(sup_60, cmp - 3.0 * s_risk), cmp * 0.55), 2)

    if chart_path:
        plot_df = df_d.iloc[-65:].copy()
        apds = [mpf.make_addplot(plot_df["EMA20"], color="#2563eb", width=1.2), mpf.make_addplot(plot_df["EMA50"], color="#ea580c", width=1.2)]
        if side == "SHORT":
            hlines = dict(hlines=[res_20, sup_20, short_sl, short_t1], colors=["#dc2626", "#16a34a", "#7f1d1d", "#7c3aed"], linestyle=["--", "--", ":", "-."], linewidths=[1.0, 1.0, 1.2, 1.2])
            s_lbl = " [SHORT]"
        else:
            hlines = dict(hlines=[res_20, sup_20, base_sl, base_t1], colors=["#dc2626", "#16a34a", "#7f1d1d", "#059669"], linestyle=["--", "--", ":", "-."], linewidths=[1.0, 1.0, 1.1, 1.1])
            s_lbl = ""

        mc = mpf.make_marketcolors(up="#16a34a", down="#dc2626", inherit=True)
        style = mpf.make_mpf_style(marketcolors=mc, gridstyle=":", facecolor="#ffffff")
        title = f"{symbol}{s_lbl} | CMP: Rs.{cmp:.2f} | 5D: {runup_5d:+.1f}% | Vol: {vol_ratio:.1f}x"
        if subtitle_tag:
            title += f" | {subtitle_tag}"
        kwargs = dict(type="candle", volume=True, addplot=apds, hlines=hlines, style=style, title=title, figsize=(11, 6.5), savefig=dict(fname=chart_path, dpi=130, bbox_inches="tight"))
        if pa.get("alines") and side == "LONG":
            try:
                mpf.plot(plot_df, alines=dict(alines=pa["alines"], colors=pa["alines_colors"], linewidths=1.6), **kwargs)
            except Exception:
                mpf.plot(plot_df, **kwargs)
        else:
            mpf.plot(plot_df, **kwargs)

    return {
        "symbol": symbol, "cmp": round(cmp, 2), "mcap_cr": mcap_cr, "ema20": round(ema20, 2), "ema50": round(ema50, 2),
        "atr14": round(atr14, 2), "vwap_15m": vwap_15m, "res_20": round(res_20, 2), "sup_20": round(sup_20, 2),
        "res_60": round(res_60, 2), "sup_60": round(sup_60, 2), "runup_5d_pct": round(runup_5d, 2),
        "gap_up_pct": round(gap_up, 2), "vol_ratio": round(vol_ratio, 2), "last_candle_green": last_green,
        "red_vol_trap": red_vol_trap, "avg_turnover_cr": round((avg_vol * cmp) / 1e7, 2), "structure": structure,
        "pa": pa, "absorption": absorption, "wyckoff": wyckoff, "base_sl": base_sl, "base_t1": base_t1, "base_t2": base_t2,
        "short_sl": short_sl, "short_t1": short_t1, "short_t2": short_t2,
    }


# ================== GEMINI AI ANALYZER ==================
def call_gemini(prompt, expect_json=True):
    global LAST_GEMINI_ERROR
    LAST_GEMINI_ERROR = ""
    if not GEMINI_API_KEY:
        LAST_GEMINI_ERROR = "GEMINI_API_KEY missing"
        return None
    headers = {"Content-Type": "application/json", "x-goog-api-key": GEMINI_API_KEY}
    payload = {"contents": [{"parts": [{"text": prompt}]}]}
    if expect_json:
        payload["generationConfig"] = {"responseMimeType": "application/json"}
    for m in GEMINI_MODELS:
        try:
            r = requests.post(f"https://generativelanguage.googleapis.com/v1beta/models/{m}:generateContent", headers=headers, json=payload, timeout=45)
            if r.status_code == 200:
                txt = r.json()["candidates"][0]["content"]["parts"][0]["text"].strip()
                if expect_json:
                    return json.loads(re.sub(r"^```json\s*|\s*```$", "", txt, flags=re.IGNORECASE).strip())
                return txt
            LAST_GEMINI_ERROR = f"{m} HTTP {r.status_code}: {r.text[:120]}"
        except Exception as e:
            LAST_GEMINI_ERROR = f"{m} err: {str(e)[:100]}"
    if LAST_GEMINI_ERROR:
        print(f"Gemini error: {LAST_GEMINI_ERROR}")
    return None


def slim_for_ai(d):
    if not d:
        return {}
    out = {k: v for k, v in d.items() if k != "pa"}
    out["patterns_detected"] = d.get("pa", {}).get("patterns", [])
    return out


def analyze_filing_with_ai(meta, headline, pdf_text, tech, deliv, base_prob, stage2=None, fo_oi=None, is_weekend_deep=False):
    ctx = "Weekend High-Impact Catalyst for Monday Open" if is_weekend_deep else "Live/After-Market Filing Alert"
    st2_json = json.dumps(slim_for_ai(stage2)) if stage2 else "N/A"
    dlv_json = json.dumps(deliv) if deliv else "N/A"
    oi_json = json.dumps(fo_oi) if fo_oi else "Non-F&O / N/A"
    pdf_part = pdf_text[:8500] if pdf_text else "Headline only."
    prompt = f"""
You are a senior Indian Equity Momentum, Wyckoff (SOS/JAC & BU/LPS), Volume Absorption, Options OI & Price Action Analyst ({ctx}).
STOCK: {meta['symbol']} ({meta['name']}) | F&O: {meta['is_fno']} | Nifty500: {meta['is_n500']}
HEADLINE: {headline}
DAILY TECHNICALS, ABSORPTION & WYCKOFF: {json.dumps(slim_for_ai(tech))}
WEEKLY STAGE-2/4 & WYCKOFF: {st2_json}
BC DELIVERY: {dlv_json}
F&O OPTION CHAIN OI: {oi_json}
QUANT BASELINE WIN PROB: {base_prob}%
PDF EXCERPT: {pdf_part}

RULES:
1. REJECT ("pass_alert": false) routine compliance, tiny subsidiary incorporation, or non-binding MoU.
2. PASS ("pass_alert": true) genuine POSITIVE catalysts (Firm Order, USFDA, Production, Capex/M&A, Strong Results, Promoter Buy, Upgrade) OR genuine NEGATIVE catalysts (Major Penalty/Raid, OAI Warning, Cancellation, Resignation, Downgrade, Loss Shock).
3. If POSITIVE: Buy plan (SL below entry; if Wyckoff BU/LPS detected, place tight SL below LPS/Creek). If NEGATIVE: Short/Sell plan (SL above entry near short_sl/CE wall/LPSY, Targets below near short_t1/PE support; trade_type = "SHORT / PE" for F&O or "INTRADAY SHORT" for Non-F&O).
4. Factor Buying/Selling Absorption, Wyckoff SOS/JAC/BU/LPS & F&O OI into Notes.
5. Never write the word "Bhavcopy" — always use "BC" or "Delivery". Warnings: ONLY real red flags (or []).

Return ONLY valid JSON:
{{"pass_alert":true,"sentiment":"STRONG POSITIVE|POSITIVE|NEGATIVE|STRONG NEGATIVE|NEUTRAL","score":8,"win_probability":75,"category":"Order Win / Results / Regulatory","firm_order_or_mou":"Firm Order / Negative Event / N/A","order_impact":"Impact summary","trade_type":"INTRADAY|SWING|POSITIONAL|SHORT / PE|INTRADAY SHORT|AVOID","entry_zone":"Rs range & trigger","stop_loss":"Rs level & reason","target_1":"Rs level","target_2":"Rs level","risk_reward":"1:2.4","warnings":[],"summary_tanglish":["Bullet 1 on catalyst","Bullet 2 on Wyckoff SOS/LPS, Absorption, F&O OI & BC","Bullet 3 on exact execution"]}}
"""
    return call_gemini(prompt, expect_json=True)


def analyze_accumulation_with_ai(cand, tech, base_prob, stage2=None, fo_oi=None):
    st2_json = json.dumps(slim_for_ai(stage2)) if stage2 else "N/A"
    oi_json = json.dumps(fo_oi) if fo_oi else "Non-F&O / N/A"
    prompt = f"""
You are a senior Institutional Order-Flow, Wyckoff (SOS/JAC & BU/LPS), Buying Absorption & Options OI Strategist (NSE Nifty 500 & F&O).
STOCK: {cand['symbol']} ({cand['meta']['name']}) | F&O: {cand['meta']['is_fno']}
BC DELIVERY ({cand['bhav_date']}): Deliv {cand['deliv_pct']}% (5D avg {cand['avg_5d_deliv_pct']}%), Qty {cand['deliv_qty_ratio']}x, Val Rs.{cand['deliv_val_cr']}Cr, 1D {cand['chg_1d_pct']:+.2f}%, Streak {cand['buildup_3d_streak']}/3d.
DAILY TECHNICALS, ABSORPTION & WYCKOFF: {json.dumps(slim_for_ai(tech))}
WEEKLY STAGE-2 & WYCKOFF: {st2_json}
F&O OPTION CHAIN OI: {oi_json}
QUANT BASELINE WIN PROB: {base_prob}%

Confirm genuine SILENT ACCUMULATION / BUYING ABSORPTION / WYCKOFF BU-LPS (if BU/LPS detected, highlight tight SL below Creek/LPS). Reject Selling Absorption traps or poor R:R. Never write "Bhavcopy" — use "BC".
Return ONLY valid JSON:
{{"pass_alert":true,"conviction":"HIGH|MEDIUM|LOW","score":8,"win_probability":75,"accumulation_type":"Wyckoff BU/LPS Retest / Buying Absorption / Base Accumulation","trade_type":"SWING|POSITIONAL|AVOID","entry_zone":"Rs range & trigger","stop_loss":"Rs level & reason","target_1":"Rs level","target_2":"Rs level","risk_reward":"1:2.5","warnings":[],"summary_tanglish":["Bullet 1 on BC delivery & Absorption","Bullet 2 on Wyckoff Phase / Price Action / F&O OI","Bullet 3 on Entry/SL discipline"]}}
"""
    return call_gemini(prompt, expect_json=True)


def analyze_distribution_with_ai(cand, tech, base_prob, stage4=None, fo_oi=None):
    st4_json = json.dumps(slim_for_ai(stage4)) if stage4 else "N/A"
    oi_json = json.dumps(fo_oi) if fo_oi else "N/A"
    prompt = f"""
You are a senior Institutional Short-Selling, Wyckoff SOW/LPSY, Selling Absorption & F&O OI Strategist.
STOCK: {cand['symbol']} ({cand['meta']['name']}) | F&O: True
BC DISTRIBUTION ({cand['bhav_date']}): Deliv {cand['deliv_pct']}% (5D avg {cand['avg_5d_deliv_pct']}%), Qty {cand['deliv_qty_ratio']}x, Val Rs.{cand['deliv_val_cr']}Cr, 1D {cand['chg_1d_pct']:+.2f}%, Weak ClosePos {cand['close_pos_pct']}%.
DAILY TECHNICALS, ABSORPTION & WYCKOFF (short_sl ABOVE entry, short_t1/t2 BELOW): {json.dumps(slim_for_ai(tech))}
WEEKLY TREND & WYCKOFF: {st4_json}
F&O OPTION CHAIN OI: {oi_json}
QUANT BASELINE SHORT PROB: {base_prob}%

Confirm genuine INSTITUTIONAL DISTRIBUTION / SELLING ABSORPTION / WYCKOFF LPSY short setup. SL MUST be ABOVE entry, Targets BELOW entry. Reject if strong Buying Absorption or BU/LPS at support. Never write "Bhavcopy" — use "BC".
Return ONLY valid JSON:
{{"pass_alert":true,"conviction":"HIGH|MEDIUM|LOW","score":8,"win_probability":74,"distribution_type":"Wyckoff LPSY / Selling Absorption Breakdown / Supply Dump","trade_type":"SWING SHORT / PE|POSITIONAL SHORT|AVOID","entry_zone":"Rs short entry & trigger","stop_loss":"Rs SL ABOVE entry & reason","target_1":"Rs BELOW entry","target_2":"Rs BELOW entry","risk_reward":"1:2.2","warnings":[],"summary_tanglish":["Bullet 1 on BC selling & Selling Absorption","Bullet 2 on Breakdown / Wyckoff LPSY + F&O CE/PE OI","Bullet 3 on F&O Short / PE execution & SL"]}}
"""
    return call_gemini(prompt, expect_json=True)


def analyze_stage2_with_ai(meta, st2, deliv, base_prob, fo_oi=None):
    dlv_json = json.dumps(deliv) if deliv else "N/A"
    oi_json = json.dumps(fo_oi) if fo_oi else "Non-F&O / N/A"
    prompt = f"""
You are a master Stan Weinstein Stage-2, Wyckoff (SOS/JAC & BU/LPS), Absorption & Price Action Positional Strategist.
STOCK: {meta['symbol']} ({meta['name']}) | F&O: {meta['is_fno']}
WEEKLY STAGE-2, PATTERNS, ABSORPTION & WYCKOFF: {json.dumps(slim_for_ai(st2))}
BC DELIVERY: {dlv_json}
F&O OPTION CHAIN OI: {oi_json}
QUANT BASELINE WIN PROB: {base_prob}%

Verify Stage-2 positional setup. Factor Wyckoff SOS/JAC & BU/LPS retest, Absorption, Green Volume, RS, Fundamentals & F&O OI. Never write "Bhavcopy" — use "BC".
Return ONLY valid JSON:
{{"pass_alert":true,"conviction":"HIGH|MEDIUM|LOW","score":8,"win_probability":78,"pattern_type":"Stage-2 + Wyckoff BU/LPS / Trendline BO","entry_zone":"Rs range & trigger","stop_loss":"Rs weekly closing SL & reason","target_1":"Rs level","target_2":"Rs level","risk_reward":"1:2.8","warnings":[],"summary_tanglish":["Bullet 1 on 30W-MA, Wyckoff SOS/LPS & Price Action","Bullet 2 on Green Vol, RS, F&O OI & Growth","Bullet 3 on Positional holding & Weekly SL"]}}
"""
    return call_gemini(prompt, expect_json=True)


def analyze_stage4_with_ai(meta, st4, deliv, base_prob, fo_oi=None):
    dlv_json = json.dumps(deliv) if deliv else "N/A"
    oi_json = json.dumps(fo_oi) if fo_oi else "N/A"
    prompt = f"""
You are a master Stan Weinstein Stage-4 Breakdown, Wyckoff SOW/LPSY, Selling Absorption & F&O Positional Short Strategist.
STOCK: {meta['symbol']} ({meta['name']}) | F&O: True
WEEKLY STAGE-4, ABSORPTION & WYCKOFF (wk_short_sl ABOVE entry, wk_short_t1/t2 BELOW): {json.dumps(slim_for_ai(st4))}
BC DELIVERY: {dlv_json}
F&O OPTION CHAIN OI: {oi_json}
QUANT BASELINE SHORT PROB: {base_prob}%

Verify Stage-4 F&O Positional Short. SL MUST be ABOVE entry, Targets BELOW entry. Never write "Bhavcopy" — use "BC".
Return ONLY valid JSON:
{{"pass_alert":true,"conviction":"HIGH|MEDIUM|LOW","score":8,"win_probability":76,"pattern_type":"Stage-4 Breakdown / Wyckoff LPSY","entry_zone":"Rs short entry & trigger","stop_loss":"Rs weekly closing SL ABOVE entry","target_1":"Rs BELOW entry","target_2":"Rs BELOW entry","risk_reward":"1:2.4","warnings":[],"summary_tanglish":["Bullet 1 on Falling 30W-MA & Breakdown","Bullet 2 on Red Vol, Wyckoff LPSY, Weak RS & F&O CE Wall","Bullet 3 on F&O Futures / PE shorting & Weekly SL"]}}
"""
    return call_gemini(prompt, expect_json=True)


# ================== MODE 0: SELF-TEST ==================
def run_test_mode():
    now = datetime.now(IST)
    universe = get_universe_map(force_refresh=False)
    fno_cnt = sum(1 for v in universe.values() if v.get("is_fno"))
    cues_block, _ = fetch_market_cues()
    filings, stats = fetch_all_announcements(universe, (now - timedelta(days=2)).strftime("%Y%m%d"), now.strftime("%Y%m%d"), 1)
    bhav_days = update_bhavcopy_cache(universe, 6)
    latest_bhav = sorted(bhav_days.keys(), reverse=True)[0] if bhav_days else "None"
    fo_cache = update_fo_oi_cache()
    fo_cnt, fo_dt = len(fo_cache.get("stocks", {})), fo_cache.get("date", "None")

    ai_ping = call_gemini("Reply in 1 short Tanglish line: Full Dual-Side + Wyckoff SOS/LPS + Absorption + F&O OI Bot ready!", expect_json=False)
    ai_status = ai_ping if ai_ping else f"FAILED ({LAST_GEMINI_ERROR})"

    chart_file = "/tmp/test_chart.png"
    tech = analyze_technicals_and_plot("RELIANCE", chart_path=chart_file)
    st2 = get_symbol_stage2_and_fundamentals("RELIANCE")
    rel_deliv = get_symbol_delivery_summary("RELIANCE", bhav_days)
    rel_oi = get_symbol_fo_oi_summary("RELIANCE", tech["cmp"] if tech else 0, fo_cache)
    base_prob = compute_base_win_prob(tech, rel_deliv, 7.5, stage2=st2)

    all_ok = len(universe) > 100 and bool(ai_ping) and bool(tech) and len(bhav_days) >= 2 and fo_cnt > 50
    hdr = "✅ <b>Nse500_live_news_bot — ALL SYSTEMS PASS (WYCKOFF + DUAL-SIDE)</b>" if all_ok else "⚠️ <b>Nse500_live_news_bot — CHECK STATUS</b>"
    ab_line = format_absorption_line(tech.get("absorption") if tech else None, rel_deliv) or "⚖️ <b>Effort vs Result:</b> Neutral (No extreme absorption today)\n"
    wy_line = format_wyckoff_line(tech.get("wyckoff") if tech else None) or "🏛️ <b>Wyckoff Phase:</b> Neutral (No active SOS/LPS today)\n"
    rel_cmp = tech["cmp"] if tech else "Err"

    report = (
        f"{hdr}\n\n{cues_block}\n\n"
        f"• <b>Time (IST):</b> {now.strftime('%d %b %Y, %I:%M %p')}\n"
        f"• <b>Nifty 500 + F&amp;O Mapped:</b> {len(universe)} stocks (F&amp;O: {fno_cnt})\n"
        f"• <b>News Feeds:</b> NSE RSS: {stats['nse_rss']} | BSE RSS: {stats['bse_rss']} (Matched: {len(filings)})\n"
        f"• <b>BC Cache:</b> {len(bhav_days)} trading days (Latest: {latest_bhav})\n"
        f"• <b>F&amp;O Option Chain Cache:</b> {fo_cnt} stocks (Latest: {fo_dt})\n"
        f"• <b>Gemini AI:</b> {esc(ai_status)}\n"
        f"{wy_line}"
        f"{ab_line}"
        f"{format_patterns_line(tech.get('pa') if tech else None)}"
        f"{format_fo_oi_line(rel_oi)}"
        f"{format_stage2_booster_line(st2)}"
        f"• <b>RELIANCE Sample:</b> CMP ₹{rel_cmp} | Win Prob: <b>{base_prob}%</b>"
    )
    send_chart_and_report(chart_file, f"📊 RELIANCE Test Chart | {now.strftime('%d %b %Y')}", report)


# ================== MODE 1: LIVE & AFTER-MARKET NEWS ==================
def run_live_mode():
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    today_str = now.strftime("%Y%m%d")
    prev_str = (now - timedelta(days=1)).strftime("%Y%m%d")
    is_wknd_win = (now.weekday() == 4 and now.hour >= 15) or now.weekday() in (5, 6)

    universe = get_universe_map()
    if not universe:
        print("Live abort: universe empty")
        return
    bhav_days = load_json(BHAV_CACHE, {}).get("days", {})
    fo_cache = load_json(FO_OI_CACHE, {})
    db = load_json(DB_FILE, default_db())
    sent_set, sent_sym_days = set(db.get("sent_ids", [])), set(db.get("sent_sym_days", []))
    daily_log, wk_buf = db.get("daily_log", []), db.get("weekend_buffer", [])
    wk_buf_ids = {x.get("id") for x in wk_buf}

    filings, _ = fetch_all_announcements(universe, prev_str, today_str, 3)
    alerts_sent, checked_new, live_pos_syms, live_neg_syms = 0, 0, [], []

    for f in filings:
        fid, meta, headline = f["id"], f["meta"], f["headline"]
        if is_wknd_win and is_relevant_headline(headline, f["category"]) and fid not in wk_buf_ids:
            wk_buf.append({
                "id": fid, "date": today_key, "symbol": meta["symbol"], "name": meta["name"],
                "is_fno": meta["is_fno"], "is_n500": meta["is_n500"],
                "tag": "F&O" if meta["is_fno"] else "Nifty 500", "source": f["source"],
                "time": f["time"], "headline": headline[:240], "pdf_url": f["pdf_url"],
            })
            wk_buf_ids.add(fid)

        sym_day = f"{today_key}:{meta['symbol']}"
        if fid in sent_set or sym_day in sent_sym_days:
            continue
        if not is_relevant_headline(headline, f["category"]):
            sent_set.add(fid)
            continue

        checked_new += 1
        print(f"Analyzing [{meta['symbol']}] ({f['source']}): {headline[:75]}")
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

        sent_str = str(ai.get("sentiment", "")).upper()
        is_neg = "NEGATIVE" in sent_str
        if is_neg:
            analyze_technicals_and_plot(meta["symbol"], chart_path=chart_file, subtitle_tag=deliv_tag, side="SHORT")
            s_base = compute_short_win_prob(tech, deliv, ai.get("score", 7.0), is_super_short=is_super, stage4=st2, fo_oi=fo_oi)
            action_txt, win_prob, gate_warns = determine_short_action_verdict(tech=tech, stage4=st2, win_prob=parse_win_prob(ai.get("win_probability"), s_base), is_fno=meta["is_fno"])
            icon, plan_hdr = "🔴", "FULL SHORT / SELL PLAN"
            super_badge = " 🔥 <b>SUPER SHORT (Neg News + BC)</b>" if (is_super and meta["is_fno"]) else ""
        else:
            raw_p = parse_win_prob(ai.get("win_probability"), compute_base_win_prob(tech, deliv, ai.get("score", 7.0), is_super, st2))
            action_txt, win_prob, gate_warns = determine_action_verdict(tech=tech, stage2=st2, win_prob=raw_p)
            icon, plan_hdr = "🟢", "FULL TRADE PLAN"
            super_badge = " 🔥 <b>SUPER PICK (News + BC)</b>" if is_super else ""

        tag = "F&O + Nifty 500" if meta["is_fno"] else "Nifty 500"
        mcap_v = tech.get("mcap_cr") or (st2.get("mcap_cr") if st2 else None)
        mcap_txt = f"₹{mcap_v:,.0f} Cr" if mcap_v else "N/A"
        deliv_line = ""
        if deliv:
            deliv_line = f"📦 <b>BC Delivery ({deliv['bhav_date']}):</b> {deliv['deliv_pct']}% (<b>{deliv['deliv_qty_ratio']}x</b> 5D avg | ₹{deliv['deliv_val_cr']} Cr)\n"
        wy_line = format_wyckoff_line(tech.get("wyckoff"))
        ab_line = format_absorption_line(tech.get("absorption"), deliv)
        pa_line = format_patterns_line(tech.get("pa")) if not is_neg else ""
        warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + gate_warns))
        warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ No major red flags"
        vwap_txt = tech["vwap_15m"] if tech.get("vwap_15m") else "N/A"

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
            f"{deliv_line}{wy_line}{ab_line}{format_fo_oi_line(fo_oi)}{pa_line}{format_stage2_booster_line(st2)}"
            f"📊 <b>Chart:</b> {esc(tech['structure'])} | 5D: {tech['runup_5d_pct']:+.1f}% | Vol: {tech['vol_ratio']}x | VWAP(15m): ₹{vwap_txt}\n\n"
            f"🎯 <b>Trade Type:</b> <b>{esc(ai.get('trade_type'))}</b> | 🎲 <b>Winning Probability: {win_prob}%</b>\n"
            f"• <b>Entry Zone:</b> {esc(ai.get('entry_zone'))}\n"
            f"• <b>Stop-Loss:</b> {esc(ai.get('stop_loss'))}\n"
            f"• <b>Targets:</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n"
            f"• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
            f"🧠 <b>AI Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
            f"<b>Risk Checks:</b>\n{warn_txt}\n"
            f'📄 <a href="{pdf_url}">Original Exchange Filing PDF</a>'
        )
        send_chart_and_report(chart_file, short_cap, full_report)
        sent_sym_days.add(sym_day)

        if "POSITIVE" in sent_str and "AVOID" not in action_txt and str(ai.get("trade_type", "")) != "AVOID":
            live_pos_syms.append(meta["symbol"])
            en = extract_price_near(ai.get("entry_zone"), tech["cmp"], tech["cmp"])
            sl = extract_price_near(ai.get("stop_loss"), tech["cmp"], tech["base_sl"])
            t1 = extract_price_near(ai.get("target_1"), tech["cmp"], tech["base_t1"])
            record_pick(db, today_key, meta["symbol"], "LIVE_NEWS", ai.get("trade_type", "SWING"), en, sl if sl < en else tech["base_sl"], t1 if t1 > en else tech["base_t1"], win_prob, ai.get("category", ""), side="LONG")
        elif is_neg and meta["is_fno"] and str(ai.get("trade_type", "")) != "AVOID":
            live_neg_syms.append(meta["symbol"])
            en = extract_price_near(ai.get("entry_zone"), tech["cmp"], tech["cmp"])
            sl = extract_price_near(ai.get("stop_loss"), tech["cmp"], tech["short_sl"])
            t1 = extract_price_near(ai.get("target_1"), tech["cmp"], tech["short_t1"])
            record_pick(db, today_key, meta["symbol"], "LIVE_NEWS_SHORT", "SHORT / PE", en, sl if sl > en else tech["short_sl"], t1 if t1 < en else tech["short_t1"], win_prob, ai.get("category", "Neg News"), side="SHORT")

        daily_log.append({"date": today_key, "time": f["time"], "symbol": meta["symbol"], "is_fno": meta["is_fno"], "sentiment": ai.get("sentiment"), "score": ai.get("score"), "win_prob": win_prob, "action": action_txt, "category": ai.get("category"), "trade_type": ai.get("trade_type"), "entry": ai.get("entry_zone"), "sl": ai.get("stop_loss"), "t1": ai.get("target_1"), "headline": headline[:140]})
        alerts_sent += 1
        time.sleep(2)
        if alerts_sent >= 5:
            break

    if live_pos_syms:
        save_scan_leaderboard(db, "LIVE_NEWS", today_key, live_pos_syms + db.get("recent_scans", {}).get("LIVE_NEWS", {}).get("symbols", []))
    if live_neg_syms:
        save_scan_leaderboard(db, "LIVE_NEWS_SHORT", today_key, live_neg_syms + db.get("recent_scans", {}).get("LIVE_NEWS_SHORT", {}).get("symbols", []))

    cutoff_4d = (now - timedelta(days=4)).strftime("%Y-%m-%d")
    db["weekend_buffer"] = [x for x in wk_buf if x.get("date", "") >= cutoff_4d][-120:]
    db["sent_ids"] = list(sent_set)[-1500:]
    db["sent_sym_days"] = list(sent_sym_days)[-300:]
    db["daily_log"] = daily_log[-60:]
    save_json(DB_FILE, db)
    print(f"Live run summary | New relevant checked: {checked_new} | Alerts sent: {alerts_sent}")


# ================== MONDAY WEEKLY MASTER BUY & SHORT LIST ==================
def run_monday_master_buy_list(cues_block, cues_data):
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    cutoff_4d = (now - timedelta(days=4)).strftime("%Y-%m-%d")
    universe = get_universe_map()
    _, by_sym, _ = build_lookup_tables(universe)
    bhav_days = load_json(BHAV_CACHE, {}).get("days", {})
    fo_cache = update_fo_oi_cache()
    db = load_json(DB_FILE, default_db())

    eng_short = {"STAGE2_WEEKLY": "STAGE-2", "ACCUMULATION": "BC", "WEEKEND_DIGEST": "NEWS-WKND", "LIVE_NEWS": "LIVE-NEWS"}
    agg = {}
    for p in db.get("picks_tracker", []):
        st = p.get("source_type", "")
        if st not in eng_short or p.get("date", "") < cutoff_4d or p.get("status") == "LOSS":
            continue
        sym = p["symbol"].upper()
        item = agg.setdefault(sym, {"symbol": sym, "engines": set(), "best_prob": 0, "entry": p["entry"], "sl": p["sl"], "t1": p["t1"], "trade_type": p.get("trade_type", "SWING"), "priority_src": 0})
        item["engines"].add(eng_short[st])
        item["best_prob"] = max(item["best_prob"], int(p.get("win_prob", 65)))
        prio = {"STAGE2_WEEKLY": 4, "ACCUMULATION": 3, "WEEKEND_DIGEST": 2, "LIVE_NEWS": 1}.get(st, 0)
        if prio >= item["priority_src"]:
            item.update({"priority_src": prio, "entry": p["entry"], "sl": p["sl"], "t1": p["t1"], "trade_type": p.get("trade_type", "SWING")})

    overlaps = {}
    for k, info in db.get("recent_scans", {}).items():
        if k in eng_short and info.get("date", "") >= cutoff_4d:
            for sym in info.get("symbols", []):
                sym = sym.upper()
                overlaps.setdefault(sym, set()).add(eng_short[k])
                if sym in agg:
                    agg[sym]["engines"].add(eng_short[k])

    for sym, es in overlaps.items():
        if len(es) >= 2 and sym not in agg and sym in by_sym:
            tq = analyze_technicals_and_plot(sym, chart_path=None)
            if tq and tq["cmp"] >= tq["ema50"] and not tq.get("red_vol_trap"):
                bp = compute_base_win_prob(tq, get_symbol_delivery_summary(sym, bhav_days), 7.6, is_super_pick=True)
                agg[sym] = {"symbol": sym, "engines": set(es), "best_prob": bp, "entry": tq["cmp"], "sl": tq["base_sl"], "t1": tq["base_t1"], "trade_type": "SWING / POSITIONAL", "priority_src": 3}

    ranked = []
    for sym, item in agg.items():
        n_eng = len(item["engines"])
        fp = int(min(92, item["best_prob"] + (10 if n_eng >= 3 else (6 if n_eng == 2 else 0))))
        if n_eng == 1 and fp < 68:
            continue
        item.update({"n_eng": n_eng, "final_prob": fp, "is_fno": bool(by_sym.get(sym, {}).get("is_fno"))})
        ranked.append(item)
    ranked.sort(key=lambda x: (1 if x["n_eng"] >= 2 else 0, x["n_eng"], x["final_prob"]), reverse=True)
    final_picks = ranked[:6]
    buy_syms = {x["symbol"] for x in final_picks}

    short_map = {"STAGE4_WEEKLY": "STAGE-4", "DISTRIBUTION": "BC-DIST", "WEEKEND_SHORT": "WKND-NEG", "LIVE_NEWS_SHORT": "NEWS-NEG"}
    agg_s = {}
    for p in db.get("picks_tracker", []):
        st = p.get("source_type", "")
        if st not in short_map or p.get("date", "") < cutoff_4d or p.get("status") == "LOSS":
            continue
        sym = p["symbol"].upper()
        if sym in buy_syms or not by_sym.get(sym, {}).get("is_fno"):
            continue
        item = agg_s.setdefault(sym, {"symbol": sym, "engines": set(), "best_prob": 0, "entry": p["entry"], "sl": p["sl"], "t1": p["t1"], "trade_type": p.get("trade_type", "SHORT / PE"), "priority_src": 0})
        item["engines"].add(short_map[st])
        item["best_prob"] = max(item["best_prob"], int(p.get("win_prob", 65)))
        prio = {"STAGE4_WEEKLY": 4, "DISTRIBUTION": 3, "WEEKEND_SHORT": 2, "LIVE_NEWS_SHORT": 1}.get(st, 0)
        if prio >= item["priority_src"]:
            item.update({"priority_src": prio, "entry": p["entry"], "sl": p["sl"], "t1": p["t1"], "trade_type": p.get("trade_type", "SHORT / PE")})

    s_over = {}
    for k, info in db.get("recent_scans", {}).items():
        if k in short_map and info.get("date", "") >= cutoff_4d:
            for sym in info.get("symbols", []):
                sym = sym.upper()
                if sym not in buy_syms and by_sym.get(sym, {}).get("is_fno"):
                    s_over.setdefault(sym, set()).add(short_map[k])
                    if sym in agg_s:
                        agg_s[sym]["engines"].add(short_map[k])

    for sym, es in s_over.items():
        if len(es) >= 2 and sym not in agg_s:
            tq = analyze_technicals_and_plot(sym, chart_path=None)
            if tq and tq["cmp"] <= tq["ema50"]:
                bp = compute_short_win_prob(tq, get_symbol_delivery_summary(sym, bhav_days), 7.6, is_super_short=True, fo_oi=get_symbol_fo_oi_summary(sym, tq["cmp"], fo_cache))
                agg_s[sym] = {"symbol": sym, "engines": set(es), "best_prob": bp, "entry": tq["cmp"], "sl": tq["short_sl"], "t1": tq["short_t1"], "trade_type": "SHORT / PE", "priority_src": 3}

    ranked_s = []
    for sym, item in agg_s.items():
        n_eng = len(item["engines"])
        fp = int(min(90, item["best_prob"] + (8 if n_eng >= 2 else 0)))
        if n_eng == 1 and fp < 70:
            continue
        item.update({"n_eng": n_eng, "final_prob": fp})
        ranked_s.append(item)
    ranked_s.sort(key=lambda x: (1 if x["n_eng"] >= 2 else 0, x["n_eng"], x["final_prob"]), reverse=True)
    final_shorts = ranked_s[:3]

    if not final_picks and not final_shorts:
        send_telegram_text(f"🎯 <b>MONDAY WEEKLY MASTER BUY &amp; SHORT LIST ({now.strftime('%d %b %Y')})</b>\n\n{cues_block}\n\nLast 4 days-la qualified picks ethuvum illa. Live alerts watch pannunga.")
        return

    def compact_oi(sym, entry_p, is_fno):
        if not is_fno:
            return ""
        oi = get_symbol_fo_oi_summary(sym, entry_p, fo_cache)
        if not oi:
            return ""
        parts = [f"PCR {oi['pcr']}"]
        if oi.get("pe_support"):
            pe = oi["pe_support"]
            pe_tag = " ".join(pe["buildup_type"].split()[:2])
            parts.append(f"PE {pe['strike_str']} ({pe_tag})")
        if oi.get("ce_resistance"):
            ce = oi["ce_resistance"]
            ce_tag = " ".join(ce["buildup_type"].split()[:2])
            parts.append(f"CE {ce['strike_str']} ({ce_tag})")
        return "\n   ⛓️ " + " | ".join(parts)

    hdr = f"🎯 <b>MONDAY WEEKLY MASTER BUY &amp; SHORT LIST ({now.strftime('%d %b %Y')})</b>" if final_shorts else f"🎯 <b>MONDAY WEEKLY MASTER BUY LIST ({now.strftime('%d %b %Y')})</b>"
    lines = [hdr, "<i>BC + Stage-2/4 Weekly + Weekend News merge panni indha vaarathukkaana Top Actionable Calls:</i>\n", cues_block]

    super_picks = [x for x in final_picks if x["n_eng"] >= 2]
    top_singles = [x for x in final_picks if x["n_eng"] == 1]

    if super_picks:
        lines.append("\n────────────\n🔥 <b>SUPER CONFLUENCE BUYS (2+ Engines Matched — Highest Prob):</b>")
        for idx, sp in enumerate(super_picks, 1):
            rr = round((sp["t1"] - sp["entry"]) / max(sp["entry"] - sp["sl"], 0.01), 1)
            seg_tag = "F&amp;O" if sp["is_fno"] else "N500"
            eng_s = esc(" + ".join(sorted(sp["engines"])))
            oi_s = compact_oi(sp["symbol"], sp["entry"], sp["is_fno"])
            lines.append(f"\n{idx}. <b>{esc(sp['symbol'])}</b> [{seg_tag}] — <b>{esc(sp['trade_type'])}</b> | 🎲 <b>{sp['final_prob']}%</b>\n   🔗 Matched: <b>{eng_s}</b>\n   🎯 Buy: <b>₹{sp['entry']}</b> | SL: <b>₹{sp['sl']}</b> | T1: <b>₹{sp['t1']}</b> (R:R 1:{rr}){oi_s}")

    if top_singles:
        lines.append("\n────────────\n✅ <b>TOP HIGH-PROBABILITY BUYS (This Week):</b>")
        for idx, tp in enumerate(top_singles, len(super_picks) + 1):
            rr = round((tp["t1"] - tp["entry"]) / max(tp["entry"] - tp["sl"], 0.01), 1)
            seg_tag = "F&amp;O" if tp["is_fno"] else "N500"
            eng_s = esc(" + ".join(sorted(tp["engines"])))
            oi_s = compact_oi(tp["symbol"], tp["entry"], tp["is_fno"])
            lines.append(f"\n{idx}. <b>{esc(tp['symbol'])}</b> [{seg_tag}] — <b>{esc(tp['trade_type'])}</b> | 🎲 <b>{tp['final_prob']}%</b>\n   📌 Source: {eng_s}\n   🎯 Buy: <b>₹{tp['entry']}</b> | SL: <b>₹{tp['sl']}</b> | T1: <b>₹{tp['t1']}</b> (R:R 1:{rr}){oi_s}")

    if final_shorts:
        lines.append("\n────────────\n🔻 <b>TOP F&amp;O SHORT PICKS (SELL / PE Watchlist):</b>")
        for idx, sh in enumerate(final_shorts, 1):
            rr = round((sh["entry"] - sh["t1"]) / max(sh["sl"] - sh["entry"], 0.01), 1)
            src_lbl = "🔗 Matched" if sh["n_eng"] >= 2 else "📌 Source"
            eng_s = esc(" + ".join(sorted(sh["engines"])))
            oi_s = compact_oi(sh["symbol"], sh["entry"], True)
            lines.append(f"\n{idx}. <b>{esc(sh['symbol'])}</b> [F&amp;O] — <b>{esc(sh['trade_type'])}</b> | 🎲 <b>{sh['final_prob']}%</b>\n   {src_lbl}: <b>{eng_s}</b>\n   🎯 Sell: <b>₹{sh['entry']}</b> | SL: <b>₹{sh['sl']}</b> | T1: <b>₹{sh['t1']}</b> (R:R 1:{rr}){oi_s}")

    if "CAUTIOUS" in cues_data.get("mood", ""):
        exec_tip = "⚠️ Global cues cautious-aa irukkurathala 9:15 AM-la chase pannaatheenga — first 15-min candle / dip-la support hold aana Buy, resistance reject aana F&O Short edunga."
    else:
        exec_tip = "📌 First 15-min Opening Range / VWAP hold confirm aanathum entry edunga; Gap-up/down >4% aana retest-kku wait pannunga."
    lines.append(f"\n────────────\n<b>9:15 AM Execution Rule:</b>\n{exec_tip}")

    for fp in final_picks:
        record_pick(db, today_key, fp["symbol"], "MONDAY_MASTER", fp["trade_type"], fp["entry"], fp["sl"], fp["t1"], fp["final_prob"], "+".join(sorted(fp["engines"])), side="LONG")
    for sh in final_shorts:
        record_pick(db, today_key, sh["symbol"], "MONDAY_MASTER_SHORT", sh["trade_type"], sh["entry"], sh["sl"], sh["t1"], sh["final_prob"], "+".join(sorted(sh["engines"])), side="SHORT")
    save_json(DB_FILE, db)
    send_telegram_text("\n".join(lines))


# ================== MODE 2: PRE-MARKET (8:30 AM) ==================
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
        send_telegram_text(f"🌅 <b>PRE-MARKET BRIEF ({now.strftime('%d %b %Y')})</b>\n\n{cues_block}\n\nHigh-impact corporate filings ethuvum trigger aagala. Monday Master List &amp; BC watchlist follow pannunga.")
        return

    prompt = (
        f"Indian Market Pre-Open Strategist ({now.strftime('%d %b %Y')}). "
        f"Mood: {cues_data['mood']} | Nifty: {cues_data['nifty_regime']}. "
        "Crisp Tanglish+English morning brief from these verified alerts "
        "(Top Buy Picks, F&O Short/Negative Watchlist, 9:15 AM rule). "
        "Never write 'Bhavcopy' — use 'BC'. Under 350 words:\n" + json.dumps(items, indent=2)
    )
    report = call_gemini(prompt, expect_json=False)
    if report:
        send_telegram_text(f"🌅 <b>DAILY PRE-MARKET AI BRIEF ({now.strftime('%d %b %Y')})</b>\n\n{cues_block}\n\n────────────\n{md_to_tg_html(report)}")


# ================== MODE 3: SUNDAY WEEKEND GAMEPLAN ==================
def run_weekend_mode():
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    fri_str = (now - timedelta(days=2)).strftime("%Y%m%d")
    sun_str = now.strftime("%Y%m%d")
    cutoff_3d = (now - timedelta(days=3)).strftime("%Y-%m-%d")

    universe = get_universe_map()
    _, by_sym, _ = build_lookup_tables(universe)
    bhav_days = update_bhavcopy_cache(universe, 6)
    fo_cache = update_fo_oi_cache()
    acc_syms = {c["symbol"] for c in scan_silent_accumulation(universe, bhav_days)[0]}
    cues_block, cues_data = fetch_market_cues()
    db = load_json(DB_FILE, default_db())

    fresh_filings, _ = fetch_all_announcements(universe, fri_str, sun_str, 6)
    merged, filing_by_sym = {}, {}
    for f in fresh_filings:
        if is_relevant_headline(f["headline"], f["category"]):
            rec = {"id": f["id"], "symbol": f["meta"]["symbol"], "tag": "F&O" if f["meta"]["is_fno"] else "Nifty 500", "source": f["source"], "time": f["time"], "headline": f["headline"][:220], "pdf_url": f["pdf_url"]}
            merged[f["id"]] = rec
            filing_by_sym.setdefault(f["meta"]["symbol"], rec)
    for b in db.get("weekend_buffer", []):
        if b.get("date", "") >= cutoff_3d and b.get("id") not in merged:
            rec = {"id": b["id"], "symbol": b["symbol"], "tag": b.get("tag", "Nifty 500"), "source": b.get("source", "NSE"), "time": b.get("time", ""), "headline": b.get("headline", "")[:220], "pdf_url": b.get("pdf_url", "")}
            merged[b["id"]] = rec
            filing_by_sym.setdefault(b["symbol"], rec)
    for d in db.get("daily_log", []):
        if d.get("date", "") >= cutoff_3d and d.get("symbol") and d["symbol"] not in filing_by_sym:
            rec = {"id": f"LOG_{d['symbol']}_{d['date']}", "symbol": d["symbol"], "tag": "F&O" if d.get("is_fno") else "Nifty 500", "source": "LOG", "time": d.get("time", ""), "headline": d.get("headline", "")[:220], "pdf_url": ""}
            merged[rec["id"]] = rec
            filing_by_sym[d["symbol"]] = rec

    hits = list(merged.values())
    if not hits:
        send_telegram_text(f"📅 <b>SUNDAY WEEKEND GAMEPLAN ({fri_str} → {sun_str})</b>\n\n{cues_block}\n\nIndha weekend high-impact filings ethuvum varala.")
        return

    for w in hits:
        dlv = get_symbol_delivery_summary(w["symbol"], bhav_days)
        if dlv:
            w.update({"fri_deliv_pct": dlv["deliv_pct"], "fri_deliv_ratio": dlv["deliv_qty_ratio"], "in_silent_acc": w["symbol"] in acc_syms})

    prompt = f"""
Senior Swing Strategist preparing Sunday Night Gameplan ({fri_str} to {sun_str}). Mood: {cues_data['mood']} | Nifty: {cues_data['nifty_regime']}.
Filings: {json.dumps(hits[:45], indent=2)}
Return ONLY valid JSON:
{{"all_positive":[{{"symbol":"EXACT_SYM","tag":"F&O or Nifty 500","catalyst":"summary","impact":"1 line","trade_type":"INTRADAY|SWING|POSITIONAL","ai_win_prob":75}}],"negative_catalysts":[{{"symbol":"EXACT_SYM","tag":"F&O or Nifty 500","reason":"1 line negative","ai_win_prob":70}}],"monday_strategy_tanglish":["Bullet 1","Bullet 2","Bullet 3"]}}
Rank up to 10 strongest positive & up to 6 material negative catalysts. Never write "Bhavcopy" — use "BC".
"""
    res = call_gemini(prompt, expect_json=True)
    if not res:
        return

    ranked_pos, seen = [], set()
    for item in res.get("all_positive", [])[:10]:
        sym = str(item.get("symbol", "")).strip().upper()
        if not sym or sym in seen or sym not in by_sym:
            continue
        seen.add(sym)
        dlv, st2 = get_symbol_delivery_summary(sym, bhav_days), get_symbol_stage2_and_fundamentals(sym)
        is_sup = (sym in acc_syms) or bool(dlv and dlv.get("deliv_qty_ratio", 0) >= 1.5 and dlv.get("deliv_pct", 0) >= 50.0)
        tq = analyze_technicals_and_plot(sym, chart_path=None)
        wp = int(round((compute_base_win_prob(tq, dlv, 7.5, is_sup, st2) + parse_win_prob(item.get("ai_win_prob"), 70)) / 2.0)) if tq else parse_win_prob(item.get("ai_win_prob"), 65)
        ranked_pos.append({"symbol": sym, "meta": by_sym[sym], "item": item, "deliv": dlv, "stage2": st2, "is_super": is_sup, "tech_quick": tq, "win_prob": wp, "filing": filing_by_sym.get(sym, {})})

    ranked_pos.sort(key=lambda x: (1 if x["is_super"] else 0, x["win_prob"]), reverse=True)
    save_scan_leaderboard(db, "WEEKEND_DIGEST", today_key, [x["symbol"] for x in ranked_pos])

    neg_fno, neg_disp = [], []
    for nc in res.get("negative_catalysts", [])[:6]:
        sym = str(nc.get("symbol", "")).strip().upper()
        if sym in by_sym:
            meta = by_sym[sym]
            reason = str(nc.get("reason", ""))
            seg_tag = "F&O" if meta["is_fno"] else "Nifty 500"
            neg_disp.append(f"• <b>{esc(sym)}</b> [{seg_tag}]: {esc(reason)}")
            if meta["is_fno"]:
                tq = analyze_technicals_and_plot(sym, chart_path=None)
                if tq:
                    sp = compute_short_win_prob(tq, get_symbol_delivery_summary(sym, bhav_days), 7.4, fo_oi=get_symbol_fo_oi_summary(sym, tq["cmp"], fo_cache))
                    neg_fno.append(sym)
                    record_pick(db, today_key, sym, "WEEKEND_SHORT", "SHORT / PE", tq["cmp"], tq["short_sl"], tq["short_t1"], int(round((sp + parse_win_prob(nc.get("ai_win_prob"), sp)) / 2.0)), reason[:60], side="SHORT")
    if neg_fno:
        save_scan_leaderboard(db, "WEEKEND_SHORT", today_key, neg_fno)

    lines = [f"📅 <b>SUNDAY WEEKEND COMPLETE GAMEPLAN ({fri_str} → {sun_str})</b>\n", cues_block, "\n────────────", f"<b>1. All Valid Positive Catalysts ({len(ranked_pos)} Stocks) 🚀</b>"]
    for idx, rp in enumerate(ranked_pos, 1):
        tq, dlv, st2 = rp["tech_quick"], rp["deliv"], rp["stage2"]
        cmp_s = f"CMP ₹{tq['cmp']} | {esc(tq['structure'])}" if tq else "Check 9:15 AM open"
        dlv_s = f" | 📦 {dlv['deliv_pct']}% ({dlv['deliv_qty_ratio']}x)" if dlv else ""
        st2_t = " | ✅Stage-2" if (st2 and st2["stage2_confirmed"]) else ""
        wy_st = tq.get("wyckoff", {}).get("status", "NONE") if tq else "NONE"
        wy_t = " | 🎯LPS" if wy_st == "WYCKOFF_BU_LPS_CONFIRMED" else (" | 🚀SOS" if wy_st == "WYCKOFF_SOS_JAC" else "")
        seg_tag = "F&O" if rp["meta"]["is_fno"] else "Nifty 500"
        sup_b = " 🔥<b>SUPER PICK</b>" if rp["is_super"] else ""
        lines.append(f"\n{idx}. <b>{esc(rp['symbol'])}</b> [{seg_tag}] — <b>{esc(rp['item'].get('trade_type', 'SWING'))}</b> | 🎲 <b>{rp['win_prob']}%</b>{sup_b}{st2_t}{wy_t}\n   • {esc(rp['item'].get('catalyst'))}\n   📊 {cmp_s}{dlv_s}")
    if neg_disp:
        lines.extend(["\n────────────\n<b>2. Negative / Short Watchlist Filings 🔴</b>"] + neg_disp)
    if res.get("monday_strategy_tanglish"):
        lines.extend(["\n────────────\n<b>3. Monday 9:15 AM Strategy 🎯</b>"] + [f"• {esc(s)}" for s in res["monday_strategy_tanglish"]])
    lines.append("\n👇 <i>Keela Top 5 Monday picks-kku Chart + Wyckoff SOS/LPS + Absorption + F&amp;O OI + Exact Entry / SL / T1 / T2 varuthu...</i>")
    send_telegram_text("\n".join(lines))
    time.sleep(1.5)

    for idx_d, rp in enumerate(ranked_pos[:5], 1):
        sym, meta, dlv, st2, filing, is_sup = rp["symbol"], rp["meta"], rp["deliv"], rp["stage2"], rp["filing"], rp["is_super"]
        chart_file = f"/tmp/wk_{sym}.png"
        sub_tag = f"Deliv: {dlv['deliv_pct']}% ({dlv['deliv_qty_ratio']}x)" if dlv else ""
        tech = analyze_technicals_and_plot(sym, chart_path=chart_file, subtitle_tag=sub_tag)
        if not tech:
            continue
        fo_oi = get_symbol_fo_oi_summary(sym, tech["cmp"], fo_cache) if meta["is_fno"] else None
        pdf_text, v_pdf = extract_pdf_text(filing.get("pdf_url", ""))
        ai = analyze_filing_with_ai(meta, filing.get("headline") or rp["item"].get("catalyst", ""), pdf_text, tech, dlv, compute_base_win_prob(tech, dlv, 7.6, is_sup, st2), stage2=st2, fo_oi=fo_oi, is_weekend_deep=True)
        ai = ai or {}
        raw_p = parse_win_prob(ai.get("win_probability"), rp["win_prob"])
        action_txt, wp, g_warns = determine_action_verdict(tech=tech, stage2=st2, win_prob=raw_p)
        ttype = ai.get("trade_type", rp["item"].get("trade_type", "SWING"))
        ez = ai.get("entry_zone", f"₹{tech['cmp']} (First 15m sustain)")
        sl_s = ai.get("stop_loss", f"₹{tech['base_sl']} (Base SL)")
        t1_s, t2_s = ai.get("target_1", f"₹{tech['base_t1']}"), ai.get("target_2", f"₹{tech['base_t2']}")
        warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + g_warns))
        warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean Monday setup"
        mcap_v = tech.get("mcap_cr") or (st2.get("mcap_cr") if st2 else None)
        mcap_txt = f"₹{mcap_v:,.0f} Cr" if mcap_v else "N/A"
        seg_tag = "F&O + Nifty 500" if meta["is_fno"] else "Nifty 500"
        sup_b = " 🔥<b>SUPER PICK (News + BC)</b>" if is_sup else ""
        dlv_line = ""
        if dlv:
            dlv_line = f"📦 <b>Friday BC ({dlv['bhav_date']}):</b> {dlv['deliv_pct']}% (<b>{dlv['deliv_qty_ratio']}x</b> | ₹{dlv['deliv_val_cr']} Cr)\n"
        pdf_line = f'\n📄 <a href="{v_pdf}">Original Exchange Filing PDF</a>' if v_pdf else ""

        short_cap = (
            f"🚀 <b>MONDAY PICK #{idx_d}: {esc(sym)}</b> ({seg_tag}){sup_b}\n"
            f"<b>ACTION: {esc(action_txt)}</b>\n"
            f"<b>{esc(ttype)}</b> | 🎲 Win Prob: <b>{wp}%</b> | CMP: ₹{tech['cmp']} | Mcap: {mcap_txt}"
        )
        full_rep = (
            f"📅 <b>{esc(sym)} — MONDAY FULL TRADE PLAN</b> ({esc(ai.get('category', 'Catalyst'))})\n"
            f"🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
            f"<b>Catalyst/Impact:</b> {esc(ai.get('order_impact', rp['item'].get('impact', 'N/A')))} ({esc(ai.get('firm_order_or_mou', 'N/A'))})\n"
            f"{dlv_line}{format_wyckoff_line(tech.get('wyckoff'))}{format_absorption_line(tech.get('absorption'), dlv)}{format_fo_oi_line(fo_oi)}{format_patterns_line(tech.get('pa'))}{format_stage2_booster_line(st2)}"
            f"📊 <b>Stats:</b> 5D: {tech['runup_5d_pct']:+.1f}% | Vol: {tech['vol_ratio']}x | EMA20: ₹{tech['ema20']} | EMA50: ₹{tech['ema50']}\n\n"
            f"🎯 <b>Trade Type:</b> <b>{esc(ttype)}</b> | 🎲 <b>Winning Probability: {wp}%</b>\n"
            f"• <b>Entry Zone:</b> {esc(ez)}\n• <b>Stop-Loss:</b> {esc(sl_s)}\n• <b>Targets:</b> T1: {esc(t1_s)} | T2: {esc(t2_s)}\n• <b>Risk-Reward:</b> {esc(ai.get('risk_reward', '1:2.0'))}\n\n"
            f"🧠 <b>AI Monday Notes:</b>\n{format_notes(ai.get('summary_tanglish') or [rp['item'].get('catalyst'), rp['item'].get('impact')])}\n\n"
            f"<b>Risk Checks:</b>\n{warn_txt}{pdf_line}"
        )
        send_chart_and_report(chart_file, short_cap, full_rep)
        if "AVOID" not in action_txt:
            en, sln, t1n = extract_price_near(ez, tech["cmp"], tech["cmp"]), extract_price_near(sl_s, tech["cmp"], tech["base_sl"]), extract_price_near(t1_s, tech["cmp"], tech["base_t1"])
            record_pick(db, today_key, sym, "WEEKEND_DIGEST", ttype, en, sln if sln < en else tech["base_sl"], t1n if t1n > en else tech["base_t1"], wp, rp["item"].get("catalyst", ""), side="LONG")
        time.sleep(2)
    save_json(DB_FILE, db)


# ================== MODE 4: BC ACCUMULATION (BUY) + DISTRIBUTION (F&O SHORT) ==================
def run_accumulation_mode():
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    universe = get_universe_map()
    if not universe:
        return
    bhav_days = update_bhavcopy_cache(universe, 6)
    fo_cache = update_fo_oi_cache()
    if len(bhav_days) < 2:
        send_telegram_text("⚠️ <b>BC Scanner:</b> BC data fetch aagala (holiday or delay).")
        return
    db = load_json(DB_FILE, default_db())

    # PART A: BUY SIDE
    cands, latest_dt = scan_silent_accumulation(universe, bhav_days)
    uptrend, skipped = [], []
    for c in cands[:12]:
        tc = analyze_technicals_and_plot(c["symbol"], chart_path=None)
        if not tc:
            continue
        if tc["cmp"] < tc["ema50"] or tc.get("red_vol_trap"):
            skipped.append(c["symbol"])
            continue
        c["tech_pre"] = tc
        uptrend.append(c)

    if uptrend:
        save_scan_leaderboard(db, "ACCUMULATION", today_key, [c["symbol"] for c in uptrend[:10]])
        lines = [f"🕵️‍♂️ <b>BC SILENT ACCUMULATION RADAR ({latest_dt})</b>", f"<i>Above 50 EMA Uptrend + Smart Money Delivery Buildup ({len(uptrend)} Qualified):</i>\n"]
        for idx, c in enumerate(uptrend[:10], 1):
            pats = c["tech_pre"].get("pa", {}).get("patterns", [])
            pat_s = f" | 📐 {esc(pats[0])}" if pats else ""
            ab_st = c["tech_pre"].get("absorption", {}).get("status", "NONE")
            ab_b = " | 🟢Abs+BOS" if ab_st == "BUY_ABSORPTION_BOS" else (" | 🕵️Abs" if ab_st == "BUY_ABSORPTION_BUILDING" else "")
            wy_st = c["tech_pre"].get("wyckoff", {}).get("status", "NONE")
            wy_b = " | 🎯LPS" if wy_st == "WYCKOFF_BU_LPS_CONFIRMED" else (" | 🚀SOS" if wy_st == "WYCKOFF_SOS_JAC" else (" | 👀BU" if wy_st == "WYCKOFF_BU_LPS_WATCH" else ""))
            seg_tag = "F&amp;O" if c["meta"]["is_fno"] else "N500"
            lines.append(f"{idx}. <b>{esc(c['symbol'])}</b> [{seg_tag}] — ₹{c['close']} ({c['chg_1d_pct']:+.1f}%) | 🎲 <b>~{c['est_win_prob']}%</b>{wy_b}{ab_b}\n   📦 Deliv: <b>{c['deliv_pct']}%</b> (5D avg {c['avg_5d_deliv_pct']}%) | <b>{c['deliv_qty_ratio']}x Qty</b> | ₹{c['deliv_val_cr']} Cr | Streak: {c['buildup_3d_streak']}/3d{pat_s}")
        if skipped:
            lines.append(f"\n🛡️ <i>Auto-Skipped (Below 50 EMA / Red Vol): {', '.join(skipped)}</i>")
        lines.append("\n👇 <i>Keela Top BUY picks-kku Chart + Wyckoff SOS/LPS + Absorption + F&amp;O OI + Entry / SL / Targets varuthu...</i>")
        send_telegram_text("\n".join(lines))
        time.sleep(1.5)

        sent = 0
        for c in uptrend[:7]:
            if sent >= 5:
                break
            sym = c["symbol"]
            cf = f"/tmp/acc_{sym}.png"
            sub_t = f"Deliv: {c['deliv_pct']}% ({c['deliv_qty_ratio']}x, Rs.{c['deliv_val_cr']}Cr)"
            tech = analyze_technicals_and_plot(sym, chart_path=cf, subtitle_tag=sub_t)
            if not tech:
                continue
            fo_oi = get_symbol_fo_oi_summary(sym, tech["cmp"], fo_cache) if c["meta"]["is_fno"] else None
            st2 = get_symbol_stage2_and_fundamentals(sym)
            bp = compute_base_win_prob(tech, c, 7.2, stage2=st2)
            ai = analyze_accumulation_with_ai(c, tech, bp, stage2=st2, fo_oi=fo_oi)
            if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 6.5:
                continue
            action_txt, wp, g_warns = determine_action_verdict(tech=tech, stage2=st2, win_prob=parse_win_prob(ai.get("win_probability"), bp))
            warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + g_warns))
            warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean accumulation structure"
            mcap_v = tech.get("mcap_cr") or (st2.get("mcap_cr") if st2 else None)
            mcap_txt = f"₹{mcap_v:,.0f} Cr" if mcap_v else "N/A"
            seg_tag = "F&O + Nifty 500" if c["meta"]["is_fno"] else "Nifty 500"

            short_cap = (
                f"🕵️‍♂️ <b>SILENT ACCUMULATION: {esc(sym)}</b> ({seg_tag})\n"
                f"<b>ACTION: {esc(action_txt)}</b>\n"
                f"<b>{esc(ai.get('accumulation_type'))}</b> | Conviction: <b>{esc(ai.get('conviction'))}</b> | Win Prob: <b>{wp}%</b>\n"
                f"CMP: ₹{tech['cmp']} | Mcap: {mcap_txt} | Deliv: <b>{c['deliv_pct']}% ({c['deliv_qty_ratio']}x)</b>"
            )
            full_rep = (
                f"📦 <b>{esc(sym)} — BC DELIVERY BUILDUP &amp; TRADE PLAN ({latest_dt})</b>\n🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
                f"• <b>Delivery %:</b> {c['deliv_pct']}% (5D Avg: {c['avg_5d_deliv_pct']}%) | <b>Qty:</b> <b>{c['deliv_qty_ratio']}x</b> (₹{c['deliv_val_cr']} Cr | Streak {c['buildup_3d_streak']}/3d)\n"
                f"{format_wyckoff_line(tech.get('wyckoff'))}{format_absorption_line(tech.get('absorption'), c)}{format_fo_oi_line(fo_oi)}{format_patterns_line(tech.get('pa'))}{format_stage2_booster_line(st2)}"
                f"• <b>Chart Structure:</b> {esc(tech['structure'])} | 1D: {c['chg_1d_pct']:+.1f}% | 5D: {tech['runup_5d_pct']:+.1f}%\n\n"
                f"🎯 <b>Trade Type:</b> <b>{esc(ai.get('trade_type'))}</b> | 🎲 <b>Winning Probability: {wp}%</b>\n"
                f"• <b>Entry Zone:</b> {esc(ai.get('entry_zone'))}\n• <b>Stop-Loss:</b> {esc(ai.get('stop_loss'))}\n• <b>Targets:</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
                f"🧠 <b>AI Smart-Money Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
                f"<b>Risk Checks:</b>\n{warn_txt}"
            )
            send_chart_and_report(cf, short_cap, full_rep)
            if "AVOID" not in action_txt and str(ai.get("trade_type", "")) != "AVOID":
                en, sln, t1n = extract_price_near(ai.get("entry_zone"), tech["cmp"], tech["cmp"]), extract_price_near(ai.get("stop_loss"), tech["cmp"], tech["base_sl"]), extract_price_near(ai.get("target_1"), tech["cmp"], tech["base_t1"])
                record_pick(db, today_key, sym, "ACCUMULATION", ai.get("trade_type", "SWING"), en, sln if sln < en else tech["base_sl"], t1n if t1n > en else tech["base_t1"], wp, ai.get("accumulation_type", ""), side="LONG")
            sent += 1
            time.sleep(2)
    else:
        send_telegram_text(f"📦 <b>BC SILENT ACCUMULATION ({latest_dt})</b>\n\nInraikku strict BUY filter pass panna stocks ethuvum illa.")

    # PART B: F&O SHORT SIDE (DISTRIBUTION)
    dists = []
    for c in scan_silent_distribution(universe, bhav_days)[0][:10]:
        tc = analyze_technicals_and_plot(c["symbol"], chart_path=None)
        if tc and (tc["cmp"] <= tc["ema50"] or tc["cmp"] <= tc["sup_20"]):
            c["tech_pre"] = tc
            dists.append(c)

    if dists:
        save_scan_leaderboard(db, "DISTRIBUTION", today_key, [c["symbol"] for c in dists[:8]])
        dl = [f"🔴 <b>BC INSTITUTIONAL DISTRIBUTION — F&amp;O SHORT RADAR ({latest_dt})</b>", f"<i>Heavy Delivery Selling + Weak Close + Breakdown ({len(dists)} F&amp;O Stocks):</i>\n"]
        for idx, c in enumerate(dists[:8], 1):
            oi = get_symbol_fo_oi_summary(c["symbol"], c["close"], fo_cache)
            pcr_s = f" | PCR {oi['pcr']}" if oi else ""
            ab_st = c["tech_pre"].get("absorption", {}).get("status", "NONE")
            ab_b = " | 🔴SellAbs" if ab_st in ("SELL_ABSORPTION_BOS", "SELL_ABSORPTION_WARNING") else ""
            wy_b = " | 🔻LPSY" if c["tech_pre"].get("wyckoff", {}).get("status") == "WYCKOFF_LPSY" else ""
            dl.append(f"{idx}. <b>{esc(c['symbol'])}</b> [F&amp;O] — ₹{c['close']} ({c['chg_1d_pct']:+.1f}%) | 🎲 <b>~{c['est_win_prob']}%</b>{wy_b}{ab_b}\n   📦 Deliv: <b>{c['deliv_pct']}%</b> | <b>{c['deliv_qty_ratio']}x Qty</b> | ₹{c['deliv_val_cr']} Cr{pcr_s}")
        dl.append("\n👇 <i>Keela Top F&amp;O SHORT / PE setups-kku Breakdown Chart + Wyckoff LPSY + Absorption + F&amp;O OI varuthu...</i>")
        send_telegram_text("\n".join(dl))
        time.sleep(1.5)

        s_sent = 0
        for c in dists[:5]:
            if s_sent >= 3:
                break
            sym = c["symbol"]
            cf = f"/tmp/dist_{sym}.png"
            sub_t = f"Dist: {c['deliv_pct']}% ({c['deliv_qty_ratio']}x, Rs.{c['deliv_val_cr']}Cr)"
            tech = analyze_technicals_and_plot(sym, chart_path=cf, subtitle_tag=sub_t, side="SHORT")
            if not tech:
                continue
            fo_oi, st4 = get_symbol_fo_oi_summary(sym, tech["cmp"], fo_cache), get_symbol_stage2_and_fundamentals(sym)
            bp = compute_short_win_prob(tech, c, 7.2, stage4=st4, fo_oi=fo_oi)
            ai = analyze_distribution_with_ai(c, tech, bp, stage4=st4, fo_oi=fo_oi)
            if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 6.5:
                continue
            action_txt, wp, g_warns = determine_short_action_verdict(tech=tech, stage4=st4, win_prob=parse_win_prob(ai.get("win_probability"), bp), is_fno=True)
            warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + g_warns))
            warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean bearish distribution structure"
            mcap_v = tech.get("mcap_cr") or (st4.get("mcap_cr") if st4 else None)
            mcap_txt = f"₹{mcap_v:,.0f} Cr" if mcap_v else "N/A"

            short_cap = (
                f"🔴 <b>BC DISTRIBUTION SHORT: {esc(sym)}</b> (F&amp;O)\n"
                f"<b>ACTION: {esc(action_txt)}</b>\n"
                f"<b>{esc(ai.get('distribution_type'))}</b> | Conviction: <b>{esc(ai.get('conviction'))}</b> | Win Prob: <b>{wp}%</b>\n"
                f"CMP: ₹{tech['cmp']} | Mcap: {mcap_txt} | Deliv: <b>{c['deliv_pct']}% ({c['deliv_qty_ratio']}x)</b>"
            )
            full_rep = (
                f"🔴 <b>{esc(sym)} — BC DISTRIBUTION &amp; SHORT PLAN ({latest_dt})</b>\n🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
                f"• <b>Delivery %:</b> {c['deliv_pct']}% (5D Avg: {c['avg_5d_deliv_pct']}%) | <b>Selling Spike:</b> <b>{c['deliv_qty_ratio']}x</b> (₹{c['deliv_val_cr']} Cr)\n"
                f"{format_wyckoff_line(tech.get('wyckoff'))}{format_absorption_line(tech.get('absorption'), c)}{format_fo_oi_line(fo_oi)}{format_stage2_booster_line(st4)}"
                f"• <b>Chart Structure:</b> {esc(tech['structure'])} | 1D: {c['chg_1d_pct']:+.1f}% | 5D: {tech['runup_5d_pct']:+.1f}%\n\n"
                f"🎯 <b>Trade Type:</b> <b>{esc(ai.get('trade_type'))}</b> | 🎲 <b>Winning Probability: {wp}%</b>\n"
                f"• <b>Short Entry Zone:</b> {esc(ai.get('entry_zone'))}\n• <b>Stop-Loss (Above):</b> {esc(ai.get('stop_loss'))}\n• <b>Targets (Below):</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
                f"🧠 <b>AI Bearish Flow Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
                f"<b>Risk Checks:</b>\n{warn_txt}"
            )
            send_chart_and_report(cf, short_cap, full_rep)
            if str(ai.get("trade_type", "")) != "AVOID":
                en, sln, t1n = extract_price_near(ai.get("entry_zone"), tech["cmp"], tech["cmp"]), extract_price_near(ai.get("stop_loss"), tech["cmp"], tech["short_sl"]), extract_price_near(ai.get("target_1"), tech["cmp"], tech["short_t1"])
                record_pick(db, today_key, sym, "DISTRIBUTION", ai.get("trade_type", "SHORT / PE"), en, sln if sln > en else tech["short_sl"], t1n if t1n < en else tech["short_t1"], wp, ai.get("distribution_type", "BC Dist"), side="SHORT")
            s_sent += 1
            time.sleep(2)
    save_json(DB_FILE, db)


# ================== MODE 5: WEEKLY STAGE-2 (BUY) + STAGE-4 (F&O SHORT) ==================
def run_stage2_weekly_mode():
    now = datetime.now(IST)
    today_key = now.strftime("%Y-%m-%d")
    universe = get_universe_map()
    if not universe:
        return
    _, by_sym, _ = build_lookup_tables(universe)
    all_syms = sorted(by_sym.keys())
    bench = get_benchmark_weekly()
    bhav_days = update_bhavcopy_cache(universe, 6)
    fo_cache = update_fo_oi_cache()
    db = load_json(DB_FILE, default_db())

    raw_hits, s4_hits, blocked_red, df_cache = [], [], [], {}
    for i in range(0, len(all_syms), 80):
        batch = all_syms[i:i + 80]
        try:
            data = yf.download([f"{s}.NS" for s in batch], period="2y", interval="1wk", group_by="ticker", auto_adjust=False, progress=False, threads=True)
        except Exception:
            continue
        for sym in batch:
            tkr = f"{sym}.NS"
            try:
                df_w = data.copy() if len(batch) == 1 else data[tkr].copy()
            except Exception:
                continue
            st = evaluate_weekly_stage2_df(df_w, bench)
            if not st:
                continue
            meta = by_sym[sym]
            wy_st = st.get("wyckoff", {}).get("status", "NONE")

            if meta["is_fno"] and st["stage4_confirmed"] and -28.0 <= st["dist_ma30_pct"] <= -0.5 and st["rs_3m_pct"] <= -4.0 and st["red_vol_ratio"] >= 1.3 and (st["base_breakdown"] or st["rs_3m_pct"] <= -8.0 or wy_st == "WYCKOFF_LPSY") and st["avg_wk_turnover_cr"] >= 35.0:
                fo_oi = get_symbol_fo_oi_summary(sym, st["cmp"], fo_cache)
                ab_b = 2.0 if st["absorption"]["status"] == "SELL_ABSORPTION_BOS" else 0.0
                wy_b = 2.5 if wy_st == "WYCKOFF_LPSY" else 0.0
                s4_sc = min(abs(st["rs_3m_pct"]), 35.0) * 0.25 + min(st["red_vol_ratio"], 4.0) * 1.9 + (2.0 if st["base_breakdown"] else 0.0) + (2.0 if (fo_oi and fo_oi["pcr"] <= 0.80) else 0.0) + ab_b + wy_b
                s4_hits.append({
                    "symbol": sym, "meta": meta, "st4": st,
                    "deliv": get_symbol_delivery_summary(sym, bhav_days), "fo_oi": fo_oi,
                    "rank_score": round(s4_sc, 2),
                    "est_win_prob": int(max(58, min(88, round(56 + min(abs(st["rs_3m_pct"]), 25) * 0.4 + min(st["red_vol_ratio"], 3.5) * 3.0 + (4 if st["base_breakdown"] else 0) + ab_b + wy_b)))),
                })
                df_cache[sym] = df_w

            if not st["stage2_confirmed"] or not (0.5 <= st["dist_ma30_pct"] <= 30.0) or st["rs_3m_pct"] < 2.0 or st["avg_wk_turnover_cr"] < 25.0:
                continue
            pa = st["pa"]
            is_wy_buy = wy_st in ("WYCKOFF_BU_LPS_CONFIRMED", "WYCKOFF_SOS_JAC", "WYCKOFF_BU_LPS_WATCH")
            if not (st["base_breakout"] or is_wy_buy or pa["trendline_bo"] or pa["asc_triangle"] or pa["vcp"] or pa["cup_handle"] or pa["bull_flag"] or pa["w_pattern"] or pa["sr_breakout"]):
                continue
            if st["red_vol_trap"]:
                if st["red_vol_ratio"] >= 1.25:
                    blocked_red.append(f"{sym} ({st['red_vol_ratio']}x Red)")
                continue
            # Allow BU/LPS dry-volume retest even if latest pullback candle volume < 1.2x (since SOS already had high vol)
            if st["vol_exp_w"] < 1.2 and wy_st not in ("WYCKOFF_BU_LPS_CONFIRMED", "WYCKOFF_BU_LPS_WATCH"):
                continue

            dlv = get_symbol_delivery_summary(sym, bhav_days)
            ab_b = 2.0 if st["absorption"]["status"] == "BUY_ABSORPTION_BOS" else (1.0 if st["absorption"]["status"] == "BUY_ABSORPTION_BUILDING" else 0.0)
            wy_b = 3.0 if wy_st == "WYCKOFF_BU_LPS_CONFIRMED" else (2.0 if wy_st == "WYCKOFF_SOS_JAC" else (1.5 if wy_st == "WYCKOFF_BU_LPS_WATCH" else 0.0))
            sc = (
                min(st["rs_3m_pct"], 35.0) * 0.25 + min(st["vol_exp_w"], 4.0) * 1.8
                + max(0.0, (22.0 - st["dist_ma30_pct"]) / 8.0)
                + (2.0 if pa["trendline_bo"] else 0.0) + (1.8 if (pa["asc_triangle"] or pa["vcp"]) else 0.0)
                + (1.5 if (pa["w_pattern"] or pa["cup_handle"]) else 0.0)
                + (1.5 if (dlv and dlv["deliv_pct"] >= 50.0 and dlv["deliv_qty_ratio"] >= 1.3) else 0.0)
                + ab_b + wy_b
            )
            raw_hits.append({"symbol": sym, "meta": meta, "st2": st, "deliv": dlv, "rank_score": round(sc, 2)})
            df_cache[sym] = df_w

    # PART A: STAGE-2 BUY
    if raw_hits:
        raw_hits.sort(key=lambda x: x["rank_score"], reverse=True)
        qualified, blocked_loss = [], []
        for h in raw_hits[:18]:
            fund = fetch_fundamentals(h["symbol"])
            h["st2"].update(fund)
            if fund["is_loss_making"]:
                roe_val = fund.get("roe_pct")
                roe_s = f"ROE {roe_val}%" if roe_val is not None else "Loss"
                blocked_loss.append(f"{h['symbol']} ({roe_s})")
                continue
            if fund["fundamental_ok"]:
                h["rank_score"] += 3.5
            wy_boost = 5 if h["st2"]["wyckoff"]["status"] == "WYCKOFF_BU_LPS_CONFIRMED" else (3 if h["st2"]["wyckoff"]["status"] == "WYCKOFF_SOS_JAC" else 0)
            h["est_win_prob"] = int(max(60, min(91, round(58 + min(h["st2"]["rs_3m_pct"], 25) * 0.4 + min(h["st2"]["vol_exp_w"], 3.5) * 3.0 + (4 if fund["fundamental_ok"] else 0) + min(len(h["st2"]["pa"]["patterns"]), 3) * 1.8 + wy_boost - (6 if h["st2"]["dist_ma30_pct"] > 22.0 else 0)))))
            qualified.append(h)

        if qualified:
            qualified.sort(key=lambda x: (1 if x["st2"]["fundamental_ok"] else 0, x["rank_score"]), reverse=True)
            save_scan_leaderboard(db, "STAGE2_WEEKLY", today_key, [x["symbol"] for x in qualified[:10]])
            lines = [f"🏆 <b>WEEKLY STAGE-2 &amp; WYCKOFF POSITIONAL SCANNER ({now.strftime('%d %b %Y')})</b>", f"<i>30W-MA Rising ✅ | Wyckoff SOS/LPS ✅ | Absorption ✅ | RS vs {bench['label']} ✅</i>\n"]
            for idx, h in enumerate(qualified[:10], 1):
                st2 = h["st2"]
                pats = st2["pa"]["patterns"][:2]
                pat_s = f"\n   📐 {esc(' + '.join(pats))}" if pats else ""
                ab_b = " | 🟢Abs" if st2["absorption"]["status"].startswith("BUY_") else ""
                wy_st = st2["wyckoff"]["status"]
                wy_b = " | 🎯LPS" if wy_st == "WYCKOFF_BU_LPS_CONFIRMED" else (" | 🚀SOS" if wy_st == "WYCKOFF_SOS_JAC" else (" | 👀BU" if wy_st == "WYCKOFF_BU_LPS_WATCH" else ""))
                seg_tag = "F&amp;O" if h["meta"]["is_fno"] else "N500"
                f_ic = "✅" if st2["fundamental_ok"] else "🟡"
                rev_v = st2.get("rev_growth_pct")
                rev_s = f"{rev_v:+.0f}%" if rev_v is not None else "N/A"
                lines.append(f"{idx}. <b>{esc(h['symbol'])}</b> [{seg_tag}] — ₹{st2['cmp']} | 🎲 <b>~{h['est_win_prob']}%</b>{wy_b}{ab_b}\n   📈 RS(3M): <b>{st2['rs_3m_pct']:+.1f}%</b> | Green Vol: <b>{st2['vol_exp_w']}x</b> | 30W-MA: ₹{st2['ma30_w']} | {f_ic} Rev {rev_s}{pat_s}")
            if blocked_red or blocked_loss:
                lines.append("\n────────────")
                if blocked_red:
                    lines.append(f"🛡️ <i>Auto-Blocked Red-Vol Traps: {esc(', '.join(blocked_red[:8]))}</i>")
                if blocked_loss:
                    lines.append(f"🛡️ <i>Auto-Blocked Loss-Making: {esc(', '.join(blocked_loss[:8]))}</i>")
            lines.append("\n👇 <i>Keela Top 5 Stage-2 BUY Picks-kku Weekly Chart + Wyckoff SOS/LPS + Absorption + F&amp;O OI varuthu...</i>")
            send_telegram_text("\n".join(lines))
            time.sleep(1.5)

            sent = 0
            for h in qualified[:7]:
                if sent >= 5:
                    break
                sym, meta, st2, dlv = h["symbol"], h["meta"], h["st2"], h["deliv"]
                fo_oi = get_symbol_fo_oi_summary(sym, st2["cmp"], fo_cache) if meta["is_fno"] else None
                ai = analyze_stage2_with_ai(meta, st2, dlv, h["est_win_prob"], fo_oi=fo_oi)
                if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 6.5:
                    continue
                action_txt, wp, g_warns = determine_action_verdict(stage2=st2, win_prob=parse_win_prob(ai.get("win_probability"), h["est_win_prob"]), is_weekly_mode=True)
                cf = f"/tmp/st2_{sym}.png"
                sub_t = "Wyckoff BU/LPS" if st2["wyckoff"]["status"] == "WYCKOFF_BU_LPS_CONFIRMED" else (st2["pa"]["patterns"][0][:22] if st2["pa"]["patterns"] else f"GreenVol: {st2['vol_exp_w']}x")
                plot_weekly_chart(sym, df_cache[sym], st2, cf, subtitle_tag=sub_t, side="LONG")
                warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + g_warns))
                warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean Stage-2 Weekly Positional Setup"
                seg_tag = "F&O + Nifty 500" if meta["is_fno"] else "Nifty 500"
                mcap_txt = f"₹{st2['mcap_cr']:,.0f} Cr" if st2.get("mcap_cr") else "N/A"
                rev_txt = f"{st2['rev_growth_pct']:+.1f}%" if st2.get("rev_growth_pct") is not None else "N/A"
                eps_txt = f"{st2['eps_growth_pct']:+.1f}%" if st2.get("eps_growth_pct") is not None else "N/A"
                dlv_line = f"• <b>Latest BC Delivery:</b> {dlv['deliv_pct']}% ({dlv['deliv_qty_ratio']}x | ₹{dlv['deliv_val_cr']} Cr)\n" if dlv else ""

                short_cap = (
                    f"🏆 <b>STAGE-2 POSITIONAL #{sent + 1}: {esc(sym)}</b> ({seg_tag})\n"
                    f"<b>ACTION: {esc(action_txt)}</b>\n"
                    f"<b>{esc(ai.get('pattern_type'))}</b> | Conviction: <b>{esc(ai.get('conviction'))}</b> | Win Prob: <b>{wp}%</b>\n"
                    f"CMP: ₹{st2['cmp']} | 30W-MA: ₹{st2['ma30_w']} | RS(3M): <b>{st2['rs_3m_pct']:+.1f}%</b>"
                )
                full_rep = (
                    f"📈 <b>{esc(sym)} — WEEKLY STAGE-2 POSITIONAL PLAN</b>\n🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
                    f"{format_wyckoff_line(st2.get('wyckoff'))}{format_absorption_line(st2.get('absorption'), dlv)}{format_patterns_line(st2.get('pa'))}{format_fo_oi_line(fo_oi)}"
                    f"• <b>30W-MA:</b> ₹{st2['ma30_w']} (+{st2['dist_ma30_pct']}%) | <b>Base High:</b> ₹{st2['base_high']} | Green Vol: <b>{st2['vol_exp_w']}x</b>\n"
                    f"• <b>RS ({st2['bench_label']}):</b> 3M <b>{st2['rs_3m_pct']:+.1f}%</b> | 6M <b>{st2['rs_6m_pct']:+.1f}%</b>\n"
                    f"• <b>Fundamentals:</b> Mcap {mcap_txt} | Rev: {rev_txt} | EPS: {eps_txt}\n"
                    f"{dlv_line}\n"
                    f"🎯 <b>Trade Type:</b> <b>POSITIONAL (1–3 Months)</b> | 🎲 <b>Winning Probability: {wp}%</b>\n"
                    f"• <b>Entry Zone:</b> {esc(ai.get('entry_zone'))}\n• <b>Weekly SL:</b> {esc(ai.get('stop_loss'))}\n• <b>Targets:</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
                    f"🧠 <b>AI Positional Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
                    f"<b>Risk Checks:</b>\n{warn_txt}"
                )
                send_chart_and_report(cf, short_cap, full_rep)
                if "AVOID" not in action_txt:
                    en, sln, t1n = extract_price_near(ai.get("entry_zone"), st2["cmp"], st2["cmp"]), extract_price_near(ai.get("stop_loss"), st2["cmp"], st2["wk_sl"]), extract_price_near(ai.get("target_1"), st2["cmp"], st2["wk_t1"])
                    record_pick(db, today_key, sym, "STAGE2_WEEKLY", "POSITIONAL", en, sln if sln < en else st2["wk_sl"], t1n if t1n > en else st2["wk_t1"], wp, ai.get("pattern_type", "Stage-2"), side="LONG")
                sent += 1
                time.sleep(2)
        else:
            send_telegram_text(f"🏆 <b>WEEKLY STAGE-2 SCANNER ({now.strftime('%d %b %Y')})</b>\n\nLoss-making fundamentals filter: {', '.join(blocked_loss)}")
    else:
        send_telegram_text(f"🏆 <b>WEEKLY STAGE-2 SCANNER ({now.strftime('%d %b %Y')})</b>\n\nFresh Stage-2 stocks ethuvum illa.")

    # PART B: STAGE-4 F&O SHORT
    if s4_hits:
        s4_hits.sort(key=lambda x: x["rank_score"], reverse=True)
        save_scan_leaderboard(db, "STAGE4_WEEKLY", today_key, [x["symbol"] for x in s4_hits[:8]])
        s4_lines = [f"🔻 <b>F&amp;O WEEKLY STAGE-4 BREAKDOWN RADAR ({now.strftime('%d %b %Y')})</b>", f"<i>30W-MA Falling 🔻 | Heavy Red Vol 🔻 | Weak RS ({len(s4_hits)} F&amp;O Stocks):</i>\n"]
        for idx, h in enumerate(s4_hits[:6], 1):
            st4 = h["st4"]
            pcr_s = f" | PCR {h['fo_oi']['pcr']}" if h.get("fo_oi") else ""
            wy_b = " | 🔻LPSY" if st4.get("wyckoff", {}).get("status") == "WYCKOFF_LPSY" else ""
            s4_lines.append(f"{idx}. <b>{esc(h['symbol'])}</b> [F&amp;O] — ₹{st4['cmp']} | 🎲 <b>~{h['est_win_prob']}%</b>{wy_b}\n   📉 RS(3M): <b>{st4['rs_3m_pct']:+.1f}%</b> | Red Vol: <b>{st4['red_vol_ratio']}x</b> | 30W-MA: ₹{st4['ma30_w']}{pcr_s}")
        s4_lines.append("\n👇 <i>Keela Top 2 F&amp;O Stage-4 SHORT charts &amp; plans varuthu...</i>")
        send_telegram_text("\n".join(s4_lines))
        time.sleep(1.5)

        s4_sent = 0
        for h in s4_hits[:4]:
            if s4_sent >= 2:
                break
            sym, meta, st4, dlv, fo_oi = h["symbol"], h["meta"], h["st4"], h["deliv"], h["fo_oi"]
            st4.update(fetch_fundamentals(sym))
            ai = analyze_stage4_with_ai(meta, st4, dlv, h["est_win_prob"], fo_oi=fo_oi)
            if not ai or not ai.get("pass_alert") or float(ai.get("score", 0)) < 6.5:
                continue
            action_txt, wp, g_warns = determine_short_action_verdict(stage4=st4, win_prob=parse_win_prob(ai.get("win_probability"), h["est_win_prob"]), is_fno=True, is_weekly_mode=True)
            cf = f"/tmp/st4_{sym}.png"
            plot_weekly_chart(sym, df_cache[sym], st4, cf, subtitle_tag=f"RedVol: {st4['red_vol_ratio']}x", side="SHORT")
            warns = list(dict.fromkeys([w for w in ai.get("warnings", []) if str(w).strip()] + g_warns))
            warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in warns]) if warns else "✅ Clean Stage-4 Breakdown (F&O Short / PE)"
            dlv_line = f"• <b>Latest BC Delivery:</b> {dlv['deliv_pct']}% ({dlv['deliv_qty_ratio']}x | ₹{dlv['deliv_val_cr']} Cr)\n" if dlv else ""

            short_cap = (
                f"🔻 <b>STAGE-4 F&amp;O SHORT #{s4_sent + 1}: {esc(sym)}</b> (F&amp;O)\n"
                f"<b>ACTION: {esc(action_txt)}</b>\n"
                f"<b>{esc(ai.get('pattern_type'))}</b> | Conviction: <b>{esc(ai.get('conviction'))}</b> | Win Prob: <b>{wp}%</b>\n"
                f"CMP: ₹{st4['cmp']} | 30W-MA: ₹{st4['ma30_w']} | RS(3M): <b>{st4['rs_3m_pct']:+.1f}%</b>"
            )
            full_rep = (
                f"📉 <b>{esc(sym)} — WEEKLY STAGE-4 POSITIONAL SHORT PLAN</b>\n🚦 <b>VERDICT: {esc(action_txt)}</b>\n"
                f"{format_wyckoff_line(st4.get('wyckoff'))}{format_absorption_line(st4.get('absorption'), dlv)}{format_fo_oi_line(fo_oi)}"
                f"• <b>30W-MA:</b> ₹{st4['ma30_w']} (Falling 🔻 | {st4['dist_ma30_pct']}%) | <b>Breakdown:</b> ₹{st4['base_low']} | Red Vol: <b>{st4['red_vol_ratio']}x</b>\n"
                f"• <b>RS ({st4['bench_label']}):</b> 3M <b>{st4['rs_3m_pct']:+.1f}%</b> | 6M <b>{st4['rs_6m_pct']:+.1f}%</b>\n"
                f"{dlv_line}\n"
                f"🎯 <b>Trade Type:</b> <b>F&amp;O POSITIONAL SHORT / PE</b> | 🎲 <b>Winning Probability: {wp}%</b>\n"
                f"• <b>Short Entry:</b> {esc(ai.get('entry_zone'))}\n• <b>Weekly SL (Above):</b> {esc(ai.get('stop_loss'))}\n• <b>Targets (Below):</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
                f"🧠 <b>AI Bearish Positional Notes:</b>\n{format_notes(ai.get('summary_tanglish'))}\n\n"
                f"<b>Risk Checks:</b>\n{warn_txt}"
            )
            send_chart_and_report(cf, short_cap, full_rep)
            en, sln, t1n = extract_price_near(ai.get("entry_zone"), st4["cmp"], st4["cmp"]), extract_price_near(ai.get("stop_loss"), st4["cmp"], st4["wk_short_sl"]), extract_price_near(ai.get("target_1"), st4["cmp"], st4["wk_short_t1"])
            record_pick(db, today_key, sym, "STAGE4_WEEKLY", "SHORT / PE", en, sln if sln > en else st4["wk_short_sl"], t1n if t1n < en else st4["wk_short_t1"], wp, ai.get("pattern_type", "Stage-4"), side="SHORT")
            s4_sent += 1
            time.sleep(2)
    save_json(DB_FILE, db)


# ================== MODE 6: SATURDAY WEEKLY SCORECARD ==================
def run_weekly_review_mode():
    now = datetime.now(IST)
    week_cutoff = (now - timedelta(days=8)).strftime("%Y-%m-%d")
    db = load_json(DB_FILE, default_db())
    tracker = db.get("picks_tracker", [])
    if not tracker:
        send_telegram_text(f"📈 <b>SATURDAY WEEKLY SCORECARD ({now.strftime('%d %b %Y')})</b>\n\nInnum tracked picks ethuvum illa.")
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
        entry, sl, t1, side = float(p["entry"]), float(p["sl"]), float(p["t1"]), p.get("side", "LONG")
        if entry <= 0:
            continue
        last_c = float(after_df["Close"].iloc[-1])
        p["last_cmp"] = round(last_c, 2)

        if side == "SHORT":
            p["max_gain_pct"] = round(((entry - float(after_df["Low"].min())) / entry) * 100.0, 2)
            if p.get("status") == "OPEN":
                for _, bar in after_df.iterrows():
                    if float(bar["High"]) >= sl:
                        p["status"], p["exit_pct"] = "LOSS", round(((entry - sl) / entry) * 100.0, 2)
                        break
                    if float(bar["Low"]) <= t1:
                        p["status"], p["exit_pct"] = "WIN", round(((entry - t1) / entry) * 100.0, 2)
                        break
                else:
                    p["exit_pct"] = round(((entry - last_c) / entry) * 100.0, 2)
        else:
            p["max_gain_pct"] = round(((float(after_df["High"].max()) - entry) / entry) * 100.0, 2)
            if p.get("status") == "OPEN":
                for _, bar in after_df.iterrows():
                    if float(bar["Low"]) <= sl:
                        p["status"], p["exit_pct"] = "LOSS", round(((sl - entry) / entry) * 100.0, 2)
                        break
                    if float(bar["High"]) >= t1:
                        p["status"], p["exit_pct"] = "WIN", round(((t1 - entry) / entry) * 100.0, 2)
                        break
                else:
                    p["exit_pct"] = round(((last_c - entry) / entry) * 100.0, 2)
    save_json(DB_FILE, db)

    def calc(items):
        w = sum(1 for x in items if x["status"] == "WIN")
        l = sum(1 for x in items if x["status"] == "LOSS")
        o = sum(1 for x in items if x["status"] == "OPEN")
        g = sum(1 for x in items if x["status"] == "OPEN" and x.get("exit_pct", 0) > 0)
        return {
            "total": len(items), "wins": w, "losses": l, "opens": o,
            "win_rate": round((w / (w + l)) * 100.0, 1) if (w + l) > 0 else 0.0,
            "eff_rate": round(((w + g) / len(items)) * 100.0, 1) if items else 0.0,
            "avg_ret": round(float(np.mean([x.get("exit_pct", 0.0) for x in items])), 2) if items else 0.0,
        }

    mon_w = [p for p in tracker if p.get("source_type") == "MONDAY_MASTER" and p.get("date", "") >= week_cutoff]
    mon_a = [p for p in tracker if p.get("source_type") == "MONDAY_MASTER"]
    mon_sw = [p for p in tracker if p.get("source_type") == "MONDAY_MASTER_SHORT" and p.get("date", "") >= week_cutoff]
    eng_w = [p for p in tracker if p.get("source_type") not in ("MONDAY_MASTER", "MONDAY_MASTER_SHORT") and p.get("date", "") >= week_cutoff]
    eng_a = [p for p in tracker if p.get("source_type") not in ("MONDAY_MASTER", "MONDAY_MASTER_SHORT")]
    wk, all_st = calc(eng_w), calc(eng_a)
    src_lbl = {"WEEKEND_DIGEST": "SUN", "ACCUMULATION": "BC", "LIVE_NEWS": "NEWS", "STAGE2_WEEKLY": "STAGE2", "DISTRIBUTION": "BC-DIST🔴", "STAGE4_WEEKLY": "STAGE4🔴", "LIVE_NEWS_SHORT": "NEWS🔴", "WEEKEND_SHORT": "WKND🔴"}

    lines = [f"📈 <b>SATURDAY WEEKLY SCORECARD ({now.strftime('%d %b %Y')})</b>", "<i>Monday Master Buy/Short List + All Strategy Engines Real Performance:</i>\n"]
    if mon_w:
        ms, ma = calc(mon_w), calc(mon_a)
        lines.extend([
            f"🎯 <b>MONDAY MASTER BUY LIST ({ms['total']} Calls):</b>",
            f"• ✅ <b>Success: {ms['wins']}</b> | ❌ <b>Fail: {ms['losses']}</b> | ⏳ Open: <b>{ms['opens']}</b>",
            f"• 🏆 <b>Win %:</b> <b>{ms['win_rate']}%</b> (Green: {ms['eff_rate']}% | Avg: <b>{ms['avg_ret']:+.2f}%</b>) | <i>All-Time: {ma['win_rate']}%</i>",
        ])
        for p in mon_w:
            ic = "✅ SUCCESS" if p["status"] == "WIN" else ("❌ FAIL" if p["status"] == "LOSS" else "⏳ OPEN")
            lines.append(f"  • <b>{esc(p['symbol'])}</b> [{esc(p.get('note', 'TOP'))}] ({p['win_prob']}%): ₹{p['entry']} → ₹{p['last_cmp']} | <b>{ic} ({p['exit_pct']:+.1f}%)</b> <i>(Max {p['max_gain_pct']:+.1f}%)</i>")
        lines.append("\n────────────")

    if mon_sw:
        ss = calc(mon_sw)
        lines.extend([
            f"🔻 <b>MONDAY F&amp;O SHORT LIST ({ss['total']} Calls):</b>",
            f"• ✅ <b>Target Hit: {ss['wins']}</b> | ❌ <b>SL Hit: {ss['losses']}</b> | ⏳ Open: <b>{ss['opens']}</b> | Win %: <b>{ss['win_rate']}%</b> (Avg: <b>{ss['avg_ret']:+.2f}%</b>)",
        ])
        for p in mon_sw:
            ic = "✅ SUCCESS" if p["status"] == "WIN" else ("❌ FAIL" if p["status"] == "LOSS" else "⏳ OPEN")
            lines.append(f"  • <b>{esc(p['symbol'])}</b> [SHORT:{esc(p.get('note', 'F&O'))}] ({p['win_prob']}%): ₹{p['entry']} → ₹{p['last_cmp']} | <b>{ic} ({p['exit_pct']:+.1f}%)</b> <i>(Max {p['max_gain_pct']:+.1f}%)</i>")
        lines.append("\n────────────")

    lines.extend([
        f"🏆 <b>ALL ENGINES THIS WEEK ({wk['total']} Picks):</b>",
        f"• ✅ Target Hit: <b>{wk['wins']}</b> | ❌ SL Hit: <b>{wk['losses']}</b> | ⏳ Open: <b>{wk['opens']}</b>",
        f"• 🎯 <b>Win %:</b> <b>{wk['win_rate']}%</b> (Green: {wk['eff_rate']}%) | Avg: <b>{wk['avg_ret']:+.2f}%</b>",
        f"• 📚 <b>All-Time Cumulative:</b> <b>{all_st['win_rate']}%</b> ({all_st['wins']}W/{all_st['losses']}L across {all_st['total']} picks)\n",
        "────────────\n<b>Category-wise Accuracy:</b>",
    ])
    for key, lbl in [
        ("MONDAY_MASTER", "🎯 Monday Master Buy"), ("MONDAY_MASTER_SHORT", "🔻 Monday F&O Short"),
        ("STAGE2_WEEKLY", "🏆 Stage-2 Buy"), ("STAGE4_WEEKLY", "📉 Stage-4 Short"),
        ("ACCUMULATION", "📦 BC Accumulation"), ("DISTRIBUTION", "🔴 BC Distribution"),
        ("WEEKEND_DIGEST", "📅 Sunday Digest"), ("LIVE_NEWS", "⚡ Live News Buy"), ("LIVE_NEWS_SHORT", "🔴 Live News Short"),
    ]:
        sub = [p for p in tracker if p.get("source_type") == key]
        if sub:
            st = calc(sub)
            lines.append(f"• {lbl}: <b>{st['win_rate']}%</b> Win ({st['wins']}W/{st['losses']}L/{st['opens']}O | Avg {st['avg_ret']:+.1f}%)")

    if eng_w:
        lines.append("\n────────────\n<b>Other Engine Picks (This Week):</b>")
        for p in eng_w[:20]:
            ic = "✅ WIN" if p["status"] == "WIN" else ("❌ SL" if p["status"] == "LOSS" else "⏳ OPEN")
            stag = src_lbl.get(p.get("source_type"), "SWING")
            lines.append(f"• <b>{esc(p['symbol'])}</b> [{stag}] ({p['win_prob']}%): ₹{p['entry']} → ₹{p['last_cmp']} | <b>{ic} ({p['exit_pct']:+.1f}%)</b> <i>(Max {p['max_gain_pct']:+.1f}%)</i>")
    send_telegram_text("\n".join(lines))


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