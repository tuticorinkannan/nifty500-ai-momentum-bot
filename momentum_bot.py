import io
import os
import re
import sys
import html
import json
import time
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

# Active Free-Tier Gemini Models (Dec 2026)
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
    "credit rating", "upgrade", "migration", "main board",
    "promoter", "acquisition of shares", "sast", "insider", "open market",
    "financial results", "outcome of board meeting"
]

NOISE_KEYWORDS = [
    "trading window", "loss of share certificate", "duplicate share",
    "intimation of schedule of analyst", "investor meet", "audio recording",
    "transcript", "newspaper publication", "compliance certificate",
    "reconciliation of share capital", "voting results", "postal ballot",
    "closure of trading", "grievance", "statement of investor complaints"
]

LAST_GEMINI_ERROR = ""


# ================== HELPERS ==================
def esc(val):
    return html.escape(str(val or ""))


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


def send_telegram_text(text):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        print("ERROR: TELEGRAM_BOT_TOKEN or TELEGRAM_CHAT_ID missing!")
        return False
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    chunks = [text[i:i + 4000] for i in range(0, len(text), 4000)]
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


def send_telegram_photo(image_path, caption):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        print("ERROR: TELEGRAM_BOT_TOKEN or TELEGRAM_CHAT_ID missing!")
        return False
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendPhoto"
    short_cap = caption[:1020]
    with open(image_path, "rb") as img:
        resp = requests.post(
            url,
            data={"chat_id": TELEGRAM_CHAT_ID, "caption": short_cap, "parse_mode": "HTML"},
            files={"photo": img},
            timeout=30,
        )
    if resp.status_code != 200:
        print(f"Telegram photo HTML failed ({resp.status_code}): {resp.text}")
        with open(image_path, "rb") as img:
            requests.post(
                url,
                data={"chat_id": TELEGRAM_CHAT_ID, "caption": re.sub(r"<[^>]+>", "", short_cap)},
                files={"photo": img},
                timeout=30,
            )
    if len(caption) > 1020:
        send_telegram_text(caption[1020:])
    return True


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
    n500_by_isin = {}
    fno_symbols = set()

    n500_urls = [
        ("https://www.niftyindices.com/IndexConstituent/ind_nifty500list.csv", "https://www.niftyindices.com/"),
        ("https://nsearchives.nseindia.com/content/indices/ind_nifty500list.csv", "https://www.nseindia.com/"),
    ]
    for url, ref in n500_urls:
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
                        if isin:
                            n500_by_isin[isin] = {"symbol": sym, "name": name}
                print(f"Loaded {len(n500_by_sym)} Nifty 500 stocks from {url}")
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
            print(f"Angel One CDN loaded: {len(fno_symbols)} F&O, {len(angel_bse_by_sym)} BSE")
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
        print(f"Universe cached: {len(bse_map)} stocks.")
        return bse_map
    return cached.get("bse_map", {})


def build_lookup_tables(universe):
    by_code = {}
    by_sym = {}
    by_norm_name = {}
    for code, meta in universe.items():
        if code.isdigit():
            by_code[code] = meta
        sym = meta["symbol"].upper()
        by_sym[sym] = meta
        nn = norm_name(meta.get("name", ""))
        if len(nn) >= 4:
            by_norm_name[nn] = meta
    return by_code, by_sym, by_norm_name


# ================== MULTI-SOURCE CORPORATE FILINGS FETCHER ==================
def fetch_all_announcements(universe, from_date_str, to_date_str, max_pages=3):
    """
    Combines 3 official exchange feeds so US GitHub IP never gets 0 filings:
    1) NSE Official RSS Feed (Online_announcements.xml)
    2) BSE Official RSS Feed (announcements.xml)
    3) BSE Session JSON API (AnnSubCategoryGetData/w)
    Returns normalized list of dicts + stats dict.
    """
    by_code, by_sym, by_norm_name = build_lookup_tables(universe)
    filings = []
    seen_local = set()
    stats = {"nse_rss": 0, "bse_rss": 0, "bse_api": 0}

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

    # --- Source 1: NSE Official RSS Feed ---
    try:
        r_nse = requests.get(
            "https://nsearchives.nseindia.com/content/RSS/Online_announcements.xml",
            headers=dict(WEB_HEADERS, Referer="https://www.nseindia.com/"),
            timeout=20,
        )
        if r_nse.status_code == 200 and "<item>" in r_nse.text:
            root = ET.fromstring(r_nse.content)
            items = root.findall(".//item")
            stats["nse_rss"] = len(items)
            for it in items:
                title = (it.findtext("title") or "").strip()
                desc = (it.findtext("description") or "").strip()
                link = (it.findtext("link") or "").strip()
                pub = (it.findtext("pubDate") or "").strip()
                meta = match_meta(company_title=title)
                if not meta:
                    continue
                fid = "NSE_" + hashlib.md5(f"{meta['symbol']}|{desc}|{link}".encode()).hexdigest()[:14]
                if fid not in seen_local:
                    seen_local.add(fid)
                    filings.append({
                        "id": fid,
                        "source": "NSE",
                        "meta": meta,
                        "headline": desc or title,
                        "category": "",
                        "time": pub,
                        "pdf_url": link,
                    })
    except Exception as e:
        print(f"NSE RSS warning: {e}")

    # --- Source 2: BSE Official RSS Feed ---
    try:
        r_brss = requests.get(
            "https://www.bseindia.com/data/xml/announcements.xml",
            headers=dict(WEB_HEADERS, Referer="https://www.bseindia.com/"),
            timeout=20,
        )
        if r_brss.status_code == 200 and "<item>" in r_brss.text:
            root = ET.fromstring(r_brss.content)
            items = root.findall(".//item")
            stats["bse_rss"] = len(items)
            for it in items:
                title = (it.findtext("title") or "").strip()
                desc = (it.findtext("description") or "").strip()
                link = (it.findtext("link") or "").strip()
                pub = (it.findtext("pubDate") or "").strip()
                meta = match_meta(company_title=title)
                if not meta:
                    continue
                fid = "BSERSS_" + hashlib.md5(f"{meta['symbol']}|{desc}|{link}".encode()).hexdigest()[:14]
                if fid not in seen_local:
                    seen_local.add(fid)
                    filings.append({
                        "id": fid,
                        "source": "BSE",
                        "meta": meta,
                        "headline": desc or title,
                        "category": "",
                        "time": pub,
                        "pdf_url": link,
                    })
    except Exception as e:
        print(f"BSE RSS warning: {e}")

    # --- Source 3: BSE Session JSON API (supports multi-day Fri-Sun lookback) ---
    try:
        sess = requests.Session()
        sess.headers.update(BSE_HEADERS)
        sess.get("https://www.bseindia.com/corporates/ann.html", timeout=15)
        url = "https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w"
        for page in range(1, max_pages + 1):
            params = {
                "pageno": page,
                "strCat": "-1",
                "strPrevDate": from_date_str,
                "strScrip": "",
                "strSearch": "P",
                "strToDate": to_date_str,
                "strType": "C",
                "subcategory": "-1",
            }
            r = sess.get(url, params=params, timeout=20)
            if r.status_code != 200:
                break
            rows = r.json().get("Table", [])
            if not rows:
                break
            stats["bse_api"] += len(rows)
            for row in rows:
                scrip_cd = str(row.get("SCRIP_CD", "")).strip()
                meta = match_meta(code=scrip_cd)
                if not meta:
                    continue
                news_id = str(row.get("NEWSID", "")).strip()
                headline = str(row.get("NEWSSUB") or row.get("HEADLINE") or "").strip()
                category = str(row.get("CATEGORYNAME") or "").strip()
                att = str(row.get("ATTACHMENTNAME") or "").strip()
                pdf_url = f"https://www.bseindia.com/xml-data/corpfiling/AttachLive/{att}" if att else ""
                fid = f"BSE_{news_id}" if news_id else "BSE_" + hashlib.md5(f"{scrip_cd}|{headline}".encode()).hexdigest()[:14]
                if fid not in seen_local:
                    seen_local.add(fid)
                    filings.append({
                        "id": fid,
                        "source": "BSE",
                        "meta": meta,
                        "headline": headline,
                        "category": category,
                        "time": str(row.get("NEWS_DT") or ""),
                        "pdf_url": pdf_url,
                    })
            if len(rows) < 50:
                break
            time.sleep(0.3)
    except Exception as e:
        print(f"BSE JSON API warning: {e}")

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


# ================== TECHNICAL ANALYSIS & CHART ENGINE ==================
def analyze_technicals_and_plot(symbol, chart_path="/tmp/chart.png"):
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

    close_5d_ago = float(df_d["Close"].iloc[-6])
    runup_5d_pct = ((cmp - close_5d_ago) / close_5d_ago) * 100.0
    gap_up_pct = ((float(last["Open"]) - float(prev["Close"])) / float(prev["Close"])) * 100.0

    avg_vol_20 = float(df_d["Volume"].iloc[-21:-1].mean())
    vol_ratio = float(last["Volume"]) / avg_vol_20 if avg_vol_20 > 0 else 1.0
    avg_daily_turnover_cr = (avg_vol_20 * cmp) / 1e7

    mcap_cr = None
    try:
        fast_mcap = tk.fast_info.get("market_cap")
        if fast_mcap:
            mcap_cr = round(fast_mcap / 1e7, 1)
    except Exception:
        pass

    vwap_15m = None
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
    elif cmp > ema20 and ema20 > ema50:
        structure = "Bullish Uptrend (Above 20 & 50 EMA)"
    elif abs(cmp - sup_20) / cmp < 0.03:
        structure = "Near 20-Day Support Zone"
    elif cmp < ema50:
        structure = "Below 50 EMA (Downtrend / Reversal Watch)"
    else:
        structure = "Sideways Consolidation"

    suggested_sl = round(max(sup_20 * 0.99, cmp - 1.5 * atr14), 2)
    risk = max(cmp - suggested_sl, atr14)
    suggested_t1 = round(cmp + 1.8 * risk, 2)
    suggested_t2 = round(max(res_60, cmp + 3.0 * risk), 2)

    plot_df = df_d.iloc[-65:].copy()
    apds = [
        mpf.make_addplot(plot_df["EMA20"], color="#2563eb", width=1.2),
        mpf.make_addplot(plot_df["EMA50"], color="#ea580c", width=1.2),
    ]
    hlines = dict(
        hlines=[res_20, sup_20, suggested_sl, suggested_t1],
        colors=["#dc2626", "#16a34a", "#7f1d1d", "#059669"],
        linestyle=["--", "--", ":", "-."],
        linewidths=[1.0, 1.0, 1.1, 1.1],
    )
    mc = mpf.make_marketcolors(up="#16a34a", down="#dc2626", inherit=True)
    style = mpf.make_mpf_style(marketcolors=mc, gridstyle=":", facecolor="#ffffff")

    title = (
        f"{symbol} | CMP: Rs.{cmp:.2f} | 5D: {runup_5d_pct:+.1f}% | "
        f"Vol: {vol_ratio:.1f}x | EMA20(Blue) EMA50(Orange)"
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
        "runup_5d_pct": round(runup_5d_pct, 2),
        "gap_up_pct": round(gap_up_pct, 2),
        "vol_ratio": round(vol_ratio, 2),
        "avg_turnover_cr": round(avg_daily_turnover_cr, 2),
        "structure": structure,
        "base_sl": suggested_sl,
        "base_t1": suggested_t1,
        "base_t2": suggested_t2,
    }


# ================== GEMINI AI ANALYZER (NATIVE AQ. + AIza HEADER FIX) ==================
def call_gemini(prompt, expect_json=True):
    """Calls native generativelanguage.googleapis.com with x-goog-api-key header (works for AQ. keys)."""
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

    # Try active free-tier models directly on Gemini Developer API (never Vertex AI)
    for model_name in GEMINI_MODELS:
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model_name}:generateContent"
        try:
            r = requests.post(url, headers=headers, json=payload, timeout=40)
            if r.status_code == 200:
                data = r.json()
                txt = data["candidates"][0]["content"]["parts"][0]["text"].strip()
                if expect_json:
                    txt = re.sub(r"^```json\s*|\s*```$", "", txt, flags=re.IGNORECASE).strip()
                    return json.loads(txt)
                return txt
            else:
                LAST_GEMINI_ERROR = f"{model_name} HTTP {r.status_code}: {r.text[:160]}"
                print(f"Gemini error: {LAST_GEMINI_ERROR}")
        except Exception as e:
            LAST_GEMINI_ERROR = f"{model_name} err: {str(e)[:120]}"
            print(f"Gemini exception: {LAST_GEMINI_ERROR}")

    # Auto-discover any available generateContent flash model for this key
    try:
        rm = requests.get("https://generativelanguage.googleapis.com/v1beta/models", headers=headers, timeout=15)
        if rm.status_code == 200:
            for m in rm.json().get("models", []):
                mname = m.get("name", "").replace("models/", "")
                methods = m.get("supportedGenerationMethods", [])
                if "generateContent" in methods and "flash" in mname.lower() and mname not in GEMINI_MODELS:
                    r = requests.post(
                        f"https://generativelanguage.googleapis.com/v1beta/models/{mname}:generateContent",
                        headers=headers,
                        json=payload,
                        timeout=40,
                    )
                    if r.status_code == 200:
                        txt = r.json()["candidates"][0]["content"]["parts"][0]["text"].strip()
                        if expect_json:
                            txt = re.sub(r"^```json\s*|\s*```$", "", txt, flags=re.IGNORECASE).strip()
                            return json.loads(txt)
                        return txt
    except Exception as e:
        print(f"Model discovery warning: {e}")

    return None


def analyze_filing_with_ai(meta, headline, pdf_text, tech):
    prompt = f"""
You are a senior Indian Equity Momentum & Price Action Analyst tracking Nifty 500 & F&O stocks.
Analyze the corporate announcement PDF and exact technical data strictly using these rules:

STOCK: {meta['symbol']} ({meta['name']}) | F&O: {meta['is_fno']} | Nifty500: {meta['is_n500']}
HEADLINE: {headline}
TECHNICAL DATA: {json.dumps(tech)}
PDF EXCERPT:
{pdf_text[:9000] if pdf_text else "PDF text unavailable; rely strictly on headline."}

STRICT FILTERING RULES:
1. CATALYST CHECK:
   - Tier-1: Firm New Order Win, USFDA/Regulatory Approval, Commercial Production Started, Strategic Acquisition/Partnership, Major Earnings Surprise.
   - Tier-2: Open-Market Promoter Buying (STRICTLY REJECT off-market/inter-se family transfers!), Preferential Warrants to Promoters/Quality Institutions, Credit Rating Upgrade, Main Board Migration.
   - If routine/procedural/MoU without firm value/off-market transfer -> set "pass_alert": false.
2. ORDER QUALITY CHECK (if Order/Contract):
   - Distinguish FIRM ORDER vs MoU/LoI. Flag weak private clients vs Govt/PSU/Bluechip clients.
   - Compare Order Value vs Market Cap ({tech.get('mcap_cr')} Cr). Is it >= 10% of Market Cap? Check execution timeline (1 yr = high immediate momentum; 5+ yrs = slower).
3. RISK WARNINGS:
   - If 5-day run-up > 15% ({tech['runup_5d_pct']}%), warn about "Insider Pre-Runup / Sell on News Risk".
   - If Gap-up > 5% ({tech['gap_up_pct']}%), warn "Do NOT chase at 9:15; wait for 15-min candle high or VWAP retest".
   - If avg daily turnover < 5 Cr ({tech['avg_turnover_cr']} Cr), flag Low Liquidity.
4. TRADE CLASSIFICATION:
   - INTRADAY: Short-term catalyst / sudden spike + 15-min VWAP setup.
   - SWING (3-15 days): Major Firm Order (10%+ Mcap), USFDA, Earnings breakout + Daily S/R breakout.
   - POSITIONAL (1-3 months): Commercial Production Started, Capacity Expansion, Consistent Promoter Open-Market Buying, Warrants.

Return ONLY valid JSON with these exact keys:
{{
  "pass_alert": true or false,
  "sentiment": "STRONG POSITIVE" | "POSITIVE" | "NEGATIVE" | "STRONG NEGATIVE" | "NEUTRAL",
  "score": 1 to 10 (number),
  "category": "Order Win / USFDA / Production / Promoter Buy / M&A / Warrants / Results / Other",
  "firm_order_or_mou": "Firm Order / MoU-LoI / N/A",
  "order_impact": "Short summary of order value vs mcap & execution years, or N/A",
  "trade_type": "INTRADAY" | "SWING" | "POSITIONAL" | "AVOID",
  "entry_zone": "Exact Rs range & trigger condition",
  "stop_loss": "Exact Rs level & technical reason",
  "target_1": "Exact Rs level",
  "target_2": "Exact Rs level",
  "risk_reward": "e.g. 1:2.4",
  "warnings": ["List any insider run-up, gap-up, MoU, or liquidity warnings"],
  "summary_tanglish": "3 crisp bullet points in simple Tanglish explaining why this matters and chart setup"
}}
"""
    return call_gemini(prompt, expect_json=True)


# ================== MODE 0: SELF-TEST MODE ==================
def run_test_mode():
    print("Running Self-Test Mode...")
    now = datetime.now(IST)
    universe = get_universe_map(force_refresh=False)
    fno_cnt = sum(1 for v in universe.values() if v.get("is_fno"))

    filings, stats = fetch_all_announcements(
        universe,
        (now - timedelta(days=2)).strftime("%Y%m%d"),
        now.strftime("%Y%m%d"),
        max_pages=1,
    )
    total_raw = stats["nse_rss"] + stats["bse_rss"] + stats["bse_api"]
    ai_ping = call_gemini("Reply in 1 short Tanglish line: AI Momentum Bot connected and ready!", expect_json=False)
    ai_status = ai_ping if ai_ping else f"FAILED ({LAST_GEMINI_ERROR})"

    chart_file = "/tmp/test_chart.png"
    tech = analyze_technicals_and_plot("RELIANCE", chart_path=chart_file)

    all_ok = len(universe) > 100 and bool(ai_ping) and bool(tech) and total_raw > 0
    header = "✅ <b>Nse500_live_news_bot — ALL SYSTEMS PASS</b>" if all_ok else "⚠️ <b>Nse500_live_news_bot — CHECK STATUS</b>"

    msg = (
        f"{header}\n\n"
        f"• <b>Time (IST):</b> {now.strftime('%d %b %Y, %I:%M %p')}\n"
        f"• <b>Nifty 500 + F&amp;O Mapped:</b> {len(universe)} stocks (F&amp;O: {fno_cnt})\n"
        f"• <b>Feeds Checked:</b> NSE RSS: {stats['nse_rss']} | BSE RSS: {stats['bse_rss']} | BSE API: {stats['bse_api']} (Matched: {len(filings)})\n"
        f"• <b>Gemini AI Status:</b> {esc(ai_status)}\n"
        f"• <b>Sample Chart (RELIANCE):</b> CMP ₹{tech['cmp'] if tech else 'Error'} | {esc(tech['structure'] if tech else '')}"
    )
    if tech and os.path.exists(chart_file):
        send_telegram_photo(chart_file, msg)
    else:
        send_telegram_text(msg)
    print("Self-Test completed.")


# ================== MODE 1: LIVE & AFTER-MARKET ==================
def run_live_mode():
    now = datetime.now(IST)
    today_str = now.strftime("%Y%m%d")
    prev_str = (now - timedelta(days=1)).strftime("%Y%m%d")

    universe = get_universe_map()
    if not universe:
        print("Universe map empty! Exiting.")
        return

    db = load_json(DB_FILE, {"sent_ids": [], "daily_log": []})
    sent_set = set(db.get("sent_ids", []))
    daily_log = db.get("daily_log", [])

    filings, _ = fetch_all_announcements(universe, prev_str, today_str, max_pages=3)
    alerts_sent = 0

    for f in filings:
        fid = f["id"]
        if fid in sent_set:
            continue

        headline = f["headline"]
        category = f["category"]
        meta = f["meta"]

        if not is_relevant_headline(headline, category):
            sent_set.add(fid)
            continue

        print(f"Analyzing [{meta['symbol']}] ({f['source']}): {headline[:80]}")
        chart_file = f"/tmp/{meta['symbol']}.png"
        tech = analyze_technicals_and_plot(meta["symbol"], chart_path=chart_file)
        if not tech:
            sent_set.add(fid)
            continue

        pdf_text, pdf_url = extract_pdf_text(f["pdf_url"])
        ai = analyze_filing_with_ai(meta, headline, pdf_text, tech)
        sent_set.add(fid)

        if not ai or not ai.get("pass_alert") or ai.get("score", 0) < 6.5:
            continue

        tag = "F&O + Nifty 500" if meta["is_fno"] else "Nifty 500"
        icon = "🟢" if "POSITIVE" in str(ai.get("sentiment", "")) else "🔴"
        warn_txt = "\n".join([f"⚠️ {esc(w)}" for w in ai.get("warnings", [])]) or "✅ No major red flags"

        msg = (
            f"{icon} <b>AI MOMENTUM ALERT: {esc(meta['symbol'])}</b> ({esc(tag)})\n"
            f"<b>Bias:</b> {esc(ai.get('sentiment'))} | <b>Score:</b> {esc(ai.get('score'))}/10\n"
            f"<b>Catalyst:</b> {esc(ai.get('category'))} ({esc(ai.get('firm_order_or_mou', 'N/A'))})\n"
            f"<b>Order/Impact:</b> {esc(ai.get('order_impact', 'N/A'))}\n"
            f"<b>Source/Time:</b> {esc(f['source'])} | {esc(f['time'])}\n\n"
            f"📊 <b>Chart Setup:</b> {esc(tech['structure'])}\n"
            f"CMP: ₹{tech['cmp']} | Mcap: ₹{tech['mcap_cr']} Cr | 5D: {tech['runup_5d_pct']:+.1f}% | Vol: {tech['vol_ratio']}x\n\n"
            f"🎯 <b>Trade Type:</b> <b>{esc(ai.get('trade_type'))}</b>\n"
            f"• <b>Entry Zone:</b> {esc(ai.get('entry_zone'))}\n"
            f"• <b>Stop-Loss:</b> {esc(ai.get('stop_loss'))}\n"
            f"• <b>Targets:</b> T1: {esc(ai.get('target_1'))} | T2: {esc(ai.get('target_2'))}\n"
            f"• <b>Risk-Reward:</b> {esc(ai.get('risk_reward'))}\n\n"
            f"🧠 <b>AI Notes:</b>\n{esc(ai.get('summary_tanglish', ''))}\n\n"
            f"<b>Filters Check:</b>\n{warn_txt}\n"
            f"📄 <a href=\"{pdf_url}\">Original Exchange Filing PDF</a>"
        )

        if os.path.exists(chart_file):
            send_telegram_photo(chart_file, msg)
        else:
            send_telegram_text(msg)

        daily_log.append({
            "date": now.strftime("%Y-%m-%d"),
            "time": f["time"],
            "symbol": meta["symbol"],
            "is_fno": meta["is_fno"],
            "sentiment": ai.get("sentiment"),
            "score": ai.get("score"),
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

    db["sent_ids"] = list(sent_set)[-1500:]
    db["daily_log"] = daily_log[-60:]
    save_json(DB_FILE, db)
    print(f"Live run complete. Alerts sent: {alerts_sent}")


# ================== MODE 2: DAILY PRE-MARKET (8:30 AM) ==================
def run_premarket_mode():
    now = datetime.now(IST)
    db = load_json(DB_FILE, {"sent_ids": [], "daily_log": []})
    recent_dates = {(now - timedelta(days=i)).strftime("%Y-%m-%d") for i in range(4)}
    items = [x for x in db.get("daily_log", []) if x.get("date") in recent_dates]

    if not items:
        send_telegram_text(
            f"🌅 <b>PRE-MARKET BRIEF ({now.strftime('%d %b %Y')})</b>\n\n"
            "Nifty 500 &amp; F&amp;O-la netru/inru kaalai high-impact corporate catalyst filings ethuvum trigger aagala. "
            "Technical watchlist follow pannunga."
        )
        return

    prompt = f"""
You are an Indian Market Pre-Open Strategist. Today is {now.strftime('%d %b %Y')}.
Based on these recent Nifty 500 & F&O verified catalyst alerts, prepare a crisp morning briefing in Tanglish + English:
{json.dumps(items, indent=2)}

Include:
1. Top Positive Momentum Picks (Rank by score, F&O tag, Entry trigger & Gap-up caution)
2. Negative / Short Watchlist (if any negative filings)
3. Exact 9:15 AM execution rule (First 15-min candle / VWAP discipline).
Keep it clean, under 350 words. Use plain text with emojis and bullet points.
"""
    report = call_gemini(prompt, expect_json=False)
    if report:
        send_telegram_text(f"🌅 <b>DAILY PRE-MARKET AI BRIEF ({now.strftime('%d %b %Y')})</b>\n\n{esc(report)}")


# ================== MODE 3: SUNDAY WEEKEND DIGEST ==================
def run_weekend_mode():
    now = datetime.now(IST)
    fri_str = (now - timedelta(days=2)).strftime("%Y%m%d")
    sun_str = now.strftime("%Y%m%d")
    universe = get_universe_map()

    filings, _ = fetch_all_announcements(universe, fri_str, sun_str, max_pages=6)
    weekend_hits = []
    for f in filings:
        if is_relevant_headline(f["headline"], f["category"]):
            meta = f["meta"]
            weekend_hits.append({
                "symbol": meta["symbol"],
                "tag": "F&O" if meta["is_fno"] else "Nifty 500",
                "source": f["source"],
                "time": f["time"],
                "headline": f["headline"][:180],
            })

    if not weekend_hits:
        send_telegram_text(
            f"📅 <b>SUNDAY WEEKEND DIGEST ({fri_str} to {sun_str})</b>\n\n"
            "Indha weekend Nifty 500 &amp; F&amp;O stocks-la periya Order Win / Approval / M&amp;A filings ethuvum varala."
        )
        return

    prompt = f"""
You are a Senior Swing & Momentum Strategist preparing a Sunday Night Digest for Monday Morning Indian Market.
Here are all Nifty 500 & F&O filings from Friday close to Sunday night ({fri_str} to {sun_str}):
{json.dumps(weekend_hits[:35], indent=2)}

Create a structured report in Tanglish + English:
1. Top 5 High-Impact Positive Catalysts for Monday (Order wins, USFDA, Production, Warrants, Results) — mark [F&O] vs [Nifty 500].
2. Major Negative / Caution Filings (if any).
3. Monday 9:15 AM Watchlist Strategy (Swing vs Intraday separation + Gap-up trap warning).
Keep it crisp and scannable using plain text + emojis. Do not invent prices.
"""
    digest = call_gemini(prompt, expect_json=False)
    if digest:
        send_telegram_text(f"📅 <b>SUNDAY WEEKEND AI ANALYSIS (Fri → Sun)</b>\n\n{esc(digest)}")


if __name__ == "__main__":
    mode = sys.argv[1].lower() if len(sys.argv) > 1 else "live"
    print(f"Running Momentum Bot in mode: {mode}")
    if mode == "test":
        run_test_mode()
    elif mode == "premarket":
        run_premarket_mode()
    elif mode == "weekend":
        run_weekend_mode()
    else:
        run_live_mode()