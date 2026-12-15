#!/usr/bin/env python3
"""
radar.py - Beschwerde-Radar für den Apify Store

Lädt einmal pro Woche den öffentlichen Apify-Katalog (rund 120.000 Actors),
vergleicht ihn mit dem letzten Lauf und meldet drei Signale:

  1. Neue Kritik: Bewertungen mit 1-3 Sternen bei gefragten Actors
  2. Neulinge mit Zug: jünger als 90 Tage, aber schon viele Nutzer, dazu die
     Konkurrenz in ihrer Nische. "Früh" heißt: kaum andere Anbieter.
  3. Marktführer, deren Bewertung fällt

Bereiche, die Apify als überfüllt einstuft, Personendaten und Ziele mit
Login- oder Abo-Pflicht blendet es aus. Schwellen und Listen stehen unten.

Start:    python3 radar.py
Braucht:  Python 3.8+ (keine Zusatzpakete, kein Apify-Konto)
Ergebnis: bericht.md, berichte/JJJJ-MM-TT.md und der Stand in daten/stand.json.
          Den Stand nicht löschen: Er ist der Vergleich mit dem letzten Lauf.
"""

import argparse
import json
import os
import re
import ssl
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone

# --- Schwellen ----------------------------------------------------------------
KRITIK_MIN_NUTZER = 200        # Nutzer/Monat, ab denen neue Kritik zählt
KRITIK_MAX_STERNE = 3          # 1-3 Sterne gelten als Kritik
ERSTLAUF_TAGE = 30             # erster Lauf: Kritik der letzten 30 Tage zeigen
NEULING_MAX_TAGE = 90          # Neuling = jünger als 90 Tage ...
NEULING_MIN_NUTZER = 100       # ... mit mindestens 100 Nutzern/Monat
FUEHRER_MIN_NUTZER = 500       # Marktführer ab 500 Nutzern/Monat
FUEHRER_MIN_BEWERTUNGEN = 5
FUEHRER_FALL = 0.15            # Bewertung um mindestens 0,15 Sterne gefallen ...
FUEHRER_VERGLEICH_TAGE = 28    # ... gegenüber dem Stand von vor etwa 4 Wochen
KONKURRENZ_MIN_NUTZER = 20     # andere Actors einer Nische zählen ab 20 Nutzern/Monat
FRUEH_MAX_ANBIETER = 2         # frühe Nische: höchstens 2 andere Anbieter ...
FRUEH_MAX_FUEHRER = 500        # ... und keiner davon mit mehr als 500 Nutzern/Monat

# --- Ausblenden (Treffer in Titel oder Name, Groß-/Kleinschreibung egal) ------
# Bereiche, die Apify im Blog vom 19.11.2026 als überfüllt nennt
UEBERFUELLT = [
    r"facebook", r"\bfb\b", r"instagram", r"\binsta\b", r"tik ?tok", r"youtube", r"\byt\b",
    r"linkedin", r"twitter", r"\btweets?\b", r"x\.com",
    r"\bx (?:posts?|profiles?|scraper|followers|search|tweets?)\b",
    # Threads gehört zu Meta, gleiche Lage wie Instagram und Facebook
    r"(?<!reddit )(?<!forum )\bthreads (?:scraper|posts?|profiles?|search|keyword|hashtag|replies|comments|followers|api)\b",
    r"threads\.net",
    r"google", r"\bmaps?\b", r"\bserp\b",
    r"shopify", r"classifieds?", r"kleinanzeigen", r"craigslist", r"marketplace", r"vinted",
    r"\bolx\b", r"gumtree", r"leboncoin", r"wallapop", r"subito", r"avito",
    r"vehicles?", r"\bcars?\b", r"auto ?parts", r"autoscout", r"mobile\.de", r"autotrader",
    r"app ?store", r"play store", r"github",
    r"company regist", r"business regist", r"business entit", r"company data", r"\bkyb\b",
    r"handelsregister", r"companies house", r"opencorporates", r"filings", r"\bedgar\b",
    r"\besg\b", r"compliance",
    r"yellow ?pages", r"gelbe seiten",
    r"\bnews\b", r"\bstocks?\b", r"stock market", r"finance", r"financial", r"tradingview",
    r"crypto", r"forex", r"website change", r"change (?:monitor|detect)", r"page monitor",
]
# Personendaten und Lead-Listen (DSGVO, UWG)
PERSONENDATEN = [
    r"e-?mails?", r"\bphones?\b", r"phone numbers?", r"whatsapp",
    r"numbers? (?:validator|lookup|finder|check)", r"contacts?", r"kontakt", r"\bleads?\b",
    r"prospect", r"people (?:search|finder|data)", r"skip ?trac", r"whitepages", r"spokeo",
    r"apollo", r"zoominfo", r"lusha", r"rocketreach", r"hunter\.io", r"decision makers?",
    r"employees?", r"mitarbeiter", r"followers", r"influencers?",
]
# Ziele mit Login- oder Abo-Pflicht
LOGIN_ODER_ABO = [
    r"semrush", r"ahrefs", r"similarweb", r"spyfu", r"\bmoz\b", r"keepa", r"amazon reviews?",
    r"glassdoor", r"onlyfans", r"patreon", r"discord", r"tinder", r"bumble", r"snapchat",
]

# --- Technik ------------------------------------------------------------------
STORE_API = "https://api.apify.com/v2/store"
ACTOR_API = "https://api.apify.com/v2/acts/"
# Interne, undokumentierte Schnittstelle der Apify-Website für Rezensionstexte.
# Ist sie nicht erreichbar, rechnet das Radar die Sterne neuer Bewertungen
# aus den öffentlichen Zahlen aus.
REZENSIONEN_API = "https://apify.com/api/actor-text-reviews?actorId="
SEITENGROESSE = 1000
PAUSE_SEK = 0.3
PARALLEL = 4
USER_AGENT = "beschwerde-radar/1.0 (Marktforschung, einmal pro Woche)"
MAX_KRITIK = 25
MAX_NEULINGE = 100
MAX_FUEHRER = 25
MAX_BERICHT_ZEICHEN = 60000

BEREICHE = [
    ("überfüllt", re.compile("|".join(UEBERFUELLT), re.I)),
    ("Personendaten", re.compile("|".join(PERSONENDATEN), re.I)),
    ("Login/Abo", re.compile("|".join(LOGIN_ODER_ABO), re.I)),
]

# Wörter, die nichts über die Nische sagen (für die Konkurrenz-Suche)
FUELLWOERTER = set("""
scraper scrapers scraping api apis extractor extract tool tools pro fast bulk free best damn the
and for with without no login from only all in one to of by an any your data new advanced ultimate
cheap cheapest actor mcp ai product products listing listings post posts profile profiles result
results item items detail details info full complete easy simple smart lite plus
""".split())
TRENNER = re.compile(r"\s[—–-]\s|[:|·(\[]")


# --- Netz ---------------------------------------------------------------------

def _ssl_kontext():
    try:
        return ssl.create_default_context()
    except Exception:
        return None


SSL = _ssl_kontext()


def ist_ssl_fehler(e):
    return isinstance(e, ssl.SSLError) or isinstance(getattr(e, "reason", None), ssl.SSLError)


def hole_json(url, versuche=3):
    fehler = None
    for i in range(versuche):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=60, context=SSL) as antwort:
                return json.loads(antwort.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            fehler = e
            if e.code not in (429, 500, 502, 503, 504):
                raise
        except Exception as e:
            if ist_ssl_fehler(e):
                raise
            fehler = e
        time.sleep(2 * (i + 1))
    raise fehler


def parallel(funktion, liste):
    """Wendet funktion auf alle Einträge an (4 gleichzeitig). Fehler ergeben None."""
    def sicher(x):
        try:
            return funktion(x)
        except Exception:
            return None
    if not liste:
        return []
    with ThreadPoolExecutor(max_workers=PARALLEL) as ex:
        return list(ex.map(sicher, liste))


# --- Hilfen -------------------------------------------------------------------

def zahl(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return 0.0


def datum(wert):
    if not wert:
        return None
    try:
        return date.fromisoformat(str(wert)[:10])
    except ValueError:
        return None


def zahl_text(x):
    return "{:,}".format(int(round(x))).replace(",", ".")


def komma(x, stellen=2):
    return ("{:.%df}" % stellen).format(x).replace(".", ",")


def usd(x):
    if x >= 100:
        return "%d $" % round(x)
    s = komma(x, 2)
    if s.endswith(",00"):
        s = s[:-3]
    return s + " $"


def tag_text(d):
    return d.strftime("%d.%m.%Y")


def sauber(text, laenge):
    """Kürzt fremden Text und entschärft ihn für Markdown in GitHub."""
    t = " ".join(str(text or "").split())
    if len(t) > laenge:
        t = t[:laenge - 1].rstrip() + "…"
    return (t.replace("<", "&lt;").replace("|", "/").replace("![", "!​[")
             .replace("@", "@​"))          # keine GitHub-Erwähnungen auslösen


def titel_text(t):
    return sauber(t, 60).replace("[", "(").replace("]", ")")


def preis_text(info):
    modell = info.get("pricingModel")
    if modell == "PAY_PER_EVENT":
        events = ((info.get("pricingPerEvent") or {}).get("actorChargeEvents")) or {}
        werte = [e for e in events.values() if isinstance(e, dict)]
        auswahl = ([e for e in werte if e.get("isPrimaryEvent")]
                   or [e for e in werte if not e.get("isOneTimeEvent")] or werte)
        if auswahl:
            e = auswahl[0]
            p = e.get("eventPriceUsd")
            if p is None:
                p = ((e.get("eventTieredPricingUsd") or {}).get("FREE") or {}).get("tieredEventPriceUsd")
            if p is not None:
                titel = sauber(e.get("eventTitle") or "", 30)
                return "%s pro 1.000%s" % (usd(zahl(p) * 1000), " (%s)" % titel if titel else "")
        return "pro Ereignis"
    if modell == "PRICE_PER_DATASET_ITEM" and info.get("pricePerUnitUsd") is not None:
        return "%s pro 1.000 Ergebnisse" % usd(zahl(info["pricePerUnitUsd"]) * 1000)
    if modell == "FLAT_PRICE_PER_MONTH" and info.get("pricePerUnitUsd") is not None:
        return "%s pro Monat" % usd(zahl(info["pricePerUnitUsd"]))
    if modell == "FREE":
        return "nur Rechenzeit"
    return "–"


# --- Katalog ------------------------------------------------------------------

def kompakt(it):
    aid = it.get("id")
    if not aid:
        return None
    s = it.get("stats") or {}
    user, name = it.get("username") or "", it.get("name") or ""
    titel = (it.get("title") or name).strip()
    rc = int(zahl(s.get("actorReviewCount")))
    r, m = s.get("actorReviewRating"), s.get("totalUsers30Days")
    return {
        "id": aid,
        "slug": user + "/" + name,
        "titel": titel,
        "u": int(zahl(s.get("totalUsers"))),
        "m": int(zahl(m)) if m is not None else None,
        "r": round(zahl(r), 3) if (r is not None and rc > 0) else None,
        "rc": rc,
        "preis": preis_text(it.get("currentPricingInfo") or {}),
        "suchtext": (titel + " " + name.replace("-", " ").replace("_", " ")).lower(),
    }


def lade_katalog():
    """Lädt alle Seiten des Katalogs. Behalten werden nur Actors mit nennenswerter
    Nutzung (mind. 30 Nutzer insgesamt oder 20 im Monat), der Rest wird gezählt."""
    behalten, gesehen = [], set()
    offset, gesamt, problem = 0, None, None
    for seite in range(1, 501):
        url = STORE_API + "?" + urllib.parse.urlencode({"limit": SEITENGROESSE, "offset": offset})
        try:
            daten = hole_json(url).get("data") or {}
        except Exception as e:
            if ist_ssl_fehler(e):
                raise
            problem = "Abbruch bei Position %s: %s" % (zahl_text(offset), e)
            break
        items = daten.get("items") or []
        if gesamt is None and daten.get("total"):
            gesamt = int(daten["total"])
        for it in items:
            a = kompakt(it)
            if not a or a["id"] in gesehen:
                continue
            gesehen.add(a["id"])
            if a["u"] >= 30 or (a["m"] or 0) >= 20:
                behalten.append(a)
        offset += len(items)
        if seite % 20 == 0:
            print("  %s von %s Actors geladen" % (zahl_text(offset), zahl_text(gesamt) if gesamt else "?"), flush=True)
        if not items or (gesamt and offset >= gesamt):
            break
        time.sleep(PAUSE_SEK)
    return behalten, len(gesehen), gesamt, problem


def bereich(a):
    for name, muster in BEREICHE:
        if muster.search(a["suchtext"]):
            return name
    return None


def monatsnutzer(a, vorher, tage):
    """Nutzer im letzten Monat. Fehlt die Zahl bei Apify, wird sie aus dem
    Zuwachs der Gesamtnutzer seit dem letzten Lauf geschätzt."""
    if a["m"] is not None:
        return a["m"], False
    if vorher and tage and tage >= 5:
        return max(0, int(round((a["u"] - vorher[0]) * 30.0 / tage))), True
    return None, False


def hole_erstellt(aid):
    time.sleep(0.1)
    daten = hole_json(ACTOR_API + urllib.parse.quote(aid, safe=""), versuche=2).get("data") or {}
    return (daten.get("createdAt") or "")[:10] or None


class Rezensionen:
    """Holt Rezensionstexte und schaltet sich nach 5 Fehlern in Folge für den Lauf ab."""

    def __init__(self):
        self.lock = threading.Lock()
        self.anfragen = self.erfolge = self.fehler_in_folge = 0
        self.aus = False

    def hole(self, aid):
        with self.lock:
            if self.aus:
                return None
            self.anfragen += 1
        time.sleep(0.1)
        try:
            daten = hole_json(REZENSIONEN_API + urllib.parse.quote(aid, safe=""), versuche=2)
            liste = (daten.get("json") or {}).get("textReviews")
            if not isinstance(liste, list):
                raise ValueError("unerwartetes Format")
        except Exception:
            with self.lock:
                self.fehler_in_folge += 1
                if self.fehler_in_folge >= 5:
                    self.aus = True
            return None
        with self.lock:
            self.erfolge += 1
            self.fehler_in_folge = 0
        return liste

    def status(self):
        if self.anfragen == 0:
            return None
        if self.erfolge == 0:
            return "nicht abrufbar, neue Bewertungen nur rechnerisch"
        if self.aus or self.erfolge < self.anfragen:
            return "teilweise abrufbar"
        return "abrufbar"


# --- Signale ------------------------------------------------------------------

def finde_kritik(pool, stand, heute, vorher_datum, rez):
    auftraege = []
    for a in pool:
        if (a["mn"] or 0) < KRITIK_MIN_NUTZER or a["rc"] == 0:
            continue
        v = a["vorher"]
        if v is None:                                   # erster Lauf oder neu im Stand
            auftraege.append((a, heute - timedelta(days=ERSTLAUF_TAGE)))
        elif a["rc"] > v[3]:                            # neue Bewertungen seit dem letzten Lauf
            auftraege.append((a, (vorher_datum or heute) - timedelta(days=3)))
    print("  Rezensionen für %d Actors ..." % len(auftraege), flush=True)
    listen = parallel(lambda paar: rez.hole(paar[0]["id"]), auftraege)

    funde = []
    for (a, ab), liste in zip(auftraege, listen):
        neue = []
        for rv in liste or []:
            if not isinstance(rv, dict):
                continue
            try:
                sterne = int(rv.get("rating") or 0)
            except (TypeError, ValueError):
                continue
            tag = datum(rv.get("createdAt"))
            rid = str(rv.get("_id") or "%s-%s" % (a["id"], rv.get("createdAt")))
            if 1 <= sterne <= KRITIK_MAX_STERNE and tag and tag >= ab and rid not in stand["gemeldet"]:
                neue.append({"id": rid, "sterne": sterne, "datum": tag, "text": rv.get("textReview") or ""})
        neue.sort(key=lambda x: x["datum"], reverse=True)
        v = a["vorher"]
        eintrag = None
        if neue:
            eintrag = {"rezensionen": neue, "rechnerisch": None}
        elif v is not None and a["rc"] > v[3] and a["r"] is not None:
            # Keine passende Textrezension: Sterne der neuen Bewertungen ausrechnen
            schnitt = (a["r"] * a["rc"] - (v[2] or 0.0) * v[3]) / (a["rc"] - v[3])
            if schnitt <= KRITIK_MAX_STERNE + 0.25:
                eintrag = {"rezensionen": [], "rechnerisch": max(1.0, min(5.0, schnitt))}
        if eintrag:
            eintrag.update({"actor": a, "vorher_r": v[2] if v else None, "vorher_rc": v[3] if v else 0})
            funde.append(eintrag)
    funde.sort(key=lambda e: -(e["actor"]["mn"] or 0))
    return funde


def finde_neulinge(pool, stand, heute):
    kand = [a for a in pool if (a["mn"] or 0) >= NEULING_MIN_NUTZER and a["u"] > 0
            and a["mn"] / float(a["u"]) >= 0.25]
    fehlen = [a for a in kand if a["id"] not in stand["erstellt"]]
    print("  Erstellungsdatum für %d Actors ..." % len(fehlen), flush=True)
    for a, wert in zip(fehlen, parallel(lambda a: hole_erstellt(a["id"]), fehlen)):
        if wert:
            stand["erstellt"][a["id"]] = wert
    funde = []
    for a in kand:
        tag = datum(stand["erstellt"].get(a["id"]))
        if not tag:
            continue
        alter = (heute - tag).days
        if alter <= NEULING_MAX_TAGE:
            funde.append({
                "actor": a,
                "alter": alter,
                "zuwachs": a["u"] - a["vorher"][0] if a["vorher"] else None,
                "neu": a["id"] not in stand["neulinge"],
            })
    funde.sort(key=lambda e: -(e["actor"]["mn"] or 0))
    return funde


def nischen_begriffe(titel):
    """Kernbegriffe der Nische aus dem Titel. Beispiel:
    'Audio Transcription - Video to Text' -> (['audio', 'transc'], 'audio transcription')"""
    begriffe, suche = [], []
    for wort in re.findall(r"[a-z0-9]+", TRENNER.split(titel)[0].lower()):
        if wort in FUELLWOERTER or len(wort) < 3 or wort.isdigit():
            continue
        suche.append(wort)
        if len(wort) > 3 and wort.endswith("s") and not wort.endswith("ss"):
            wort = wort[:-1]
        if wort[:6] not in begriffe:
            begriffe.append(wort[:6])
    return begriffe[:4], " ".join(suche[:4])


def passt(begriffe, text):
    """Gehört ein Actor zur Nische? Mindestens die Hälfte der Begriffe muss vorkommen."""
    noetig = max(1, (len(begriffe) + 1) // 2)
    return sum(1 for b in begriffe if re.search(r"\b" + re.escape(b), text)) >= noetig


def finde_konkurrenz(neulinge, nutzer_je_id):
    """Zählt pro Neuling die anderen Actors seiner Nische (über die Apify-Suche)
    und markiert frühe Nischen. Frühe Nischen stehen danach oben."""
    def pruefe(e):
        a = e["actor"]
        begriffe, suche = nischen_begriffe(a["titel"])
        if not begriffe:
            return None
        time.sleep(0.1)
        url = STORE_API + "?" + urllib.parse.urlencode({"search": suche, "limit": 100})
        daten = hole_json(url, versuche=2).get("data") or {}
        andere = []
        for it in daten.get("items") or []:
            k = kompakt(it)
            if not k or k["id"] == a["id"] or bereich(k) or not passt(begriffe, k["suchtext"]):
                continue
            n = nutzer_je_id.get(k["id"])
            if n is None:
                n = k["m"] or 0
            if n >= KONKURRENZ_MIN_NUTZER:
                andere.append(n)
        andere.sort(reverse=True)
        return {"anzahl": len(andere), "groesster": andere[0] if andere else 0}

    print("  Konkurrenz für %d Neulinge ..." % len(neulinge), flush=True)
    for e, k in zip(neulinge, parallel(pruefe, neulinge)):
        e["konkurrenz"] = k
        e["frueh"] = (bool(k) and k["anzahl"] <= FRUEH_MAX_ANBIETER and k["groesster"] <= FRUEH_MAX_FUEHRER
                      and not e["actor"]["slug"].startswith("apify/"))   # wo Apify selbst baut, ist nichts früh
    neulinge.sort(key=lambda e: (not e["frueh"], -(e["actor"]["mn"] or 0)))


def finde_fuehrer(pool, stand, heute):
    ziel = heute - timedelta(days=FUEHRER_VERGLEICH_TAGE)
    funde, hat_verlauf = [], False
    for a in pool:
        if (a["mn"] or 0) < FUEHRER_MIN_NUTZER or a["rc"] < FUEHRER_MIN_BEWERTUNGEN or a["r"] is None:
            continue
        bester = None
        for eintrag in stand["verlauf"].get(a["id"]) or []:
            tag = datum(eintrag[0])
            if not tag or eintrag[1] is None or (heute - tag).days < 6:
                continue
            hat_verlauf = True
            if bester is None or abs((tag - ziel).days) < abs((bester[0] - ziel).days):
                bester = (tag, eintrag[1], eintrag[2] or 0)
        if bester and bester[1] - a["r"] >= FUEHRER_FALL - 1e-9:
            funde.append({"actor": a, "seit": bester[0], "r_alt": bester[1], "neue": a["rc"] - bester[2]})
    funde.sort(key=lambda e: -(e["r_alt"] - e["actor"]["r"]))
    return funde, hat_verlauf


# --- Bericht ------------------------------------------------------------------

def link(a):
    return "[%s](https://apify.com/%s)" % (titel_text(a["titel"]), a["slug"])


def nutzer_kurz(a):
    if a["mn"] is None:
        return "?"
    return ("ca. " if a["geschaetzt"] else "") + zahl_text(a["mn"])


def sterne_kurz(a):
    return "–" if a["r"] is None else "%s★ (%s)" % (komma(a["r"]), zahl_text(a["rc"]))


def bericht_text(heute, vorher_datum, info, kritik, neulinge, fuehrer, hat_verlauf, rez_status):
    z = []
    add = z.append
    add("# Beschwerde-Radar – %s" % tag_text(heute))
    add("")
    if vorher_datum:
        vergleich = "Vergleich mit dem Lauf vom %s." % tag_text(vorher_datum)
    else:
        vergleich = ("Erster Lauf: Kritik der letzten %d Tage, der Vergleich mit der Vorwoche "
                     "beginnt beim nächsten Lauf." % ERSTLAUF_TAGE)
    add("%s Actors geladen, davon %s mit mindestens %d Nutzern im Monat (%s außerhalb der "
        "ausgeblendeten Bereiche). %s" % (zahl_text(info["geladen"]), zahl_text(info["gefragt"]),
                                          NEULING_MIN_NUTZER, zahl_text(info["gefragt_im_blick"]), vergleich))
    if info["problem"]:
        add("")
        add("**Hinweis:** Katalog nicht vollständig geladen (%s von %s Actors). %s"
            % (zahl_text(info["geladen"]), zahl_text(info["gesamt"] or 0), sauber(info["problem"], 200)))
    add("")

    add("## 1. Neue Kritik")
    add("Bewertungen mit 1–%d★ bei Actors ab %d Nutzern im Monat." % (KRITIK_MAX_STERNE, KRITIK_MIN_NUTZER))
    add("")
    if not kritik:
        add("Keine.")
        add("")
    for e in kritik[:MAX_KRITIK]:
        a = e["actor"]
        if e["vorher_r"] is not None and a["r"] is not None and abs(e["vorher_r"] - a["r"]) >= 0.005:
            bewertung = "%s → %s★ (%s Bewertungen)" % (komma(e["vorher_r"]), komma(a["r"]), zahl_text(a["rc"]))
        elif a["r"] is not None:
            bewertung = "%s★ (%s Bewertungen)" % (komma(a["r"]), zahl_text(a["rc"]))
        else:
            bewertung = "keine Bewertung"
        add("### %s" % link(a))
        add("`%s` · %s Nutzer/Monat · %s · %s" % (a["slug"], nutzer_kurz(a), bewertung, a["preis"]))
        add("")
        for rv in e["rezensionen"][:3]:
            add("> **%d★ am %s:** %s" % (rv["sterne"], tag_text(rv["datum"]), sauber(rv["text"], 300) or "(ohne Text)"))
            add("")
        if e["rechnerisch"] is not None:
            neu = a["rc"] - e["vorher_rc"]
            was = "Neue Bewertung" if neu == 1 else "%d neue Bewertungen" % neu
            add("> %s ohne Text, rechnerisch im Schnitt %s★" % (was, komma(e["rechnerisch"], 1)))
            add("")
    if len(kritik) > MAX_KRITIK:
        add("… und %d weitere." % (len(kritik) - MAX_KRITIK))
        add("")

    add("## 2. Neulinge mit Zug")
    add("Jünger als %d Tage und schon ab %d Nutzern im Monat. **Konkurrenz** = andere Actors derselben "
        "Nische ab %d Nutzern im Monat, geschätzt über die Apify-Suche. **Früh** = höchstens %d andere "
        "und keiner über %s Nutzern: Dort lohnt der Blick zuerst. Zuwachs = neue Nutzer seit dem letzten Lauf."
        % (NEULING_MAX_TAGE, NEULING_MIN_NUTZER, KONKURRENZ_MIN_NUTZER, FRUEH_MAX_ANBIETER,
           zahl_text(FRUEH_MAX_FUEHRER)))
    add("")
    if not neulinge:
        add("Keine.")
    else:
        add("%d von %d in frühen Nischen." % (sum(1 for e in neulinge if e.get("frueh")), len(neulinge)))
        add("")
        add("| | Actor | Alter | Nutzer/Monat | Zuwachs | Konkurrenz | Preis |")
        add("|---|---|--:|--:|--:|---|---|")
        for e in neulinge[:MAX_NEULINGE]:
            a = e["actor"]
            marken = (["**früh**"] if e.get("frueh") else []) + (["neu"] if e["neu"] else [])
            zuwachs = "–" if e["zuwachs"] is None else "+" + zahl_text(max(0, e["zuwachs"]))
            k = e.get("konkurrenz")
            if k is None:
                konkurrenz = "?"
            elif k["anzahl"] == 0:
                konkurrenz = "keine"
            else:
                konkurrenz = "%d, größter %s" % (k["anzahl"], zahl_text(k["groesster"]))
            von_apify = " · von Apify selbst" if a["slug"].startswith("apify/") else ""
            add("| %s | %s%s | %d Tage | %s | %s | %s | %s |" % (
                ", ".join(marken), link(a), von_apify, e["alter"], nutzer_kurz(a), zuwachs, konkurrenz, a["preis"]))
        if len(neulinge) > MAX_NEULINGE:
            add("")
            add("… und %d weitere." % (len(neulinge) - MAX_NEULINGE))
    add("")

    add("## 3. Marktführer mit fallender Bewertung")
    add("Ab %d Nutzern im Monat, Bewertung gegenüber etwa %d Tagen vorher um mindestens %s★ gefallen."
        % (FUEHRER_MIN_NUTZER, FUEHRER_VERGLEICH_TAGE, komma(FUEHRER_FALL)))
    add("")
    if not hat_verlauf:
        add("Noch keine Vergleichsdaten. Die gibt es ab dem Lauf in einer Woche.")
    elif not fuehrer:
        add("Keine.")
    else:
        add("| Actor | Nutzer/Monat | Bewertung | verglichen mit | neue Bewertungen |")
        add("|---|--:|---|---|--:|")
        for e in fuehrer[:MAX_FUEHRER]:
            a = e["actor"]
            add("| %s | %s | %s → %s★ | %s | +%s |" % (link(a), nutzer_kurz(a), komma(e["r_alt"]),
                                                     komma(a["r"]), tag_text(e["seit"]), zahl_text(max(0, e["neue"]))))
    add("")

    add("## Vor dem Bauen prüfen")
    add("- Nische mit mindestens 300 Nutzern im Monat")
    add("- Kritik technisch lösbar")
    add("- keine Personendaten, kein Login, keine klare AGB-Sperre")
    add("- noch kein Neuling mit über 100 Nutzern in derselben Nische")
    add("")
    add("---")
    teile = []
    if info["ausgeblendet"]:
        teile.append("Ausgeblendet von den Actors ab %d Nutzern: %s." % (
            NEULING_MIN_NUTZER, ", ".join("%s %s" % (zahl_text(n), k) for k, n in info["ausgeblendet"].most_common())))
    teile.append("Nutzerzahlen: von Apify%s." % (
        ", bei %s Actors aus dem Zuwachs geschätzt (ca.)" % zahl_text(info["geschaetzt"]) if info["geschaetzt"] else ""))
    if rez_status:
        teile.append("Rezensionstexte: %s." % rez_status)
    add("<sub>%s</sub>" % " ".join(teile))
    text = "\n".join(z) + "\n"
    if len(text) > MAX_BERICHT_ZEICHEN:
        text = text[:MAX_BERICHT_ZEICHEN].rsplit("\n", 1)[0] + "\n\n… (gekürzt)\n"
    return text


# --- Stand --------------------------------------------------------------------

def leerer_stand():
    return {"version": 1, "lauf": None, "actors": {}, "verlauf": {}, "erstellt": {}, "gemeldet": {}, "neulinge": []}


def lade_stand(pfad):
    stand = leerer_stand()
    if not os.path.exists(pfad):
        return stand
    try:
        with open(pfad, encoding="utf-8") as f:
            daten = json.load(f)
    except (OSError, ValueError) as e:
        print("Warnung: Stand nicht lesbar (%s), beginne neu." % e)
        return stand
    if isinstance(daten, dict) and daten.get("version") == 1:
        for k, leer in stand.items():
            wert = daten.get(k)
            if k == "lauf":
                if isinstance(wert, str):
                    stand[k] = wert
            elif isinstance(wert, type(leer)):
                stand[k] = wert
    return stand


def stand_aktualisieren(stand, actors, pool, heute, kritik, neulinge):
    t = heute.isoformat()
    stand["actors"] = {a["id"]: [a["u"], a["m"], a["r"], a["rc"]] for a in actors}
    verlauf = {}
    for a in pool:
        if (a["mn"] or 0) >= KRITIK_MIN_NUTZER:
            liste = [e for e in (stand["verlauf"].get(a["id"]) or []) if e and e[0] != t]
            liste.append([t, a["r"], a["rc"]])
            verlauf[a["id"]] = liste[-12:]
    stand["verlauf"] = verlauf
    stand["erstellt"] = {k: v for k, v in stand["erstellt"].items() if k in stand["actors"]}
    grenze = (heute - timedelta(days=180)).isoformat()
    gemeldet = {k: v for k, v in stand["gemeldet"].items() if v >= grenze}
    for e in kritik:
        for rv in e["rezensionen"]:
            gemeldet[rv["id"]] = t
    stand["gemeldet"] = gemeldet
    stand["neulinge"] = [e["actor"]["id"] for e in neulinge]
    stand["lauf"] = t
    stand["version"] = 1


def speichere(pfad, text):
    ordner = os.path.dirname(pfad)
    if ordner:
        os.makedirs(ordner, exist_ok=True)
    tmp = pfad + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
    os.replace(tmp, pfad)


# --- Ablauf -------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description="Beschwerde-Radar für den Apify Store")
    ap.add_argument("--stand", default=os.path.join("daten", "stand.json"))
    ap.add_argument("--bericht", default="bericht.md")
    ap.add_argument("--ordner", default="berichte")
    args = ap.parse_args()

    heute = datetime.now(timezone.utc).date()
    stand = lade_stand(args.stand)
    vorher_datum = datum(stand["lauf"])
    tage = (heute - vorher_datum).days if vorher_datum else None

    print("Lade den Apify-Katalog ...", flush=True)
    try:
        actors, geladen, gesamt, problem = lade_katalog()
    except Exception as e:
        if ist_ssl_fehler(e):
            sys.exit("SSL-Fehler (%s). Auf dem Mac einmal 'Install Certificates.command' im "
                     "Python-Ordner unter Programme ausführen, dann neu starten." % e)
        raise
    if geladen < 1000 or (gesamt and geladen < 0.5 * gesamt):
        sys.exit("Katalog unvollständig (%d von %s Actors). %s Der Stand bleibt unverändert."
                 % (geladen, gesamt or "?", problem or ""))

    ausgeblendet, pool = Counter(), []
    for a in actors:
        a["vorher"] = stand["actors"].get(a["id"])
        a["mn"], a["geschaetzt"] = monatsnutzer(a, a["vorher"], tage)
        b = bereich(a)
        if b:
            if (a["mn"] or 0) >= NEULING_MIN_NUTZER:
                ausgeblendet[b] += 1
        else:
            pool.append(a)
    info = {
        "geladen": geladen, "gesamt": gesamt, "problem": problem, "ausgeblendet": ausgeblendet,
        "gefragt": sum(1 for a in actors if (a["mn"] or 0) >= NEULING_MIN_NUTZER),
        "gefragt_im_blick": sum(1 for a in pool if (a["mn"] or 0) >= NEULING_MIN_NUTZER),
        "geschaetzt": sum(1 for a in actors if a["geschaetzt"]),
    }

    rez = Rezensionen()
    print("Prüfe neue Kritik ...", flush=True)
    kritik = finde_kritik(pool, stand, heute, vorher_datum, rez)
    print("Prüfe Neulinge ...", flush=True)
    neulinge = finde_neulinge(pool, stand, heute)
    finde_konkurrenz(neulinge, {a["id"]: a["mn"] for a in actors})
    fuehrer, hat_verlauf = finde_fuehrer(pool, stand, heute)

    text = bericht_text(heute, vorher_datum, info, kritik, neulinge, fuehrer, hat_verlauf, rez.status())
    speichere(args.bericht, text)
    speichere(os.path.join(args.ordner, heute.isoformat() + ".md"), text)

    stand_aktualisieren(stand, actors, pool, heute, kritik, neulinge)
    speichere(args.stand, json.dumps(stand, ensure_ascii=False, separators=(",", ":")))

    print("Fertig: %d mit neuer Kritik, %d Neulinge, %d mit fallender Bewertung. Bericht: %s"
          % (len(kritik), len(neulinge), len(fuehrer), args.bericht))


if __name__ == "__main__":
    main()
