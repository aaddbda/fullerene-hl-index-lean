#!/usr/bin/env python3
"""Verify bibliographic metadata against Crossref and arXiv APIs.

Outputs results/verified_bib_metadata.json with verbatim metadata retrieved
from official Crossref and arXiv endpoints.
"""

from __future__ import annotations

import json
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_PATH = ROOT / "results" / "verified_bib_metadata.json"

UA = "Track7FullereneHLIndex/1.0 (mailto:kewangchaohong@gmail.com)"

ARXIV_IDS = [
    "1309.7025",
    "1309.7395",
    "1401.1865",
    "2005.05379",
    "2311.01884",
    "2409.02678",
    "2502.13139",
    "2601.01482",
    "2603.27434",
    "2608.09353",
]

# Search queries for Crossref (title + author last name)
CROSSREF_QUERIES = [
    ("FowlerPisanski2010Fullerenes", "HOMO-LUMO maps for fullerenes", "Fowler"),
    ("FowlerPisanski2010Chemical", "HOMO-LUMO maps for chemical graphs", "Fowler"),
    ("JaklicFowlerPisanski2012", "HL-index of a graph", "Jaklic"),
    ("LiLiShiGutman2013", "Note on the HOMO-LUMO index of graphs", "Gutman"),
    ("Mohar2013BipartitePlanar", "Median eigenvalues of bipartite planar graphs", "Mohar"),
    ("Mohar2015HL", "Median eigenvalues and the HOMO-LUMO index of graphs", "Mohar"),
    ("Mohar2016BipartiteSubcubic", "Median eigenvalues of bipartite subcubic graphs", "Mohar"),
    ("GuoMohar2014", "Large regular bipartite graphs with median eigenvalue 1", "Mohar"),
    ("MoharTayfehRezaie2015", "Median eigenvalues of bipartite graphs", "Mohar"),
    ("Benediktovich2014", "Mean eigenvalues of a subcubic outerplanar graph", "Benediktovich"),
    ("ClementeCornaro2016", "Bounding the HL-index of a graph: a majorization approach", "Clemente"),
    ("BrinkmannGoedgebeurMcKay2012", "The Generation of Fullerenes", "Brinkmann"),
    ("BrinkmannMcKay2007", "Fast generation of planar graphs", "Brinkmann"),
    ("WangZhang2024", "A note on median eigenvalues of subcubic graphs", "Zhang"),
    ("ChenWangZhang2025", "Median eigenvalues of sparse subcubic graphs", "Zhang"),
    ("KollarSarnak2021", "Gap sets for the spectra of cubic graphs", "Sarnak"),
    ("GuoRoyle2026", "Cubic graphs with no eigenvalues in the interval (-1,1)", "Royle"),
]


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_arxiv(ids: list[str]) -> dict:
    url = f"http://export.arxiv.org/api/query?id_list={','.join(ids)}&max_results={len(ids)}"
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=25) as resp:
        data = resp.read()
    root = ET.fromstring(data)
    ns = {"a": "http://www.w3.org/2005/Atom", "x": "http://arxiv.org/schemas/atom"}
    out = {}
    for entry in root.findall("a:entry", ns):
        raw_id = entry.findtext("a:id", "", ns).split("/abs/")[-1]
        base_id = raw_id.split("v")[0]
        title = " ".join(entry.findtext("a:title", "", ns).split())
        authors = [a.findtext("a:name", "", ns) for a in entry.findall("a:author", ns)]
        published = entry.findtext("a:published", "", ns)[:10]
        updated = entry.findtext("a:updated", "", ns)[:10]
        jref = entry.findtext("x:journal_ref", "", ns)
        doi = entry.findtext("x:doi", "", ns)
        comment = entry.findtext("x:comment", "", ns)
        out[base_id] = {
            "id_versioned": raw_id,
            "title": title,
            "authors": authors,
            "published": published,
            "updated": updated,
            "journal_ref": jref,
            "doi": doi,
            "comment": comment,
        }
    return out


def fetch_crossref_item(title: str, author: str) -> dict | None:
    params = urllib.parse.urlencode({
        "query.title": title,
        "query.author": author,
        "rows": 3,
    })
    url = f"https://api.crossref.org/works?{params}"
    try:
        data = fetch_json(url)
    except Exception as exc:
        return {"error": str(exc)}
    items = data.get("message", {}).get("items", [])
    if not items:
        return None
    title_l = title.lower()
    best = None
    best_score = -1
    for it in items:
        t = " ".join(it.get("title", [""])).lower()
        score = 0
        if title_l in t or t in title_l:
            score += 10
        words = set(title_l.replace(":", "").replace("-", " ").split())
        twords = set(t.replace(":", "").replace("-", " ").split())
        score += len(words & twords)
        if score > best_score:
            best_score = score
            best = it
    if best is None or best_score < 10:
        return None
    authors = []
    for a in best.get("author", []):
        given = a.get("given", "")
        family = a.get("family", "")
        authors.append(f"{given} {family}".strip())
    year = None
    for dk in ("published-print", "published-online", "issued", "created"):
        parts = best.get(dk, {}).get("date-parts", [])
        if parts and parts[0]:
            year = parts[0][0]
            break
    return {
        "title": " ".join(best.get("title", [])),
        "authors": authors,
        "container_title": " ".join(best.get("container-title", [])),
        "volume": best.get("volume", ""),
        "issue": best.get("issue", ""),
        "page": best.get("page", ""),
        "article_number": best.get("article-number", ""),
        "year": year,
        "doi": best.get("DOI", ""),
        "type": best.get("type", ""),
    }


def main() -> int:
    print("Querying arXiv API...")
    arxiv_data = fetch_arxiv(ARXIV_IDS)
    print(f"Retrieved {len(arxiv_data)} arXiv records.")

    print("Querying Crossref API...")
    crossref_data = {}
    for key, title, author in CROSSREF_QUERIES:
        rec = fetch_crossref_item(title, author)
        crossref_data[key] = rec
        status = rec.get("doi", rec.get("error", "no-doi")) if isinstance(rec, dict) else "NONE"
        print(f"  {key}: {status}")
        time.sleep(0.15)

    result = {
        "arxiv": arxiv_data,
        "crossref": crossref_data,
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_PATH.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
