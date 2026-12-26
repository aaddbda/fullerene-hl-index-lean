#!/usr/bin/env python3
"""Run exhaustive HOMO-LUMO index censuses across:
  - Census A: All general fullerenes C_n for even n in [20, 100] (buckygen -d)
  - Census B: All IPR fullerenes C_n for even n in [60, 140] (buckygen -I -d)
  - Census C: All 3-connected planar cubic graphs n in [4, 24] (plantri -d)
              and all girth-5 planar cubic graphs n in [20, 38] (plantri -m5 -d)

Invokes the compiled OpenMP C++17 scanner (src/hl_scanner) directly on generator pipes
and saves compact deterministic JSON reports under results/.
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TP = ROOT / "src" / "third_party"
SCANNER = ROOT / "src" / "hl_scanner"
BUCKY = TP / "buckygen"
PLANTRI = TP / "plantri"
RESULTS = ROOT / "results"


def run_pipe(gen_cmd: list[str], scan_args: list[str]) -> dict:
    p_gen = subprocess.Popen(gen_cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    p_scan = subprocess.Popen([str(SCANNER)] + scan_args, stdin=p_gen.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p_gen.stdout is not None
    p_gen.stdout.close()
    out, err = p_scan.communicate()
    p_gen.wait()
    if p_scan.returncode != 0:
        raise RuntimeError(f"Scanner failed ({p_scan.returncode}): {err.decode('utf-8', 'ignore')}")
    return json.loads(out.decode("utf-8"))


def strip_for_summary(rec: dict) -> dict:
    # Keep per-n summary compact while retaining best_R and top_R edges at global level
    return {
        "n": rec["n"],
        "count": rec["count"],
        "cnt_gt1": rec["cnt_gt1"],
        "max_R": rec["max_R"],
        "min_R": rec["min_R"],
        "max_hp": rec["max_hp"],
        "min_hp": rec["min_hp"],
        "max_hm": rec["max_hm"],
        "min_hm": rec["min_hm"],
        "max_gap": rec["max_gap"],
        "min_gap": rec["min_gap"],
        "shells": rec["shells"],
        "best_R_meta": {k: v for k, v in rec.get("best_R", {}).items() if k != "edges"},
        "best_gap_meta": {k: v for k, v in rec.get("best_gap", {}).items() if k != "edges"},
    }


def merge_top(pool: list[dict], items: list[dict], limit: int = 50) -> list[dict]:
    pool.extend(items)
    pool.sort(key=lambda x: (-x["R"], x["n"], x["idx"]))
    return pool[:limit]


def run_census_general_fullerenes() -> dict:
    print("=== Census A: General Fullerenes C_20 .. C_100 ===")
    t0 = time.monotonic()
    ns = [20] + list(range(24, 102, 2))
    rows = []
    global_top_R: list[dict] = []
    per_n_best_R: list[dict] = []
    total = 0
    total_gt1 = 0
    for n in ns:
        f = n // 2 + 2
        tn = time.monotonic()
        rec = run_pipe([str(BUCKY), "-d", str(f)], ["--label", f"fullerene_C{n}", "--top-k", "10"])
        dt = time.monotonic() - tn
        total += rec["count"]
        total_gt1 += rec["cnt_gt1"]
        rows.append(strip_for_summary(rec))
        if rec["count"] > 0:
            per_n_best_R.append(rec["best_R"])
            global_top_R = merge_top(global_top_R, rec["top_R"], limit=50)
        print(f"  C_{n:3d}: count={rec['count']:7d} max_R={rec['max_R']:.8f} min_R={rec['min_R']:.8f} "
              f"max_gap={rec['max_gap']:.6f} proper={rec['shells']['proper']:5d} gt1={rec['cnt_gt1']} ({dt:.2f}s)")
    elapsed = time.monotonic() - t0
    out = {
        "census": "general_fullerenes",
        "n_range": [20, 100],
        "total_isomers": total,
        "total_gt1": total_gt1,
        "global_max_R": global_top_R[0]["R"] if global_top_R else 0.0,
        "global_max_hp": max(r["max_hp"] for r in rows if r["count"] > 0),
        "global_min_hm": min(r["min_hm"] for r in rows if r["count"] > 0),
        "elapsed_s": round(elapsed, 3),
        "per_n": rows,
        "global_top_50_R": global_top_R,
        "per_n_best_R": per_n_best_R,
    }
    p = RESULTS / "fullerenes_general_n20_100.json"
    p.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Saved {p.name}: total={total}, max_R={out['global_max_R']:.12f}, gt1={total_gt1}, elapsed={elapsed:.2f}s")
    return out


def run_census_ipr_fullerenes() -> dict:
    print("=== Census B: IPR Fullerenes C_60 .. C_140 ===")
    t0 = time.monotonic()
    ns = [60] + list(range(70, 142, 2))
    rows = []
    global_top_R: list[dict] = []
    global_top_gap: list[dict] = []
    per_n_best_R: list[dict] = []
    total = 0
    total_gt1 = 0
    for n in ns:
        f = n // 2 + 2
        tn = time.monotonic()
        rec = run_pipe([str(BUCKY), "-d", "-I", str(f)], ["--label", f"ipr_C{n}", "--top-k", "10"])
        dt = time.monotonic() - tn
        total += rec["count"]
        total_gt1 += rec["cnt_gt1"]
        rows.append(strip_for_summary(rec))
        if rec["count"] > 0:
            per_n_best_R.append(rec["best_R"])
            global_top_R = merge_top(global_top_R, rec["top_R"], limit=50)
            global_top_gap.append(rec["best_gap"])
            global_top_gap.sort(key=lambda x: (-x["gap"], x["n"], x["idx"]))
            global_top_gap = global_top_gap[:20]
        print(f"  IPR C_{n:3d}: count={rec['count']:7d} max_R={rec['max_R']:.8f} min_R={rec['min_R']:.8f} "
              f"max_gap={rec['max_gap']:.6f} proper={rec['shells']['proper']:5d} gt1={rec['cnt_gt1']} ({dt:.2f}s)")
    elapsed = time.monotonic() - t0
    out = {
        "census": "ipr_fullerenes",
        "n_range": [60, 140],
        "total_isomers": total,
        "total_gt1": total_gt1,
        "global_max_R": global_top_R[0]["R"] if global_top_R else 0.0,
        "global_max_hp": max(r["max_hp"] for r in rows if r["count"] > 0),
        "global_min_hm": min(r["min_hm"] for r in rows if r["count"] > 0),
        "elapsed_s": round(elapsed, 3),
        "per_n": rows,
        "global_top_50_R": global_top_R,
        "global_top_20_gap": global_top_gap,
        "per_n_best_R": per_n_best_R,
    }
    p = RESULTS / "fullerenes_ipr_n60_140.json"
    p.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Saved {p.name}: total={total}, max_R={out['global_max_R']:.12f}, gt1={total_gt1}, elapsed={elapsed:.2f}s")
    return out


def run_census_planar_cubic() -> dict:
    print("=== Census C1: 3-Connected Planar Cubic Graphs n=4..22 ===")
    t0 = time.monotonic()
    poly_rows = []
    poly_top: list[dict] = []
    poly_total = 0
    poly_gt1 = 0
    for n in range(4, 24, 2):
        f = n // 2 + 2
        tn = time.monotonic()
        rec = run_pipe([str(PLANTRI), "-d", str(f)], ["--label", f"planar_cubic_n{n}", "--top-k", "10"])
        dt = time.monotonic() - tn
        poly_total += rec["count"]
        poly_gt1 += rec["cnt_gt1"]
        poly_rows.append(strip_for_summary(rec))
        if rec["count"] > 0:
            poly_top = merge_top(poly_top, rec["top_R"], limit=30)
        print(f"  poly n={n:2d}: count={rec['count']:7d} max_R={rec['max_R']:.8f} "
              f"max_hp={rec['max_hp']:+.6f} min_hm={rec['min_hm']:+.6f} gt1={rec['cnt_gt1']} ({dt:.2f}s)")

    print("=== Census C2: Girth-5 3-Connected Planar Cubic Graphs n=20..38 ===")
    g5_rows = []
    g5_top: list[dict] = []
    g5_total = 0
    g5_gt1 = 0
    for n in [20] + list(range(24, 40, 2)):
        f = n // 2 + 2
        tn = time.monotonic()
        rec = run_pipe([str(PLANTRI), "-m5", "-d", str(f)], ["--label", f"girth5_cubic_n{n}", "--top-k", "10"])
        dt = time.monotonic() - tn
        g5_total += rec["count"]
        g5_gt1 += rec["cnt_gt1"]
        g5_rows.append(strip_for_summary(rec))
        if rec["count"] > 0:
            g5_top = merge_top(g5_top, rec["top_R"], limit=30)
        print(f"  girth5 n={n:2d}: count={rec['count']:7d} max_R={rec['max_R']:.8f} "
              f"max_hp={rec['max_hp']:+.6f} min_hm={rec['min_hm']:+.6f} gt1={rec['cnt_gt1']} ({dt:.2f}s)")

    elapsed = time.monotonic() - t0
    out = {
        "census": "planar_cubic_comparison",
        "elapsed_s": round(elapsed, 3),
        "polyhedra_3conn": {
            "n_range": [4, 22],
            "total_graphs": poly_total,
            "total_gt1": poly_gt1,
            "global_max_R": poly_top[0]["R"] if poly_top else 0.0,
            "per_n": poly_rows,
            "top_30_R": poly_top,
        },
        "girth5_3conn": {
            "n_range": [20, 38],
            "total_graphs": g5_total,
            "total_gt1": g5_gt1,
            "global_max_R": g5_top[0]["R"] if g5_top else 0.0,
            "per_n": g5_rows,
            "top_30_R": g5_top,
        },
    }
    p = RESULTS / "planar_cubic_comparison.json"
    p.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Saved {p.name}: elapsed={elapsed:.2f}s")
    return out


def main() -> int:
    RESULTS.mkdir(parents=True, exist_ok=True)
    run_census_general_fullerenes()
    run_census_ipr_fullerenes()
    run_census_planar_cubic()
    return 0


if __name__ == "__main__":
    sys.exit(main())
