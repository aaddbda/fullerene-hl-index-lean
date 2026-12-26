#!/usr/bin/env python3
"""OpenMP scaling benchmark on all 31,924 C_80 fullerene isomers."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUCKY = ROOT / "src" / "third_party" / "buckygen"
SCANNER = ROOT / "src" / "hl_scanner"
OUT_PATH = ROOT / "results" / "benchmark_openmp.json"


def main() -> int:
    # Pre-generate C_80 planar_code into memory once so I/O isn't confounded with thread scaling
    print("Generating C_80 (31,924 isomers) into memory buffer...")
    buf = subprocess.check_output([str(BUCKY), "-d", "42"], stderr=subprocess.DEVNULL)
    print(f"Buffer size: {len(buf)/1e6:.2f} MB")

    rows = []
    for nt in [1, 4, 12, 24]:
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = str(nt)
        t0 = time.monotonic()
        proc = subprocess.run(
            [str(SCANNER), "--label", f"bench_C80_t{nt}", "--top-k", "1", "--no-faces"],
            input=buf,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=env,
            check=True,
        )
        dt = time.monotonic() - t0
        data = json.loads(proc.stdout.decode("utf-8"))
        gps = data["count"] / dt
        rows.append({
            "threads": nt,
            "count": data["count"],
            "elapsed_s": round(dt, 4),
            "graphs_per_sec": round(gps, 1),
            "max_R": data["max_R"],
        })
        print(f"  threads={nt:2d}: count={data['count']} elapsed={dt:.3f}s throughput={gps:.1f} graphs/s max_R={data['max_R']:.12f}")

    base = rows[0]["graphs_per_sec"]
    for r in rows:
        r["speedup_vs_1t"] = round(r["graphs_per_sec"] / base, 2)

    out = {
        "benchmark": "C80_all_31924_openmp_scaling",
        "matrix_size": 80,
        "buffer_bytes": len(buf),
        "note": "CPU OpenMP Householder tred2 + Wilkinson-shifted tql1; ROCm HIP headers (hip/hip_runtime.h) are not installed in this environment.",
        "results": rows,
    }
    OUT_PATH.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_PATH.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
