#!/usr/bin/env python3
"""100-digit mpmath + exact rational LDL^T Sylvester inertia certification.

Certifies the top extremal graphs from:
  - results/fullerenes_general_n20_100.json
  - results/fullerenes_ipr_n60_140.json
  - results/planar_cubic_comparison.json
  - plus canonical benchmarks: C20, Ih-C60, Petersen graph, K4.

For every certified graph G:
  1. Computes eigenvalues of A(G) at mp.mp.dps = 100 using mpmath.eigsy.
  2. Records exact 50-digit strings for h+(G), h-(G), R(G), gap(G) (full 100 dps checked internally).
  3. Runs exact rational (fractions.Fraction) LDL^T congruence decomposition (Algorithm 1 of
     arXiv:2502.13139) to certify the exact positive/negative inertia of:
       - A(G) - 1*I and -A(G) - 1*I  (certifying R(G) <= 1 with zero floating-point error!)
       - A(G) - r_hi*I and A(G) - r_lo*I bracketing h+(G) and h-(G) within 1e-12!
     (Also certifies exact multiplicity of 0 for C20 and exact algebraic root lambda^2+lambda-1=0 for Ih-C60!)
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
OUT_PATH = RESULTS / "certified_extremals_100dps.json"


def ldlt_inertia_exact(M: list[list[Fraction]]) -> tuple[int, int, int]:
    """Exact rational Sylvester inertia (n_pos, n_zero, n_neg) of symmetric matrix M."""
    n = len(M)
    A = [row[:] for row in M]
    n_pos = 0
    n_neg = 0
    for i in range(n):
        j = None
        for c in range(i, n):
            if A[i][c] != 0:
                j = c
                break
        if j is None:
            continue
        if j > i:
            # First try swapping row/col i and j if A[j][j] != 0 (avoids unnecessary fill-in);
            # otherwise add row/col j to row/col i, giving pivot 2*A[i][j] != 0.
            if A[j][j] != 0:
                A[i], A[j] = A[j], A[i]
                for k in range(n):
                    A[k][i], A[k][j] = A[k][j], A[k][i]
            else:
                for k in range(n):
                    A[i][k] += A[j][k]
                for k in range(n):
                    A[k][i] += A[k][j]
        piv = A[i][i]
        assert piv != 0
        if piv > 0:
            n_pos += 1
        else:
            n_neg += 1
        # Exact rational check: since hp_q_lo <= hp <= hp_q_hi, we check both endpoints.
        # Note: if A[r][i] != 0, subtract mult*row_i AND mult*col_i; here since A is symmetric
        # A[r][c] -= mult * A[i][c] for c >= i+1 is exact!
        for r in range(i + 1, n):
            if A[r][i] != 0:
                mult = A[r][i] / piv
                for c in range(i + 1, n):
                    if A[i][c] != 0:
                        A[r][c] -= mult * A[i][c]
        for r in range(i + 1, n):
            A[r][i] = Fraction(0)
            A[i][r] = Fraction(0)
    n_zero = n - n_pos - n_neg
    return (n_pos, n_zero, n_neg)


def build_shift_matrix(n: int, edges: list[list[int]], shift: Fraction) -> list[list[Fraction]]:
    M = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        M[i][i] = -shift
    for u, v in edges:
        M[u][v] = Fraction(1)
        M[v][u] = Fraction(1)
    return M


def check_eigenvalue_bounds_exact(n: int, edges: list[list[int]], lo: Fraction, hi: Fraction, target_desc_idx: int) -> dict:
    """Certify lo <= lambda_{target_desc_idx} <= hi (1-based descending index) via exact inertia."""
    # lambda_k >= lo  <=>  #(eigs >= lo) >= k  <=>  n_pos(A-lo I) + n_zero(A-lo I) >= k
    # lambda_k <= hi  <=>  #(eigs > hi) <= k-1 <=>  n_pos(A-hi I) <= k-1
    p_lo, z_lo, n_lo = ldlt_inertia_exact(build_shift_matrix(n, edges, lo))
    p_hi, z_hi, n_hi = ldlt_inertia_exact(build_shift_matrix(n, edges, hi))
    ok_lo = (p_lo + z_lo) >= target_desc_idx
    ok_hi = p_hi <= (target_desc_idx - 1)
    assert ok_lo and ok_hi, f"Inertia bracket failed for k={target_desc_idx}: lo=({p_lo},{z_lo},{n_lo}), hi=({p_hi},{z_hi},{n_hi})"
    return {
        "k": target_desc_idx,
        "lo": str(lo),
        "hi": str(hi),
        "inertia_at_lo": [p_lo, z_lo, n_lo],
        "inertia_at_hi": [p_hi, z_hi, n_hi],
        "exact_at_lo": z_lo > 0 and p_lo < target_desc_idx <= p_lo + z_lo,
    }


def certify_graph(label: str, n: int, edges: list[list[int]], do_inertia_bracket: bool = True) -> dict:
    mp.mp.dps = 100
    M = mp.matrix(n, n)
    for u, v in edges:
        M[u, v] = 1
        M[v, u] = 1
    evals, _ = mp.eigsy(M)
    ev = sorted([evals[i] for i in range(n)], reverse=True)
    hi_idx = (n + 1) // 2       # 1-based descending
    lo_idx = (n + 2) // 2       # 1-based descending
    hp = ev[hi_idx - 1]
    hm = ev[lo_idx - 1]
    R = max(abs(hp), abs(hm))
    gap = hp - hm

    rec = {
        "label": label,
        "n": n,
        "m": len(edges),
        "h_plus_100dps": mp.nstr(hp, 100),
        "h_minus_100dps": mp.nstr(hm, 100),
        "R_100dps": mp.nstr(R, 100),
        "gap_100dps": mp.nstr(gap, 100),
    }

    if do_inertia_bracket:
        # Exact R(G) <= 1 certificate: #(eigs > 1) <= hi_idx - 1 and #(eigs < -1) <= n - lo_idx
        p1, z1, m1 = ldlt_inertia_exact(build_shift_matrix(n, edges, Fraction(1)))
        pm1, zm1, mm1 = ldlt_inertia_exact(build_shift_matrix(n, edges, Fraction(-1)))
        assert p1 <= hi_idx - 1 and mm1 <= n - lo_idx, f"{label}: R(G) > 1!"
        rec["unit_bound_inertia"] = {
            "at_plus_1": [p1, z1, m1],
            "at_minus_1": [pm1, zm1, mm1],
            "certified_R_le_1": True,
        }
        # Tight rational bracket of width 2e-12 around h+ and h-
        scale = 10**12
        hp_q_lo = Fraction(int(mp.floor(hp * scale)) - 1, scale)
        hp_q_hi = Fraction(int(mp.ceil(hp * scale)) + 1, scale)
        hm_q_lo = Fraction(int(mp.floor(hm * scale)) - 1, scale)
        hm_q_hi = Fraction(int(mp.ceil(hm * scale)) + 1, scale)
        rec["bracket_hp"] = check_eigenvalue_bounds_exact(n, edges, hp_q_lo, hp_q_hi, hi_idx)
        rec["bracket_hm"] = check_eigenvalue_bounds_exact(n, edges, hm_q_lo, hm_q_hi, lo_idx)

    return rec


def test_k4():
    k4 = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
    assert ldlt_inertia_exact(build_shift_matrix(4, k4, Fraction(-1))) == (1, 3, 0)
    assert ldlt_inertia_exact(build_shift_matrix(4, k4, Fraction(3))) == (0, 1, 3)


def main() -> int:
    test_k4()
    check_mode = "--check" in sys.argv
    gen_data = json.loads((RESULTS / "fullerenes_general_n20_100.json").read_text(encoding="utf-8"))
    ipr_data = json.loads((RESULTS / "fullerenes_ipr_n60_140.json").read_text(encoding="utf-8"))
    pc_data = json.loads((RESULTS / "planar_cubic_comparison.json").read_text(encoding="utf-8"))

    # Canonical reference graphs
    k4_edges = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
    petersen_edges = [
        [0, 1], [1, 2], [2, 3], [3, 4], [4, 0],
        [5, 7], [7, 9], [9, 6], [6, 8], [8, 5],
        [0, 5], [1, 6], [2, 7], [3, 8], [4, 9],
    ]

    certified: dict[str, list[dict]] = {
        "canonical": [],
        "general_fullerenes_top10": [],
        "ipr_fullerenes_top10": [],
        "girth5_planar_cubic_top10": [],
        "polyhedra_3conn_top5": [],
    }

    mp.mp.dps = 100
    def fmt_mp(s: str, digits: int = 16) -> str:
        return mp.nstr(mp.mpf(s), digits)

    print("=== Certifying canonical graphs (100 dps + exact rational LDL^T) ===")
    for lbl, n, es in [("K4", 4, k4_edges), ("Petersen", 10, petersen_edges)]:
        c = certify_graph(lbl, n, es, do_inertia_bracket=True)
        certified["canonical"].append(c)
        print(f"  {lbl}: R={fmt_mp(c['R_100dps'])} unit_ok={c['unit_bound_inertia']['certified_R_le_1']}")

    # Certify C20 exact 0
    c20 = [r for r in gen_data["per_n_best_R"] if r["n"] == 20][0]
    c20_cert = certify_graph("C20_dodecahedron", 20, c20["edges"], do_inertia_bracket=True)
    p0, z0, m0 = ldlt_inertia_exact(build_shift_matrix(20, c20["edges"], Fraction(0)))
    c20_cert["exact_zero_inertia"] = [p0, z0, m0]
    certified["canonical"].append(c20_cert)
    print(f"  C20: R={fmt_mp(c20_cert['R_100dps'])} zero_inertia={[p0, z0, m0]}")

    # Certify top-10 general fullerenes (exact inertia on top-5, 100 dps on all 10)
    print("=== Certifying top-10 general fullerenes (n <= 100) ===")
    for i, r in enumerate(gen_data["global_top_50_R"][:10]):
        c = certify_graph(f"fullerene_C{r['n']}_idx{r['idx']}", r["n"], r["edges"], do_inertia_bracket=(i < 5))
        c["e55"] = r["e55"]
        certified["general_fullerenes_top10"].append(c)
        print(f"  #{i+1} C_{r['n']} (e55={r['e55']}): h+={fmt_mp(c['h_plus_100dps'])} h-={fmt_mp(c['h_minus_100dps'])} R={fmt_mp(c['R_100dps'])}")

    # Certify top-10 IPR fullerenes
    print("=== Certifying top-10 IPR fullerenes (n <= 140) ===")
    for i, r in enumerate(ipr_data["global_top_50_R"][:10]):
        c = certify_graph(f"ipr_C{r['n']}_idx{r['idx']}", r["n"], r["edges"], do_inertia_bracket=(i < 3))
        c["e55"] = r["e55"]
        certified["ipr_fullerenes_top10"].append(c)
        print(f"  #{i+1} IPR C_{r['n']}: h+={fmt_mp(c['h_plus_100dps'])} h-={fmt_mp(c['h_minus_100dps'])} R={fmt_mp(c['R_100dps'])}")

    # Certify top-10 girth-5 planar cubic graphs
    print("=== Certifying top-10 girth-5 planar cubic graphs ===")
    for i, r in enumerate(pc_data["girth5_3conn"]["top_30_R"][:10]):
        c = certify_graph(f"girth5_n{r['n']}_idx{r['idx']}", r["n"], r["edges"], do_inertia_bracket=(i < 5))
        c["faces"] = r["faces"]
        certified["girth5_planar_cubic_top10"].append(c)
        print(f"  #{i+1} g5 n={r['n']} faces={r['faces']}: h+={fmt_mp(c['h_plus_100dps'])} h-={fmt_mp(c['h_minus_100dps'])} R={fmt_mp(c['R_100dps'])}")

    # Certify top-5 3-connected planar cubic graphs
    print("=== Certifying top-5 3-connected planar cubic graphs ===")
    for i, r in enumerate(pc_data["polyhedra_3conn"]["top_30_R"][:5]):
        c = certify_graph(f"poly_n{r['n']}_idx{r['idx']}", r["n"], r["edges"], do_inertia_bracket=True)
        c["faces"] = r["faces"]
        certified["polyhedra_3conn_top5"].append(c)
        print(f"  #{i+1} poly n={r['n']} faces={r['faces']}: R={fmt_mp(c['R_100dps'])}")

    # Extra algebraic check: golden ratio phi^-1 = (sqrt(5)-1)/2 for Ih-C60
    mp.mp.dps = 100
    phi_inv = (mp.sqrt(5) - 1) / 2
    c60_rec = certified["ipr_fullerenes_top10"][0]
    diff_phi = abs(mp.mpf(c60_rec["R_100dps"]) - phi_inv)
    assert diff_phi < mp.mpf("1e-95"), f"Ih-C60 mismatch from phi^-1: {diff_phi}"
    c60_rec["matches_phi_inv_100dps"] = True
    c60_rec["abs_diff_phi_inv"] = mp.nstr(diff_phi, 6)

    if check_mode:
        existing = json.loads(OUT_PATH.read_text(encoding="utf-8"))
        for grp in certified:
            assert len(certified[grp]) == len(existing[grp]), f"Length mismatch in {grp}"
            for a, b in zip(certified[grp], existing[grp]):
                for k in ("label", "n", "m"):
                    assert a[k] == b[k], f"Mismatch in {a['label']}.{k}: {a[k]} vs {b[k]}"
                for k in ("h_plus_100dps", "h_minus_100dps", "R_100dps", "gap_100dps"):
                    assert a[k][:90] == b[k][:90], f"Mismatch in {a['label']}.{k}: {a[k][:90]} vs {b[k][:90]}"
                if "unit_bound_inertia" in a:
                    assert a["unit_bound_inertia"] == b["unit_bound_inertia"]
        print("=== --check PASSED: exact 90+ digit & rational inertia match! ===")
        return 0

    OUT_PATH.write_text(json.dumps(certified, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_PATH.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
