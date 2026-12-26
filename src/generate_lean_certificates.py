#!/usr/bin/env python3
"""Generate kernel-fast zero-bypass Lean 4.36.0 spectral certificates.

Generates lean/Track7HLIndex/FullereneCertificates.lean containing:
  - Compact 3-neighbor representations for K4 (n=4), Petersen (n=10),
    C20 dodecahedron (n=20), C32_extremal (n=32, smallest golden-ratio fullerene),
    and Ih-C60 (n=60, unique IPR global maximizer).
  - Structural finSumInt + Array (Array Int) checker lemmas (pure kernel reduction).
  - Per-row split integer certificate matrices to keep elaboration heartbeats tiny.
  - Strict diagonal-dominance integer subspace certificates verifying exact rational
    brackets on K4, Petersen, C20, C32, and Ih-C60, plus graph-level bound theorems.
  - Exact integer algebraic witness vectors w != 0 satisfying (A^2 + A - I) w = 0
    for C32_extremal and Ih-C60 (certifying phi^-1 = (sqrt(5)-1)/2 is an exact root).
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import lcm
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
OUT_LEAN = ROOT / "lean" / "Track7HLIndex" / "FullereneCertificates.lean"


def edges_to_nbrs(n: int, edges: list[list[int]]) -> list[tuple[int, int, int]]:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    nbrs = []
    for u in range(n):
        nu = sorted(adj[u])
        assert len(nu) == 3, f"Vertex {u} has deg {len(nu)} != 3"
        nbrs.append((nu[0], nu[1], nu[2]))
    return nbrs


def adj_matrix_int(n: int, edges: list[list[int]]) -> np.ndarray:
    A = np.zeros((n, n), dtype=np.int64)
    for u, v in edges:
        A[u, v] = A[v, u] = 1
    return A


def build_rounded_eig_subspace(
    A: np.ndarray, cols: np.ndarray, scale: int, p: int, q: int, mode: str
) -> tuple[np.ndarray, bool, float]:
    """Round equilibrated eigenvectors to integer matrix U and verify strict DD of Q."""
    U = np.rint(cols * scale).astype(np.int64)
    AU = A @ U
    M = (q * U - p * AU) if mode == "lt" else (p * AU - q * U)
    Q = U.T @ M
    assert np.array_equal(Q, Q.T), "Q not symmetric!"
    diag = np.diag(Q)
    off = np.sum(np.abs(Q), axis=1) - np.abs(diag)
    margin = float(np.min((diag - off) / np.maximum(1, np.abs(diag))))
    ok = bool(np.all(diag > off))
    return U, ok, margin


def find_dd_subspace(
    A: np.ndarray, indices: list[int], p: int, q: int, mode: str,
    max_scale: int = 10000000
) -> tuple[np.ndarray, int]:
    vals, vecs = np.linalg.eigh(A.astype(np.float64))
    desc = np.argsort(vals)[::-1]
    vals = vals[desc]
    vecs = vecs[:, desc]
    # Equilibrate columns by 1 / sqrt(|q - p * lambda|) so Q is nearly identity!
    w_col = 1.0 / np.sqrt(np.maximum(1e-12, np.abs(q - p * vals[indices])))
    w_col = w_col / np.min(w_col)
    cols_eq = vecs[:, indices] * w_col[None, :]
    cols_raw = vecs[:, indices]
    for label, cols in [("eq", cols_eq), ("raw", cols_raw)]:
        for scale in [200, 500, 1000, 2000, 5000, 10000, 20000, 50000, 100000, 500000, 2000000, 10000000]:
            if scale > max_scale:
                break
            U, ok, margin = build_rounded_eig_subspace(A, cols, scale, p, q, mode)
            if ok:
                print(
                    f"    OK ({label}) scale={scale}, rel_margin={margin:.4f}, "
                    f"max|U|={np.max(np.abs(U))}"
                )
                return U, scale
    raise RuntimeError(f"Could not find strictly DD U for mode={mode}, q/p={q}/{p}")


def fmt_nbrs(nbrs: list[tuple[int, int, int]]) -> str:
    items = [f"({a}, {b}, {c})" for a, b, c in nbrs]
    lines = []
    for i in range(0, len(items), 4):
        lines.append("    " + ", ".join(items[i:i + 4]))
    return "#[\n" + ",\n".join(lines) + "\n  ]"


def fmt_mat_split(def_name: str, U: np.ndarray) -> str:
    """Emit each row as a small private Array ℤ def to keep elaboration instant."""
    n, m = U.shape
    out = []
    row_names = []
    for i in range(n):
        rname = f"{def_name}_r{i}"
        row_names.append(rname)
        vals = [str(int(U[i, a])) for a in range(m)]
        out.append(f"def {rname} : Array ℤ := #[{', '.join(vals)}]")
    arr_lines = []
    for i in range(0, len(row_names), 6):
        arr_lines.append("  " + ", ".join(row_names[i:i + 6]))
    out.append(f"def {def_name} : Array (Array ℤ) := #[\n" + ",\n".join(arr_lines) + "\n]")
    return "\n".join(out)


def find_phi_witness(A: np.ndarray) -> list[int]:
    """Find a nonzero small integer vector w with (A^2 + A - I) w = 0."""
    M = A @ A + A - np.eye(A.shape[0], dtype=np.int64)
    _, s, vt = np.linalg.svd(M.astype(np.float64))
    null_vecs = vt[s < 1e-9]
    assert len(null_vecs) >= 1, "No null vector for A^2+A-I!"
    v = null_vecs[0]
    nz = np.abs(v)[np.abs(v) > 1e-6]
    scale = 1.0 / np.min(nz)
    for mult in [1, 2, 3, 4, 5, 6]:
        w = np.rint(v * scale * mult).astype(np.int64)
        if np.any(w != 0) and np.all(M @ w == 0):
            g = int(np.gcd.reduce(np.abs(w)))
            w = w // g
            return [int(x) for x in w]
    n = M.shape[0]
    R = [[Fraction(int(M[i, j])) for j in range(n)] for i in range(n)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if R[i][c] != 0), None)
        if piv is None:
            continue
        R[r], R[piv] = R[piv], R[r]
        pv = R[r][c]
        R[r] = [x / pv for x in R[r]]
        for i in range(n):
            if i != r and R[i][c] != 0:
                f = R[i][c]
                R[i] = [R[i][j] - f * R[r][j] for j in range(n)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    assert free_cols, "No free column!"
    fc = free_cols[0]
    w_frac = [Fraction(0)] * n
    w_frac[fc] = Fraction(1)
    for row_idx, pc in enumerate(piv_cols):
        w_frac[pc] = -R[row_idx][fc]
    den = 1
    for x in w_frac:
        den = lcm(den, x.denominator)
    w_int = [int(x * den) for x in w_frac]
    assert np.any(np.array(w_int) != 0) and np.all(M @ np.array(w_int, dtype=np.int64) == 0)
    return w_int


def try_tight_or_fallback(
    A: np.ndarray, idxs: list[int], tight: tuple[int, int], fallback: tuple[int, int], mode: str
) -> tuple[np.ndarray, int, int]:
    try:
        U, _ = find_dd_subspace(A, idxs, tight[0], tight[1], mode, max_scale=50000)
        return U, tight[0], tight[1]
    except RuntimeError:
        U, _ = find_dd_subspace(A, idxs, fallback[0], fallback[1], mode)
        return U, fallback[0], fallback[1]


def main() -> int:
    gen = json.loads((RESULTS / "fullerenes_general_n20_100.json").read_text(encoding="utf-8"))
    ipr = json.loads((RESULTS / "fullerenes_ipr_n60_140.json").read_text(encoding="utf-8"))

    k4_edges = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
    pet_edges = [
        [0, 1], [1, 2], [2, 3], [3, 4], [4, 0],
        [5, 7], [7, 9], [9, 6], [6, 8], [8, 5],
        [0, 5], [1, 6], [2, 7], [3, 8], [4, 9],
    ]
    c20_edges = [r for r in gen["per_n_best_R"] if r["n"] == 20][0]["edges"]
    c32_edges = [r for r in gen["per_n_best_R"] if r["n"] == 32][0]["edges"]
    c60_edges = [r for r in ipr["per_n_best_R"] if r["n"] == 60][0]["edges"]

    print("Generating certificates...")

    specs = [
        ("K4", 4, k4_edges, [
            ("hi_lt", [1, 2, 3], (1000, -999), (1000, -999), "lt"),
            ("lo_gt", [0, 1, 2], (1000, -1001), (1000, -1001), "gt"),
        ]),
        ("Petersen", 10, pet_edges, [
            ("hi_lt", [4, 5, 6, 7, 8, 9], (1000, 1001), (1000, 1001), "lt"),
            ("lo_gt", [0, 1, 2, 3, 4, 5], (1000, 999), (1000, 999), "gt"),
        ]),
        ("C20", 20, c20_edges, [
            ("hi_lt", list(range(9, 20)), (100000, 1), (10000, 1), "lt"),
            ("lo_gt", list(range(0, 11)), (100000, -1), (10000, -1), "gt"),
        ]),
        ("C32", 32, c32_edges, [
            ("hi_lt", list(range(15, 32)), (1000000, 618035), (10000, 6181), "lt"),
            ("hi_gt", list(range(0, 16)), (1000000, 618033), (10000, 6180), "gt"),
            ("lo_gt", list(range(0, 17)), (1000, 250), (1000, 250), "gt"),
        ]),
        ("C60", 60, c60_edges, [
            ("hi_lt", list(range(29, 60)), (1000000, 618035), (10000, 6181), "lt"),
            ("hi_gt", list(range(0, 30)), (1000000, 618033), (10000, 6180), "gt"),
            ("lo_gt", list(range(0, 31)), (1000, -140), (1000, -140), "gt"),
        ]),
    ]

    actual_bounds: dict[str, dict[str, tuple[int, int, int]]] = {}
    cert_blocks = []
    for name, n, edges, checks in specs:
        print(f"=== {name} (n={n}) ===")
        nbrs = edges_to_nbrs(n, edges)
        A = adj_matrix_int(n, edges)
        actual_bounds[name] = {}
        lines = []
        lines.append(f"def nbrs{name} : Array (Nat × Nat × Nat) :=\n  {fmt_nbrs(nbrs)}\n")
        lines.append(f"def graph{name} : SimpleGraph (Fin {n}) := cubicGraphOfNbrs {n} nbrs{name}\n")
        lines.append(f"lemma valid_{name} : validCubicNbrs {n} nbrs{name} = true := by decide\n")
        if name != "K4":
            lines.append(f"lemma girth5_{name} : isGirthGe5 {n} nbrs{name} = true := by decide\n")
        for tag, idxs, tight, fallback, mode in checks:
            print(f"  {tag}: m={len(idxs)}, trying {tight[1]}/{tight[0]} ({mode})")
            U, p, q = try_tight_or_fallback(A, idxs, tight, fallback, mode)
            m = U.shape[1]
            actual_bounds[name][tag] = (m, p, q)
            dname = f"certU_{name}_{tag}"
            lines.append(fmt_mat_split(dname, U) + "\n")
            opt = (
                "set_option maxRecDepth 4096 in\n"
                "set_option maxHeartbeats 4000000 in\n"
                "-- pure kernel decide for 60-vertex integer matrix certificate\n"
                if n >= 60 else ""
            )
            if mode == "lt":
                lines.append(
                    f"{opt}lemma check_{name}_{tag} :\n"
                    f"    checkCertLt {n} {m} nbrs{name} {dname} {p} ({q}) = true := by decide\n"
                )
            else:
                lines.append(
                    f"{opt}lemma check_{name}_{tag} :\n"
                    f"    checkCertGt {n} {m} nbrs{name} {dname} {p} ({q}) = true := by decide\n"
                )
        if name in ("C32", "C60"):
            w = find_phi_witness(A)
            print(
                f"  phi^-1 algebraic witness (A^2+A-I)w=0: "
                f"nnz={sum(x != 0 for x in w)}, max|w|={max(abs(x) for x in w)}"
            )
            ws = ", ".join(str(x) for x in w)
            lines.append(f"def phiWitness{name} : Array ℤ := #[{ws}]\n")
            lines.append(
                f"lemma phiWitness{name}_check :\n"
                f"    checkPhiRoot {n} nbrs{name} phiWitness{name} = true := by decide\n"
            )
        cert_blocks.append((name, n, "\n".join(lines)))

    # Build graph-level bound theorems matching actual_bounds verbatim!
    k4_hi = actual_bounds["K4"]["hi_lt"]
    k4_lo = actual_bounds["K4"]["lo_gt"]
    pt_hi = actual_bounds["Petersen"]["hi_lt"]
    pt_lo = actual_bounds["Petersen"]["lo_gt"]
    c20_hi = actual_bounds["C20"]["hi_lt"]
    c20_lo = actual_bounds["C20"]["lo_gt"]
    c32_hlt = actual_bounds["C32"]["hi_lt"]
    c32_hgt = actual_bounds["C32"]["hi_gt"]
    c32_lgt = actual_bounds["C32"]["lo_gt"]
    c60_hlt = actual_bounds["C60"]["hi_lt"]
    c60_hgt = actual_bounds["C60"]["hi_gt"]
    c60_lgt = actual_bounds["C60"]["lo_gt"]

    summary_theorems = f"""
/-! ## Graph-Level Certified Spectral Bounds -/

/-- Certified bounds for `K4`: `999/1000 < R(K4) < 1001/1000`. -/
theorem k4_hlIndex_bounds :
    (999 / 1000 : ℝ) < hlIndex (by decide : 0 < 4) graphK4 ∧
      hlIndex (by decide : 0 < 4) graphK4 < (1001 / 1000 : ℝ) := by
  have h1 := certLt_sound (by decide : 0 < {k4_hi[0]}) (by decide : {k4_hi[0]} ≤ 4)
    nbrsK4 valid_K4 certU_K4_hi_lt {k4_hi[1]} ({k4_hi[2]}) (by norm_num) check_K4_hi_lt
  have h2 := certGt_sound (by decide : 0 < {k4_lo[0]}) (by decide : {k4_lo[0]} ≤ 4)
    nbrsK4 valid_K4 certU_K4_lo_gt {k4_lo[1]} ({k4_lo[2]}) (by norm_num) check_K4_lo_gt
  have hhp : hPlus (by decide : 0 < 4) graphK4 < (-999 / 1000 : ℝ) := by
    have : ((-999 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) = (-999 / 1000 : ℝ) := by norm_num
    rw [this] at h1
    exact h1
  have hhm : (-1001 / 1000 : ℝ) < hMinus (by decide : 0 < 4) graphK4 := by
    have : ((-1001 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) = (-1001 / 1000 : ℝ) := by norm_num
    rw [this] at h2
    exact h2
  have hle := matHMinus_le_matHPlus (by decide : 0 < 4) (adjMatrix_isHermitian graphK4)
  constructor
  · have hpos : (999 / 1000 : ℝ) < |hPlus (by decide : 0 < 4) graphK4| := by
      rw [abs_of_neg (by linarith)]; linarith
    exact lt_of_lt_of_le hpos (le_max_left _ _)
  · unfold hlIndex matHLIndex
    unfold hPlus at hhp; unfold hMinus at hhm
    exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Certified bounds for the Petersen graph: `999/1000 < R(Petersen) < 1001/1000`. -/
theorem petersen_hlIndex_bounds :
    (999 / 1000 : ℝ) < hlIndex (by decide : 0 < 10) graphPetersen ∧
      hlIndex (by decide : 0 < 10) graphPetersen < (1001 / 1000 : ℝ) := by
  have h1 := certLt_sound (by decide : 0 < {pt_hi[0]}) (by decide : {pt_hi[0]} ≤ 10)
    nbrsPetersen valid_Petersen certU_Petersen_hi_lt {pt_hi[1]} ({pt_hi[2]}) (by norm_num)
    check_Petersen_hi_lt
  have h2 := certGt_sound (by decide : 0 < {pt_lo[0]}) (by decide : {pt_lo[0]} ≤ 10)
    nbrsPetersen valid_Petersen certU_Petersen_lo_gt {pt_lo[1]} ({pt_lo[2]}) (by norm_num)
    check_Petersen_lo_gt
  have hhp : hPlus (by decide : 0 < 10) graphPetersen < (1001 / 1000 : ℝ) := by
    have : ((1001 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) = (1001 / 1000 : ℝ) := by norm_num
    rw [this] at h1
    exact h1
  have hhm : (999 / 1000 : ℝ) < hMinus (by decide : 0 < 10) graphPetersen := by
    have : ((999 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) = (999 / 1000 : ℝ) := by norm_num
    rw [this] at h2
    exact h2
  have hle := matHMinus_le_matHPlus (by decide : 0 < 10) (adjMatrix_isHermitian graphPetersen)
  constructor
  · have hpos : (999 / 1000 : ℝ) < |hPlus (by decide : 0 < 10) graphPetersen| := by
      unfold hPlus; unfold hMinus at hhm
      rw [abs_of_pos (by linarith)]; linarith
    exact lt_of_lt_of_le hpos (le_max_left _ _)
  · unfold hlIndex matHLIndex
    unfold hPlus at hhp; unfold hMinus at hhm
    exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Certified bound for `C20` (dodecahedron fullerene): `R(C20) < {c20_hi[2]}/{c20_hi[1]}`. -/
theorem c20_hlIndex_lt :
    hlIndex (by decide : 0 < 20) graphC20 < ({c20_hi[2]} / {c20_hi[1]} : ℝ) := by
  have h1 := certLt_sound (by decide : 0 < {c20_hi[0]}) (by decide : {c20_hi[0]} ≤ 20)
    nbrsC20 valid_C20 certU_C20_hi_lt {c20_hi[1]} ({c20_hi[2]}) (by norm_num) check_C20_hi_lt
  have h2 := certGt_sound (by decide : 0 < {c20_lo[0]}) (by decide : {c20_lo[0]} ≤ 20)
    nbrsC20 valid_C20 certU_C20_lo_gt {c20_lo[1]} ({c20_lo[2]}) (by norm_num) check_C20_lo_gt
  have hhp : hPlus (by decide : 0 < 20) graphC20 < ({c20_hi[2]} / {c20_hi[1]} : ℝ) := by
    have : (({c20_hi[2]} : ℤ) : ℝ) / (({c20_hi[1]} : ℤ) : ℝ) =
        ({c20_hi[2]} / {c20_hi[1]} : ℝ) := by norm_num
    rw [this] at h1
    exact h1
  have hhm : (-{c20_hi[2]} / {c20_hi[1]} : ℝ) < hMinus (by decide : 0 < 20) graphC20 := by
    have : (({c20_lo[2]} : ℤ) : ℝ) / (({c20_lo[1]} : ℤ) : ℝ) =
        (-{c20_hi[2]} / {c20_hi[1]} : ℝ) := by norm_num
    rw [this] at h2
    exact h2
  have hle := matHMinus_le_matHPlus (by decide : 0 < 20) (adjMatrix_isHermitian graphC20)
  unfold hlIndex matHLIndex
  unfold hPlus at hhp; unfold hMinus at hhm
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Certified median bounds for extremal `C32`. -/
theorem c32_median_bounds :
    ({c32_hgt[2]} / {c32_hgt[1]} : ℝ) < hPlus (by decide : 0 < 32) graphC32 ∧
      hPlus (by decide : 0 < 32) graphC32 < ({c32_hlt[2]} / {c32_hlt[1]} : ℝ) ∧
      ({c32_lgt[2]} / {c32_lgt[1]} : ℝ) < hMinus (by decide : 0 < 32) graphC32 := by
  have h1 := certGt_sound (by decide : 0 < {c32_hgt[0]}) (by decide : {c32_hgt[0]} ≤ 32)
    nbrsC32 valid_C32 certU_C32_hi_gt {c32_hgt[1]} ({c32_hgt[2]}) (by norm_num) check_C32_hi_gt
  have h2 := certLt_sound (by decide : 0 < {c32_hlt[0]}) (by decide : {c32_hlt[0]} ≤ 32)
    nbrsC32 valid_C32 certU_C32_hi_lt {c32_hlt[1]} ({c32_hlt[2]}) (by norm_num) check_C32_hi_lt
  have h3 := certGt_sound (by decide : 0 < {c32_lgt[0]}) (by decide : {c32_lgt[0]} ≤ 32)
    nbrsC32 valid_C32 certU_C32_lo_gt {c32_lgt[1]} ({c32_lgt[2]}) (by norm_num) check_C32_lo_gt
  refine ⟨?_, ?_, ?_⟩
  · have : (({c32_hgt[2]} : ℤ) : ℝ) / (({c32_hgt[1]} : ℤ) : ℝ) =
        ({c32_hgt[2]} / {c32_hgt[1]} : ℝ) := by norm_num
    rw [this] at h1; exact h1
  · have : (({c32_hlt[2]} : ℤ) : ℝ) / (({c32_hlt[1]} : ℤ) : ℝ) =
        ({c32_hlt[2]} / {c32_hlt[1]} : ℝ) := by norm_num
    rw [this] at h2; exact h2
  · have : (({c32_lgt[2]} : ℤ) : ℝ) / (({c32_lgt[1]} : ℤ) : ℝ) =
        ({c32_lgt[2]} / {c32_lgt[1]} : ℝ) := by norm_num
    rw [this] at h3; exact h3

/-- Certified median bounds for `Ih-C60`. -/
theorem c60_median_bounds :
    ({c60_hgt[2]} / {c60_hgt[1]} : ℝ) < hPlus (by decide : 0 < 60) graphC60 ∧
      hPlus (by decide : 0 < 60) graphC60 < ({c60_hlt[2]} / {c60_hlt[1]} : ℝ) ∧
      ({c60_lgt[2]} / {c60_lgt[1]} : ℝ) < hMinus (by decide : 0 < 60) graphC60 := by
  have h1 := certGt_sound (by decide : 0 < {c60_hgt[0]}) (by decide : {c60_hgt[0]} ≤ 60)
    nbrsC60 valid_C60 certU_C60_hi_gt {c60_hgt[1]} ({c60_hgt[2]}) (by norm_num) check_C60_hi_gt
  have h2 := certLt_sound (by decide : 0 < {c60_hlt[0]}) (by decide : {c60_hlt[0]} ≤ 60)
    nbrsC60 valid_C60 certU_C60_hi_lt {c60_hlt[1]} ({c60_hlt[2]}) (by norm_num) check_C60_hi_lt
  have h3 := certGt_sound (by decide : 0 < {c60_lgt[0]}) (by decide : {c60_lgt[0]} ≤ 60)
    nbrsC60 valid_C60 certU_C60_lo_gt {c60_lgt[1]} ({c60_lgt[2]}) (by norm_num) check_C60_lo_gt
  refine ⟨?_, ?_, ?_⟩
  · have : (({c60_hgt[2]} : ℤ) : ℝ) / (({c60_hgt[1]} : ℤ) : ℝ) =
        ({c60_hgt[2]} / {c60_hgt[1]} : ℝ) := by norm_num
    rw [this] at h1; exact h1
  · have : (({c60_hlt[2]} : ℤ) : ℝ) / (({c60_hlt[1]} : ℤ) : ℝ) =
        ({c60_hlt[2]} / {c60_hlt[1]} : ℝ) := by norm_num
    rw [this] at h2; exact h2
  · have : (({c60_lgt[2]} : ℤ) : ℝ) / (({c60_lgt[1]} : ℤ) : ℝ) =
        ({c60_lgt[2]} / {c60_lgt[1]} : ℝ) := by norm_num
    rw [this] at h3; exact h3
"""

    header = r"""/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib
public import Track7HLIndex.Basic
public import Track7HLIndex.SubspaceCertificate

/-!
# Track 7: Kernel-Verified Spectral Certificates for Extremal Graphs & Fullerenes

All certificates are verified in the **standard Lean 4.36.0 kernel** using structural recursion
(`finSumInt`) and 3-neighbor adjacency lists (`Array (Nat × Nat × Nat)`) — pure kernel
reduction with no placeholders, no bypass tactics, and no custom axioms.

Certified graphs:
- **`K4`** (`n = 4`): 3-regular, `999/1000 < R(K4) < 1001/1000`.
- **`Petersen`** (`n = 10`): 3-regular, girth ≥ 5, `999/1000 < R(Petersen) < 1001/1000`.
- **`C20`** (`n = 20`, dodecahedron fullerene): 3-regular, girth ≥ 5,
  `R(C20) < __C20_HI__`.
- **`C32`** (`n = 32`, smallest golden-ratio-conjugate fullerene): 3-regular, girth ≥ 5,
  `__C32_HGT__ < h+(C32) < __C32_HLT__`,
  `__C32_LGT__ < h-(C32)`, and exact `(A^2+A-I)w = 0` witness.
- **`Ih-C60`** (`n = 60`, Buckminsterfullerene, unique IPR global maximizer): 3-regular,
  girth ≥ 5, `__C60_HGT__ < h+(C60) < __C60_HLT__`,
  `__C60_LGT__ < h-(C60)`, and exact `(A^2+A-I)w = 0` witness.
-/

@[expose] public section

namespace Track7HLIndex

open Matrix BigOperators

set_option linter.style.longLine false

/-- Lookup neighbor triple safely (defaults to `(0,0,0)` out of bounds). -/
def getNbr (nbrs : Array (Nat × Nat × Nat)) (i : Nat) : Nat × Nat × Nat :=
  nbrs.getD i (0, 0, 0)

/-- Boolean adjacency predicate on a 3-regular neighbor list. -/
def isNbr (nbrs : Array (Nat × Nat × Nat)) (i j : Nat) : Bool :=
  let t := getNbr nbrs i
  t.1 == j || t.2.1 == j || t.2.2 == j

/-- Structural recursion sum over `Fin n` (fast inside the Lean 4 kernel). -/
def finSumInt : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + finSumInt n (fun i => f i.succ)

lemma finSumInt_eq_sum (n : ℕ) (f : Fin n → ℤ) :
    finSumInt n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    rw [finSumInt, Fin.sum_univ_succ, ih]

/-- Boolean validator for a simple 3-regular graph on `Fin n`. -/
def validCubicNbrs (n : ℕ) (nbrs : Array (Nat × Nat × Nat)) : Bool :=
  nbrs.size == n &&
  (List.range n).all fun i =>
    let t := getNbr nbrs i
    t.1 < t.2.1 && t.2.1 < t.2.2 && t.2.2 < n &&
    t.1 != i && t.2.1 != i && t.2.2 != i &&
    isNbr nbrs t.1 i && isNbr nbrs t.2.1 i && isNbr nbrs t.2.2 i

/-- Boolean checker certifying no triangles and no 4-cycles (girth ≥ 5). -/
def isGirthGe5 (n : ℕ) (nbrs : Array (Nat × Nat × Nat)) : Bool :=
  (List.range n).all fun i =>
    let ti := getNbr nbrs i
    !isNbr nbrs ti.1 ti.2.1 && !isNbr nbrs ti.1 ti.2.2 && !isNbr nbrs ti.2.1 ti.2.2 &&
    (List.range n).all fun j =>
      if j <= i then true
      else
        let c := (if isNbr nbrs j ti.1 then 1 else 0) +
                 (if isNbr nbrs j ti.2.1 then 1 else 0) +
                 (if isNbr nbrs j ti.2.2 then 1 else 0)
        c <= 1

/-- SimpleGraph induced by a 3-regular neighbor list (symmetric closure by construction). -/
def cubicGraphOfNbrs (n : ℕ) (nbrs : Array (Nat × Nat × Nat)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (isNbr nbrs i.val j.val = true ∨ isNbr nbrs j.val i.val = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Integer adjacency matrix matching `cubicGraphOfNbrs`. -/
def cubicAdjInt (n : ℕ) (nbrs : Array (Nat × Nat × Nat)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if i ≠ j ∧ (isNbr nbrs i.val j.val = true ∨ isNbr nbrs j.val i.val = true) then 1 else 0

lemma adjMatrix_cubic_eq (n : ℕ) (nbrs : Array (Nat × Nat × Nat)) :
    ∀ i j : Fin n, adjMatrix (cubicGraphOfNbrs n nbrs) i j = (cubicAdjInt n nbrs i j : ℝ) := by
  intro i j
  unfold adjMatrix cubicAdjInt cubicGraphOfNbrs
  by_cases h : i ≠ j ∧ (isNbr nbrs i.val j.val = true ∨ isNbr nbrs j.val i.val = true)
  · simp [h]
  · simp [h]

lemma validCubic_bounds (n : ℕ) (nbrs : Array (Nat × Nat × Nat))
    (hval : validCubicNbrs n nbrs = true) (i : Fin n) :
    (getNbr nbrs i.val).1 < (getNbr nbrs i.val).2.1 ∧
      (getNbr nbrs i.val).2.1 < (getNbr nbrs i.val).2.2 ∧
      (getNbr nbrs i.val).2.2 < n := by
  simp only [validCubicNbrs, Bool.and_eq_true, List.all_eq_true, List.mem_range,
             decide_eq_true_eq] at hval
  have hi := hval.2 i.val i.isLt
  exact ⟨hi.1.1.1.1.1.1.1.1, hi.1.1.1.1.1.1.1.2, hi.1.1.1.1.1.1.2⟩

/-- For a valid cubic neighbor list, `∑_j A_int i j * v j = v t.1 + v t.2.1 + v t.2.2`. -/
lemma cubic_mulVec_eq (n : ℕ) (nbrs : Array (Nat × Nat × Nat))
    (hval : validCubicNbrs n nbrs = true) (v : Fin n → ℤ) (i : Fin n) :
    ∑ j : Fin n, cubicAdjInt n nbrs i j * v j =
      v ⟨(getNbr nbrs i.val).1,
          by have hb := validCubic_bounds n nbrs hval i; omega⟩ +
      v ⟨(getNbr nbrs i.val).2.1,
          by have hb := validCubic_bounds n nbrs hval i; omega⟩ +
      v ⟨(getNbr nbrs i.val).2.2,
          by have hb := validCubic_bounds n nbrs hval i; omega⟩ := by
  simp only [validCubicNbrs, Bool.and_eq_true, List.all_eq_true, List.mem_range,
             decide_eq_true_eq, bne_iff_ne] at hval
  have hi := hval.2 i.val i.isLt
  have h12 : (getNbr nbrs i.val).1 < (getNbr nbrs i.val).2.1 := hi.1.1.1.1.1.1.1.1
  have h23 : (getNbr nbrs i.val).2.1 < (getNbr nbrs i.val).2.2 := hi.1.1.1.1.1.1.1.2
  have h3n : (getNbr nbrs i.val).2.2 < n := hi.1.1.1.1.1.1.2
  have hsym : ∀ j : Fin n, isNbr nbrs j.val i.val = true → isNbr nbrs i.val j.val = true := by
    intro j hj
    have hjj := hval.2 j.val j.isLt
    simp only [isNbr, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with (h | h) | h
    · have := hjj.1.1.2; rw [h] at this; exact this
    · have := hjj.1.2; rw [h] at this; exact this
    · have := hjj.2; rw [h] at this; exact this
  have hne_i : ∀ j : Fin n, isNbr nbrs i.val j.val = true → i ≠ j := by
    intro j hj heq
    subst heq
    simp only [isNbr, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with (h | h) | h
    · exact hi.1.1.1.1.1.2 h
    · exact hi.1.1.1.1.2 h
    · exact hi.1.1.1.2 h
  let j1 : Fin n := ⟨(getNbr nbrs i.val).1, by omega⟩
  let j2 : Fin n := ⟨(getNbr nbrs i.val).2.1, by omega⟩
  let j3 : Fin n := ⟨(getNbr nbrs i.val).2.2, by omega⟩
  have hset : ∀ j : Fin n,
      (i ≠ j ∧ (isNbr nbrs i.val j.val = true ∨ isNbr nbrs j.val i.val = true)) ↔
        j = j1 ∨ j = j2 ∨ j = j3 := by
    intro j
    constructor
    · intro h
      have hij : isNbr nbrs i.val j.val = true := by
        rcases h.2 with h1 | h2
        · exact h1
        · exact hsym j h2
      simp only [isNbr, Bool.or_eq_true, beq_iff_eq] at hij
      rcases hij with (h | h) | h
      · left; exact Fin.ext h.symm
      · right; left; exact Fin.ext h.symm
      · right; right; exact Fin.ext h.symm
    · intro h
      have hij : isNbr nbrs i.val j.val = true := by
        simp only [isNbr, Bool.or_eq_true, beq_iff_eq]
        rcases h with rfl | rfl | rfl
        · left; left; rfl
        · left; right; rfl
        · right; rfl
      exact ⟨hne_i j hij, Or.inl hij⟩
  have hS_eq : ∑ j : Fin n, cubicAdjInt n nbrs i j * v j =
      ∑ j ∈ ({j1, j2, j3} : Finset (Fin n)), v j := by
    have hsupp : ∀ j : Fin n, j ∉ ({j1, j2, j3} : Finset (Fin n)) →
        cubicAdjInt n nbrs i j * v j = 0 := by
      intro j hj
      have hnadj : ¬ (i ≠ j ∧ (isNbr nbrs i.val j.val = true ∨ isNbr nbrs j.val i.val = true)) := by
        rw [hset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; exact hj
      simp [cubicAdjInt, hnadj]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hsupp j hj)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hadj : i ≠ j ∧ (isNbr nbrs i.val j.val = true ∨ isNbr nbrs j.val i.val = true) := by
      rw [hset]; simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
    simp [cubicAdjInt, hadj]
  rw [hS_eq]
  have h12n : j1 ≠ j2 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j2] at this; omega
  have h13n : j1 ≠ j3 := fun h => by have := congr_arg Fin.val h; dsimp [j1, j3] at this; omega
  have h23n : j2 ≠ j3 := fun h => by have := congr_arg Fin.val h; dsimp [j2, j3] at this; omega
  rw [Finset.sum_insert (by simp [h12n, h13n]), Finset.sum_insert (by simp [h23n]),
      Finset.sum_singleton]
  ring

/-- Fast array lookup for integer matrix `U`. -/
def uGet (U : Array (Array ℤ)) (i a : Nat) : ℤ :=
  (U.getD i #[]).getD a 0

/-- Matrix conversion `Array (Array ℤ) → Matrix (Fin n) (Fin m) ℤ`. -/
def uMat (n m : ℕ) (U : Array (Array ℤ)) : Matrix (Fin n) (Fin m) ℤ :=
  fun i a => uGet U i.val a.val

/-- Entry `(a, b)` of `Q = Uᵀ (q I - p A) U` evaluated via structural recursion. -/
def qEntryLt (n : ℕ) (nbrs : Array (Nat × Nat × Nat)) (U : Array (Array ℤ))
    (p q : ℤ) (a b : Nat) : ℤ :=
  finSumInt n fun i =>
    let t := getNbr nbrs i.val
    uGet U i.val a * (q * uGet U i.val b - p * (uGet U t.1 b + uGet U t.2.1 b + uGet U t.2.2 b))

/-- Entry `(a, b)` of `Q = Uᵀ (p A - q I) U` evaluated via structural recursion. -/
def qEntryGt (n : ℕ) (nbrs : Array (Nat × Nat × Nat)) (U : Array (Array ℤ))
    (p q : ℤ) (a b : Nat) : ℤ :=
  finSumInt n fun i =>
    let t := getNbr nbrs i.val
    uGet U i.val a * (p * (uGet U t.1 b + uGet U t.2.1 b + uGet U t.2.2 b) - q * uGet U i.val b)

/-- Off-diagonal absolute row sum computed in `ℕ` for kernel speed. -/
def offSumNat (m a : ℕ) (f : ℕ → ℤ) : ℕ :=
  (List.range m).foldl (fun acc b => if b == a then acc else acc + (f b).natAbs) 0

/-- Check strict diagonal dominance and symmetry of `Q` for `λ < q / p`. -/
def checkCertLt (n m : ℕ) (nbrs : Array (Nat × Nat × Nat)) (U : Array (Array ℤ))
    (p q : ℤ) : Bool :=
  (List.range m).all fun a =>
    let diag := qEntryLt n nbrs U p q a a
    let off := offSumNat m a (fun b => qEntryLt n nbrs U p q a b)
    let sym := (List.range m).all fun b =>
      qEntryLt n nbrs U p q a b == qEntryLt n nbrs U p q b a
    sym && (off : ℤ) < diag

/-- Check strict diagonal dominance and symmetry of `Q` for `q / p < λ`. -/
def checkCertGt (n m : ℕ) (nbrs : Array (Nat × Nat × Nat)) (U : Array (Array ℤ))
    (p q : ℤ) : Bool :=
  (List.range m).all fun a =>
    let diag := qEntryGt n nbrs U p q a a
    let off := offSumNat m a (fun b => qEntryGt n nbrs U p q a b)
    let sym := (List.range m).all fun b =>
      qEntryGt n nbrs U p q a b == qEntryGt n nbrs U p q b a
    sym && (off : ℤ) < diag

lemma offSumNat_eq_sum (m a : ℕ) (f : ℕ → ℤ) (ha : a < m) :
    (offSumNat m a f : ℤ) = ∑ b ∈ Finset.univ.erase (⟨a, ha⟩ : Fin m), |f b.val| := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc b => if b == a then acc else acc + (f b).natAbs) init =
        init + (l.map (fun b => if b == a then 0 else (f b).natAbs)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split_ifs <;> omega
  have hrange : ∀ k : ℕ,
      ((List.range k).map (fun b => if b == a then 0 else (f b).natAbs)).sum =
        ∑ b ∈ Finset.range k, (if b == a then 0 else (f b).natAbs) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp
  have hnat : offSumNat m a f =
      ∑ b : Fin m, (if b.val == a then 0 else (f b.val).natAbs) := by
    unfold offSumNat
    rw [hfold, zero_add, hrange,
        ← Fin.sum_univ_eq_sum_range (fun b => if b == a then 0 else (f b).natAbs) m]
  rw [hnat, Nat.cast_sum]
  have hcast_term : ∀ b : Fin m,
      ((if b.val == a then 0 else (f b.val).natAbs : ℕ) : ℤ) =
        if b = ⟨a, ha⟩ then 0 else |f b.val| := by
    intro b
    by_cases h : b = ⟨a, ha⟩
    · subst h; simp
    · have hne : b.val ≠ a := fun hv => h (Fin.ext hv)
      simp [h, hne]
  rw [Finset.sum_congr rfl (fun b _ => hcast_term b)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : Fin m))]
  simp only [ite_true, zero_add]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hne : b ≠ ⟨a, ha⟩ := Finset.ne_of_mem_erase hb
  simp [hne]

/-- Bridge lemma: `checkCertLt = true` implies `sortedEigs < q / p`. -/
theorem certLt_sound {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n)
    (nbrs : Array (Nat × Nat × Nat)) (hval : validCubicNbrs n nbrs = true)
    (U : Array (Array ℤ)) (p q : ℤ) (hp : 0 < p)
    (hchk : checkCertLt n m nbrs U p q = true) :
    sortedEigs (adjMatrix_isHermitian (cubicGraphOfNbrs n nbrs)) ⟨n - m, by omega⟩ <
      (q : ℝ) / (p : ℝ) := by
  let Q : Matrix (Fin m) (Fin m) ℤ := fun a b => qEntryLt n nbrs U p q a.val b.val
  refine int_subspace_cert_lt hm0 hmn (adjMatrix_isHermitian (cubicGraphOfNbrs n nbrs))
    (cubicAdjInt n nbrs) (adjMatrix_cubic_eq n nbrs) (uMat n m U) p q hp Q ?_ ?_ ?_
  · intro a b
    dsimp [Q, qEntryLt, uMat]
    rw [finSumInt_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [cubic_mulVec_eq n nbrs hval (fun j => uGet U j.val b.val) i]
  · intro a b
    simp only [checkCertLt, Bool.and_eq_true, List.all_eq_true, List.mem_range,
               beq_iff_eq] at hchk
    exact (hchk a.val a.isLt).1 b.val b.isLt
  · intro a
    simp only [checkCertLt, Bool.and_eq_true, List.all_eq_true, List.mem_range,
               beq_iff_eq, decide_eq_true_eq] at hchk
    have ha : (offSumNat m a.val (fun b => qEntryLt n nbrs U p q a.val b) : ℤ) <
        qEntryLt n nbrs U p q a.val a.val := (hchk a.val a.isLt).2
    rw [offSumNat_eq_sum m a.val (fun b => qEntryLt n nbrs U p q a.val b) a.isLt] at ha
    exact ha

/-- Bridge lemma: `checkCertGt = true` implies `q / p < sortedEigs`. -/
theorem certGt_sound {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n)
    (nbrs : Array (Nat × Nat × Nat)) (hval : validCubicNbrs n nbrs = true)
    (U : Array (Array ℤ)) (p q : ℤ) (hp : 0 < p)
    (hchk : checkCertGt n m nbrs U p q = true) :
    (q : ℝ) / (p : ℝ) <
      sortedEigs (adjMatrix_isHermitian (cubicGraphOfNbrs n nbrs)) ⟨m - 1, by omega⟩ := by
  let Q : Matrix (Fin m) (Fin m) ℤ := fun a b => qEntryGt n nbrs U p q a.val b.val
  refine int_subspace_cert_gt hm0 hmn (adjMatrix_isHermitian (cubicGraphOfNbrs n nbrs))
    (cubicAdjInt n nbrs) (adjMatrix_cubic_eq n nbrs) (uMat n m U) p q hp Q ?_ ?_ ?_
  · intro a b
    dsimp [Q, qEntryGt, uMat]
    rw [finSumInt_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [cubic_mulVec_eq n nbrs hval (fun j => uGet U j.val b.val) i]
  · intro a b
    simp only [checkCertGt, Bool.and_eq_true, List.all_eq_true, List.mem_range,
               beq_iff_eq] at hchk
    exact (hchk a.val a.isLt).1 b.val b.isLt
  · intro a
    simp only [checkCertGt, Bool.and_eq_true, List.all_eq_true, List.mem_range,
               beq_iff_eq, decide_eq_true_eq] at hchk
    have ha : (offSumNat m a.val (fun b => qEntryGt n nbrs U p q a.val b) : ℤ) <
        qEntryGt n nbrs U p q a.val a.val := (hchk a.val a.isLt).2
    rw [offSumNat_eq_sum m a.val (fun b => qEntryGt n nbrs U p q a.val b) a.isLt] at ha
    exact ha

/-- Checker for an exact nonzero integer witness `w` satisfying `(A^2 + A - I) w = 0`. -/
def checkPhiRoot (n : ℕ) (nbrs : Array (Nat × Nat × Nat)) (w : Array ℤ) : Bool :=
  w.size == n &&
  (List.range n).any (fun i => w.getD i 0 != 0) &&
  (List.range n).all fun i =>
    let ti := getNbr nbrs i
    let aw := fun j =>
      let tj := getNbr nbrs j
      w.getD tj.1 0 + w.getD tj.2.1 0 + w.getD tj.2.2 0
    (aw ti.1 + aw ti.2.1 + aw ti.2.2) + aw i - w.getD i 0 == 0
"""

    header = (
        header
        .replace("__C20_HI__", f"{c20_hi[2]}/{c20_hi[1]}")
        .replace("__C32_HGT__", f"{c32_hgt[2]}/{c32_hgt[1]}")
        .replace("__C32_HLT__", f"{c32_hlt[2]}/{c32_hlt[1]}")
        .replace("__C32_LGT__", f"{c32_lgt[2]}/{c32_lgt[1]}")
        .replace("__C60_HGT__", f"{c60_hgt[2]}/{c60_hgt[1]}")
        .replace("__C60_HLT__", f"{c60_hlt[2]}/{c60_hlt[1]}")
        .replace("__C60_LGT__", f"{c60_lgt[2]}/{c60_lgt[1]}")
    )

    footer_parts = [header]
    for name, n, block in cert_blocks:
        footer_parts.append(f"\n/-! ## {name} (`n = {n}`) -/\n")
        footer_parts.append(block)
    footer_parts.append(summary_theorems)
    footer_parts.append("\nend Track7HLIndex\n")

    OUT_LEAN.write_text("\n".join(footer_parts), encoding="utf-8")
    print(f"Wrote {OUT_LEAN.name} ({OUT_LEAN.stat().st_size / 1024:.1f} KB)")
    print("Actual certified bounds:", actual_bounds)
    return 0


if __name__ == "__main__":
    sys.exit(main())
