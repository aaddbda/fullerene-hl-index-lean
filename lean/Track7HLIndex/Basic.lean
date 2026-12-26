/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib

/-!
# Track 7: Core Definitions for the HOMO–LUMO Index (HL-Index)

For a finite simple graph `G` on `Fin n` (`n ≥ 1`), its real adjacency matrix
`adjMatrix G` is symmetric (`IsHermitian`). We sort its `n` real eigenvalues in
non-increasing order `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{n-1}` and define:
- `medianHiIdx n := (n - 1) / 2`  (1-based `⌊(n+1)/2⌋`)
- `medianLoIdx n := n / 2`        (1-based `⌈(n+1)/2⌉`)
- `hPlus G := sortedEigs (adjMatrix_isHermitian G) ⟨(n - 1) / 2, _⟩`
- `hMinus G := sortedEigs (adjMatrix_isHermitian G) ⟨n / 2, _⟩`
- `hlIndex G := max |hPlus G| |hMinus G|`
- `homoLumoGap G := hPlus G - hMinus G`
-/

@[expose] public section

namespace Track7HLIndex

open Matrix BigOperators

open Classical in
/-- Real adjacency matrix of a simple graph on `Fin n`. -/
noncomputable def adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then (1 : ℝ) else 0

lemma adjMatrix_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) : (adjMatrix G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, adjMatrix]
  rw [G.adj_comm]

lemma adjMatrix_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjMatrix G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact adjMatrix_isSymm G

/-- Order isomorphism `Fin n ≃o Fin (Fintype.card (Fin n))`. -/
def finCardIso (n : ℕ) : Fin n ≃o Fin (Fintype.card (Fin n)) :=
  Fin.castOrderIso (Fintype.card_fin n).symm

/-- Non-increasing sorted eigenvalues of a real symmetric (Hermitian) `n × n` matrix.
Index `0` is the largest eigenvalue `λ_1`, index `n - 1` is the smallest eigenvalue `λ_n`. -/
noncomputable def sortedEigs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i => hA.eigenvalues₀ (finCardIso n i)

/-- Verify `sortedEigs` is antitone (non-increasing). -/
lemma sortedEigs_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Antitone (sortedEigs hA) :=
  hA.eigenvalues₀_antitone.comp_monotone (finCardIso n).monotone

/-- 0-based upper median index `⌊(n+1)/2⌋ - 1 = (n - 1) / 2`. -/
def medianHiIdx (n : ℕ) : ℕ := (n - 1) / 2

/-- 0-based lower median index `⌈(n+1)/2⌉ - 1 = n / 2`. -/
def medianLoIdx (n : ℕ) : ℕ := n / 2

lemma medianHiIdx_lt {n : ℕ} (hn : 0 < n) : medianHiIdx n < n := by
  unfold medianHiIdx; omega

lemma medianLoIdx_lt {n : ℕ} (hn : 0 < n) : medianLoIdx n < n := by
  unfold medianLoIdx; omega

lemma medianHiIdx_le_medianLoIdx (n : ℕ) : medianHiIdx n ≤ medianLoIdx n := by
  unfold medianHiIdx medianLoIdx; omega

lemma medianIdx_even {m : ℕ} :
    medianHiIdx (2 * m) = m - 1 ∧ medianLoIdx (2 * m) = m := by
  unfold medianHiIdx medianLoIdx; omega

lemma medianIdx_odd {m : ℕ} :
    medianHiIdx (2 * m + 1) = m ∧ medianLoIdx (2 * m + 1) = m := by
  unfold medianHiIdx medianLoIdx; omega

/-- Upper median (HOMO) eigenvalue of a symmetric matrix `A`. -/
noncomputable def matHPlus {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  sortedEigs hA ⟨medianHiIdx n, medianHiIdx_lt hn⟩

/-- Lower median (LUMO) eigenvalue of a symmetric matrix `A`. -/
noncomputable def matHMinus {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  sortedEigs hA ⟨medianLoIdx n, medianLoIdx_lt hn⟩

/-- HL-index `R(A) = max(|h+(A)|, |h-(A)|)` of a symmetric matrix `A`. -/
noncomputable def matHLIndex {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  max |matHPlus hn hA| |matHMinus hn hA|

/-- Upper median (HOMO) eigenvalue of a simple graph `G` on `Fin n` (`n > 0`). -/
noncomputable def hPlus {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ℝ :=
  matHPlus hn (adjMatrix_isHermitian G)

/-- Lower median (LUMO) eigenvalue of a simple graph `G` on `Fin n` (`n > 0`). -/
noncomputable def hMinus {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ℝ :=
  matHMinus hn (adjMatrix_isHermitian G)

/-- HL-index `R(G) = max(|h+(G)|, |h-(G)|)` of a simple graph `G` on `Fin n` (`n > 0`). -/
noncomputable def hlIndex {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ℝ :=
  matHLIndex hn (adjMatrix_isHermitian G)

/-- HOMO–LUMO gap `h+(G) - h-(G)` of a simple graph `G` on `Fin n` (`n > 0`). -/
noncomputable def homoLumoGap {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ℝ :=
  hPlus hn G - hMinus hn G

lemma matHMinus_le_matHPlus {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : matHMinus hn hA ≤ matHPlus hn hA := by
  exact sortedEigs_antitone hA (medianHiIdx_le_medianLoIdx n)

lemma matHLIndex_le_iff {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {b : ℝ} :
    matHLIndex hn hA ≤ b ↔ matHPlus hn hA ≤ b ∧ -b ≤ matHMinus hn hA := by
  unfold matHLIndex
  rw [max_le_iff, abs_le, abs_le]
  have hle := matHMinus_le_matHPlus hn hA
  constructor
  · rintro ⟨⟨_, hp⟩, ⟨hm, _⟩⟩
    exact ⟨hp, hm⟩
  · rintro ⟨hp, hm⟩
    exact ⟨⟨by linarith, hp⟩, ⟨hm, by linarith⟩⟩

lemma homoLumoGap_nonneg {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    0 ≤ homoLumoGap hn G := by
  unfold homoLumoGap hPlus hMinus
  linarith [matHMinus_le_matHPlus hn (adjMatrix_isHermitian G)]

lemma hlIndex_nonneg {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    0 ≤ hlIndex hn G := by
  unfold hlIndex matHLIndex
  exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Sum of sorted eigenvalues equals the trace. -/
lemma sortedEigs_sum_eq_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∑ i : Fin n, sortedEigs hA i = A.trace := by
  rw [hA.trace_eq_sum_eigenvalues]
  unfold sortedEigs Matrix.IsHermitian.eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have h1 : ∑ i : Fin n, hA.eigenvalues₀ (finCardIso n i) =
      ∑ j : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ j :=
    Equiv.sum_comp (finCardIso n).toEquiv hA.eigenvalues₀
  have h2 : ∑ i : Fin n, hA.eigenvalues₀
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i) =
      ∑ j : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ j :=
    Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
      hA.eigenvalues₀
  rw [h1, h2]

end Track7HLIndex
