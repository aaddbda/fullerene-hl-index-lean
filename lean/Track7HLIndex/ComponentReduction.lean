/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib
public import Track7HLIndex.Basic
public import Track7HLIndex.SubspaceCertificate

/-!
# Track 7: Disjoint-Union Stability of the HL-Index

Proves that for symmetric matrices `A₁` (`n₁ × n₁`) and `A₂` (`n₂ × n₂`), the block-diagonal
direct sum `blockDiagMat A₁ A₂` satisfies:
  `R(A₁) ≤ b ∧ R(A₂) ≤ b → R(blockDiagMat A₁ A₂) ≤ b`.
Consequently, for disjoint unions of simple graphs `G₁ ⊔ G₂`:
  `R(G₁) ≤ b ∧ R(G₂) ≤ b → R(G₁ ⊔ G₂) ≤ b`.
This bridges connected theorems (such as Acharya–Jeter–Jiang 2025/2026) directly to
disconnected planar subcubic graphs.
-/

@[expose] public section

namespace Track7HLIndex

open Matrix BigOperators

/-- Block-diagonal matrix on `Fin (n₁ + n₂)`. -/
def blockDiagMat {n₁ n₂ : ℕ} (A₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₂) ℝ) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ :=
  fun i j =>
    if h1 : i.val < n₁ then
      if h2 : j.val < n₁ then A₁ ⟨i.val, h1⟩ ⟨j.val, h2⟩ else 0
    else
      if h2 : j.val < n₁ then 0 else A₂ ⟨i.val - n₁, by omega⟩ ⟨j.val - n₁, by omega⟩

lemma blockDiagMat_isHermitian {n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {A₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    (blockDiagMat A₁ A₂).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, blockDiagMat]
  split_ifs with h1 h2 h3
  · have h := congr_fun (congr_fun hA₁ ⟨i.val, h2⟩) ⟨j.val, h1⟩
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  · rfl
  · rfl
  · have h := congr_fun (congr_fun hA₂ ⟨i.val - n₁, by omega⟩) ⟨j.val - n₁, by omega⟩
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h

/-- Left embedding `ℝ^{n₁} →ₗ ℝ^{n₁ + n₂}` (zero-padding on the right). -/
noncomputable def embLeft (n₁ n₂ : ℕ) :
    EuclideanSpace ℝ (Fin n₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n₁ + n₂)) where
  toFun x := (WithLp.equiv 2 (Fin (n₁ + n₂) → ℝ)).symm
    (fun i => if h : i.val < n₁ then x ⟨i.val, h⟩ else 0)
  map_add' x y := by ext i; dsimp; split_ifs <;> simp
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp

/-- Right embedding `ℝ^{n₂} →ₗ ℝ^{n₁ + n₂}` (zero-padding on the left). -/
noncomputable def embRight (n₁ n₂ : ℕ) :
    EuclideanSpace ℝ (Fin n₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n₁ + n₂)) where
  toFun x := (WithLp.equiv 2 (Fin (n₁ + n₂) → ℝ)).symm
    (fun i => if h : i.val < n₁ then 0 else x ⟨i.val - n₁, by omega⟩)
  map_add' x y := by ext i; dsimp; split_ifs <;> simp
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp

lemma norm_sq_add_block {n₁ n₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin n₁)) (y : EuclideanSpace ℝ (Fin n₂)) :
    ‖embLeft n₁ n₂ x + embRight n₁ n₂ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hsq : ∀ {k : ℕ} (v : EuclideanSpace ℝ (Fin k)), ‖v‖ ^ 2 = ∑ i : Fin k, (v i) ^ 2 := by
    intro k v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, hsq, hsq, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (embLeft n₁ n₂ x (Fin.castAdd n₂ i) + embRight n₁ n₂ y (Fin.castAdd n₂ i)) ^ 2 = _
    simp [embLeft, embRight, i.isLt]
  · refine Finset.sum_congr rfl fun j _ => ?_
    change (embLeft n₁ n₂ x (Fin.natAdd n₁ j) + embRight n₁ n₂ y (Fin.natAdd n₁ j)) ^ 2 = _
    have hge : ¬ (n₁ + j.val < n₁) := by omega
    simp [embLeft, embRight, hge]

lemma inner_blockDiagMat {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (x : EuclideanSpace ℝ (Fin n₁)) (y : EuclideanSpace ℝ (Fin n₂)) :
    @inner ℝ _ _ (embLeft n₁ n₂ x + embRight n₁ n₂ y)
      (symLin (blockDiagMat A₁ A₂) (embLeft n₁ n₂ x + embRight n₁ n₂ y)) =
      @inner ℝ _ _ x (symLin A₁ x) + @inner ℝ _ _ y (symLin A₂ y) := by
  rw [inner_symLin, inner_symLin, inner_symLin]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add]
    have hrest : ∑ j : Fin n₂,
        (embLeft n₁ n₂ x + embRight n₁ n₂ y) (Fin.castAdd n₂ i) *
        blockDiagMat A₁ A₂ (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) *
        (embLeft n₁ n₂ x + embRight n₁ n₂ y) (Fin.natAdd n₁ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hge : ¬ (n₁ + j.val < n₁) := by omega
      simp [blockDiagMat, i.isLt, hge]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (embLeft n₁ n₂ x (Fin.castAdd n₂ i) + embRight n₁ n₂ y (Fin.castAdd n₂ i)) *
      blockDiagMat A₁ A₂ (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) *
      (embLeft n₁ n₂ x (Fin.castAdd n₂ j) + embRight n₁ n₂ y (Fin.castAdd n₂ j)) = _
    simp [embLeft, embRight, blockDiagMat, i.isLt, j.isLt]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add]
    have hgei : ¬ (n₁ + i.val < n₁) := by omega
    have hfirst : ∑ j : Fin n₁,
        (embLeft n₁ n₂ x + embRight n₁ n₂ y) (Fin.natAdd n₁ i) *
        blockDiagMat A₁ A₂ (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) *
        (embLeft n₁ n₂ x + embRight n₁ n₂ y) (Fin.castAdd n₂ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [blockDiagMat, hgei, j.isLt]
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgej : ¬ (n₁ + j.val < n₁) := by omega
    change (embLeft n₁ n₂ x (Fin.natAdd n₁ i) + embRight n₁ n₂ y (Fin.natAdd n₁ i)) *
      blockDiagMat A₁ A₂ (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) *
      (embLeft n₁ n₂ x (Fin.natAdd n₁ j) + embRight n₁ n₂ y (Fin.natAdd n₁ j)) = _
    simp [embLeft, embRight, blockDiagMat, hgei, hgej]

/-- Upper median bound for block-diagonal symmetric matrices:
`h+(A₁) ≤ b ∧ h+(A₂) ≤ b → h+(blockDiagMat A₁ A₂) ≤ b`. -/
theorem blockDiagMat_hPlus_le {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {A₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {A₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b : ℝ}
    (hb₁ : matHPlus hn₁ hA₁ ≤ b) (hb₂ : matHPlus hn₂ hA₂ ≤ b) :
    matHPlus (by omega : 0 < n₁ + n₂) (blockDiagMat_isHermitian hA₁ hA₂) ≤ b := by
  let m₁ := n₁ - medianHiIdx n₁
  let m₂ := n₂ - medianHiIdx n₂
  let S₁ : Finset (Fin n₁) := Finset.univ.filter (fun t => medianHiIdx n₁ ≤ t.val ∧ t.val < n₁)
  let S₂ : Finset (Fin n₂) := Finset.univ.filter (fun t => medianHiIdx n₂ ≤ t.val ∧ t.val < n₂)
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n₁)) :=
    Submodule.span ℝ ((fun t => hA₁.eigenvectorBasis (eigPermEquiv n₁ t)) '' (S₁ : Set (Fin n₁)))
  let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n₂)) :=
    Submodule.span ℝ ((fun t => hA₂.eigenvectorBasis (eigPermEquiv n₂ t)) '' (S₂ : Set (Fin n₂)))
  have hW₁_dim : Module.finrank ℝ W₁ = m₁ := by
    rw [finrank_span_eigSubset hA₁ S₁, card_fin_interval n₁ (medianHiIdx n₁) n₁
      (le_of_lt (medianHiIdx_lt hn₁)) le_rfl]
  have hW₂_dim : Module.finrank ℝ W₂ = m₂ := by
    rw [finrank_span_eigSubset hA₂ S₂, card_fin_interval n₂ (medianHiIdx n₂) n₂
      (le_of_lt (medianHiIdx_lt hn₂)) le_rfl]
  have hq₁ : ∀ x ∈ W₁, @inner ℝ _ _ x (symLin A₁ x) ≤ b * ‖x‖ ^ 2 := by
    intro x hx
    rw [inner_symLin_eigenbasis hA₁ x, norm_sq_eigenbasis hA₁ x, Finset.mul_sum]
    conv_lhs => rw [← Equiv.sum_comp (eigPermEquiv n₁)]
    conv_rhs => rw [← Equiv.sum_comp (eigPermEquiv n₁)]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [eigPermEquiv_eq_sorted hA₁ t]
    by_cases ht : t ∈ S₁
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hle : sortedEigs hA₁ t ≤ b :=
        le_trans (sortedEigs_antitone hA₁ (show ⟨medianHiIdx n₁, medianHiIdx_lt hn₁⟩ ≤ t by
          change medianHiIdx n₁ ≤ t.val; exact ht.1)) hb₁
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · rw [repr_eq_zero_of_mem_span_eigSubset hA₁ S₁ hx ht]; simp
  have hq₂ : ∀ y ∈ W₂, @inner ℝ _ _ y (symLin A₂ y) ≤ b * ‖y‖ ^ 2 := by
    intro y hy
    rw [inner_symLin_eigenbasis hA₂ y, norm_sq_eigenbasis hA₂ y, Finset.mul_sum]
    conv_lhs => rw [← Equiv.sum_comp (eigPermEquiv n₂)]
    conv_rhs => rw [← Equiv.sum_comp (eigPermEquiv n₂)]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [eigPermEquiv_eq_sorted hA₂ t]
    by_cases ht : t ∈ S₂
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hle : sortedEigs hA₂ t ≤ b :=
        le_trans (sortedEigs_antitone hA₂ (show ⟨medianHiIdx n₂, medianHiIdx_lt hn₂⟩ ≤ t by
          change medianHiIdx n₂ ≤ t.val; exact ht.1)) hb₂
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · rw [repr_eq_zero_of_mem_span_eigSubset hA₂ S₂ hy ht]; simp
  let W₁' := W₁.map (embLeft n₁ n₂)
  let W₂' := W₂.map (embRight n₁ n₂)
  let W := W₁' ⊔ W₂'
  have hinjL : Function.Injective (embLeft n₁ n₂) := by
    intro x y h; ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin (n₁ + n₂)) => v (Fin.castAdd n₂ i)) h
    simpa [embLeft, i.isLt] using hi
  have hinjR : Function.Injective (embRight n₁ n₂) := by
    intro x y h; ext j
    have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin (n₁ + n₂)) => v (Fin.natAdd n₁ j)) h
    have hge : ¬ (n₁ + j.val < n₁) := by omega
    simpa [embRight, hge] using hj
  have hW₁'_dim : Module.finrank ℝ W₁' = m₁ := by
    have hcomp : LinearMap.range ((embLeft n₁ n₂).comp W₁.subtype) = W₁' := by
      ext z; simp [W₁']
    rw [← hcomp, LinearMap.finrank_range_of_inj (fun a b hab => Subtype.ext (hinjL hab)), hW₁_dim]
  have hW₂'_dim : Module.finrank ℝ W₂' = m₂ := by
    have hcomp : LinearMap.range ((embRight n₁ n₂).comp W₂.subtype) = W₂' := by
      ext z; simp [W₂']
    rw [← hcomp, LinearMap.finrank_range_of_inj (fun a b hab => Subtype.ext (hinjR hab)), hW₂_dim]
  have hdisj : W₁' ⊓ W₂' = ⊥ := by
    rw [eq_bot_iff]
    rintro z hz
    rcases hz with ⟨hz1, hz2⟩
    rcases hz1 with ⟨x, _, rfl⟩
    rcases hz2 with ⟨y, _, hxy⟩
    ext i
    by_cases hi : i.val < n₁
    · have := congr_arg (fun v : EuclideanSpace ℝ (Fin (n₁ + n₂)) => v i) hxy
      simpa [embLeft, embRight, hi] using this.symm
    · simp [embLeft, hi]
  have hW_dim : Module.finrank ℝ W = m₁ + m₂ := by
    have hG := Submodule.finrank_sup_add_finrank_inf_eq W₁' W₂'
    rw [hdisj, finrank_bot, add_zero, hW₁'_dim, hW₂'_dim] at hG
    exact hG
  have hquadW : ∀ z ∈ W, @inner ℝ _ _ z (symLin (blockDiagMat A₁ A₂) z) ≤ b * ‖z‖ ^ 2 := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    rw [inner_blockDiagMat, norm_sq_add_block]
    have h1 := hq₁ x hx
    have h2 := hq₂ y hy
    linarith
  have hm_pos : 0 < m₁ + m₂ := by have := medianHiIdx_lt hn₁; omega
  have hm_le : m₁ + m₂ ≤ n₁ + n₂ := by omega
  have hres := sortedEigs_le_of_subspace hm_pos hm_le
    (blockDiagMat_isHermitian hA₁ hA₂) W hW_dim hquadW
  have hidx_le : (n₁ + n₂) - (m₁ + m₂) ≤ medianHiIdx (n₁ + n₂) := by
    unfold m₁ m₂ medianHiIdx
    have := medianHiIdx_lt hn₁; have := medianHiIdx_lt hn₂; omega
  have hle_fin : (⟨(n₁ + n₂) - (m₁ + m₂), by omega⟩ : Fin (n₁ + n₂)) ≤
      ⟨medianHiIdx (n₁ + n₂), medianHiIdx_lt (by omega)⟩ := by
    change (n₁ + n₂) - (m₁ + m₂) ≤ medianHiIdx (n₁ + n₂); exact hidx_le
  exact le_trans (sortedEigs_antitone (blockDiagMat_isHermitian hA₁ hA₂) hle_fin) hres

/-- **Disjoint-Union HL-Index Stability**: if `R(A₁) ≤ b` and `R(A₂) ≤ b`, then
`R(blockDiagMat A₁ A₂) ≤ b`. -/
theorem blockDiagMat_hlIndex_le {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {A₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {A₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b : ℝ}
    (hb₁ : matHLIndex hn₁ hA₁ ≤ b) (hb₂ : matHLIndex hn₂ hA₂ ≤ b) :
    matHLIndex (by omega : 0 < n₁ + n₂) (blockDiagMat_isHermitian hA₁ hA₂) ≤ b := by
  rw [matHLIndex_le_iff] at hb₁ hb₂ ⊢
  refine ⟨blockDiagMat_hPlus_le hn₁ hn₂ hA₁ hA₂ hb₁.1 hb₂.1, ?_⟩
  -- Lower median via negation: matHMinus A = -matHPlus (-A)
  have hneg_eq : ∀ {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian),
      matHPlus hn hA.neg = -matHMinus hn hA := by
    intro n hn A hA
    unfold matHPlus matHMinus
    rw [sortedEigs_neg hA]
    congr 2; apply Fin.ext; dsimp; unfold medianHiIdx medianLoIdx; omega
  have hneg_block : blockDiagMat (-A₁) (-A₂) = -blockDiagMat A₁ A₂ := by
    ext i j; simp only [blockDiagMat, Matrix.neg_apply]; split_ifs <;> simp
  have hb₁n : matHPlus hn₁ hA₁.neg ≤ b := by rw [hneg_eq hn₁ hA₁]; linarith [hb₁.2]
  have hb₂n : matHPlus hn₂ hA₂.neg ≤ b := by rw [hneg_eq hn₂ hA₂]; linarith [hb₂.2]
  have hres := blockDiagMat_hPlus_le hn₁ hn₂ hA₁.neg hA₂.neg hb₁n hb₂n
  have hcast : matHPlus (by omega : 0 < n₁ + n₂) (blockDiagMat_isHermitian hA₁.neg hA₂.neg) =
      matHPlus (by omega : 0 < n₁ + n₂) (blockDiagMat_isHermitian hA₁ hA₂).neg := by
    have : ∀ {B C : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ}
        (hB : B.IsHermitian) (hC : C.IsHermitian), B = C →
        matHPlus (by omega : 0 < n₁ + n₂) hB = matHPlus (by omega : 0 < n₁ + n₂) hC := by
      rintro B _ hB hC rfl; rfl
    exact this _ _ hneg_block
  rw [hcast, hneg_eq (by omega) (blockDiagMat_isHermitian hA₁ hA₂)] at hres
  linarith

/-- Disjoint union of two simple graphs on `Fin (n₁ + n₂)`. -/
def disjointUnionGraph {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    SimpleGraph (Fin (n₁ + n₂)) where
  Adj i j :=
    if h1 : i.val < n₁ then
      if h2 : j.val < n₁ then G₁.Adj ⟨i.val, h1⟩ ⟨j.val, h2⟩ else False
    else
      if h2 : j.val < n₁ then False else G₂.Adj ⟨i.val - n₁, by omega⟩ ⟨j.val - n₁, by omega⟩
  symm := ⟨fun i j h => by
    by_cases h1 : i.val < n₁
    · by_cases h2 : j.val < n₁
      · simp only [h1, h2, ↓reduceDIte] at h ⊢
        exact G₁.symm.symm _ _ h
      · simp only [h1, h2, ↓reduceDIte] at h
    · by_cases h2 : j.val < n₁
      · simp only [h1, h2, ↓reduceDIte] at h
      · simp only [h1, h2, ↓reduceDIte] at h ⊢
        exact G₂.symm.symm _ _ h⟩
  loopless := ⟨fun i h => by
    by_cases h1 : i.val < n₁
    · simp only [h1, ↓reduceDIte] at h
      exact G₁.loopless.irrefl _ h
    · simp only [h1, ↓reduceDIte] at h
      exact G₂.loopless.irrefl _ h⟩

lemma adjMatrix_disjointUnion {n₁ n₂ : ℕ}
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    adjMatrix (disjointUnionGraph G₁ G₂) = blockDiagMat (adjMatrix G₁) (adjMatrix G₂) := by
  ext i j
  unfold adjMatrix disjointUnionGraph blockDiagMat
  by_cases h1 : i.val < n₁
  · by_cases h2 : j.val < n₁
    · by_cases ha : G₁.Adj ⟨i.val, h1⟩ ⟨j.val, h2⟩ <;> simp [h1, h2, ha]
    · simp [h1, h2]
  · by_cases h2 : j.val < n₁
    · simp [h1, h2]
    · by_cases hb : G₂.Adj ⟨i.val - n₁, by omega⟩ ⟨j.val - n₁, by omega⟩ <;> simp [h1, h2, hb]

/-- **Graph-Level Disjoint-Union HL-Index Stability**. -/
theorem hlIndex_disjointUnion_le {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) {b : ℝ}
    (hb₁ : hlIndex hn₁ G₁ ≤ b) (hb₂ : hlIndex hn₂ G₂ ≤ b) :
    hlIndex (by omega : 0 < n₁ + n₂) (disjointUnionGraph G₁ G₂) ≤ b := by
  have h := blockDiagMat_hlIndex_le hn₁ hn₂ (adjMatrix_isHermitian G₁) (adjMatrix_isHermitian G₂)
    hb₁ hb₂
  have hcongr : ∀ {B C : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ}
      (hB : B.IsHermitian) (hC : C.IsHermitian), B = C →
      matHLIndex (by omega : 0 < n₁ + n₂) hB = matHLIndex (by omega : 0 < n₁ + n₂) hC := by
    rintro B _ hB hC rfl; rfl
  unfold hlIndex
  rwa [hcongr _ _ (adjMatrix_disjointUnion G₁ G₂)]

end Track7HLIndex
