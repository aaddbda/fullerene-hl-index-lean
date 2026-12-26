/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib
public import Track7HLIndex.Basic

/-!
# Track 7: Subspace Eigenvalue Bounds & Diagonal-Dominance Certificates

Contains:
1. Self-contained **Courant–Fischer Dimension-Intersection Theorems**
   (`sortedEigs_lt_of_subspace`, `sortedEigs_le_of_subspace`, `sortedEigs_neg`,
   `lt_sortedEigs_of_subspace`, `le_sortedEigs_of_subspace`) via `hA.eigenvectorBasis`.
2. **Strict Diagonal Dominance ⇒ Positive Definiteness** (`diagDom_posDef`).
3. **Integer Subspace Certificate Bridge** (`int_subspace_cert_lt`, `int_subspace_cert_gt`):
   pure kernel-reducible integer arithmetic, without kernel bypasses.
-/

@[expose] public section

namespace Track7HLIndex

open Matrix BigOperators

/-- Real symmetric matrix action on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def symLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin

/-- Quadratic form `xᵀ A x` as inner product `⟪x, A x⟫`. -/
lemma inner_symLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ _ _ x (symLin A x) = ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, symLin, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
             Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j : Fin n, A i j * x j) * x i = ∑ j : Fin n, x i * A i j * x j
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Eigenvalue action of `symLin A` on `hA.eigenvectorBasis`. -/
lemma symLin_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    symLin A (hA.eigenvectorBasis i) = (hA.eigenvalues i) • (hA.eigenvectorBasis i) := by
  unfold symLin
  have h := hA.mulVec_eigenvectorBasis i
  ext j
  change (A *ᵥ (hA.eigenvectorBasis i).ofLp) j = hA.eigenvalues i * (hA.eigenvectorBasis i) j
  exact congr_fun h j

/-- Orthonormality inner product of `hA.eigenvectorBasis`. -/
lemma eigenvectorBasis_inner {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i j : Fin n) :
    @inner ℝ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis j) = if i = j then 1 else 0 := by
  exact orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j

/-- Spectral expansion of `⟪x, A x⟫` in the orthonormal eigenbasis. -/
lemma inner_symLin_eigenbasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ _ _ x (symLin A x) =
      ∑ i : Fin n, hA.eigenvalues i * (hA.eigenvectorBasis.repr x i) ^ 2 := by
  set b := hA.eigenvectorBasis
  have hx : x = ∑ i : Fin n, (b.repr x i) • b i := (b.sum_repr x).symm
  conv_lhs => rw [hx]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  have hsingle : ∀ j : Fin n,
      @inner ℝ _ _ ((b.repr x i) • b i) (symLin A ((b.repr x j) • b j)) =
        if j = i then hA.eigenvalues i * (b.repr x i) ^ 2 else 0 := by
    intro j
    rw [map_smul, symLin_eigenvector hA j, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, eigenvectorBasis_inner hA i j]
    by_cases hij : j = i
    · subst hij; simp; ring
    · have hne : i ≠ j := fun h => hij h.symm
      simp [hij, hne]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Parseval identity for `‖x‖^2` in the orthonormal eigenbasis. -/
lemma norm_sq_eigenbasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (hA.eigenvectorBasis.repr x i) ^ 2 := by
  set b := hA.eigenvectorBasis
  have h := b.sum_sq_inner_right x
  have hrepr : ∀ i : Fin n, b.repr x i = @inner ℝ _ _ (b i) x := fun i => b.repr_apply_apply x i
  simp_rw [hrepr]
  exact h.symm

/-- Permutation matching `sortedEigs hA` to `hA.eigenvalues`. -/
noncomputable def eigPermEquiv (n : ℕ) : Equiv.Perm (Fin n) :=
  (finCardIso n).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

lemma eigPermEquiv_eq_sorted {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    hA.eigenvalues (eigPermEquiv n i) = sortedEigs hA i := by
  unfold Matrix.IsHermitian.eigenvalues sortedEigs eigPermEquiv
  change hA.eigenvalues₀
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) (finCardIso n i))) =
    hA.eigenvalues₀ (finCardIso n i)
  rw [Equiv.symm_apply_apply]

/-- Helper: dimension of span of subset `S` of `eigenvectorBasis ∘ eigPermEquiv`. -/
lemma finrank_span_eigSubset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin n)) :
    Module.finrank ℝ
      (Submodule.span ℝ ((fun j => hA.eigenvectorBasis (eigPermEquiv n j)) '' (S : Set (Fin n)))) =
    S.card := by
  let σ := eigPermEquiv n
  have hli : LinearIndependent ℝ (fun j : S => hA.eigenvectorBasis (σ j.val)) :=
    hA.eigenvectorBasis.orthonormal.linearIndependent.comp
      (fun j : S => σ j.val)
      (fun a b h => Subtype.ext (σ.injective h))
  have hEq :
      Submodule.span ℝ ((fun j => hA.eigenvectorBasis (σ j)) '' (S : Set (Fin n))) =
      Submodule.span ℝ (Set.range (fun j : S => hA.eigenvectorBasis (σ j.val))) := by
    congr 1; ext v; simp [Set.mem_image, Set.mem_range]
  rw [hEq, finrank_span_eq_card hli, Fintype.card_coe]

/-- Helper: coordinate along `b (σ t)` vanishes for vectors in `span { b (σ u) | u ∈ S }`
when `t ∉ S`. -/
lemma repr_eq_zero_of_mem_span_eigSubset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (S : Finset (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Submodule.span ℝ
      ((fun j => hA.eigenvectorBasis (eigPermEquiv n j)) '' (S : Set (Fin n))))
    {t : Fin n} (ht : t ∉ S) :
    hA.eigenvectorBasis.repr x (eigPermEquiv n t) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, hu, rfl⟩
    rw [hA.eigenvectorBasis.repr_apply_apply, eigenvectorBasis_inner hA]
    have hne : eigPermEquiv n t ≠ eigPermEquiv n u := fun h => by
      have := (eigPermEquiv n).injective h
      subst this; exact ht hu
    simp [hne]
  · simp
  · intro u v _ _ hu hv; simp [hu, hv]
  · intro c u _ hu; simp [hu]

/-- Helper: card of `{ t : Fin n | a ≤ t.val ∧ t.val < b }` for `a ≤ b ≤ n`. -/
lemma card_fin_interval (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter (fun t : Fin n => a ≤ t.val ∧ t.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun t : Fin n => a ≤ t.val ∧ t.val < b)).card =
      (Finset.range (b - a)).card := by
    refine Finset.card_bij (fun t _ => t.val - a) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Finset.mem_range]; omega
    · intro t1 ht1 t2 ht2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨a + r, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hbij, Finset.card_range]

/-- Helper: nontrivial intersection of two subspaces whose dimensions sum to `> n`. -/
lemma exists_nonzero_mem_inf {n : ℕ}
    (W E : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hsum : n < Module.finrank ℝ W + Module.finrank ℝ E) :
    ∃ x : EuclideanSpace ℝ (Fin n), x ∈ W ∧ x ∈ E ∧ x ≠ 0 := by
  have hG := Submodule.finrank_sup_add_finrank_inf_eq W E
  have hsup : Module.finrank ℝ (W ⊔ E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ n := by
    have h1 := Submodule.finrank_le (W ⊔ E : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    rwa [finrank_euclideanSpace_fin] at h1
  have hinf_pos : 0 < Module.finrank ℝ (W ⊓ E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
    omega
  have : Nontrivial (W ⊓ E : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
    Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨x, hxW, hxE⟩, hne⟩ := exists_ne (0 : (W ⊓ E : Submodule ℝ (EuclideanSpace ℝ (Fin n))))
  exact ⟨x, hxW, hxE, fun h0 => hne (Subtype.ext h0)⟩

/-- **Courant–Fischer Dimension-Intersection Lemma (Strict Upper Bound)**.
If `W` has dimension `m` (`0 < m ≤ n`) and `⟪x, A x⟫ < α * ‖x‖^2` for all nonzero `x ∈ W`,
then `sortedEigs hA ⟨n - m, _⟩ < α`. -/
theorem sortedEigs_lt_of_subspace {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hWdim : Module.finrank ℝ W = m)
    {α : ℝ}
    (hquad : ∀ x ∈ W, x ≠ 0 → @inner ℝ _ _ x (symLin A x) < α * ‖x‖ ^ 2) :
    sortedEigs hA ⟨n - m, by omega⟩ < α := by
  set k := n - m + 1
  set σ := eigPermEquiv n
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val < k)
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ ((fun j => hA.eigenvectorBasis (σ j)) '' (S : Set (Fin n)))
  have hEdim : Module.finrank ℝ E = k := by
    rw [finrank_span_eigSubset hA S, card_fin_interval n 0 k (by omega) (by omega)]; omega
  obtain ⟨x, hxW, hxE, hxne⟩ := exists_nonzero_mem_inf W E (by rw [hWdim, hEdim]; omega)
  have hlow : sortedEigs hA ⟨n - m, by omega⟩ * ‖x‖ ^ 2 ≤ @inner ℝ _ _ x (symLin A x) := by
    rw [norm_sq_eigenbasis hA x, inner_symLin_eigenbasis hA x, Finset.mul_sum]
    conv_lhs => rw [← Equiv.sum_comp σ]
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [eigPermEquiv_eq_sorted hA j]
    by_cases hj : j ∈ S
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hle : sortedEigs hA ⟨n - m, by omega⟩ ≤ sortedEigs hA j :=
        sortedEigs_antitone hA (show j ≤ ⟨n - m, by omega⟩ by change j.val ≤ n - m; omega)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · rw [repr_eq_zero_of_mem_span_eigSubset hA S hxE hj]; simp
  have hup := hquad x hxW hxne
  have hnp : 0 < ‖x‖ ^ 2 := by positivity
  nlinarith

/-- **Courant–Fischer Dimension-Intersection Lemma (Non-Strict Upper Bound)**. -/
theorem sortedEigs_le_of_subspace {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hWdim : Module.finrank ℝ W = m)
    {α : ℝ}
    (hquad : ∀ x ∈ W, @inner ℝ _ _ x (symLin A x) ≤ α * ‖x‖ ^ 2) :
    sortedEigs hA ⟨n - m, by omega⟩ ≤ α := by
  by_contra hlt
  rw [not_le] at hlt
  have hstrict := sortedEigs_lt_of_subspace hm0 hmn hA W hWdim
    (α := (sortedEigs hA ⟨n - m, by omega⟩ + α) / 2)
    (fun x hx hne => by
      have h1 := hquad x hx
      have hnp : 0 < ‖x‖ ^ 2 := by positivity
      nlinarith)
  linarith

/-- Negation symmetry: `sortedEigs (-A) i = - sortedEigs A ⟨n - 1 - i, _⟩`. -/
lemma sortedEigs_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    sortedEigs hA.neg i = -sortedEigs hA ⟨n - 1 - i.val, by omega⟩ := by
  set σ := eigPermEquiv n
  have hle : sortedEigs hA.neg i ≤ -sortedEigs hA ⟨n - 1 - i.val, by omega⟩ := by
    -- Top (i+1) eigenspace of (-A) has dim (i+1), bottom (n-i) eigenspace of A has dim (n-i).
    -- On top (i+1) of (-A): ⟪x, (-A) x⟫ ≥ λ_i(-A) ‖x‖^2.
    -- On top (n-i) of A (0..n-1-i): ⟪x, A x⟫ ≥ λ_{n-1-i}(A)‖x‖², so ⟪x, -A x⟫ ≤ -λ_{n-1-i}(A)‖x‖².
    let S : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => 0 ≤ t.val ∧ t.val < n - i.val)
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ ((fun t => hA.eigenvectorBasis (σ t)) '' (S : Set (Fin n)))
    let T : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => 0 ≤ t.val ∧ t.val < i.val + 1)
    let E : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ ((fun t => hA.neg.eigenvectorBasis (σ t)) '' (T : Set (Fin n)))
    have hWdim : Module.finrank ℝ W = n - i.val := by
      rw [finrank_span_eigSubset hA S, card_fin_interval n 0 (n - i.val) (by omega) (by omega)]
      omega
    have hEdim : Module.finrank ℝ E = i.val + 1 := by
      rw [finrank_span_eigSubset hA.neg T, card_fin_interval n 0 (i.val + 1) (by omega) (by omega)]
      omega
    obtain ⟨x, hxW, hxE, hxne⟩ := exists_nonzero_mem_inf W E (by rw [hWdim, hEdim]; omega)
    have hup : @inner ℝ _ _ x (symLin (-A) x) ≤
        (-sortedEigs hA ⟨n - 1 - i.val, by omega⟩) * ‖x‖ ^ 2 := by
      have hni : @inner ℝ _ _ x (symLin (-A) x) = -@inner ℝ _ _ x (symLin A x) := by
        simp [symLin, map_neg, inner_neg_right]
      rw [hni, inner_symLin_eigenbasis hA x, norm_sq_eigenbasis hA x,
          ← Finset.sum_neg_distrib, Finset.mul_sum]
      conv_lhs => rw [← Equiv.sum_comp σ]
      conv_rhs => rw [← Equiv.sum_comp σ]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [eigPermEquiv_eq_sorted hA t]
      by_cases ht : t ∈ S
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have he : sortedEigs hA ⟨n - 1 - i.val, by omega⟩ ≤ sortedEigs hA t :=
          sortedEigs_antitone hA (show t ≤ ⟨n - 1 - i.val, by omega⟩ by
            change t.val ≤ n - 1 - i.val; omega)
        have hsq : 0 ≤ (hA.eigenvectorBasis.repr x (σ t)) ^ 2 := sq_nonneg _
        nlinarith
      · rw [repr_eq_zero_of_mem_span_eigSubset hA S hxW ht]; simp
    have hlow : sortedEigs hA.neg i * ‖x‖ ^ 2 ≤ @inner ℝ _ _ x (symLin (-A) x) := by
      rw [inner_symLin_eigenbasis hA.neg x, norm_sq_eigenbasis hA.neg x, Finset.mul_sum]
      conv_lhs => rw [← Equiv.sum_comp σ]
      conv_rhs => rw [← Equiv.sum_comp σ]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [eigPermEquiv_eq_sorted hA.neg t]
      by_cases ht : t ∈ T
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have he : sortedEigs hA.neg i ≤ sortedEigs hA.neg t :=
          sortedEigs_antitone hA.neg (show t ≤ i by change t.val ≤ i.val; omega)
        exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
      · rw [repr_eq_zero_of_mem_span_eigSubset hA.neg T hxE ht]; simp
    have hnp : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith
  have hge : -sortedEigs hA ⟨n - 1 - i.val, by omega⟩ ≤ sortedEigs hA.neg i := by
    let S' : Finset (Fin n) :=
      Finset.univ.filter (fun t : Fin n => n - 1 - i.val ≤ t.val ∧ t.val < n)
    let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ ((fun t => hA.eigenvectorBasis (σ t)) '' (S' : Set (Fin n)))
    let T : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => i.val ≤ t.val ∧ t.val < n)
    let E' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ ((fun t => hA.neg.eigenvectorBasis (σ t)) '' (T : Set (Fin n)))
    have hW'dim : Module.finrank ℝ W' = i.val + 1 := by
      rw [finrank_span_eigSubset hA S', card_fin_interval n (n - 1 - i.val) n (by omega) le_rfl]
      omega
    have hE'dim : Module.finrank ℝ E' = n - i.val := by
      rw [finrank_span_eigSubset hA.neg T, card_fin_interval n i.val n (by omega) le_rfl]
    obtain ⟨x, hxW', hxE', hxne⟩ := exists_nonzero_mem_inf W' E' (by rw [hW'dim, hE'dim]; omega)
    have hlow : (-sortedEigs hA ⟨n - 1 - i.val, by omega⟩) * ‖x‖ ^ 2 ≤
        @inner ℝ _ _ x (symLin (-A) x) := by
      have hni : @inner ℝ _ _ x (symLin (-A) x) = -@inner ℝ _ _ x (symLin A x) := by
        simp [symLin, map_neg, inner_neg_right]
      rw [hni, inner_symLin_eigenbasis hA x, norm_sq_eigenbasis hA x,
          ← Finset.sum_neg_distrib, Finset.mul_sum]
      conv_lhs => rw [← Equiv.sum_comp σ]
      conv_rhs => rw [← Equiv.sum_comp σ]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [eigPermEquiv_eq_sorted hA t]
      by_cases ht : t ∈ S'
      · simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have he : sortedEigs hA t ≤ sortedEigs hA ⟨n - 1 - i.val, by omega⟩ :=
          sortedEigs_antitone hA (show (⟨n - 1 - i.val, by omega⟩ : Fin n) ≤ t by
            change n - 1 - i.val ≤ t.val; omega)
        have hsq : 0 ≤ (hA.eigenvectorBasis.repr x (σ t)) ^ 2 := sq_nonneg _
        nlinarith
      · rw [repr_eq_zero_of_mem_span_eigSubset hA S' hxW' ht]; simp
    have hup : @inner ℝ _ _ x (symLin (-A) x) ≤ sortedEigs hA.neg i * ‖x‖ ^ 2 := by
      rw [inner_symLin_eigenbasis hA.neg x, norm_sq_eigenbasis hA.neg x, Finset.mul_sum]
      conv_lhs => rw [← Equiv.sum_comp σ]
      conv_rhs => rw [← Equiv.sum_comp σ]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [eigPermEquiv_eq_sorted hA.neg t]
      by_cases ht : t ∈ T
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have he : sortedEigs hA.neg t ≤ sortedEigs hA.neg i :=
          sortedEigs_antitone hA.neg (show i ≤ t by change i.val ≤ t.val; exact ht.1)
        exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
      · rw [repr_eq_zero_of_mem_span_eigSubset hA.neg T hxE' ht]; simp
    have hnp : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith
  linarith

/-- **Courant–Fischer Dimension-Intersection Lemma (Strict Lower Bound)**. -/
theorem lt_sortedEigs_of_subspace {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hWdim : Module.finrank ℝ W = m)
    {β : ℝ}
    (hquad : ∀ x ∈ W, x ≠ 0 → β * ‖x‖ ^ 2 < @inner ℝ _ _ x (symLin A x)) :
    β < sortedEigs hA ⟨m - 1, by omega⟩ := by
  have h := sortedEigs_lt_of_subspace hm0 hmn hA.neg W hWdim (α := -β) (fun x hx hne => by
    have hq := hquad x hx hne
    have hni : @inner ℝ _ _ x (symLin (-A) x) = -@inner ℝ _ _ x (symLin A x) := by
      simp [symLin, map_neg, inner_neg_right]
    linarith)
  rw [sortedEigs_neg hA] at h
  have hidx : (⟨n - 1 - (n - m), by omega⟩ : Fin n) = ⟨m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at h
  linarith

/-- **Courant–Fischer Dimension-Intersection Lemma (Non-Strict Lower Bound)**. -/
theorem le_sortedEigs_of_subspace {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hWdim : Module.finrank ℝ W = m)
    {β : ℝ}
    (hquad : ∀ x ∈ W, β * ‖x‖ ^ 2 ≤ @inner ℝ _ _ x (symLin A x)) :
    β ≤ sortedEigs hA ⟨m - 1, by omega⟩ := by
  by_contra hlt
  rw [not_le] at hlt
  have hstrict := lt_sortedEigs_of_subspace hm0 hmn hA W hWdim
    (β := (sortedEigs hA ⟨m - 1, by omega⟩ + β) / 2)
    (fun x hx hne => by
      have h1 := hquad x hx
      have hnp : 0 < ‖x‖ ^ 2 := by positivity
      nlinarith)
  linarith

/-- **Strict Diagonal Dominance ⇒ Positive Definiteness** for real symmetric matrices. -/
theorem diagDom_posDef {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (hSym : Q.IsSymm)
    (hDD : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i)
    (y : Fin m → ℝ) (hy : y ≠ 0) :
    0 < ∑ i : Fin m, ∑ j : Fin m, y i * Q i j * y j := by
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, y i * Q i j * y j =
      ∑ i : Fin m, Q i i * (y i) ^ 2 +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, y i * Q i j * y j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have hswap : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * (y j) ^ 2 =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * (y i) ^ 2 := by
    have hs1 : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * (y j) ^ 2 =
        ∑ j : Fin m, if j = i then 0 else |Q i j| * (y j) ^ 2 := by
      intro i
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [ite_true, add_zero]
      refine Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    simp_rw [hs1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [ite_true, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    have hq : Q i j = Q j i := by
      have := congr_fun (congr_fun hSym j) i
      simpa [Matrix.transpose_apply] using this
    simp [hne.symm, hq]
  have hpair : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * ((y i) ^ 2 + (y j) ^ 2) =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * (y i) ^ 2 := by
    have h : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * ((y i) ^ 2 + (y j) ^ 2) =
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * (y i) ^ 2) +
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * (y j) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  have hterm : ∀ i j : Fin m, -(|Q i j| * ((y i) ^ 2 + (y j) ^ 2)) ≤ 2 * (y i * Q i j * y j) := by
    intro i j
    have ha : |2 * (y i * Q i j * y j)| = 2 * |Q i j| * |y i| * |y j| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have h1 : -(2 * |Q i j| * |y i| * |y j|) ≤ 2 * (y i * Q i j * y j) := by
      linarith [neg_abs_le (2 * (y i * Q i j * y j))]
    have h2 : 0 ≤ |Q i j| * (|y i| - |y j|) ^ 2 := by positivity
    have h3 : 2 * |Q i j| * |y i| * |y j| ≤ |Q i j| * ((y i) ^ 2 + (y j) ^ 2) := by
      have hs : |y i| ^ 2 = (y i) ^ 2 := sq_abs (y i)
      have hs2 : |y j| ^ 2 = (y j) ^ 2 := sq_abs (y j)
      have hdiff : |Q i j| * ((y i) ^ 2 + (y j) ^ 2) - 2 * |Q i j| * |y i| * |y j| =
          |Q i j| * (|y i| - |y j|) ^ 2 := by rw [← hs, ← hs2]; ring
      linarith
    linarith
  have hsum : -(∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * ((y i) ^ 2 + (y j) ^ 2)) ≤
      2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, y i * Q i j * y j := by
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hdiag : ∑ i : Fin m, (Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|) * (y i) ^ 2 =
      ∑ i : Fin m, Q i i * (y i) ^ 2 -
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |Q i j| * (y i) ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  obtain ⟨i0, hi0⟩ : ∃ i : Fin m, y i ≠ 0 := by
    by_contra h
    exact hy (funext fun i => not_ne_iff.mp fun hne => h ⟨i, hne⟩)
  have hpos_term : 0 < (Q i0 i0 - ∑ j ∈ Finset.univ.erase i0, |Q i0 j|) * (y i0) ^ 2 := by
    have hd := hDD i0
    have hy0 : 0 < (y i0) ^ 2 := by positivity
    nlinarith
  have hsum_pos : 0 < ∑ i : Fin m, (Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|) * (y i) ^ 2 := by
    have hnn : ∀ i ∈ Finset.univ,
        0 ≤ (Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|) * (y i) ^ 2 := by
      intro i _
      have hd := hDD i
      nlinarith [sq_nonneg (y i)]
    exact lt_of_lt_of_le hpos_term (Finset.single_le_sum hnn (Finset.mem_univ i0))
  linarith

/-- Integer subspace strict diagonal-dominance certificate for
`sortedEigs hA ⟨n - m, _⟩ < q / p`. -/
theorem int_subspace_cert_lt {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (A_int : Matrix (Fin n) (Fin n) ℤ) (hA_eq : ∀ i j, A i j = (A_int i j : ℝ))
    (U : Matrix (Fin n) (Fin m) ℤ) (p q : ℤ) (hp : 0 < p)
    (Q : Matrix (Fin m) (Fin m) ℤ)
    (hQ_eq : ∀ a b : Fin m,
      Q a b = ∑ i : Fin n, U i a * (q * U i b - p * ∑ j : Fin n, A_int i j * U j b))
    (hQ_sym : ∀ a b : Fin m, Q a b = Q b a)
    (hQ_dd : ∀ a : Fin m, ∑ b ∈ Finset.univ.erase a, |Q a b| < Q a a) :
    sortedEigs hA ⟨n - m, by omega⟩ < (q : ℝ) / (p : ℝ) := by
  let Q_real : Matrix (Fin m) (Fin m) ℝ := fun a b => (Q a b : ℝ)
  have hQr_sym : Q_real.IsSymm := by
    ext a b
    change (Q b a : ℝ) = (Q a b : ℝ)
    exact_mod_cast hQ_sym b a
  have hQr_dd : ∀ a : Fin m, ∑ b ∈ Finset.univ.erase a, |Q_real a b| < Q_real a a := by
    intro a
    have hcast : ((∑ b ∈ Finset.univ.erase a, |Q a b| : ℤ) : ℝ) < ((Q a a : ℤ) : ℝ) :=
      Int.cast_lt.mpr (hQ_dd a)
    simpa [Q_real, Int.cast_abs] using hcast
  let U_real : Matrix (Fin n) (Fin m) ℝ := fun i a => (U i a : ℝ)
  let f : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp U_real.mulVecLin
  have hquad_id : ∀ y : Fin m → ℝ,
      ∑ a : Fin m, ∑ b : Fin m, y a * Q_real a b * y b =
        (q : ℝ) * ‖f y‖ ^ 2 - (p : ℝ) * @inner ℝ _ _ (f y) (symLin A (f y)) := by
    intro y
    have hfy : ∀ i : Fin n, (f y) i = ∑ a : Fin m, U_real i a * y a := by
      intro i; simp [f, Matrix.mulVec, dotProduct]
    have hnorm : ‖f y‖ ^ 2 = ∑ i : Fin n, ((f y) i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, inner_symLin A (f y)]
    have hQr_eq : ∀ a b : Fin m,
        Q_real a b = ∑ i : Fin n,
          U_real i a * ((q : ℝ) * U_real i b - (p : ℝ) * ∑ j : Fin n, A i j * U_real j b) := by
      intro a b
      simp only [Q_real, hQ_eq a b, Int.cast_sum, Int.cast_mul, Int.cast_sub, hA_eq, U_real]
    have hRHS : (q : ℝ) * ∑ i : Fin n, ((f y) i) ^ 2 -
        (p : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (f y) i * A i j * (f y) j =
        ∑ i : Fin n, (f y) i * ((q : ℝ) * (f y) i - (p : ℝ) * ∑ j : Fin n, A i j * (f y) j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, mul_left_comm ((f y) i) (p : ℝ)]
      congr 1
      · ring
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    rw [hRHS]
    have hmat_id : ∀ a b : Fin m,
        y a * Q_real a b * y b =
          ∑ i : Fin n, (U_real i a * y a) *
            ((q : ℝ) * (U_real i b * y b) - (p : ℝ) * ∑ j : Fin n, A i j * (U_real j b * y b)) := by
      intro a b
      rw [hQr_eq a b, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : (∑ j : Fin n, A i j * U_real j b) * y b =
          ∑ j : Fin n, A i j * (U_real j b * y b) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [← hs]; ring
    simp_rw [hmat_id]
    calc ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin n, (U_real i a * y a) *
            ((q : ℝ) * (U_real i b * y b) - (p : ℝ) * ∑ j : Fin n, A i j * (U_real j b * y b))
        = ∑ i : Fin n, ∑ a : Fin m, ∑ b : Fin m, (U_real i a * y a) *
            ((q : ℝ) * (U_real i b * y b) - (p : ℝ) * ∑ j : Fin n, A i j * (U_real j b * y b)) := by
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, (∑ a : Fin m, U_real i a * y a) *
            ((q : ℝ) * (∑ b : Fin m, U_real i b * y b) -
             (p : ℝ) * ∑ j : Fin n, A i j * (∑ b : Fin m, U_real j b * y b)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ i : Fin n, (f y) i *
            ((q : ℝ) * (f y) i - (p : ℝ) * ∑ j : Fin n, A i j * (f y) j) := by
          simp_rw [hfy]
  have hf_inj : Function.Injective f := by
    rw [LinearMap.ker_eq_bot.symm]
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hfy0
      by_contra hyne
      have hpos := diagDom_posDef Q_real hQr_sym hQr_dd y hyne
      have hzero := hquad_id y
      have hnf : ‖f y‖ = 0 := by rw [hfy0, norm_zero]
      have hif : @inner ℝ _ _ (f y) (symLin A (f y)) = 0 := by rw [hfy0, inner_zero_left]
      rw [hnf, hif] at hzero
      linarith
    · intro h; simp [h]
  let W := LinearMap.range f
  have hWdim : Module.finrank ℝ W = m := by
    rw [LinearMap.finrank_range_of_inj hf_inj, Module.finrank_fin_fun]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  refine sortedEigs_lt_of_subspace hm0 hmn hA W hWdim (fun x hx hne => ?_)
  rcases hx with ⟨y, rfl⟩
  have hyne : y ≠ 0 := by intro hy0; apply hne; simp [hy0]
  have hpos := diagDom_posDef Q_real hQr_sym hQr_dd y hyne
  have hid := hquad_id y
  rw [div_mul_eq_mul_div, lt_div_iff₀ hp_pos]
  linarith

/-- Integer subspace strict diagonal-dominance certificate for
`q / p < sortedEigs hA ⟨m - 1, _⟩`. -/
theorem int_subspace_cert_gt {n m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (A_int : Matrix (Fin n) (Fin n) ℤ) (hA_eq : ∀ i j, A i j = (A_int i j : ℝ))
    (U : Matrix (Fin n) (Fin m) ℤ) (p q : ℤ) (hp : 0 < p)
    (Q : Matrix (Fin m) (Fin m) ℤ)
    (hQ_eq : ∀ a b : Fin m,
      Q a b = ∑ i : Fin n, U i a * (p * (∑ j : Fin n, A_int i j * U j b) - q * U i b))
    (hQ_sym : ∀ a b : Fin m, Q a b = Q b a)
    (hQ_dd : ∀ a : Fin m, ∑ b ∈ Finset.univ.erase a, |Q a b| < Q a a) :
    (q : ℝ) / (p : ℝ) < sortedEigs hA ⟨m - 1, by omega⟩ := by
  have h := int_subspace_cert_lt hm0 hmn hA.neg (-A_int)
    (fun i j => by simp [hA_eq i j]) U p (-q) hp Q
    (fun a b => by
      rw [hQ_eq a b]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
      ring)
    hQ_sym hQ_dd
  rw [sortedEigs_neg hA] at h
  have hidx : (⟨n - 1 - (n - m), by omega⟩ : Fin n) = ⟨m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at h
  have hneg : ((-q : ℤ) : ℝ) / (p : ℝ) = -((q : ℝ) / (p : ℝ)) := by push_cast; ring
  rw [hneg] at h
  linarith

end Track7HLIndex
