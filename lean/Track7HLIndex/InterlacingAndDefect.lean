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
# Track 7: Cauchy Interlacing & Odd-Cycle-Transversal (Bipartization Defect) Bounds

Proves:
1. **Cauchy Eigenvalue Interlacing for Principal Submatrices / Induced Subgraphs**:
   for any `emb : Fin k ↪ Fin n` (`0 < k ≤ n`),
     `λ_{i + n - k}(A) ≤ λ_i(A_sub) ≤ λ_i(A)`.
2. **Bipartite Spectrum Negation Symmetry**: if `G` has a proper 2-coloring
   `color : Fin N → Bool`, then `λ_i(G) = -λ_{N - 1 - i}(G)`.
3. **Odd-Cycle-Transversal (Bipartization Defect) HL-Index Bound**: if deleting `s`
   vertices leaves a bipartite induced subgraph `G_bip` (with `s ≤ medianHiIdx n`), then
     `R(G) ≤ λ_{medianHiIdx n - s}(G_bip)`.
-/

@[expose] public section

namespace Track7HLIndex

open Matrix BigOperators

/-- Principal submatrix extracted along an injection `emb : Fin k ↪ Fin n`. -/
def subMat {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (emb : Fin k ↪ Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => A (emb i) (emb j)

lemma subMat_isHermitian {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (emb : Fin k ↪ Fin n) :
    (subMat A emb).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  have h := congr_fun (congr_fun hA (emb i)) (emb j)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- Isometric zero-extension embedding along `emb : Fin k ↪ Fin n`. -/
noncomputable def zeroExt {n k : ℕ} (emb : Fin k ↪ Fin n) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm
    (fun j => ∑ i : Fin k, if emb i = j then x i else 0)
  map_add' x y := by
    ext j; dsimp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  map_smul' c x := by
    ext j; dsimp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

lemma zeroExt_apply_emb {n k : ℕ} (emb : Fin k ↪ Fin n)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    zeroExt emb x (emb i) = x i := by
  change (∑ i' : Fin k, if emb i' = emb i then x i' else 0) = x i
  have h : ∀ i' : Fin k, (emb i' = emb i) ↔ i' = i := fun i' => emb.injective.eq_iff
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma zeroExt_apply_not_mem {n k : ℕ} (emb : Fin k ↪ Fin n)
    (x : EuclideanSpace ℝ (Fin k)) {j : Fin n} (hj : j ∉ Set.range emb) :
    zeroExt emb x j = 0 := by
  change (∑ i' : Fin k, if emb i' = j then x i' else 0) = 0
  refine Finset.sum_eq_zero fun i' _ => ?_
  have hne : emb i' ≠ j := fun heq => hj ⟨i', heq⟩
  simp [hne]

lemma zeroExt_inj {n k : ℕ} (emb : Fin k ↪ Fin n) : Function.Injective (zeroExt emb) := by
  intro x y h
  ext i
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v (emb i)) h
  simpa [zeroExt_apply_emb] using hi

lemma norm_sq_zeroExt {n k : ℕ} (emb : Fin k ↪ Fin n) (x : EuclideanSpace ℝ (Fin k)) :
    ‖zeroExt emb x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsq : ∀ {m : ℕ} (v : EuclideanSpace ℝ (Fin m)), ‖v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
    intro m v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, hsq]
  have hsupp : ∀ j : Fin n, j ∉ Finset.univ.image emb → (zeroExt emb x j) ^ 2 = 0 := by
    intro j hj
    have hnr : j ∉ Set.range emb := by
      rintro ⟨i, rfl⟩; exact hj (Finset.mem_image_of_mem emb (Finset.mem_univ i))
    simp [zeroExt_apply_not_mem emb x hnr]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun j _ hj => hsupp j hj)]
  rw [Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zeroExt_apply_emb]

lemma inner_zeroExt {n k : ℕ} (emb : Fin k ↪ Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    @inner ℝ _ _ (zeroExt emb x) (symLin A (zeroExt emb x)) =
      @inner ℝ _ _ x (symLin (subMat A emb) x) := by
  rw [inner_symLin, inner_symLin]
  have hsupp1 : ∀ j : Fin n, j ∉ Finset.univ.image emb →
      (∑ j' : Fin n, zeroExt emb x j * A j j' * zeroExt emb x j') = 0 := by
    intro j hj
    have hnr : j ∉ Set.range emb := by
      rintro ⟨i, rfl⟩; exact hj (Finset.mem_image_of_mem emb (Finset.mem_univ i))
    simp [zeroExt_apply_not_mem emb x hnr]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun j _ hj => hsupp1 j hj)]
  rw [Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsupp2 : ∀ j' : Fin n, j' ∉ Finset.univ.image emb →
      zeroExt emb x (emb i) * A (emb i) j' * zeroExt emb x j' = 0 := by
    intro j' hj'
    have hnr : j' ∉ Set.range emb := by
      rintro ⟨i', rfl⟩; exact hj' (Finset.mem_image_of_mem emb (Finset.mem_univ i'))
    simp [zeroExt_apply_not_mem emb x hnr]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
        (fun j' _ hj' => hsupp2 j' hj')]
  rw [Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [zeroExt_apply_emb, subMat]

/-- **Cauchy Interlacing (Upper Bound)**: `λ_i(subMat A emb) ≤ λ_i(A)`. -/
theorem cauchy_interlacing_le {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (emb : Fin k ↪ Fin n) (i : Fin k) :
    sortedEigs (subMat_isHermitian hA emb) i ≤ sortedEigs hA ⟨i.val, by omega⟩ := by
  let hS := subMat_isHermitian hA emb
  let m := i.val + 1
  let S : Finset (Fin k) := Finset.univ.filter (fun t : Fin k => 0 ≤ t.val ∧ t.val < m)
  let W_sub : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    Submodule.span ℝ ((fun t => hS.eigenvectorBasis (eigPermEquiv k t)) '' (S : Set (Fin k)))
  have hWsub_dim : Module.finrank ℝ W_sub = m := by
    rw [finrank_span_eigSubset hS S, card_fin_interval k 0 m (by omega) (by omega)]; omega
  let W := W_sub.map (zeroExt emb)
  have hW_dim : Module.finrank ℝ W = m := by
    have hcomp : LinearMap.range ((zeroExt emb).comp W_sub.subtype) = W := by
      ext z; simp [W]
    rw [← hcomp, LinearMap.finrank_range_of_inj (fun a b hab => Subtype.ext (zeroExt_inj emb hab)),
        hWsub_dim]
  refine le_sortedEigs_of_subspace (by omega : 0 < m) (by omega : m ≤ n) hA W hW_dim ?_
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  rw [inner_zeroExt, norm_sq_zeroExt, inner_symLin_eigenbasis hS x, norm_sq_eigenbasis hS x,
      Finset.mul_sum]
  conv_lhs => rw [← Equiv.sum_comp (eigPermEquiv k)]
  conv_rhs => rw [← Equiv.sum_comp (eigPermEquiv k)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [eigPermEquiv_eq_sorted hS t]
  by_cases ht : t ∈ S
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hle : sortedEigs hS i ≤ sortedEigs hS t :=
      sortedEigs_antitone hS (show t ≤ i by change t.val ≤ i.val; omega)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · rw [repr_eq_zero_of_mem_span_eigSubset hS S hx ht]; simp

/-- **Cauchy Interlacing (Lower Bound)**: `λ_{i + (n - k)}(A) ≤ λ_i(subMat A emb)`. -/
theorem cauchy_interlacing_ge {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (emb : Fin k ↪ Fin n) (i : Fin k) :
    sortedEigs hA ⟨i.val + (n - k), by omega⟩ ≤ sortedEigs (subMat_isHermitian hA emb) i := by
  have h := cauchy_interlacing_le hkn hA.neg emb ⟨k - 1 - i.val, by omega⟩
  have hsub_neg : subMat (-A) emb = -subMat A emb := by ext a b; simp [subMat]
  have hcast : sortedEigs (subMat_isHermitian hA.neg emb) ⟨k - 1 - i.val, by omega⟩ =
      sortedEigs (subMat_isHermitian hA emb).neg ⟨k - 1 - i.val, by omega⟩ := by
    unfold sortedEigs; congr 1
  rw [hcast, sortedEigs_neg (subMat_isHermitian hA emb), sortedEigs_neg hA] at h
  have hi1 : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
  have hi2 : (⟨n - 1 - (k - 1 - i.val), by omega⟩ : Fin n) =
      ⟨i.val + (n - k), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hi1, hi2] at h
  linarith

/-- Sign-flip orthogonal involution associated with a 2-coloring `color : Fin N → Bool`. -/
noncomputable def signFlip {N : ℕ} (color : Fin N → Bool) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := (WithLp.equiv 2 (Fin N → ℝ)).symm (fun u => if color u then -x u else x u)
  map_add' x y := by ext u; dsimp; split_ifs <;> ring
  map_smul' c x := by ext u; dsimp; split_ifs <;> ring

lemma signFlip_norm_sq {N : ℕ} (color : Fin N → Bool) (x : EuclideanSpace ℝ (Fin N)) :
    ‖signFlip color x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsq : ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ^ 2 = ∑ i : Fin N, (v i) ^ 2 := fun v => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, hsq]
  refine Finset.sum_congr rfl fun u _ => ?_
  change (if color u then -x u else x u) ^ 2 = (x u) ^ 2
  split_ifs <;> ring

lemma signFlip_inj {N : ℕ} (color : Fin N → Bool) : Function.Injective (signFlip color) := by
  intro x y h; ext u
  have hu := congr_arg (fun v : EuclideanSpace ℝ (Fin N) => v u) h
  change (if color u then -x u else x u) = (if color u then -y u else y u) at hu
  split_ifs at hu <;> linarith

lemma inner_signFlip_bipartite {N : ℕ} (G : SimpleGraph (Fin N)) (color : Fin N → Bool)
    (hcol : ∀ u v, G.Adj u v → color u ≠ color v) (x : EuclideanSpace ℝ (Fin N)) :
    @inner ℝ _ _ (signFlip color x) (symLin (adjMatrix G) (signFlip color x)) =
      @inner ℝ _ _ x (symLin (-adjMatrix G) x) := by
  rw [inner_symLin, inner_symLin]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.neg_apply, adjMatrix]
  by_cases hadj : G.Adj u v
  · have hne := hcol u v hadj
    change (if color u then -x u else x u) * (adjMatrix G u v) *
      (if color v then -x v else x v) = x u * -(adjMatrix G u v) * x v
    simp only [adjMatrix, hadj, ↓reduceIte]
    cases h1 : color u <;> cases h2 : color v
    · exact (hne (h1.trans h2.symm)).elim
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · exact (hne (h1.trans h2.symm)).elim
  · change (if color u then -x u else x u) * (adjMatrix G u v) *
      (if color v then -x v else x v) = x u * -(adjMatrix G u v) * x v
    simp only [adjMatrix, hadj, ↓reduceIte]; ring

/-- **Bipartite Spectrum Negation Symmetry**:
if `G` has a proper 2-coloring, then `λ_i(G) = -λ_{N - 1 - i}(G)`. -/
theorem bipartite_sortedEigs_symm {N : ℕ} (G : SimpleGraph (Fin N)) (color : Fin N → Bool)
    (hcol : ∀ u v, G.Adj u v → color u ≠ color v) (i : Fin N) :
    sortedEigs (adjMatrix_isHermitian G) i =
      -sortedEigs (adjMatrix_isHermitian G) ⟨N - 1 - i.val, by omega⟩ := by
  let hA := adjMatrix_isHermitian G
  have hle_dir : ∀ j : Fin N,
      sortedEigs hA j ≤ -sortedEigs hA ⟨N - 1 - j.val, by omega⟩ := by
    intro j
    let m := N - j.val
    let S : Finset (Fin N) := Finset.univ.filter (fun t : Fin N => 0 ≤ t.val ∧ t.val < N - j.val)
    let W0 : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
      Submodule.span ℝ ((fun t => hA.eigenvectorBasis (eigPermEquiv N t)) '' (S : Set (Fin N)))
    have hW0_dim : Module.finrank ℝ W0 = m := by
      rw [finrank_span_eigSubset hA S, card_fin_interval N 0 (N - j.val) (by omega) (by omega)]
      omega
    let W := W0.map (signFlip color)
    have hW_dim : Module.finrank ℝ W = m := by
      have hcomp : LinearMap.range ((signFlip color).comp W0.subtype) = W := by
        ext z; simp [W]
      rw [← hcomp, LinearMap.finrank_range_of_inj
            (fun a b hab => Subtype.ext (signFlip_inj color hab)),
          hW0_dim]
    have hres := sortedEigs_le_of_subspace (by omega : 0 < m) (by omega : m ≤ N) hA W hW_dim
      (α := -sortedEigs hA ⟨N - 1 - j.val, by omega⟩) (fun z hz => by
        rcases hz with ⟨x, hx, rfl⟩
        rw [inner_signFlip_bipartite G color hcol x, signFlip_norm_sq color x]
        have hni : @inner ℝ _ _ x (symLin (-adjMatrix G) x) =
            -@inner ℝ _ _ x (symLin (adjMatrix G) x) := by
          simp [symLin, map_neg, inner_neg_right]
        rw [hni, inner_symLin_eigenbasis hA x, norm_sq_eigenbasis hA x,
            ← Finset.sum_neg_distrib, Finset.mul_sum]
        conv_lhs => rw [← Equiv.sum_comp (eigPermEquiv N)]
        conv_rhs => rw [← Equiv.sum_comp (eigPermEquiv N)]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [eigPermEquiv_eq_sorted hA t]
        by_cases ht : t ∈ S
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have he : sortedEigs hA ⟨N - 1 - j.val, by omega⟩ ≤ sortedEigs hA t :=
            sortedEigs_antitone hA (show t ≤ ⟨N - 1 - j.val, by omega⟩ by
              change t.val ≤ N - 1 - j.val; omega)
          have hsq : 0 ≤ (hA.eigenvectorBasis.repr x (eigPermEquiv N t)) ^ 2 := sq_nonneg _
          nlinarith
        · rw [repr_eq_zero_of_mem_span_eigSubset hA S hx ht]; simp)
    have hidx : (⟨N - m, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [m]; omega)
    simpa [hidx] using hres
  have hge_dir : ∀ j : Fin N,
      -sortedEigs hA ⟨N - 1 - j.val, by omega⟩ ≤ sortedEigs hA j := by
    intro j
    let m := j.val + 1
    let S : Finset (Fin N) :=
      Finset.univ.filter (fun t : Fin N => N - 1 - j.val ≤ t.val ∧ t.val < N)
    let W0 : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
      Submodule.span ℝ ((fun t => hA.eigenvectorBasis (eigPermEquiv N t)) '' (S : Set (Fin N)))
    have hW0_dim : Module.finrank ℝ W0 = m := by
      rw [finrank_span_eigSubset hA S, card_fin_interval N (N - 1 - j.val) N (by omega) le_rfl]
      omega
    let W := W0.map (signFlip color)
    have hW_dim : Module.finrank ℝ W = m := by
      have hcomp : LinearMap.range ((signFlip color).comp W0.subtype) = W := by
        ext z; simp [W]
      rw [← hcomp, LinearMap.finrank_range_of_inj
            (fun a b hab => Subtype.ext (signFlip_inj color hab)),
          hW0_dim]
    have hres := le_sortedEigs_of_subspace (by omega : 0 < m) (by omega : m ≤ N) hA W hW_dim
      (β := -sortedEigs hA ⟨N - 1 - j.val, by omega⟩) (fun z hz => by
        rcases hz with ⟨x, hx, rfl⟩
        rw [inner_signFlip_bipartite G color hcol x, signFlip_norm_sq color x]
        have hni : @inner ℝ _ _ x (symLin (-adjMatrix G) x) =
            -@inner ℝ _ _ x (symLin (adjMatrix G) x) := by
          simp [symLin, map_neg, inner_neg_right]
        rw [hni, inner_symLin_eigenbasis hA x, norm_sq_eigenbasis hA x,
            ← Finset.sum_neg_distrib, Finset.mul_sum]
        conv_lhs => rw [← Equiv.sum_comp (eigPermEquiv N)]
        conv_rhs => rw [← Equiv.sum_comp (eigPermEquiv N)]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [eigPermEquiv_eq_sorted hA t]
        by_cases ht : t ∈ S
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have he : sortedEigs hA t ≤ sortedEigs hA ⟨N - 1 - j.val, by omega⟩ :=
            sortedEigs_antitone hA (show ⟨N - 1 - j.val, by omega⟩ ≤ t by
              change N - 1 - j.val ≤ t.val; omega)
          have hsq : 0 ≤ (hA.eigenvectorBasis.repr x (eigPermEquiv N t)) ^ 2 := sq_nonneg _
          nlinarith
        · rw [repr_eq_zero_of_mem_span_eigSubset hA S hx ht]; simp)
    have hidx : (⟨m - 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [m])
    simpa [hidx] using hres
  exact le_antisymm (hle_dir i) (hge_dir i)

/-- **Odd-Cycle-Transversal (Bipartization Defect) Bound**:
if deleting `s` vertices leaves a bipartite induced subgraph `G_bip` on `Fin k` (`k = n - s`)
with `s ≤ medianHiIdx n`, then `R(G) ≤ λ_{medianHiIdx n - s}(G_bip)`. -/
theorem hlIndex_le_of_bipartite_induced {n s : ℕ} (hn : 0 < n) (hsn : s < n)
    (hs : s ≤ medianHiIdx n) (G : SimpleGraph (Fin n)) (emb : Fin (n - s) ↪ Fin n)
    (G_bip : SimpleGraph (Fin (n - s)))
    (hind : ∀ i j, G_bip.Adj i j ↔ G.Adj (emb i) (emb j))
    (color : Fin (n - s) → Bool)
    (hcol : ∀ i j, G_bip.Adj i j → color i ≠ color j) :
    hlIndex hn G ≤ sortedEigs (adjMatrix_isHermitian G_bip) ⟨medianHiIdx n - s, by
      unfold medianHiIdx; omega⟩ := by
  have hmat_eq : subMat (adjMatrix G) emb = adjMatrix G_bip := by
    ext i j
    unfold subMat adjMatrix
    by_cases h : G_bip.Adj i j
    · have h' : G.Adj (emb i) (emb j) := (hind i j).mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ G.Adj (emb i) (emb j) := mt (hind i j).mpr h
      simp only [h, h', ↓reduceIte]
  have hk_le : n - s ≤ n := by omega
  let hSub := subMat_isHermitian (adjMatrix_isHermitian G) emb
  let idx_bip : Fin (n - s) := ⟨medianHiIdx n - s, by unfold medianHiIdx; omega⟩
  have heig_eq : ∀ t : Fin (n - s),
      sortedEigs hSub t = sortedEigs (adjMatrix_isHermitian G_bip) t := by
    intro t
    have hcongr : ∀ {B C : Matrix (Fin (n - s)) (Fin (n - s)) ℝ}
        (hB : B.IsHermitian) (hC : C.IsHermitian), B = C →
        sortedEigs hB t = sortedEigs hC t := by
      rintro B _ hB hC rfl; rfl
    exact hcongr hSub (adjMatrix_isHermitian G_bip) hmat_eq
  -- Upper bound on h+(G): use cauchy_interlacing_ge at idx_bip!
  have hhp : hPlus hn G ≤ sortedEigs (adjMatrix_isHermitian G_bip) idx_bip := by
    have h := cauchy_interlacing_ge hk_le (adjMatrix_isHermitian G) emb idx_bip
    rw [heig_eq] at h
    have hidx : (⟨idx_bip.val + (n - (n - s)), by omega⟩ : Fin n) =
        ⟨medianHiIdx n, medianHiIdx_lt hn⟩ := by
      refine Fin.ext ?_
      change (medianHiIdx n - s) + (n - (n - s)) = medianHiIdx n
      omega
    rw [hidx] at h
    exact h
  -- Lower bound on h-(G): use cauchy_interlacing_le at rev(idx_bip) + bipartite symmetry!
  have hhm : -sortedEigs (adjMatrix_isHermitian G_bip) idx_bip ≤ hMinus hn G := by
    let rev_idx : Fin (n - s) := ⟨(n - s) - 1 - idx_bip.val, by
      have h1 : idx_bip.val = medianHiIdx n - s := rfl
      have h2 : medianHiIdx n = (n - 1) / 2 := rfl
      omega⟩
    have h := cauchy_interlacing_le hk_le (adjMatrix_isHermitian G) emb rev_idx
    rw [heig_eq, bipartite_sortedEigs_symm G_bip color hcol rev_idx] at h
    have hrev_back : (⟨(n - s) - 1 - rev_idx.val, by omega⟩ : Fin (n - s)) = idx_bip :=
      Fin.ext (by
        have h1 : rev_idx.val = n - s - 1 - idx_bip.val := rfl
        have h2 : idx_bip.val = medianHiIdx n - s := rfl
        change n - s - 1 - rev_idx.val = idx_bip.val
        omega)
    rw [hrev_back] at h
    have hidx_eq : rev_idx.val = medianLoIdx n := by
      have h1 : rev_idx.val = n - s - 1 - (medianHiIdx n - s) := rfl
      have h2 : medianHiIdx n = (n - 1) / 2 := rfl
      have h3 : medianLoIdx n = n / 2 := rfl
      have h4 : s ≤ (n - 1) / 2 := hs
      omega
    have heq_idx : (⟨rev_idx.val, by omega⟩ : Fin n) = ⟨medianLoIdx n, medianLoIdx_lt hn⟩ :=
      Fin.ext hidx_eq
    rw [heq_idx] at h
    exact h
  unfold hlIndex
  rw [matHLIndex_le_iff]
  exact ⟨hhp, hhm⟩

end Track7HLIndex
