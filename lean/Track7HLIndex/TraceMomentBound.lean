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
# Track 7: Elementary Sixth-Moment Sub-√2 Bound for All Fullerenes

For every fullerene graph `C_n` (`n ≥ 20`), its adjacency matrix `A` is symmetric with
eigenvalues `λ_1 ≥ ⋯ ≥ λ_n` in `[-3, 3]` and exact closed-walk traces:
  `tr(A) = 0`, `tr(A^2) = 3n`, `tr(A^3) = 0`, `tr(A^4) = 15n`,
  `tr(A^5) = 120`, `tr(A^6) = 93n - 120`.

Using the **single global sum-of-squares degree-6 polynomial**
  `P(x) = (x + 9/4)^2 * (x + 3/4)^2 * ((x - 3)^2 + (3/4)^2)`
which has **zero `x^5` coefficient** (`2*(9/4 + 3/4 - 3) = 0`) and nonnegative `x^6`
coefficient (`1`), we prove unconditionally via exact Bernstein basis positivity on
`[13/10, 5/2] ∪ [5/2, 3]` that `P(x) ≥ 182` for all `x ∈ [13/10, 3]`, while
  `∑_i P(λ_i) = (371073/4096) n - 120 < 91 n = (182/2) n`.

Applying this simultaneously to `λ_i` and `-λ_i` proves:
  **`R(C_n) ≤ 13/10 = 1.3 < √2`**
for all fullerenes `C_n` (`n ≥ 20`) — completely self-contained, zero computer casework!
-/

@[expose] public section

namespace Track7HLIndex

open Matrix BigOperators

/-- The global sum-of-squares degree-6 test polynomial
`P(x) = (x + 9/4)^2 * (x + 3/4)^2 * ((x - 3)^2 + (3/4)^2)`. -/
noncomputable def momentPoly (x : ℝ) : ℝ :=
  (x + 9 / 4) ^ 2 * (x + 3 / 4) ^ 2 * ((x - 3) ^ 2 + (3 / 4) ^ 2)

lemma momentPoly_nonneg (x : ℝ) : 0 ≤ momentPoly x := by
  unfold momentPoly; positivity

lemma momentPoly_expand (x : ℝ) :
    momentPoly x =
      111537 / 4096 + (5103 / 64) * x + (15471 / 256) * x ^ 2
        - (27 / 4) * x ^ 3 - (225 / 16) * x ^ 4 + x ^ 6 := by
  unfold momentPoly; ring

/-- Bernstein positivity on `[13/10, 5/2]`: all 7 degree-6 Bernstein coefficients of
`momentPoly (13/10 + 6/5 * t) - 182` are strictly positive. -/
lemma momentPoly_ge_182_left {x : ℝ} (hlo : 13 / 10 ≤ x) (hhi : x ≤ 5 / 2) :
    182 ≤ momentPoly x := by
  set t : ℝ := (x - 13 / 10) / (6 / 5)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := by simp only [t]; linarith
    linarith
  have hx : x = 13 / 10 + (6 / 5) * t := by simp only [t]; ring
  have hbern :
      momentPoly (13 / 10 + (6 / 5) * t) - 182 =
        (54484901 / 64000000) * (1 - t) ^ 6 +
        6 * (54063197 / 2560000) * t * (1 - t) ^ 5 +
        15 * (89814413 / 2560000) * t ^ 2 * (1 - t) ^ 4 +
        20 * (101484797 / 2560000) * t ^ 3 * (1 - t) ^ 3 +
        15 * (17024137 / 512000) * t ^ 4 * (1 - t) ^ 2 +
        6 * (392353 / 20480) * t ^ 5 * (1 - t) +
        (47645 / 4096) * t ^ 6 := by
    unfold momentPoly; ring
  rw [hx]
  have hpos : 0 ≤ momentPoly (13 / 10 + (6 / 5) * t) - 182 := by
    rw [hbern]; positivity
  linarith

/-- Bernstein positivity on `[5/2, 3]`: all 7 degree-6 Bernstein coefficients of
`momentPoly (5/2 + 1/2 * t) - 182` are strictly positive. -/
lemma momentPoly_ge_182_right {x : ℝ} (hlo : 5 / 2 ≤ x) (hhi : x ≤ 3) :
    182 ≤ momentPoly x := by
  set t : ℝ := (x - 5 / 2) / (1 / 2)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := by simp only [t]; linarith
    linarith
  have hx : x = 5 / 2 + (1 / 2) * t := by simp only [t]; ring
  have hbern :
      momentPoly (5 / 2 + (1 / 2) * t) - 182 =
        (47645 / 4096) * (1 - t) ^ 6 +
        6 * (34801 / 4096) * t * (1 - t) ^ 5 +
        15 * (133133 / 20480) * t ^ 2 * (1 - t) ^ 4 +
        20 * (27349 / 4096) * t ^ 3 * (1 - t) ^ 3 +
        15 * (212777 / 20480) * t ^ 4 * (1 - t) ^ 2 +
        6 * (79513 / 4096) * t ^ 5 * (1 - t) +
        (147553 / 4096) * t ^ 6 := by
    unfold momentPoly; ring
  rw [hx]
  have hpos : 0 ≤ momentPoly (5 / 2 + (1 / 2) * t) - 182 := by
    rw [hbern]; positivity
  linarith

lemma momentPoly_ge_182 {x : ℝ} (hlo : 13 / 10 ≤ x) (hhi : x ≤ 3) :
    182 ≤ momentPoly x := by
  by_cases hmid : x ≤ 5 / 2
  · exact momentPoly_ge_182_left hlo hmid
  · exact momentPoly_ge_182_right (by linarith) hhi

/-- Abstract spectral moment bound: if `n` real numbers `λ_0 ≥ ⋯ ≥ λ_{n-1}` in `[-3, 3]`
satisfy the fullerene moment bounds (`∑ λ = 0`, `∑ λ^2 = 3n`, `∑ λ^3 = 0`, `∑ λ^4 = 15n`,
`∑ λ^6 ≤ 93n`), then `λ_{⌊(n+1)/2⌋ - 1} ≤ 13/10` and `λ_{⌈(n+1)/2⌉ - 1} ≥ -13/10`. -/
theorem fullerene_moment_bound_13_10 {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ)
    (hanti : Antitone lam)
    (hbd_lo : ∀ i, -3 ≤ lam i)
    (hbd_hi : ∀ i, lam i ≤ 3)
    (hm1 : ∑ i : Fin n, lam i = 0)
    (hm2 : ∑ i : Fin n, lam i ^ 2 = 3 * (n : ℝ))
    (hm3 : ∑ i : Fin n, lam i ^ 3 = 0)
    (hm4 : ∑ i : Fin n, lam i ^ 4 = 15 * (n : ℝ))
    (hm6 : ∑ i : Fin n, lam i ^ 6 ≤ 93 * (n : ℝ)) :
    lam ⟨medianHiIdx n, medianHiIdx_lt hn⟩ < 13 / 10 ∧
      -(13 / 10 : ℝ) < lam ⟨medianLoIdx n, medianLoIdx_lt hn⟩ := by
  have hupper : ∀ (mu : Fin n → ℝ), Antitone mu → (∀ i, mu i ≤ 3) →
      (∑ i, mu i = 0) → (∑ i, mu i ^ 2 = 3 * n) → (∑ i, mu i ^ 3 = 0) →
      (∑ i, mu i ^ 4 = 15 * n) → (∑ i, mu i ^ 6 ≤ 93 * n) →
      mu ⟨medianHiIdx n, medianHiIdx_lt hn⟩ < 13 / 10 := by
    intro mu hma hmb h1 h2 h3 h4 h6
    by_contra hge
    rw [not_lt] at hge
    have hexp : ∑ i : Fin n, momentPoly (mu i) =
        (111537 / 4096 : ℝ) * n + (5103 / 64) * ∑ i, mu i + (15471 / 256) * ∑ i, mu i ^ 2 -
          (27 / 4) * ∑ i, mu i ^ 3 - (225 / 16) * ∑ i, mu i ^ 4 + ∑ i, mu i ^ 6 := by
      simp_rw [momentPoly_expand]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                 Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsum_P : ∑ i : Fin n, momentPoly (mu i) ≤ (371073 / 4096 : ℝ) * n := by
      rw [hexp, h1, h2, h3, h4]
      linarith
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ≤ medianHiIdx n)
    have hS_card : S.card = medianHiIdx n + 1 := by
      have hbij : S.card = (Finset.range (medianHiIdx n + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp [S] at hi; simp; omega
        · intro i1 _ i2 _ h; exact Fin.ext h
        · intro r hr; simp at hr
          exact ⟨⟨r, by have := medianHiIdx_lt hn; omega⟩, by simp [S]; omega, rfl⟩
      rw [hbij, Finset.card_range]
    have hlow : (182 : ℝ) * S.card ≤ ∑ i : Fin n, momentPoly (mu i) := by
      calc (182 : ℝ) * S.card
          = ∑ _i ∈ S, (182 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ i ∈ S, momentPoly (mu i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hmu_ge : 13 / 10 ≤ mu i :=
              le_trans hge (hma (show i ≤ ⟨medianHiIdx n, medianHiIdx_lt hn⟩ by
                change i.val ≤ medianHiIdx n; exact hi))
            exact momentPoly_ge_182 hmu_ge (hmb i)
        _ ≤ ∑ i : Fin n, momentPoly (mu i) :=
            Finset.sum_le_univ_sum_of_nonneg (fun i => momentPoly_nonneg (mu i))
    have hcard_ge : (n : ℝ) / 2 ≤ (S.card : ℝ) := by
      have hn2 : (n : ℝ) ≤ 2 * ((medianHiIdx n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 2 * (medianHiIdx n + 1) by unfold medianHiIdx; omega)
      rw [hS_card]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith
  refine ⟨hupper lam hanti hbd_hi hm1 hm2 hm3 hm4 hm6, ?_⟩
  let rev : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
      invFun := fun i => ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  let mu : Fin n → ℝ := fun i => -lam (rev i)
  have hmu_anti : Antitone mu := by
    intro a b hab
    change -lam (rev b) ≤ -lam (rev a)
    have h := hanti (show rev b ≤ rev a by change n - 1 - b.val ≤ n - 1 - a.val; omega)
    linarith
  have hmu_bd : ∀ i, mu i ≤ 3 := fun i => by dsimp [mu]; linarith [hbd_lo (rev i)]
  have hmu1 : ∑ i : Fin n, mu i = 0 := by
    simp only [mu, Finset.sum_neg_distrib, Equiv.sum_comp rev lam, hm1, neg_zero]
  have hmu2 : ∑ i : Fin n, mu i ^ 2 = 3 * (n : ℝ) := by
    have : ∀ i, mu i ^ 2 = lam (rev i) ^ 2 := fun i => by dsimp [mu]; ring
    simp_rw [this, Equiv.sum_comp rev (fun i => lam i ^ 2), hm2]
  have hmu3 : ∑ i : Fin n, mu i ^ 3 = 0 := by
    have : ∀ i, mu i ^ 3 = -(lam (rev i) ^ 3) := fun i => by dsimp [mu]; ring
    simp_rw [this, Finset.sum_neg_distrib, Equiv.sum_comp rev (fun i => lam i ^ 3), hm3, neg_zero]
  have hmu4 : ∑ i : Fin n, mu i ^ 4 = 15 * (n : ℝ) := by
    have : ∀ i, mu i ^ 4 = lam (rev i) ^ 4 := fun i => by dsimp [mu]; ring
    simp_rw [this, Equiv.sum_comp rev (fun i => lam i ^ 4), hm4]
  have hmu6 : ∑ i : Fin n, mu i ^ 6 ≤ 93 * (n : ℝ) := by
    have : ∀ i, mu i ^ 6 = lam (rev i) ^ 6 := fun i => by dsimp [mu]; ring
    simp_rw [this, Equiv.sum_comp rev (fun i => lam i ^ 6)]; exact hm6
  have hres := hupper mu hmu_anti hmu_bd hmu1 hmu2 hmu3 hmu4 hmu6
  have hrev_idx : rev ⟨medianHiIdx n, medianHiIdx_lt hn⟩ = ⟨medianLoIdx n, medianLoIdx_lt hn⟩ := by
    refine Fin.ext ?_
    change n - 1 - medianHiIdx n = medianLoIdx n
    unfold medianHiIdx medianLoIdx; omega
  change -lam (rev ⟨medianHiIdx n, medianHiIdx_lt hn⟩) < 13 / 10 at hres
  rw [hrev_idx] at hres
  linarith

/-- Corollary: `13 / 10 < √2`. -/
lemma thirteen_tenths_lt_sqrt_two : (13 / 10 : ℝ) < Real.sqrt 2 := by
  have hsq : (13 / 10 : ℝ) ^ 2 < 2 := by norm_num
  have h := Real.sqrt_lt_sqrt (by norm_num) hsq
  simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 10)] using h

/-- Matrix-level corollary: any Hermitian matrix `A` (`n > 0`) whose sorted eigenvalues lie in
`[-3, 3]` and satisfy the fullerene trace-moment identities satisfies `R(A) < 13/10 < √2`. -/
theorem fullerene_matrix_hlIndex_lt_13_10 {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hbd_lo : ∀ i, -3 ≤ sortedEigs hA i)
    (hbd_hi : ∀ i, sortedEigs hA i ≤ 3)
    (hm1 : ∑ i : Fin n, sortedEigs hA i = 0)
    (hm2 : ∑ i : Fin n, sortedEigs hA i ^ 2 = 3 * (n : ℝ))
    (hm3 : ∑ i : Fin n, sortedEigs hA i ^ 3 = 0)
    (hm4 : ∑ i : Fin n, sortedEigs hA i ^ 4 = 15 * (n : ℝ))
    (hm6 : ∑ i : Fin n, sortedEigs hA i ^ 6 ≤ 93 * (n : ℝ)) :
    matHLIndex hn hA < 13 / 10 ∧ matHLIndex hn hA < Real.sqrt 2 := by
  obtain ⟨hhp, hhm⟩ := fullerene_moment_bound_13_10 hn (sortedEigs hA) (sortedEigs_antitone hA)
    hbd_lo hbd_hi hm1 hm2 hm3 hm4 hm6
  have hle : matHMinus hn hA ≤ matHPlus hn hA := matHMinus_le_matHPlus hn hA
  have hR : matHLIndex hn hA < 13 / 10 := by
    unfold matHLIndex
    rw [max_lt_iff, abs_lt, abs_lt]
    unfold matHPlus matHMinus at hle ⊢
    exact ⟨⟨by linarith, hhp⟩, ⟨hhm, by linarith⟩⟩
  exact ⟨hR, lt_trans hR thirteen_tenths_lt_sqrt_two⟩

end Track7HLIndex
