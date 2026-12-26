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
# Track 7: Kernel-Verified Spectral Certificates for Extremal Graphs & Fullerenes

All certificates are verified in the **standard Lean 4.36.0 kernel** using structural recursion
(`finSumInt`) and 3-neighbor adjacency lists (`Array (Nat × Nat × Nat)`) — pure kernel
reduction with no placeholders, no bypass tactics, and no custom axioms.

Certified graphs:
- **`K4`** (`n = 4`): 3-regular, `999/1000 < R(K4) < 1001/1000`.
- **`Petersen`** (`n = 10`): 3-regular, girth ≥ 5, `999/1000 < R(Petersen) < 1001/1000`.
- **`C20`** (`n = 20`, dodecahedron fullerene): 3-regular, girth ≥ 5,
  `R(C20) < 1/100000`.
- **`C32`** (`n = 32`, smallest golden-ratio-conjugate fullerene): 3-regular, girth ≥ 5,
  `618033/1000000 < h+(C32) < 618035/1000000`,
  `250/1000 < h-(C32)`, and exact `(A^2+A-I)w = 0` witness.
- **`Ih-C60`** (`n = 60`, Buckminsterfullerene, unique IPR global maximizer): 3-regular,
  girth ≥ 5, `618033/1000000 < h+(C60) < 618035/1000000`,
  `-140/1000 < h-(C60)`, and exact `(A^2+A-I)w = 0` witness.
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

/-- Soundness bridge: if `w` satisfies `(A^2 + A - I) w = 0`, `w ≠ 0`, and its
Rayleigh quotient satisfies `-3 wᵀw < 2 wᵀAw` (excluding the conjugate root
`-(√5 + 1)/2 < -3/2`), then `(√5 - 1)/2` is an exact adjacency eigenvalue. -/
theorem checkPhiRoot_sound {n : ℕ} (nbrs : Array (Nat × Nat × Nat))
    (hval : validCubicNbrs n nbrs = true) (w : Array ℤ)
    (hchk : checkPhiRoot n nbrs w = true)
    (hray : (-3 : ℤ) * finSumInt n (fun i => w.getD i.val 0 * w.getD i.val 0) <
            2 * finSumInt n (fun i =>
              let t := getNbr nbrs i.val
              w.getD i.val 0 * (w.getD t.1 0 + w.getD t.2.1 0 + w.getD t.2.2 0))) :
    ∃ j : Fin n, sortedEigs (adjMatrix_isHermitian (cubicGraphOfNbrs n nbrs)) j =
      (Real.sqrt 5 - 1) / 2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := adjMatrix (cubicGraphOfNbrs n nbrs)
  let hA : A.IsHermitian := adjMatrix_isHermitian (cubicGraphOfNbrs n nbrs)
  let x : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => (w.getD i.val 0 : ℝ))
  have hx_apply : ∀ i : Fin n, x i = (w.getD i.val 0 : ℝ) := fun _ => rfl
  have hmul : ∀ (v : Fin n → ℤ) (i : Fin n),
      ∑ j : Fin n, A i j * (v j : ℝ) =
        ((v ⟨(getNbr nbrs i.val).1,
              by have hb := validCubic_bounds n nbrs hval i; omega⟩ +
          v ⟨(getNbr nbrs i.val).2.1,
              by have hb := validCubic_bounds n nbrs hval i; omega⟩ +
          v ⟨(getNbr nbrs i.val).2.2,
              by have hb := validCubic_bounds n nbrs hval i; omega⟩ : ℤ) : ℝ) := by
    intro v i
    have h1 : ∑ j : Fin n, A i j * (v j : ℝ) =
        ((∑ j : Fin n, cubicAdjInt n nbrs i j * v j : ℤ) : ℝ) := by
      simp only [A, adjMatrix_cubic_eq, Int.cast_sum, Int.cast_mul]
    rw [h1, cubic_mulVec_eq n nbrs hval v i]
  let awInt : Fin n → ℤ := fun j =>
    let tj := getNbr nbrs j.val
    w.getD tj.1 0 + w.getD tj.2.1 0 + w.getD tj.2.2 0
  have hAx : ∀ i : Fin n, symLin A x i = (awInt i : ℝ) := by
    intro i
    change (∑ j : Fin n, A i j * x j) = (awInt i : ℝ)
    simp_rw [hx_apply]
    rw [hmul (fun j => w.getD j.val 0) i]
  have hA2x : ∀ i : Fin n, symLin A (symLin A x) i =
      ((awInt ⟨(getNbr nbrs i.val).1,
            by have hb := validCubic_bounds n nbrs hval i; omega⟩ +
        awInt ⟨(getNbr nbrs i.val).2.1,
            by have hb := validCubic_bounds n nbrs hval i; omega⟩ +
        awInt ⟨(getNbr nbrs i.val).2.2,
            by have hb := validCubic_bounds n nbrs hval i; omega⟩ : ℤ) : ℝ) := by
    intro i
    change (∑ j : Fin n, A i j * symLin A x j) = _
    simp_rw [hAx]
    exact hmul awInt i
  simp only [checkPhiRoot, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
             List.mem_range, bne_iff_ne, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨_, ⟨i0, hi0_lt, hi0_ne⟩⟩, hall⟩
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨i0, hi0_lt⟩) hx0
    simp only [hx_apply, WithLp.ofLp_zero, Pi.zero_apply, Int.cast_eq_zero] at h0
    exact hi0_ne h0
  have hpoly : symLin A (symLin A x) + symLin A x - x = 0 := by
    ext i
    have hi := hall i.val i.isLt
    change symLin A (symLin A x) i + symLin A x i - x i = 0
    rw [hA2x i, hAx i, hx_apply i]
    have hcast : (((awInt ⟨(getNbr nbrs i.val).1,
            by have hb := validCubic_bounds n nbrs hval i; omega⟩ +
          awInt ⟨(getNbr nbrs i.val).2.1,
            by have hb := validCubic_bounds n nbrs hval i; omega⟩ +
          awInt ⟨(getNbr nbrs i.val).2.2,
            by have hb := validCubic_bounds n nbrs hval i; omega⟩) +
          awInt i - w.getD i.val 0 : ℤ) : ℝ) = 0 := by
      exact_mod_cast hi
    simpa only [Int.cast_add, Int.cast_sub] using hcast
  set b := hA.eigenvectorBasis
  have heig_zero : ∀ i : Fin n,
      ((hA.eigenvalues i) ^ 2 + hA.eigenvalues i - 1) * (b.repr x i) = 0 := by
    intro i
    have hx_exp : x = ∑ k : Fin n, (b.repr x k) • b k := (b.sum_repr x).symm
    have hAx_exp : symLin A x = ∑ k : Fin n, (b.repr x k * hA.eigenvalues k) • b k := by
      conv_lhs => rw [hx_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, symLin_eigenvector hA k, smul_smul]
    have hA2x_exp : symLin A (symLin A x) =
        ∑ k : Fin n, (b.repr x k * (hA.eigenvalues k) ^ 2) • b k := by
      rw [hAx_exp, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, symLin_eigenvector hA k, smul_smul]
      congr 1; ring
    have hin : @inner ℝ _ _ (b i) (symLin A (symLin A x) + symLin A x - x) = 0 := by
      rw [hpoly, inner_zero_right]
    rw [inner_sub_right, inner_add_right, hA2x_exp, hAx_exp] at hin
    have hsum1 : @inner ℝ _ _ (b i)
        (∑ k : Fin n, (b.repr x k * (hA.eigenvalues k) ^ 2) • b k) =
        b.repr x i * (hA.eigenvalues i) ^ 2 := by
      rw [inner_sum]
      have hterm : ∀ k : Fin n,
          @inner ℝ _ _ (b i) ((b.repr x k * (hA.eigenvalues k) ^ 2) • b k) =
            if i = k then b.repr x k * (hA.eigenvalues k) ^ 2 else 0 := by
        intro k
        rw [real_inner_smul_right, eigenvectorBasis_inner hA i k]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hsum2 : @inner ℝ _ _ (b i)
        (∑ k : Fin n, (b.repr x k * hA.eigenvalues k) • b k) =
        b.repr x i * hA.eigenvalues i := by
      rw [inner_sum]
      have hterm : ∀ k : Fin n,
          @inner ℝ _ _ (b i) ((b.repr x k * hA.eigenvalues k) • b k) =
            if i = k then b.repr x k * hA.eigenvalues k else 0 := by
        intro k
        rw [real_inner_smul_right, eigenvectorBasis_inner hA i k]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hsum3 : @inner ℝ _ _ (b i) x = b.repr x i := (b.repr_apply_apply x i).symm
    rw [hsum1, hsum2, hsum3] at hin
    linarith
  have hroot : ∃ i : Fin n, b.repr x i ≠ 0 ∧ hA.eigenvalues i = (Real.sqrt 5 - 1) / 2 := by
    by_contra hno
    push Not at hno
    have hneg_only : ∀ i : Fin n, b.repr x i ≠ 0 →
        hA.eigenvalues i = -(Real.sqrt 5 + 1) / 2 := by
      intro i hne
      have hz := (mul_eq_zero.mp (heig_zero i)).resolve_right hne
      have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      have hfac : (hA.eigenvalues i - (Real.sqrt 5 - 1) / 2) *
          (hA.eigenvalues i + (Real.sqrt 5 + 1) / 2) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact (hno i hne (by linarith)).elim
      · linarith
    have hquad_eq : @inner ℝ _ _ x (symLin A x) = (-(Real.sqrt 5 + 1) / 2) * ‖x‖ ^ 2 := by
      rw [inner_symLin_eigenbasis hA x, norm_sq_eigenbasis hA x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hci : b.repr x i = 0
      · change hA.eigenvalues i * (b.repr x i) ^ 2 = (-(Real.sqrt 5 + 1) / 2) * (b.repr x i) ^ 2
        rw [hci]; ring
      · rw [hneg_only i hci]
    have hray_real : (-3 : ℝ) * ‖x‖ ^ 2 < 2 * @inner ℝ _ _ x (symLin A x) := by
      have hcast : (((-3 : ℤ) * finSumInt n (fun i => w.getD i.val 0 * w.getD i.val 0) : ℤ) : ℝ) <
          ((2 * finSumInt n (fun i =>
              let t := getNbr nbrs i.val
              w.getD i.val 0 * (w.getD t.1 0 + w.getD t.2.1 0 + w.getD t.2.2 0)) : ℤ) : ℝ) :=
        Int.cast_lt.mpr hray
      rw [finSumInt_eq_sum, finSumInt_eq_sum] at hcast
      have hnorm_eq : ‖x‖ ^ 2 = ∑ i : Fin n, (w.getD i.val 0 : ℝ) * (w.getD i.val 0 : ℝ) := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hx_apply, Real.norm_eq_abs, sq]
      have hinner_eq : @inner ℝ _ _ x (symLin A x) =
          ∑ i : Fin n, (w.getD i.val 0 : ℝ) * (awInt i : ℝ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hAx i, hx_apply i]; ring
      rw [hnorm_eq, hinner_eq]
      change (-3 : ℝ) * (∑ i : Fin n, (w.getD i.val 0 : ℝ) * (w.getD i.val 0 : ℝ)) <
        2 * (∑ i : Fin n, (w.getD i.val 0 : ℝ) * (awInt i : ℝ))
      simpa only [awInt, Int.cast_mul, Int.cast_add, Int.cast_sum, Int.cast_ofNat, Int.cast_neg]
        using hcast
    have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    have hnp : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith
  rcases hroot with ⟨i, _, hi_eq⟩
  refine ⟨(eigPermEquiv n).symm i, ?_⟩
  rw [← eigPermEquiv_eq_sorted hA ((eigPermEquiv n).symm i), Equiv.apply_symm_apply, hi_eq]


/-! ## K4 (`n = 4`) -/

def nbrsK4 : Array (Nat × Nat × Nat) :=
  #[
    (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)
  ]

def graphK4 : SimpleGraph (Fin 4) := cubicGraphOfNbrs 4 nbrsK4

lemma valid_K4 : validCubicNbrs 4 nbrsK4 = true := by decide

def certU_K4_hi_lt_r0 : Array ℤ := #[0, -173, 0]
def certU_K4_hi_lt_r1 : Array ℤ := #[-152, 58, -59]
def certU_K4_hi_lt_r2 : Array ℤ := #[127, 58, -102]
def certU_K4_hi_lt_r3 : Array ℤ := #[25, 58, 161]
def certU_K4_hi_lt : Array (Array ℤ) := #[
  certU_K4_hi_lt_r0, certU_K4_hi_lt_r1, certU_K4_hi_lt_r2, certU_K4_hi_lt_r3
]

lemma check_K4_hi_lt :
    checkCertLt 4 3 nbrsK4 certU_K4_hi_lt 1000 (-999) = true := by decide

def certU_K4_lo_gt_r0 : Array ℤ := #[-100, 0, -10956]
def certU_K4_lo_gt_r1 : Array ℤ := #[-100, -9629, 3652]
def certU_K4_lo_gt_r2 : Array ℤ := #[-100, 8052, 3652]
def certU_K4_lo_gt_r3 : Array ℤ := #[-100, 1577, 3652]
def certU_K4_lo_gt : Array (Array ℤ) := #[
  certU_K4_lo_gt_r0, certU_K4_lo_gt_r1, certU_K4_lo_gt_r2, certU_K4_lo_gt_r3
]

lemma check_K4_lo_gt :
    checkCertGt 4 3 nbrsK4 certU_K4_lo_gt 1000 (-1001) = true := by decide


/-! ## Petersen (`n = 10`) -/

def nbrsPetersen : Array (Nat × Nat × Nat) :=
  #[
    (1, 4, 5), (0, 2, 6), (1, 3, 7), (2, 4, 8),
    (0, 3, 9), (0, 7, 8), (1, 8, 9), (2, 5, 9),
    (3, 5, 6), (4, 6, 7)
  ]

def graphPetersen : SimpleGraph (Fin 10) := cubicGraphOfNbrs 10 nbrsPetersen

lemma valid_Petersen : validCubicNbrs 10 nbrsPetersen = true := by decide

lemma girth5_Petersen : isGirthGe5 10 nbrsPetersen = true := by decide

def certU_Petersen_hi_lt_r0 : Array ℤ := #[7678, 87, 0, 80, -98, -2]
def certU_Petersen_hi_lt_r1 : Array ℤ := #[1661, 2519, 65, -4, 105, 26]
def certU_Petersen_hi_lt_r2 : Array ℤ := #[-3085, 2093, -7, -81, -93, -27]
def certU_Petersen_hi_lt_r3 : Array ℤ := #[-2464, -5430, -39, 71, 29, 93]
def certU_Petersen_hi_lt_r4 : Array ℤ := #[2700, -6176, -18, -66, 56, -90]
def certU_Petersen_hi_lt_r5 : Array ℤ := #[3317, 3744, -46, -90, 34, 68]
def certU_Petersen_hi_lt_r6 : Array ℤ := #[-2932, 339, -122, 8, -20, -23]
def certU_Petersen_hi_lt_r7 : Array ℤ := #[-2282, 5004, -11, 95, 51, -65]
def certU_Petersen_hi_lt_r8 : Array ℤ := #[-2079, -1347, 104, 5, -22, -68]
def certU_Petersen_hi_lt_r9 : Array ℤ := #[-2514, -834, 76, -19, -44, 89]
def certU_Petersen_hi_lt : Array (Array ℤ) := #[
  certU_Petersen_hi_lt_r0, certU_Petersen_hi_lt_r1, certU_Petersen_hi_lt_r2, certU_Petersen_hi_lt_r3, certU_Petersen_hi_lt_r4, certU_Petersen_hi_lt_r5,
  certU_Petersen_hi_lt_r6, certU_Petersen_hi_lt_r7, certU_Petersen_hi_lt_r8, certU_Petersen_hi_lt_r9
]

lemma check_Petersen_hi_lt :
    checkCertLt 10 6 nbrsPetersen certU_Petersen_hi_lt 1000 (1001) = true := by decide

def certU_Petersen_lo_gt_r0 : Array ℤ := #[63, 482, 635, -266, 6270, 71]
def certU_Petersen_lo_gt_r1 : Array ℤ := #[63, 1897, 5266, -1618, 1356, 2057]
def certU_Petersen_lo_gt_r2 : Array ℤ := #[63, 3836, 2167, 3368, -2519, 1709]
def certU_Petersen_lo_gt_r3 : Array ℤ := #[63, 184, 862, 3942, -2012, -4434]
def certU_Petersen_lo_gt_r4 : Array ℤ := #[63, 2124, -2140, -795, 2205, -5043]
def certU_Petersen_lo_gt_r5 : Array ℤ := #[63, -3539, -2490, 2147, 2708, 3057]
def certU_Petersen_lo_gt_r6 : Array ℤ := #[63, -2421, 2464, -4720, -2394, 277]
def certU_Petersen_lo_gt_r7 : Array ℤ := #[63, 1754, -3961, 1044, -1863, 4086]
def certU_Petersen_lo_gt_r8 : Array ℤ := #[63, -5776, 835, 1369, -1698, -1100]
def certU_Petersen_lo_gt_r9 : Array ℤ := #[63, 1458, -3637, -4471, -2053, -681]
def certU_Petersen_lo_gt : Array (Array ℤ) := #[
  certU_Petersen_lo_gt_r0, certU_Petersen_lo_gt_r1, certU_Petersen_lo_gt_r2, certU_Petersen_lo_gt_r3, certU_Petersen_lo_gt_r4, certU_Petersen_lo_gt_r5,
  certU_Petersen_lo_gt_r6, certU_Petersen_lo_gt_r7, certU_Petersen_lo_gt_r8, certU_Petersen_lo_gt_r9
]

lemma check_Petersen_lo_gt :
    checkCertGt 10 6 nbrsPetersen certU_Petersen_lo_gt 1000 (999) = true := by decide


/-! ## C20 (`n = 20`) -/

def nbrsC20 : Array (Nat × Nat × Nat) :=
  #[
    (1, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9),
    (1, 9, 10), (1, 6, 11), (2, 5, 12), (2, 8, 13),
    (3, 7, 14), (3, 4, 15), (4, 11, 16), (5, 10, 17),
    (6, 13, 17), (7, 12, 18), (8, 15, 18), (9, 14, 16),
    (10, 15, 19), (11, 12, 19), (13, 14, 19), (16, 17, 18)
  ]

def graphC20 : SimpleGraph (Fin 20) := cubicGraphOfNbrs 20 nbrsC20

lemma valid_C20 : validCubicNbrs 20 nbrsC20 = true := by decide

lemma girth5_C20 : isGirthGe5 20 nbrsC20 = true := by decide

def certU_C20_hi_lt_r0 : Array ℤ := #[289, -42227, 6, -2374, -10, 94, 8, 0, -1, -77, 0]
def certU_C20_hi_lt_r1 : Array ℤ := #[10167, -1066, 35670, 20299, 37, -55, -64, 23, 30, 57, -43]
def certU_C20_hi_lt_r2 : Array ℤ := #[-11017, 2216, 1323, -40753, -46, -70, 23, 37, -50, 59, -4]
def certU_C20_hi_lt_r3 : Array ℤ := #[851, -1149, -36993, 20454, 28, -63, 25, -60, 23, 57, 47]
def certU_C20_hi_lt_r4 : Array ℤ := #[22028, 22815, 9403, -26357, -73, 6, 26, -54, 4, -26, 73]
def certU_C20_hi_lt_r5 : Array ℤ := #[-22317, 19412, -9409, 28731, 8, 9, 93, 8, -70, -25, 22]
def certU_C20_hi_lt_r6 : Array ℤ := #[22879, 21666, -27590, -5903, 11, 22, -61, -68, 60, -27, -40]
def certU_C20_hi_lt_r7 : Array ℤ := #[-23168, 20562, 27583, 8277, 91, 25, 7, -6, 54, -27, 49]
def certU_C20_hi_lt_r8 : Array ℤ := #[33045, 20599, 8080, 14396, -63, 14, -62, 29, -66, -25, -33]
def certU_C20_hi_lt_r9 : Array ℤ := #[-33334, 21628, -8086, -12022, 17, 17, 5, 91, 15, -26, -71]
def certU_C20_hi_lt_r10 : Array ℤ := #[23168, -20562, -27583, -8277, 91, 25, 7, -6, -54, 27, -49]
def certU_C20_hi_lt_r11 : Array ℤ := #[-33045, -20599, -8080, -14396, -63, 14, -62, 29, 66, 25, 33]
def certU_C20_hi_lt_r12 : Array ℤ := #[33334, -21628, 8086, 12022, 17, 17, 5, 91, -15, 26, 71]
def certU_C20_hi_lt_r13 : Array ℤ := #[-22028, -22815, -9403, 26357, -73, 6, 26, -54, -4, 26, -73]
def certU_C20_hi_lt_r14 : Array ℤ := #[22317, -19412, 9409, -28731, 8, 9, 93, 8, 70, 25, -22]
def certU_C20_hi_lt_r15 : Array ℤ := #[-22879, -21666, 27590, 5903, 11, 22, -61, -68, -60, 27, 40]
def certU_C20_hi_lt_r16 : Array ℤ := #[11017, -2216, -1323, 40753, -46, -70, 23, 37, 50, -59, 4]
def certU_C20_hi_lt_r17 : Array ℤ := #[-851, 1149, 36993, -20454, 28, -63, 25, -60, -23, -57, -47]
def certU_C20_hi_lt_r18 : Array ℤ := #[-10167, 1066, -35670, -20299, 37, -55, -64, 23, -30, -57, 43]
def certU_C20_hi_lt_r19 : Array ℤ := #[-289, 42227, -6, 2374, -10, 94, 8, 0, 1, 77, 0]
def certU_C20_hi_lt : Array (Array ℤ) := #[
  certU_C20_hi_lt_r0, certU_C20_hi_lt_r1, certU_C20_hi_lt_r2, certU_C20_hi_lt_r3, certU_C20_hi_lt_r4, certU_C20_hi_lt_r5,
  certU_C20_hi_lt_r6, certU_C20_hi_lt_r7, certU_C20_hi_lt_r8, certU_C20_hi_lt_r9, certU_C20_hi_lt_r10, certU_C20_hi_lt_r11,
  certU_C20_hi_lt_r12, certU_C20_hi_lt_r13, certU_C20_hi_lt_r14, certU_C20_hi_lt_r15, certU_C20_hi_lt_r16, certU_C20_hi_lt_r17,
  certU_C20_hi_lt_r18, certU_C20_hi_lt_r19
]

lemma check_C20_hi_lt :
    checkCertLt 20 11 nbrsC20 certU_C20_hi_lt 100000 (1) = true := by decide

def certU_C20_lo_gt_r0 : Array ℤ := #[45, 0, 90, -3, 20, -36, 31, 165, -1, 335, -48912]
def certU_C20_lo_gt_r1 : Array ℤ := #[45, -58, 67, 10, 72, -137, 25, 16, -73, 11776, -1235]
def certU_C20_lo_gt_r2 : Array ℤ := #[45, 40, 68, 42, -40, 34, 129, 49, 90, -12761, 2566]
def certU_C20_lo_gt_r3 : Array ℤ := #[45, 18, 65, -59, -11, 67, -123, 100, -19, 985, -1331]
def certU_C20_lo_gt_r4 : Array ℤ := #[45, -76, 29, -38, 130, -50, -32, -81, 55, 25515, 26427]
def certU_C20_lo_gt_r5 : Array ℤ := #[45, -55, 32, 63, -79, -51, 25, -68, -126, -25850, 22485]
def certU_C20_lo_gt_r6 : Array ℤ := #[45, 6, 33, 83, -18, 108, 106, -55, -60, 26500, 25095]
def certU_C20_lo_gt_r7 : Array ℤ := #[45, 83, 30, 14, -42, -38, -8, -61, 152, -26835, 23816]
def certU_C20_lo_gt_r8 : Array ℤ := #[45, 70, 28, -49, -132, -22, -106, -29, 6, 38276, 23860]
def certU_C20_lo_gt_r9 : Array ℤ := #[45, -29, 27, -81, 100, 125, -48, -36, -24, -38611, 25051]
def certU_C20_lo_gt_r10 : Array ℤ := #[45, -83, -30, -14, -42, -38, -8, -61, 152, 26835, -23816]
def certU_C20_lo_gt_r11 : Array ℤ := #[45, -70, -28, 49, -132, -22, -106, -29, 6, -38276, -23860]
def certU_C20_lo_gt_r12 : Array ℤ := #[45, 29, -27, 81, 100, 125, -48, -36, -24, 38611, -25051]
def certU_C20_lo_gt_r13 : Array ℤ := #[45, 76, -29, 38, 130, -50, -32, -81, 55, -25515, -26427]
def certU_C20_lo_gt_r14 : Array ℤ := #[45, 55, -32, -63, -79, -51, 25, -68, -126, 25850, -22485]
def certU_C20_lo_gt_r15 : Array ℤ := #[45, -6, -33, -83, -18, 108, 106, -55, -60, -26500, -25095]
def certU_C20_lo_gt_r16 : Array ℤ := #[45, -40, -68, -42, -40, 34, 129, 49, 90, 12761, -2566]
def certU_C20_lo_gt_r17 : Array ℤ := #[45, -18, -65, 59, -11, 67, -123, 100, -19, -985, 1331]
def certU_C20_lo_gt_r18 : Array ℤ := #[45, 58, -67, -10, 72, -137, 25, 16, -73, -11776, 1235]
def certU_C20_lo_gt_r19 : Array ℤ := #[45, 0, -90, 3, 20, -36, 31, 165, -1, -335, 48912]
def certU_C20_lo_gt : Array (Array ℤ) := #[
  certU_C20_lo_gt_r0, certU_C20_lo_gt_r1, certU_C20_lo_gt_r2, certU_C20_lo_gt_r3, certU_C20_lo_gt_r4, certU_C20_lo_gt_r5,
  certU_C20_lo_gt_r6, certU_C20_lo_gt_r7, certU_C20_lo_gt_r8, certU_C20_lo_gt_r9, certU_C20_lo_gt_r10, certU_C20_lo_gt_r11,
  certU_C20_lo_gt_r12, certU_C20_lo_gt_r13, certU_C20_lo_gt_r14, certU_C20_lo_gt_r15, certU_C20_lo_gt_r16, certU_C20_lo_gt_r17,
  certU_C20_lo_gt_r18, certU_C20_lo_gt_r19
]

lemma check_C20_lo_gt :
    checkCertGt 20 11 nbrsC20 certU_C20_lo_gt 100000 (-1) = true := by decide


/-! ## C32 (`n = 32`) -/

def nbrsC32 : Array (Nat × Nat × Nat) :=
  #[
    (1, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9),
    (1, 10, 11), (1, 6, 12), (2, 5, 13), (2, 8, 14),
    (3, 7, 15), (3, 10, 16), (4, 9, 17), (4, 12, 18),
    (5, 11, 19), (6, 19, 20), (7, 20, 21), (8, 16, 22),
    (9, 15, 23), (10, 18, 24), (11, 17, 25), (12, 13, 26),
    (13, 14, 27), (14, 22, 28), (15, 21, 29), (16, 24, 29),
    (17, 23, 30), (18, 26, 30), (19, 25, 27), (20, 26, 28),
    (21, 27, 31), (22, 23, 31), (24, 25, 31), (28, 29, 30)
  ]

def graphC32 : SimpleGraph (Fin 32) := cubicGraphOfNbrs 32 nbrsC32

lemma valid_C32 : validCubicNbrs 32 nbrsC32 = true := by decide

lemma girth5_C32 : isGirthGe5 32 nbrsC32 = true := by decide

def certU_C32_hi_lt_r0 : Array ℤ := #[0, 119, -107, 0, -63, 0, 82, 0, 0, -34, 6, 22, -74, 0, 22, 0, -50]
def certU_C32_hi_lt_r1 : Array ℤ := #[0, -21, -32, 130, 82, 21, 0, 0, -40, 14, -54, -63, 50, 19, -34, 11, 40]
def certU_C32_hi_lt_r2 : Array ℤ := #[0, 119, -67, -89, -10, 22, -82, 0, -42, 53, 6, 22, 55, -12, 22, -30, 48]
def certU_C32_hi_lt_r3 : Array ℤ := #[0, -68, 110, -41, -12, -44, -51, 0, 81, -11, 38, -5, 57, -7, -44, 20, 38]
def certU_C32_hi_lt_r4 : Array ℤ := #[0, 119, 110, -13, -14, -20, -82, 0, 66, 10, 6, 22, -38, -41, 22, -27, -51]
def certU_C32_hi_lt_r5 : Array ℤ := #[0, -242, 0, 0, 0, 0, 0, 0, 0, 0, 89, 89, 0, 0, 41, 0, 0]
def certU_C32_hi_lt_r6 : Array ℤ := #[0, -21, 128, -37, -23, -82, 0, 0, 7, -41, -54, -63, -42, 34, -34, 29, -29]
def certU_C32_hi_lt_r7 : Array ℤ := #[0, -68, -14, 47, 96, 61, 51, 0, 62, -13, 38, -5, -5, -8, -44, 47, -42]
def certU_C32_hi_lt_r8 : Array ℤ := #[122223, -68, 105, 52, -38, 25, 0, -51, -76, 32, -38, -5, -51, 25, 44, -39, 17]
def certU_C32_hi_lt_r9 : Array ℤ := #[-122223, -68, -9, -48, 112, 16, 0, 51, -61, 20, -38, -5, 0, -10, 44, -11, -62]
def certU_C32_hi_lt_r10 : Array ℤ := #[0, -68, -33, -36, -100, 53, 51, 0, -42, -47, 38, -5, -4, 9, -44, 13, 62]
def certU_C32_hi_lt_r11 : Array ℤ := #[0, 119, 54, -93, 32, -55, 82, 0, -29, 17, 6, 22, 37, 64, 22, 44, 25]
def certU_C32_hi_lt_r12 : Array ℤ := #[0, -21, -96, -92, -60, 61, 0, 0, 32, 27, -54, -63, -9, -53, -34, -40, -11]
def certU_C32_hi_lt_r13 : Array ℤ := #[0, 119, 54, 93, 32, 55, 82, 0, 29, 17, 6, 22, 37, -64, 22, -44, 25]
def certU_C32_hi_lt_r14 : Array ℤ := #[-122223, -68, -37, 32, -42, -105, 0, 51, 13, -62, -38, -5, 8, 5, 44, -49, 40]
def certU_C32_hi_lt_r15 : Array ℤ := #[75538, 119, -107, -11, -48, -41, 0, 82, -17, -29, -6, 22, 62, -40, -22, 31, -39]
def certU_C32_hi_lt_r16 : Array ℤ := #[-75538, 119, -76, 82, 7, -24, 0, -82, 62, 25, -6, 22, -52, 20, -22, -6, 57]
def certU_C32_hi_lt_r17 : Array ℤ := #[122223, -68, -98, 65, -3, -45, 0, -51, 65, 50, -38, -5, 47, 32, 44, 4, -42]
def certU_C32_hi_lt_r18 : Array ℤ := #[0, -68, -20, 116, 44, 11, -51, 0, -50, -65, 38, -5, -34, -46, -44, -43, -2]
def certU_C32_hi_lt_r19 : Array ℤ := #[0, 119, -44, 102, 25, -2, -82, 0, -25, -62, 6, 22, -17, 53, 22, 57, 2]
def certU_C32_hi_lt_r20 : Array ℤ := #[0, -68, -90, -75, -32, 32, -51, 0, -32, 76, 38, -5, -22, 53, -44, 23, -36]
def certU_C32_hi_lt_r21 : Array ℤ := #[-75538, 119, 108, 25, -24, 6, 0, -82, -53, 42, -6, 22, 9, -55, -22, 52, -23]
def certU_C32_hi_lt_r22 : Array ℤ := #[0, -21, -18, -132, 76, 37, 0, 0, 42, -7, 54, -63, -32, 43, 34, -33, 25]
def certU_C32_hi_lt_r23 : Array ℤ := #[0, -21, 124, 50, -70, 48, 0, 0, -27, -32, 54, -63, 54, 6, 34, -5, -41]
def certU_C32_hi_lt_r24 : Array ℤ := #[75538, 119, 63, -87, 60, -21, 0, 82, -17, 29, -6, 22, -65, -34, -22, 19, 47]
def certU_C32_hi_lt_r25 : Array ℤ := #[-122223, -68, 46, 16, -70, 89, 0, 51, 47, 42, -38, -5, -8, 5, 44, 59, 22]
def certU_C32_hi_lt_r26 : Array ℤ := #[0, -68, 47, -11, 5, -113, 51, 0, -20, 61, 38, -5, 10, -1, -44, -60, -19]
def certU_C32_hi_lt_r27 : Array ℤ := #[122223, -68, -7, -117, 41, 20, 0, -51, 11, -81, -38, -5, 4, -57, 44, 35, 25]
def certU_C32_hi_lt_r28 : Array ℤ := #[75538, 119, 44, 98, -11, 62, 0, 82, 34, 0, -6, 22, 4, 73, -22, -50, -7]
def certU_C32_hi_lt_r29 : Array ℤ := #[0, -242, 0, 0, 0, 0, 0, 0, 0, 0, -89, 89, 0, 0, -41, 0, 0]
def certU_C32_hi_lt_r30 : Array ℤ := #[-75538, 119, -33, -106, 17, 18, 0, -82, -10, -66, -6, 22, 43, 36, -22, -46, -34]
def certU_C32_hi_lt_r31 : Array ℤ := #[0, -21, -106, 82, -6, -85, 0, 0, -14, 40, 54, -63, -21, -49, 34, 38, 16]
def certU_C32_hi_lt : Array (Array ℤ) := #[
  certU_C32_hi_lt_r0, certU_C32_hi_lt_r1, certU_C32_hi_lt_r2, certU_C32_hi_lt_r3, certU_C32_hi_lt_r4, certU_C32_hi_lt_r5,
  certU_C32_hi_lt_r6, certU_C32_hi_lt_r7, certU_C32_hi_lt_r8, certU_C32_hi_lt_r9, certU_C32_hi_lt_r10, certU_C32_hi_lt_r11,
  certU_C32_hi_lt_r12, certU_C32_hi_lt_r13, certU_C32_hi_lt_r14, certU_C32_hi_lt_r15, certU_C32_hi_lt_r16, certU_C32_hi_lt_r17,
  certU_C32_hi_lt_r18, certU_C32_hi_lt_r19, certU_C32_hi_lt_r20, certU_C32_hi_lt_r21, certU_C32_hi_lt_r22, certU_C32_hi_lt_r23,
  certU_C32_hi_lt_r24, certU_C32_hi_lt_r25, certU_C32_hi_lt_r26, certU_C32_hi_lt_r27, certU_C32_hi_lt_r28, certU_C32_hi_lt_r29,
  certU_C32_hi_lt_r30, certU_C32_hi_lt_r31
]

lemma check_C32_hi_lt :
    checkCertLt 32 17 nbrsC32 certU_C32_hi_lt 1000000 (618035) = true := by decide

def certU_C32_hi_gt_r0 : Array ℤ := #[35, -41, 0, 56, -8, 0, 81, 0, -90, -120, 0, 161, 0, 299, -66626, 0]
def certU_C32_hi_gt_r1 : Array ℤ := #[35, -56, 22, 24, -60, -58, 33, 17, -69, -203, -77, -99, -261, -30, 0, 0]
def certU_C32_hi_gt_r2 : Array ℤ := #[35, -41, -31, 45, -8, 32, 102, 1, 30, -28, 93, 161, 368, 1, 66626, 0]
def certU_C32_hi_gt_r3 : Array ℤ := #[35, -9, 9, 72, 54, 27, 10, -18, -100, 121, -16, 59, -108, 238, -107803, 0]
def certU_C32_hi_gt_r4 : Array ℤ := #[35, -41, 54, 4, -8, -104, -24, 26, -16, -66, -71, 161, -183, -320, 66626, 0]
def certU_C32_hi_gt_r5 : Array ℤ := #[35, -65, 0, 0, -98, 0, 0, 0, 0, 0, 0, -396, 0, 0, 0, 0]
def certU_C32_hi_gt_r6 : Array ℤ := #[35, -56, -32, 7, -60, 57, 34, 52, 49, 35, 214, -99, 156, -211, 0, 0]
def certU_C32_hi_gt_r7 : Array ℤ := #[35, -9, -45, 49, 54, -2, 65, -50, 88, 59, -129, 59, 102, -87, 107803, 0]
def certU_C32_hi_gt_r8 : Array ℤ := #[35, 9, -17, 70, 54, 29, -1, -101, 6, 100, -70, -59, -206, -161, 0, 107803]
def certU_C32_hi_gt_r9 : Array ℤ := #[35, 9, 40, 54, 54, 19, -62, 73, -69, 131, 56, -59, 131, 29, 0, -107803]
def certU_C32_hi_gt_r10 : Array ℤ := #[35, -9, 65, 15, 54, -55, -34, 101, -1, 82, 116, 59, -126, -45, 107803, 0]
def certU_C32_hi_gt_r11 : Array ℤ := #[35, -41, 49, -28, -8, -71, -41, -78, 45, 60, -104, 161, 259, -149, -66626, 0]
def certU_C32_hi_gt_r12 : Array ℤ := #[35, -56, 10, -31, -60, 1, -67, -68, 20, 168, -137, -99, 104, 241, 0, 0]
def certU_C32_hi_gt_r13 : Array ℤ := #[35, -41, -49, -28, -8, 71, -41, 78, 45, 60, 104, 161, -259, -149, -66626, 0]
def certU_C32_hi_gt_r14 : Array ℤ := #[35, 9, -66, 8, 54, -63, 14, 23, 98, -17, -141, -59, -91, 98, 0, -107803]
def certU_C32_hi_gt_r15 : Array ℤ := #[35, 41, -6, 56, -8, 26, -77, -88, 22, -89, 81, -161, -139, -264, 0, 66626]
def certU_C32_hi_gt_r16 : Array ℤ := #[35, 41, 26, 48, -8, 62, -86, 30, -6, -83, -50, -161, 325, -173, 0, -66626]
def certU_C32_hi_gt_r17 : Array ℤ := #[35, 9, 69, -21, 54, -13, 26, 56, 84, 11, 122, -59, -36, 259, 0, 107803]
def certU_C32_hi_gt_r18 : Array ℤ := #[35, -9, 58, -44, 54, -22, 18, -77, 65, -47, 113, 59, 260, -26, -107803, 0]
def certU_C32_hi_gt_r19 : Array ℤ := #[35, -41, -23, -49, -8, 72, -78, -27, -14, 94, -22, 161, -185, 318, 66626, 0]
def certU_C32_hi_gt_r20 : Array ℤ := #[35, -9, -67, -28, 54, -5, -28, 95, 34, -74, -97, 59, -153, -212, -107803, 0]
def certU_C32_hi_gt_r21 : Array ℤ := #[35, 41, -54, -1, -8, -106, -11, -10, 29, -1, 97, -161, -13, 368, 0, -66626]
def certU_C32_hi_gt_r22 : Array ℤ := #[35, 56, -24, 22, -60, -45, -49, -63, 33, -98, 194, 99, -217, 148, 0, 0]
def certU_C32_hi_gt_r23 : Array ℤ := #[35, 56, 31, 10, -60, 65, -14, 60, 38, -119, -182, 99, 237, 114, 0, 0]
def certU_C32_hi_gt_r24 : Array ℤ := #[35, 41, 51, -23, -8, 54, 61, 63, 65, -26, -117, -161, -159, 252, 0, 66626]
def certU_C32_hi_gt_r25 : Array ℤ := #[35, 9, 26, -61, 54, 44, 47, -97, -29, -114, 86, -59, -40, -128, 0, -107803]
def certU_C32_hi_gt_r26 : Array ℤ := #[35, -9, -20, -64, 54, 57, -31, -51, -87, -142, 13, 59, 24, 132, 107803, 0]
def certU_C32_hi_gt_r27 : Array ℤ := #[35, 9, -53, -50, 54, -16, -24, 45, -91, -111, -52, -59, 242, -98, 0, 107803]
def certU_C32_hi_gt_r28 : Array ℤ := #[35, 41, -45, -33, -8, -80, 16, 25, -87, 114, 37, -161, 298, 12, 0, 66626]
def certU_C32_hi_gt_r29 : Array ℤ := #[35, 65, 0, 0, -98, 0, 0, 0, 0, 0, 0, 396, 0, 0, 0, 0]
def certU_C32_hi_gt_r30 : Array ℤ := #[35, 41, 28, -46, -8, 44, 97, -20, -23, 85, -47, -161, -312, -195, 0, -66626]
def certU_C32_hi_gt_r31 : Array ℤ := #[35, 56, -7, -32, -60, -20, 64, 3, -71, 217, -12, 99, -20, -262, 0, 0]
def certU_C32_hi_gt : Array (Array ℤ) := #[
  certU_C32_hi_gt_r0, certU_C32_hi_gt_r1, certU_C32_hi_gt_r2, certU_C32_hi_gt_r3, certU_C32_hi_gt_r4, certU_C32_hi_gt_r5,
  certU_C32_hi_gt_r6, certU_C32_hi_gt_r7, certU_C32_hi_gt_r8, certU_C32_hi_gt_r9, certU_C32_hi_gt_r10, certU_C32_hi_gt_r11,
  certU_C32_hi_gt_r12, certU_C32_hi_gt_r13, certU_C32_hi_gt_r14, certU_C32_hi_gt_r15, certU_C32_hi_gt_r16, certU_C32_hi_gt_r17,
  certU_C32_hi_gt_r18, certU_C32_hi_gt_r19, certU_C32_hi_gt_r20, certU_C32_hi_gt_r21, certU_C32_hi_gt_r22, certU_C32_hi_gt_r23,
  certU_C32_hi_gt_r24, certU_C32_hi_gt_r25, certU_C32_hi_gt_r26, certU_C32_hi_gt_r27, certU_C32_hi_gt_r28, certU_C32_hi_gt_r29,
  certU_C32_hi_gt_r30, certU_C32_hi_gt_r31
]

lemma check_C32_hi_gt :
    checkCertGt 32 16 nbrsC32 certU_C32_hi_gt 1000000 (618033) = true := by decide

def certU_C32_lo_gt_r0 : Array ℤ := #[35, -40, 0, 55, -7, 0, 76, 0, -82, -86, 0, 89, 0, 138, -117, 0, 1047]
def certU_C32_lo_gt_r1 : Array ℤ := #[35, -55, 21, 24, -57, -55, 31, 15, -63, -146, -55, -55, -121, -14, 0, 0, -181]
def certU_C32_lo_gt_r2 : Array ℤ := #[35, -40, -30, 44, -7, 29, 95, 1, 28, -20, 67, 89, 170, 1, 117, 0, 1047]
def certU_C32_lo_gt_r3 : Array ℤ := #[35, -9, 9, 71, 51, 25, 10, -16, -90, 87, -11, 32, -50, 110, -190, 0, -600]
def certU_C32_lo_gt_r4 : Array ℤ := #[35, -40, 53, 4, -7, -97, -22, 23, -15, -48, -51, 89, -85, -148, 117, 0, 1047]
def certU_C32_lo_gt_r5 : Array ℤ := #[35, -64, 0, 0, -92, 0, 0, 0, 0, 0, 0, -218, 0, 0, 0, 0, -2140]
def certU_C32_lo_gt_r6 : Array ℤ := #[35, -55, -31, 6, -57, 54, 32, 47, 45, 25, 154, -55, 72, -97, 0, 0, -181]
def certU_C32_lo_gt_r7 : Array ℤ := #[35, -9, -45, 48, 51, -1, 61, -45, 80, 43, -93, 32, 47, -40, 190, 0, -600]
def certU_C32_lo_gt_r8 : Array ℤ := #[35, 9, -17, 69, 51, 27, -1, -92, 6, 72, -50, -32, -95, -74, 0, 190, -600]
def certU_C32_lo_gt_r9 : Array ℤ := #[35, 9, 39, 53, 51, 18, -58, 66, -63, 94, 40, -32, 60, 14, 0, -190, -600]
def certU_C32_lo_gt_r10 : Array ℤ := #[35, -9, 64, 15, 51, -52, -32, 92, -1, 59, 84, 32, -58, -21, 190, 0, -600]
def certU_C32_lo_gt_r11 : Array ℤ := #[35, -40, 48, -28, -7, -66, -38, -71, 41, 43, -75, 89, 120, -69, -117, 0, 1047]
def certU_C32_lo_gt_r12 : Array ℤ := #[35, -55, 10, -30, -57, 1, -63, -62, 18, 121, -99, -55, 48, 111, 0, 0, -181]
def certU_C32_lo_gt_r13 : Array ℤ := #[35, -40, -48, -28, -7, 66, -38, 71, 41, 43, 75, 89, -120, -69, -117, 0, 1047]
def certU_C32_lo_gt_r14 : Array ℤ := #[35, 9, -65, 8, 51, -59, 14, 21, 89, -12, -102, -32, -42, 46, 0, -190, -600]
def certU_C32_lo_gt_r15 : Array ℤ := #[35, 40, -6, 55, -7, 24, -72, -80, 20, -64, 58, -89, -64, -122, 0, 117, 1047]
def certU_C32_lo_gt_r16 : Array ℤ := #[35, 40, 25, 47, -7, 58, -81, 27, -5, -60, -36, -89, 150, -80, 0, -117, 1047]
def certU_C32_lo_gt_r17 : Array ℤ := #[35, 9, 68, -20, 51, -12, 24, 51, 76, 8, 88, -32, -17, 120, 0, 190, -600]
def certU_C32_lo_gt_r18 : Array ℤ := #[35, -9, 57, -43, 51, -21, 17, -70, 59, -34, 81, 32, 120, -12, -190, 0, -600]
def certU_C32_lo_gt_r19 : Array ℤ := #[35, -40, -23, -48, -7, 68, -73, -25, -13, 68, -16, 89, -86, 147, 117, 0, 1047]
def certU_C32_lo_gt_r20 : Array ℤ := #[35, -9, -66, -27, 51, -4, -27, 87, 31, -53, -70, 32, -71, -98, -190, 0, -600]
def certU_C32_lo_gt_r21 : Array ℤ := #[35, 40, -53, -1, -7, -99, -10, -9, 26, -1, 70, -89, -6, 170, 0, -117, 1047]
def certU_C32_lo_gt_r22 : Array ℤ := #[35, 55, -24, 21, -57, -42, -46, -58, 30, -71, 139, 55, -100, 68, 0, 0, -181]
def certU_C32_lo_gt_r23 : Array ℤ := #[35, 55, 30, 10, -57, 61, -13, 55, 35, -85, -131, 55, 109, 53, 0, 0, -181]
def certU_C32_lo_gt_r24 : Array ℤ := #[35, 40, 50, -22, -7, 51, 57, 57, 59, -18, -84, -89, -74, 117, 0, 117, 1047]
def certU_C32_lo_gt_r25 : Array ℤ := #[35, 9, 26, -60, 51, 41, 44, -88, -26, -82, 62, -32, -18, -59, 0, -190, -600]
def certU_C32_lo_gt_r26 : Array ℤ := #[35, -9, -19, -63, 51, 53, -29, -47, -79, -102, 9, 32, 11, 61, 190, 0, -600]
def certU_C32_lo_gt_r27 : Array ℤ := #[35, 9, -52, -49, 51, -15, -23, 41, -82, -80, -37, -32, 112, -45, 0, 190, -600]
def certU_C32_lo_gt_r28 : Array ℤ := #[35, 40, -44, -32, -7, -75, 15, 23, -79, 82, 26, -89, 138, 5, 0, 117, 1047]
def certU_C32_lo_gt_r29 : Array ℤ := #[35, 64, 0, 0, -92, 0, 0, 0, 0, 0, 0, 218, 0, 0, 0, 0, -2140]
def certU_C32_lo_gt_r30 : Array ℤ := #[35, 40, 28, -45, -7, 41, 91, -18, -21, 61, -34, -89, -144, -90, 0, -117, 1047]
def certU_C32_lo_gt_r31 : Array ℤ := #[35, 55, -7, -31, -57, -19, 60, 3, -65, 156, -8, 55, -9, -121, 0, 0, -181]
def certU_C32_lo_gt : Array (Array ℤ) := #[
  certU_C32_lo_gt_r0, certU_C32_lo_gt_r1, certU_C32_lo_gt_r2, certU_C32_lo_gt_r3, certU_C32_lo_gt_r4, certU_C32_lo_gt_r5,
  certU_C32_lo_gt_r6, certU_C32_lo_gt_r7, certU_C32_lo_gt_r8, certU_C32_lo_gt_r9, certU_C32_lo_gt_r10, certU_C32_lo_gt_r11,
  certU_C32_lo_gt_r12, certU_C32_lo_gt_r13, certU_C32_lo_gt_r14, certU_C32_lo_gt_r15, certU_C32_lo_gt_r16, certU_C32_lo_gt_r17,
  certU_C32_lo_gt_r18, certU_C32_lo_gt_r19, certU_C32_lo_gt_r20, certU_C32_lo_gt_r21, certU_C32_lo_gt_r22, certU_C32_lo_gt_r23,
  certU_C32_lo_gt_r24, certU_C32_lo_gt_r25, certU_C32_lo_gt_r26, certU_C32_lo_gt_r27, certU_C32_lo_gt_r28, certU_C32_lo_gt_r29,
  certU_C32_lo_gt_r30, certU_C32_lo_gt_r31
]

lemma check_C32_lo_gt :
    checkCertGt 32 17 nbrsC32 certU_C32_lo_gt 1000 (250) = true := by decide

def phiWitnessC32 : Array ℤ := #[-1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma phiWitnessC32_check :
    checkPhiRoot 32 nbrsC32 phiWitnessC32 = true := by decide


/-! ## C60 (`n = 60`) -/

def nbrsC60 : Array (Nat × Nat × Nat) :=
  #[
    (1, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9),
    (1, 9, 10), (1, 11, 12), (2, 12, 13), (2, 14, 15),
    (3, 15, 16), (3, 4, 17), (4, 18, 19), (5, 19, 20),
    (5, 6, 21), (6, 14, 22), (7, 13, 23), (7, 8, 24),
    (8, 25, 26), (9, 26, 27), (10, 27, 28), (10, 11, 29),
    (11, 21, 30), (12, 20, 31), (13, 31, 32), (14, 33, 34),
    (15, 25, 34), (16, 24, 35), (16, 17, 36), (17, 18, 37),
    (18, 29, 38), (19, 28, 39), (20, 39, 40), (21, 22, 41),
    (22, 33, 42), (23, 32, 43), (23, 24, 44), (25, 45, 46),
    (26, 37, 46), (27, 36, 47), (28, 47, 48), (29, 30, 49),
    (30, 41, 50), (31, 40, 42), (32, 41, 51), (33, 44, 52),
    (34, 43, 45), (35, 44, 53), (35, 36, 54), (37, 38, 55),
    (38, 49, 56), (39, 48, 50), (40, 49, 57), (42, 52, 57),
    (43, 51, 58), (45, 54, 58), (46, 53, 55), (47, 54, 56),
    (48, 55, 59), (50, 51, 59), (52, 53, 59), (56, 57, 58)
  ]

def graphC60 : SimpleGraph (Fin 60) := cubicGraphOfNbrs 60 nbrsC60

lemma valid_C60 : validCubicNbrs 60 nbrsC60 = true := by decide

lemma girth5_C60 : isGirthGe5 60 nbrsC60 = true := by decide

def certU_C60_hi_lt_r0 : Array ℤ := #[-103281, 92, 0, 0, 0, 0, -80, 0, 0, 0, 75, 0, -56, 0, 0, 0, 0, 69, 0, 0, 0, 0, 0, 57, 0, 52, 0, 0, 0, -45, 0]
def certU_C60_hi_lt_r1 : Array ℤ := #[-8821, 35, -85, 0, 64, -42, -25, 34, 31, -35, -47, 6, 37, 42, -5, -13, 20, -41, -38, -34, 16, -39, -10, -38, 14, -41, 18, 22, -25, 36, -6]
def certU_C60_hi_lt_r2 : Array ℤ := #[-46189, -84, 9, 38, 0, 0, 80, -27, -69, -4, -3, 12, 7, -42, -37, 49, -26, -31, -4, 27, -34, 15, -21, -38, 10, -51, -6, -5, 0, 45, 0]
def certU_C60_hi_lt_r3 : Array ℤ := #[-8821, 35, 77, -38, -64, 42, -25, -6, 38, 39, -47, -18, 37, 0, 42, -36, 6, -41, 42, 7, 18, 24, 30, -38, -24, -41, -12, -17, 25, 36, 6]
def certU_C60_hi_lt_r4 : Array ℤ := #[60462, -57, -62, -39, 40, -26, 65, -25, 14, 62, 23, 21, -21, -26, 45, 44, -1, 6, 53, -1, 7, 54, -16, 10, -25, 15, -35, -25, 41, -14, 10]
def certU_C60_hi_lt_r5 : Array ℤ := #[37367, -40, 74, 39, -64, 42, 25, -19, -54, -16, -36, -29, 23, -34, -38, -23, -32, -10, 8, 56, -38, 23, 35, 10, -10, 39, -10, -32, 25, -36, 6]
def certU_C60_hi_lt_r6 : Array ℤ := #[37367, -40, -82, 16, -8, -76, 25, 4, 58, -7, -36, 31, 23, 51, 3, -46, -17, -10, 18, -45, 12, -30, 46, 10, -17, 39, 24, -18, 6, -36, 26]
def certU_C60_hi_lt_r7 : Array ℤ := #[37367, -40, 80, -21, 8, 76, 25, 31, 32, 12, -36, -47, 23, 9, 50, -33, 59, -10, -11, 1, 56, 0, -4, 10, -8, 39, -10, 32, -6, -36, -26]
def certU_C60_hi_lt_r8 : Array ℤ := #[37367, -40, -49, 67, 64, -42, 25, -50, -32, -13, -36, 26, 23, -42, -30, 53, 16, -10, -10, -39, 4, -8, -56, 10, 26, 39, 2, 23, -25, -36, -6]
def certU_C60_hi_lt_r9 : Array ℤ := #[60462, -57, 38, -62, -40, 26, 65, 58, -17, -38, 23, -2, -21, 42, -31, 5, -26, 6, -58, 28, -41, -39, -5, 10, 35, 15, 29, 20, -41, -14, -10]
def certU_C60_hi_lt_r10 : Array ℤ := #[-14273, 29, 56, 68, -40, 26, -65, -60, -32, -8, -5, -31, 13, -46, -29, -63, 7, 25, 9, 7, 12, -30, 46, 10, 15, -13, 42, 23, -41, 14, -10]
def certU_C60_hi_lt_r11 : Array ℤ := #[-51640, -90, 7, -22, -48, -50, 40, 13, -2, 40, 40, 47, -18, -9, 52, 17, -23, 35, 9, -52, 56, 0, -4, 10, -14, -23, 26, 37, -36, 22, 15]
def certU_C60_hi_lt_r12 : Array ℤ := #[83556, 60, 68, 17, 8, 76, -25, -22, 42, 16, 54, -16, -53, 17, 7, 33, 55, 21, 16, -4, 4, -8, -56, 10, 27, -35, -17, 22, -6, 36, -26]
def certU_C60_hi_lt_r13 : Array ℤ := #[-14273, 29, -66, -58, -5, -47, -65, 44, -48, -3, -5, -37, 13, -48, 25, -7, -1, 25, -41, 49, 7, 54, -16, 10, 8, -13, -39, 31, -9, 14, -42]
def certU_C60_hi_lt_r14 : Array ℤ := #[-14273, 29, 34, -81, 5, 47, -65, -29, -3, 25, -5, 64, 13, 20, -51, 38, -15, 25, 39, -32, -41, -39, -5, 10, 8, -13, 31, -39, 9, 14, 42]
def certU_C60_hi_lt_r15 : Array ℤ := #[83556, 60, -54, 45, -8, -76, -25, 16, 30, -37, 54, -15, -53, 9, 16, -33, -55, 21, -16, 4, -38, 23, 35, 10, 3, -35, 0, -38, 6, 36, 26]
def certU_C60_hi_lt_r16 : Array ℤ := #[-51640, -90, -16, -17, 48, 50, 40, 56, -26, 15, 40, 0, -18, 51, -15, -17, 23, 35, -9, 52, 12, -30, 46, 10, -46, -23, 7, -4, 36, 22, -15]
def certU_C60_hi_lt_r17 : Array ℤ := #[-14273, 29, -20, 85, 40, -26, -65, -45, -29, -52, -5, 0, 13, -34, -43, -16, 36, 25, -2, -51, 56, 0, -4, 10, -41, -13, -28, -9, 41, 14, 10]
def certU_C60_hi_lt_r18 : Array ℤ := #[-46189, -20, 89, -16, -73, -34, 0, 71, -10, -3, -18, -10, -28, 46, -15, 20, -39, -31, -27, -35, 4, -8, -56, 10, -22, 6, -46, 9, 31, 0, 32]
def certU_C60_hi_lt_r19 : Array ℤ := #[-23094, 73, -35, 45, 48, 50, -40, 31, 37, -49, 1, 30, 30, 46, 11, 38, 29, -16, -41, 23, -34, 15, -21, -38, 8, 13, -27, -42, 36, -22, -15]
def certU_C60_hi_lt_r20 : Array ℤ := #[-46189, -20, -40, -81, 34, -73, 0, -29, 20, 13, -18, -62, -28, 1, -49, -43, 40, -31, 19, 5, -41, -39, -5, 10, 38, 6, -28, -21, 32, 0, -31]
def certU_C60_hi_lt_r21 : Array ℤ := #[-23094, 73, -1, -57, 69, 5, -40, 44, -58, 2, 1, 18, 30, -41, 24, 16, -40, -16, -52, -4, 18, 24, 30, -38, -40, 13, 30, -6, -16, -22, 35]
def certU_C60_hi_lt_r22 : Array ℤ := #[-31915, 7, 57, 73, 5, 47, 65, -32, 8, -14, 46, -47, -55, -1, 11, 20, 34, -56, 10, -3, 16, -39, -10, -38, -10, 9, 46, -21, 9, -14, 42]
def certU_C60_hi_lt_r23 : Array ℤ := #[-31915, 7, -19, 90, -5, -47, 65, -37, 20, -41, 46, 0, -55, 11, -2, -20, -34, -56, -10, 3, 18, 24, 30, -38, -20, 9, -29, 37, -9, -14, -42]
def certU_C60_hi_lt_r24 : Array ℤ := #[-23094, 73, -24, -52, -69, -5, -40, -2, -39, 49, 1, 41, 30, 20, -43, 33, 14, -16, 48, 32, 16, -39, -10, -38, -26, 13, 7, 42, 16, -22, -35]
def certU_C60_hi_lt_r25 : Array ℤ := #[-46189, -20, 0, -90, -34, 73, 0, -19, 34, -59, -18, 16, -28, -48, 7, -37, 2, -31, -12, -49, 7, 54, -16, 10, 43, 6, -17, -23, -32, 0, 31]
def certU_C60_hi_lt_r26 : Array ℤ := #[-23094, 73, 51, 25, -48, -50, -40, -4, 32, 53, 1, -42, 30, 16, 45, 11, -55, -16, 37, 4, -34, 15, -21, -38, 49, 13, -4, 11, -36, -22, 15]
def certU_C60_hi_lt_r27 : Array ℤ := #[-46189, -20, -87, 25, 73, 34, 0, 4, 24, 53, -18, 44, -28, -9, 48, 10, 23, -31, 24, 52, -38, 23, 35, 10, 20, 6, 47, -8, -31, 0, -32]
def certU_C60_hi_lt_r28 : Array ℤ := #[31915, -7, 19, -90, -5, -47, 65, -37, 20, -41, 46, 0, 55, -11, 2, 20, 34, 56, 10, -3, 18, 24, 30, -38, 20, -9, 29, -37, -9, -14, -42]
def certU_C60_hi_lt_r29 : Array ℤ := #[51640, 50, -58, -52, 69, 5, 40, 6, -14, 32, -37, -55, -38, -11, -40, -16, -30, -35, 49, 7, 0, 0, 0, 57, -21, 4, 2, 47, -16, 22, 35]
def certU_C60_hi_lt_r30 : Array ℤ := #[46189, 20, 0, 90, -34, 73, 0, -19, 34, -59, -18, 16, 28, 48, -7, 37, -2, 31, 12, 49, 7, 54, -16, 10, -43, -6, 17, 23, -32, 0, 31]
def certU_C60_hi_lt_r31 : Array ℤ := #[-51640, -50, -29, 72, -69, -5, 40, -6, 14, -32, -37, 55, 38, 41, 6, -16, -30, 35, 49, 7, 0, 0, 0, 57, 39, -4, -31, 15, 16, 22, -35]
def certU_C60_hi_lt_r32 : Array ℤ := #[46189, 20, 87, -25, 73, 34, 0, 4, 24, 53, -18, 44, 28, 9, -48, -10, -23, 31, -24, -52, -38, 23, 35, 10, -20, -6, -47, 8, -31, 0, -32]
def certU_C60_hi_lt_r33 : Array ℤ := #[46189, 20, -89, 16, -73, -34, 0, 71, -10, -3, -18, -10, 28, -46, 15, -20, 39, 31, 27, 35, 4, -8, -56, 10, 22, -6, 46, -9, 31, 0, 32]
def certU_C60_hi_lt_r34 : Array ℤ := #[-51640, -50, 58, 52, 69, 5, 40, 6, -14, 32, -37, -55, 38, 11, 40, 16, 30, 35, -49, -7, 0, 0, 0, 57, 21, -4, -2, -47, -16, 22, 35]
def certU_C60_hi_lt_r35 : Array ℤ := #[46189, 20, 40, 81, 34, -73, 0, -29, 20, 13, -18, -62, 28, -1, 49, 43, -40, 31, -19, -5, -41, -39, -5, 10, -38, -6, 28, 21, 32, 0, -31]
def certU_C60_hi_lt_r36 : Array ℤ := #[51640, 50, 29, -72, -69, -5, 40, -6, 14, -32, -37, 55, -38, -41, -6, 16, 30, -35, -49, -7, 0, 0, 0, 57, -39, 4, 31, -15, 16, 22, -35]
def certU_C60_hi_lt_r37 : Array ℤ := #[31915, -7, -57, -73, 5, 47, 65, -32, 8, -14, 46, -47, 55, 1, -11, -20, -34, 56, -10, 3, 16, -39, -10, -38, 10, -9, -46, 21, 9, -14, 42]
def certU_C60_hi_lt_r38 : Array ℤ := #[14273, -29, -34, 81, 5, 47, -65, -29, -3, 25, -5, 64, -13, -20, 51, -38, 15, -25, -39, 32, -41, -39, -5, 10, -8, 13, -31, 39, 9, 14, 42]
def certU_C60_hi_lt_r39 : Array ℤ := #[23094, -73, 24, 52, -69, -5, -40, -2, -39, 49, 1, 41, -30, -20, 43, -33, -14, 16, -48, -32, 16, -39, -10, -38, 26, -13, -7, -42, 16, -22, -35]
def certU_C60_hi_lt_r40 : Array ℤ := #[51640, 90, 16, 17, 48, 50, 40, 56, -26, 15, 40, 0, 18, -51, 15, 17, -23, -35, 9, -52, 12, -30, 46, 10, 46, 23, -7, 4, 36, 22, -15]
def certU_C60_hi_lt_r41 : Array ℤ := #[23094, -73, -51, -25, -48, -50, -40, -4, 32, 53, 1, -42, -30, -16, -45, -11, 55, 16, -37, -4, -34, 15, -21, -38, -49, -13, 4, -11, -36, -22, 15]
def certU_C60_hi_lt_r42 : Array ℤ := #[14273, -29, 20, -85, 40, -26, -65, -45, -29, -52, -5, 0, -13, 34, 43, 16, -36, -25, 2, 51, 56, 0, -4, 10, 41, 13, 28, 9, 41, 14, 10]
def certU_C60_hi_lt_r43 : Array ℤ := #[14273, -29, -56, -68, -40, 26, -65, -60, -32, -8, -5, -31, -13, 46, 29, 63, -7, -25, -9, -7, 12, -30, 46, 10, -15, 13, -42, -23, -41, 14, -10]
def certU_C60_hi_lt_r44 : Array ℤ := #[23094, -73, 35, -45, 48, 50, -40, 31, 37, -49, 1, 30, -30, -46, -11, -38, -29, 16, 41, -23, -34, 15, -21, -38, -8, -13, 27, 42, 36, -22, -15]
def certU_C60_hi_lt_r45 : Array ℤ := #[51640, 90, -7, 22, -48, -50, 40, 13, -2, 40, 40, 47, 18, 9, -52, -17, 23, -35, -9, 52, 56, 0, -4, 10, 14, 23, -26, -37, -36, 22, 15]
def certU_C60_hi_lt_r46 : Array ℤ := #[23094, -73, 1, 57, 69, 5, -40, 44, -58, 2, 1, 18, -30, 41, -24, -16, 40, 16, 52, 4, 18, 24, 30, -38, 40, -13, -30, 6, -16, -22, 35]
def certU_C60_hi_lt_r47 : Array ℤ := #[14273, -29, 66, 58, -5, -47, -65, 44, -48, -3, -5, -37, -13, 48, -25, 7, 1, -25, 41, -49, 7, 54, -16, 10, -8, 13, 39, -31, -9, 14, -42]
def certU_C60_hi_lt_r48 : Array ℤ := #[-37367, 40, -80, 21, 8, 76, 25, 31, 32, 12, -36, -47, -23, -9, -50, 33, -59, 10, 11, -1, 56, 0, -4, 10, 8, -39, 10, -32, -6, -36, -26]
def certU_C60_hi_lt_r49 : Array ℤ := #[-83556, -60, 54, -45, -8, -76, -25, 16, 30, -37, 54, -15, 53, -9, -16, 33, 55, -21, 16, -4, -38, 23, 35, 10, -3, 35, 0, 38, 6, 36, 26]
def certU_C60_hi_lt_r50 : Array ℤ := #[-37367, 40, 49, -67, 64, -42, 25, -50, -32, -13, -36, 26, -23, 42, 30, -53, -16, 10, 10, 39, 4, -8, -56, 10, -26, -39, -2, -23, -25, -36, -6]
def certU_C60_hi_lt_r51 : Array ℤ := #[-60462, 57, -38, 62, -40, 26, 65, 58, -17, -38, 23, -2, 21, -42, 31, -5, 26, -6, 58, -28, -41, -39, -5, 10, -35, -15, -29, -20, -41, -14, -10]
def certU_C60_hi_lt_r52 : Array ℤ := #[-60462, 57, 62, 39, 40, -26, 65, -25, 14, 62, 23, 21, 21, 26, -45, -44, 1, -6, -53, 1, 7, 54, -16, 10, 25, -15, 35, 25, 41, -14, 10]
def certU_C60_hi_lt_r53 : Array ℤ := #[-37367, 40, -74, -39, -64, 42, 25, -19, -54, -16, -36, -29, -23, 34, 38, 23, 32, 10, -8, -56, -38, 23, 35, 10, 10, -39, 10, 32, 25, -36, 6]
def certU_C60_hi_lt_r54 : Array ℤ := #[-83556, -60, -68, -17, 8, 76, -25, -22, 42, 16, 54, -16, 53, -17, -7, -33, -55, -21, -16, 4, 4, -8, -56, 10, -27, 35, 17, -22, -6, 36, -26]
def certU_C60_hi_lt_r55 : Array ℤ := #[-37367, 40, 82, -16, -8, -76, 25, 4, 58, -7, -36, 31, -23, -51, -3, 46, 17, 10, -18, 45, 12, -30, 46, 10, 17, -39, -24, 18, 6, -36, 26]
def certU_C60_hi_lt_r56 : Array ℤ := #[46189, 84, -9, -38, 0, 0, 80, -27, -69, -4, -3, 12, -7, 42, 37, -49, 26, 31, 4, -27, -34, 15, -21, -38, -10, 51, 6, 5, 0, 45, 0]
def certU_C60_hi_lt_r57 : Array ℤ := #[8821, -35, -77, 38, -64, 42, -25, -6, 38, 39, -47, -18, -37, 0, -42, 36, -6, 41, -42, -7, 18, 24, 30, -38, 24, 41, 12, 17, 25, 36, 6]
def certU_C60_hi_lt_r58 : Array ℤ := #[8821, -35, 85, 0, 64, -42, -25, 34, 31, -35, -47, 6, -37, -42, 5, 13, -20, 41, 38, 34, 16, -39, -10, -38, -14, 41, -18, -22, -25, 36, -6]
def certU_C60_hi_lt_r59 : Array ℤ := #[103281, -92, 0, 0, 0, 0, -80, 0, 0, 0, 75, 0, 56, 0, 0, 0, 0, -69, 0, 0, 0, 0, 0, 57, 0, -52, 0, 0, 0, -45, 0]
def certU_C60_hi_lt : Array (Array ℤ) := #[
  certU_C60_hi_lt_r0, certU_C60_hi_lt_r1, certU_C60_hi_lt_r2, certU_C60_hi_lt_r3, certU_C60_hi_lt_r4, certU_C60_hi_lt_r5,
  certU_C60_hi_lt_r6, certU_C60_hi_lt_r7, certU_C60_hi_lt_r8, certU_C60_hi_lt_r9, certU_C60_hi_lt_r10, certU_C60_hi_lt_r11,
  certU_C60_hi_lt_r12, certU_C60_hi_lt_r13, certU_C60_hi_lt_r14, certU_C60_hi_lt_r15, certU_C60_hi_lt_r16, certU_C60_hi_lt_r17,
  certU_C60_hi_lt_r18, certU_C60_hi_lt_r19, certU_C60_hi_lt_r20, certU_C60_hi_lt_r21, certU_C60_hi_lt_r22, certU_C60_hi_lt_r23,
  certU_C60_hi_lt_r24, certU_C60_hi_lt_r25, certU_C60_hi_lt_r26, certU_C60_hi_lt_r27, certU_C60_hi_lt_r28, certU_C60_hi_lt_r29,
  certU_C60_hi_lt_r30, certU_C60_hi_lt_r31, certU_C60_hi_lt_r32, certU_C60_hi_lt_r33, certU_C60_hi_lt_r34, certU_C60_hi_lt_r35,
  certU_C60_hi_lt_r36, certU_C60_hi_lt_r37, certU_C60_hi_lt_r38, certU_C60_hi_lt_r39, certU_C60_hi_lt_r40, certU_C60_hi_lt_r41,
  certU_C60_hi_lt_r42, certU_C60_hi_lt_r43, certU_C60_hi_lt_r44, certU_C60_hi_lt_r45, certU_C60_hi_lt_r46, certU_C60_hi_lt_r47,
  certU_C60_hi_lt_r48, certU_C60_hi_lt_r49, certU_C60_hi_lt_r50, certU_C60_hi_lt_r51, certU_C60_hi_lt_r52, certU_C60_hi_lt_r53,
  certU_C60_hi_lt_r54, certU_C60_hi_lt_r55, certU_C60_hi_lt_r56, certU_C60_hi_lt_r57, certU_C60_hi_lt_r58, certU_C60_hi_lt_r59
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- pure kernel decide for 60-vertex integer matrix certificate
lemma check_C60_hi_lt :
    checkCertLt 60 31 nbrsC60 certU_C60_hi_lt 1000000 (618035) = true := by decide

def certU_C60_hi_gt_r0 : Array ℤ := #[26, 47, 0, 0, -69, 0, 0, 0, 0, 0, 63, 0, -82, 0, 0, 0, 0, 0, 0, -127, 146, 0, 0, 0, 0, 0, 0, 0, 0, -89612]
def certU_C60_hi_gt_r1 : Array ℤ := #[26, 44, 0, 18, -55, -22, 4, -17, 30, 32, 54, 6, -24, -37, -21, 66, 81, 0, 41, 0, 66, -35, -100, 109, 40, 40110, -50867, 37258, -48859, -7654]
def certU_C60_hi_gt_r2 : Array ℤ := #[26, 43, 17, -11, -48, -8, -13, 42, -20, -62, 7, 9, -80, 15, -14, 1, -46, 43, -123, -37, 91, -63, 52, -22, -38, -77357, 537, 15832, 13751, -40076]
def certU_C60_hi_gt_r3 : Array ℤ := #[26, 44, -17, -7, -55, 30, 9, -25, -10, 29, 54, -15, -24, 22, 34, -67, -36, -43, 83, -89, -11, 97, 48, -87, -2, 37247, 50331, -53090, 35108, -7654]
def certU_C60_hi_gt_r4 : Array ℤ := #[26, 38, -17, 22, -37, -24, 25, -45, 12, 9, 59, -19, 65, -17, -31, 35, 65, 8, 46, 137, -4, -71, -58, -31, -52, -26435, -105, 67261, 7444, 52460]
def certU_C60_hi_gt_r5 : Array ℤ := #[26, 35, 16, 27, -21, -27, -15, 6, 57, 50, -25, 30, -21, -40, -1, 68, 16, -8, -5, -11, -76, 36, -42, 140, 92, 51224, -31332, -44234, -37640, 32422]
def certU_C60_hi_gt_r6 : Array ℤ := #[26, 35, 31, -3, -21, -26, -40, 44, -10, -55, -25, 18, -21, 51, 35, 50, 63, 47, -63, 49, -24, 48, 131, -13, -68, -14569, 29223, -12665, 75845, 32422]
def certU_C60_hi_gt_r7 : Array ℤ := #[26, 35, 15, -28, -21, 8, 10, 53, -36, -58, -25, -2, -21, -28, -56, -48, -108, -4, -60, 40, -31, -110, -79, -9, 30, -33240, -28892, 22449, -67346, 32422]
def certU_C60_hi_gt_r8 : Array ℤ := #[26, 35, -19, -25, -21, 63, 13, -1, -12, 39, -25, -42, -21, 3, 36, -70, 58, -63, -8, -30, -93, 78, 10, -73, 95, 73943, 30464, 18618, 15390, 32422]
def certU_C60_hi_gt_r9 : Array ℤ := #[26, 38, -27, 7, -37, 6, 7, -56, -12, 14, 59, 15, 65, 32, 17, -34, -93, 21, 91, 68, -65, 19, 38, -14, -97, -50922, 642, -51429, 6308, 52460]
def certU_C60_hi_gt_r10 : Array ℤ := #[26, 23, -19, 36, 7, -40, 45, -31, 9, -30, -5, -55, 61, -22, -45, 22, 77, -13, -85, 70, -6, -55, 4, -127, 5, -5525, 50160, 55740, 47152, -12384]
def certU_C60_hi_gt_r11 : Array ℤ := #[26, 22, 14, 39, 14, -16, 7, 6, 65, 34, -51, 15, 6, -80, 1, -16, -132, -59, -63, 15, 3, 92, -29, 14, 54, -9044, -20937, -68405, 28693, -44806]
def certU_C60_hi_gt_r12 : Array ℤ := #[26, 31, 31, 17, -8, -23, -46, 25, 37, 24, -48, 33, -14, 54, 18, 57, 66, 51, 17, -26, -145, -21, 87, 17, -2, 593, 52440, 3809, -3097, 72497]
def certU_C60_hi_gt_r13 : Array ℤ := #[26, 23, 38, -15, 7, -29, -33, 34, -40, -62, -5, -8, 61, 11, 50, 20, 42, -47, 44, 112, 30, 131, -8, -8, -28, 67760, -34915, -27468, 36220, -12384]
def certU_C60_hi_gt_r14 : Array ℤ := #[26, 23, 28, -30, 7, -22, 8, 45, -45, -57, -5, 25, 61, -48, -15, -22, -56, -138, 86, 61, -13, -32, -26, 46, 6, 57407, 34047, 1851, -58470, -12384]
def certU_C60_hi_gt_r15 : Array ℤ := #[26, 31, -4, -35, -8, 49, 27, 35, -18, 14, -48, -39, -14, -11, -59, -55, -6, 91, -23, 16, -109, -15, -105, -33, 63, -593, -52440, -3809, 3097, 72497]
def certU_C60_hi_gt_r16 : Array ℤ := #[26, 22, -31, -28, 14, 66, -5, -13, 1, 28, -51, -24, 6, -7, 81, 11, 100, -112, -68, 43, 28, -4, 67, 46, 34, 9044, 20937, 68405, -28693, -44806]
def certU_C60_hi_gt_r17 : Array ℤ := #[26, 23, -41, 4, 7, 8, -17, -59, -28, -13, -5, 61, 61, 45, 24, -21, -123, 55, -38, 20, -49, -7, 48, 104, -42, -42284, -49829, -45956, -38653, -12384]
def certU_C60_hi_gt_r18 : Array ℤ := #[26, 10, -31, 34, 29, -40, 33, -23, -25, -41, -31, -36, 10, 60, -54, 13, 77, -54, -80, -123, -59, -45, -12, -18, -32, 73350, -21976, 14809, 18487, -40076]
def certU_C60_hi_gt_r19 : Array ℤ := #[26, 16, -5, 44, 24, -27, 47, -2, 34, -22, -37, -46, 20, -77, 14, -13, -65, 34, -52, 56, 58, 60, 74, -77, 88, -50330, 53082, -47620, 3211, -20038]
def certU_C60_hi_gt_r20 : Array ℤ := #[26, 10, 28, 37, 29, 16, -16, 11, 57, 34, -31, 43, 10, -8, -12, -80, -83, -85, -6, -30, 21, -4, -61, -49, -126, -6484, -34689, 49577, 52162, -40076]
def certU_C60_hi_gt_r21 : Array ℤ := #[26, 16, 38, 23, 24, 0, -51, 7, 38, 49, -37, 12, 20, 74, -6, -29, -13, 12, 85, -64, -46, -105, -2, -109, -26, -36288, 34519, 59253, -40118, -20038]
def certU_C60_hi_gt_r22 : Array ℤ := #[26, 5, 46, -8, 31, -20, -44, -11, -37, -1, 21, -59, 55, 14, 59, 3, 35, 45, 20, 1, 68, 116, -114, -41, 35, -959, -84849, -6163, 5010, -27691]
def certU_C60_hi_gt_r23 : Array ℤ := #[26, 5, 24, -40, 31, -30, 42, 18, -28, 16, 21, 57, 55, -58, -18, -5, 10, -87, 103, -91, -13, -53, 61, 63, 3, 959, 84849, 6163, -5010, -27691]
def certU_C60_hi_gt_r24 : Array ℤ := #[26, 16, -7, -44, 24, 42, 40, 28, 7, 44, -37, -26, 20, 9, -72, 34, 44, 159, 45, 6, 15, 17, -36, 50, -62, -41069, -33982, -43421, 53869, -20038]
def certU_C60_hi_gt_r25 : Array ℤ := #[26, 10, -24, -39, 29, 54, 8, 11, 28, 21, -31, -50, 10, 6, 13, 80, 61, -38, -28, 19, 64, 8, -30, 47, -154, -41325, 35021, -39793, -43663, -40076]
def certU_C60_hi_gt_r26 : Array ℤ := #[26, 16, -43, -12, 24, 35, -34, -39, -15, -9, -37, 50, 20, -20, 77, 8, -19, -11, -31, 54, 56, -90, 87, 73, 94, -27028, -52545, 63452, 10540, -20038]
def certU_C60_hi_gt_r27 : Array ℤ := #[26, 10, -43, 17, 29, -22, -12, -41, -39, -29, -31, 46, 10, 58, -57, -7, -10, 45, -97, -102, -41, 64, -77, 45, -40, 51817, 21107, -40425, -40737, -40076]
def certU_C60_hi_gt_r28 : Array ℤ := #[26, -5, -24, 40, 31, -30, 42, 18, -28, -16, -21, -57, -55, 58, 18, 5, 10, -87, 103, -91, -13, -53, 61, 63, 3, -959, -84849, -6163, 5010, 27691]
def certU_C60_hi_gt_r29 : Array ℤ := #[26, -2, -8, 46, 34, -7, 56, 19, 6, -45, -11, -42, -35, -18, 67, -27, -11, 105, 96, -29, 60, 24, 99, 35, 30, -16536, 3583, -16766, -73860, 44806]
def certU_C60_hi_gt_r30 : Array ℤ := #[26, -10, 24, 39, 29, 54, 8, 11, 28, -21, 31, 50, -10, -6, -13, -80, 61, -38, -28, 19, 64, 8, -30, 47, -154, 41325, -35021, 39793, 43663, 40076]
def certU_C60_hi_gt_r31 : Array ℤ := #[26, 2, 46, 10, 34, 7, -56, -19, -6, 31, 11, -53, 35, 69, -15, -22, 4, 46, 74, -8, 78, -79, -28, -78, 102, -16536, 3583, -16766, -73860, -44806]
def certU_C60_hi_gt_r32 : Array ℤ := #[26, -10, 43, -17, 29, -22, -12, -41, -39, 29, 31, -46, -10, -58, 57, 7, -10, 45, -97, -102, -41, 64, -77, 45, -40, -51817, -21107, 40425, 40737, 40076]
def certU_C60_hi_gt_r33 : Array ℤ := #[26, -10, 31, -34, 29, -40, 33, -23, -25, 41, 31, 36, -10, -60, 54, -13, 77, -54, -80, -123, -59, -45, -12, -18, -32, -73350, 21976, -14809, -18487, 40076]
def certU_C60_hi_gt_r34 : Array ℤ := #[26, 2, 8, -46, 34, -7, 56, 19, 6, 45, 11, 42, 35, 18, -67, 27, -11, 105, 96, -29, 60, 24, 99, 35, 30, 16536, -3583, 16766, 73860, -44806]
def certU_C60_hi_gt_r35 : Array ℤ := #[26, -10, -28, -37, 29, 16, -16, 11, 57, -34, 31, -43, -10, 8, 12, 80, -83, -85, -6, -30, 21, -4, -61, -49, -126, 6484, 34689, -49577, -52162, 40076]
def certU_C60_hi_gt_r36 : Array ℤ := #[26, -2, -46, -10, 34, 7, -56, -19, -6, -31, -11, 53, -35, -69, 15, 22, 4, 46, 74, -8, 78, -79, -28, -78, 102, 16536, -3583, 16766, 73860, 44806]
def certU_C60_hi_gt_r37 : Array ℤ := #[26, -5, -46, 8, 31, -20, -44, -11, -37, 1, -21, 59, -55, -14, -59, -3, 35, 45, 20, 1, 68, 116, -114, -41, 35, 959, 84849, 6163, -5010, 27691]
def certU_C60_hi_gt_r38 : Array ℤ := #[26, -23, -28, 30, 7, -22, 8, 45, -45, 57, 5, -25, -61, 48, 15, 22, -56, -138, 86, 61, -13, -32, -26, 46, 6, -57407, -34047, -1851, 58470, 12384]
def certU_C60_hi_gt_r39 : Array ℤ := #[26, -16, 7, 44, 24, 42, 40, 28, 7, -44, 37, 26, -20, -9, 72, -34, 44, 159, 45, 6, 15, 17, -36, 50, -62, 41069, 33982, 43421, -53869, 20038]
def certU_C60_hi_gt_r40 : Array ℤ := #[26, -22, 31, 28, 14, 66, -5, -13, 1, -28, 51, 24, -6, 7, -81, -11, 100, -112, -68, 43, 28, -4, 67, 46, 34, -9044, -20937, -68405, 28693, 44806]
def certU_C60_hi_gt_r41 : Array ℤ := #[26, -16, 43, 12, 24, 35, -34, -39, -15, 9, 37, -50, -20, 20, -77, -8, -19, -11, -31, 54, 56, -90, 87, 73, 94, 27028, 52545, -63452, -10540, 20038]
def certU_C60_hi_gt_r42 : Array ℤ := #[26, -23, 41, -4, 7, 8, -17, -59, -28, 13, 5, -61, -61, -45, -24, 21, -123, 55, -38, 20, -49, -7, 48, 104, -42, 42284, 49829, 45956, 38653, 12384]
def certU_C60_hi_gt_r43 : Array ℤ := #[26, -23, 19, -36, 7, -40, 45, -31, 9, 30, 5, 55, -61, 22, 45, -22, 77, -13, -85, 70, -6, -55, 4, -127, 5, 5525, -50160, -55740, -47152, 12384]
def certU_C60_hi_gt_r44 : Array ℤ := #[26, -16, 5, -44, 24, -27, 47, -2, 34, 22, 37, 46, -20, 77, -14, 13, -65, 34, -52, 56, 58, 60, 74, -77, 88, 50330, -53082, 47620, -3211, 20038]
def certU_C60_hi_gt_r45 : Array ℤ := #[26, -22, -14, -39, 14, -16, 7, 6, 65, -34, 51, -15, -6, 80, -1, 16, -132, -59, -63, 15, 3, 92, -29, 14, 54, 9044, 20937, 68405, -28693, 44806]
def certU_C60_hi_gt_r46 : Array ℤ := #[26, -16, -38, -23, 24, 0, -51, 7, 38, -49, 37, -12, -20, -74, 6, 29, -13, 12, 85, -64, -46, -105, -2, -109, -26, 36288, -34519, -59253, 40118, 20038]
def certU_C60_hi_gt_r47 : Array ℤ := #[26, -23, -38, 15, 7, -29, -33, 34, -40, 62, 5, 8, -61, -11, -50, -20, 42, -47, 44, 112, 30, 131, -8, -8, -28, -67760, 34915, 27468, -36220, 12384]
def certU_C60_hi_gt_r48 : Array ℤ := #[26, -35, -15, 28, -21, 8, 10, 53, -36, 58, 25, 2, 21, 28, 56, 48, -108, -4, -60, 40, -31, -110, -79, -9, 30, 33240, 28892, -22449, 67346, -32422]
def certU_C60_hi_gt_r49 : Array ℤ := #[26, -31, 4, 35, -8, 49, 27, 35, -18, -14, 48, 39, 14, 11, 59, 55, -6, 91, -23, 16, -109, -15, -105, -33, 63, 593, 52440, 3809, -3097, -72497]
def certU_C60_hi_gt_r50 : Array ℤ := #[26, -35, 19, 25, -21, 63, 13, -1, -12, -39, 25, 42, 21, -3, -36, 70, 58, -63, -8, -30, -93, 78, 10, -73, 95, -73943, -30464, -18618, -15390, -32422]
def certU_C60_hi_gt_r51 : Array ℤ := #[26, -38, 27, -7, -37, 6, 7, -56, -12, -14, -59, -15, -65, -32, -17, 34, -93, 21, 91, 68, -65, 19, 38, -14, -97, 50922, -642, 51429, -6308, -52460]
def certU_C60_hi_gt_r52 : Array ℤ := #[26, -38, 17, -22, -37, -24, 25, -45, 12, -9, -59, 19, -65, 17, 31, -35, 65, 8, 46, 137, -4, -71, -58, -31, -52, 26435, 105, -67261, -7444, -52460]
def certU_C60_hi_gt_r53 : Array ℤ := #[26, -35, -16, -27, -21, -27, -15, 6, 57, -50, 25, -30, 21, 40, 1, -68, 16, -8, -5, -11, -76, 36, -42, 140, 92, -51224, 31332, 44234, 37640, -32422]
def certU_C60_hi_gt_r54 : Array ℤ := #[26, -31, -31, -17, -8, -23, -46, 25, 37, -24, 48, -33, 14, -54, -18, -57, 66, 51, 17, -26, -145, -21, 87, 17, -2, -593, -52440, -3809, 3097, -72497]
def certU_C60_hi_gt_r55 : Array ℤ := #[26, -35, -31, 3, -21, -26, -40, 44, -10, 55, 25, -18, 21, -51, -35, -50, 63, 47, -63, 49, -24, 48, 131, -13, -68, 14569, -29223, 12665, -75845, -32422]
def certU_C60_hi_gt_r56 : Array ℤ := #[26, -43, -17, 11, -48, -8, -13, 42, -20, 62, -7, -9, 80, -15, 14, -1, -46, 43, -123, -37, 91, -63, 52, -22, -38, 77357, -537, -15832, -13751, 40076]
def certU_C60_hi_gt_r57 : Array ℤ := #[26, -44, 17, 7, -55, 30, 9, -25, -10, -29, -54, 15, 24, -22, -34, 67, -36, -43, 83, -89, -11, 97, 48, -87, -2, -37247, -50331, 53090, -35108, 7654]
def certU_C60_hi_gt_r58 : Array ℤ := #[26, -44, 0, -18, -55, -22, 4, -17, 30, -32, -54, -6, 24, 37, 21, -66, 81, 0, 41, 0, 66, -35, -100, 109, 40, -40110, 50867, -37258, 48859, 7654]
def certU_C60_hi_gt_r59 : Array ℤ := #[26, -47, 0, 0, -69, 0, 0, 0, 0, 0, -63, 0, 82, 0, 0, 0, 0, 0, 0, -127, 146, 0, 0, 0, 0, 0, 0, 0, 0, 89612]
def certU_C60_hi_gt : Array (Array ℤ) := #[
  certU_C60_hi_gt_r0, certU_C60_hi_gt_r1, certU_C60_hi_gt_r2, certU_C60_hi_gt_r3, certU_C60_hi_gt_r4, certU_C60_hi_gt_r5,
  certU_C60_hi_gt_r6, certU_C60_hi_gt_r7, certU_C60_hi_gt_r8, certU_C60_hi_gt_r9, certU_C60_hi_gt_r10, certU_C60_hi_gt_r11,
  certU_C60_hi_gt_r12, certU_C60_hi_gt_r13, certU_C60_hi_gt_r14, certU_C60_hi_gt_r15, certU_C60_hi_gt_r16, certU_C60_hi_gt_r17,
  certU_C60_hi_gt_r18, certU_C60_hi_gt_r19, certU_C60_hi_gt_r20, certU_C60_hi_gt_r21, certU_C60_hi_gt_r22, certU_C60_hi_gt_r23,
  certU_C60_hi_gt_r24, certU_C60_hi_gt_r25, certU_C60_hi_gt_r26, certU_C60_hi_gt_r27, certU_C60_hi_gt_r28, certU_C60_hi_gt_r29,
  certU_C60_hi_gt_r30, certU_C60_hi_gt_r31, certU_C60_hi_gt_r32, certU_C60_hi_gt_r33, certU_C60_hi_gt_r34, certU_C60_hi_gt_r35,
  certU_C60_hi_gt_r36, certU_C60_hi_gt_r37, certU_C60_hi_gt_r38, certU_C60_hi_gt_r39, certU_C60_hi_gt_r40, certU_C60_hi_gt_r41,
  certU_C60_hi_gt_r42, certU_C60_hi_gt_r43, certU_C60_hi_gt_r44, certU_C60_hi_gt_r45, certU_C60_hi_gt_r46, certU_C60_hi_gt_r47,
  certU_C60_hi_gt_r48, certU_C60_hi_gt_r49, certU_C60_hi_gt_r50, certU_C60_hi_gt_r51, certU_C60_hi_gt_r52, certU_C60_hi_gt_r53,
  certU_C60_hi_gt_r54, certU_C60_hi_gt_r55, certU_C60_hi_gt_r56, certU_C60_hi_gt_r57, certU_C60_hi_gt_r58, certU_C60_hi_gt_r59
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- pure kernel decide for 60-vertex integer matrix certificate
lemma check_C60_hi_gt :
    checkCertGt 60 30 nbrsC60 certU_C60_hi_gt 1000000 (618033) = true := by decide

def certU_C60_lo_gt_r0 : Array ℤ := #[26, 47, 0, 0, -65, 0, 0, 0, 0, 0, 57, 0, -70, 0, 0, 0, 0, 0, 0, -84, 97, 0, 0, 0, 0, 0, 0, 0, 0, -118, 2091]
def certU_C60_lo_gt_r1 : Array ℤ := #[26, 43, 0, 18, -52, -21, 4, -16, 29, 29, 48, 5, -21, -31, -18, 56, 54, 0, 27, 0, 44, -23, -67, 73, 27, 53, -67, 49, -64, -10, 801]
def certU_C60_lo_gt_r2 : Array ℤ := #[26, 42, 16, -11, -46, -7, -12, 40, -19, -56, 7, 8, -68, 12, -12, 1, -30, 28, -82, -25, 61, -42, 35, -15, -25, -101, 1, 21, 18, -53, -1891]
def certU_C60_lo_gt_r3 : Array ℤ := #[26, 43, -16, -6, -52, 28, 9, -24, -10, 26, 48, -13, -21, 19, 29, -57, -24, -29, 55, -59, -7, 65, 32, -58, -1, 49, 66, -70, 46, -10, 801]
def certU_C60_lo_gt_r4 : Array ℤ := #[26, 38, -17, 22, -35, -23, 23, -43, 12, 8, 53, -17, 56, -15, -27, 30, 43, 5, 31, 91, -3, -47, -39, -20, -35, -35, 0, 88, 10, 69, -1288]
def certU_C60_lo_gt_r5 : Array ℤ := #[26, 35, 16, 26, -20, -25, -15, 6, 55, 45, -22, 27, -18, -34, -1, 58, 11, -5, -4, -7, -50, 24, -28, 93, 61, 67, -41, -58, -49, 43, -915]
def certU_C60_lo_gt_r6 : Array ℤ := #[26, 35, 31, -3, -20, -25, -38, 42, -9, -49, -22, 17, -18, 44, 30, 42, 42, 31, -42, 33, -16, 32, 87, -9, -45, -19, 38, -17, 99, 43, -915]
def certU_C60_lo_gt_r7 : Array ℤ := #[26, 35, 15, -27, -20, 8, 9, 50, -34, -52, -22, -2, -18, -24, -48, -41, -72, -3, -40, 27, -21, -73, -53, -6, 20, -44, -38, 29, -88, 43, -915]
def certU_C60_lo_gt_r8 : Array ℤ := #[26, 35, -18, -25, -20, 60, 13, -1, -11, 35, -22, -38, -18, 2, 31, -60, 38, -42, -5, -20, -62, 52, 7, -49, 63, 97, 40, 24, 20, 43, -915]
def certU_C60_lo_gt_r9 : Array ℤ := #[26, 38, -27, 7, -35, 6, 7, -54, -11, 13, 53, 14, 56, 27, 15, -29, -62, 14, 60, 45, -43, 13, 25, -9, -64, -67, 1, -67, 8, 69, -1288]
def certU_C60_lo_gt_r10 : Array ℤ := #[26, 23, -19, 36, 7, -38, 43, -29, 9, -27, -4, -50, 52, -19, -39, 19, 51, -8, -57, 47, -4, -37, 3, -84, 3, -7, 66, 73, 62, -16, 665]
def certU_C60_lo_gt_r11 : Array ℤ := #[26, 22, 14, 39, 13, -16, 7, 6, 62, 30, -46, 13, 5, -69, 1, -14, -87, -39, -42, 10, 2, 61, -19, 9, 36, -12, -27, -90, 38, -59, -2027]
def certU_C60_lo_gt_r12 : Array ℤ := #[26, 31, 31, 17, -8, -22, -44, 24, 36, 22, -43, 30, -12, 47, 15, 49, 44, 34, 11, -17, -97, -14, 58, 11, -1, 1, 69, 5, -4, 95, 1353]
def certU_C60_lo_gt_r13 : Array ℤ := #[26, 23, 38, -15, 7, -28, -31, 32, -38, -56, -4, -8, 52, 9, 43, 17, 28, -31, 29, 74, 20, 87, -5, -5, -19, 89, -46, -36, 47, -16, 665]
def certU_C60_lo_gt_r14 : Array ℤ := #[26, 23, 28, -30, 7, -21, 8, 43, -43, -52, -4, 23, 52, -41, -13, -19, -37, -92, 57, 41, -9, -21, -17, 31, 4, 75, 45, 2, -77, -16, 665]
def certU_C60_lo_gt_r15 : Array ℤ := #[26, 31, -4, -35, -8, 47, 26, 33, -17, 13, -43, -35, -12, -9, -50, -47, -4, 61, -15, 11, -73, -10, -70, -22, 42, -1, -69, -5, 4, 95, 1353]
def certU_C60_lo_gt_r16 : Array ℤ := #[26, 22, -31, -27, 13, 63, -5, -12, 1, 25, -46, -21, 5, -6, 69, 10, 66, -74, -45, 28, 18, -2, 45, 31, 22, 12, 27, 90, -38, -59, -2027]
def certU_C60_lo_gt_r17 : Array ℤ := #[26, 23, -40, 4, 7, 8, -16, -56, -27, -12, -4, 55, 52, 38, 21, -18, -82, 37, -25, 13, -33, -5, 32, 69, -28, -55, -65, -60, -51, -16, 665]
def certU_C60_lo_gt_r18 : Array ℤ := #[26, 10, -31, 33, 28, -38, 31, -22, -24, -37, -28, -33, 9, 51, -46, 11, 51, -36, -53, -82, -39, -30, -8, -12, -21, 96, -29, 19, 24, -53, -446]
def certU_C60_lo_gt_r19 : Array ℤ := #[26, 16, -5, 44, 23, -26, 45, -2, 33, -20, -33, -41, 17, -66, 12, -12, -43, 22, -34, 37, 39, 40, 49, -51, 59, -66, 70, -62, 4, -26, 1642]
def certU_C60_lo_gt_r20 : Array ℤ := #[26, 10, 27, 36, 28, 16, -15, 10, 54, 31, -28, 38, 9, -7, -10, -69, -55, -56, -4, -20, 14, -3, -40, -33, -84, -9, -45, 65, 68, -53, -446]
def certU_C60_lo_gt_r21 : Array ℤ := #[26, 16, 38, 23, 23, 0, -49, 7, 37, 44, -33, 11, 17, 63, -5, -25, -8, 8, 57, -42, -30, -70, -1, -73, -17, -48, 45, 78, -53, -26, 1642]
def certU_C60_lo_gt_r22 : Array ℤ := #[26, 5, 46, -8, 29, -19, -42, -11, -35, -1, 19, -53, 47, 12, 50, 2, 24, 30, 14, 1, 45, 77, -75, -27, 23, -1, -111, -8, 7, -36, 157]
def certU_C60_lo_gt_r23 : Array ℤ := #[26, 5, 24, -39, 29, -29, 40, 17, -27, 14, 19, 52, 47, -49, -16, -4, 7, -58, 69, -61, -8, -35, 41, 42, 2, 1, 111, 8, -7, -36, 157]
def certU_C60_lo_gt_r24 : Array ℤ := #[26, 16, -7, -43, 23, 40, 38, 27, 6, 39, -33, -23, 17, 7, -61, 29, 29, 106, 30, 4, 10, 11, -24, 33, -41, -54, -45, -57, 71, -26, 1642]
def certU_C60_lo_gt_r25 : Array ℤ := #[26, 10, -24, -39, 28, 51, 8, 11, 27, 19, -28, -45, 9, 5, 11, 68, 41, -25, -19, 13, 42, 6, -20, 31, -103, -54, 46, -52, -57, -53, -446]
def certU_C60_lo_gt_r26 : Array ℤ := #[26, 16, -42, -12, 23, 33, -32, -38, -14, -8, -33, 45, 17, -17, 66, 7, -13, -7, -21, 36, 37, -60, 58, 48, 62, -35, -69, 83, 14, -26, 1642]
def certU_C60_lo_gt_r27 : Array ℤ := #[26, 10, -42, 16, 28, -21, -11, -39, -38, -26, -28, 42, 9, 50, -48, -6, -7, 30, -65, -68, -27, 43, -51, 30, -26, 68, 28, -53, -53, -53, -446]
def certU_C60_lo_gt_r28 : Array ℤ := #[26, -5, -24, 39, 29, -29, 40, 17, -27, -14, -19, -52, -47, 49, 16, 4, 7, -58, 69, -61, -8, -35, 41, 42, 2, -1, -111, -8, 7, 36, -157]
def certU_C60_lo_gt_r29 : Array ℤ := #[26, -2, -8, 46, 33, -6, 53, 18, 5, -41, -10, -38, -30, -15, 57, -23, -7, 70, 64, -19, 40, 16, 66, 24, 20, -22, 5, -22, -97, 59, 1134]
def certU_C60_lo_gt_r30 : Array ℤ := #[26, -10, 24, 39, 28, 51, 8, 11, 27, -19, 28, 45, -9, -5, -11, -68, 41, -25, -19, 13, 42, 6, -20, 31, -103, 54, -46, 52, 57, 53, 446]
def certU_C60_lo_gt_r31 : Array ℤ := #[26, 2, 45, 10, 33, 6, -53, -18, -5, 28, 10, -48, 30, 59, -13, -19, 2, 30, 49, -5, 52, -53, -19, -52, 68, -22, 5, -22, -97, -59, -1134]
def certU_C60_lo_gt_r32 : Array ℤ := #[26, -10, 42, -16, 28, -21, -11, -39, -38, 26, 28, -42, -9, -50, 48, 6, -7, 30, -65, -68, -27, 43, -51, 30, -26, -68, -28, 53, 53, 53, 446]
def certU_C60_lo_gt_r33 : Array ℤ := #[26, -10, 31, -33, 28, -38, 31, -22, -24, 37, 28, 33, -9, -51, 46, -11, 51, -36, -53, -82, -39, -30, -8, -12, -21, -96, 29, -19, -24, 53, 446]
def certU_C60_lo_gt_r34 : Array ℤ := #[26, 2, 8, -46, 33, -6, 53, 18, 5, 41, 10, 38, 30, 15, -57, 23, -7, 70, 64, -19, 40, 16, 66, 24, 20, 22, -5, 22, 97, -59, -1134]
def certU_C60_lo_gt_r35 : Array ℤ := #[26, -10, -27, -36, 28, 16, -15, 10, 54, -31, 28, -38, -9, 7, 10, 69, -55, -56, -4, -20, 14, -3, -40, -33, -84, 9, 45, -65, -68, 53, 446]
def certU_C60_lo_gt_r36 : Array ℤ := #[26, -2, -45, -10, 33, 6, -53, -18, -5, -28, -10, 48, -30, -59, 13, 19, 2, 30, 49, -5, 52, -53, -19, -52, 68, 22, -5, 22, 97, 59, 1134]
def certU_C60_lo_gt_r37 : Array ℤ := #[26, -5, -46, 8, 29, -19, -42, -11, -35, 1, -19, 53, -47, -12, -50, -2, 24, 30, 14, 1, 45, 77, -75, -27, 23, 1, 111, 8, -7, 36, -157]
def certU_C60_lo_gt_r38 : Array ℤ := #[26, -23, -28, 30, 7, -21, 8, 43, -43, 52, 4, -23, -52, 41, 13, 19, -37, -92, 57, 41, -9, -21, -17, 31, 4, -75, -45, -2, 77, 16, -665]
def certU_C60_lo_gt_r39 : Array ℤ := #[26, -16, 7, 43, 23, 40, 38, 27, 6, -39, 33, 23, -17, -7, 61, -29, 29, 106, 30, 4, 10, 11, -24, 33, -41, 54, 45, 57, -71, 26, -1642]
def certU_C60_lo_gt_r40 : Array ℤ := #[26, -22, 31, 27, 13, 63, -5, -12, 1, -25, 46, 21, -5, 6, -69, -10, 66, -74, -45, 28, 18, -2, 45, 31, 22, -12, -27, -90, 38, 59, 2027]
def certU_C60_lo_gt_r41 : Array ℤ := #[26, -16, 42, 12, 23, 33, -32, -38, -14, 8, 33, -45, -17, 17, -66, -7, -13, -7, -21, 36, 37, -60, 58, 48, 62, 35, 69, -83, -14, 26, -1642]
def certU_C60_lo_gt_r42 : Array ℤ := #[26, -23, 40, -4, 7, 8, -16, -56, -27, 12, 4, -55, -52, -38, -21, 18, -82, 37, -25, 13, -33, -5, 32, 69, -28, 55, 65, 60, 51, 16, -665]
def certU_C60_lo_gt_r43 : Array ℤ := #[26, -23, 19, -36, 7, -38, 43, -29, 9, 27, 4, 50, -52, 19, 39, -19, 51, -8, -57, 47, -4, -37, 3, -84, 3, 7, -66, -73, -62, 16, -665]
def certU_C60_lo_gt_r44 : Array ℤ := #[26, -16, 5, -44, 23, -26, 45, -2, 33, 20, 33, 41, -17, 66, -12, 12, -43, 22, -34, 37, 39, 40, 49, -51, 59, 66, -70, 62, -4, 26, -1642]
def certU_C60_lo_gt_r45 : Array ℤ := #[26, -22, -14, -39, 13, -16, 7, 6, 62, -30, 46, -13, -5, 69, -1, 14, -87, -39, -42, 10, 2, 61, -19, 9, 36, 12, 27, 90, -38, 59, 2027]
def certU_C60_lo_gt_r46 : Array ℤ := #[26, -16, -38, -23, 23, 0, -49, 7, 37, -44, 33, -11, -17, -63, 5, 25, -8, 8, 57, -42, -30, -70, -1, -73, -17, 48, -45, -78, 53, 26, -1642]
def certU_C60_lo_gt_r47 : Array ℤ := #[26, -23, -38, 15, 7, -28, -31, 32, -38, 56, 4, 8, -52, -9, -43, -17, 28, -31, 29, 74, 20, 87, -5, -5, -19, -89, 46, 36, -47, 16, -665]
def certU_C60_lo_gt_r48 : Array ℤ := #[26, -35, -15, 27, -20, 8, 9, 50, -34, 52, 22, 2, 18, 24, 48, 41, -72, -3, -40, 27, -21, -73, -53, -6, 20, 44, 38, -29, 88, -43, 915]
def certU_C60_lo_gt_r49 : Array ℤ := #[26, -31, 4, 35, -8, 47, 26, 33, -17, -13, 43, 35, 12, 9, 50, 47, -4, 61, -15, 11, -73, -10, -70, -22, 42, 1, 69, 5, -4, -95, -1353]
def certU_C60_lo_gt_r50 : Array ℤ := #[26, -35, 18, 25, -20, 60, 13, -1, -11, -35, 22, 38, 18, -2, -31, 60, 38, -42, -5, -20, -62, 52, 7, -49, 63, -97, -40, -24, -20, -43, 915]
def certU_C60_lo_gt_r51 : Array ℤ := #[26, -38, 27, -7, -35, 6, 7, -54, -11, -13, -53, -14, -56, -27, -15, 29, -62, 14, 60, 45, -43, 13, 25, -9, -64, 67, -1, 67, -8, -69, 1288]
def certU_C60_lo_gt_r52 : Array ℤ := #[26, -38, 17, -22, -35, -23, 23, -43, 12, -8, -53, 17, -56, 15, 27, -30, 43, 5, 31, 91, -3, -47, -39, -20, -35, 35, 0, -88, -10, -69, 1288]
def certU_C60_lo_gt_r53 : Array ℤ := #[26, -35, -16, -26, -20, -25, -15, 6, 55, -45, 22, -27, 18, 34, 1, -58, 11, -5, -4, -7, -50, 24, -28, 93, 61, -67, 41, 58, 49, -43, 915]
def certU_C60_lo_gt_r54 : Array ℤ := #[26, -31, -31, -17, -8, -22, -44, 24, 36, -22, 43, -30, 12, -47, -15, -49, 44, 34, 11, -17, -97, -14, 58, 11, -1, -1, -69, -5, 4, -95, -1353]
def certU_C60_lo_gt_r55 : Array ℤ := #[26, -35, -31, 3, -20, -25, -38, 42, -9, 49, 22, -17, 18, -44, -30, -42, 42, 31, -42, 33, -16, 32, 87, -9, -45, 19, -38, 17, -99, -43, 915]
def certU_C60_lo_gt_r56 : Array ℤ := #[26, -42, -16, 11, -46, -7, -12, 40, -19, 56, -7, -8, 68, -12, 12, -1, -30, 28, -82, -25, 61, -42, 35, -15, -25, 101, -1, -21, -18, 53, 1891]
def certU_C60_lo_gt_r57 : Array ℤ := #[26, -43, 16, 6, -52, 28, 9, -24, -10, -26, -48, 13, 21, -19, -29, 57, -24, -29, 55, -59, -7, 65, 32, -58, -1, -49, -66, 70, -46, 10, -801]
def certU_C60_lo_gt_r58 : Array ℤ := #[26, -43, 0, -18, -52, -21, 4, -16, 29, -29, -48, -5, 21, 31, 18, -56, 54, 0, 27, 0, 44, -23, -67, 73, 27, -53, 67, -49, 64, 10, -801]
def certU_C60_lo_gt_r59 : Array ℤ := #[26, -47, 0, 0, -65, 0, 0, 0, 0, 0, -57, 0, 70, 0, 0, 0, 0, 0, 0, -84, 97, 0, 0, 0, 0, 0, 0, 0, 0, 118, -2091]
def certU_C60_lo_gt : Array (Array ℤ) := #[
  certU_C60_lo_gt_r0, certU_C60_lo_gt_r1, certU_C60_lo_gt_r2, certU_C60_lo_gt_r3, certU_C60_lo_gt_r4, certU_C60_lo_gt_r5,
  certU_C60_lo_gt_r6, certU_C60_lo_gt_r7, certU_C60_lo_gt_r8, certU_C60_lo_gt_r9, certU_C60_lo_gt_r10, certU_C60_lo_gt_r11,
  certU_C60_lo_gt_r12, certU_C60_lo_gt_r13, certU_C60_lo_gt_r14, certU_C60_lo_gt_r15, certU_C60_lo_gt_r16, certU_C60_lo_gt_r17,
  certU_C60_lo_gt_r18, certU_C60_lo_gt_r19, certU_C60_lo_gt_r20, certU_C60_lo_gt_r21, certU_C60_lo_gt_r22, certU_C60_lo_gt_r23,
  certU_C60_lo_gt_r24, certU_C60_lo_gt_r25, certU_C60_lo_gt_r26, certU_C60_lo_gt_r27, certU_C60_lo_gt_r28, certU_C60_lo_gt_r29,
  certU_C60_lo_gt_r30, certU_C60_lo_gt_r31, certU_C60_lo_gt_r32, certU_C60_lo_gt_r33, certU_C60_lo_gt_r34, certU_C60_lo_gt_r35,
  certU_C60_lo_gt_r36, certU_C60_lo_gt_r37, certU_C60_lo_gt_r38, certU_C60_lo_gt_r39, certU_C60_lo_gt_r40, certU_C60_lo_gt_r41,
  certU_C60_lo_gt_r42, certU_C60_lo_gt_r43, certU_C60_lo_gt_r44, certU_C60_lo_gt_r45, certU_C60_lo_gt_r46, certU_C60_lo_gt_r47,
  certU_C60_lo_gt_r48, certU_C60_lo_gt_r49, certU_C60_lo_gt_r50, certU_C60_lo_gt_r51, certU_C60_lo_gt_r52, certU_C60_lo_gt_r53,
  certU_C60_lo_gt_r54, certU_C60_lo_gt_r55, certU_C60_lo_gt_r56, certU_C60_lo_gt_r57, certU_C60_lo_gt_r58, certU_C60_lo_gt_r59
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- pure kernel decide for 60-vertex integer matrix certificate
lemma check_C60_lo_gt :
    checkCertGt 60 31 nbrsC60 certU_C60_lo_gt 1000 (-140) = true := by decide

def phiWitnessC60 : Array ℤ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma phiWitnessC60_check :
    checkPhiRoot 60 nbrsC60 phiWitnessC60 = true := by decide


/-! ## Graph-Level Certified Spectral Bounds -/

/-- Certified bounds for `K4`: `999/1000 < R(K4) < 1001/1000`. -/
theorem k4_hlIndex_bounds :
    (999 / 1000 : ℝ) < hlIndex (by decide : 0 < 4) graphK4 ∧
      hlIndex (by decide : 0 < 4) graphK4 < (1001 / 1000 : ℝ) := by
  have h1 := certLt_sound (by decide : 0 < 3) (by decide : 3 ≤ 4)
    nbrsK4 valid_K4 certU_K4_hi_lt 1000 (-999) (by norm_num) check_K4_hi_lt
  have h2 := certGt_sound (by decide : 0 < 3) (by decide : 3 ≤ 4)
    nbrsK4 valid_K4 certU_K4_lo_gt 1000 (-1001) (by norm_num) check_K4_lo_gt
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
  have h1 := certLt_sound (by decide : 0 < 6) (by decide : 6 ≤ 10)
    nbrsPetersen valid_Petersen certU_Petersen_hi_lt 1000 (1001) (by norm_num)
    check_Petersen_hi_lt
  have h2 := certGt_sound (by decide : 0 < 6) (by decide : 6 ≤ 10)
    nbrsPetersen valid_Petersen certU_Petersen_lo_gt 1000 (999) (by norm_num)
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

/-- Certified bound for `C20` (dodecahedron fullerene): `R(C20) < 1/100000`. -/
theorem c20_hlIndex_lt :
    hlIndex (by decide : 0 < 20) graphC20 < (1 / 100000 : ℝ) := by
  have h1 := certLt_sound (by decide : 0 < 11) (by decide : 11 ≤ 20)
    nbrsC20 valid_C20 certU_C20_hi_lt 100000 (1) (by norm_num) check_C20_hi_lt
  have h2 := certGt_sound (by decide : 0 < 11) (by decide : 11 ≤ 20)
    nbrsC20 valid_C20 certU_C20_lo_gt 100000 (-1) (by norm_num) check_C20_lo_gt
  have hhp : hPlus (by decide : 0 < 20) graphC20 < (1 / 100000 : ℝ) := by
    have : ((1 : ℤ) : ℝ) / ((100000 : ℤ) : ℝ) =
        (1 / 100000 : ℝ) := by norm_num
    rw [this] at h1
    exact h1
  have hhm : (-1 / 100000 : ℝ) < hMinus (by decide : 0 < 20) graphC20 := by
    have : ((-1 : ℤ) : ℝ) / ((100000 : ℤ) : ℝ) =
        (-1 / 100000 : ℝ) := by norm_num
    rw [this] at h2
    exact h2
  have hle := matHMinus_le_matHPlus (by decide : 0 < 20) (adjMatrix_isHermitian graphC20)
  unfold hlIndex matHLIndex
  unfold hPlus at hhp; unfold hMinus at hhm
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Certified median bounds for extremal `C32`. -/
theorem c32_median_bounds :
    (618033 / 1000000 : ℝ) < hPlus (by decide : 0 < 32) graphC32 ∧
      hPlus (by decide : 0 < 32) graphC32 < (618035 / 1000000 : ℝ) ∧
      (250 / 1000 : ℝ) < hMinus (by decide : 0 < 32) graphC32 := by
  have h1 := certGt_sound (by decide : 0 < 16) (by decide : 16 ≤ 32)
    nbrsC32 valid_C32 certU_C32_hi_gt 1000000 (618033) (by norm_num) check_C32_hi_gt
  have h2 := certLt_sound (by decide : 0 < 17) (by decide : 17 ≤ 32)
    nbrsC32 valid_C32 certU_C32_hi_lt 1000000 (618035) (by norm_num) check_C32_hi_lt
  have h3 := certGt_sound (by decide : 0 < 17) (by decide : 17 ≤ 32)
    nbrsC32 valid_C32 certU_C32_lo_gt 1000 (250) (by norm_num) check_C32_lo_gt
  refine ⟨?_, ?_, ?_⟩
  · have : ((618033 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ) =
        (618033 / 1000000 : ℝ) := by norm_num
    rw [this] at h1; exact h1
  · have : ((618035 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ) =
        (618035 / 1000000 : ℝ) := by norm_num
    rw [this] at h2; exact h2
  · have : ((250 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) =
        (250 / 1000 : ℝ) := by norm_num
    rw [this] at h3; exact h3

/-- Certified median bounds for `Ih-C60`. -/
theorem c60_median_bounds :
    (618033 / 1000000 : ℝ) < hPlus (by decide : 0 < 60) graphC60 ∧
      hPlus (by decide : 0 < 60) graphC60 < (618035 / 1000000 : ℝ) ∧
      (-140 / 1000 : ℝ) < hMinus (by decide : 0 < 60) graphC60 := by
  have h1 := certGt_sound (by decide : 0 < 30) (by decide : 30 ≤ 60)
    nbrsC60 valid_C60 certU_C60_hi_gt 1000000 (618033) (by norm_num) check_C60_hi_gt
  have h2 := certLt_sound (by decide : 0 < 31) (by decide : 31 ≤ 60)
    nbrsC60 valid_C60 certU_C60_hi_lt 1000000 (618035) (by norm_num) check_C60_hi_lt
  have h3 := certGt_sound (by decide : 0 < 31) (by decide : 31 ≤ 60)
    nbrsC60 valid_C60 certU_C60_lo_gt 1000 (-140) (by norm_num) check_C60_lo_gt
  refine ⟨?_, ?_, ?_⟩
  · have : ((618033 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ) =
        (618033 / 1000000 : ℝ) := by norm_num
    rw [this] at h1; exact h1
  · have : ((618035 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ) =
        (618035 / 1000000 : ℝ) := by norm_num
    rw [this] at h2; exact h2
  · have : ((-140 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) =
        (-140 / 1000 : ℝ) := by norm_num
    rw [this] at h3; exact h3

set_option maxRecDepth 4096 in
/-- Exact algebraic eigenvalue theorem for extremal `C32`:
`(√5 - 1)/2` is an exact adjacency eigenvalue of `graphC32`. -/
theorem c32_has_phiInv_eigenvalue :
    ∃ j : Fin 32, sortedEigs (adjMatrix_isHermitian graphC32) j = (Real.sqrt 5 - 1) / 2 :=
  checkPhiRoot_sound nbrsC32 valid_C32 phiWitnessC32 phiWitnessC32_check (by decide)

set_option maxRecDepth 4096 in
/-- Exact algebraic eigenvalue theorem for `Ih-C60`:
`(√5 - 1)/2` is an exact adjacency eigenvalue of `graphC60`. -/
theorem c60_has_phiInv_eigenvalue :
    ∃ j : Fin 60, sortedEigs (adjMatrix_isHermitian graphC60) j = (Real.sqrt 5 - 1) / 2 :=
  checkPhiRoot_sound nbrsC60 valid_C60 phiWitnessC60 phiWitnessC60_check (by decide)


end Track7HLIndex
