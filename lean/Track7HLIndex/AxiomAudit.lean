/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Track7HLIndex

/-!
# Track 7: Axiom Audit

Every public theorem must depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
No placeholders, no kernel-bypassing tactics, and no custom axioms.
-/

@[expose] public section

#print axioms Track7HLIndex.sortedEigs_lt_of_subspace
#print axioms Track7HLIndex.sortedEigs_le_of_subspace
#print axioms Track7HLIndex.sortedEigs_neg
#print axioms Track7HLIndex.lt_sortedEigs_of_subspace
#print axioms Track7HLIndex.le_sortedEigs_of_subspace
#print axioms Track7HLIndex.diagDom_posDef
#print axioms Track7HLIndex.int_subspace_cert_lt
#print axioms Track7HLIndex.int_subspace_cert_gt
#print axioms Track7HLIndex.fullerene_moment_bound_13_10
#print axioms Track7HLIndex.fullerene_matrix_hlIndex_lt_13_10
#print axioms Track7HLIndex.blockDiagMat_hlIndex_le
#print axioms Track7HLIndex.hlIndex_disjointUnion_le
#print axioms Track7HLIndex.cauchy_interlacing_le
#print axioms Track7HLIndex.cauchy_interlacing_ge
#print axioms Track7HLIndex.bipartite_sortedEigs_symm
#print axioms Track7HLIndex.hlIndex_le_of_bipartite_induced
#print axioms Track7HLIndex.certLt_sound
#print axioms Track7HLIndex.certGt_sound
#print axioms Track7HLIndex.checkPhiRoot_sound
#print axioms Track7HLIndex.valid_K4
#print axioms Track7HLIndex.valid_Petersen
#print axioms Track7HLIndex.girth5_Petersen
#print axioms Track7HLIndex.valid_C20
#print axioms Track7HLIndex.girth5_C20
#print axioms Track7HLIndex.valid_C32
#print axioms Track7HLIndex.girth5_C32
#print axioms Track7HLIndex.valid_C60
#print axioms Track7HLIndex.girth5_C60
#print axioms Track7HLIndex.phiWitnessC32_check
#print axioms Track7HLIndex.phiWitnessC60_check
#print axioms Track7HLIndex.k4_hlIndex_bounds
#print axioms Track7HLIndex.petersen_hlIndex_bounds
#print axioms Track7HLIndex.c20_hlIndex_lt
#print axioms Track7HLIndex.c32_median_bounds
#print axioms Track7HLIndex.c60_median_bounds
#print axioms Track7HLIndex.c32_has_phiInv_eigenvalue
#print axioms Track7HLIndex.c60_has_phiInv_eigenvalue
