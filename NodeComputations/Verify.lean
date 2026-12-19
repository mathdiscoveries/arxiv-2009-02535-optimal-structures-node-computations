/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NodeComputations

/-!
# Axiom Verification Audit

Explicit `#print axioms` check for all 80 public theorems and lemmas across
`Structure3.lean`, `Counterexample13.lean`, and `PhiBound.lean`.
-/

-- Structure3.lean (17 theorems)
#print axioms NodeComputations.phi_eq
#print axioms NodeComputations.sanity_phi_two
#print axioms NodeComputations.reach3_iff
#print axioms NodeComputations.transGen3
#print axioms NodeComputations.acyclic3
#print axioms NodeComputations.input3_aux
#print axioms NodeComputations.output3_aux
#print axioms NodeComputations.children3_aux
#print axioms NodeComputations.children3_ne
#print axioms NodeComputations.leaves3_aux
#print axioms NodeComputations.subtree3_aux
#print axioms NodeComputations.children3
#print axioms NodeComputations.isDBT3
#print axioms NodeComputations.subtree3
#print axioms NodeComputations.complexity3
#print axioms NodeComputations.latency3
#print axioms NodeComputations.sanity_three_inputs

-- Counterexample13.lean (31 theorems)
#print axioms NodeComputations.children13_none_iff
#print axioms NodeComputations.children13_ok_true
#print axioms NodeComputations.children13_props
#print axioms NodeComputations.level13_le_four
#print axioms NodeComputations.leaves13_lt_pow
#print axioms NodeComputations.leaves13_input
#print axioms NodeComputations.leaves13_output_testBit
#print axioms NodeComputations.outWitness13_spec
#print axioms NodeComputations.sortedNode13_rankOf13
#print axioms NodeComputations.leaves13_sorted_step
#print axioms NodeComputations.leaves13_sorted_strictMono
#print axioms NodeComputations.leaves13_injective
#print axioms NodeComputations.edge13_level
#print axioms NodeComputations.transGen13_level
#print axioms NodeComputations.reach13_level
#print axioms NodeComputations.acyclic13
#print axioms NodeComputations.edge13_testBit
#print axioms NodeComputations.reach13_testBit
#print axioms NodeComputations.exists_leaf_bit13
#print axioms NodeComputations.reach_of_testBit13
#print axioms NodeComputations.reach13_input_iff
#print axioms NodeComputations.not_reach_both_disjoint
#print axioms NodeComputations.reach13_split
#print axioms NodeComputations.isDBT13_unique_parent
#print axioms NodeComputations.isDBT13
#print axioms NodeComputations.subtree13
#print axioms NodeComputations.mem_input13_iff
#print axioms NodeComputations.mem_output13_iff
#print axioms NodeComputations.complexity13
#print axioms NodeComputations.latency13
#print axioms NodeComputations.exists_structure_thirteen_latency_four

-- PhiBound.lean (32 theorems)
#print axioms NodeComputations.clog_pos_fin
#print axioms NodeComputations.clog_pos_of_ge_two
#print axioms NodeComputations.clog_pred_ge_two_fin
#print axioms NodeComputations.clog_pred_ge_two
#print axioms NodeComputations.clog_pred_ge_three_fin
#print axioms NodeComputations.clog_pred_ge_three
#print axioms NodeComputations.le_two_of_clog_le_one_fin
#print axioms NodeComputations.le_two_of_clog_le_one
#print axioms NodeComputations.le_four_of_clog_le_two_fin
#print axioms NodeComputations.le_four_of_clog_le_two
#print axioms NodeComputations.le_eight_of_clog_le_three_fin
#print axioms NodeComputations.le_eight_of_clog_le_three
#print axioms NodeComputations.clog_le_opt_fin
#print axioms NodeComputations.phi_lt_clog_eq_top
#print axioms NodeComputations.fin_sum_le_mul
#print axioms NodeComputations.enat_add_pair_ge
#print axioms NodeComputations.phi_three_ge
#print axioms NodeComputations.phi_four_ge
#print axioms NodeComputations.phi_five_ge
#print axioms NodeComputations.phi_six_ge
#print axioms NodeComputations.phi_seven_ge
#print axioms NodeComputations.phi_eight_ge
#print axioms NodeComputations.phi_thirteen_four_ge
#print axioms NodeComputations.phi_three_one_eq
#print axioms NodeComputations.phi_four_two_eq
#print axioms NodeComputations.phi_six_three_eq
#print axioms NodeComputations.phi_seven_three_le
#print axioms NodeComputations.phi_seven_three_eq
#print axioms NodeComputations.phi_thirteen_four_le
#print axioms NodeComputations.phi_thirteen_four_eq
#print axioms NodeComputations.not_construction_four_minimizes_complexity_of_witness
#print axioms NodeComputations.not_construction_four_minimizes_complexity
