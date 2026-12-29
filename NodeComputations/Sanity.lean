/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NodeComputations

/-!
# Sanity, Conclusion-Instantiation, and Boundary Tests

Executable specification checks for `NodeComputations`:
1. Conclusion-instantiation and non-vacuity checks for the 3 closed compared theorems (plus supporting checks for `sanity_phi_two` and `sanity_three_inputs`).
2. Concrete affirmative evaluations of `complexityOptimalLatency`, `phi`, `structure3`,
   and `structure13`.
3. Concrete negative / boundary tests confirming non-degeneracy of `IsDBT`, `SameSubtree`,
   `Reach`, `phi`, and the strict inequality `43 < 45` separating `structure13` from Construction 4.
-/

@[expose] public section

namespace NodeComputations.Sanity

/-! ## Conclusion-Instantiation and Non-Vacuity Checks -/

/-- Instantiation check for `sanity_phi_two`: `φ(2, τ) = 0` at `τ = 0`. -/
theorem witness_sanity_phi_two : ∃ τ : ℕ, phi 2 τ = 0 :=
  ⟨0, sanity_phi_two 0⟩

/-- Conclusion-instantiation check for the closed supporting theorem `sanity_three_inputs`. -/
theorem witness_sanity_three_inputs :
    ∃ (V : Type) (S : ComputationStructure 3 V),
      ComputationStructure.latency S ≤ 1 ∧ ComputationStructure.complexity S = 3 :=
  sanity_three_inputs

/-- Conclusion-instantiation check for the closed compared theorem `exists_structure_thirteen_latency_four`. -/
theorem witness_exists_structure_thirteen_latency_four :
    ∃ (V : Type) (S : ComputationStructure 13 V),
      ComputationStructure.latency S ≤ 4 ∧ ComputationStructure.complexity S = 43 :=
  exists_structure_thirteen_latency_four

/-- Conclusion-instantiation check for the closed compared theorem `phi_thirteen_four_eq`. -/
theorem witness_phi_thirteen_four_eq : ∃ c : ℕ∞, phi 13 4 = c ∧ c = 45 :=
  ⟨45, phi_thirteen_four_eq, rfl⟩

/-- Concrete witness check for the closed compared theorem `not_construction_four_minimizes_complexity`. -/
theorem witness_not_construction_four_minimizes_complexity :
    ∃ (n τ : ℕ), 2 ≤ n ∧ Nat.clog 2 (n - 1) ≤ τ ∧
      ∃ (V : Type) (S : ComputationStructure n V),
        ComputationStructure.latency S ≤ τ ∧
        (ComputationStructure.complexity S : ℕ∞) < phi n τ := by
  refine ⟨13, 4, by omega, by decide, Fin 56, structure13, latency13, ?_⟩
  rw [complexity13, phi_thirteen_four_eq]
  exact_mod_cast (by decide : 43 < 45)

/-! ## Concrete Affirmative Specification Checks -/

/-- `complexityOptimalLatency` matches Theorem 4 (`d_n^min - 1`) on `n = 3, 4, 6, 7, 13`. -/
theorem spec_complexityOptimalLatency_values :
    complexityOptimalLatency 3 = 1 ∧
    complexityOptimalLatency 4 = 2 ∧
    complexityOptimalLatency 6 = 3 ∧
    complexityOptimalLatency 7 = 4 ∧
    complexityOptimalLatency 13 = 6 := by
  decide

/-- Construction 4 cases `(E1)` and `(E2)` give `0`, `3`, and `12` at `(2, 4)`, `(3, 1)`,
and `(6, 3)`, respectively. The first value follows from `φ(2, τ) = 0` for all `τ`.
The other two match Table I. -/
theorem spec_phi_small_values :
    phi 2 4 = 0 ∧ phi 3 1 = 3 ∧ phi 6 3 = 12 :=
  ⟨sanity_phi_two 4, phi_three_one_eq, phi_six_three_eq⟩

/-- Construction 4 case `(E5)` matches Table I at `(7, 3)` and `(13, 4)`. -/
theorem spec_phi_recursive_values :
    phi 7 3 = 18 ∧ phi 13 4 = 45 :=
  ⟨phi_seven_three_eq, phi_thirteen_four_eq⟩

/-- `structure3` has complexity `3`, latency at most `1`, and `input 0 ≠ output 0`. -/
theorem spec_structure3_properties :
    ComputationStructure.complexity structure3 = 3 ∧
    ComputationStructure.latency structure3 ≤ 1 ∧
    ComputationStructure.input structure3 0 ≠ ComputationStructure.output structure3 0 :=
  ⟨complexity3, latency3, by decide⟩

/-- `structure13` achieves complexity `43` and latency at most `4`, strictly beating `φ(13, 4) = 45`. -/
theorem spec_structure13_beats_phi :
    ComputationStructure.complexity structure13 = 43 ∧
    ComputationStructure.latency structure13 ≤ 4 ∧
    (ComputationStructure.complexity structure13 : ℕ∞) < phi 13 4 := by
  refine ⟨complexity13, latency13, ?_⟩
  rw [complexity13, phi_thirteen_four_eq]
  exact_mod_cast (by decide : 43 < 45)

/-- `structure13` reaches `output 1` from `input 0` (Definition 2 leave-one-out). -/
theorem pos_structure13_reach_distinct :
    Reach structure13.edge (structure13.input 0) (structure13.output 1) :=
  (structure13.output_leaves 0 1).2 (by decide)

/-- `input 0` of `structure3` has the same subtree as itself (`SameSubtree` reflexivity check). -/
theorem pos_structure3_sameSubtree_refl :
    SameSubtree structure3.edge structure3.input
      (structure3.input 0) (structure3.input 0) :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- `output 0` of `structure3` satisfies `IsDBT`. -/
theorem pos_structure3_isDBT_output :
    IsDBT structure3.edge (structure3.output 0) :=
  structure3.isDBT (structure3.output 0)

/-- `phiStep` at `n = 2` evaluates to `0` (case `(E1)`). -/
theorem pos_phiStep_two :
    phiStep 2 (fun k _ => phi k) 0 = 0 := by
  rw [← congrFun (phi_eq 2) 0]
  exact sanity_phi_two 0

/-! ## Concrete Negative / Boundary Checks -/

/-- `phiStep` at `(3, 1)` is nonzero (`3 ≠ 0`). -/
theorem neg_phiStep_three_ne_zero :
    phiStep 3 (fun k _ => phi k) 1 ≠ 0 := by
  rw [← congrFun (phi_eq 3) 1, phi_three_one_eq]
  intro h
  have hnat : (3 : ℕ) = 0 := by exact_mod_cast h
  omega

/-- `structure13` does not have complexity `45` (it has complexity `43`). -/
theorem neg_structure13_complexity_ne_45 :
    ComputationStructure.complexity structure13 ≠ 45 := by
  rw [complexity13]
  omega

/-- `structure13` does not have latency `5` (its latency is at most `4`). -/
theorem neg_structure13_latency_ne_5 :
    ComputationStructure.latency structure13 ≠ 5 := by
  have h := latency13
  omega

/-- `complexityOptimalLatency 13` is `6`, not `4`. -/
theorem neg_complexityOptimalLatency_thirteen_ne_4 :
    complexityOptimalLatency 13 ≠ 4 := by
  decide

/-- Case `(E3)` returns `⊤` below the minimum latency `⌈log₂(n - 1)⌉`: `φ(7, 2) = ⊤`. -/
theorem neg_phi_below_min_latency : phi 7 2 = ⊤ :=
  phi_lt_clog_eq_top 7 2 (by omega) (by omega) (by decide)

/-- `φ(13, 4)` is strictly distinct from `43`. -/
theorem neg_phi_thirteen_four_ne_43 : phi 13 4 ≠ 43 := by
  rw [phi_thirteen_four_eq]
  intro h
  have hnat : (45 : ℕ) = 43 := by exact_mod_cast h
  omega

/-- An edge relation where a node has a single child fails `IsDBT`. -/
theorem neg_single_child_not_isDBT :
    ¬ IsDBT (fun a b : Bool => a = false ∧ b = true) true := by
  rintro ⟨_, hchild⟩
  rcases hchild true Relation.ReflTransGen.refl with hno | ⟨u, v, huv, hiff⟩
  · exact hno false ⟨rfl, rfl⟩
  · have hu : u = false := ((hiff u).2 (Or.inl rfl)).1
    have hv : v = false := ((hiff v).2 (Or.inr rfl)).1
    exact huv (hu.trans hv.symm)

/-- Distinct inputs of `structure3` do not satisfy `SameSubtree`. -/
theorem neg_distinct_inputs_not_sameSubtree :
    ¬ SameSubtree structure3.edge structure3.input
        (structure3.input 0) (structure3.input 1) := by
  intro h
  have heq := structure3.subtree_unique _ _ h
  exact absurd (structure3.input_injective heq) (by decide)

/-- `structure13` excludes `input i` from reaching `output i` (Definition 2 leave-one-out). -/
theorem neg_structure13_self_unreachable (i : Fin 13) :
    ¬ Reach structure13.edge (structure13.input i) (structure13.output i) := by
  rw [structure13.output_leaves]
  exact not_not.mpr rfl

/-- `structure13` has no directed edge entering any input node (Definition 1). -/
theorem neg_structure13_no_edge_into_input (i : Fin 13) (b : Fin 56) :
    ¬ ComputationStructure.edge structure13 b (ComputationStructure.input structure13 i) :=
  (structure13.mem_input_iff (structure13.input i)).1 ⟨i, rfl⟩ b

end NodeComputations.Sanity
