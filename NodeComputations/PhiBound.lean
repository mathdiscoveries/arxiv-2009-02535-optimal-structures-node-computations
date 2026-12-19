/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NodeComputations.Structure3
public import NodeComputations.Counterexample13

import Mathlib.Tactic.GCongr

/-!
# Exact Construction 4 Complexity `φ(13, 4) = 45` and Refutation of Conjecture 1

Proves the exhaustive lower bound `45 ≤ φ(13, 4)` across all admissible Construction 4
decompositions, exhibits the exact Construction 4 witness `φ(13, 4) ≤ 45` (via `n₀ = 2, τ₀ = 0`,
parts `7` and `6`, `φ(7, 3) = 18`, `φ(6, 3) = 12`) to conclude `φ(13, 4) = 45` (Theorem 2),
and combines `structure13` (`c(S) = 43`, `l(S) ≤ 4`) with `45 ≤ φ(13, 4)` to prove
`not_construction_four_minimizes_complexity` (Theorem 3).
-/

@[expose] public section

namespace NodeComputations

open scoped BigOperators

theorem clog_pos_fin : ∀ k : Fin 13, 2 ≤ k.val → 1 ≤ Nat.clog 2 k.val := by
  decide

theorem clog_pos_of_ge_two {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ 12) :
    1 ≤ Nat.clog 2 k :=
  clog_pos_fin ⟨k, by omega⟩ h1

theorem clog_pred_ge_two_fin :
    ∀ k : Fin 13, 4 ≤ k.val → 2 ≤ Nat.clog 2 (k.val - 1) := by
  decide

theorem clog_pred_ge_two {k : ℕ} (h1 : 4 ≤ k) (h2 : k ≤ 12) :
    2 ≤ Nat.clog 2 (k - 1) :=
  clog_pred_ge_two_fin ⟨k, by omega⟩ h1

theorem clog_pred_ge_three_fin :
    ∀ k : Fin 13, 6 ≤ k.val → 3 ≤ Nat.clog 2 (k.val - 1) := by
  decide

theorem clog_pred_ge_three {k : ℕ} (h1 : 6 ≤ k) (h2 : k ≤ 12) :
    3 ≤ Nat.clog 2 (k - 1) :=
  clog_pred_ge_three_fin ⟨k, by omega⟩ h1

theorem le_two_of_clog_le_one_fin :
    ∀ k : Fin 13, Nat.clog 2 k.val ≤ 1 → k.val ≤ 2 := by
  decide

theorem le_two_of_clog_le_one {k : ℕ} (hk : k ≤ 12) (h : Nat.clog 2 k ≤ 1) :
    k ≤ 2 :=
  le_two_of_clog_le_one_fin ⟨k, by omega⟩ h

theorem le_four_of_clog_le_two_fin :
    ∀ k : Fin 13, Nat.clog 2 k.val ≤ 2 → k.val ≤ 4 := by
  decide

theorem le_four_of_clog_le_two {k : ℕ} (hk : k ≤ 12) (h : Nat.clog 2 k ≤ 2) :
    k ≤ 4 :=
  le_four_of_clog_le_two_fin ⟨k, by omega⟩ h

theorem le_eight_of_clog_le_three_fin :
    ∀ k : Fin 13, Nat.clog 2 k.val ≤ 3 → k.val ≤ 8 := by
  decide

theorem le_eight_of_clog_le_three {k : ℕ} (hk : k ≤ 12) (h : Nat.clog 2 k ≤ 3) :
    k ≤ 8 :=
  le_eight_of_clog_le_three_fin ⟨k, by omega⟩ h

theorem clog_le_opt_fin :
    ∀ k : Fin 13, 3 ≤ k.val → Nat.clog 2 (k.val - 1) ≤ complexityOptimalLatency k.val := by
  decide

theorem phi_lt_clog_eq_top (n t : ℕ) (hn3 : 3 ≤ n) (hn12 : n ≤ 12)
    (hlt : t < Nat.clog 2 (n - 1)) : phi n t = ⊤ := by
  have hn2 : n ≠ 2 := by omega
  have hle : Nat.clog 2 (n - 1) ≤ complexityOptimalLatency n :=
    clog_le_opt_fin ⟨n, by omega⟩ hn3
  have hnotopt : ¬ complexityOptimalLatency n ≤ t := by omega
  rw [phi_eq]
  simp [phiStep, hn2, hnotopt, hlt]

theorem fin_sum_le_mul (m B : ℕ) (f : Fin m → ℕ) (hf : ∀ i, f i ≤ B) :
    ∑ i : Fin m, f i ≤ B * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Nat.mul_succ]
    have h1 := hf 0
    have h2 := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

theorem enat_add_pair_ge (a b a0 c1 c2 : ℕ) {x y : ℕ∞}
    (hx : (a : ℕ∞) ≤ x) (hy : (b : ℕ∞) ≤ y)
    (hsum : a0 ≤ a + c1 + 1 + (b + c2 + 1)) :
    (a0 : ℕ∞) ≤ 0 + ((x + (c1 : ℕ∞) + 1) + (y + (c2 : ℕ∞) + 1)) := by
  have h1 : ((a0 : ℕ) : ℕ∞) ≤ (((a + c1 + 1) + (b + c2 + 1) : ℕ) : ℕ∞) := by
    exact_mod_cast hsum
  have h2 : (((a + c1 + 1) + (b + c2 + 1) : ℕ) : ℕ∞) =
      0 + (((a : ℕ∞) + (c1 : ℕ∞) + 1) + ((b : ℕ∞) + (c2 : ℕ∞) + 1)) := by
    push_cast
    simp
  rw [h2] at h1
  refine le_trans h1 ?_
  gcongr

theorem phi_three_ge (t : ℕ) : (3 : ℕ∞) ≤ phi 3 t := by
  rw [phi_eq]
  unfold phiStep
  have hopt : complexityOptimalLatency 3 = 1 := by decide
  have hcl : Nat.clog 2 (3 - 1) = 1 := by decide
  rw [hopt, hcl]
  by_cases ht : 1 ≤ t
  · simp [ht]
  · have hlt : t < 1 := by omega
    simp [ht, hlt]

theorem phi_four_ge (t : ℕ) : (6 : ℕ∞) ≤ phi 4 t := by
  rw [phi_eq]
  unfold phiStep
  have hopt : complexityOptimalLatency 4 = 2 := by decide
  have hcl : Nat.clog 2 (4 - 1) = 2 := by decide
  rw [hopt, hcl]
  by_cases ht : 2 ≤ t
  · simp [ht]
  · have hlt : t < 2 := by omega
    simp [ht, hlt]

theorem phi_five_ge (t : ℕ) : (9 : ℕ∞) ≤ phi 5 t := by
  rw [phi_eq]
  unfold phiStep
  have hopt : complexityOptimalLatency 5 = 3 := by decide
  have hcl : Nat.clog 2 (5 - 1) = 2 := by decide
  rw [hopt, hcl]
  by_cases h3 : 3 ≤ t
  · simp [h3]
  · by_cases h2 : t < 2
    · simp [h3, h2]
    · have ht2 : t = 2 := by omega
      subst ht2
      have hpow : (2 ^ 2 : ℕ) = 5 - 1 := by decide
      simp [h3, hpow]
      exact_mod_cast (by decide : 9 ≤ 10)

theorem phi_six_ge (t : ℕ) : (12 : ℕ∞) ≤ phi 6 t := by
  rw [phi_eq]
  unfold phiStep
  have hopt : complexityOptimalLatency 6 = 3 := by decide
  have hcl : Nat.clog 2 (6 - 1) = 3 := by decide
  rw [hopt, hcl]
  by_cases h3 : 3 ≤ t
  · simp [h3]
  · have hlt : t < 3 := by omega
    simp [h3, hlt]

theorem phi_seven_ge (t : ℕ) (ht : t ≤ 3) : (18 : ℕ∞) ≤ phi 7 t := by
  by_cases hlt : t < 3
  · have hcl7 : Nat.clog 2 (7 - 1) = 3 := by decide
    rw [phi_lt_clog_eq_top 7 t (by omega) (by omega) (by omega)]
    exact le_top
  · have ht3 : t = 3 := by omega
    subst ht3
    rw [phi_eq]
    unfold phiStep
    have hopt : complexityOptimalLatency 7 = 4 := by decide
    have hcl : Nat.clog 2 (7 - 1) = 3 := by decide
    have hpow : ¬ (2 ^ 3 = 7 - 1) := by decide
    rw [hopt, hcl]
    simp only [show (7 : ℕ) ≠ 2 by decide, ↓reduceIte, show ¬ (4 ≤ 3) by omega,
      show ¬ (3 < 3) by omega, hpow]
    apply le_sInf
    rintro c ⟨m, N, t', hN, hm1, hmn, hmN0, hsum, hN2, hne, _, hlat0, _, rfl⟩
    let i0 : Fin m := ⟨0, by omega⟩
    have hcl1 : 1 ≤ Nat.clog 2 (N i0.succ) :=
      clog_pos_of_ge_two (hN2 i0.succ) (by have := hN i0.succ; omega)
    have ht0_le : t' 0 ≤ 1 := by have := hlat0 i0; omega
    have hN0_le3 : N 0 ≤ 3 := by
      by_contra hgt
      have h4 : 4 ≤ N 0 := by omega
      have hcp := clog_pred_ge_two h4 (by have := hN 0; omega)
      have htop := phi_lt_clog_eq_top (N 0) (t' 0) (by omega) (by have := hN 0; omega) (by omega)
      exact hne 0 htop
    have hN0_2 := hN2 0
    rcases (by omega : N 0 = 2 ∨ N 0 = 3) with hN0 | hN0
    · rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · rw [Fin.sum_univ_succ, Fin.sum_univ_one] at hsum
        have hN1 : N (Fin.succ 0) = 6 := by omega
        have hcl6 : Nat.clog 2 (N (Fin.succ 0)) = 3 := by rw [hN1]; decide
        have := hlat0 0
        omega
      · rw [Fin.sum_univ_succ, Fin.sum_univ_two] at hsum
        rw [Fin.sum_univ_two]
        have h1lt := hN (Fin.succ 0)
        have h2lt := hN (Fin.succ 1)
        have h1ge := hN2 (Fin.succ 0)
        have h2ge := hN2 (Fin.succ 1)
        have h1cl : Nat.clog 2 (N (Fin.succ 0)) ≤ 2 := by have := hlat0 0; omega
        have h2cl : Nat.clog 2 (N (Fin.succ 1)) ≤ 2 := by have := hlat0 1; omega
        have h1le4 := le_four_of_clog_le_two (by omega) h1cl
        have h2le4 := le_four_of_clog_le_two (by omega) h2cl
        have hcases : (N (Fin.succ 0) = 3 ∧ N (Fin.succ 1) = 4) ∨
            (N (Fin.succ 0) = 4 ∧ N (Fin.succ 1) = 3) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hN0, h1, h2, sanity_phi_two]
          exact enat_add_pair_ge 3 6 18 3 4 (phi_three_ge (t' (Fin.succ 0)))
            (phi_four_ge (t' (Fin.succ 1))) (by decide)
        · rw [hN0, h1, h2, sanity_phi_two]
          exact enat_add_pair_ge 6 3 18 4 3 (phi_four_ge (t' (Fin.succ 0)))
            (phi_three_ge (t' (Fin.succ 1))) (by decide)
    · have ht0_ge1 : 1 ≤ t' 0 := by
        by_contra hlt0
        have hcl3 : Nat.clog 2 (3 - 1) = 1 := by decide
        have htop := phi_lt_clog_eq_top 3 (t' 0) (by omega) (by omega) (by omega)
        exact hne 0 (by simpa [hN0] using htop)
      have hall2 : ∀ i : Fin m, N i.succ = 2 := by
        intro i
        have hci : Nat.clog 2 (N i.succ) ≤ 1 := by have := hlat0 i; omega
        have hle2 := le_two_of_clog_le_one (by have := hN i.succ; omega) hci
        have hge2 := hN2 i.succ
        omega
      rw [Fin.sum_univ_succ] at hsum
      have hsum_eq : ∑ i : Fin m, N i.succ = 2 * m := by
        calc ∑ i : Fin m, N i.succ = ∑ _i : Fin m, 2 := Finset.sum_congr rfl (fun i _ => hall2 i)
          _ = 2 * m := by simp [mul_comm]
      omega

theorem phi_eight_ge (t : ℕ) (ht : t ≤ 3) : (22 : ℕ∞) ≤ phi 8 t := by
  by_cases hlt : t < 3
  · have hcl8 : Nat.clog 2 (8 - 1) = 3 := by decide
    rw [phi_lt_clog_eq_top 8 t (by omega) (by omega) (by omega)]
    exact le_top
  · have ht3 : t = 3 := by omega
    subst ht3
    rw [phi_eq]
    unfold phiStep
    have hopt : complexityOptimalLatency 8 = 4 := by decide
    have hcl : Nat.clog 2 (8 - 1) = 3 := by decide
    have hpow : ¬ (2 ^ 3 = 8 - 1) := by decide
    rw [hopt, hcl]
    simp only [show (8 : ℕ) ≠ 2 by decide, ↓reduceIte, show ¬ (4 ≤ 3) by omega,
      show ¬ (3 < 3) by omega, hpow]
    apply le_sInf
    rintro c ⟨m, N, t', hN, hm1, hmn, hmN0, hsum, hN2, hne, _, hlat0, _, rfl⟩
    let i0 : Fin m := ⟨0, by omega⟩
    have hcl1 : 1 ≤ Nat.clog 2 (N i0.succ) :=
      clog_pos_of_ge_two (hN2 i0.succ) (by have := hN i0.succ; omega)
    have ht0_le : t' 0 ≤ 1 := by have := hlat0 i0; omega
    have hN0_le3 : N 0 ≤ 3 := by
      by_contra hgt
      have h4 : 4 ≤ N 0 := by omega
      have hcp := clog_pred_ge_two h4 (by have := hN 0; omega)
      have htop := phi_lt_clog_eq_top (N 0) (t' 0) (by omega) (by have := hN 0; omega) (by omega)
      exact hne 0 htop
    have hN0_2 := hN2 0
    rcases (by omega : N 0 = 2 ∨ N 0 = 3) with hN0 | hN0
    · rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · rw [Fin.sum_univ_succ, Fin.sum_univ_one] at hsum
        have hN1 : N (Fin.succ 0) = 7 := by omega
        have hcl7 : Nat.clog 2 (N (Fin.succ 0)) = 3 := by rw [hN1]; decide
        have := hlat0 0
        omega
      · rw [Fin.sum_univ_succ, Fin.sum_univ_two] at hsum
        rw [Fin.sum_univ_two]
        have h1lt := hN (Fin.succ 0)
        have h2lt := hN (Fin.succ 1)
        have h1cl : Nat.clog 2 (N (Fin.succ 0)) ≤ 2 := by have := hlat0 0; omega
        have h2cl : Nat.clog 2 (N (Fin.succ 1)) ≤ 2 := by have := hlat0 1; omega
        have h1le4 := le_four_of_clog_le_two (by omega) h1cl
        have h2le4 := le_four_of_clog_le_two (by omega) h2cl
        have h1 : N (Fin.succ 0) = 4 := by omega
        have h2 : N (Fin.succ 1) = 4 := by omega
        rw [hN0, h1, h2, sanity_phi_two]
        exact enat_add_pair_ge 6 6 22 4 4 (phi_four_ge (t' (Fin.succ 0)))
          (phi_four_ge (t' (Fin.succ 1))) (by decide)
    · have ht0_ge1 : 1 ≤ t' 0 := by
        by_contra hlt0
        have hcl3 : Nat.clog 2 (3 - 1) = 1 := by decide
        have htop := phi_lt_clog_eq_top 3 (t' 0) (by omega) (by omega) (by omega)
        exact hne 0 (by simpa [hN0] using htop)
      have hall2 : ∀ i : Fin m, N i.succ = 2 := by
        intro i
        have hci : Nat.clog 2 (N i.succ) ≤ 1 := by have := hlat0 i; omega
        have hle2 := le_two_of_clog_le_one (by have := hN i.succ; omega) hci
        have hge2 := hN2 i.succ
        omega
      rw [Fin.sum_univ_succ] at hsum
      have hsum_eq : ∑ i : Fin m, N i.succ = 2 * m := by
        calc ∑ i : Fin m, N i.succ = ∑ _i : Fin m, 2 := Finset.sum_congr rfl (fun i _ => hall2 i)
          _ = 2 * m := by simp [mul_comm]
      omega

theorem phi_thirteen_four_ge : (45 : ℕ∞) ≤ phi 13 4 := by
  rw [phi_eq]
  unfold phiStep
  have hopt : complexityOptimalLatency 13 = 6 := by decide
  have hcl : Nat.clog 2 (13 - 1) = 4 := by decide
  have hpow : ¬ (2 ^ 4 = 13 - 1) := by decide
  rw [hopt, hcl]
  simp only [show (13 : ℕ) ≠ 2 by decide, ↓reduceIte, show ¬ (6 ≤ 4) by omega,
    show ¬ (4 < 4) by omega, hpow]
  apply le_sInf
  rintro c ⟨m, N, t', hN, hm1, hmn, hmN0, hsum, hN2, hne, _, hlat0, hlatS, rfl⟩
  let i0 : Fin m := ⟨0, by omega⟩
  have hcl1 : 1 ≤ Nat.clog 2 (N i0.succ) :=
    clog_pos_of_ge_two (hN2 i0.succ) (by have := hN i0.succ; omega)
  have ht0_le : t' 0 ≤ 2 := by have := hlat0 i0; omega
  have hN0_le5 : N 0 ≤ 5 := by
    by_contra hgt
    have h6 : 6 ≤ N 0 := by omega
    have hcp := clog_pred_ge_three h6 (by have := hN 0; omega)
    have htop := phi_lt_clog_eq_top (N 0) (t' 0) (by omega) (by have := hN 0; omega) (by omega)
    exact hne 0 htop
  have hN0_2 := hN2 0
  rcases (by omega : N 0 = 2 ∨ N 0 = 3 ∨ N 0 = 4 ∨ N 0 = 5) with hN0 | hN0 | hN0 | hN0
  · rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · rw [Fin.sum_univ_succ, Fin.sum_univ_one] at hsum
      have hN1 : N (Fin.succ 0) = 12 := by omega
      have hcl12 : Nat.clog 2 (N (Fin.succ 0)) = 4 := by rw [hN1]; decide
      have := hlat0 0
      omega
    · rw [Fin.sum_univ_succ, Fin.sum_univ_two] at hsum
      rw [Fin.sum_univ_two]
      have h1lt := hN (Fin.succ 0)
      have h2lt := hN (Fin.succ 1)
      have h1cl : Nat.clog 2 (N (Fin.succ 0)) ≤ 3 := by have := hlat0 0; omega
      have h2cl : Nat.clog 2 (N (Fin.succ 1)) ≤ 3 := by have := hlat0 1; omega
      have h1le8 := le_eight_of_clog_le_three (by omega) h1cl
      have h2le8 := le_eight_of_clog_le_three (by omega) h2cl
      have ht1 : t' (Fin.succ 0) ≤ 3 := by have := hlatS 0; omega
      have ht2 : t' (Fin.succ 1) ≤ 3 := by have := hlatS 1; omega
      have hcases :
          (N (Fin.succ 0) = 5 ∧ N (Fin.succ 1) = 8) ∨
          (N (Fin.succ 0) = 6 ∧ N (Fin.succ 1) = 7) ∨
          (N (Fin.succ 0) = 7 ∧ N (Fin.succ 1) = 6) ∨
          (N (Fin.succ 0) = 8 ∧ N (Fin.succ 1) = 5) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hN0, h1, h2, sanity_phi_two]
        exact enat_add_pair_ge 9 22 45 5 8 (phi_five_ge (t' (Fin.succ 0)))
          (phi_eight_ge (t' (Fin.succ 1)) ht2) (by decide)
      · rw [hN0, h1, h2, sanity_phi_two]
        exact enat_add_pair_ge 12 18 45 6 7 (phi_six_ge (t' (Fin.succ 0)))
          (phi_seven_ge (t' (Fin.succ 1)) ht2) (by decide)
      · rw [hN0, h1, h2, sanity_phi_two]
        exact enat_add_pair_ge 18 12 45 7 6 (phi_seven_ge (t' (Fin.succ 0)) ht1)
          (phi_six_ge (t' (Fin.succ 1))) (by decide)
      · rw [hN0, h1, h2, sanity_phi_two]
        exact enat_add_pair_ge 22 9 45 8 5 (phi_eight_ge (t' (Fin.succ 0)) ht1)
          (phi_five_ge (t' (Fin.succ 1))) (by decide)
  · have ht0_ge1 : 1 ≤ t' 0 := by
      by_contra hlt0
      have hcl3 : Nat.clog 2 (3 - 1) = 1 := by decide
      have htop := phi_lt_clog_eq_top 3 (t' 0) (by omega) (by omega) (by omega)
      exact hne 0 (by simpa [hN0] using htop)
    have hall4 : ∀ i : Fin m, N i.succ ≤ 4 := by
      intro i
      have hci : Nat.clog 2 (N i.succ) ≤ 2 := by have := hlat0 i; omega
      exact le_four_of_clog_le_two (by have := hN i.succ; omega) hci
    rw [Fin.sum_univ_succ] at hsum
    have hsum_le : ∑ i : Fin m, N i.succ ≤ 4 * m :=
      fin_sum_le_mul m 4 (fun i => N i.succ) hall4
    omega
  · have ht0_ge2 : 2 ≤ t' 0 := by
      by_contra hlt0
      have hcl4 : Nat.clog 2 (4 - 1) = 2 := by decide
      have htop := phi_lt_clog_eq_top 4 (t' 0) (by omega) (by omega) (by omega)
      exact hne 0 (by simpa [hN0] using htop)
    have hall2 : ∀ i : Fin m, N i.succ = 2 := by
      intro i
      have hci : Nat.clog 2 (N i.succ) ≤ 1 := by have := hlat0 i; omega
      have hle2 := le_two_of_clog_le_one (by have := hN i.succ; omega) hci
      have hge2 := hN2 i.succ
      omega
    rw [Fin.sum_univ_succ] at hsum
    have hsum_eq : ∑ i : Fin m, N i.succ = 2 * m := by
      calc ∑ i : Fin m, N i.succ = ∑ _i : Fin m, 2 := Finset.sum_congr rfl (fun i _ => hall2 i)
        _ = 2 * m := by simp [mul_comm]
    omega
  · have ht0_ge2 : 2 ≤ t' 0 := by
      by_contra hlt0
      have hcl5 : Nat.clog 2 (5 - 1) = 2 := by decide
      have htop := phi_lt_clog_eq_top 5 (t' 0) (by omega) (by omega) (by omega)
      exact hne 0 (by simpa [hN0] using htop)
    have hall2 : ∀ i : Fin m, N i.succ = 2 := by
      intro i
      have hci : Nat.clog 2 (N i.succ) ≤ 1 := by have := hlat0 i; omega
      have hle2 := le_two_of_clog_le_one (by have := hN i.succ; omega) hci
      have hge2 := hN2 i.succ
      omega
    rw [Fin.sum_univ_succ] at hsum
    have hsum_eq : ∑ i : Fin m, N i.succ = 2 * m := by
      calc ∑ i : Fin m, N i.succ = ∑ _i : Fin m, 2 := Finset.sum_congr rfl (fun i _ => hall2 i)
        _ = 2 * m := by simp [mul_comm]
    omega

/-! ## Exact Construction 4 Upper Bound `φ(13, 4) ≤ 45` -/

def N7 : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 4

def t7 : Fin 3 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2

def N13 : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 6

def t13 : Fin 3 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 3

theorem phi_three_one_eq : phi 3 1 = 3 := by
  rw [phi_eq]
  unfold phiStep
  rw [show complexityOptimalLatency 3 = 1 by decide]
  simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, le_rfl]
  simp

theorem phi_four_two_eq : phi 4 2 = 6 := by
  rw [phi_eq]
  unfold phiStep
  rw [show complexityOptimalLatency 4 = 2 by decide]
  simp only [show (4 : ℕ) ≠ 2 by decide, ↓reduceIte, le_rfl]
  simp

theorem phi_six_three_eq : phi 6 3 = 12 := by
  rw [phi_eq]
  unfold phiStep
  rw [show complexityOptimalLatency 6 = 3 by decide]
  simp only [show (6 : ℕ) ≠ 2 by decide, ↓reduceIte, le_rfl]
  simp

private lemma enat_sum_two_eq (s a c1 b c2 : ℕ) (h : s = (a + c1 + 1) + (b + c2 + 1)) :
    (s : ℕ∞) = 0 + (((a : ℕ∞) + (c1 : ℕ∞) + 1) + ((b : ℕ∞) + (c2 : ℕ∞) + 1)) := by
  subst h
  push_cast
  simp

theorem phi_seven_three_le : phi 7 3 ≤ 18 := by
  rw [phi_eq]
  unfold phiStep
  rw [show complexityOptimalLatency 7 = 4 by decide, show Nat.clog 2 (7 - 1) = 3 by decide]
  simp only [show (7 : ℕ) ≠ 2 by decide, ↓reduceIte, show ¬ (4 ≤ 3) by omega,
    show ¬ (3 < 3) by omega, show ¬ (2 ^ 3 = 7 - 1) by decide]
  apply sInf_le
  refine ⟨2, N7, t7, by decide, by omega, by omega, by decide, ?_, by decide, ?_,
    by decide, by decide, by decide, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_two]
    rfl
  · intro i
    rcases i with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · change phi 2 0 ≠ ⊤; rw [sanity_phi_two]; exact ENat.zero_ne_top
    · change phi 3 1 ≠ ⊤; rw [phi_three_one_eq]; exact ENat.ofNat_ne_top 3
    · change phi 4 2 ≠ ⊤; rw [phi_four_two_eq]; exact ENat.ofNat_ne_top 6
  · rw [Fin.sum_univ_two]
    have hN0 : N7 0 = 2 := rfl
    have hN1 : N7 (Fin.succ 0) = 3 := rfl
    have hN2 : N7 (Fin.succ 1) = 4 := rfl
    have ht0 : t7 0 = 0 := rfl
    have ht1 : t7 (Fin.succ 0) = 1 := rfl
    have ht2 : t7 (Fin.succ 1) = 2 := rfl
    rw [hN0, hN1, hN2, ht0, ht1, ht2, sanity_phi_two, phi_three_one_eq, phi_four_two_eq]
    have hnat := enat_sum_two_eq 18 3 3 6 4 rfl
    push_cast at hnat ⊢
    exact hnat

theorem phi_seven_three_eq : phi 7 3 = 18 :=
  le_antisymm phi_seven_three_le (phi_seven_ge 3 le_rfl)

theorem phi_thirteen_four_le : phi 13 4 ≤ 45 := by
  rw [phi_eq]
  unfold phiStep
  rw [show complexityOptimalLatency 13 = 6 by decide, show Nat.clog 2 (13 - 1) = 4 by decide]
  simp only [show (13 : ℕ) ≠ 2 by decide, ↓reduceIte, show ¬ (6 ≤ 4) by omega,
    show ¬ (4 < 4) by omega, show ¬ (2 ^ 4 = 13 - 1) by decide]
  apply sInf_le
  refine ⟨2, N13, t13, by decide, by omega, by omega, by decide, ?_, by decide, ?_,
    by decide, by decide, by decide, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_two]
    rfl
  · intro i
    rcases i with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · change phi 2 0 ≠ ⊤; rw [sanity_phi_two]; exact ENat.zero_ne_top
    · change phi 7 3 ≠ ⊤; rw [phi_seven_three_eq]; exact ENat.ofNat_ne_top 18
    · change phi 6 3 ≠ ⊤; rw [phi_six_three_eq]; exact ENat.ofNat_ne_top 12
  · rw [Fin.sum_univ_two]
    have hN0 : N13 0 = 2 := rfl
    have hN1 : N13 (Fin.succ 0) = 7 := rfl
    have hN2 : N13 (Fin.succ 1) = 6 := rfl
    have ht0 : t13 0 = 0 := rfl
    have ht1 : t13 (Fin.succ 0) = 3 := rfl
    have ht2 : t13 (Fin.succ 1) = 3 := rfl
    rw [hN0, hN1, hN2, ht0, ht1, ht2, sanity_phi_two, phi_seven_three_eq, phi_six_three_eq]
    have hnat := enat_sum_two_eq 45 18 7 12 6 rfl
    push_cast at hnat ⊢
    exact hnat

/-- Theorem 2 (Exact Construction 4 value at `(13, 4)`): `φ(13, 4) = 45`. -/
theorem phi_thirteen_four_eq : phi 13 4 = 45 :=
  le_antisymm phi_thirteen_four_le phi_thirteen_four_ge

/-! ## Theorem 3: Refutation of Conjecture 1 -/

lemma not_construction_four_minimizes_complexity_of_witness
    (V : Type) (S : ComputationStructure 13 V)
    (hlat : S.latency ≤ 4) (hcomp : S.complexity = 43)
    (hphi : (45 : ℕ∞) ≤ phi 13 4) :
    ¬ ∀ (n τ : ℕ), 2 ≤ n → Nat.clog 2 (n - 1) ≤ τ →
      IsLeast {c : ℕ∞ | ∃ (V : Type) (S : ComputationStructure n V),
        S.latency ≤ τ ∧ c = (S.complexity : ℕ∞)} (phi n τ) := by
  intro hconj
  have h13 := hconj 13 4 (by decide) (by decide)
  have hmem : ((43 : ℕ) : ℕ∞) ∈
      {c : ℕ∞ | ∃ (V : Type) (S : ComputationStructure 13 V),
        S.latency ≤ 4 ∧ c = (S.complexity : ℕ∞)} :=
    ⟨V, S, hlat, by rw [hcomp]⟩
  have hle : phi 13 4 ≤ ((43 : ℕ) : ℕ∞) := h13.2 hmem
  have h45 : ((45 : ℕ) : ℕ∞) ≤ ((43 : ℕ) : ℕ∞) := hphi.trans hle
  norm_cast at h45

/-- Theorem 3 (Refutation of Conjecture 1 / eq. (4) of `arXiv:2009.02535v3`):
Construction 4 does not minimize complexity over all structures `S ∈ 𝒮_n` of latency
at most `τ` for all `n ≥ 2` and `τ ≥ ⌈log₂(n - 1)⌉`, witnessed by `(n, τ) = (13, 4)`
with `c(S) = 43 < 45 = φ(13, 4)`. -/
theorem not_construction_four_minimizes_complexity :
    ¬ ∀ (n τ : ℕ), 2 ≤ n → Nat.clog 2 (n - 1) ≤ τ →
      IsLeast {c : ℕ∞ | ∃ (V : Type) (S : ComputationStructure n V),
        S.latency ≤ τ ∧ c = (S.complexity : ℕ∞)} (phi n τ) :=
  not_construction_four_minimizes_complexity_of_witness
    (Fin 56) structure13 latency13 complexity13 phi_thirteen_four_ge

end NodeComputations
