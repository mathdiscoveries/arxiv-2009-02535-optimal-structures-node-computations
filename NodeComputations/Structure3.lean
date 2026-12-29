/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NodeComputations.Defs

/-!
# Base Case `(E1)` and Fig. 3(a) Structure in `𝒮_3`

Proves the recursion unfolding lemma `phi_eq`, the base case `sanity_phi_two` (`φ(2, τ) = 0`),
and the 3-input forward-backward structure `structure3` witnessing `sanity_three_inputs`
(`c(S) = 3`, `l(S) ≤ 1`).
-/

@[expose] public section

namespace NodeComputations

/-- The recursion of Construction 4. -/
theorem phi_eq (n : ℕ) : phi n = phiStep n (fun k _ => phi k) := by
  rw [phi]

/-- The supporting lemma for base case (E1) gives `φ(2, τ) = 0` for all `τ`. -/
theorem sanity_phi_two (τ : ℕ) : phi 2 τ = 0 := by
  rw [phi_eq]
  simp [phiStep]

/-- The edges of the structure in `𝒮_3` (Fig. 3(a)). -/
def edge3 (a b : Bool × Fin 3) : Prop :=
  a.1 = false ∧ b.1 = true ∧ a.2 ≠ b.2

instance (a b : Bool × Fin 3) : Decidable (edge3 a b) :=
  inferInstanceAs (Decidable (a.1 = false ∧ b.1 = true ∧ a.2 ≠ b.2))

theorem reach3_iff (a b : Bool × Fin 3) :
    Reach edge3 a b ↔ (a = b ∨ edge3 a b) := by
  constructor
  · intro h
    unfold Reach at h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hcd ih =>
      rcases ih with h | hac
      · subst h
        exact Or.inr hcd
      · obtain ⟨_, h2, _⟩ := hac
        obtain ⟨h1, _, _⟩ := hcd
        exact absurd (h2.symm.trans h1) (by decide)
  · intro h
    rcases h with h | h
    · subst h
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h

theorem transGen3 {a b : Bool × Fin 3} (h : Relation.TransGen edge3 a b) :
    a.1 = false ∧ b.1 = true := by
  induction h with
  | single h =>
    obtain ⟨h1, h2, _⟩ := h
    exact ⟨h1, h2⟩
  | tail _ h ih =>
    obtain ⟨_, h2, _⟩ := h
    exact ⟨ih.1, h2⟩

theorem acyclic3 (a : Bool × Fin 3) : ¬ Relation.TransGen edge3 a a := by
  intro h
  have h' := transGen3 h
  exact absurd (h'.2.symm.trans h'.1) (by decide)

theorem input3_aux : ∀ (x : Bool) (k : Fin 3),
    (∃ i : Fin 3, ((false, i) : Bool × Fin 3) = (x, k)) ↔
      ∀ (y : Bool) (l : Fin 3), ¬ edge3 (y, l) (x, k) := by
  decide

theorem output3_aux : ∀ (x : Bool) (k : Fin 3),
    (∃ j : Fin 3, ((true, j) : Bool × Fin 3) = (x, k)) ↔
      ∀ (y : Bool) (l : Fin 3), ¬ edge3 (x, k) (y, l) := by
  decide

theorem children3_aux : ∀ (j : Fin 3) (x : Bool) (k : Fin 3),
    edge3 (x, k) (true, j) ↔
      (((x, k) : Bool × Fin 3) = (false, j + 1) ∨
        ((x, k) : Bool × Fin 3) = (false, j + 2)) := by
  decide

theorem children3_ne : ∀ j : Fin 3,
    ((false, j + 1) : Bool × Fin 3) ≠ (false, j + 2) := by
  decide

theorem leaves3_aux : ∀ i j : Fin 3,
    (((false, i) : Bool × Fin 3) = (true, j) ∨
      edge3 (false, i) (true, j)) ↔ i ≠ j := by
  decide

set_option maxRecDepth 10000 in
theorem subtree3_aux : ∀ (x : Bool) (j : Fin 3) (y : Bool) (k : Fin 3),
    (∀ i : Fin 3,
      (((false, i) : Bool × Fin 3) = (x, j) ∨ edge3 (false, i) (x, j)) ↔
      (((false, i) : Bool × Fin 3) = (y, k) ∨ edge3 (false, i) (y, k))) →
    ((x, j) : Bool × Fin 3) = (y, k) := by
  decide

theorem children3 (c : Bool × Fin 3) :
    (∀ b, ¬ edge3 b c) ∨
      ∃ u v : Bool × Fin 3, u ≠ v ∧
        ∀ b, edge3 b c ↔ (b = u ∨ b = v) := by
  obtain ⟨x, j⟩ := c
  cases x with
  | false =>
    left
    intro b hb
    obtain ⟨_, h, _⟩ := hb
    simp at h
  | true =>
    right
    exact ⟨(false, j + 1), (false, j + 2), children3_ne j,
      fun b => children3_aux j b.1 b.2⟩

theorem isDBT3 (a : Bool × Fin 3) : IsDBT edge3 a := by
  refine ⟨?_, fun c _ => children3 c⟩
  intro b hb hne
  have hba : edge3 b a := ((reach3_iff b a).1 hb).resolve_left hne
  refine ⟨a, ⟨hba, (reach3_iff a a).2 (Or.inl rfl)⟩, ?_⟩
  intro d hd
  obtain ⟨hbd, hda⟩ := hd
  rcases (reach3_iff d a).1 hda with h | h
  · exact h
  · obtain ⟨_, h2, _⟩ := hbd
    obtain ⟨h1, _, _⟩ := h
    exact absurd (h2.symm.trans h1) (by decide)

theorem subtree3 (a b : Bool × Fin 3)
    (h : SameSubtree edge3 (fun i : Fin 3 => ((false, i) : Bool × Fin 3))
      a b) : a = b := by
  obtain ⟨x, j⟩ := a
  obtain ⟨y, k⟩ := b
  obtain ⟨f, _, hl⟩ := h
  have key : ∀ i : Fin 3,
      Reach edge3 (false, i) (x, j) ↔ Reach edge3 (false, i) (y, k) := by
    intro i
    constructor
    · intro hi
      have h1 : (f ⟨(false, i), hi⟩).1 = (false, i) :=
        (hl ⟨(false, i), hi⟩ i).1 rfl
      have h2 : Reach edge3 (f ⟨(false, i), hi⟩).1 (y, k) :=
        (f ⟨(false, i), hi⟩).2
      rw [h1] at h2
      exact h2
    · intro hi
      have h1 : (f.symm ⟨(false, i), hi⟩).1 = (false, i) :=
        (hl (f.symm ⟨(false, i), hi⟩) i).2
          (congrArg Subtype.val (f.apply_symm_apply ⟨(false, i), hi⟩))
      have h2 : Reach edge3 (f.symm ⟨(false, i), hi⟩).1 (x, j) :=
        (f.symm ⟨(false, i), hi⟩).2
      rw [h1] at h2
      exact h2
  exact subtree3_aux x j y k fun i =>
    ((reach3_iff (false, i) (x, j)).symm.trans (key i)).trans
      (reach3_iff (false, i) (y, k))

/-- The structure of Fig. 3(a), the forward-backward structure for `n = 3`. -/
def structure3 : ComputationStructure 3 (Bool × Fin 3) where
  edge := edge3
  input := fun i => (false, i)
  output := fun j => (true, j)
  finite := inferInstance
  input_injective := by
    intro i j h
    exact congrArg Prod.snd h
  output_injective := by
    intro i j h
    exact congrArg Prod.snd h
  acyclic := acyclic3
  mem_input_iff := fun a => (input3_aux a.1 a.2).trans
    ⟨fun h b => h b.1 b.2, fun h y l => h (y, l)⟩
  isDBT := isDBT3
  subtree_unique := subtree3
  mem_output_iff := fun a => (output3_aux a.1 a.2).trans
    ⟨fun h b => h b.1 b.2, fun h y l => h (y, l)⟩
  output_leaves := fun i j =>
    (reach3_iff (false, i) (true, j)).trans (leaves3_aux i j)

/-- The computation nodes of `structure3` are `y_0, y_1, y_2` in Lean
(`y_1, y_2, y_3` in the one-based indexing of He, Cai, and Zhou). -/
def computationNodes3 :
    {v : Bool × Fin 3 // ∀ i : Fin 3, ((false, i) : Bool × Fin 3) ≠ v} ≃
      Fin 3 where
  toFun v := v.1.2
  invFun j := ⟨(true, j), fun i h => by simp at h⟩
  left_inv := by
    intro v
    obtain ⟨⟨x, j⟩, h⟩ := v
    cases x with
    | false => exact (h j rfl).elim
    | true => rfl
  right_inv := fun _ => rfl

theorem complexity3 : structure3.complexity = 3 := by
  have h : Nat.card (Fin 3) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact (Nat.card_congr computationNodes3).trans h

theorem latency3 : structure3.latency ≤ 1 := by
  unfold ComputationStructure.latency
  apply csSup_le'
  intro k hk
  obtain ⟨p, _, hp⟩ := hk
  by_contra hlt
  have h0 : 0 < k := by omega
  have h1 : 1 < k := by omega
  have e0 : edge3 (p (Fin.castSucc ⟨0, h0⟩)) (p (Fin.succ ⟨0, h0⟩)) :=
    hp ⟨0, h0⟩
  have e1 : edge3 (p (Fin.castSucc ⟨1, h1⟩)) (p (Fin.succ ⟨1, h1⟩)) :=
    hp ⟨1, h1⟩
  have same : (Fin.succ ⟨0, h0⟩ : Fin (k + 1)) = Fin.castSucc ⟨1, h1⟩ :=
    Fin.ext rfl
  obtain ⟨_, a2, _⟩ := e0
  obtain ⟨b1, _, _⟩ := e1
  rw [same] at a2
  exact absurd (a2.symm.trans b1) (by decide)

/-- The example in Fig. 3(a) witnesses that `𝒮_3` contains a structure of complexity
`3 = 3 * 3 - 6` and latency at most `1`. -/
theorem sanity_three_inputs :
    ∃ (V : Type) (S : ComputationStructure 3 V),
      S.latency ≤ 1 ∧ S.complexity = 3 :=
  ⟨Bool × Fin 3, structure3, latency3, complexity3⟩

end NodeComputations
