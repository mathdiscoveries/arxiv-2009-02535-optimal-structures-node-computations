/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NodeComputations.Defs

/-!
# Explicit `(13, 4)` Counterexample Structure in `𝒮_13`

Constructs an explicit `ComputationStructure 13 (Fin 56)` (`structure13`) with 13 inputs,
43 computation nodes (`complexity = 43`), and latency at most `4` (`latency ≤ 4`),
partitioning inputs `0..11` into three blocks of size 4 and sharing input `x_12` across
all three blocks via optimal `S_{5, 3}` subgraphs (`3 * 9 + 3 + 13 = 43` gates).
-/

@[expose] public section

namespace NodeComputations

def children13 (v : Fin 56) : Option (Fin 56 × Fin 56) :=
  match v.val with
  | 13 => some (⟨0, by omega⟩, ⟨1, by omega⟩)
  | 14 => some (⟨2, by omega⟩, ⟨3, by omega⟩)
  | 15 => some (⟨13, by omega⟩, ⟨14, by omega⟩)
  | 16 => some (⟨13, by omega⟩, ⟨12, by omega⟩)
  | 17 => some (⟨12, by omega⟩, ⟨14, by omega⟩)
  | 18 => some (⟨1, by omega⟩, ⟨17, by omega⟩)
  | 19 => some (⟨0, by omega⟩, ⟨17, by omega⟩)
  | 20 => some (⟨16, by omega⟩, ⟨3, by omega⟩)
  | 21 => some (⟨16, by omega⟩, ⟨2, by omega⟩)
  | 22 => some (⟨4, by omega⟩, ⟨5, by omega⟩)
  | 23 => some (⟨6, by omega⟩, ⟨7, by omega⟩)
  | 24 => some (⟨22, by omega⟩, ⟨23, by omega⟩)
  | 25 => some (⟨22, by omega⟩, ⟨12, by omega⟩)
  | 26 => some (⟨12, by omega⟩, ⟨23, by omega⟩)
  | 27 => some (⟨5, by omega⟩, ⟨26, by omega⟩)
  | 28 => some (⟨4, by omega⟩, ⟨26, by omega⟩)
  | 29 => some (⟨25, by omega⟩, ⟨7, by omega⟩)
  | 30 => some (⟨25, by omega⟩, ⟨6, by omega⟩)
  | 31 => some (⟨8, by omega⟩, ⟨9, by omega⟩)
  | 32 => some (⟨10, by omega⟩, ⟨11, by omega⟩)
  | 33 => some (⟨31, by omega⟩, ⟨32, by omega⟩)
  | 34 => some (⟨31, by omega⟩, ⟨12, by omega⟩)
  | 35 => some (⟨12, by omega⟩, ⟨32, by omega⟩)
  | 36 => some (⟨9, by omega⟩, ⟨35, by omega⟩)
  | 37 => some (⟨8, by omega⟩, ⟨35, by omega⟩)
  | 38 => some (⟨34, by omega⟩, ⟨11, by omega⟩)
  | 39 => some (⟨34, by omega⟩, ⟨10, by omega⟩)
  | 40 => some (⟨15, by omega⟩, ⟨24, by omega⟩)
  | 41 => some (⟨15, by omega⟩, ⟨33, by omega⟩)
  | 42 => some (⟨24, by omega⟩, ⟨33, by omega⟩)
  | 43 => some (⟨42, by omega⟩, ⟨18, by omega⟩)
  | 44 => some (⟨42, by omega⟩, ⟨19, by omega⟩)
  | 45 => some (⟨42, by omega⟩, ⟨20, by omega⟩)
  | 46 => some (⟨42, by omega⟩, ⟨21, by omega⟩)
  | 47 => some (⟨41, by omega⟩, ⟨27, by omega⟩)
  | 48 => some (⟨41, by omega⟩, ⟨28, by omega⟩)
  | 49 => some (⟨41, by omega⟩, ⟨29, by omega⟩)
  | 50 => some (⟨41, by omega⟩, ⟨30, by omega⟩)
  | 51 => some (⟨40, by omega⟩, ⟨36, by omega⟩)
  | 52 => some (⟨40, by omega⟩, ⟨37, by omega⟩)
  | 53 => some (⟨40, by omega⟩, ⟨38, by omega⟩)
  | 54 => some (⟨40, by omega⟩, ⟨39, by omega⟩)
  | 55 => some (⟨40, by omega⟩, ⟨33, by omega⟩)
  | _ => none

def level13 (v : Fin 56) : ℕ :=
  match v.val with
  | 13 => 1 | 14 => 1 | 15 => 2 | 16 => 2 | 17 => 2
  | 18 => 3 | 19 => 3 | 20 => 3 | 21 => 3
  | 22 => 1 | 23 => 1 | 24 => 2 | 25 => 2 | 26 => 2
  | 27 => 3 | 28 => 3 | 29 => 3 | 30 => 3
  | 31 => 1 | 32 => 1 | 33 => 2 | 34 => 2 | 35 => 2
  | 36 => 3 | 37 => 3 | 38 => 3 | 39 => 3
  | 40 => 3 | 41 => 3 | 42 => 3
  | 43 => 4 | 44 => 4 | 45 => 4 | 46 => 4 | 47 => 4
  | 48 => 4 | 49 => 4 | 50 => 4 | 51 => 4 | 52 => 4
  | 53 => 4 | 54 => 4 | 55 => 4
  | _ => 0

def leaves13 (v : Fin 56) : ℕ :=
  match v.val with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096
  | 13 => 3 | 14 => 12 | 15 => 15 | 16 => 4099 | 17 => 4108
  | 18 => 4110 | 19 => 4109 | 20 => 4107 | 21 => 4103
  | 22 => 48 | 23 => 192 | 24 => 240 | 25 => 4144 | 26 => 4288
  | 27 => 4320 | 28 => 4304 | 29 => 4272 | 30 => 4208
  | 31 => 768 | 32 => 3072 | 33 => 3840 | 34 => 4864 | 35 => 7168
  | 36 => 7680 | 37 => 7424 | 38 => 6912 | 39 => 5888
  | 40 => 255 | 41 => 3855 | 42 => 4080
  | 43 => 8190 | 44 => 8189 | 45 => 8187 | 46 => 8183
  | 47 => 8175 | 48 => 8159 | 49 => 8127 | 50 => 8063
  | 51 => 7935 | 52 => 7679 | 53 => 7167 | 54 => 6143
  | 55 => 4095
  | _ => 0

def outWitness13 (v : Fin 56) : Fin 56 :=
  match v.val with
  | 0 => ⟨13, by omega⟩ | 1 => ⟨13, by omega⟩ | 2 => ⟨14, by omega⟩
  | 3 => ⟨14, by omega⟩ | 4 => ⟨22, by omega⟩ | 5 => ⟨22, by omega⟩
  | 6 => ⟨23, by omega⟩ | 7 => ⟨23, by omega⟩ | 8 => ⟨31, by omega⟩
  | 9 => ⟨31, by omega⟩ | 10 => ⟨32, by omega⟩ | 11 => ⟨32, by omega⟩
  | 12 => ⟨16, by omega⟩ | 13 => ⟨15, by omega⟩ | 14 => ⟨15, by omega⟩
  | 15 => ⟨40, by omega⟩ | 16 => ⟨20, by omega⟩ | 17 => ⟨18, by omega⟩
  | 18 => ⟨43, by omega⟩ | 19 => ⟨44, by omega⟩ | 20 => ⟨45, by omega⟩
  | 21 => ⟨46, by omega⟩ | 22 => ⟨24, by omega⟩ | 23 => ⟨24, by omega⟩
  | 24 => ⟨40, by omega⟩ | 25 => ⟨29, by omega⟩ | 26 => ⟨27, by omega⟩
  | 27 => ⟨47, by omega⟩ | 28 => ⟨48, by omega⟩ | 29 => ⟨49, by omega⟩
  | 30 => ⟨50, by omega⟩ | 31 => ⟨33, by omega⟩ | 32 => ⟨33, by omega⟩
  | 33 => ⟨41, by omega⟩ | 34 => ⟨38, by omega⟩ | 35 => ⟨36, by omega⟩
  | 36 => ⟨51, by omega⟩ | 37 => ⟨52, by omega⟩ | 38 => ⟨53, by omega⟩
  | 39 => ⟨54, by omega⟩ | 40 => ⟨51, by omega⟩ | 41 => ⟨47, by omega⟩
  | 42 => ⟨43, by omega⟩
  | _ => ⟨0, by omega⟩

def sortedNode13 (i : Fin 56) : Fin 56 :=
  match i.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨13, by omega⟩
  | 3 => ⟨2, by omega⟩ | 4 => ⟨3, by omega⟩ | 5 => ⟨14, by omega⟩
  | 6 => ⟨15, by omega⟩ | 7 => ⟨4, by omega⟩ | 8 => ⟨5, by omega⟩
  | 9 => ⟨22, by omega⟩ | 10 => ⟨6, by omega⟩ | 11 => ⟨7, by omega⟩
  | 12 => ⟨23, by omega⟩ | 13 => ⟨24, by omega⟩ | 14 => ⟨40, by omega⟩
  | 15 => ⟨8, by omega⟩ | 16 => ⟨9, by omega⟩ | 17 => ⟨31, by omega⟩
  | 18 => ⟨10, by omega⟩ | 19 => ⟨11, by omega⟩ | 20 => ⟨32, by omega⟩
  | 21 => ⟨33, by omega⟩ | 22 => ⟨41, by omega⟩ | 23 => ⟨42, by omega⟩
  | 24 => ⟨55, by omega⟩ | 25 => ⟨12, by omega⟩ | 26 => ⟨16, by omega⟩
  | 27 => ⟨21, by omega⟩ | 28 => ⟨20, by omega⟩ | 29 => ⟨17, by omega⟩
  | 30 => ⟨19, by omega⟩ | 31 => ⟨18, by omega⟩ | 32 => ⟨25, by omega⟩
  | 33 => ⟨30, by omega⟩ | 34 => ⟨29, by omega⟩ | 35 => ⟨26, by omega⟩
  | 36 => ⟨28, by omega⟩ | 37 => ⟨27, by omega⟩ | 38 => ⟨34, by omega⟩
  | 39 => ⟨39, by omega⟩ | 40 => ⟨54, by omega⟩ | 41 => ⟨38, by omega⟩
  | 42 => ⟨53, by omega⟩ | 43 => ⟨35, by omega⟩ | 44 => ⟨37, by omega⟩
  | 45 => ⟨52, by omega⟩ | 46 => ⟨36, by omega⟩ | 47 => ⟨51, by omega⟩
  | 48 => ⟨50, by omega⟩ | 49 => ⟨49, by omega⟩ | 50 => ⟨48, by omega⟩
  | 51 => ⟨47, by omega⟩ | 52 => ⟨46, by omega⟩ | 53 => ⟨45, by omega⟩
  | 54 => ⟨44, by omega⟩ | 55 => ⟨43, by omega⟩
  | _ => ⟨0, by omega⟩

def rankOf13 (v : Fin 56) : Fin 56 :=
  match v.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨3, by omega⟩
  | 3 => ⟨4, by omega⟩ | 4 => ⟨7, by omega⟩ | 5 => ⟨8, by omega⟩
  | 6 => ⟨10, by omega⟩ | 7 => ⟨11, by omega⟩ | 8 => ⟨15, by omega⟩
  | 9 => ⟨16, by omega⟩ | 10 => ⟨18, by omega⟩ | 11 => ⟨19, by omega⟩
  | 12 => ⟨25, by omega⟩ | 13 => ⟨2, by omega⟩ | 14 => ⟨5, by omega⟩
  | 15 => ⟨6, by omega⟩ | 16 => ⟨26, by omega⟩ | 17 => ⟨29, by omega⟩
  | 18 => ⟨31, by omega⟩ | 19 => ⟨30, by omega⟩ | 20 => ⟨28, by omega⟩
  | 21 => ⟨27, by omega⟩ | 22 => ⟨9, by omega⟩ | 23 => ⟨12, by omega⟩
  | 24 => ⟨13, by omega⟩ | 25 => ⟨32, by omega⟩ | 26 => ⟨35, by omega⟩
  | 27 => ⟨37, by omega⟩ | 28 => ⟨36, by omega⟩ | 29 => ⟨34, by omega⟩
  | 30 => ⟨33, by omega⟩ | 31 => ⟨17, by omega⟩ | 32 => ⟨20, by omega⟩
  | 33 => ⟨21, by omega⟩ | 34 => ⟨38, by omega⟩ | 35 => ⟨43, by omega⟩
  | 36 => ⟨46, by omega⟩ | 37 => ⟨44, by omega⟩ | 38 => ⟨41, by omega⟩
  | 39 => ⟨39, by omega⟩ | 40 => ⟨14, by omega⟩ | 41 => ⟨22, by omega⟩
  | 42 => ⟨23, by omega⟩ | 43 => ⟨55, by omega⟩ | 44 => ⟨54, by omega⟩
  | 45 => ⟨53, by omega⟩ | 46 => ⟨52, by omega⟩ | 47 => ⟨51, by omega⟩
  | 48 => ⟨50, by omega⟩ | 49 => ⟨49, by omega⟩ | 50 => ⟨48, by omega⟩
  | 51 => ⟨47, by omega⟩ | 52 => ⟨45, by omega⟩ | 53 => ⟨42, by omega⟩
  | 54 => ⟨40, by omega⟩ | 55 => ⟨24, by omega⟩
  | _ => ⟨0, by omega⟩

def input13 (i : Fin 13) : Fin 56 := ⟨i.val, by omega⟩
def output13 (j : Fin 13) : Fin 56 := ⟨43 + j.val, by omega⟩

def edge13 (u v : Fin 56) : Prop :=
  match children13 v with
  | none => False
  | some (a, b) => u = a ∨ u = b

instance (u v : Fin 56) : Decidable (edge13 u v) := by
  unfold edge13
  cases children13 v with
  | none => exact isFalse id
  | some p => exact inferInstanceAs (Decidable (u = p.1 ∨ u = p.2))

theorem children13_none_iff :
    ∀ v : Fin 56, children13 v = none ↔ v.val < 13 := by
  decide

def children13_ok (v : Fin 56) : Bool :=
  match children13 v with
  | none => true
  | some (a, b) =>
      decide (a ≠ b) &&
      decide (level13 a < level13 v) &&
      decide (level13 b < level13 v) &&
      decide (a.val < 43) &&
      decide (b.val < 43) &&
      decide (leaves13 a &&& leaves13 b = 0) &&
      decide (leaves13 a ||| leaves13 b = leaves13 v)

theorem children13_ok_true : ∀ v : Fin 56, children13_ok v = true := by
  decide

theorem children13_props :
    ∀ v : Fin 56, match children13 v with
      | none => True
      | some (a, b) =>
          a ≠ b ∧
          level13 a < level13 v ∧
          level13 b < level13 v ∧
          a.val < 43 ∧
          b.val < 43 ∧
          (leaves13 a &&& leaves13 b = 0) ∧
          (leaves13 a ||| leaves13 b = leaves13 v) := by
  intro v
  have h := children13_ok_true v
  unfold children13_ok at h
  cases hc : children13 v with
  | none => trivial
  | some p =>
    rw [hc] at h
    rcases p with ⟨a, b⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem level13_le_four : ∀ v : Fin 56, level13 v ≤ 4 := by
  decide

theorem leaves13_lt_pow : ∀ v : Fin 56, leaves13 v < 2 ^ 13 := by
  decide

theorem leaves13_input : ∀ i : Fin 13, leaves13 (input13 i) = 2 ^ i.val := by
  decide

theorem leaves13_output_testBit :
    ∀ i j : Fin 13, (leaves13 (output13 j)).testBit i.val = true ↔ i ≠ j := by
  decide

theorem outWitness13_spec :
    ∀ v : Fin 56, v.val < 43 → edge13 v (outWitness13 v) := by
  decide

theorem sortedNode13_rankOf13 :
    ∀ v : Fin 56, sortedNode13 (rankOf13 v) = v := by
  decide

theorem leaves13_sorted_step :
    ∀ i : Fin 55,
      leaves13 (sortedNode13 i.castSucc) < leaves13 (sortedNode13 i.succ) := by
  decide

theorem leaves13_sorted_strictMono :
    StrictMono (fun i : Fin 56 => leaves13 (sortedNode13 i)) := by
  intro a b hab
  have h : ∀ (d : ℕ) (x : Fin 56) (hx : x.val + d + 1 < 56),
      leaves13 (sortedNode13 x) < leaves13 (sortedNode13 ⟨x.val + d + 1, hx⟩) := by
    intro d
    induction d with
    | zero =>
      intro x hx
      exact leaves13_sorted_step ⟨x.val, by omega⟩
    | succ d ih =>
      intro x hx
      have h1 := ih x (by omega)
      have h2 := leaves13_sorted_step ⟨x.val + d + 1, by omega⟩
      exact lt_trans h1 h2
  have hd : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
  have hres := h (b.val - a.val - 1) a (by omega)
  have heq : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin 56) = b :=
    Fin.ext hd
  rw [heq] at hres
  exact hres

theorem leaves13_injective : Function.Injective leaves13 := by
  intro a b hab
  have h1 : leaves13 (sortedNode13 (rankOf13 a)) =
      leaves13 (sortedNode13 (rankOf13 b)) := by
    rw [sortedNode13_rankOf13, sortedNode13_rankOf13, hab]
  have hr : rankOf13 a = rankOf13 b := leaves13_sorted_strictMono.injective h1
  calc a = sortedNode13 (rankOf13 a) := (sortedNode13_rankOf13 a).symm
    _ = sortedNode13 (rankOf13 b) := by rw [hr]
    _ = b := sortedNode13_rankOf13 b

theorem edge13_level {u v : Fin 56} (h : edge13 u v) :
    level13 u < level13 v := by
  have hp := children13_props v
  unfold edge13 at h
  cases hc : children13 v with
  | none => rw [hc] at h; exact h.elim
  | some p =>
    rw [hc] at h hp
    rcases h with rfl | rfl
    · exact hp.2.1
    · exact hp.2.2.1

theorem transGen13_level {u v : Fin 56} (h : Relation.TransGen edge13 u v) :
    level13 u < level13 v := by
  induction h with
  | single h => exact edge13_level h
  | tail _ h ih => exact lt_trans ih (edge13_level h)

theorem reach13_level {u v : Fin 56} (h : Reach edge13 u v) :
    level13 u ≤ level13 v := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans ih (le_of_lt (edge13_level h))

theorem acyclic13 (a : Fin 56) : ¬ Relation.TransGen edge13 a a := by
  intro h
  exact lt_irrefl _ (transGen13_level h)

theorem edge13_testBit {u v : Fin 56} (h : edge13 u v) (k : ℕ)
    (hu : (leaves13 u).testBit k = true) : (leaves13 v).testBit k = true := by
  have hp := children13_props v
  unfold edge13 at h
  cases hc : children13 v with
  | none => rw [hc] at h; exact h.elim
  | some p =>
    rw [hc] at h hp
    rw [← hp.2.2.2.2.2.2, Nat.testBit_or]
    rcases h with rfl | rfl
    · simp [hu]
    · simp [hu]

theorem reach13_testBit {u v : Fin 56} (h : Reach edge13 u v) (k : ℕ)
    (hu : (leaves13 u).testBit k = true) : (leaves13 v).testBit k = true := by
  induction h with
  | refl => exact hu
  | tail _ h ih => exact edge13_testBit h k ih

theorem exists_leaf_bit13 :
    ∀ (m : ℕ) (v : Fin 56), level13 v ≤ m →
      ∃ i : Fin 13, (leaves13 v).testBit i.val = true := by
  intro m
  induction m with
  | zero =>
    intro v hv
    cases hc : children13 v with
    | none =>
      have hv13 : v.val < 13 := (children13_none_iff v).1 hc
      refine ⟨⟨v.val, hv13⟩, ?_⟩
      have hli := leaves13_input ⟨v.val, hv13⟩
      have heq : input13 ⟨v.val, hv13⟩ = v := Fin.ext rfl
      rw [heq] at hli
      rw [hli, Nat.testBit_two_pow]
      simp
    | some p =>
      have hp := children13_props v
      rw [hc] at hp
      omega
  | succ m ih =>
    intro v hv
    cases hc : children13 v with
    | none =>
      have hv13 : v.val < 13 := (children13_none_iff v).1 hc
      refine ⟨⟨v.val, hv13⟩, ?_⟩
      have hli := leaves13_input ⟨v.val, hv13⟩
      have heq : input13 ⟨v.val, hv13⟩ = v := Fin.ext rfl
      rw [heq] at hli
      rw [hli, Nat.testBit_two_pow]
      simp
    | some p =>
      have hp := children13_props v
      rw [hc] at hp
      obtain ⟨i, hi⟩ := ih p.1 (by omega)
      refine ⟨i, ?_⟩
      rw [← hp.2.2.2.2.2.2, Nat.testBit_or]
      simp [hi]

theorem reach_of_testBit13 :
    ∀ (m : ℕ) (v : Fin 56) (i : Fin 13), level13 v ≤ m →
      (leaves13 v).testBit i.val = true → Reach edge13 (input13 i) v := by
  intro m
  induction m with
  | zero =>
    intro v i hv hbit
    cases hc : children13 v with
    | none =>
      have hv13 : v.val < 13 := (children13_none_iff v).1 hc
      have hli := leaves13_input ⟨v.val, hv13⟩
      have heq : input13 ⟨v.val, hv13⟩ = v := Fin.ext rfl
      rw [heq] at hli
      rw [hli, Nat.testBit_two_pow] at hbit
      have hvi : v.val = i.val := of_decide_eq_true hbit
      have : input13 i = v := Fin.ext hvi.symm
      rw [this]
      exact Relation.ReflTransGen.refl
    | some p =>
      have hp := children13_props v
      rw [hc] at hp
      omega
  | succ m ih =>
    intro v i hv hbit
    cases hc : children13 v with
    | none =>
      have hv13 : v.val < 13 := (children13_none_iff v).1 hc
      have hli := leaves13_input ⟨v.val, hv13⟩
      have heq : input13 ⟨v.val, hv13⟩ = v := Fin.ext rfl
      rw [heq] at hli
      rw [hli, Nat.testBit_two_pow] at hbit
      have hvi : v.val = i.val := of_decide_eq_true hbit
      have : input13 i = v := Fin.ext hvi.symm
      rw [this]
      exact Relation.ReflTransGen.refl
    | some p =>
      have hp := children13_props v
      rw [hc] at hp
      rw [← hp.2.2.2.2.2.2, Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with h1 | h2
      · have hr := ih p.1 i (by omega) h1
        have he : edge13 p.1 v := by unfold edge13; rw [hc]; exact Or.inl rfl
        exact Relation.ReflTransGen.tail hr he
      · have hr := ih p.2 i (by omega) h2
        have he : edge13 p.2 v := by unfold edge13; rw [hc]; exact Or.inr rfl
        exact Relation.ReflTransGen.tail hr he

theorem reach13_input_iff (i : Fin 13) (v : Fin 56) :
    Reach edge13 (input13 i) v ↔ (leaves13 v).testBit i.val = true := by
  constructor
  · intro hr
    apply reach13_testBit hr i.val
    rw [leaves13_input, Nat.testBit_two_pow]
    simp
  · intro hbit
    exact reach_of_testBit13 (level13 v) v i le_rfl hbit

theorem not_reach_both_disjoint {x a b : Fin 56}
    (hd : leaves13 a &&& leaves13 b = 0)
    (ha : Reach edge13 x a) (hb : Reach edge13 x b) : False := by
  obtain ⟨i, hi⟩ := exists_leaf_bit13 (level13 x) x le_rfl
  have hia := reach13_testBit ha i.val hi
  have hib := reach13_testBit hb i.val hi
  have hand : (leaves13 a &&& leaves13 b).testBit i.val = true := by
    rw [Nat.testBit_and, hia, hib]
    rfl
  rw [hd, Nat.zero_testBit] at hand
  exact Bool.false_ne_true hand

theorem reach13_split {b a u w : Fin 56}
    (hc : children13 a = some (u, w))
    (hr : Reach edge13 b a) (hne : b ≠ a) :
    Reach edge13 b u ∨ Reach edge13 b w := by
  cases Relation.ReflTransGen.cases_tail hr with
  | inl heq => exact absurd heq.symm hne
  | inr hex =>
    obtain ⟨p, hbp, hpa⟩ := hex
    unfold edge13 at hpa
    rw [hc] at hpa
    rcases hpa with rfl | rfl
    · exact Or.inl hbp
    · exact Or.inr hbp

theorem isDBT13_unique_parent :
    ∀ (m : ℕ) (a : Fin 56), level13 a ≤ m →
      ∀ b, Reach edge13 b a → b ≠ a → ∃! c, edge13 b c ∧ Reach edge13 c a := by
  intro m
  induction m with
  | zero =>
    intro a ha b hba hne
    cases hc : children13 a with
    | none =>
      cases Relation.ReflTransGen.cases_tail hba with
      | inl heq => exact absurd heq.symm hne
      | inr hex =>
        obtain ⟨p, _, hpa⟩ := hex
        unfold edge13 at hpa
        rw [hc] at hpa
        exact hpa.elim
    | some p =>
      have hp := children13_props a
      rw [hc] at hp
      omega
  | succ m ih =>
    intro a ha b hba hne
    cases hc : children13 a with
    | none =>
      cases Relation.ReflTransGen.cases_tail hba with
      | inl heq => exact absurd heq.symm hne
      | inr hex =>
        obtain ⟨p, _, hpa⟩ := hex
        unfold edge13 at hpa
        rw [hc] at hpa
        exact hpa.elim
    | some p =>
      rcases p with ⟨u, w⟩
      have hp := children13_props a
      rw [hc] at hp
      have hduw : leaves13 u &&& leaves13 w = 0 := hp.2.2.2.2.2.1
      have hua : edge13 u a := by unfold edge13; rw [hc]; exact Or.inl rfl
      have hwa : edge13 w a := by unfold edge13; rw [hc]; exact Or.inr rfl
      rcases reach13_split hc hba hne with hbu | hbw
      · by_cases heq : b = u
        · subst heq
          refine ⟨a, ⟨hua, Relation.ReflTransGen.refl⟩, ?_⟩
          intro c ⟨hbc, hca⟩
          by_contra hca_ne
          rcases reach13_split hc hca hca_ne with hcu | hcw
          · have h1 := edge13_level hbc
            have h2 := reach13_level hcu
            omega
          · exact not_reach_both_disjoint hduw Relation.ReflTransGen.refl
              (Relation.ReflTransGen.head hbc hcw)
        · obtain ⟨c, ⟨hbc, hcu⟩, huniq⟩ := ih u (by omega) b hbu heq
          refine ⟨c, ⟨hbc, Relation.ReflTransGen.tail hcu hua⟩, ?_⟩
          intro c' ⟨hbc', hc'a⟩
          by_cases hc'eq : c' = a
          · subst hc'eq
            unfold edge13 at hbc'
            rw [hc] at hbc'
            rcases hbc' with rfl | rfl
            · exact absurd rfl heq
            · exact (not_reach_both_disjoint hduw hbu Relation.ReflTransGen.refl).elim
          · rcases reach13_split hc hc'a hc'eq with hc'u | hc'w
            · exact huniq c' ⟨hbc', hc'u⟩
            · exact absurd
                (not_reach_both_disjoint hduw hbu (Relation.ReflTransGen.head hbc' hc'w))
                id
      · by_cases heq : b = w
        · subst heq
          refine ⟨a, ⟨hwa, Relation.ReflTransGen.refl⟩, ?_⟩
          intro c ⟨hbc, hca⟩
          by_contra hca_ne
          rcases reach13_split hc hca hca_ne with hcu | hcw
          · exact not_reach_both_disjoint hduw
              (Relation.ReflTransGen.head hbc hcu) Relation.ReflTransGen.refl
          · have h1 := edge13_level hbc
            have h2 := reach13_level hcw
            omega
        · obtain ⟨c, ⟨hbc, hcw⟩, huniq⟩ := ih w (by omega) b hbw heq
          refine ⟨c, ⟨hbc, Relation.ReflTransGen.tail hcw hwa⟩, ?_⟩
          intro c' ⟨hbc', hc'a⟩
          by_cases hc'eq : c' = a
          · subst hc'eq
            unfold edge13 at hbc'
            rw [hc] at hbc'
            rcases hbc' with rfl | rfl
            · exact (not_reach_both_disjoint hduw Relation.ReflTransGen.refl hbw).elim
            · exact absurd rfl heq
          · rcases reach13_split hc hc'a hc'eq with hc'u | hc'w
            · exact absurd
                (not_reach_both_disjoint hduw (Relation.ReflTransGen.head hbc' hc'u) hbw)
                id
            · exact huniq c' ⟨hbc', hc'w⟩

theorem isDBT13 (a : Fin 56) : IsDBT edge13 a := by
  refine ⟨isDBT13_unique_parent (level13 a) a le_rfl, ?_⟩
  intro c _
  cases hc : children13 c with
  | none =>
    left
    intro b hb
    unfold edge13 at hb
    rw [hc] at hb
    exact hb
  | some p =>
    right
    have hp := children13_props c
    rw [hc] at hp
    refine ⟨p.1, p.2, hp.1, ?_⟩
    intro b
    unfold edge13
    rw [hc]

theorem subtree13 (a b : Fin 56)
    (h : SameSubtree edge13 input13 a b) : a = b := by
  obtain ⟨f, _, hl⟩ := h
  have key : ∀ i : Fin 13,
      Reach edge13 (input13 i) a ↔ Reach edge13 (input13 i) b := by
    intro i
    constructor
    · intro hi
      have h1 : (f ⟨input13 i, hi⟩).1 = input13 i :=
        (hl ⟨input13 i, hi⟩ i).1 rfl
      have h2 : Reach edge13 (f ⟨input13 i, hi⟩).1 b := (f ⟨input13 i, hi⟩).2
      rw [h1] at h2
      exact h2
    · intro hi
      have h1 : (f.symm ⟨input13 i, hi⟩).1 = input13 i :=
        (hl (f.symm ⟨input13 i, hi⟩) i).2
          (congrArg Subtype.val (f.apply_symm_apply ⟨input13 i, hi⟩))
      have h2 : Reach edge13 (f.symm ⟨input13 i, hi⟩).1 a :=
        (f.symm ⟨input13 i, hi⟩).2
      rw [h1] at h2
      exact h2
  apply leaves13_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 13
  · have hiff := ((reach13_input_iff ⟨k, hk⟩ a).symm.trans (key ⟨k, hk⟩)).trans
      (reach13_input_iff ⟨k, hk⟩ b)
    cases ha : (leaves13 a).testBit k <;> cases hb : (leaves13 b).testBit k
    · rfl
    · exact absurd (hiff.2 hb) (by simp [ha])
    · exact absurd (hiff.1 ha) (by simp [hb])
    · rfl
  · have hpow : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have ha : (leaves13 a).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (leaves13_lt_pow a) hpow)
    have hb : (leaves13 b).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (leaves13_lt_pow b) hpow)
    rw [ha, hb]

theorem mem_input13_iff (a : Fin 56) :
    (∃ i : Fin 13, input13 i = a) ↔ ∀ b : Fin 56, ¬ edge13 b a := by
  constructor
  · rintro ⟨i, rfl⟩ b hb
    have hnone : children13 (input13 i) = none :=
      (children13_none_iff (input13 i)).2 i.isLt
    unfold edge13 at hb
    rw [hnone] at hb
    exact hb
  · intro hno
    cases hc : children13 a with
    | none =>
      have ha13 : a.val < 13 := (children13_none_iff a).1 hc
      exact ⟨⟨a.val, ha13⟩, Fin.ext rfl⟩
    | some p =>
      have he : edge13 p.1 a := by unfold edge13; rw [hc]; exact Or.inl rfl
      exact (hno p.1 he).elim

theorem mem_output13_iff (a : Fin 56) :
    (∃ j : Fin 13, output13 j = a) ↔ ∀ b : Fin 56, ¬ edge13 a b := by
  constructor
  · rintro ⟨j, rfl⟩ b hb
    have hp := children13_props b
    unfold edge13 at hb
    cases hc : children13 b with
    | none => rw [hc] at hb; exact hb
    | some p =>
      rw [hc] at hb hp
      rcases hb with h1 | h2
      · have hval := congrArg Fin.val h1
        dsimp [output13] at hval
        omega
      · have hval := congrArg Fin.val h2
        dsimp [output13] at hval
        omega
  · intro hno
    by_cases h43 : a.val < 43
    · exact (hno (outWitness13 a) (outWitness13_spec a h43)).elim
    · refine ⟨⟨a.val - 43, by omega⟩, Fin.ext ?_⟩
      dsimp [output13]
      omega

/-- Explicit 56-node computation structure in `𝒮_13` with complexity 43 and latency 4. -/
def structure13 : ComputationStructure 13 (Fin 56) where
  edge := edge13
  input := input13
  output := output13
  finite := inferInstance
  input_injective := by
    intro i j h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  output_injective := by
    intro i j h
    have hv := congrArg Fin.val h
    dsimp [output13] at hv
    exact Fin.ext (by omega)
  acyclic := acyclic13
  mem_input_iff := mem_input13_iff
  isDBT := isDBT13
  subtree_unique := subtree13
  mem_output_iff := mem_output13_iff
  output_leaves := fun i j =>
    (reach13_input_iff i (output13 j)).trans (leaves13_output_testBit i j)

def computationNodes13 :
    {v : Fin 56 // ∀ i : Fin 13, input13 i ≠ v} ≃ Fin 43 where
  toFun v := ⟨v.1.val - 13, by
    by_contra hlt
    have hv13 : v.1.val < 13 := by omega
    exact v.2 ⟨v.1.val, hv13⟩ (Fin.ext rfl)⟩
  invFun k := ⟨⟨13 + k.val, by omega⟩, fun i h => by
    have hv := congrArg Fin.val h
    dsimp [input13] at hv
    omega⟩
  left_inv := by
    intro v
    apply Subtype.ext
    apply Fin.ext
    have hv13 : 13 ≤ v.1.val := by
      by_contra hlt
      exact v.2 ⟨v.1.val, by omega⟩ (Fin.ext rfl)
    dsimp
    omega
  right_inv := by
    intro k
    apply Fin.ext
    dsimp
    omega

theorem complexity13 : structure13.complexity = 43 := by
  have h : Nat.card (Fin 43) = 43 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact (Nat.card_congr computationNodes13).trans h

theorem latency13 : structure13.latency ≤ 4 := by
  unfold ComputationStructure.latency
  apply csSup_le'
  intro k hk
  obtain ⟨p, _, hp⟩ := hk
  have hstep : ∀ (m : ℕ) (hm : m ≤ k), m ≤ level13 (p ⟨m, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have he : edge13 (p ⟨m, by omega⟩) (p ⟨m + 1, by omega⟩) := hp ⟨m, by omega⟩
      have hlt := edge13_level he
      omega
  exact le_trans (hstep k le_rfl) (level13_le_four _)

/-- Theorem 1 (Explicit `(13, 4)` counterexample structure): `𝒮_13` contains an explicit
56-node binary DAG with latency at most `4` and complexity `43`. -/
theorem exists_structure_thirteen_latency_four :
    ∃ (V : Type) (S : ComputationStructure 13 V),
      S.latency ≤ 4 ∧ S.complexity = 43 :=
  ⟨Fin 56, structure13, latency13, complexity13⟩

end NodeComputations
