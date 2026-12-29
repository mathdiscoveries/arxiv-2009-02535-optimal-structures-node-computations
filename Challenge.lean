/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Palomar Challenge: Refutation of Conjecture 1 on Optimal Structures for Node Computations

Specification of all definitions and the 3 compared theorems refuting Conjecture 1 (eq. (4),
minimizing over all structures in `𝒮_n` of latency at most `τ`) of X. He, K. Cai, and L. Zhou,
*A Class of Optimal Structures for Node Computations in Message Passing Algorithms*
(`arXiv:2009.02535v3`, p. 8). Definitions are byte-identical to `NodeComputations/Defs.lean`.
-/

@[expose] public section

namespace NodeComputations

open scoped BigOperators

/-! ## Graphs and subtrees (Section II) -/

/-- `Reach edge b a` is the paper's `b ⇝ a`: there is a directed path, possibly
of length zero, from `b` to `a`. -/
def Reach {V : Type} (edge : V → V → Prop) (b a : V) : Prop :=
  Relation.ReflTransGen edge b a

/-- `E(a, G)` is a directed binary tree rooted at `a`.

The nodes of `E(a, G)` are the `b` with `b ⇝ a`, and its edges are the edges of
`G` that enter such nodes. The first clause says that each node other than the
root has exactly one parent in `E(a, G)`. The second says that each node has
zero or two children; all edges of `G` entering a node of `E(a, G)` belong to
`E(a, G)`. Acyclicity is a separate field of `ComputationStructure`. -/
def IsDBT {V : Type} (edge : V → V → Prop) (a : V) : Prop :=
  (∀ b, Reach edge b a → b ≠ a → ∃! c, edge b c ∧ Reach edge c a) ∧
  (∀ c, Reach edge c a →
    (∀ b, ¬ edge b c) ∨
      ∃ u v : V, u ≠ v ∧ ∀ b, edge b c ↔ (b = u ∨ b = v))

/-- `E(a, S) = E(b, S)` as partially unlabelled graphs: a bijection of their
nodes that preserves edges and the input labels. -/
def SameSubtree {n : ℕ} {V : Type} (edge : V → V → Prop)
    (input : Fin n → V) (a b : V) : Prop :=
  ∃ f : {c : V // Reach edge c a} ≃ {c : V // Reach edge c b},
    (∀ c d, edge c.1 d.1 ↔ edge (f c).1 (f d).1) ∧
    (∀ c i, c.1 = input i ↔ (f c).1 = input i)

/-! ## Structures used for computing `y` (Definitions 1, 2 and 3) -/

/-- The set `𝒮_n` (Definitions 1 and 2), on the node type `V`.
`input j` is the node `x_j` and `output j` is the node `y_j`. -/
structure ComputationStructure (n : ℕ) (V : Type) where
  /-- The directed edges. -/
  edge : V → V → Prop
  /-- The input nodes `x_j`. -/
  input : Fin n → V
  /-- The output nodes `y_j`. -/
  output : Fin n → V
  /-- The graph is finite. -/
  finite : Finite V
  /-- The `n` input nodes are different. -/
  input_injective : Function.Injective input
  /-- The `n` output nodes are different. -/
  output_injective : Function.Injective output
  /-- The graph is acyclic (and has no self-loop). -/
  acyclic : ∀ a, ¬ Relation.TransGen edge a a
  /-- Definition 1, first property: `a ∈ X` iff `a` has no incoming edge. -/
  mem_input_iff : ∀ a, (∃ i, input i = a) ↔ ∀ b, ¬ edge b a
  /-- Definition 1, second property: every `E(a, S)` is a DBT. -/
  isDBT : ∀ a, IsDBT edge a
  /-- Definition 1, third property: different nodes have different subtrees. -/
  subtree_unique : ∀ a b, SameSubtree edge input a b → a = b
  /-- Definition 2: the nodes with no outgoing edge are exactly `Y`. -/
  mem_output_iff : ∀ a, (∃ j, output j = a) ↔ ∀ b, ¬ edge a b
  /-- Definition 2: `E(y_j, S)` has leaves `X \ {x_j}`. -/
  output_leaves : ∀ i j, Reach edge (input i) (output j) ↔ i ≠ j

/-- The complexity `c(S)`: the number of computation nodes, that is, of nodes
that are not input nodes. -/
noncomputable def ComputationStructure.complexity {n : ℕ} {V : Type}
    (S : ComputationStructure n V) : ℕ :=
  Nat.card {v : V // ∀ i, S.input i ≠ v}

/-- The latency `l(S)` is the supremum of the lengths of simple directed paths.
These lengths are bounded because `V` is finite. When `V` is nonempty (in particular
when `n ≥ 1`), a path of length zero exists, so the supremum is a maximum. -/
noncomputable def ComputationStructure.latency {n : ℕ} {V : Type}
    (S : ComputationStructure n V) : ℕ :=
  sSup {k : ℕ | ∃ p : Fin (k + 1) → V, Function.Injective p ∧
    ∀ i : Fin k, S.edge (p i.castSucc) (p i.succ)}

/-! ## Construction 4 and its complexity `φ(n, τ)` -/

/-- `d_n^min - 1 = δ + ⌈log (n - 2^δ)⌉` with `δ = ⌊log (n / 2)⌋` (Lemma 3 and
Theorem 4), for `n ≥ 3`. -/
def complexityOptimalLatency (n : ℕ) : ℕ :=
  Nat.log 2 (n / 2) + Nat.clog 2 (n - 2 ^ Nat.log 2 (n / 2))

/-- One step of Construction 4: the complexity of `S_{n,τ}` in terms of the
complexities `smaller k _ t` of `S_{k,t}` for `k < n`. The value `⊤` means
that the structure does not exist. -/
noncomputable def phiStep (n : ℕ)
    (smaller : (k : ℕ) → k < n → ℕ → ℕ∞) (τ : ℕ) : ℕ∞ :=
  -- (E1)
  if n = 2 then 0
  -- (E2), Construction 1: a complexity-optimal structure
  else if complexityOptimalLatency n ≤ τ then ((3 * n - 6 : ℕ) : ℕ∞)
  -- (E3)
  else if τ < Nat.clog 2 (n - 1) then ⊤
  -- (E4), Construction 2
  else if 2 ^ τ = n - 1 then ((n * τ : ℕ) : ℕ∞)
  -- (E5), Construction 3
  else sInf {c : ℕ∞ |
    ∃ (m : ℕ) (N t : Fin (m + 1) → ℕ) (hN : ∀ i, N i < n),
      1 ≤ m ∧ m ≤ n - 1 ∧ m ≤ N 0 ∧
      (∑ i, N i) = n + m ∧ (∀ i, 2 ≤ N i) ∧
      (∀ i, smaller (N i) (hN i) (t i) ≠ ⊤) ∧
      (∀ i : Fin m,
        Nat.clog 2 (N i.succ) + Nat.clog 2 (N 0) ≤ Nat.clog 2 n) ∧
      (∀ i : Fin m, Nat.clog 2 (N i.succ) + 1 + t 0 ≤ τ) ∧
      (∀ i : Fin m, t i.succ + 1 ≤ τ) ∧
      c = smaller (N 0) (hN 0) (t 0) +
        ∑ i : Fin m, (smaller (N i.succ) (hN i.succ) (t i.succ) +
          (N i.succ : ℕ∞) + 1)}

/-- `φ(n, τ) = c(S_{n,τ})`, the complexity of the structure returned by
Construction 4, or `⊤` if that structure does not exist. -/
noncomputable def phi (n : ℕ) : ℕ → ℕ∞ :=
  phiStep n (fun k hk => phi k)
termination_by n
decreasing_by exact hk

/-- Theorem 1 (Explicit `(13, 4)` counterexample structure): `𝒮_13` contains an explicit
56-node binary DAG with latency at most `4` and complexity `43`. (Eq. (4) minimizes
over all structures of latency at most `τ`; this theorem does not formalize or settle
the smaller class with `π(S) = ⌈log₂ n⌉`.) -/
theorem exists_structure_thirteen_latency_four :
    ∃ (V : Type) (S : ComputationStructure 13 V),
      S.latency ≤ 4 ∧ S.complexity = 43 := by
  sorry

/-- Theorem 2 (Exact Construction 4 value at `(13, 4)`): `φ(13, 4) = 45`. -/
theorem phi_thirteen_four_eq : phi 13 4 = 45 := by
  sorry

/-- Theorem 3 (Refutation of Conjecture 1 / eq. (4) of `arXiv:2009.02535v3`):
Construction 4 does not minimize complexity over all structures `S ∈ 𝒮_n` of latency
at most `τ` for all `n ≥ 2` and `τ ≥ ⌈log₂(n - 1)⌉`, witnessed by `(n, τ) = (13, 4)`
with `c(S) = 43 < 45 = φ(13, 4)`. -/
theorem not_construction_four_minimizes_complexity :
    ¬ ∀ (n τ : ℕ), 2 ≤ n → Nat.clog 2 (n - 1) ≤ τ →
      IsLeast {c : ℕ∞ | ∃ (V : Type) (S : ComputationStructure n V),
        S.latency ≤ τ ∧ c = (S.complexity : ℕ∞)} (phi n τ) := by
  sorry

end NodeComputations
