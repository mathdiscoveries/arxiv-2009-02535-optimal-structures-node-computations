/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NodeComputations.Defs
public import NodeComputations.Structure3
public import NodeComputations.Counterexample13
public import NodeComputations.PhiBound

/-!
# Optimal Structures for Message Passing Node Computations

Pure-kernel Lean 4 formalization refuting Conjecture 1 (eq. (4) over all structures `S ∈ 𝒮_n`
with latency `l(S) ≤ τ`) of X. He, K. Cai, and L. Zhou, *A Class of Optimal Structures for
Node Computations in Message Passing Algorithms* (`arXiv:2009.02535v3`), at `(n, τ) = (13, 4)`
via an explicit 56-node binary DAG of complexity `43 < 45 = φ(13, 4)`.
-/
