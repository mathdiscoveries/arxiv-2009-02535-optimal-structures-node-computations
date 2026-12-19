/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NodeComputations

/-!
# Palomar Comparator Solution Entrypoint

Re-exports all 3 compared theorems in `NodeComputations` with zero `sorry`, zero `native_decide`,
and standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/
