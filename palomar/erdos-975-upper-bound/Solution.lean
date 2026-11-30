/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import DivisorSumUpper

/-!
# Solution

Proves the declaration stated in `Challenge.lean` from `OMA.solution` in `DivisorSumUpper/Proof.lean`.
-/

public section

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

theorem erdos_975.variants.upper_bound (f : ℤ[X]) (hf : Irreducible f)
    (hf_pos : ∀ᶠ n in atTop, 1 ≤ f.eval n) : Erdos975Sum f =O[atTop] (fun x ↦ x * log x) := by
  intros
  apply OMA.solution <;> assumption


end Erdos975
