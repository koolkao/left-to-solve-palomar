/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import KacRealRoots

/-!
# Solution

Proves the declaration stated in `Challenge.lean` from `OMA.solution` in `KacRealRoots/Proof.lean`.
-/

public section

open MeasureTheory Filter
open scoped ProbabilityTheory Topology Real

/- In `Challenge.lean` (as in formal-conjectures) the `variable {k : Type*} … (Ω : Type*)` line takes the
universe names `u_1`, `u_2`, so the theorem's own `Type*` becomes `u_3`. Comparator compares universe parameter
names, so the universe is named explicitly here. -/
universe u_3

namespace Erdos522

theorem erdos_522.variants.number_real_roots : ∃ p o : ℕ → ℝ,
    atTop.Tendsto o (𝓝 0) ∧ atTop.Tendsto p (𝓝 0) ∧
    ∀ (Ω : Type u_3) [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
      (n : ℕ) (hn : 2 ≤ n) (f : KacCoefficients ({-1, 1} : Set ℝ) Ω),
      (ℙ {ω | |(f.roots n ω).card / (n : ℝ).log - 2 / π| ≥ o n}).toReal ≤ p n := by
  exact OMA.solution


end Erdos522
