/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import Kashin

/-!
# Solution

Proves the declaration stated in `Challenge.lean` from `OMA.solution` in `Kashin/Proof.lean`.
-/

public section

open Filter Real Finset

namespace Erdos525

theorem erdos_525.variants.kashin (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ prob n fun f ↦ m f < δ) atTop (nhds 1) := by
  intros
  apply OMA.solution <;> assumption


end Erdos525
