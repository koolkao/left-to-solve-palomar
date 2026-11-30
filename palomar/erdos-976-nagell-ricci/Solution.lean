/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import NagellRicci

/-!
# Solution

Proves the declaration stated in `Challenge.lean` from `OMA.solution` in `NagellRicci/Proof.lean`.
-/

public section

open Filter Asymptotics Polynomial

namespace Erdos976

theorem erdos_976.variants.nagell_ricci (f : ℤ[X]) (hf : Irreducible f)
    (hd : 2 ≤ f.natDegree) :
    (fun n : ℕ ↦ (n : ℝ) * Real.log n) =O[atTop] fun n ↦ (F f n : ℝ) := by
  intros
  apply OMA.solution <;> assumption


end Erdos976
