/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import BondyThree

/-!
# Solution

Proves the declaration stated in `Challenge.lean` from `OMA.solution` in `BondyThree/Proof.lean`.
-/

public section

open SimpleGraph

namespace Arxiv.«2606.03696»
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bondy_conjecture.variants.three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 3) (hd : ((Fintype.card V : ℝ) + 6) / 4 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 3 := by
  intros
  apply OMA.solution <;> assumption


end Arxiv.«2606.03696»
