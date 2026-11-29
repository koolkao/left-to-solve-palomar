/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import TaoCircularArc.Defs
public import TaoCircularArc.Coefficient
public import TaoCircularArc.GraphPolynomial
public import TaoCircularArc.ArcExtension
public import TaoCircularArc.Main
public import TaoCircularArc.ChromaticNumber

/-!
# Circular-arc graphs are chromatic-choosable (R. Tao, arXiv:2611.20947, Theorem 1.1)

A Lean proof of Rongchuan Tao's theorem: for every (finite) circular-arc graph `G`,
`χ_L(G) = χ(G)`. The mathematics is Tao's; this development is a formalization of his proof.

* `TaoCircularArc.Defs`: arcs of `ℝ / ℤ` read through `Int.fract`, circular-arc graphs, `k`-choosability.
* `TaoCircularArc.Coefficient`: an equal-size case of Schauz's coefficient formula (Tao, Lemma 3.1),
  from Mathlib's `Lagrange.coeff_eq_sum`.
* `TaoCircularArc.GraphPolynomial`: the graph-polynomial argument through Mathlib's combinatorial
  Nullstellensatz.
* `TaoCircularArc.ArcExtension`: the extension of each arc to the next start in its colour class,
  encoded as a strict minimiser of the forward distance.
* `TaoCircularArc.Main`: `CircularArcChoosability.isKChoosable_of_colorable`.
* `TaoCircularArc.ChromaticNumber`: `CircularArcChoosability.tao_theorem_1_1`, the theorem as
  `χ(G) = χ_L(G)` with arcs of `AddCircle 1` and distinct arcs, as in the paper.
-/
