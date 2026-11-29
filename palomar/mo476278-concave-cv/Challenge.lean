/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import Mathlib

/-!
# A standardized-gap inequality for concave functions (MathOverflow 476278)

Question (Alireza Bakhtiari, MathOverflow 476278, 2024; CC BY-SA 4.0). Let `f : ℝ → ℝ₊` be concave,
non-decreasing and positive, and let `X` be supported on `0 ≤ x₁ ≤ … ≤ xₙ`. Is
`(f(xₙ) − E f(X)) / sd f(X) ≤ (xₙ − E X) / sd X`?

Answer (<https://github.com/koolkao/mo476278-concave-cv>): yes. For non-decreasing `f` this is known from the
Lorenz-order theory of inequality-accentuating transformations (Fellman 1976, Jakobsson 1976, Kakwani 1977);
the source gives an elementary proof that needs no monotonicity.

The law of `X` is given by weights `p i ≥ 0` with `∑ p i = 1` on finitely many points `x i`; expectations and
standard deviations are written out as finite sums (population standard deviation,
`sd Z = √(∑ p i (Z i − E Z)²)`). Real division is Lean's (`x / 0 = 0`), so no positive-variance hypothesis is
needed: when a variance vanishes the corresponding side is `0` and the inequality is still asserted.
When `sd X = 0` every point of positive weight is the same, so `sd f(X) = 0` too and both sides are `0`.
Only finitely supported laws are stated; laws with infinite support and the equality case of the source are not.

As quoted, `f` is concave on all of `ℝ` and positive; but a concave function on `ℝ` that is bounded below is
constant, so then `sd f(X) = 0` always. `as_asked` therefore reads the hypotheses on `[0, ∞)`, where the values of
`X` lie (the half-line version, which has non-constant examples such as `√t + 1`), and assumes `f ≥ 0` there
(weaker than `f > 0`; adding a constant to `f` changes neither side).
-/

@[expose] public section

namespace MO476278Check

open Finset

/-- General form: any `f` concave on a set `s` containing `M` and the points (for instance an interval, or
`[0, ∞)`, so `as_asked` is a special case), any finitely supported `X`, any upper bound `M` of its values
(monotonicity, positivity and `M ∈ supp X` are not assumed). -/
theorem general (n : ℕ) (x p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (M : ℝ)
    (hM : ∀ i, x i ≤ M) (s : Set ℝ) (f : ℝ → ℝ) (hf : ConcaveOn ℝ s f) (hMs : M ∈ s)
    (hxs : ∀ i, x i ∈ s) :
    (f M - ∑ i, p i * f (x i)) / Real.sqrt (∑ i, p i * (f (x i) - ∑ j, p j * f (x j)) ^ 2) ≤
      (M - ∑ i, p i * x i) / Real.sqrt (∑ i, p i * (x i - ∑ j, p j * x j) ^ 2) := by
  sorry

/-- **MathOverflow 476278, answered yes** (half-line version): points `0 ≤ x₀ ≤ … ≤ xₙ` (`n + 1` of them), `f`
concave, non-decreasing and non-negative on `[0, ∞)`, `M = xₙ`. -/
theorem as_asked (n : ℕ) (x : Fin (n + 1) → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hmono : Monotone x)
    (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) (hfm : MonotoneOn f (Set.Ici 0))
    (hfnonneg : ∀ t, 0 ≤ t → 0 ≤ f t) :
    (f (x (Fin.last n)) - ∑ i, p i * f (x i)) /
        Real.sqrt (∑ i, p i * (f (x i) - ∑ j, p j * f (x j)) ^ 2) ≤
      (x (Fin.last n) - ∑ i, p i * x i) / Real.sqrt (∑ i, p i * (x i - ∑ j, p j * x j) ^ 2) := by
  sorry

end MO476278Check
