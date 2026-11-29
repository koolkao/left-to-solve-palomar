/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import Mathlib

/-!
# The absolute-value inequality of MathOverflow 478393 is false (a counterexample in ℝ²)

Question (Alireza Bakhtiari, MathOverflow 478393, "Inequality involving random vectors and absolute values",
7 September 2024; CC BY-SA 4.0): for finite sets 𝕏, 𝕐 ⊂ ℝ^d, random vectors `X ∈ 𝕏`, `Y ∈ 𝕐` with some
joint law, and `Ŷ` with the law of `Y` and independent of `X`, does

  `E[ |XᵀY| − E[|XᵀŶ| | X] ]² ≤ d · E[ (|XᵀŶ| − E[|XᵀŶ| | X])² ]`

hold? Answer (<https://github.com/koolkao/mo478393-counterexample>): no. This file states only the part that
is machine-checked: a counterexample with `d = 2` (`X` uniform on `(1,0), (1,1), (0,1), (−1,1)`, `Y = X`
rotated by 90°; left side 49/64, right side 11/16). The source's paper proofs for `d ≥ 3` and of the
inequality for `d = 1` are not stated here.

Two independent formulations, both from the source repository:

* `MO478393Check` (the source's `Check.lean`): random vectors on a finite probability space `Ω = Fin n` with
  weights `w`; the independent copy lives on `Ω × Ω` (`Ŷ(ω, ω') = Y ω'`); `condE M ω` is the elementary
  conditional expectation `E[|XᵀŶ| | X]` at a point where `X = X ω` (the average of `|XᵀŶ|` over the event
  `{X = X ω}`; its denominator `P(X = X ω)` is positive whenever `w ω > 0`, and atoms with `w ω = 0` carry no
  weight in any sum); `lhs` has the square outside the expectation, as typeset, `lhsInside` inside.
* `MO478393` (the source's `MO478393.lean`): a joint probability matrix `P i j` on points `x i`, `y j`.
-/

@[expose] public noncomputable section

open Finset Matrix

namespace MO478393Check

/-- Random vectors `X, Y` in `ℝ^d` on the finite probability space `Fin n` with weights `w`. -/
structure Model (d n : ℕ) where
  w : Fin n → ℝ
  X : Fin n → Fin d → ℝ
  Y : Fin n → Fin d → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  w_sum : ∑ ω, w ω = 1

variable {d n : ℕ}

open Classical in
/-- `E[|XᵀŶ| | X]` on the product space `Ω × Ω` (where `Ŷ(ω, ω') = Y ω'`), at a point where `X = X ω`:
`E[|XᵀŶ| · 1{X = X ω}] / P(X = X ω)`. -/
def condE (M : Model d n) (ω : Fin n) : ℝ :=
  (∑ a, ∑ b, if M.X a = M.X ω then M.w a * M.w b * |M.X a ⬝ᵥ M.Y b| else 0) /
    (∑ a, ∑ b, if M.X a = M.X ω then M.w a * M.w b else 0)

/-- `(E[|XᵀY| − E[|XᵀŶ| | X]])²`, the expectation taken over `Ω × Ω`. -/
def lhs (M : Model d n) : ℝ :=
  (∑ ω, ∑ ω', M.w ω * M.w ω' * (|M.X ω ⬝ᵥ M.Y ω| - condE M ω)) ^ 2

/-- `E[(|XᵀY| − E[|XᵀŶ| | X])²]`: the reading with the square inside the outer expectation. -/
def lhsInside (M : Model d n) : ℝ :=
  ∑ ω, ∑ ω', M.w ω * M.w ω' * (|M.X ω ⬝ᵥ M.Y ω| - condE M ω) ^ 2

/-- `d · E[(|XᵀŶ| − E[|XᵀŶ| | X])²]`, the expectation taken over `Ω × Ω`. -/
def rhs (M : Model d n) : ℝ :=
  (d : ℝ) * ∑ ω, ∑ ω', M.w ω * M.w ω' * (|M.X ω ⬝ᵥ M.Y ω'| - condE M ω) ^ 2

/-- The asker's conjecture, for every dimension and every finite joint law. -/
def Conjecture : Prop := ∀ (d n : ℕ) (M : Model d n), lhs M ≤ rhs M

/-- The same with the square inside the outer expectation. -/
def ConjectureInside : Prop := ∀ (d n : ℕ) (M : Model d n), lhsInside M ≤ rhs M

/-- **MathOverflow 478393, answered no**: the conjectured inequality is false. -/
theorem not_conjecture : ¬ Conjecture := by
  sorry

/-- The square-inside reading is false as well. -/
theorem not_conjecture_inside : ¬ ConjectureInside := by
  sorry

/-- Both readings already fail in dimension `d = 2`. -/
theorem exists_counterexample_two :
    ∃ (n : ℕ) (M : Model 2 n), rhs M < lhs M ∧ rhs M < lhsInside M := by
  sorry

end MO478393Check

namespace MO478393

/-- The claim of MO 478393 for given data (`c i = E[|XᵀŶ| | X = x i]`). -/
def Claim (d k m : ℕ) (x : Fin k → Fin d → ℝ) (y : Fin m → Fin d → ℝ) (P : Fin k → Fin m → ℝ) : Prop :=
  let px : Fin k → ℝ := fun i => ∑ j, P i j
  let py : Fin m → ℝ := fun j => ∑ i, P i j
  let g : Fin k → Fin m → ℝ := fun i j => |∑ a, x i a * y j a|
  let c : Fin k → ℝ := fun i => ∑ j, py j * g i j
  (∑ i, ∑ j, P i j * (g i j - c i)) ^ 2 ≤ (d : ℝ) * ∑ i, px i * ∑ j, py j * (g i j - c i) ^ 2

/-- The question's inequality, universally quantified (as the asker conjectures it). -/
def Conjecture : Prop :=
  ∀ (d k m : ℕ) (x : Fin k → Fin d → ℝ) (y : Fin m → Fin d → ℝ) (P : Fin k → Fin m → ℝ),
    (∀ i j, 0 ≤ P i j) → ∑ i, ∑ j, P i j = 1 → Claim d k m x y P

/-- The same answer in the joint-matrix formulation. -/
theorem disproof : ¬ Conjecture := by
  sorry

end MO478393
