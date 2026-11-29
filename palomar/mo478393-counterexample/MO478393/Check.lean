/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/mo478393-counterexample (v1.0.0, commit
496015c198de75cc5c4edc75723b6469d0ad43d1, file Check.lean) to Lean v4.36.0 and the module system.
-/
module

public import Mathlib

/-!
# Independent check: MathOverflow 478393 restated from the question text

Question (MathOverflow 478393, "Inequality involving random vectors and absolute values", asked by Alireza
Bakhtiari on 7 September 2024; CC BY-SA 4.0):

> Let 𝕏, 𝕐 ⊂ ℝ^d be finite sets. Suppose random vectors X ∈ 𝕏 and Y ∈ 𝕐 are sampled according to a joint
> distribution P_XY. Additionally, define a random vector Ŷ, which has the same marginal distribution as Y, but
> is independent of X. [...] I think the following inequality also holds:
>   E[ |XᵀY| − E[|XᵀŶ| | X] ]² ≤ d · E[ (|XᵀŶ| − E[|XᵀŶ| | X])² ],
> but I can't prove it, so I'm looking for a proof!

This file does not use the definitions of `MO478393.lean` (here `MO478393/Proof.lean`). It models the question directly with random
variables on a finite probability space:

* `Ω = Fin n` with probability weights `w`, and random vectors `X Y : Ω → (Fin d → ℝ)`. Their ranges are finite
  subsets 𝕏, 𝕐 of ℝ^d, and `(X, Y)` has some joint law; every finite joint law arises this way.
* The independent copy is built on the product space `Ω × Ω` with weights `w ω * w ω'`: there
  `X(ω, ω') = X ω`, `Y(ω, ω') = Y ω` and `Ŷ(ω, ω') = Y ω'`. So `Ŷ` has the law of `Y` and is independent of `X`.
* `XᵀY` is the dot product `X ⬝ᵥ Y` (`dotProduct`).
* `condE M ω` is the elementary conditional expectation `E[|XᵀŶ| | X]` on the product space, evaluated at a
  point where `X = X ω`: the average of `|XᵀŶ|` over the event `{X = X ω}`.
* `lhs` is `(E[|XᵀY| − E[|XᵀŶ| | X]])²` (square outside the expectation, as typeset in the question) and
  `rhs` is `d · E[(|XᵀŶ| − E[|XᵀŶ| | X])²]`, both as expectations over `Ω × Ω`.

`not_conjecture` refutes the universally quantified inequality with the d = 2 law `X` uniform on
`(1,0), (1,1), (0,1), (−1,1)` and `Y = X` rotated by 90°, where `lhs = 49/64 > 11/16 = rhs`
(`lhs_ex`, `rhs_ex`). `not_conjecture_inside` refutes the reading with the square inside the outer expectation.
-/

open Finset Matrix

@[expose] public noncomputable section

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

/-- The counterexample: `X` uniform on `(1,0), (1,1), (0,1), (−1,1)`, `Y = X` rotated by 90°. -/
def ex : Model 2 4 where
  w := fun _ => 1 / 4
  X := ![![1, 0], ![1, 1], ![0, 1], ![-1, 1]]
  Y := ![![0, 1], ![-1, 1], ![-1, 0], ![-1, -1]]
  w_nonneg := fun _ => by norm_num
  w_sum := by norm_num

/-- The four values of `X` are distinct, so `{X = X ω} = {ω}`. -/
theorem ex_X_eq (a b : Fin 4) : ex.X a = ex.X b ↔ a = b := by
  constructor
  · intro h
    fin_cases a <;> fin_cases b <;> simp_all [ex, vecCons_inj] <;> norm_num at h
  · rintro rfl; rfl

/-- `E[|XᵀŶ| | X]` at the four atoms: `3/4, 1, 3/4, 1`. -/
theorem condE_ex : condE ex = ![3 / 4, 1, 3 / 4, 1] := by
  funext ω
  unfold condE
  simp only [ex_X_eq]
  fin_cases ω <;> simp [ex, Fin.sum_univ_four, Fin.sum_univ_two, dotProduct] <;> norm_num

theorem lhs_ex : lhs ex = 49 / 64 := by
  rw [lhs, condE_ex]
  simp [ex, Fin.sum_univ_four, Fin.sum_univ_two, dotProduct]
  norm_num

theorem rhs_ex : rhs ex = 11 / 16 := by
  rw [rhs, condE_ex]
  simp [ex, Fin.sum_univ_four, Fin.sum_univ_two, dotProduct]
  norm_num

theorem lhsInside_ex : lhsInside ex = 25 / 32 := by
  rw [lhsInside, condE_ex]
  simp [ex, Fin.sum_univ_four, Fin.sum_univ_two, dotProduct]
  norm_num

/-- The answer: the conjectured inequality is false. -/
theorem not_conjecture : ¬ Conjecture := by
  intro h
  have := h 2 4 ex
  rw [lhs_ex, rhs_ex] at this
  norm_num at this

/-- The square-inside reading is false as well. -/
theorem not_conjecture_inside : ¬ ConjectureInside := by
  intro h
  have := h 2 4 ex
  rw [lhsInside_ex, rhs_ex] at this
  norm_num at this

/-- The counterexample in dimension `d = 2` (added in this port): some finite law in `ℝ²` violates the
inequality as typeset (square outside), and the square-inside reading as well. -/
theorem exists_counterexample_two :
    ∃ (n : ℕ) (M : Model 2 n), rhs M < lhs M ∧ rhs M < lhsInside M :=
  ⟨4, ex, by rw [lhs_ex, rhs_ex, lhsInside_ex]; norm_num⟩

end MO478393Check

end

