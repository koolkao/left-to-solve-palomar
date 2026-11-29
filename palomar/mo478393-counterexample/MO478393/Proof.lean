/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/mo478393-counterexample (v1.0.0, commit
496015c198de75cc5c4edc75723b6469d0ad43d1, file MO478393.lean) to Lean v4.36.0 and the module system.
-/
module

public import Mathlib

/-!
# MathOverflow 478393 — the absolute-value inequality is false (d = 2)

For finite `𝕏 = {x i}`, `𝕐 = {y j}` in `ℝ^d`, a joint law `P i j` of `(X, Y)`, marginals `px`, `py`, and `Ŷ` an
independent copy of `Y`, the claim is
  `(E[|XᵀY| − E[|XᵀŶ| | X]])² ≤ d · E[(|XᵀŶ| − E[|XᵀŶ| | X])²]`.
Counterexample (d = 2): `X` uniform on `(1,0), (1,1), (0,1), (−1,1)` and `Y = X` rotated by 90°:
LHS = 49/64 > 11/16 = RHS.
-/

@[expose] public section

namespace MO478393

open Finset

/-- The claim of MO 478393 for given data (`c i = E[|XᵀŶ| | X = x i]`). -/
def Claim (d k m : ℕ) (x : Fin k → Fin d → ℝ) (y : Fin m → Fin d → ℝ) (P : Fin k → Fin m → ℝ) : Prop :=
  let px : Fin k → ℝ := fun i => ∑ j, P i j
  let py : Fin m → ℝ := fun j => ∑ i, P i j
  let g : Fin k → Fin m → ℝ := fun i j => |∑ a, x i a * y j a|
  let c : Fin k → ℝ := fun i => ∑ j, py j * g i j
  (∑ i, ∑ j, P i j * (g i j - c i)) ^ 2 ≤ (d : ℝ) * ∑ i, px i * ∑ j, py j * (g i j - c i) ^ 2

/-- The question's inequality, universally quantified (as the OP conjectures it). -/
def Conjecture : Prop :=
  ∀ (d k m : ℕ) (x : Fin k → Fin d → ℝ) (y : Fin m → Fin d → ℝ) (P : Fin k → Fin m → ℝ),
    (∀ i j, 0 ≤ P i j) → ∑ i, ∑ j, P i j = 1 → Claim d k m x y P

noncomputable def xs : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![1, 1], ![0, 1], ![-1, 1]]
noncomputable def ys : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![-1, 1], ![-1, 0], ![-1, -1]]
noncomputable def Ps : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 4, 0, 0, 0], ![0, 1 / 4, 0, 0], ![0, 0, 1 / 4, 0], ![0, 0, 0, 1 / 4]]

theorem not_claim : ¬ Claim 2 4 4 xs ys Ps := by
  simp [Claim, xs, ys, Ps, Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num

theorem disproof : ¬ Conjecture := by
  intro h
  apply not_claim
  apply h
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Ps]
  · simp [Ps, Fin.sum_univ_four]
    norm_num

end MO478393
