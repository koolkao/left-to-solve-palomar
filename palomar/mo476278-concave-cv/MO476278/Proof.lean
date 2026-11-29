/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/mo476278-concave-cv (v0.1.0, commit
2ee94dfeaa670a0976fc79c717e787fbc55f2099) to Lean v4.36.0 and the module system.
-/
module

public import Mathlib

/-!
# MathOverflow 476278

For a concave `f`, a finitely supported random variable `X` (weights `p`) and an upper bound `M` of its
values,
  (f M - E f(X)) / sd f(X) ≤ (M - E X) / sd X.
No monotonicity of `f` is needed. Lean's `x / 0 = 0` makes the statement hold with no variance hypotheses.
-/

@[expose] public section

namespace MO476278

open Finset

/-- Chord-slope monotonicity: for `u, v ≤ M`,
`((M-u)-(M-v)) * ((f M - f u)(M-v) - (f M - f v)(M-u)) ≥ 0`. -/
lemma pair_nonneg {s : Set ℝ} (f : ℝ → ℝ) (hf : ConcaveOn ℝ s f) {M u v : ℝ} (hMs : M ∈ s) (hus : u ∈ s)
    (hvs : v ∈ s) (hu : u ≤ M) (hv : v ≤ M) :
    0 ≤ ((M - u) - (M - v)) * ((f M - f u) * (M - v) - (f M - f v) * (M - u)) := by
  -- key claim for `a ≤ b ≤ M`: (f M - f b)(M - a) ≤ (M - b)(f M - f a)
  have key : ∀ a b : ℝ, a ∈ s → a ≤ b → b ≤ M → (f M - f b) * (M - a) ≤ (M - b) * (f M - f a) := by
    intro a b has hab hb
    rcases eq_or_lt_of_le (le_trans hab hb) with h | h
    · have hb' : b = M := le_antisymm hb (h ▸ hab)
      subst h; subst hb'; simp
    · have hMa : 0 < M - a := sub_pos.mpr h
      set l := (M - b) / (M - a) with hl
      have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr hb) hMa.le
      have hl1 : 0 ≤ 1 - l := by
        rw [hl, sub_nonneg, div_le_one hMa]; linarith
      have hcomb : l * a + (1 - l) * M = b := by
        rw [hl]; field_simp; ring
      have hc := hf.2 has hMs hl0 hl1 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hcomb] at hc
      -- hc : l * f a + (1 - l) * f M ≤ f b
      have : (f M - f b) ≤ l * (f M - f a) := by nlinarith
      calc (f M - f b) * (M - a) ≤ l * (f M - f a) * (M - a) :=
            mul_le_mul_of_nonneg_right this hMa.le
        _ = (M - b) * (f M - f a) := by rw [hl]; field_simp
  rcases le_total u v with huv | hvu
  · have := key u v hus huv hv
    have h1 : 0 ≤ (M - u) - (M - v) := by linarith
    have h2 : 0 ≤ (f M - f u) * (M - v) - (f M - f v) * (M - u) := by nlinarith
    exact mul_nonneg h1 h2
  · have := key v u hvs hvu hu
    have h1 : (M - u) - (M - v) ≤ 0 := by linarith
    have h2 : (f M - f u) * (M - v) - (f M - f v) * (M - u) ≤ 0 := by nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

variable {ι : Type*} [Fintype ι]

/-- Variance in the shifted form `∑ p (g - E g)^2 = ∑ p (c - g)^2 - (c - E g)^2`. -/
lemma var_shift (p g : ι → ℝ) (h1 : ∑ i, p i = 1) (c : ℝ) :
    ∑ i, p i * (g i - ∑ j, p j * g j) ^ 2 =
      ∑ i, p i * (c - g i) ^ 2 - (c - ∑ i, p i * g i) ^ 2 := by
  set m := ∑ j, p j * g j with hm
  have t1 : ∀ i, p i * (g i - m) ^ 2 = p i * g i ^ 2 - 2 * m * (p i * g i) + m ^ 2 * p i := by
    intro i; ring
  have t2 : ∀ i, p i * (c - g i) ^ 2 = c ^ 2 * p i - 2 * c * (p i * g i) + p i * g i ^ 2 := by
    intro i; ring
  simp only [t1, t2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hm, h1]
  ring

/-- The core inequality `(E W)^2 E[Y^2] ≤ (E Y)^2 E[W^2]` for `Y = M - X`, `W = f M - f X`, when `E W ≥ 0`. -/
lemma core {s : Set ℝ} (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (M : ℝ) (hM : ∀ i, x i ≤ M) (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ s f) (hMs : M ∈ s) (hxs : ∀ i, x i ∈ s) (ha : 0 ≤ ∑ i, p i * (f M - f (x i))) :
    (∑ i, p i * (f M - f (x i))) ^ 2 * ∑ i, p i * (M - x i) ^ 2 ≤
      (∑ i, p i * (M - x i)) ^ 2 * ∑ i, p i * (f M - f (x i)) ^ 2 := by
  set y : ι → ℝ := fun i => M - x i
  set w : ι → ℝ := fun i => f M - f (x i)
  set a := ∑ i, p i * w i
  set c := ∑ i, p i * y i
  set B := ∑ i, p i * (y i * w i)
  set Y2 := ∑ i, p i * y i ^ 2
  set W2 := ∑ i, p i * w i ^ 2
  -- Chebyshev: c * B ≥ a * Y2
  have cheb : a * Y2 ≤ c * B := by
    have hS : 0 ≤ ∑ i, ∑ j, p i * p j * ((y i - y j) * (w i * y j - w j * y i)) := by
      apply sum_nonneg; intro i _; apply sum_nonneg; intro j _
      exact mul_nonneg (mul_nonneg (hp i) (hp j)) (pair_nonneg f hf hMs (hxs i) (hxs j) (hM i) (hM j))
    have hT : ∑ i, ∑ j, p i * p j * ((y i - y j) * (w i * y j - w j * y i)) =
        2 * (c * B - a * Y2) := by
      have hsplit : ∀ i j, p i * p j * ((y i - y j) * (w i * y j - w j * y i)) =
          p i * p j * (y i * (y j * w j) - w i * y j ^ 2) +
          p j * p i * (y j * (y i * w i) - w j * y i ^ 2) := by intro i j; ring
      simp only [hsplit, sum_add_distrib]
      rw [sum_comm (f := fun i j => p j * p i * (y j * (y i * w i) - w j * y i ^ 2))]
      have hcB : c * B - a * Y2 = ∑ i, ∑ j, p i * p j * (y i * (y j * w j) - w i * y j ^ 2) := by
        simp only [c, B, a, Y2, sum_mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
      rw [hcB]; ring
    linarith
  -- square completion: 0 ≤ ∑ p (c w - a y)^2 = c^2 W2 - 2 a c B + a^2 Y2
  have sq : 0 ≤ c ^ 2 * W2 - 2 * a * (c * B) + a ^ 2 * Y2 := by
    have h0 : 0 ≤ ∑ i, p i * (c * w i - a * y i) ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
    have : ∑ i, p i * (c * w i - a * y i) ^ 2 = c ^ 2 * W2 - 2 * a * (c * B) + a ^ 2 * Y2 := by
      simp only [W2, B, Y2, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; ring
    linarith
  nlinarith [mul_le_mul_of_nonneg_left cheb ha]

/-- **MO 476278, general form.** Any concave `f`, any weights, any upper bound `M`; no variance hypotheses
(with Lean's `x / 0 = 0` both sides are well defined). -/
theorem main {s : Set ℝ} (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (M : ℝ)
    (hM : ∀ i, x i ≤ M) (f : ℝ → ℝ) (hf : ConcaveOn ℝ s f) (hMs : M ∈ s) (hxs : ∀ i, x i ∈ s) :
    (f M - ∑ i, p i * f (x i)) / Real.sqrt (∑ i, p i * (f (x i) - ∑ j, p j * f (x j)) ^ 2) ≤
      (M - ∑ i, p i * x i) / Real.sqrt (∑ i, p i * (x i - ∑ j, p j * x j) ^ 2) := by
  -- rewrite means of W and Y
  have hEw : f M - ∑ i, p i * f (x i) = ∑ i, p i * (f M - f (x i)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  have hEy : M - ∑ i, p i * x i = ∑ i, p i * (M - x i) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  have hVf := var_shift p (fun i => f (x i)) h1 (f M)
  have hVx := var_shift p x h1 M
  simp only at hVf
  rw [hVf, hVx, hEw, hEy]
  set a := ∑ i, p i * (f M - f (x i))
  set c := ∑ i, p i * (M - x i)
  set Y2 := ∑ i, p i * (M - x i) ^ 2
  set W2 := ∑ i, p i * (f M - f (x i)) ^ 2
  have hc : 0 ≤ c := sum_nonneg fun i _ => mul_nonneg (hp i) (sub_nonneg.mpr (hM i))
  have hR : 0 ≤ c / Real.sqrt (Y2 - c ^ 2) := div_nonneg hc (Real.sqrt_nonneg _)
  rcases le_or_gt a 0 with ha | ha
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg ha (Real.sqrt_nonneg _)) hR
  -- a > 0
  have hcore := core p x hp M hM f hf hMs hxs ha.le
  change a ^ 2 * Y2 ≤ c ^ 2 * W2 at hcore
  rcases le_or_gt (W2 - a ^ 2) 0 with hb | hb
  · rw [Real.sqrt_eq_zero'.mpr hb, div_zero]; exact hR
  rcases le_or_gt (Y2 - c ^ 2) 0 with hd | hd
  · -- variance of X vanishes: then a^2 * Y2 ≤ c^2 * W2 forces ... show contradiction-free bound
    -- Y2 ≥ c^2 always (Cauchy–Schwarz via var ≥ 0), so Y2 = c^2; then a^2 c^2 ≤ c^2 W2.
    -- If c = 0 then Y2 = 0, so every p i * (M - x i)^2 = 0, hence every p i * (M - x i) * anything = 0 ... we
    -- instead show W2 - a^2 ≤ 0 is forced, contradicting hb.
    exfalso
    have hvar0 : ∑ i, p i * (x i - ∑ j, p j * x j) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ i, p i * (x i - ∑ j, p j * x j) ^ 2 :=
        sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
      rw [hVx, hEy] at hnn ⊢; linarith
    have hpt : ∀ i, p i = 0 ∨ x i = ∑ j, p j * x j := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))).mp hvar0 i
        (mem_univ i)
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by nlinarith [sq_nonneg (x i - ∑ j, p j * x j)])
    set m := ∑ j, p j * x j
    have hfvar0 : ∑ i, p i * (f (x i) - ∑ j, p j * f (x j)) ^ 2 = 0 := by
      have hEf : ∑ j, p j * f (x j) = f m := by
        have : ∀ j, p j * f (x j) = p j * f m := by
          intro j; rcases hpt j with h | h <;> simp [h]
        simp only [this, ← sum_mul, h1, one_mul]
      apply sum_eq_zero; intro i _
      rcases hpt i with h | h <;> simp [h, hEf]
    rw [hVf, hEw] at hfvar0; linarith
  -- both variances positive, a > 0: compare squares
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr hd)]
  have hl : 0 ≤ a * Real.sqrt (Y2 - c ^ 2) := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hr : 0 ≤ c * Real.sqrt (W2 - a ^ 2) := mul_nonneg hc (Real.sqrt_nonneg _)
  have hsq : (a * Real.sqrt (Y2 - c ^ 2)) ^ 2 ≤ (c * Real.sqrt (W2 - a ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hb.le]; nlinarith
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  nlinarith [mul_self_lt_mul_self hr hlt']

/-- The question as asked (reading: `f` concave, non-decreasing and non-negative on `[0, ∞)`, where the
values of `X` lie; the last two hypotheses are not used). -/
theorem mo476278 (n : ℕ) (x : Fin (n + 1) → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hmono : Monotone x)
    (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) (_hfm : MonotoneOn f (Set.Ici 0))
    (_hfpos : ∀ t, 0 ≤ t → 0 ≤ f t) :
    (f (x (Fin.last n)) - ∑ i, p i * f (x i)) /
        Real.sqrt (∑ i, p i * (f (x i) - ∑ j, p j * f (x j)) ^ 2) ≤
      (x (Fin.last n) - ∑ i, p i * x i) / Real.sqrt (∑ i, p i * (x i - ∑ j, p j * x j) ^ 2) :=
  main p x hp h1 _ (fun i => hmono (Fin.le_last i)) f hf (hx0 _) hx0

end MO476278
