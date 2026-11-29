/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/mo293913-coincidence-entropy (v0.8.1, commit
263b08f27e996583918259bd597a30783b4e1662; this file unchanged since v0.2.0, a7a4608; file MO293913.lean) to Lean v4.36.0
and the module system.
-/
module

public import MO293913.Statement
public import Mathlib

/-!
# MathOverflow 293913 (q even, 0 ≤ ε < 1/q)

Maximal joint entropy `H(X,Y) = H(p) + H(r)` of independent `X, Y` on `Fin q` with `P(X = Y) = ε`.
Upper bound: Lagrangian pair function `G(a,b) = η a + η b - κ(a+b) - λ a b ≤ G(h, ℓ)` (Fenchel in `a`,
then a one-variable lemma proved by the mean value theorem and quasi-concavity of `log b - λ b`);
the case `ε = 0` uses the tangent line of `η` at `2/q`. Attainment: `p, r` alternate `h, ℓ`.
-/

@[expose] public section

namespace OMA.P293913

open Real Set Filter Topology

/-- Fenchel/tangent bound: `η a - c a ≤ exp(-1-c)` for `a ≥ 0`. -/
lemma fenchel (c a : ℝ) (ha : 0 ≤ a) : Real.negMulLog a - c * a ≤ Real.exp (-1 - c) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp; positivity
  · have hE := Real.exp_pos (-1 - c)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hE h)
    rw [Real.log_div hE.ne' h.ne', Real.log_exp] at h1
    have h2 : a * (-1 - c - Real.log a) ≤ a * (Real.exp (-1 - c) / a - 1) :=
      mul_le_mul_of_nonneg_left h1 ha
    have h3 : a * (Real.exp (-1 - c) / a - 1) = Real.exp (-1 - c) - a := by
      field_simp
    rw [h3] at h2
    simp only [Real.negMulLog]
    nlinarith

/-- joint entropy of a product splits. -/
lemma split {q : ℕ} (p r : Fin q → ℝ) (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) :
    ∑ i, ∑ j, Real.negMulLog (p i * r j) = ∑ i, Real.negMulLog (p i) + ∑ j, Real.negMulLog (r j) := by
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hr, hp]
  simp

lemma mvt_gen (g g' : ℝ → ℝ) {u v : ℝ} (huv : u < v) (hc : ContinuousOn g (Icc u v))
    (hd : ∀ x ∈ Ioo u v, HasDerivAt g (g' x) x) :
    (g u < g v → ∃ c ∈ Ioo u v, 0 < g' c) ∧ (g v < g u → ∃ c ∈ Ioo u v, g' c < 0) := by
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope g g' huv hc hd
  refine ⟨fun h => ⟨c, hc, ?_⟩, fun h => ⟨c, hc, ?_⟩⟩
  · rw [hcs]; exact div_pos (sub_pos.2 h) (sub_pos.2 huv)
  · rw [hcs]; exact div_neg_of_neg_of_pos (sub_neg.2 h) (sub_pos.2 huv)

/-- Abstract one-dimensional lemma. -/
lemma L1D (f f' f'' : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ContinuousOn f (Ici 0))
    (hf1 : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hf2 : ∀ x, 0 < x → HasDerivAt f' (f'' x) x)
    (hS : ∀ s1 s2 s3, 0 < s1 → s1 < s2 → s2 < s3 → 0 < f'' s1 → 0 < f'' s3 → 0 < f'' s2)
    (h1a : f' a = 0) (h1b : f' b = 0) (h2a : f'' a < 0) (h2b : f'' b < 0) (hfab : f a = f b) :
    ∀ x, 0 ≤ x → f x ≤ f a := by
  -- MVT for f on [u,v] with u ≥ 0
  have M0 : ∀ u v, 0 ≤ u → u < v →
      (f u < f v → ∃ c ∈ Ioo u v, 0 < f' c) ∧ (f v < f u → ∃ c ∈ Ioo u v, f' c < 0) := by
    intro u v hu huv
    exact mvt_gen f f' huv (hf.mono fun y hy => le_trans hu hy.1)
      (fun x hx => hf1 x (lt_of_le_of_lt hu hx.1))
  have M1 : ∀ u v, 0 < u → u < v →
      (f' u < f' v → ∃ c ∈ Ioo u v, 0 < f'' c) ∧ (f' v < f' u → ∃ c ∈ Ioo u v, f'' c < 0) := by
    intro u v hu huv
    exact mvt_gen f' f'' huv
      (fun y hy => (hf2 y (lt_of_lt_of_le hu hy.1)).differentiableAt.continuousAt.continuousWithinAt)
      (fun x hx => hf2 x (lt_trans hu hx.1))
  -- a point of S in (a,b)
  have hS0 : ∃ s ∈ Ioo a b, 0 < f'' s := by
    have T := (hf2 a ha).tendsto_slope_zero_right
    have E1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (f' (a + t) - f' a) < 0 := T.eventually (gt_mem_nhds h2a)
    have E2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b - a :=
      nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 hab))
    have E3 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht1, ht2, ht3⟩ := (E1.and (E2.and E3)).exists
    rw [smul_eq_mul] at ht1
    have hneg : f' (a + t) - f' a < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg (inv_nonneg.2 ht3.le) hc; linarith
    obtain ⟨s, hs, hs'⟩ := (M1 (a + t) b (by linarith) (by linarith)).1 (by linarith)
    exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, hs'⟩
  obtain ⟨s, hs, hs'⟩ := hS0
  intro x hx
  by_contra hlt; push Not at hlt
  rcases lt_trichotomy x a with hxa | rfl | hxa
  · obtain ⟨c, hc, hc'⟩ := (M0 x a hx hxa).2 hlt
    obtain ⟨s1, hs1, hs1'⟩ := (M1 c a (by linarith [hc.1]) hc.2).1 (by linarith)
    have := hS s1 a s (by linarith [hs1.1, hc.1]) hs1.2 hs.1 hs1' hs'
    linarith
  · exact lt_irrefl _ hlt
  rcases lt_trichotomy x b with hxb | rfl | hxb
  · obtain ⟨c1, hc1, hc1'⟩ := (M0 a x ha.le hxa).1 hlt
    obtain ⟨c2, hc2, hc2'⟩ := (M0 x b hx hxb).2 (by linarith)
    obtain ⟨s1, hs1, hs1'⟩ := (M1 a c1 ha hc1.1).1 (by linarith)
    obtain ⟨s2, hs2, hs2'⟩ := (M1 c1 c2 (by linarith [hc1.1]) (by linarith [hc1.2, hc2.1])).2
      (by linarith)
    obtain ⟨s3, hs3, hs3'⟩ := (M1 c2 b (by linarith [hc2.1]) hc2.2).1 (by linarith)
    have := hS s1 s2 s3 (by linarith [hs1.1]) (by linarith [hs1.2, hs2.1])
      (by linarith [hs2.2, hs3.1]) hs1' hs3'
    linarith
  · linarith
  · obtain ⟨c, hc, hc'⟩ := (M0 b x (by linarith) hxb).1 (by linarith)
    obtain ⟨s3, hs3, hs3'⟩ := (M1 b c (by linarith) hc.1).1 (by linarith)
    have := hS s b s3 (by linarith [hs.1]) hs.2 hs3.1 hs' hs3'
    linarith

end OMA.P293913

namespace OMA.P293913

open Real Set Filter Topology

/-- (F3) `(log h - log ℓ)^2 h ℓ < (h - ℓ)^2` for `0 < ℓ < h`. -/
lemma F3 {h l : ℝ} (hl : 0 < l) (hlh : l < h) :
    (Real.log h - Real.log l) ^ 2 * h * l < (h - l) ^ 2 := by
  have hh : 0 < h := lt_trans hl hlh
  set u := (Real.log h - Real.log l) / 2 with hu_def
  have hu : 0 < u := by
    have := Real.log_lt_log hl hlh; rw [hu_def]; linarith
  have hsinh := (Real.self_lt_sinh_iff (x := u)).2 hu
  rw [Real.sinh_eq] at hsinh
  set e := Real.exp u with he_def
  have he : 0 < e := Real.exp_pos u
  have hinv : Real.exp (-u) = e⁻¹ := by rw [Real.exp_neg]
  rw [hinv] at hsinh
  have hhe : h = l * e ^ 2 := by
    have : Real.log h = Real.log l + 2 * u := by rw [hu_def]; ring
    calc h = Real.exp (Real.log h) := (Real.exp_log hh).symm
      _ = Real.exp (Real.log l) * Real.exp u ^ 2 := by
          rw [this, Real.exp_add, ← Real.exp_nat_mul]; ring_nf
      _ = l * e ^ 2 := by rw [Real.exp_log hl]
  have k : 2 * u * e < e ^ 2 - 1 := by
    have h1 : 2 * u < e - e⁻¹ := by linarith
    have h2 : (e - e⁻¹) * e = e ^ 2 - 1 := by field_simp
    nlinarith
  have k0 : 0 < 2 * u * e := by positivity
  have k2 : (2 * u * e) ^ 2 < (e ^ 2 - 1) ^ 2 := by
    exact pow_lt_pow_left₀ k k0.le (by norm_num)
  have k3 : l ^ 2 * (2 * u * e) ^ 2 < l ^ 2 * (e ^ 2 - 1) ^ 2 :=
    mul_lt_mul_of_pos_left k2 (by positivity)
  have hlog : Real.log h - Real.log l = 2 * u := by rw [hu_def]; ring
  rw [hlog, hhe]
  calc (2 * u) ^ 2 * (l * e ^ 2) * l = l ^ 2 * (2 * u * e) ^ 2 := by ring
    _ < l ^ 2 * (e ^ 2 - 1) ^ 2 := k3
    _ = (l * e ^ 2 - l) ^ 2 := by ring

/-- Claim P: the pair function is maximized at `(h, ℓ)`. -/
lemma claimP {h l L K : ℝ} (hl : 0 < l) (hlh : l < h) (hL0 : 0 < L)
    (hL : L * (h - l) = Real.log h - Real.log l) (hK : K = -Real.log h - 1 - L * l)
    (hL3 : L ^ 2 * h * l < 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b - K * (a + b) - L * a * b ≤
      Real.negMulLog h + Real.negMulLog l - K * (h + l) - L * h * l := by
  have hh : 0 < h := lt_trans hl hlh
  set E : ℝ → ℝ := fun x => Real.exp (-1 - K - L * x) with hE
  set Φ : ℝ → ℝ := fun x => E x + Real.negMulLog x - K * x with hΦ
  set Φ1 : ℝ → ℝ := fun x => -L * E x - Real.log x - 1 - K with hΦ1
  set Φ2 : ℝ → ℝ := fun x => L ^ 2 * E x - x⁻¹ with hΦ2
  have El : E l = h := by
    simp only [hE]
    rw [show -1 - K - L * l = Real.log h by rw [hK]; ring, Real.exp_log hh]
  have Eh : E h = l := by
    simp only [hE]
    rw [show -1 - K - L * h = Real.log l by rw [hK]; linear_combination (-1) * hL,
      Real.exp_log hl]
  have hEd : ∀ x, HasDerivAt E (E x * (-L)) x := by
    intro x
    have := (((hasDerivAt_id' x).const_mul L).const_sub (-1 - K)).exp
    exact this.congr_deriv (by simp [hE])
  have hcont : ContinuousOn Φ (Ici 0) := by
    apply Continuous.continuousOn
    simp only [hΦ, hE]
    fun_prop
  have hd1 : ∀ x, 0 < x → HasDerivAt Φ (Φ1 x) x := by
    intro x hx
    have := ((hEd x).add (Real.hasDerivAt_negMulLog hx.ne')).sub ((hasDerivAt_id' x).const_mul K)
    exact this.congr_deriv (by simp only [hΦ1]; ring)
  have hd2 : ∀ x, 0 < x → HasDerivAt Φ1 (Φ2 x) x := by
    intro x hx
    have := ((((hEd x).const_mul (-L)).sub (Real.hasDerivAt_log hx.ne')).sub_const 1).sub_const K
    exact this.congr_deriv (by simp only [hΦ2]; ring)
  -- sign of Φ2
  set ρ : ℝ → ℝ := fun s => 2 * Real.log L + Real.log s + (-1 - K - L * s) with hρ
  have hsign : ∀ s, 0 < s → (0 < Φ2 s ↔ 0 < ρ s) := by
    intro s hs
    have hexp : Real.exp (ρ s) = L ^ 2 * s * E s := by
      simp only [hρ, hE]
      rw [Real.exp_add, Real.exp_add, Real.exp_log hs, show 2 * Real.log L = Real.log (L ^ 2) by
        rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    have : Φ2 s = (L ^ 2 * s * E s - 1) / s := by
      simp only [hΦ2]; field_simp
    rw [this, div_pos_iff_of_pos_right hs, sub_pos, ← hexp, Real.one_lt_exp_iff]
  have hS : ∀ s1 s2 s3, 0 < s1 → s1 < s2 → s2 < s3 → 0 < Φ2 s1 → 0 < Φ2 s3 → 0 < Φ2 s2 := by
    intro s1 s2 s3 h1 h12 h23 p1 p3
    have h2 : 0 < s2 := lt_trans h1 h12
    have h3 : 0 < s3 := lt_trans h2 h23
    rw [hsign s1 h1] at p1
    rw [hsign s3 h3] at p3
    rw [hsign s2 h2]
    set t := (s3 - s2) / (s3 - s1) with ht
    have hs31 : 0 < s3 - s1 := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hs31
    have ht1 : 1 - t = (s2 - s1) / (s3 - s1) := by rw [ht]; field_simp; ring
    have ht1' : 0 < 1 - t := by rw [ht1]; exact div_pos (by linarith) hs31
    have hcomb : t * s1 + (1 - t) * s3 = s2 := by
      rw [ht1, ht]; field_simp; ring
    have hc := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.2 h1) (mem_Ioi.2 h3) ht0.le ht1'.le
      (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    have : t * ρ s1 + (1 - t) * ρ s3 ≤ ρ s2 := by
      simp only [hρ]
      nlinarith [hc, hcomb]
    have : 0 < t * ρ s1 + (1 - t) * ρ s3 := by positivity
    linarith
  have h1l : Φ1 l = 0 := by
    simp only [hΦ1]; rw [El, hK]; linear_combination (-1) * hL
  have h1h : Φ1 h = 0 := by
    simp only [hΦ1]; rw [Eh, hK]; ring
  have h2l : Φ2 l < 0 := by
    simp only [hΦ2]; rw [El]
    have : L ^ 2 * h < l⁻¹ := by
      rw [← one_div, lt_div_iff₀ hl]; linarith
    linarith
  have h2h : Φ2 h < 0 := by
    simp only [hΦ2]; rw [Eh]
    have : L ^ 2 * l < h⁻¹ := by
      rw [← one_div, lt_div_iff₀ hh]; linarith
    linarith
  have hfeq : Φ l = Φ h := by
    simp only [hΦ]; rw [El, Eh, hK]; simp only [Real.negMulLog]
    linear_combination (-l) * hL
  have key := L1D Φ Φ1 Φ2 hl hlh hcont hd1 hd2 hS h1l h1h h2l h2h hfeq b hb
  have hfen := fenchel (K + L * b) a ha
  have hEb : Real.exp (-1 - (K + L * b)) = E b := by simp only [hE]; ring_nf
  rw [hEb] at hfen
  have hΦl : Φ l = Real.negMulLog h + Real.negMulLog l - K * (h + l) - L * h * l := by
    simp only [hΦ]; rw [El, hK]; simp only [Real.negMulLog]; ring
  have hΦb : Φ b = E b + Real.negMulLog b - K * b := rfl
  rw [← hΦl]
  linarith
end OMA.P293913

namespace OMA.P293913

open Real Set

lemma sum_alt (k : ℕ) (x y : ℝ) (F : ℝ → ℝ → ℝ) :
    ∑ i : Fin (k + k), F (if (i : ℕ) < k then x else y) (if (i : ℕ) < k then y else x) =
      k * F x y + k * F y x := by
  rw [Fin.sum_univ_add]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma mem_of (q k : ℕ) (hk : q = k + k) (ε h l : ℝ) (hh : 0 ≤ h) (hl : 0 ≤ l)
    (hsum : (k : ℝ) * h + k * l = 1) (hε : (k : ℝ) * (h * l) + k * (l * h) = ε) :
    (k : ℝ) * (Real.negMulLog h + Real.negMulLog l) + k * (Real.negMulLog l + Real.negMulLog h)
      ∈ OMA.S_mo_293913.entropies q ε := by
  subst hk
  have S1 : ∑ i : Fin (k + k), (if (i : ℕ) < k then h else l) = k * h + k * l :=
    sum_alt k h l (fun x _ => x)
  have S2 : ∑ i : Fin (k + k), (if (i : ℕ) < k then l else h) = k * l + k * h :=
    sum_alt k h l (fun _ y => y)
  have S3 : ∑ i : Fin (k + k), (if (i : ℕ) < k then h else l) * (if (i : ℕ) < k then l else h)
      = k * (h * l) + k * (l * h) :=
    sum_alt k h l (fun x y => x * y)
  have S4 : ∑ i : Fin (k + k), (Real.negMulLog (if (i : ℕ) < k then h else l) +
      Real.negMulLog (if (i : ℕ) < k then l else h)) =
      k * (Real.negMulLog h + Real.negMulLog l) + k * (Real.negMulLog l + Real.negMulLog h) :=
    sum_alt k h l (fun x y => Real.negMulLog x + Real.negMulLog y)
  refine ⟨fun i => if (i : ℕ) < k then h else l, fun i => if (i : ℕ) < k then l else h,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  · rw [S1, hsum]
  · intro i; dsimp only; split_ifs <;> assumption
  · rw [S2]; linarith
  · rw [S3, hε]
  · rw [split _ _ (by rw [S1, hsum]) (by rw [S2]; linarith), ← Finset.sum_add_distrib, S4]

theorem main_proof : ∀ q : ℕ, Even q → 0 < q → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / q →
      IsGreatest (OMA.S_mo_293913.entropies q ε)
        (q * (Real.negMulLog ((1 + Real.sqrt (1 - q * ε)) / q) +
          Real.negMulLog ((1 - Real.sqrt (1 - q * ε)) / q))) := by
  intro q hq hq0 ε hε0 hε1
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqε : (q : ℝ) * ε < 1 := by
    have := (lt_div_iff₀ hQ).1 hε1; linarith
  set s := Real.sqrt (1 - q * ε) with hs_def
  have hs2 : s ^ 2 = 1 - q * ε := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs1 : s ≤ 1 := by nlinarith
  set h := (1 + s) / q with hh_def
  set l := (1 - s) / q with hl_def
  have hh0 : 0 < h := div_pos (by linarith) hQ
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hQ.le
  have hsumhl : (q : ℝ) * (h + l) = 2 := by
    rw [hh_def, hl_def]; field_simp; ring
  have hprod : (q : ℝ) * (h * l) = ε := by
    rw [hh_def, hl_def]; field_simp
    have : (1 + s) * (1 - s) = 1 - s ^ 2 := by ring
    rw [this, hs2]; ring
  constructor
  · obtain ⟨k, hk⟩ := hq
    have hkq : (q : ℝ) = k + k := by rw [hk]; push_cast; ring
    have := mem_of q k hk ε h l hh0.le hl0 (by nlinarith) (by nlinarith)
    convert this using 1
    rw [hkq]; ring
  · rintro H ⟨p, r, hp0, hp1, hr0, hr1, hpr, rfl⟩
    rw [split p r hp1 hr1, ← Finset.sum_add_distrib]
    rcases eq_or_lt_of_le hε0 with he | he
    · -- ε = 0
      subst he
      have hs : s = 1 := by rw [hs_def]; simp
      have hl : l = 0 := by rw [hl_def, hs]; simp
      have hh : h = 2 / q := by rw [hh_def, hs]; norm_num
      rw [hl, hh, Real.negMulLog_zero, add_zero]
      set c := (2 : ℝ) / q with hc
      have hc0 : 0 < c := div_pos (by norm_num) hQ
      have tang : ∀ x, 0 ≤ x → Real.negMulLog x ≤ c - x * (Real.log c + 1) := by
        intro x hx
        have := fenchel (-1 - Real.log c) x hx
        rw [show -1 - (-1 - Real.log c) = Real.log c by ring, Real.exp_log hc0] at this
        linarith
      have hz : ∀ i, p i * r i = 0 :=
        fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp0 i) (hr0 i))).1 hpr i
          (Finset.mem_univ i)
      have hb : ∀ i, Real.negMulLog (p i) + Real.negMulLog (r i) ≤
          c - (p i + r i) * (Real.log c + 1) := by
        intro i
        rcases mul_eq_zero.1 (hz i) with h0 | h0
        · rw [h0, Real.negMulLog_zero]; have := tang (r i) (hr0 i); linarith
        · rw [h0, Real.negMulLog_zero]; have := tang (p i) (hp0 i); linarith
      calc ∑ i, (Real.negMulLog (p i) + Real.negMulLog (r i))
          ≤ ∑ i, (c - (p i + r i) * (Real.log c + 1)) := Finset.sum_le_sum fun i _ => hb i
        _ = q * c - (∑ i, p i + ∑ i, r i) * (Real.log c + 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
          simp
        _ = q * Real.negMulLog c := by
          rw [hp1, hr1]
          have : (q : ℝ) * c = 2 := by rw [hc]; field_simp
          simp only [Real.negMulLog]
          linear_combination (1 + Real.log c) * this
    · -- ε > 0
      have hs1' : s < 1 := by nlinarith
      have hl0' : 0 < l := div_pos (by linarith) hQ
      have hlh : l < h := by rw [hh_def, hl_def]; gcongr; linarith
      set L := (Real.log h - Real.log l) / (h - l) with hL_def
      set K := -Real.log h - 1 - L * l with hK_def
      have hL : L * (h - l) = Real.log h - Real.log l := by
        rw [hL_def]; field_simp [sub_ne_zero.2 hlh.ne']
      have hL0 : 0 < L := div_pos (sub_pos.2 (Real.log_lt_log hl0' hlh)) (sub_pos.2 hlh)
      have hL3 : L ^ 2 * h * l < 1 := by
        have hf := F3 hl0' hlh
        have hd : 0 < (h - l) ^ 2 := by have := sub_pos.2 hlh; positivity
        rw [hL_def, div_pow]
        rw [show (Real.log h - Real.log l) ^ 2 / (h - l) ^ 2 * h * l
            = (Real.log h - Real.log l) ^ 2 * h * l / (h - l) ^ 2 by ring]
        exact (div_lt_one hd).2 hf
      have hb : ∀ i, Real.negMulLog (p i) + Real.negMulLog (r i) - K * (p i + r i)
          - L * (p i * r i) ≤ Real.negMulLog h + Real.negMulLog l - K * (h + l) - L * (h * l) := by
        intro i
        have := claimP hl0' hlh hL0 hL rfl hL3 (p i) (r i) (hp0 i) (hr0 i)
        simp only [mul_assoc] at this
        exact this
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
      have hpairsum : ∑ i, (p i + r i) = 2 := by
        rw [Finset.sum_add_distrib, hp1, hr1]; norm_num
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, hpairsum, hpr] at hsum
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have e1 : (q : ℝ) * (Real.negMulLog h + Real.negMulLog l - K * (h + l) - L * (h * l)) =
          q * (Real.negMulLog h + Real.negMulLog l) - K * (q * (h + l)) - L * (q * (h * l)) := by
        ring
      rw [e1, hsumhl, hprod] at hsum
      linarith

end OMA.P293913

theorem OMA.solution : OMA.S_mo_293913.Main := OMA.P293913.main_proof
