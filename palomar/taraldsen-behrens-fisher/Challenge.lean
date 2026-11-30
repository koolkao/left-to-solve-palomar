/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import Mathlib

/-!
# Validity of the Behrens–Fisher solution (G. Taraldsen, arXiv:2611.06987)

**Theorem (Gunnar Taraldsen, *Validity of the Behrens–Fisher solution*, arXiv:2611.06987 v2, 2026).**
Let `Y_i = (Y_{i1}, …, Y_{in_i})`, `i ∈ ι`, be independent samples, the `Y_{ij}` i.i.d. `N(μ_i, σ_i²)` with
`σ_i > 0` and `n_i ≥ 2`, with sample means `x̄_i` and sample standard deviations `s_i` (divisor `n_i − 1`). For
any coefficients `a_i` and `θ = ∑ a_i μ_i`, the Behrens–Fisher fiducial interval `∑ a_i x̄_i ± d*(S)`,
`S_i = |a_i| s_i / √n_i`, where `d*(S)` is the `(1 − ε)`-quantile of `|∑ S_i T_i|` for independent
`T_i ~ t_{n_i − 1}`, covers `θ` with probability at least `1 − ε`, whatever the unknown variances.

Coverage is stated directly, as in Taraldsen's paper: every coverage theorem below concludes
`MeasurableSet E ∧ ENNReal.ofReal (1 - ε) ≤ P E` for the coverage event `E`, so `P E` is the probability of
a measurable event. The measurability of the fiducial half-width `d*` (Taraldsen's Lemma 1) is formalized,
following his proof (Tonelli and sections).

The theorem and its proof are Taraldsen's; this file states the Lean formalization of it (the proof is in
the `BehrensFisher` library). Student's theorem (`x̄_i ⊥ s_i`, `x̄_i ~ N(μ_i, σ_i²/n_i)`,
`(n_i − 1) s_i²/σ_i² ~ χ²_{n_i − 1}`), which links the raw samples to Taraldsen's model, is classical and is
proved in the library as well; it is not stated here.

## Statements

* `BehrensFisher.behrensFisher_conservative_samples`: the theorem above, from the raw samples, for any finite
  index type `ι` of groups, any coefficients `a` (zero allowed) and every `ε > 0` (for `ε ≥ 1` the probability
  bound is trivial): the event `|∑ a_i x̄_i − θ| ≤ d*(S)` is measurable and has probability at least `1 − ε`.
* `BehrensFisher.behrensFisher_interval_samples`: the same with the event written as
  `θ ∈ [∑ a_i x̄_i − d*(S), ∑ a_i x̄_i + d*(S)]`.
* `BehrensFisher.behrensFisher_conservative_oneSided_samples`: the event `θ ≥ ∑ a_i x̄_i − d₊(S)` is measurable
  and has probability at
  least `1 − ε`, where `d₊(S)` is the `(1 − ε)`-quantile of `∑ S_i T_i`, truncated at `0` (for `0 < ε < 1`:
  the `(1 − ε)`-quantile of the positive part `max (∑ S_i T_i) 0`). For `0 < ε ≤ 1/2` the
  quantile is nonnegative (at `ε = 1/2` it is `0`: the Student sum is symmetric and, for `S ≠ 0`, has a strictly
  increasing distribution function), so the truncation has no effect and this is the
  one-sided fiducial bound. For `1/2 < ε < 1` and `S ≠ 0` the signed quantile is negative and `d₊ = 0`, so the
  statement (still true) is no longer about the fiducial bound. The paper states no separate one-sided theorem; this is its
  Theorem 1 with the positively homogeneous, non-symmetric `N x = max x 0`, as its remark after Theorem 1 allows.
* `BehrensFisher.behrensFisher_lowerBound_samples`: the same with the event written as
  `θ ∈ [∑ a_i x̄_i − d₊(S), ∞)`.
* `BehrensFisher.behrensFisher_conservative`, `BehrensFisher.behrensFisher_conservative_oneSided`: the same,
  for any statistics `x̄_i`, `s_i ≥ 0` with Taraldsen's model: the pairs `(x̄_i, s_i)` independent across
  groups, `x̄_i ⊥ s_i`, `x̄_i ~ N(μ_i, σ_i²/n_i)`, `(n_i − 1) s_i²/σ_i² ~ χ²_{n_i − 1}`.
* `BehrensFisher.plugin_inequality`: Taraldsen's Theorem 1 (the plug-in inequality), for real location errors
  and any measurable, nonnegative, positively homogeneous `N` (`PosHom`), under his concentration condition.
  It is slightly more general than the paper: `S > 0` only almost surely, any threshold `d` (not assumed
  measurable), any real `ε` (for `ε < 0` the hypothesis `h1` cannot hold; for `ε ≥ 1` the claim is trivial).
  Because `d` is arbitrary there, its conclusion is a bound for Mathlib's outer measure of the conclusion's
  event (the events of the hypothesis `h1` are measurable, `d s` being a constant there).
* `BehrensFisher.plugin_inequality_measurable`: Theorem 1 as Taraldsen states it, for a measurable `d` (measurable
  on all of `ℝ^ι`; a measurable `d` on `(0, ∞)^ι` extends by `0`): the event in display (2) is measurable and
  has probability at least `1 − ε`.
* `BehrensFisher.gaussian_concentration`: Taraldsen's Proposition 1, for any `PosHom N`.
* `BehrensFisher.fiducialHalfWidth_spec`: the quantile properties of Taraldsen's Lemma 1, specialised to the
  Student product law and `|·|`: `d*` is nonnegative, attained (the infimum is a minimum), minimal and positively
  homogeneous; so for `0 < ε < 1` `fiducialHalfWidth` is the genuine `(1 − ε)`-quantile. For `ε ≥ 1`,
  `ENNReal.ofReal (1 - ε) = 0`, both widths are `0` and every probability bound is trivial.
* `BehrensFisher.measurable_fiducialHalfWidth`, `BehrensFisher.measurable_fiducialUpperWidth`: Lemma 1's other
  conclusion, measurability: `s ↦ d*(s)` and `s ↦ d₊(s)` are measurable on `ℝ^ι` (so on `(0, ∞)^ι`), for
  degrees of freedom `ν_i ≥ 1` and every real `ε`. The library proves this as in the paper: `(s, t) ↦ F_s(t)` is
  jointly measurable by Tonelli, and, for `ε > 0` and `t ≥ 0`, `{s : d*(s) ≤ t} = {s : F_s(t) ≥ 1 − ε}`, a
  section of a measurable set, because the infimum is attained (for `t < 0` the sublevel set is empty);
  see `BehrensFisher/Measurability.lean`, which treats any measurable `N` and any finite law of `T`. For
  `ε ≤ 0`, outside the paper's range, the admissible set can be empty (always for `ε < 0`; for `ε = 0` when
  `s ≠ 0`) and the widths are `sInf ∅ = 0` in Lean; the library's proof covers that branch separately, so
  the two theorems hold for every real `ε`. No coverage theorem uses that convention (they assume `ε > 0`).

## Translation and caveats

* `chiSquared ν` is `Gamma(ν/2, rate 1/2)`. `studentT ν` is the law of `Z / √(V/ν)` for independent
  `Z ~ N(0, 1)` and `V ~ χ²_ν`. `studentTVec ν` is the product of the `studentT (ν i)`. Here `ν_i = n_i − 1 ≥ 1`
  (for `ν = 0` these would be junk values, which never occur).
* `sampleMean x = (∑ x_j)/n` and `sampleVariance x = ∑ (x_j − x̄)²/(n − 1)`; `s_i = √(sampleVariance (Y i ω))`.
* The sufficient-statistic forms likewise assume `xbar i`, `s i` measurable and `0 ≤ s i ω` everywhere (the
  sample standard deviation satisfies both).
* Each `Y i : Ω → Fin (n i) → ℝ` is assumed measurable, in addition to having the i.i.d. normal law
  (`HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P`, with `σ i : ℝ≥0`, `σ i ≠ 0`); the `Y i`
  are mutually independent (`iIndepFun Y P`).
* **Coverage is stated directly.** Each coverage theorem concludes `MeasurableSet E ∧ ENNReal.ofReal (1 - ε) ≤ P E`
  with the same event `E` in both parts. Since `E` is measurable, `P E` is its probability (in Mathlib a measure
  applied to a non-measurable set would be an outer measure; that does not arise here), and
  `P Eᶜ ≤ ε` follows. Only the conclusion of `plugin_inequality`, whose threshold `d` is an arbitrary function,
  is an outer-measure bound; `plugin_inequality_measurable` is the paper's statement.
* An earlier revision of this entry stated coverage as `ENNReal.ofReal (1 - ε) ≤ P {ω | …}` only, without the
  measurability of the event. That was a limitation of the formalization at the time, never of Taraldsen's
  proof: his paper proves measurability of `d*` (Lemma 1) and states coverage directly. The present statements
  contain the earlier ones as their second components.
* Location errors are real (Taraldsen allows a Banach space `E`).

## References

* G. Taraldsen, *Validity of the Behrens–Fisher solution*, arXiv:2611.06987 (v2, 6 Nov 2026): the theorem and
  the proof formalized here.
* G. Taraldsen, *The Behrens–Fisher problem is solved*, preprint (2026), doi:10.13140/RG.2.2.29622.25927: his
  companion note.
* G. K. Robinson, *Properties of Student's t and of the Behrens–Fisher solution to the two means problem*,
  Ann. Statist. 4(5) (1976), 963–971, doi:10.1214/aos/1176343594.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 4th ed., Springer (2022), p. 517,
  doi:10.1007/978-3-030-70578-7.
-/

@[expose] public section

section StudentDefs

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The chi-squared law with `ν` degrees of freedom: Gamma with shape `ν/2` and rate `1/2`.
Meant for `ν ≥ 1`; `chiSquared 0` is the zero measure, not `δ₀`. -/
noncomputable def chiSquared (ν : ℕ) : Measure ℝ := gammaMeasure ((ν : ℝ) / 2) (1 / 2)

/-- The sample mean `(∑ x_j) / n` of `x : Fin n → ℝ`. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ j, x j) / n

/-- The (unbiased) sample variance `∑ (x_j - x̄)² / (n - 1)` of `x : Fin n → ℝ`. -/
noncomputable def sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ j, (x j - sampleMean x) ^ 2) / ((n - 1 : ℕ) : ℝ)

end ProbabilityTheory

end StudentDefs

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BehrensFisher

variable {ι : Type*} [Fintype ι]

/-- Taraldsen's "norm" hypotheses: `N` is measurable, `N ≥ 0`, and `N (a x) = a N x` for `a > 0`. -/
structure PosHom (N : ℝ → ℝ) : Prop where
  measurable : Measurable N
  nonneg : ∀ x, 0 ≤ N x
  hom : ∀ a x, 0 < a → N (a * x) = a * N x

/-- The weighted geometric mean `c̃ = ∏ i, c i ^ w i`. -/
noncomputable def geomMean (w c : ι → ℝ) : ℝ := ∏ i, c i ^ w i

/-- **The concentration condition** (Taraldsen §2) for a random vector `X` with law `μ` on `ℝ^k`
and probability vector `w`: for every `c ∈ (0,∞)^k`, `c̃ · ∑ X_i` is more concentrated
(Birnbaum peakedness, display (4)) than `∑ c_i X_i`, i.e.
`pr(N(∑ c_i X_i) ≤ t) ≤ pr(N(c̃ ∑ X_i) ≤ t)` for all `t ≥ 0`. -/
def Concentration (N : ℝ → ℝ) (μ : Measure (ι → ℝ)) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
  ∀ c : ι → ℝ, (∀ i, 0 < c i) → ∀ t : ℝ, 0 ≤ t →
    μ {x | N (∑ i, c i * x i) ≤ t} ≤ μ {x | N (geomMean w c * ∑ i, x i) ≤ t}

/-- Student's `t` law with `ν ≥ 1` degrees of freedom (junk for `ν = 0`): the law of `Z / √(V/ν)` where
`Z ~ N(0,1)` and `V ~ χ²_ν` are independent. -/
noncomputable def studentT (ν : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSquared ν)).map (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / ν))

/-- The law of `(T_1, …, T_k)`, independent with `T_i ~ t_{ν_i}`. -/
noncomputable def studentTVec (ν : ι → ℕ) : Measure (ι → ℝ) :=
  Measure.pi fun i => studentT (ν i)

/-- **The fiducial half-width** `d*(s)`: the `(1-ε)`-quantile of `|∑ s_i T_i|`, with
`T_i ~ t_{ν_i}` independent (Taraldsen (3) with `X_i/S_i` the Student pivots). -/
noncomputable def fiducialHalfWidth (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | |∑ i, s i * T i| ≤ t}}

/-- The one-sided fiducial width: the `(1-ε)`-quantile of `∑ s_i T_i`, truncated at `0`. -/
noncomputable def fiducialUpperWidth (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | ∑ i, s i * T i ≤ t}}

/-- **Theorem 1 (Taraldsen's plug-in inequality).** Let `X` and `S` be independent random vectors,
`S > 0` almost surely, and let the law of `X` satisfy the concentration condition.  If a threshold
`d` controls the scaled sum of pivots pointwise in the scale vector, display (1),
then it controls the sum with the observed scales plugged in, display (2).  Here `d` is any function
(not assumed measurable), so `P` of the conclusion's event, where `d` is evaluated at the random
`S`, is Mathlib's outer measure (the events of `h1` are measurable: there `d s` is a constant); for
the paper's measurable `d` see `plugin_inequality_measurable`. -/
theorem plugin_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → ℝ} (hN : PosHom N) {X S : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hS : ∀ i, Measurable (S i))
    (hSpos : ∀ᵐ ω ∂P, ∀ i, 0 < S i ω)
    (hXS : IndepFun (fun ω i => X i ω) (fun ω i => S i ω) P)
    {w : ι → ℝ} (hconc : Concentration N (P.map fun ω i => X i ω) w)
    (ε : ℝ) (d : (ι → ℝ) → ℝ)
    (h1 : ∀ s : ι → ℝ, (∀ i, 0 < s i) →
      ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, s i * (X i ω / S i ω)) ≤ d s}) :
    ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, X i ω) ≤ d (fun i => S i ω)} := by
  sorry

/-- **Proposition 1.** Independent centred normal errors with variances `v_i > 0` satisfy the
concentration condition with weights `w_i = v_i / ∑_j v_j`. -/
theorem gaussian_concentration {N : ℝ → ℝ} (hN : PosHom N) (hk : Nonempty ι)
    (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Concentration N (Measure.pi fun i => gaussianReal 0 (v i))
      (fun i => (v i : ℝ) / ∑ j, (v j : ℝ)) := by
  sorry

/-- **Lemma 1 for the fiducial half-width**: it is nonnegative, attained (so it satisfies
display (1)), minimal, and positively homogeneous. -/
theorem fiducialHalfWidth_spec {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) {ε : ℝ} (hε : 0 < ε)
    (s : ι → ℝ) :
    0 ≤ fiducialHalfWidth ν ε s ∧
    ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | |∑ i, s i * T i| ≤ fiducialHalfWidth ν ε s} ∧
    (∀ t, 0 ≤ t → ENNReal.ofReal (1 - ε) ≤ studentTVec ν {T | |∑ i, s i * T i| ≤ t} →
      fiducialHalfWidth ν ε s ≤ t) ∧
    (∀ c : ℝ, 0 < c → fiducialHalfWidth ν ε (fun i => c * s i) = c * fiducialHalfWidth ν ε s) := by
  sorry

/-- **Lemma 1 for the two-sided fiducial half-width: `d*` is measurable.** -/
theorem measurable_fiducialHalfWidth {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) (ε : ℝ) :
    Measurable (fiducialHalfWidth ν ε) := by
  sorry

/-- **Lemma 1 for the one-sided fiducial width: `d₊` is measurable.** -/
theorem measurable_fiducialUpperWidth {ν : ι → ℕ} (hν : ∀ i, 0 < ν i) (ε : ℝ) :
    Measurable (fiducialUpperWidth ν ε) := by
  sorry

/-- **Theorem 1 for a measurable threshold**, as Taraldsen states it: the event in display (2) is
measurable and has probability at least `1 - ε`. -/
theorem plugin_inequality_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → ℝ} (hN : PosHom N) {X S : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hS : ∀ i, Measurable (S i))
    (hSpos : ∀ᵐ ω ∂P, ∀ i, 0 < S i ω)
    (hXS : IndepFun (fun ω i => X i ω) (fun ω i => S i ω) P)
    {w : ι → ℝ} (hconc : Concentration N (P.map fun ω i => X i ω) w)
    (ε : ℝ) (d : (ι → ℝ) → ℝ) (hd : Measurable d)
    (h1 : ∀ s : ι → ℝ, (∀ i, 0 < s i) →
      ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, s i * (X i ω / S i ω)) ≤ d s}) :
    MeasurableSet {ω | N (∑ i, X i ω) ≤ d (fun i => S i ω)} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | N (∑ i, X i ω) ≤ d (fun i => S i ω)} := by
  sorry

/-- **Validity of the Behrens–Fisher solution (Taraldsen), sufficient-statistic form.**
For independent groups with sample means `x̄_i ~ N(μ_i, σ_i²/n_i)` and sample standard deviations
`s_i ≥ 0`, `(n_i-1) s_i²/σ_i² ~ χ²_{n_i-1}`, `x̄_i ⊥ s_i`, `n_i ≥ 2`, `σ_i > 0`, and any
coefficients `a_i`, the fiducial interval `∑ a_i x̄_i ± d*(S)`, `S_i = |a_i| s_i / √n_i`, covers
`θ = ∑ a_i μ_i` with probability at least `1 - ε`, for every `ε > 0`: the coverage event is
measurable (Lemma 1) and its probability is at least `1 - ε`. -/
theorem behrensFisher_conservative {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i)
    (μ : ι → ℝ) (σ : ι → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (xbar s : ι → Ω → ℝ) (hxm : ∀ i, Measurable (xbar i)) (hsm : ∀ i, Measurable (s i))
    (hindep : iIndepFun (fun i ω => (xbar i ω, s i ω)) P)
    (hwithin : ∀ i, IndepFun (xbar i) (s i) P)
    (hxbar : ∀ i, HasLaw (xbar i) (gaussianReal (μ i) (σ i ^ 2 / n i)) P)
    (hs : ∀ i, HasLaw (fun ω => ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2)
      (chiSquared (n i - 1)) P)
    (hs0 : ∀ i ω, 0 ≤ s i ω)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | |∑ i, a i * xbar i ω - ∑ i, a i * μ i| ≤
      fiducialHalfWidth (fun i => n i - 1) ε (fun i => |a i| * s i ω / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | |∑ i, a i * xbar i ω - ∑ i, a i * μ i| ≤
      fiducialHalfWidth (fun i => n i - 1) ε (fun i => |a i| * s i ω / Real.sqrt (n i))} := by
  sorry

/-- **One-sided version, sufficient-statistic form.**  The event `θ ≥ ∑ a_i x̄_i - d₊(S)` is
measurable and has probability at least `1 - ε`.  For `0 < ε ≤ 1/2` this is the one-sided fiducial
bound; for `ε > 1/2`, `d₊` is truncated at `0` and is no longer the fiducial bound, but the
inequality still holds. -/
theorem behrensFisher_conservative_oneSided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i)
    (μ : ι → ℝ) (σ : ι → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (xbar s : ι → Ω → ℝ) (hxm : ∀ i, Measurable (xbar i)) (hsm : ∀ i, Measurable (s i))
    (hindep : iIndepFun (fun i ω => (xbar i ω, s i ω)) P)
    (hwithin : ∀ i, IndepFun (xbar i) (s i) P)
    (hxbar : ∀ i, HasLaw (xbar i) (gaussianReal (μ i) (σ i ^ 2 / n i)) P)
    (hs : ∀ i, HasLaw (fun ω => ((n i - 1 : ℕ) : ℝ) * s i ω ^ 2 / (σ i : ℝ) ^ 2)
      (chiSquared (n i - 1)) P)
    (hs0 : ∀ i ω, 0 ≤ s i ω)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | ∑ i, a i * xbar i ω - ∑ i, a i * μ i ≤
      fiducialUpperWidth (fun i => n i - 1) ε (fun i => |a i| * s i ω / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | ∑ i, a i * xbar i ω - ∑ i, a i * μ i ≤
      fiducialUpperWidth (fun i => n i - 1) ε (fun i => |a i| * s i ω / Real.sqrt (n i))} := by
  sorry

section Samples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ι → ℕ} {μ : ι → ℝ} {σ : ι → ℝ≥0} {Y : (i : ι) → Ω → Fin (n i) → ℝ}

/-- **Validity of the Behrens–Fisher solution (Taraldsen).**  For independent samples `Y i`,
`Y_{ij}` i.i.d. `N(μ_i, σ_i²)`, `σ_i > 0`, `n_i ≥ 2`, and any coefficients `a_i`, the fiducial interval
`∑ a_i x̄_i ± d*(S)`, `S_i = |a_i| s_i / √n_i`, covers `θ = ∑ a_i μ_i` with probability at least
`1 - ε`, for every `ε > 0`.  The coverage event is measurable (first part), so the second part is a
statement about its probability, `pr(|∑ a_i x̄_i - θ| ≤ d*(S)) ≥ 1 - ε`, as in Taraldsen's paper. -/
theorem behrensFisher_conservative_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω |
      |∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i| ≤
        fiducialHalfWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω |
      |∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i| ≤
        fiducialHalfWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} := by
  sorry

/-- **One-sided version from the raw samples.**  The event `θ ≥ ∑ a_i x̄_i - d₊(S)` is measurable
and has probability at least `1 - ε`, where `d₊` is the `(1-ε)`-quantile of `∑ S_i T_i` truncated at
`0` (the one-sided fiducial bound when `0 < ε ≤ 1/2`). -/
theorem behrensFisher_conservative_oneSided_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0)
    (a : ι → ℝ) (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω |
      ∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i ≤
        fiducialUpperWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω |
      ∑ i, a i * sampleMean (Y i ω) - ∑ i, a i * μ i ≤
        fiducialUpperWidth (fun i => n i - 1) ε
          (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i))} := by
  sorry

/-- **Coverage of the fiducial interval, from the raw samples.**  The event
`θ ∈ [∑ a_i x̄_i - d*(S), ∑ a_i x̄_i + d*(S)]`, `θ = ∑ a_i μ_i`, is measurable and has probability at
least `1 - ε`. -/
theorem behrensFisher_interval_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | ∑ i, a i * μ i ∈ Set.Icc
      (∑ i, a i * sampleMean (Y i ω) - fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))
      (∑ i, a i * sampleMean (Y i ω) + fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | ∑ i, a i * μ i ∈ Set.Icc
      (∑ i, a i * sampleMean (Y i ω) - fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))
      (∑ i, a i * sampleMean (Y i ω) + fiducialHalfWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} := by
  sorry

/-- **One-sided fiducial bound, from the raw samples.**  The event
`θ ∈ [∑ a_i x̄_i - d₊(S), ∞)` is measurable and has probability at least `1 - ε`.  Here `d₊` is
truncated at `0`, so this is the one-sided fiducial lower bound for `0 < ε ≤ 1/2`; for `ε > 1/2` the
statement still holds but is not about the fiducial bound. -/
theorem behrensFisher_lowerBound_samples (hn : ∀ i, 2 ≤ n i) (hσ : ∀ i, σ i ≠ 0) (a : ι → ℝ)
    (hYm : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (Measure.pi fun _ => gaussianReal (μ i) (σ i ^ 2)) P)
    (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {ω | ∑ i, a i * μ i ∈ Set.Ici
      (∑ i, a i * sampleMean (Y i ω) - fiducialUpperWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} ∧
    ENNReal.ofReal (1 - ε) ≤ P {ω | ∑ i, a i * μ i ∈ Set.Ici
      (∑ i, a i * sampleMean (Y i ω) - fiducialUpperWidth (fun i => n i - 1) ε
        (fun i => |a i| * Real.sqrt (sampleVariance (Y i ω)) / Real.sqrt (n i)))} := by
  sorry

end Samples

end BehrensFisher
