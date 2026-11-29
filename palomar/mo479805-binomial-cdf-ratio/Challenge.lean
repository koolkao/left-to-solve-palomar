/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import Mathlib

/-!
# A ratio inequality for binomial distribution functions (MathOverflow 479805)

Question (Marcos Kiwi, MathOverflow 479805, 2024; CC BY-SA 4.0). Let `F_Z` be the distribution function of `Z`,
`X ~ Bin(n, p)`, `Y ~ Bin(m, p)`, `n > m`. Does
`(1/(m−k)) · (F_Y(k) + F_Y(k+1)) / (F_Y(k−1) + F_Y(k)) ≥ (1/(n−k)) · (F_X(k) + F_X(k+1)) / (F_X(k−1) + F_X(k))`
hold for every `k ∈ {1, …, m−1}`?

Answer (Ming-Chih Kao, 2026, <https://github.com/koolkao/mo479805-binomial-cdf-ratio>): yes, for every
`0 < p < 1`. `F n p t` below is `P(Bin(n, p) ≤ t) = ∑_{i ≤ t} C(n, i) pⁱ (1 − p)ⁿ⁻ⁱ`, written out from the
definition of the binomial law. The statement follows that repository's independent restatement `Check.lean`.
Real division is Lean's (`x / 0 = 0`), but for `0 < p < 1` and `1 ≤ k ≤ m - 1 < n` every denominator is
positive (`m - k ≥ 1`, and the distribution functions are positive). Strictness, also proved on paper in the
source, is not stated.
-/

@[expose] public section

namespace MO479805Check

open Finset

/-- `P(Bin(n, p) ≤ t) = ∑_{i ≤ t} C(n, i) p^i (1 - p)^(n - i)`. -/
noncomputable def F (n : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range (t + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)

/-- **MathOverflow 479805, answered yes**: the inequality asked, for every `0 < p < 1`, `n > m` and `1 ≤ k ≤ m - 1`. -/
theorem as_asked (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n m : ℕ) (hmn : n > m) (k : ℕ)
    (hk : k ∈ Icc 1 (m - 1)) :
    1 / ((m : ℝ) - k) * (F m p k + F m p (k + 1)) / (F m p (k - 1) + F m p k) ≥
      1 / ((n : ℝ) - k) * (F n p k + F n p (k + 1)) / (F n p (k - 1) + F n p k) := by
  sorry

end MO479805Check
