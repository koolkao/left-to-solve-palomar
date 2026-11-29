/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import Mathlib

/-!
# Maximal joint entropy of independent `X`, `Y` with a given `P(X = Y) < 1/q`, for even `q` (MathOverflow 293913)

Question (Nikita, MathOverflow 293913, 2018; CC BY-SA 3.0). Consider two independent random variables `X` and
`Y` with values in `A = {0, 1, …, q-1}`, and suppose `P(X = Y) = ε`. What is the maximal entropy `H(X, Y)`, and at
which distribution is it attained? (The asker conjectures an answer that, as a comment notes, cannot apply when
`ε < 1/q`.)

Answer for even `q` and `0 ≤ ε < 1/q` (Theorem 2 of <https://github.com/koolkao/mo293913-coincidence-entropy>):
the maximal joint entropy is `q (η(h) + η(ℓ))`, `η(t) = -t log t` (natural logarithm), `h, ℓ = (1 ± √(1 - qε))/q`,
and it is attained. The statements assert that some pair attains it; the source's maximiser (`X` takes half the
values with probability `h`, the others with `ℓ`, and `Y` the other way round) is the proof's witness and is not
part of the statements. Only this case is stated here. Not stated: `ε ≥ 1/q` (the asker's conjecture, proved on paper in
the source), odd `q` (partly settled in the source with computer-assisted proofs, partly open), and the uniqueness
of the maximisers.

Translation: `X` and `Y` are given by their laws `p r : Fin q → ℝ` (non-negative, summing to `1`); by independence
`P(X = i, Y = j) = p i * r j`, `P(X = Y) = ∑ i, p i * r i`, and `H(X, Y) = ∑ i, ∑ j, η(p i * r j)` with
`η = Real.negMulLog` (`η 0 = 0`). Two formulations, both from the source: `MO293913Check.theorem2` (bound and
attainment written out; the source's `Check.lean`) and `OMA.solution` (the maximum as an `IsGreatest`; the
source's Left to Solve-style statement `MO293913Statement.lean`). `0 ≤ ε` holds for every realizable
`ε = P(X = Y)`, but it is needed as a hypothesis (for `ε < 0` no pair exists, so attainment would fail);
`0 < q` with `Even q` means `q ≥ 2`, and `1 / q` is real division.
-/

@[expose] public section

open Real

/-- **MathOverflow 293913, even `q`, `0 ≤ ε < 1/q`**: every pair of laws with `P(X = Y) = ε` has joint entropy at
most `q (η(h) + η(ℓ))`, and some pair attains it. -/
theorem MO293913Check.theorem2 (q : ℕ) (hq : Even q) (hq0 : 0 < q) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / q) :
    (∀ p r : Fin q → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, 0 ≤ r i) → ∑ i, r i = 1 →
        ∑ i, p i * r i = ε →
        ∑ i, ∑ j, negMulLog (p i * r j) ≤
          q * (negMulLog ((1 + √(1 - q * ε)) / q) + negMulLog ((1 - √(1 - q * ε)) / q))) ∧
    ∃ p r : Fin q → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 ∧
        ∑ i, p i * r i = ε ∧
        ∑ i, ∑ j, negMulLog (p i * r j) =
          q * (negMulLog ((1 + √(1 - q * ε)) / q) + negMulLog ((1 - √(1 - q * ε)) / q)) := by
  sorry

namespace OMA.S_mo_293913

/-- The joint entropies `H(X, Y)` of independent `X`, `Y` on `Fin q` with `P(X = Y) = ε`. -/
def entropies (q : ℕ) (ε : ℝ) : Set ℝ :=
  {H | ∃ p r : Fin q → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 ∧
    ∑ i, p i * r i = ε ∧ H = ∑ i, ∑ j, Real.negMulLog (p i * r j)}

/-- MathOverflow 293913 for even `q` and `ε < 1/q`: the maximal joint entropy is
`q (η(h) + η(ℓ))` with `h, ℓ = (1 ± √(1 - qε))/q`. -/
def Main : Prop :=
    ∀ q : ℕ, Even q → 0 < q → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / q →
      IsGreatest (entropies q ε)
        (q * (Real.negMulLog ((1 + Real.sqrt (1 - q * ε)) / q) +
          Real.negMulLog ((1 - Real.sqrt (1 - q * ε)) / q)))

end OMA.S_mo_293913

/-- The same answer (even `q`, `0 ≤ ε < 1/q`), as a greatest element. -/
theorem OMA.solution : OMA.S_mo_293913.Main := by
  sorry
