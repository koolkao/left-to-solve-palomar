/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/mo293913-coincidence-entropy (v0.8.1, commit
263b08f27e996583918259bd597a30783b4e1662; this file unchanged since v0.2.0, a7a4608; file MO293913Statement.lean) to Lean v4.36.0
and the module system.
-/
module

public import Mathlib

/-!
# Maximizing the joint entropy given the probability of equality

Source: https://mathoverflow.net/questions/293913
Credit: @koolkao

Question (Nikita, MathOverflow 293913, 2018; CC BY-SA 3.0). Consider 2 independent random
variables `X` and `Y` with values in `A = {0, 1, …, q-1}`. Suppose that `P(X=Y)` is equal to some
constant `ε`. What is the maximal entropy `H(X, Y)`? At which distribution this maximum is attained?
My hypothesis is that the distribution `P(X=0)=P(Y=0)=α`, `P(X=k)=P(Y=k)=(1-α)/(q-1)`,
`k=1,…,q-1` gives the optimal answer, where `α` is calculated from equation
`α²+(1-α)²/(q-1)=ε`. […]

A comment on the question points out that the hypothesis cannot apply when `ε < 1/q`, since
identically distributed `X`, `Y` have `P(X=Y) ≥ 1/q`. `main` answers the question in that regime
for even `q`: the maximal entropy is `q · (η(h) + η(ℓ))`, where `η(t) = -t log t`,
`h = (1 + √(1 - qε))/q` and `ℓ = (1 - √(1 - qε))/q`, and it is attained (for instance) when
`X` takes each of `q/2` values with probability `h` and the others with probability `ℓ`, and `Y`
the other way round.

Translation choices:
* `X` and `Y` are given by their laws `p r : Fin q → ℝ` (non-negative, summing to `1`); by
  independence `P(X = i, Y = j) = p i * r j`, `P(X = Y) = ∑ i, p i * r i`, and the joint entropy is
  `H(X, Y) = ∑ i, ∑ j, η(p i * r j)` with `η = Real.negMulLog` (natural logarithm, `η 0 = 0`);
* "the maximal entropy" is read as the greatest element (`IsGreatest`) of the set of joint
  entropies of all such pairs with `P(X = Y) = ε`; the witness in the proof shows where it is
  attained;
* only the case `q` even, `0 ≤ ε < 1/q` is stated (`q ≥ 2`; `ε ≥ 0` is automatic). Not stated:
  `ε ≥ 1/q` (the asker's hypothesis), odd `q` with `ε < 1/q`, and the full list of maximizers.

Status: MathOverflow 293913 had no answers in November 2026.
-/

@[expose] public section

namespace OMA.S_mo_293913

/-- The joint entropies `H(X, Y)` of independent `X`, `Y` on `Fin q` with `P(X = Y) = ε`. -/
def entropies (q : ℕ) (ε : ℝ) : Set ℝ :=
  {H | ∃ p r : Fin q → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 ∧
    ∑ i, p i * r i = ε ∧ H = ∑ i, ∑ j, Real.negMulLog (p i * r j)}

/-- MathOverflow 293913 for even `q` and `ε < 1/q`: the maximal joint entropy is
`q (η(h) + η(ℓ))` with `h, ℓ = (1 ± √(1 - qε))/q`. (In this repository the statement is a `Prop`;
a Left to Solve statement file would state the same proposition as a theorem to be proved.) -/
def Main : Prop :=
    ∀ q : ℕ, Even q → 0 < q → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / q →
      IsGreatest (entropies q ε)
        (q * (Real.negMulLog ((1 + Real.sqrt (1 - q * ε)) / q) +
          Real.negMulLog ((1 - Real.sqrt (1 - q * ε)) / q)))

end OMA.S_mo_293913
