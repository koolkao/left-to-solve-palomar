/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/mo293913-coincidence-entropy (v0.8.1, commit
263b08f27e996583918259bd597a30783b4e1662; this file unchanged since v0.2.0, a7a4608; file Check.lean) to Lean v4.36.0
and the module system.
-/
module

public import MO293913.Proof

/-!
# Independent check: Theorem 2 of NOTE.md, restated without the statement file's definitions

For even `q ≥ 2` and `0 ≤ ε < 1/q`: every pair of laws `p, r` on `Fin q` with `∑ p i * r i = ε` (that is,
`P(X = Y) = ε` for independent `X ~ p`, `Y ~ r`) has joint entropy
`H(X, Y) = ∑ i, ∑ j, η(p i * r j) ≤ q (η(h) + η(ℓ))`, `η = Real.negMulLog`, `h, ℓ = (1 ± √(1 - qε))/q`,
and some pair attains it.
-/

@[expose] public section

open Real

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
  obtain ⟨⟨p, r, hp, hp1, hr, hr1, he, hH⟩, hub⟩ := OMA.solution q hq hq0 ε hε0 hε1
  exact ⟨fun p r hp hp1 hr hr1 he => hub ⟨p, r, hp, hp1, hr, hr1, he, rfl⟩,
    p, r, hp, hp1, hr, hr1, he, hH.symm⟩

