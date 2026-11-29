/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import MO476278

/-!
# Solution

Proves `MO476278Check.general` and `MO476278Check.as_asked` from `MO476278.main` and `MO476278.mo476278`
(`MO476278/Proof.lean`), as in the source repository's `Check.lean`.
-/

@[expose] public section

namespace MO476278Check

open Finset

theorem general (n : ℕ) (x p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (M : ℝ)
    (hM : ∀ i, x i ≤ M) (s : Set ℝ) (f : ℝ → ℝ) (hf : ConcaveOn ℝ s f) (hMs : M ∈ s)
    (hxs : ∀ i, x i ∈ s) :
    (f M - ∑ i, p i * f (x i)) / Real.sqrt (∑ i, p i * (f (x i) - ∑ j, p j * f (x j)) ^ 2) ≤
      (M - ∑ i, p i * x i) / Real.sqrt (∑ i, p i * (x i - ∑ j, p j * x j) ^ 2) :=
  MO476278.main p x hp h1 M hM f hf hMs hxs

theorem as_asked (n : ℕ) (x : Fin (n + 1) → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hmono : Monotone x)
    (p : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) (hfm : MonotoneOn f (Set.Ici 0))
    (hfnonneg : ∀ t, 0 ≤ t → 0 ≤ f t) :
    (f (x (Fin.last n)) - ∑ i, p i * f (x i)) /
        Real.sqrt (∑ i, p i * (f (x i) - ∑ j, p j * f (x j)) ^ 2) ≤
      (x (Fin.last n) - ∑ i, p i * x i) / Real.sqrt (∑ i, p i * (x i - ∑ j, p j * x j) ^ 2) :=
  MO476278.mo476278 n x hx0 hmono p hp h1 f hf hfm hfnonneg

end MO476278Check
