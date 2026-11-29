# A standardized-gap inequality for concave functions (MathOverflow 476278), finitely supported case

A Palomar-ready Lean project answering [MathOverflow 476278](https://mathoverflow.net/questions/476278) (Alireza
Bakhtiari, 2024) **yes** for finitely supported laws: for `f` concave, `X` taking finitely many values (weights
`p i ≥ 0` summing to 1) and `M` an upper bound of those values,

    (f(M) − E f(X)) / sd f(X)  ≤  (M − E X) / sd X,

with expectations and population standard deviations written as finite sums and Lean's `x / 0 = 0`.
For non-decreasing `f` (the question's case) the inequality is known from Lorenz-order theory (Fellman 1976,
Jakobsson 1976, Kakwani 1977); the proof here is elementary and does not use monotonicity.

Compared declarations: `MO476278Check.general` (any `f` concave on a set containing `M` and the points, any
upper bound `M`) and `MO476278Check.as_asked` (the question's hypotheses read on `[0, ∞)`, where the points lie,
`M = xₙ`; a concave `f : ℝ → ℝ₊` on all of `ℝ` would be constant). Not formalized: laws with infinite support and the
equality case.

- `Challenge.lean`: the two statements; imports only Mathlib.
- `Solution.lean`: proves them from `MO476278.main` and `MO476278.mo476278`.
- `MO476278/Proof.lean`: the proof (chord slopes, a Chebyshev-type double sum, a square completion).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

First published in [koolkao/mo476278-concave-cv](https://github.com/koolkao/mo476278-concave-cv)
(v0.1.0, commit `2ee94dfeaa670a0976fc79c717e787fbc55f2099`, Lean v4.33.1; concept doi:10.5281/zenodo.24622343).

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Checked locally (29 Nov 2026, macOS):
`lake build`, then `lake comparator` with the Lean kernel, NanoDa and con-ron, without the `bwrap` sandbox.

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`. The question is
paraphrased from MathOverflow (CC BY-SA 4.0).

Submit through the [Palomar submission form](https://submit.palomar-registry.org/): project path
`palomar/mo476278-concave-cv`, Comparator path `palomar/mo476278-concave-cv/comparator.json`.
