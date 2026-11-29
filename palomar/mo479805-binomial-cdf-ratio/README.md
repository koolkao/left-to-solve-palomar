# A ratio inequality for binomial distribution functions (MathOverflow 479805)

A Palomar-ready Lean project answering [MathOverflow 479805](https://mathoverflow.net/questions/479805) (Marcos
Kiwi, 2024) **yes**: for `X ~ Bin(n, p)`, `Y ~ Bin(m, p)`, `n > m`, `0 < p < 1` and every `k ∈ {1, …, m − 1}`,

    (1/(m−k)) · (F_Y(k) + F_Y(k+1)) / (F_Y(k−1) + F_Y(k))  ≥  (1/(n−k)) · (F_X(k) + F_X(k+1)) / (F_X(k−1) + F_X(k)).

Compared declaration: `MO479805Check.as_asked` (non-strict, as asked).

- `Challenge.lean`: the statement, with the binomial distribution function `F` written out; imports only Mathlib.
- `Solution.lean`: proves it from `MO479805.main`.
- `MO479805/Proof.lean`: the proof (beta-integral representation, one integration by parts, positivity of moment
  combinations).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

First published in [koolkao/mo479805-binomial-cdf-ratio](https://github.com/koolkao/mo479805-binomial-cdf-ratio)
(v0.1.0, commit `b0d2f870d019e9a48928a980107b26dce90d17aa`, Lean v4.33.1; concept doi:10.5281/zenodo.24622345).

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Checked locally (29 Nov 2026, macOS):
`lake build`, then `lake comparator` with the Lean kernel, NanoDa and con-ron, without the `bwrap` sandbox.

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`. The question is
paraphrased from MathOverflow (CC BY-SA 4.0).

Submit through the [Palomar submission form](https://submit.palomar-registry.org/): project path
`palomar/mo479805-binomial-cdf-ratio`, Comparator path `palomar/mo479805-binomial-cdf-ratio/comparator.json`.
