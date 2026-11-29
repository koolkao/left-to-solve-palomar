# Maximal joint entropy of independent X, Y with P(X = Y) = ε < 1/q, even q (MathOverflow 293913)

A Palomar-ready Lean project answering one case of [MathOverflow 293913](https://mathoverflow.net/questions/293913)
(Nikita, 2018): for independent `X`, `Y` with values in `{0, …, q−1}`, `q` even, and `P(X = Y) = ε` with
`0 ≤ ε < 1/q`, the maximal joint entropy is

    H(X, Y) = q (η(h) + η(ℓ)),   η(t) = −t log t (natural log, η(0) = 0),   h, ℓ = (1 ± √(1 − qε))/q,

and it is attained. The statements assert that some pair attains it; the proof's witness is `X` taking half the
values with probability `h` and the others with probability `ℓ`, and `Y` the other way round.

Compared declarations: `MO293913Check.theorem2` (bound and attainment) and `OMA.solution` (the same as an
`IsGreatest`). Only this case (Theorem 2 of the source) is machine-checked. Not formalized: `ε ≥ 1/q` (the asker's
conjecture, proved on paper in the source), odd `q` (partly settled in the source, partly open), and uniqueness of
the maximisers.

- `Challenge.lean`: the definitions and statements; imports only Mathlib.
- `Solution.lean`: imports the proofs.
- `MO293913/Statement.lean`, `MO293913/Proof.lean`, `MO293913/Check.lean`: the source's `MO293913Statement.lean`,
  `MO293913.lean` and `Check.lean`.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

First published in [koolkao/mo293913-coincidence-entropy](https://github.com/koolkao/mo293913-coincidence-entropy)
(Lean files from v0.2.0, unchanged through v0.8.1, commit `263b08f27e996583918259bd597a30783b4e1662`, Lean v4.33.1;
concept doi:10.5281/zenodo.24622349).

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Checked locally (29 Nov 2026, macOS):
`lake build`, then `lake comparator` with the Lean kernel, NanoDa and con-ron, without the `bwrap` sandbox.

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`. The question is
quoted from MathOverflow (CC BY-SA 3.0).

Submit through the [Palomar submission form](https://submit.palomar-registry.org/): project path
`palomar/mo293913-coincidence-entropy`, Comparator path `palomar/mo293913-coincidence-entropy/comparator.json`.
