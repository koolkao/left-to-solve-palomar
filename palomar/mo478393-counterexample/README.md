# The absolute-value inequality of MathOverflow 478393 is false (a counterexample in ℝ²)

A Palomar-ready Lean project answering [MathOverflow 478393](https://mathoverflow.net/questions/478393) (Alireza
Bakhtiari, 2024) **no**. For random vectors `X, Y ∈ ℝ^d` with finite ranges and `Ŷ` a copy of `Y` independent of
`X`, the conjectured inequality

    E[ |XᵀY| − E[|XᵀŶ| | X] ]²  ≤  d · E[ (|XᵀŶ| − E[|XᵀŶ| | X])² ]

fails for `d = 2`: `X` uniform on `(1,0), (1,1), (0,1), (−1,1)` and `Y = X` rotated by 90° give left side 49/64
and right side 11/16. The square-inside reading fails for the same law.

Compared declarations: `MO478393Check.not_conjecture`, `.not_conjecture_inside`, `.exists_counterexample_two`
(random vectors on a finite probability space with an explicit independent copy) and `MO478393.disproof` (joint
probability matrix). Only the `d = 2` counterexample is machine-checked; the source's paper results for `d ≥ 3`
(false) and `d = 1` (true) are not formalized here.

- `Challenge.lean`: the definitions and the four statements; imports only Mathlib.
- `Solution.lean`: imports the proofs.
- `MO478393/Check.lean`, `MO478393/Proof.lean`: the source's `Check.lean` and `MO478393.lean`.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

First published in [koolkao/mo478393-counterexample](https://github.com/koolkao/mo478393-counterexample)
(v1.0.0, commit `496015c198de75cc5c4edc75723b6469d0ad43d1`, Lean v4.33.1; concept doi:10.5281/zenodo.24614184).

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Checked locally (29 Nov 2026, macOS):
`lake build`, then `lake comparator` with the Lean kernel, NanoDa and con-ron, without the `bwrap` sandbox.

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`. The question is
quoted from MathOverflow (CC BY-SA 4.0).

Submit through the [Palomar submission form](https://submit.palomar-registry.org/): project path
`palomar/mo478393-counterexample`, Comparator path `palomar/mo478393-counterexample/comparator.json`.
