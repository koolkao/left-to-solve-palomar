# The complement of the 9-cycle answers MathOverflow 381998

A Palomar-ready Lean project answering [MathOverflow 381998](https://mathoverflow.net/questions/381998) (Dominic
van der Zypen, 2021), which asks for a connected, non-complete, vertex-critical graph in which adding any missing
edge raises the Hadwiger number. The complement of the 9-cycle works: it is connected and not complete, has
chromatic number 5 and is vertex-critical, its Hadwiger number is 6, and adding any missing edge raises it to 7.

Compared declarations: `MO381998Check.check_connected`, `.check_not_complete`, `.check_chromatic`,
`.check_vertex_critical`, `.check_eta`, `.check_eta_add_edge`, `.check_answer` (definitions written out from the
question text; Hadwiger number as a greatest element) and `MO381998.answer` (the Left to Solve statement's
definitions). Only this 9-vertex example is machine-checked; the source's infinite family (complements of
`C_{4k+1}`, `k ≥ 2`) and its census of graphs on at most 10 vertices are not formalized here.

- `Challenge.lean`: the definitions and statements; imports only Mathlib.
- `Solution.lean`: imports the proofs.
- `MO381998/Proof.lean`, `MO381998/Check.lean`: the source's `MO381998.lean` and `Check.lean`.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

First published in [koolkao/mo381998-hadwiger-saturation](https://github.com/koolkao/mo381998-hadwiger-saturation)
(v1.0.0, commit `fd62668b84c97142d61cebc05ded4e7c9af4d1ce`, Lean v4.36.0; concept doi:10.5281/zenodo.24622339).

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Checked locally (29 Nov 2026, macOS):
`lake build`, then `lake comparator` with the Lean kernel, NanoDa and con-ron, without the `bwrap` sandbox.

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`. The question is
quoted from MathOverflow (CC BY-SA 4.0).

Submit through the [Palomar submission form](https://submit.palomar-registry.org/): project path
`palomar/mo381998-hadwiger-saturation`, Comparator path `palomar/mo381998-hadwiger-saturation/comparator.json`.
