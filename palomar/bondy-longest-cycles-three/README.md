# Bondy's longest-cycle conjecture for k = 3

A Palomar-ready Lean project for `Arxiv.«2606.03696».bondy_conjecture.variants.three` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `9097e2f`).

- `Challenge.lean`: the statement, with the formal-conjectures definitions it uses copied in. It imports
  only Mathlib, and its one `sorry` is deliberate.
- `Solution.lean`: proves the same declaration from the proof development in `BondyThree/`.
- `BondyThree/Defs.lean`: the same definitions, used by the proof development.
- `BondyThree/Proof.lean`: the proof, ported from the Left to Solve file
  [`proofs/Arxiv.2606.03696.bondy_conjecture.variants.three.lean`](https://github.com/lefttosolve2/open-math-agents/blob/da45ae365c4b6078cd138bb913340e2ae8005692/proofs/Arxiv.2606.03696.bondy_conjecture.variants.three.lean) (Lean v4.33.1,
  merged in Left to Solve PR [#5825](https://github.com/lefttosolve2/open-math-agents/pull/5825)) to Lean v4.36.0 and the module system. Comments marked
  `Port` explain each change; the mathematics is unchanged.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (the `v4.36.0` tag).

## Check

```text
lake exe cache get
lake build
lake comparator --config comparator.json     # needs bwrap (Linux); see the template's scripts/verify-comparator.sh
```

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`.

Submit through the [Palomar submission form](https://submit.palomar-registry.org/): the
`left-to-solve-palomar` repository at a full commit SHA, project path `palomar/bondy-longest-cycles-three`, Comparator path
`palomar/bondy-longest-cycles-three/comparator.json`. Every `.lean` file of that repository uses the module system
(`scripts/check-lean-sources.py`).
