# Erdős–Offord: random ±1 polynomials have (2/π + o(1)) log n real roots in probability (Erdős Problem 522, variant)

A Palomar-ready Lean project for `Erdos522.erdos_522.variants.number_real_roots` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `9097e2f`).

- `Challenge.lean`: the statement, with the formal-conjectures definitions it uses copied in. It imports
  only Mathlib, and its one `sorry` is deliberate.
- `Solution.lean`: proves the same declaration from the proof development in `KacRealRoots/`.
- `KacRealRoots/Defs.lean`: the same definitions, used by the proof development.
- `KacRealRoots/Proof.lean`: the proof, ported from the Left to Solve file
  [`proofs/Erdos522.erdos_522.variants.number_real_roots.lean`](https://github.com/lefttosolve2/open-math-agents/blob/9299ef555c4ffcc30abb79d8d7d63c4060ae4b12/proofs/Erdos522.erdos_522.variants.number_real_roots.lean) (Lean v4.33.1,
  merged in Left to Solve PR [#8980](https://github.com/lefttosolve2/open-math-agents/pull/8980)) to Lean v4.36.0 and the module system. Comments marked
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
`left-to-solve-palomar` repository at a full commit SHA, project path `palomar/erdos-522-number-real-roots`, Comparator path
`palomar/erdos-522-number-real-roots/comparator.json`. Every `.lean` file of that repository uses the module system
(`scripts/check-lean-sources.py`).
