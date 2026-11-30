# Bondy's longest-cycle conjecture for n ≥ 5k² + 7k (Ma–Ning–Zhao 2026, Theorem 1.1)

A Palomar-ready Lean project for `Arxiv.«2606.03696».bondy_conjecture.variants.large_explicit` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `9097e2f`).

- `Challenge.lean`: the statement, with the formal-conjectures definitions it uses copied in. It imports
  only Mathlib, and its one `sorry` is deliberate.
- `Solution.lean`: proves the same declaration from the proof development in `BondyLargeExplicit/`.
- `BondyLargeExplicit/Defs.lean`: the same definitions, used by the proof development.
- `BondyLargeExplicit/Proof.lean`: the proof, ported from the Left to Solve file
  [`proofs/Arxiv.2606.03696.bondy_conjecture.variants.large_explicit.lean`](https://github.com/lefttosolve2/open-math-agents/blob/b038493e82cdaa9b68302665a162289cab7eb771/proofs/Arxiv.2606.03696.bondy_conjecture.variants.large_explicit.lean) (Lean v4.33.1,
  merged in Left to Solve PR [#7971](https://github.com/lefttosolve2/open-math-agents/pull/7971)) to Lean v4.36.0 and the module system. Comments marked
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
`left-to-solve-palomar` repository at a full commit SHA, project path `palomar/bondy-longest-cycles-large-explicit`, Comparator path
`palomar/bondy-longest-cycles-large-explicit/comparator.json`. Every `.lean` file of that repository uses the module system
(`scripts/check-lean-sources.py`).
