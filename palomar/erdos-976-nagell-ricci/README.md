# F_f(n) ≫ n log n for the greatest prime factor of ∏ f(m) (Erdős Problem 976, Nagell–Ricci)

A Palomar-ready Lean project for `Erdos976.erdos_976.variants.nagell_ricci` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `9097e2f`).

- `Challenge.lean`: the statement, with the formal-conjectures definitions it uses copied in. It imports
  only Mathlib, and its one `sorry` is deliberate.
- `Solution.lean`: proves the same declaration from the proof development in `NagellRicci/`.
- `NagellRicci/Defs.lean`: the same definitions, used by the proof development.
- `NagellRicci/Proof.lean`: the proof, ported from the Left to Solve file
  [`proofs/Erdos976.erdos_976.variants.nagell_ricci.lean`](https://github.com/lefttosolve2/open-math-agents/blob/f22fd444d8ae869d82f3a9c89f3e8f9757f4546b/proofs/Erdos976.erdos_976.variants.nagell_ricci.lean) (Lean v4.33.1,
  merged in Left to Solve PR [#6259](https://github.com/lefttosolve2/open-math-agents/pull/6259)) to Lean v4.36.0 and the module system. Comments marked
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
`left-to-solve-palomar` repository at a full commit SHA, project path `palomar/erdos-976-nagell-ricci`, Comparator path
`palomar/erdos-976-nagell-ricci/comparator.json`. Every `.lean` file of that repository uses the module system
(`scripts/check-lean-sources.py`).
