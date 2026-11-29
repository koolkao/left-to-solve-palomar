# Circular-arc graphs are chromatic-choosable (Rongchuan Tao's Theorem 1.1)

A Palomar-ready Lean project for

> **Theorem 1.1** (Rongchuan Tao, *List colouring of circular-arc graphs*,
> [arXiv:2611.20947v1](https://arxiv.org/abs/2611.20947v1), 16 Nov 2026). For every circular-arc graph `G`,
> `χ(G) = χ_L(G)`.

**The theorem and its proof are Tao's.** This entry is a formalization of his proof; please cite his
paper for the mathematics. The theorem answers [MathOverflow 456166](https://mathoverflow.net/questions/456166),
which reports that Prowse and Woodall (Graphs Combin. 19 (2003)) proved the equality for powers of cycles and
conjectured it for all circular-arc graphs.

Compared declarations (namespace `CircularArcChoosability`):

- `isKChoosable_of_colorable`: for a finite vertex type, a `k`-colourable intersection graph of an
  indexed family of nonempty closed arcs of `ℝ / ℤ` is `k`-choosable (every `k`).
- `tao_theorem_1_1`: for the intersection graph of a set of distinct nonempty closed arcs of
  `AddCircle (1 : ℝ)` on a finite vertex type, `G.chromaticNumber = chiL G`, with the list chromatic number
  `chiL` defined in the Challenge.

Files:

- `Challenge.lean`: the definitions and both statements, importing only Mathlib; each `sorry` is deliberate.
- `Solution.lean`: imports the library, which proves both declarations under the same names.
- `TaoCircularArc/`: the definitions (`Defs`) and the proof, following Tao: `Coefficient` (Tao's Lemma 3.1,
  an equal-size case of Schauz's coefficient formula), `GraphPolynomial` (the graph polynomial and Mathlib's combinatorial
  Nullstellensatz), `ArcExtension` (each arc extended to the next start of its colour class), `Main`,
  `ChromaticNumber` (the `χ = χ_L` form).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

The Lean development was first published in
[koolkao/tao-circular-arc-lean](https://github.com/koolkao/tao-circular-arc-lean) (v1.0.2, commit
`9caa3a4b6f3a6573e2c131ed03342c025069d401`, Lean v4.33.1, Zenodo concept doi:10.5281/zenodo.24628619). The
same author's v4.36 port was merged into [LeanPool](https://github.com/LeanPool/lean-pool) as
`CircularArcChoosability` (PR #1072, commit `a81b589c8a852c75d03cff1ac873920cb8bc8441`); `TaoCircularArc/`
copies its six files (`Defs` and five proof files) with the module paths renamed. `IsKChoosable` is adapted from
`SimpleGraph.IsKChoosable` in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(Apache-2.0).

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Check

Checked locally (29 Nov 2026, Lean v4.36.0, macOS): `lake build`, then `lake comparator` with the Lean kernel,
NanoDa and con-ron, without the `bwrap` sandbox; Palomar reruns the check sandboxed. The source repository was
built separately on Lean v4.33.1 / Mathlib `0df444a`.

```text
lake exe cache get
lake build
lake comparator --config comparator.json     # needs bwrap (Linux); or ../../scripts/verify-entry.sh
```

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`.

Submit through the [Palomar submission form](https://submit.palomar-registry.org/): the
`left-to-solve-palomar` repository at a full commit SHA, project path `palomar/tao-circular-arc`,
Comparator path `palomar/tao-circular-arc/comparator.json`.
