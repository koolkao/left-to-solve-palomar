# Validity of the Behrens–Fisher solution (Gunnar Taraldsen's theorem), formalized in Lean

A Palomar-ready Lean formalization of **Gunnar Taraldsen, *Validity of the Behrens–Fisher solution*,
[arXiv:2611.06987](https://arxiv.org/abs/2611.06987) v2 (6 Nov 2026)**. The theorem and its proof are
Taraldsen's; this entry contributes only the formalization, which follows his argument.

The theorem. Let `Y_i = (Y_{i1}, …, Y_{in_i})` be independent samples, the `Y_{ij}` i.i.d. `N(μ_i, σ_i²)` with
`σ_i > 0` and `n_i ≥ 2`, with sample means `x̄_i` and sample standard deviations `s_i`. For any coefficients `a_i`,
the Behrens–Fisher fiducial interval for `θ = ∑ a_i μ_i`,

    ∑ a_i x̄_i ± d*(S),   S_i = |a_i| s_i / √n_i,   d*(S) = (1 − ε)-quantile of |∑ S_i T_i|,  T_i ~ t_{n_i − 1} independent,

covers `θ` with probability at least `1 − ε`, whatever the unknown variances. Robinson (1976) found this
numerically for two groups; Lehmann and Romano (*Testing Statistical Hypotheses*, 4th ed., 2022, p. 517) state it
as an unproved conjecture.

What is proved (`Challenge.lean` states it; it imports only Mathlib and defines everything else it uses):

- `BehrensFisher.behrensFisher_conservative_samples`: the theorem, from the raw samples, for any finite index type
  of groups, any coefficients (zero allowed) and every `ε > 0`.
- `BehrensFisher.behrensFisher_conservative_oneSided_samples`: `θ ≥ ∑ a_i x̄_i − d₊(S)` with probability at least
  `1 − ε`, `d₊` the `(1 − ε)`-quantile of `∑ S_i T_i` truncated at `0`. This is the one-sided fiducial bound for
  `0 < ε ≤ 1/2` (the quantile is `≥ 0`, and `0` at `ε = 1/2`); for `ε > 1/2` the statement still holds but is not
  about the fiducial bound. The paper has no separate one-sided theorem; this is its Theorem 1 with the
  non-symmetric `N x = max x 0`, which its remark after Theorem 1 allows.
- `BehrensFisher.behrensFisher_conservative`, `…_oneSided`: the same in Taraldsen's model of sufficient
  statistics.
- `BehrensFisher.plugin_inequality` (Theorem 1), `BehrensFisher.gaussian_concentration` (Proposition 1),
  `BehrensFisher.fiducialHalfWidth_spec` (the quantile properties of Lemma 1 for the Student `d*`: nonnegative,
  attained, minimal, positively homogeneous; Lemma 1's measurability of `d*`, proved in the paper, is not
  formalized).

Caveats, as the Lean states them:

- **Outer measure.** Coverage is `ENNReal.ofReal (1 - ε) ≤ P {ω | …}`. Measurability of `d*` in `S` is not proved,
  so the coverage event is not known to be measurable and `P` of it is Mathlib's outer measure (the usual
  probability whenever the event is measurable). This is a limitation of the formalization, not of Taraldsen's
  proof: his paper proves measurability of `d*` (Lemma 1), so coverage holds directly as claimed; the Lean
  statement gives a lower bound for Mathlib's outer measure because that measurability step is not yet
  formalized.
- **Measurability of the samples.** Each `Y i` is assumed measurable, on top of its law (`HasLaw` gives only
  a.e.-measurability); the sufficient-statistic forms likewise assume `xbar i`, `s i` measurable and `s i ≥ 0`.
- For `ε ≥ 1` every coverage statement is trivial (`ENNReal.ofReal (1 - ε) = 0`); the widths are quantiles for `0 < ε < 1`.
- Location errors are real (the paper allows a Banach space). Theorem 1 is slightly more general than the paper:
  `S > 0` only almost surely, `d` need not be measurable, any `ε`.

Student's theorem (for a normal sample, `x̄ ⊥ s²`, `x̄ ~ N(μ, σ²/n)`, `(n − 1)s²/σ² ~ χ²_{n−1}`), which links the
samples to Taraldsen's model, is classical; it is proved in `BehrensFisher/Student.lean` by a Helmert-type
orthonormal change of basis, with the `χ²` law identified by moment-generating functions.

Files:

- `Challenge.lean`: the definitions and the seven statements.
- `Solution.lean`: imports the proofs.
- `BehrensFisher/`: `Student.lean` (Student's theorem), `Defs.lean`, `Threshold.lean`, `PlugIn.lean`
  (Theorem 1), `Gaussian.lean` (Proposition 1), `Model.lean` (Lemma 1, the reduction to Theorem 1), `Main.lean`.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Checked locally (30 Nov 2026, macOS):
`lake build`, then `lake comparator` with the Lean kernel, NanoDa and con-ron, without the `bwrap` sandbox.
No axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

References:

- G. Taraldsen, *Validity of the Behrens–Fisher solution*, [arXiv:2611.06987](https://arxiv.org/abs/2611.06987)
  (v2, 6 Nov 2026): the theorem and the proof formalized here.
- G. Taraldsen, *The Behrens–Fisher problem is solved*, preprint (2026),
  [doi:10.13140/RG.2.2.29622.25927](https://doi.org/10.13140/RG.2.2.29622.25927): his companion note.
- G. K. Robinson, *Properties of Student's t and of the Behrens–Fisher solution to the two means problem*,
  Annals of Statistics 4(5) (1976), 963–971, [doi:10.1214/aos/1176343594](https://doi.org/10.1214/aos/1176343594).
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 4th ed., Springer (2022), §10.6, p. 517,
  [doi:10.1007/978-3-030-70578-7](https://doi.org/10.1007/978-3-030-70578-7).

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`.

Submit through the [Palomar submission form](https://submit.palomar-registry.org/): project path
`palomar/taraldsen-behrens-fisher`, Comparator path `palomar/taraldsen-behrens-fisher/comparator.json`.
