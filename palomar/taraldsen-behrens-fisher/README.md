# Validity of the Behrens–Fisher solution (Gunnar Taraldsen's theorem), formalized in Lean

A Palomar-ready Lean formalization of **Gunnar Taraldsen, *Validity of the Behrens–Fisher solution*,
[arXiv:2611.06987](https://arxiv.org/abs/2611.06987) v2 (6 Nov 2026)**. The theorem and its proof are
Taraldsen's; this entry contributes only the formalization, which follows his argument. See also his companion
note *The Behrens–Fisher problem is solved*, [doi:10.13140/RG.2.2.29622.25927](https://doi.org/10.13140/RG.2.2.29622.25927).

The theorem. Let `Y_i = (Y_{i1}, …, Y_{in_i})` be independent samples, the `Y_{ij}` i.i.d. `N(μ_i, σ_i²)` with
`σ_i > 0` and `n_i ≥ 2`, with sample means `x̄_i` and sample standard deviations `s_i`. For any coefficients `a_i`,
the Behrens–Fisher fiducial interval for `θ = ∑ a_i μ_i`,

    ∑ a_i x̄_i ± d*(S),   S_i = |a_i| s_i / √n_i,   d*(S) = (1 − ε)-quantile of |∑ S_i T_i|,  T_i ~ t_{n_i − 1} independent,

covers `θ` with probability at least `1 − ε`, whatever the unknown variances. Coverage is stated directly, as in
the paper: the coverage event is proved measurable (the measurability of `d*` is formalized following Taraldsen's
Lemma 1) and its probability is at least `1 − ε`. Robinson (1976) found this
numerically for two groups; Lehmann and Romano (*Testing Statistical Hypotheses*, 4th ed., 2022, p. 517) state it
as an unproved conjecture.

What is proved (`Challenge.lean` states it; it imports only Mathlib and defines everything else it uses):

- `BehrensFisher.behrensFisher_conservative_samples`: the theorem, from the raw samples, for any finite index type
  of groups, any coefficients (zero allowed) and every `ε > 0`: the event `|∑ a_i x̄_i − θ| ≤ d*(S)` is measurable
  and has probability at least `1 − ε` (`MeasurableSet E ∧ ENNReal.ofReal (1 - ε) ≤ P E`).
  `BehrensFisher.behrensFisher_interval_samples` is the same with the event written as
  `θ ∈ [∑ a_i x̄_i − d*(S), ∑ a_i x̄_i + d*(S)]`.
- `BehrensFisher.behrensFisher_conservative_oneSided_samples`: the event `θ ≥ ∑ a_i x̄_i − d₊(S)` is measurable and
  has probability at least `1 − ε`
  (`BehrensFisher.behrensFisher_lowerBound_samples`: the same as `θ ∈ [∑ a_i x̄_i − d₊(S), ∞)`), `d₊` the `(1 − ε)`-quantile of `∑ S_i T_i` truncated at `0`. This is the one-sided fiducial bound for
  `0 < ε ≤ 1/2` (the quantile is `≥ 0`, and `0` at `ε = 1/2`); for `1/2 < ε < 1` and `S ≠ 0` the signed quantile is
  negative and `d₊ = 0`, so the statement still holds but is not about the fiducial bound. The paper has no separate one-sided theorem; this is its Theorem 1 with the
  non-symmetric `N x = max x 0`, which its remark after Theorem 1 allows.
- `BehrensFisher.behrensFisher_conservative`, `…_oneSided`: the same in Taraldsen's model of sufficient
  statistics.
- `BehrensFisher.plugin_inequality` (Theorem 1 for an arbitrary threshold `d`),
  `BehrensFisher.plugin_inequality_measurable` (Theorem 1 as the paper states it, for a measurable `d`: the event
  is measurable and has probability at least `1 − ε`), `BehrensFisher.gaussian_concentration` (Proposition 1).
- Lemma 1: `BehrensFisher.fiducialHalfWidth_spec` (the quantile properties for the Student `d*`: nonnegative,
  attained, minimal, positively homogeneous) and `BehrensFisher.measurable_fiducialHalfWidth`,
  `BehrensFisher.measurable_fiducialUpperWidth` (measurability of `d*` and `d₊` in `s`). The measurability proof
  (`BehrensFisher/Measurability.lean`) is Taraldsen's: `(s, t) ↦ F_s(t)` is jointly measurable by Tonelli, and
  because the infimum is attained, `{s : d*(s) ≤ t} = {s : F_s(t) ≥ 1 − ε}` for `ε > 0` and `t ≥ 0`, a section
  of a measurable set. The two measurability theorems are stated for every real `ε`; for `ε ≤ 0`, outside the
  paper's range, the admissible set can be empty and the widths are `sInf ∅ = 0` in Lean, a branch the library's
  proof covers separately. No coverage theorem uses that convention.

Notes on what the Lean states:

- **Coverage is stated directly.** Each coverage theorem concludes `MeasurableSet E ∧ ENNReal.ofReal (1 - ε) ≤ P E`
  for the coverage event `E`, so `P E` is the probability of a measurable event, as in Taraldsen's paper. An
  earlier revision of this entry stated coverage only as a lower bound for Mathlib's outer measure, because the
  measurability of `d*` had not yet been formalized. That was a limitation of the formalization, never of
  Taraldsen's proof: his Lemma 1 proves the measurability, and it is now formalized following his argument.
- **Measurability of the samples.** Each `Y i` is assumed measurable, on top of its law (`HasLaw` gives only
  a.e.-measurability); the sufficient-statistic forms likewise assume `xbar i`, `s i` measurable and `s i ≥ 0`.
- For `ε ≥ 1` every probability bound is trivial (`ENNReal.ofReal (1 - ε) = 0`); for `0 < ε < 1`, `d*` is the `(1 − ε)`-quantile of `|∑ S_i T_i|` and `d₊` that of `max (∑ S_i T_i) 0`; for `ε ≥ 1` both widths are `0`.
- Location errors are real (the paper allows a Banach space). `plugin_inequality` is slightly more general than
  the paper: `S > 0` only almost surely, `d` need not be measurable, any `ε`. Since its `d` is an arbitrary
  function, its conclusion (where `d` is evaluated at the random `S`) is a bound for Mathlib's outer measure; it
  is the only such statement here.

Student's theorem (for a normal sample, `x̄ ⊥ s²`, `x̄ ~ N(μ, σ²/n)`, `(n − 1)s²/σ² ~ χ²_{n−1}`), which links the
samples to Taraldsen's model, is classical; it is proved in `BehrensFisher/Student.lean` by a Helmert-type
orthonormal change of basis, with the `χ²` law identified by moment-generating functions.

Files:

- `Challenge.lean`: the definitions and the twelve statements.
- `Solution.lean`: imports the proofs.
- `BehrensFisher/`: `Student.lean` (Student's theorem), `Defs.lean`, `Threshold.lean`, `PlugIn.lean`
  (Theorem 1), `Gaussian.lean` (Proposition 1), `Model.lean` (Lemma 1's quantile properties, the reduction to
  Theorem 1), `Measurability.lean` (Lemma 1's measurability), `Main.lean`.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Checked locally (30 Nov 2026, macOS):
`lake build`, then `lake comparator` with the Lean kernel, NanoDa and con-ron, without the `bwrap` sandbox.
No axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The Lean development was first published in
[koolkao/behrens-fisher-lean](https://github.com/koolkao/behrens-fisher-lean) (v1.0.0 on 30 Nov 2026, Zenodo
concept doi:10.5281/zenodo.24681562). This entry ports its v1.1.0 (commit
`1cc65889907703b391fe052ab126e3da07f2360c`, doi:10.5281/zenodo.24693173, Lean v4.36.0, not in the module system)
to the module system; the declarations and proofs are unchanged. That repository also has the numerical checks
and a technical report.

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
