/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import BehrensFisher

/-!
# Solution

Credit: the mathematics formalized here is Gunnar Taraldsen's, *Validity of the Behrens–Fisher solution*,
arXiv:2611.06987 (2026); see also his companion note *The Behrens–Fisher problem is solved*,
doi:10.13140/RG.2.2.29622.25927. This Lean formalization is Ming-Chih Kao's.

The declarations of `Challenge.lean` are proved in the `BehrensFisher` library under the same names and with
the same definitions: `ProbabilityTheory.chiSquared`, `sampleMean`, `sampleVariance` in
`BehrensFisher/Student.lean`; `BehrensFisher.PosHom`, `geomMean`, `Concentration`, `studentT`, `studentTVec`,
`fiducialHalfWidth`, `fiducialUpperWidth` in `BehrensFisher/Defs.lean`; `fiducialHalfWidth_spec` in
`BehrensFisher/Model.lean`; `measurable_fiducialHalfWidth`, `measurable_fiducialUpperWidth` and
`plugin_inequality_measurable` in `BehrensFisher/Measurability.lean` (Lemma 1's measurability, following
Taraldsen's proof); the other eight theorems in `BehrensFisher/Main.lean`. This module only imports them.
-/
