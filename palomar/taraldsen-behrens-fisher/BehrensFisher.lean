/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
The mathematics is G. Taraldsen's ("Validity of the Behrens–Fisher solution", arXiv:2611.06987 v2, 2026),
except Student's theorem (classical); this Lean formalization is Ming-Chih Kao's.
-/
module

public import BehrensFisher.Defs
public import BehrensFisher.Main
public import BehrensFisher.Measurability

/-!
# Validity of the Behrens–Fisher solution: the library

Credit: the mathematics formalized here is Gunnar Taraldsen's, *Validity of the Behrens–Fisher solution*,
arXiv:2611.06987 (2026); see also his companion note *The Behrens–Fisher problem is solved*,
doi:10.13140/RG.2.2.29622.25927. This Lean formalization is Ming-Chih Kao's.
Student's theorem (`BehrensFisher/Student.lean`) is classical (Student, Fisher; proof by Helmert's
transformation) and is not Taraldsen's.
-/
