/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted by Ming-Chih Kao (2026) from google-deepmind/formal-conjectures, commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53, file `FormalConjectures/ErdosProblems/976.lean`: the statement and the definitions it uses are collected in one module that imports only Mathlib. The changes are listed in
the module documentation of `Challenge.lean`.
-/
module

public import Mathlib

/-!
# Challenge: `Erdos976.erdos_976.variants.nagell_ricci`

The statement `Erdos976.erdos_976.variants.nagell_ricci` of
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/976.lean`), with the definitions it uses, so that this file imports only Mathlib.

The text of each copied definition and of the theorem is unchanged. The changes are: the import
`FormalConjecturesUtil` is replaced by `Mathlib`; the theorem's attribute `@[category research solved, AMS 11]`
is omitted; and the other declarations of the file, which this statement does not use, are omitted. Docstrings are
kept as written.
`Nat.maxPrimeFac` is formal-conjectures' definition (`FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean`,
`if n = 1 then 1 else n.primeFactorsList.getLastI`) in the formal-conjectures file, and Mathlib's definition
(`n.primeFactorsList.getLastD n`) here, since Mathlib now has `Nat.maxPrimeFac` and the names would clash. The two
agree at every `n`: at `0` both give `0`, at `1` both give `1`, and for `n ≥ 2` both give the last entry of the
nonempty list `n.primeFactorsList`.

Original module documentation of the formal-conjectures file:

# Erdős Problem 976

*References:*
- [erdosproblems.com/976](https://www.erdosproblems.com/976)
- [Er52c] Erdős, P., *On the greatest prime factor of $\prod_{k=1}^x f(k)$*. J. London Math. Soc.
  27 (1952), 379-384.
- [Er65b] Erdős, P., *Some recent advances and current problems in number theory*. Lectures on
  Modern Mathematics, Vol. III (1965), 196-244.
- [Na22] Nagell, T., Abh. Math. Sem. Hamburg 1 (1922), 179-194.
- [Ri34] Ricci, G., Annali di Mat. (1934), 295-303.
- [Te90] Tenenbaum, G., *Sur une question d'Erdős et Schinzel*. A tribute to Paul Erdős (1990),
  405-443.
-/

@[expose] public section

open Filter Asymptotics Polynomial

namespace Erdos976

/-- $F_f(n)$, the greatest prime divisor of $\prod_{1\leq m\leq n} f(m)$. If $f$ has no integer
root the product is nonzero; `Nat.maxPrimeFac` of $0$ or $1$ is a junk value that does not
matter for large $n$. -/
noncomputable def F (f : ℤ[X]) (n : ℕ) : ℕ :=
  (∏ m ∈ Finset.Icc 1 n, f.eval (m : ℤ)).natAbs.maxPrimeFac

/--
Nagell [Na22] and Ricci [Ri34] proved that $F_f(n) \gg n\log n$.
-/
theorem erdos_976.variants.nagell_ricci (f : ℤ[X]) (hf : Irreducible f)
    (hd : 2 ≤ f.natDegree) :
    (fun n : ℕ ↦ (n : ℝ) * Real.log n) =O[atTop] fun n ↦ (F f n : ℝ) := by
  sorry

end Erdos976
