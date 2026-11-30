/-
Copyright 2025, 2026 The Formal Conjectures Authors.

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
9097e2f90e66d2f6244209cb1c07f7120d17ec53, files `FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean`, `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`, `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean`: the statement and the definitions it uses are collected in one module that imports only Mathlib. The changes are listed in
the module documentation of `Challenge.lean`.
-/
module

public import Mathlib

/-!
# Challenge: `Arxiv.«2606.03696».bondy_conjecture.variants.large_explicit`

The statement `Arxiv.«2606.03696».bondy_conjecture.variants.large_explicit` of
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/Arxiv/2606.03696/BondyLongestCycles.lean`), with the definitions it uses, so that this file imports only Mathlib.

The text of each copied definition and of the theorem is unchanged. The changes are: the import
`FormalConjecturesUtil` is replaced by `Mathlib`; the theorem's attribute `@[category research solved, AMS 5]`
is omitted; and the other declarations of the file, which this statement does not use, are omitted. Docstrings are
kept as written.
The statement uses `SimpleGraph.circumference` and `SimpleGraph.IsKConnected`, which formal-conjectures
defines in `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean` (same commit); they are copied in
above the statement, together with `SimpleGraph.cycleLengths`, which `circumference` uses. In `Circumference.lean`,
`circumference` sits in a section with `variable {α : Type*} [Fintype α] [DecidableEq α]`; since its type and body do
not use the two instances, Lean does not include them, and the constant there is
`circumference : {α : Type u_1} → (G : SimpleGraph α) → [DecidableRel G.Adj] → ℕ` (checked with `#check` against
formal-conjectures `9097e2f`). The copy writes exactly these binders.

Original module documentation of the formal-conjectures file:

# Bondy's conjecture on longest cycles in highly connected graphs

*References:*
- [arxiv/2606.03696](https://arxiv.org/abs/2606.03696)
  **Longest cycles and Dirac-type results in highly connected graphs**
  by *Jie Ma, Bo Ning, Ziyuan Zhao*, where this is Conjecture 1.
- [Bo80] Bondy, J. A., Longest paths and cycles in graphs of high degree. (1980).

Take a `k`-connected graph with a large minimum degree. Bondy says that the graph outside any
longest cycle holds no long path.

The case `k = 1` is Dirac's theorem and the case `k = 2` is the theorem of Nash-Williams. The
case `k = 3` is proved. The cases `k ≥ 4` are open.
-/

@[expose] public section

namespace SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- `circumference G` is the length of the longest cycle in `G`.
    It is `0` when `G` is acyclic. -/
noncomputable def circumference {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  sSup G.cycleLengths

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices.

Mathlib has `SimpleGraph.IsEdgeConnected`, but it has no vertex connectivity. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

end SimpleGraph

open SimpleGraph

namespace Arxiv.«2606.03696»

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices that a walk does not touch. For a longest cycle `C` this set carries
the graph `G - V(C)` of the conjecture. -/
def offWalk {a b : V} {G : SimpleGraph V} (w : G.Walk a b) : Set V :=
  {v | v ∉ w.support}

/--
**Theorem 1.1 (Ma-Ning-Zhao, 2026), explicit threshold.** Bondy's conjecture holds when
$n \geq 5k^2 + 7k$. This value of $n_k$ is given after Theorem 1.1 and in its reduction
from Theorem 2.2.
-/
theorem bondy_conjecture.variants.large_explicit :
    ∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      5 * k ^ 2 + 7 * k ≤ Fintype.card V → IsKConnected G k →
      ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree →
      ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
      ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
        P.support.length + 1 ≤ k := by
  sorry

end Arxiv.«2606.03696»
