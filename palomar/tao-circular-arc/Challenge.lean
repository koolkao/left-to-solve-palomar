/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/

/-
`IsKChoosable` is adapted from `SimpleGraph.IsKChoosable` in formal-conjectures.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
https://github.com/google-deepmind/formal-conjectures
Here the definition is in the `CircularArcChoosability` namespace.
-/
module

public import Mathlib

/-!
# Circular-arc graphs are chromatic-choosable

**Theorem 1.1** (Rongchuan Tao, *List colouring of circular-arc graphs*, arXiv:2611.20947v1,
16 Nov 2026). For every circular-arc graph `G`, `χ(G) = χ_L(G)`.

This answers MathOverflow question 456166 (2023), which reports that Prowse and Woodall
(Graphs Combin. 19 (2003)) proved the equality for powers of cycles and conjectured it for all
circular-arc graphs. The mathematics is
Tao's; the Lean proof (in `Solution.lean` and the `TaoCircularArc` library) formalizes his
argument.

In the paper, a circular-arc graph has a *set* of nonempty closed arcs of a circle as its vertex
set, two vertices being adjacent when their arcs intersect. All graphs are finite. `χ_L(G)` is the
least `k` such that for every assignment of lists of `k` colours to the vertices there is a proper
colouring giving each vertex a colour from its list.

Two statements are given.

* `tao_theorem_1_1` is the theorem in the paper's terms. The circle is `AddCircle (1 : ℝ)`
  (`ℝ / ℤ`). A closed arc is the image `closedArc a ℓ` of a closed interval `[a, a + ℓ]`
  (`ℓ ≥ 0`); every nonempty closed arc of the circle (a point, a proper arc or the whole circle)
  arises this way. `IsCAGraph G` says that the vertices of `G` carry pairwise *distinct* arcs
  (`Function.Injective`, as for a set of arcs) and that distinct vertices are adjacent exactly when
  their arcs meet. `χ` is Mathlib's `SimpleGraph.chromaticNumber` (in `ℕ∞`); `chiL` is the least
  `k` for which `Choosable G k` holds, lists being finite sets of natural numbers and colourings
  plain functions. (`chiL G` is finite for a finite graph: `k = |V|` always works.)
* `isKChoosable_of_colorable` is the form used in the proof: for a finite vertex type, a
  `k`-colourable graph that is the intersection graph of an indexed family of arcs is
  `k`-choosable. A point `x : ℝ` lies on the arc starting at `a` with length `ℓ ≥ 0` when
  `Int.fract (x - a) ≤ ℓ` (it is reached from `a` by moving forward at most `ℓ` around `ℝ / ℤ`).
  Repeated arcs are allowed here, so every set-of-arcs representation is included. `IsKChoosable` is the Erdős–Rubin–Taylor
  definition (as `SimpleGraph.IsKChoosable` in google-deepmind/formal-conjectures), with colourings
  of type `G.Coloring ℕ`. Since a `k`-choosable graph is `k`-colourable (take every list to be
  `{0, …, k - 1}`), this gives `χ_L(G) = χ(G)`.

Both theorems are for finite vertex types in every universe; `isKChoosable_of_colorable` is for every
`k`, including `k = 0`.
-/

@[expose] public section

open SimpleGraph

namespace CircularArcChoosability

/-- `x` lies on the closed arc of `ℝ / ℤ` that starts at `a` and has length `ℓ`. -/
def OnArc (a ℓ x : ℝ) : Prop := Int.fract (x - a) ≤ ℓ

/-- `G` is the intersection graph of a family of nonempty closed arcs of the circle `ℝ / ℤ`. -/
def IsCircularArcGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a ℓ : V → ℝ, (∀ v, 0 ≤ ℓ v) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ x, OnArc (a u) (ℓ u) x ∧ OnArc (a v) (ℓ v) x)

/-- `G` is `k`-choosable: every assignment of `k`-element lists admits a proper list colouring. -/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/-- **Tao, Theorem 1.1 (form used in the proof).** A `k`-colourable circular-arc graph on a finite
vertex type is `k`-choosable. -/
theorem isKChoosable_of_colorable : ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
    IsCircularArcGraph G → ∀ k : ℕ, G.Colorable k → IsKChoosable G k := by
  sorry

/-- The closed arc of `ℝ / ℤ` covered by `[a, a + ℓ]`. -/
def closedArc (a ℓ : ℝ) : Set (AddCircle (1 : ℝ)) :=
  (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Icc a (a + ℓ)

/-- `G` is the intersection graph of a SET of nonempty closed arcs: distinct vertices
carry distinct arcs, as in the paper. -/
def IsCAGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a ℓ : V → ℝ, (∀ v, 0 ≤ ℓ v) ∧ Function.Injective (fun v => closedArc (a v) (ℓ v)) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (closedArc (a u) (ℓ u) ∩ closedArc (a v) (ℓ v)).Nonempty)

/-- `G` is `k`-choosable (plain functions as colourings). -/
def Choosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- The list chromatic number: the least `k` with `Choosable G k` (`sInf` in `ℕ`, meant for finite graphs, where
`k = |V|` always works; `sInf ∅ = 0` would be a junk value). -/
noncomputable def chiL {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k | Choosable G k}

/-- **Tao, Theorem 1.1.** For every (finite) circular-arc graph `G`, `χ(G) = χ_L(G)`. -/
theorem tao_theorem_1_1 {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsCAGraph G) :
    G.chromaticNumber = (chiL G : ℕ∞) := by
  sorry

end CircularArcChoosability
