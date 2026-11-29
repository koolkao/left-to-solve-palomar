/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import Mathlib

/-!
# A vertex-critical graph in which every added edge raises the Hadwiger number (MathOverflow 381998)

Question (Dominic van der Zypen, MathOverflow 381998, "Increasing the Hadwiger number by making any pair of
non-adjacent points adjacent", 23 January 2021; CC BY-SA 4.0):

  Let `G = (V, E)` be a finite, simple, undirected graph. The Hadwiger number `η(G)` of `G` is the largest
  positive integer `n` such that the complete graph `K_n` is a minor of `G`. A graph is vertex-critical if
  removing any vertex reduces the chromatic number. What is an example of a connected, non-complete
  vertex-critical graph `G` such that adding any edge increases the Hadwiger number: for `v ≠ w ∈ V` with
  `{v, w} ∉ E`, `η((V, E ∪ {{v, w}})) > η((V, E))`?

Answer (<https://github.com/koolkao/mo381998-hadwiger-saturation>): the complement of the 9-cycle, with
chromatic number 5, `η = 6`, and `η = 7` after adding any missing edge. Only this 9-vertex example is stated
here. The source's infinite family (complements of `C_{4k+1}`, `k ≥ 2`, a paper proof that uses known
Hadwiger numbers of Ivančo 1997) and its census of all graphs on at most 10 vertices are not.

Two formulations, both from the source repository:

* `MO381998Check` (the source's `Check.lean`), written out from the question text: the graph is the
  complement of the 9-cycle with explicit arithmetic mod 9; `CliqueMinor G t` says `K_t` is a minor of `G`
  (`t` nonempty, pairwise disjoint vertex sets, each inducing a connected subgraph, with an edge between any
  two); `η` is stated as a greatest element (`IsGreatest`), so no `sSup` convention is involved; adding the
  edge `{v, w}` is `fromEdgeSet (E ∪ {s(v, w)})`. Chromatic numbers are Mathlib's `chromaticNumber`
  (in `ℕ∞`), and vertex deletion is the induced subgraph on `{v}ᶜ`.
* `MO381998` (the source's `MO381998.lean`, same definitions as the Left to Solve statement
  `OMA.S_mo_381998.main`): `hadwigerNumber` is an `sSup` over `ℕ`, which is a maximum for finite graphs.
-/

@[expose] public section

open SimpleGraph

namespace MO381998Check

/-- Consecutive on the 9-cycle: `y = x + 1` or `x = y + 1` (mod 9). -/
abbrev cyc9 (x y : Fin 9) : Prop := (x.val + 1) % 9 = y.val ∨ (y.val + 1) % 9 = x.val

/-- The complement of the 9-cycle, written out: `x ~ y` iff `x ≠ y` and `x - y ≢ ±1 (mod 9)`. -/
def C9bar : SimpleGraph (Fin 9) := SimpleGraph.fromRel fun x y => ¬ cyc9 x y

/-- `K_t` is a minor of `G`. -/
def CliqueMinor {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V, (∀ i, (B i).Nonempty ∧ (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

/-- `G` with the edge `{v, w}` added: the graph `(V, E ∪ {{v, w}})`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (v w : V) : SimpleGraph V :=
  fromEdgeSet (G.edgeSet ∪ {s(v, w)})

theorem check_connected : C9bar.Connected := by
  sorry

theorem check_not_complete : C9bar ≠ ⊤ := by
  sorry

theorem check_chromatic : C9bar.chromaticNumber = 5 := by
  sorry

theorem check_vertex_critical :
    ∀ v : Fin 9, (C9bar.induce ({v}ᶜ : Set (Fin 9))).chromaticNumber < C9bar.chromaticNumber := by
  sorry

theorem check_eta : IsGreatest {t | CliqueMinor C9bar t} 6 := by
  sorry

theorem check_eta_add_edge (v w : Fin 9) (hvw : v ≠ w) (hn : ¬ C9bar.Adj v w) :
    IsGreatest {t | CliqueMinor (addEdge C9bar v w) t} 7 := by
  sorry

/-- **MathOverflow 381998, answered**: a finite simple graph that is connected, not complete and
vertex-critical, such that adding any missing edge `{v, w}` raises the Hadwiger number (here from 6 to 7). -/
theorem check_answer :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (η : ℕ),
      G.Connected ∧ G ≠ ⊤ ∧
      (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < G.chromaticNumber) ∧
      IsGreatest {t | CliqueMinor G t} η ∧
      ∀ v w : Fin n, v ≠ w → ¬ G.Adj v w →
        ∃ η' : ℕ, IsGreatest {t | CliqueMinor (addEdge G v w) t} η' ∧ η < η' := by
  sorry

end MO381998Check

namespace MO381998

variable {V : Type*}

/-- `G` has a `K_t`-minor: `t` pairwise disjoint branch sets, each inducing a connected (hence
nonempty) subgraph, with an edge of `G` between any two of them. -/
def HasCompleteMinor (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V, (∀ i, (G.induce (B i)).Connected) ∧
    (Pairwise fun i j => Disjoint (B i) (B j)) ∧
    ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

/-- The Hadwiger number: the largest `t` such that `K_t` is a minor of `G`. For a finite graph the
set of such `t` contains `0` and is bounded by the number of vertices, so this is a maximum. -/
noncomputable def hadwigerNumber (G : SimpleGraph V) : ℕ := sSup {t | HasCompleteMinor G t}

/-- The same answer with the Left to Solve definitions (`OMA.S_mo_381998.main`). -/
theorem answer :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ G ≠ ⊤ ∧
      (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < G.chromaticNumber) ∧
      ∀ v w : Fin n, v ≠ w → ¬ G.Adj v w → hadwigerNumber G < hadwigerNumber (G ⊔ edge v w) := by
  sorry

end MO381998
