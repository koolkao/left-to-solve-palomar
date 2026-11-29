/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/mo381998-hadwiger-saturation (v1.0.0, commit
fd62668b84c97142d61cebc05ded4e7c9af4d1ce, file Check.lean) to the module system.
-/
module

public import MO381998.Proof

/-!
# Independent check: MathOverflow 381998 restated from the question text

Question (MathOverflow 381998, "Increasing the Hadwiger number by making any pair of non-adjacent
points adjacent", asked by Dominic van der Zypen on 23 January 2021; CC BY-SA 4.0,
https://creativecommons.org/licenses/by-sa/4.0/):

  Let `G = (V, E)` be a finite, simple, undirected graph. The Hadwiger number `η(G)` of `G` is
  defined to be the largest positive integer `n` such that the complete graph `K_n` is a minor
  of `G`. We say that a graph is vertex-critical if removing any vertex reduces the chromatic
  number. What is an example of a connected, non-complete vertex-critical graph `G = (V, E)` with
  the following property? Adding any edge increases the Hadwiger number, or more formally: for
  `v ≠ w ∈ V` with `{v, w} ∉ E` we get `η((V, E ∪ {{v, w}})) > η((V, E))`.

Everything below is written out again from this text, without the definitions of `MO381998.lean`:

* the graph is the complement of the 9-cycle, written with explicit arithmetic mod 9;
* `K_t` is a minor of `G` when there are `t` nonempty, pairwise disjoint vertex sets, each inducing
  a connected subgraph, with an edge of `G` between any two of them;
* `η` is stated as a greatest element (`IsGreatest`), so no `sSup` convention is involved;
* "adding the edge `{v, w}`" is `fromEdgeSet (E ∪ {s(v, w)})`.
-/

@[expose] public section

open SimpleGraph

namespace MO381998Check

/-- Consecutive on the 9-cycle: `y = x + 1` or `x = y + 1` (mod 9). -/
abbrev cyc9 (x y : Fin 9) : Prop := (x.val + 1) % 9 = y.val ∨ (y.val + 1) % 9 = x.val

/-- The complement of the 9-cycle, written out: `x ~ y` iff `x ≠ y` and `x - y ≢ ±1 (mod 9)`. -/
def C9bar : SimpleGraph (Fin 9) := SimpleGraph.fromRel fun x y => ¬ cyc9 x y

instance : DecidableRel C9bar.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (¬ cyc9 x y ∨ ¬ cyc9 y x)))

/-- The adjacency of `C9bar`, spelled out. -/
example (x y : Fin 9) : C9bar.Adj x y ↔ x ≠ y ∧ ¬ ((x.val + 1) % 9 = y.val ∨ (y.val + 1) % 9 = x.val) := by
  simp only [C9bar, fromRel_adj, cyc9]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, fun h'' => h' h''.symm⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, Or.inl h'⟩

/-- `K_t` is a minor of `G`. -/
def CliqueMinor {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V, (∀ i, (B i).Nonempty ∧ (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

/-- `G` with the edge `{v, w}` added: the graph `(V, E ∪ {{v, w}})`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (v w : V) : SimpleGraph V :=
  fromEdgeSet (G.edgeSet ∪ {s(v, w)})

/-! ## Bridges to the definitions of `MO381998.lean` -/

lemma C9bar_adj_iff : ∀ x y : Fin 9, (x ≠ y ∧ (¬ cyc9 x y ∨ ¬ cyc9 y x)) ↔ MO381998.G9.Adj x y := by
  decide

theorem C9bar_eq : C9bar = MO381998.G9 := by
  ext x y
  exact C9bar_adj_iff x y

theorem cliqueMinor_iff {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    CliqueMinor G t ↔ MO381998.HasCompleteMinor G t := by
  constructor
  · rintro ⟨B, hc, hd, ha⟩
    exact ⟨B, fun i => (hc i).2, fun i j hij => hd i j hij, ha⟩
  · rintro ⟨B, hc, hd, ha⟩
    exact ⟨B, fun i => ⟨Set.nonempty_coe_sort.1 (hc i).nonempty, hc i⟩, fun i j hij => hd hij, ha⟩

theorem addEdge_eq {V : Type*} (G : SimpleGraph V) (v w : V) : addEdge G v w = G ⊔ edge v w := by
  ext x y
  simp only [addEdge, fromEdgeSet_adj, Set.mem_union, mem_edgeSet, Set.mem_singleton_iff, sup_adj,
    edge_adj, Sym2.eq_iff]
  constructor
  · rintro ⟨h | h, hne⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hne⟩
  · rintro (h | ⟨h, hne⟩)
    · exact ⟨Or.inl h, G.ne_of_adj h⟩
    · exact ⟨Or.inr h, hne⟩

/-! ## The answer, restated -/

theorem check_connected : C9bar.Connected := C9bar_eq ▸ MO381998.G9_connected

theorem check_not_complete : C9bar ≠ ⊤ := C9bar_eq ▸ MO381998.G9_ne_top

theorem check_chromatic : C9bar.chromaticNumber = 5 := C9bar_eq ▸ MO381998.chromatic_G9

theorem check_vertex_critical :
    ∀ v : Fin 9, (C9bar.induce ({v}ᶜ : Set (Fin 9))).chromaticNumber < C9bar.chromaticNumber :=
  C9bar_eq ▸ MO381998.G9_vertexCritical

theorem check_eta : IsGreatest {t | CliqueMinor C9bar t} 6 := by
  have h := MO381998.isGreatest_hadwigerNumber MO381998.G9
  rw [MO381998.hadwiger_G9] at h
  simpa only [C9bar_eq, cliqueMinor_iff] using h

theorem check_eta_add_edge (v w : Fin 9) (hvw : v ≠ w) (hn : ¬ C9bar.Adj v w) :
    IsGreatest {t | CliqueMinor (addEdge C9bar v w) t} 7 := by
  rw [C9bar_eq] at hn ⊢
  have h := MO381998.isGreatest_hadwigerNumber (MO381998.G9 ⊔ edge v w)
  rw [MO381998.hadwiger_sup_edge v w hvw hn] at h
  simpa only [addEdge_eq, cliqueMinor_iff] using h

/-- **The answer to MO 381998**, in the question's own terms: a finite simple graph that is
connected, not complete and vertex-critical, such that adding any missing edge `{v, w}` raises the
Hadwiger number (here from 6 to 7). -/
theorem check_answer :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (η : ℕ),
      G.Connected ∧ G ≠ ⊤ ∧
      (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < G.chromaticNumber) ∧
      IsGreatest {t | CliqueMinor G t} η ∧
      ∀ v w : Fin n, v ≠ w → ¬ G.Adj v w →
        ∃ η' : ℕ, IsGreatest {t | CliqueMinor (addEdge G v w) t} η' ∧ η < η' :=
  ⟨9, C9bar, 6, check_connected, check_not_complete, check_vertex_critical, check_eta,
    fun v w hvw hn => ⟨7, check_eta_add_edge v w hvw hn, by norm_num⟩⟩

/-! ## The definitions used by `MO381998.answer` (and by the Left to Solve statement) -/

example {V : Type*} (G : SimpleGraph V) : MO381998.VertexCritical G ↔
    ∀ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < G.chromaticNumber := Iff.rfl

example : MO381998.G9 = (cycleGraph 9)ᶜ := rfl

end MO381998Check

