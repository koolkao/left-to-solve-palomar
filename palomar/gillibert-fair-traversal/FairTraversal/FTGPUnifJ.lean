/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPUnifE

/-!
# Families (J) and (K) in Lean: generic pieces (new)

Shared by `FTGPUnifJ` and `FTGPUnifK`: a glue lemma, descending block lists with possibly zero blocks entered
from a given cell, and rim runs `jkRunA` / `jkRunD` of arbitrary length. No `decide`.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

attribute [local irreducible] stepB emb

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

section JKGen
variable {α : Type}

lemma jkGlue {R : α → α → Prop} {x y : α} {l : List α} (hl : ∃ r, l = y :: r) (hxy : R x y)
    (h : List.IsChain R l) : List.IsChain R (x :: l) := by
  obtain ⟨r, rfl⟩ := hl; exact List.IsChain.cons_cons hxy h

lemma jkRepD_aux (R : α → α → Prop) (f : ℕ → List α → List α) (hd lst : ℕ → α)
    (hh : ∀ t tl, ∃ r, f t tl = hd t :: r) (hc : ∀ t tl, List.IsChain R (lst t :: tl) → List.IsChain R (f t tl))
    (hl : ∀ t, R (lst (t + 1)) (hd t)) (tl : List α) (y : α) (hy : ∃ r, tl = y :: r) (hlast : R (lst 0) y)
    (h : List.IsChain R tl) :
    ∀ n, List.IsChain R (repD f 0 (n + 1) tl) ∧ ∃ r, repD f 0 (n + 1) tl = hd n :: r
  | 0 => by
    simp only [repD, Nat.zero_add]
    exact ⟨hc 0 tl (jkGlue hy hlast h), hh 0 tl⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := jkRepD_aux R f hd lst hh hc hl tl y hy hlast h n
    have e : repD f 0 (n + 1 + 1) tl = f (n + 1) (repD f 0 (n + 1) tl) := by simp only [repD, Nat.zero_add]
    rw [e]
    exact ⟨hc (n + 1) _ (jkGlue ih2 (hl n) ih1), hh (n + 1) _⟩

/-- `repD` with possibly zero blocks, entered from the cell x -/
lemma jkRepD_in (R : α → α → Prop) (f : ℕ → List α → List α) (hd lst : ℕ → α)
    (hh : ∀ t tl, ∃ r, f t tl = hd t :: r) (hc : ∀ t tl, List.IsChain R (lst t :: tl) → List.IsChain R (f t tl))
    (hl : ∀ t, R (lst (t + 1)) (hd t)) (n : ℕ) (x : α) (tl : List α) (y : α) (hy : ∃ r, tl = y :: r)
    (hx : ∀ n', n = n' + 1 → R x (hd n')) (hx0 : n = 0 → R x y) (hlast : R (lst 0) y)
    (h : List.IsChain R tl) : List.IsChain R (x :: repD f 0 n tl) := by
  rcases n with _ | n'
  · exact jkGlue hy (hx0 rfl) h
  · obtain ⟨h1, h2⟩ := jkRepD_aux R f hd lst hh hc hl tl y hy hlast h n'
    exact jkGlue h2 (hx n' rfl) h1

end JKGen

section JKRun

/-- the rim run y0, y0 + 1, …, y0 + n − 1 (outer cells), then `tl` -/
def jkRunA (y0 : ℕ) : ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | 0, tl => tl
  | n + 1, tl => (y0, false) :: jkRunA (y0 + 1) n tl

/-- the rim run y0 + n − 1, …, y0 (outer cells), then `tl` -/
def jkRunD (y0 : ℕ) : ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | 0, tl => tl
  | n + 1, tl => (y0 + n, false) :: jkRunD y0 n tl

lemma jkRunA_mem_tl {x : ℕ × Bool} : ∀ (y0 n : ℕ) (tl : List (ℕ × Bool)), x ∈ tl → x ∈ jkRunA y0 n tl
  | _, 0, _, h => h
  | y0, n + 1, tl, h => List.mem_cons_of_mem _ (jkRunA_mem_tl (y0 + 1) n tl h)
lemma jkRunD_mem_tl {x : ℕ × Bool} (y0 : ℕ) : ∀ (n : ℕ) (tl : List (ℕ × Bool)), x ∈ tl → x ∈ jkRunD y0 n tl
  | 0, _, h => h
  | n + 1, tl, h => List.mem_cons_of_mem _ (jkRunD_mem_tl y0 n tl h)
lemma jkRunA_mem : ∀ (y0 n : ℕ) (tl : List (ℕ × Bool)) (t : ℕ), t < n → (y0 + t, false) ∈ jkRunA y0 n tl
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | y0, n + 1, tl, 0, _ => by simp [jkRunA]
  | y0, n + 1, tl, t + 1, h => by
    have := jkRunA_mem (y0 + 1) n tl t (by omega)
    rw [show y0 + 1 + t = y0 + (t + 1) by omega] at this
    exact List.mem_cons_of_mem _ this
lemma jkRunD_mem (y0 : ℕ) : ∀ (n : ℕ) (tl : List (ℕ × Bool)) (t : ℕ), t < n → (y0 + t, false) ∈ jkRunD y0 n tl
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, tl, t, h => by
    rcases Nat.lt_or_ge t n with h' | h'
    · exact List.mem_cons_of_mem _ (jkRunD_mem y0 n tl t h')
    · obtain rfl : t = n := by omega
      exact List.mem_cons_self
lemma jkRunA_length : ∀ (y0 n : ℕ) (tl : List (ℕ × Bool)), (jkRunA y0 n tl).length = n + tl.length
  | _, 0, _ => by simp [jkRunA]
  | y0, n + 1, tl => by simp only [jkRunA, List.length_cons, jkRunA_length (y0 + 1) n tl]; ring
lemma jkRunD_length (y0 : ℕ) : ∀ (n : ℕ) (tl : List (ℕ × Bool)), (jkRunD y0 n tl).length = n + tl.length
  | 0, _ => by simp [jkRunD]
  | n + 1, tl => by simp only [jkRunD, List.length_cons, jkRunD_length y0 n tl]; ring
lemma jkRunA_scN : ∀ (y0 n : ℕ) (tl : List (ℕ × Bool)), 0 + scN tl ≤ scN (jkRunA y0 n tl)
  | _, 0, _ => by simp [jkRunA]
  | y0, n + 1, tl => le_trans (jkRunA_scN (y0 + 1) n tl) (scN_cons_ge _ _)
lemma jkRunD_scN (y0 : ℕ) : ∀ (n : ℕ) (tl : List (ℕ × Bool)), 0 + scN tl ≤ scN (jkRunD y0 n tl)
  | 0, _ => by simp [jkRunD]
  | n + 1, tl => le_trans (jkRunD_scN y0 n tl) (scN_cons_ge _ _)

variable {m : ℕ} [NeZero m] {k : ℤ}

lemma jkRunA_chain : ∀ (y0 n : ℕ) (tl : List (ℕ × Bool)),
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0 + n, false) :: tl) →
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (jkRunA y0 (n + 1) tl)
  | y0, 0, tl, h => by simpa [jkRunA] using h
  | y0, n + 1, tl, h => by
    have ih := jkRunA_chain (y0 + 1) n tl (by rwa [show y0 + 1 + n = y0 + (n + 1) by omega])
    change List.IsChain _ ((y0, false) :: jkRunA (y0 + 1) (n + 1) tl)
    exact jkGlue ⟨_, rfl⟩ (eOO (by push_cast; ring)) ih

lemma jkRunD_chain (y0 : ℕ) : ∀ (n : ℕ) (tl : List (ℕ × Bool)),
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0, false) :: tl) →
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (jkRunD y0 (n + 1) tl)
  | 0, tl, h => by simpa [jkRunD] using h
  | n + 1, tl, h => by
    have ih := jkRunD_chain y0 n tl h
    change List.IsChain _ ((y0 + (n + 1), false) :: jkRunD y0 (n + 1) tl)
    exact jkGlue ⟨_, rfl⟩ (eOOn (by push_cast; ring)) ih

end JKRun

lemma jkLitSc (l tl : List (ℕ × Bool)) (c : ℕ) (h : scN l = c) : c + scN tl ≤ scN (l ++ tl) := by
  have := scN_append l tl; omega

end FTGPU
