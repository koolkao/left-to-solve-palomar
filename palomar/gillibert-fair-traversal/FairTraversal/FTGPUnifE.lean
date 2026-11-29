/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPUnifG

/-!
# Family (E) in Lean: b ≡ 2, 4 (mod 6), a = (2s + 1)b + 3 (new)

Family (E): b even, 3 ∤ b, b ≥ 8, a ≡ b + 3 (mod 2b), i.e. a = (2s + 1)b + 3, m = a² + b², bk ≡ −a (mod m).
With L = b + (2s + 1)a (odd) we have m = bL + 3a, and k is a polynomial in (n, s):

* E2: b = 6n + 8, k = (2n + 3)L + a (bk + a = (2n + 3)m);
* E4: b = 6n + 10, k = (4n + 7)L + 2a (bk + a = (4n + 7)m).

In both cases 3k ≡ L and k² ≡ −1 (mod m). In rim coordinates (q = 1, vertex label = rim position) the rim
[0, m) splits into b rows of length L (row j = [jk, jk + L) mod m, j = −1, …, b − 2) and three short rows of
length a (j = b − 1, b, b + 1; row b is the crossing set R = [m − a, m)). The Hamiltonian path (the rule
D = {}, ends (−2, b − 1), (−1, 1) of the anneal search, read off in rim labels) is

* J: a jump columns through R (row b + 1 → R → row b − 1), (a − 1)/2 descending double columns `colE` and one
  last jump;
* one column (row b − 4 → row b − 5, offset L − 1);
* one zigzag band on a row pair (the "early" block), then the outer R run R = [m − a, m);
* the row pairs (2i, 2i − 1), i = 0, 1, …, as zigzag bands `zig` (lower row first) / `zigU` (upper row
  first), in superblocks of three (period 3 in i since 3k ≡ L), the last band one column short.

Everything is symbolic in (n, s): no `decide`, no `native_decide`. Prototype checker: protoE.py.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

attribute [local irreducible] stepB emb

/-! ## Generic pieces -/

section GenE
variable {α : Type}

lemma rep_head0 (f : ℕ → List α → List α) (hd : ℕ → α) (hh : ∀ t tl, ∃ r, f t tl = hd t :: r) :
    ∀ (n t : ℕ) (tl : List α), (∃ r, tl = hd (t + n) :: r) → ∃ r, rep f t n tl = hd t :: r
  | 0, t, tl, h => by simpa [rep] using h
  | n + 1, t, _, _ => hh t _

/-- `rep` with possibly zero blocks: the chain property, given the head of the tail -/
lemma rep_chain0 (R : α → α → Prop) (f : ℕ → List α → List α) (hd lst : ℕ → α)
    (hh : ∀ t tl, ∃ r, f t tl = hd t :: r)
    (hc : ∀ t tl, List.IsChain R (lst t :: tl) → List.IsChain R (f t tl)) (hl : ∀ t, R (lst t) (hd (t + 1))) :
    ∀ (n t : ℕ) (tl : List α), (∃ r, tl = hd (t + n) :: r) → List.IsChain R tl →
      List.IsChain R (rep f t n tl)
  | 0, _, _, _, h => h
  | n + 1, t, tl, htl, h => by
    have htl' : ∃ r, tl = hd (t + 1 + n) :: r := by rwa [show t + 1 + n = t + (n + 1) by omega]
    obtain ⟨r, hr⟩ := rep_head0 f hd hh n (t + 1) tl htl'
    have ih := rep_chain0 R f hd lst hh hc hl n (t + 1) tl htl' h
    refine hc t _ ?_
    rw [hr, List.isChain_cons_cons]
    rw [hr] at ih
    exact ⟨hl t, ih⟩

end GenE

section ZigU

/-- an ascending band of 2n + 1 columns y0, …, y0 + 2n against + D, entered at the upper cell (y0 + D, O),
left at (y0 + 2n, O) -/
def zigU (D y0 n : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zup D y0 n ([(y0 + 2*n + D, false), (y0 + 2*n + D, true), (y0 + 2*n, true), (y0 + 2*n, false)] ++ tl)

lemma zup_head' (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hn : 0 < n) :
    ∃ r, zup D y0 n tl = (y0 + D, false) :: r := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, hr⟩ := zup_head D y0 n' tl
  exact ⟨r, by rw [hr]; simp⟩

lemma zevA_head' (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hn : 0 < n) :
    ∃ r, zevA D y0 n tl = (y0, false) :: r := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, hr⟩ := zevA_head D y0 n' tl
  exact ⟨r, by rw [hr]; simp⟩

lemma zigU_head (D y0 n : ℕ) (tl : List (ℕ × Bool)) : ∃ r, zigU D y0 n tl = (y0 + D, false) :: r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[(y0 + 2*0 + D, true), (y0 + 2*0, true), (y0 + 2*0, false)] ++ tl, by simp [zigU, zup, blk]⟩
  · exact zup_head' D y0 n _ hn

lemma zigU_mem_tl (D y0 n : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ zigU D y0 n tl :=
  zup_mem_tl _ _ _ _ (List.mem_append_right _ h)

lemma zigU_mem (D y0 n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y ≤ y0 + 2 * n) :
    (y, s) ∈ zigU D y0 n tl ∧ (y + D, s) ∈ zigU D y0 n tl := by
  rcases Nat.lt_or_ge y (y0 + 2 * n) with h | h
  · exact zup_mem D y0 n _ y s h1 h
  · obtain rfl : y = y0 + 2 * n := by omega
    exact ⟨zup_mem_tl _ _ _ _ (by cases s <;> simp), zup_mem_tl _ _ _ _ (by cases s <;> simp)⟩

lemma zigU_length (D y0 n : ℕ) (tl : List (ℕ × Bool)) : (zigU D y0 n tl).length = 8 * n + 4 + tl.length := by
  simp only [zigU, zup_length, List.length_append, List.length_cons, List.length_nil]; ring

lemma zigU_scN (D y0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + 2 + scN tl ≤ scN (zigU D y0 n tl) := by
  have h1 := zup_scN D y0 n
    ([(y0 + 2*n + D, false), (y0 + 2*n + D, true), (y0 + 2*n, true), (y0 + 2*n, false)] ++ tl)
  have h2 := scN_append [(y0 + 2*n + D, false), (y0 + 2*n + D, true), (y0 + 2*n, true), (y0 + 2*n, false)] tl
  have h3 : scN [(y0 + 2*n + D, false), (y0 + 2*n + D, true), (y0 + 2*n, true), (y0 + 2*n, false)] = 2 := by
    simp [scN]
  unfold zigU; omega

variable {m : ℕ} [NeZero m] {k : ℤ}

lemma zigU_chain (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0 + 2*n, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zigU D y0 n tl) := by
  have hsing : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ([(y0 + 2*n + D, false), (y0 + 2*n + D, true), (y0 + 2*n, true), (y0 + 2*n, false)] ++ tl) := by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sIm hD (by push_cast; ring), eIO _, htl⟩
  unfold zigU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hsing
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine zup_chain D y0 n' _ hD ?_
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hsing ⊢
    exact ⟨eOO (by push_cast; ring), hsing⟩

lemma zup_chain_nil (D y0 n : ℕ) (hn : 0 < n) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zup D y0 n []) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact zup_chain D y0 n' [] hD (List.isChain_singleton _)

lemma zevA_chain_nil (D y0 n : ℕ) (hn : 0 < n) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zevA D y0 n []) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact zevA_chain D y0 n' [] hD (List.isChain_singleton _)

end ZigU

set_option hygiene false in
/-- an equation in ZMod m between polynomials in (n, s, t), up to a multiple of m (h0) -/
local macro "zlc" : tactic => `(tactic| first
  | ring1 | linear_combination h0 | linear_combination -h0 | linear_combination 2 * h0
  | linear_combination -2 * h0)

/-! ## E2: b = 6n + 8 -/

section E2
variable (n s : ℕ)

def bE2 : ℕ := 6 * n + 8
/-- a = (2s + 1)b + 3 -/
def aE2 : ℕ := (2 * s + 1) * bE2 n + 3
/-- L = b + (2s + 1)a, the row length -/
def LE2 : ℕ := bE2 n + (2 * s + 1) * aE2 n s
def mE2 : ℕ := aE2 n s ^ 2 + bE2 n ^ 2
/-- k = (2n + 3)L + a -/
def kE2 : ℕ := (2 * n + 3) * LE2 n s + aE2 n s
/-- N = m − k -/
def NE2 : ℕ := (4 * n + 5) * LE2 n s + 2 * aE2 n s
/-- R = m − a -/
def RE2 : ℕ := bE2 n * LE2 n s + 2 * aE2 n s
/-- P = k − a (row b + 1) -/
def PE2 : ℕ := (2 * n + 3) * LE2 n s
/-- u = m − a − k (row b − 1) -/
def uE2 : ℕ := (4 * n + 5) * LE2 n s + aE2 n s
/-- X = (a − 3)/2 -/
def XE2 : ℕ := (2 * s + 1) * (3 * n + 4)
/-- h = (L − 1)/2 -/
def hE2 : ℕ := 3 * n + 4 + (2 * s + 1) * XE2 n s + 3 * s + 1
/-- u − 1 and its σ-partner (the single column) -/
def u1E2 : ℕ := (2 * n + 1) * LE2 n s + 2 * hE2 n s + kE2 n s
def spE2 : ℕ := (2 * n + 1) * LE2 n s + 2 * hE2 n s

lemma e2_m : mE2 n s = RE2 n s + aE2 n s := by simp only [mE2, RE2, LE2, aE2, bE2]; ring
lemma e2_N : mE2 n s = NE2 n s + kE2 n s := by simp only [mE2, NE2, kE2, LE2, aE2, bE2]; ring
lemma e2_L : LE2 n s = 2 * hE2 n s + 1 := by simp only [LE2, hE2, XE2, aE2, bE2]; ring
lemma e2_a : aE2 n s = 2 * XE2 n s + 3 := by simp only [aE2, XE2, bE2]; ring
lemma e2_u : uE2 n s = kE2 n s + (n + 1) * (2 * LE2 n s) := by simp only [uE2, kE2]; ring
lemma e2_uN : NE2 n s = uE2 n s + aE2 n s := by simp only [NE2, uE2]; ring
lemma e2_RN : RE2 n s = NE2 n s + (n + 1) * (2 * LE2 n s) + LE2 n s := by simp only [RE2, NE2, bE2]; ring
lemma e2_P : PE2 n s = (n + 1) * (2 * LE2 n s) + LE2 n s := by simp only [PE2]; ring
lemma e2_2k : 2 * kE2 n s = NE2 n s + LE2 n s := by simp only [kE2, NE2, LE2, aE2, bE2]; ring

def jE2 : List (ℕ × Bool) :=
  [(PE2 n s, false), (PE2 n s, true), (RE2 n s, true), (uE2 n s, true), (uE2 n s, false)]
def sgE2 : List (ℕ × Bool) := [(u1E2 n s, false), (u1E2 n s, true), (spE2 n s, true), (spE2 n s, false)]
def runE2 (t : ℕ) : List (ℕ × Bool) := [(RE2 n s + t, false)]
/-- superblock t: row pairs (6t, 6t − 1), (6t + 2, 6t + 1), (6t + 4, 6t + 3) -/
def sbE2 (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zig (NE2 n s) (2 * t * LE2 n s) (hE2 n s) (zigU (kE2 n s) (kE2 n s + 2 * t * LE2 n s) (hE2 n s)
    (zigU (kE2 n s) ((2 * t + 1) * LE2 n s) (hE2 n s) tl))
/-- the last superblock, its last band one column short -/
def finE2 : List (ℕ × Bool) :=
  zig (NE2 n s) (2 * n * LE2 n s) (hE2 n s) (zigU (kE2 n s) (kE2 n s + 2 * n * LE2 n s) (hE2 n s)
    (zup (kE2 n s) ((2 * n + 1) * LE2 n s) (hE2 n s) []))

def E2T5 : List (ℕ × Bool) := rep (sbE2 n s) 0 n (finE2 n s)
def E2T4 : List (ℕ × Bool) := blk (runE2 n s) 0 (aE2 n s) (E2T5 n s)
def E2T3 : List (ℕ × Bool) := zig (NE2 n s) (2 * (n + 1) * LE2 n s) (hE2 n s) (E2T4 n s)
def E2T2 : List (ℕ × Bool) := sgE2 n s ++ E2T3 n s
def E2T1 : List (ℕ × Bool) := jE2 n s ++ E2T2 n s
/-- **the Hamiltonian path of family (E), b = 6n + 8** -/
def YE2 : List (ℕ × Bool) := blkD (colE (PE2 n s) (RE2 n s) (uE2 n s) 1) 0 (XE2 n s + 1) (E2T1 n s)

lemma mE2T1 {x : ℕ × Bool} (hx : x ∈ E2T1 n s) : x ∈ YE2 n s := mem_blkD_tl _ 0 _ hx _
lemma mE2j {x : ℕ × Bool} (hx : x ∈ jE2 n s) : x ∈ YE2 n s := mE2T1 n s (List.mem_append_left _ hx)
lemma mE2T2 {x : ℕ × Bool} (hx : x ∈ E2T2 n s) : x ∈ YE2 n s := mE2T1 n s (List.mem_append_right _ hx)
lemma mE2sg {x : ℕ × Bool} (hx : x ∈ sgE2 n s) : x ∈ YE2 n s := mE2T2 n s (List.mem_append_left _ hx)
lemma mE2T3 {x : ℕ × Bool} (hx : x ∈ E2T3 n s) : x ∈ YE2 n s := mE2T2 n s (List.mem_append_right _ hx)
lemma mE2T4 {x : ℕ × Bool} (hx : x ∈ E2T4 n s) : x ∈ YE2 n s := mE2T3 n s (zig_mem_tl _ _ _ _ hx)
lemma mE2run (t : ℕ) (ht : t < aE2 n s) : (RE2 n s + t, false) ∈ YE2 n s :=
  mE2T4 n s (mem_blk _ _ 0 _ t ht (by simp [runE2]))
lemma mE2T5 {x : ℕ × Bool} (hx : x ∈ E2T5 n s) : x ∈ YE2 n s := mE2T4 n s (mem_blk_tl _ _ _ _ hx)
lemma sbE2_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ sbE2 n s t tl :=
  zig_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _ h))
lemma mE2sb {x : ℕ × Bool} (t : ℕ) (ht : t < n) (hx : ∀ tl, x ∈ sbE2 n s t tl) : x ∈ YE2 n s :=
  mE2T5 n s (mem_rep (sbE2 n s) (sbE2_tl n s) t hx n 0 _ (by omega) (by omega))
lemma mE2fin {x : ℕ × Bool} (hx : x ∈ finE2 n s) : x ∈ YE2 n s :=
  mE2T5 n s (mem_rep_tl (sbE2 n s) (sbE2_tl n s) _ _ _ hx)

/-- row pair (2i, 2i − 1), i = 3t: rows 6t at 2tL and 6t − 1 at N + 2tL -/
lemma cA0 (t : ℕ) (ht : t ≤ n + 1) (w : ℕ) (hw : w ≤ 2 * hE2 n s) (c : Bool) :
    (2 * t * LE2 n s + w, c) ∈ YE2 n s ∧ (2 * t * LE2 n s + w + NE2 n s, c) ∈ YE2 n s := by
  rcases Nat.lt_or_ge t n with h | h
  · exact ⟨mE2sb n s t h (fun tl => (zig_mem _ _ _ _ (2 * t * LE2 n s + w) c (by omega) (by omega)).1),
      mE2sb n s t h (fun tl => (zig_mem _ _ _ _ (2 * t * LE2 n s + w) c (by omega) (by omega)).2)⟩
  obtain rfl | rfl : n = t ∨ t = n + 1 := by omega
  · exact ⟨mE2fin n s (zig_mem _ _ _ _ (2 * n * LE2 n s + w) c (by omega) (by omega)).1,
      mE2fin n s (zig_mem _ _ _ _ (2 * n * LE2 n s + w) c (by omega) (by omega)).2⟩
  · exact ⟨mE2T3 n s (zig_mem _ _ _ _ (2 * (n + 1) * LE2 n s + w) c (by omega) (by omega)).1,
      mE2T3 n s (zig_mem _ _ _ _ (2 * (n + 1) * LE2 n s + w) c (by omega) (by omega)).2⟩

/-- i = 3t + 1: rows 6t + 1 at k + 2tL and 6t + 2 at 2k + 2tL -/
lemma cA1 (t : ℕ) (ht : t ≤ n) (w : ℕ) (hw : w ≤ 2 * hE2 n s) (c : Bool) :
    (kE2 n s + 2 * t * LE2 n s + w, c) ∈ YE2 n s ∧ (kE2 n s + 2 * t * LE2 n s + w + kE2 n s, c) ∈ YE2 n s := by
  rcases Nat.lt_or_ge t n with h | h
  · exact ⟨mE2sb n s t h (fun tl => zig_mem_tl _ _ _ _
        (zigU_mem _ _ _ _ (kE2 n s + 2 * t * LE2 n s + w) c (by omega) (by omega)).1),
      mE2sb n s t h (fun tl => zig_mem_tl _ _ _ _
        (zigU_mem _ _ _ _ (kE2 n s + 2 * t * LE2 n s + w) c (by omega) (by omega)).2)⟩
  obtain rfl : n = t := by omega
  exact ⟨mE2fin n s (zig_mem_tl _ _ _ _ (zigU_mem _ _ _ _ (kE2 n s + 2 * n * LE2 n s + w) c (by omega) (by omega)).1),
    mE2fin n s (zig_mem_tl _ _ _ _ (zigU_mem _ _ _ _ (kE2 n s + 2 * n * LE2 n s + w) c (by omega) (by omega)).2)⟩

/-- i = 3t + 2: rows 6t + 3 at (2t + 1)L and 6t + 4 at k + (2t + 1)L -/
lemma cA2 (t : ℕ) (ht : t ≤ n) (w : ℕ) (hw : w ≤ 2 * hE2 n s) (c : Bool) :
    ((2 * t + 1) * LE2 n s + w, c) ∈ YE2 n s ∧ ((2 * t + 1) * LE2 n s + w + kE2 n s, c) ∈ YE2 n s := by
  rcases Nat.lt_or_ge t n with h | h
  · exact ⟨mE2sb n s t h (fun tl => zig_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _
        (zigU_mem _ _ _ _ ((2 * t + 1) * LE2 n s + w) c (by omega) (by omega)).1)),
      mE2sb n s t h (fun tl => zig_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _
        (zigU_mem _ _ _ _ ((2 * t + 1) * LE2 n s + w) c (by omega) (by omega)).2))⟩
  obtain rfl : n = t := by omega
  rcases Nat.lt_or_ge w (2 * hE2 n s) with hw' | hw'
  · exact ⟨mE2fin n s (zig_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _
        (zup_mem _ _ _ _ ((2 * n + 1) * LE2 n s + w) c (by omega) (by omega)).1)),
      mE2fin n s (zig_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _
        (zup_mem _ _ _ _ ((2 * n + 1) * LE2 n s + w) c (by omega) (by omega)).2))⟩
  obtain rfl : w = 2 * hE2 n s := by omega
  exact ⟨mE2sg n s (by cases c <;> simp [sgE2, spE2]), mE2sg n s (by cases c <;> simp [sgE2, u1E2])⟩

lemma cover_YE2 : ∀ y < mE2 n s, ∀ c, (y, c) ∈ YE2 n s := by
  intro y hy c
  have em := e2_m n s; have eL := e2_L n s; have ea := e2_a n s; have eu := e2_u n s; have euN := e2_uN n s
  have eRN := e2_RN n s; have eP := e2_P n s; have e2k := e2_2k n s
  have ek : kE2 n s = PE2 n s + aE2 n s := rfl
  have hL0 : 0 < 2 * LE2 n s := by omega
  -- rows 3r: [0, P)
  rcases Nat.lt_or_ge y (PE2 n s) with g1 | g1
  · rcases Nat.lt_or_ge y ((n + 1) * (2 * LE2 n s)) with g | g
    · have hdm := Nat.div_add_mod y (2 * LE2 n s)
      have hlt := Nat.mod_lt y hL0
      have ht : y / (2 * LE2 n s) < n + 1 := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
      generalize y / (2 * LE2 n s) = t at hdm ht
      generalize y % (2 * LE2 n s) = w at hdm hlt
      have e1 : 2 * t * LE2 n s = 2 * LE2 n s * t := by ring
      have e2 : (2 * t + 1) * LE2 n s = 2 * LE2 n s * t + LE2 n s := by ring
      rcases Nat.lt_or_ge w (LE2 n s) with hw | hw
      · have h := (cA0 n s t (by omega) w (by omega) c).1
        rwa [show 2 * t * LE2 n s + w = y by omega] at h
      · have h := (cA2 n s t (by omega) (w - LE2 n s) (by omega) c).1
        rwa [show (2 * t + 1) * LE2 n s + (w - LE2 n s) = y by omega] at h
    · have e1 : 2 * (n + 1) * LE2 n s = (n + 1) * (2 * LE2 n s) := by ring
      have h := (cA0 n s (n + 1) le_rfl (y - (n + 1) * (2 * LE2 n s)) (by omega) c).1
      rwa [show 2 * (n + 1) * LE2 n s + (y - (n + 1) * (2 * LE2 n s)) = y by omega] at h
  -- row b + 1: [P, k), the lower cells of J
  rcases Nat.lt_or_ge y (kE2 n s) with g2 | g2
  · obtain ⟨x, rfl⟩ : ∃ x, y = PE2 n s + x := ⟨y - PE2 n s, by omega⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact mE2j n s (by cases c <;> simp [jE2])
    · have h : (PE2 n s + 1 + (x - 1), c) ∈ YE2 n s :=
        (colE_mem (PE2 n s) (RE2 n s) (uE2 n s) 1 (XE2 n s + 1) (E2T1 n s) (x - 1) (by omega) c).1
      rwa [show PE2 n s + 1 + (x - 1) = PE2 n s + x by omega] at h
  -- rows 3r + 1: [k, u)
  rcases Nat.lt_or_ge y (uE2 n s) with g3 | g3
  · have hdm := Nat.div_add_mod (y - kE2 n s) (2 * LE2 n s)
    have hlt := Nat.mod_lt (y - kE2 n s) hL0
    have ht : (y - kE2 n s) / (2 * LE2 n s) < n + 1 := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
    generalize (y - kE2 n s) / (2 * LE2 n s) = t at hdm ht
    generalize (y - kE2 n s) % (2 * LE2 n s) = w at hdm hlt
    have e1 : 2 * t * LE2 n s = 2 * LE2 n s * t := by ring
    have e2 : (2 * t + 1) * LE2 n s = 2 * LE2 n s * t + LE2 n s := by ring
    rcases Nat.lt_or_ge w (LE2 n s) with hw | hw
    · have h := (cA1 n s t (by omega) w (by omega) c).1
      rwa [show kE2 n s + 2 * t * LE2 n s + w = y by omega] at h
    · have h := (cA2 n s t (by omega) (w - LE2 n s) (by omega) c).2
      rwa [show (2 * t + 1) * LE2 n s + (w - LE2 n s) + kE2 n s = y by omega] at h
  -- row b − 1: [u, N), the upper cells of J
  rcases Nat.lt_or_ge y (NE2 n s) with g4 | g4
  · obtain ⟨x, rfl⟩ : ∃ x, y = uE2 n s + x := ⟨y - uE2 n s, by omega⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact mE2j n s (by cases c <;> simp [jE2])
    · have h : (uE2 n s + 1 + (x - 1), c) ∈ YE2 n s :=
        (colE_mem (PE2 n s) (RE2 n s) (uE2 n s) 1 (XE2 n s + 1) (E2T1 n s) (x - 1) (by omega) c).2.1
      rwa [show uE2 n s + 1 + (x - 1) = uE2 n s + x by omega] at h
  -- rows 3r − 1: [N, R)
  rcases Nat.lt_or_ge y (RE2 n s) with g5 | g5
  · rcases Nat.lt_or_ge (y - NE2 n s) ((n + 1) * (2 * LE2 n s)) with g | g
    · have hdm := Nat.div_add_mod (y - NE2 n s) (2 * LE2 n s)
      have hlt := Nat.mod_lt (y - NE2 n s) hL0
      have ht : (y - NE2 n s) / (2 * LE2 n s) < n + 1 := (Nat.div_lt_iff_lt_mul hL0).2 g
      generalize (y - NE2 n s) / (2 * LE2 n s) = t at hdm ht
      generalize (y - NE2 n s) % (2 * LE2 n s) = w at hdm hlt
      have e1 : 2 * t * LE2 n s = 2 * LE2 n s * t := by ring
      rcases Nat.lt_or_ge w (LE2 n s) with hw | hw
      · have h := (cA0 n s t (by omega) w (by omega) c).2
        rwa [show 2 * t * LE2 n s + w + NE2 n s = y by omega] at h
      · have h := (cA1 n s t (by omega) (w - LE2 n s) (by omega) c).2
        rwa [show kE2 n s + 2 * t * LE2 n s + (w - LE2 n s) + kE2 n s = y by omega] at h
    · have e1 : 2 * (n + 1) * LE2 n s = (n + 1) * (2 * LE2 n s) := by ring
      have h := (cA0 n s (n + 1) le_rfl (y - NE2 n s - (n + 1) * (2 * LE2 n s)) (by omega) c).2
      rwa [show 2 * (n + 1) * LE2 n s + (y - NE2 n s - (n + 1) * (2 * LE2 n s)) + NE2 n s = y by omega] at h
  -- the crossing set R = [R, m)
  obtain ⟨x, rfl⟩ : ∃ x, y = RE2 n s + x := ⟨y - RE2 n s, by omega⟩
  cases c
  · exact mE2run n s x (by omega)
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact mE2j n s (by simp [jE2])
  · have h : (RE2 n s + 1 + (x - 1), true) ∈ YE2 n s :=
      (colE_mem (PE2 n s) (RE2 n s) (uE2 n s) 1 (XE2 n s + 1) (E2T1 n s) (x - 1) (by omega) true).2.2
    rwa [show RE2 n s + 1 + (x - 1) = RE2 n s + x by omega] at h

lemma sbE2_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (sbE2 n s t tl).length = (24 * hE2 n s + 12) + tl.length := by
  simp only [sbE2, zig_length, zigU_length]; ring

lemma length_YE2 : (YE2 n s).length = 2 * mE2 n s := by
  simp only [YE2, E2T1, E2T2, E2T3, E2T4, E2T5, finE2, colE_length, List.length_append, jE2, sgE2,
    List.length_cons, List.length_nil, zig_length, length_blk (runE2 n s) 1 (fun t => by simp [runE2]),
    length_rep (sbE2 n s) _ (sbE2_length n s), zigU_length, zup_length]
  simp only [mE2, hE2, XE2, aE2, bE2]; ring

lemma sbE2_scN (t : ℕ) (tl : List (ℕ × Bool)) : (12 * hE2 n s + 6) + scN tl ≤ scN (sbE2 n s t tl) := by
  have h1 := zig_scN (NE2 n s) (2 * t * LE2 n s) (hE2 n s) (zigU (kE2 n s) (kE2 n s + 2 * t * LE2 n s) (hE2 n s)
    (zigU (kE2 n s) ((2 * t + 1) * LE2 n s) (hE2 n s) tl))
  have h2 := zigU_scN (kE2 n s) (kE2 n s + 2 * t * LE2 n s) (hE2 n s)
    (zigU (kE2 n s) ((2 * t + 1) * LE2 n s) (hE2 n s) tl)
  have h3 := zigU_scN (kE2 n s) ((2 * t + 1) * LE2 n s) (hE2 n s) tl
  unfold sbE2; omega

lemma spokes_YE2 : 2 * mE2 n s ≤ 3 * scN (YE2 n s) + 1 := by
  have h1 := colE_scN (PE2 n s) (RE2 n s) (uE2 n s) 1 (XE2 n s + 1) (E2T1 n s)
  have h2 := scN_append (jE2 n s) (E2T2 n s)
  have h3 : scN (jE2 n s) = 2 := by simp [jE2, scN]
  have h4 := scN_append (sgE2 n s) (E2T3 n s)
  have h5 : scN (sgE2 n s) = 2 := by simp [sgE2, scN]
  have h6 := zig_scN (NE2 n s) (2 * (n + 1) * LE2 n s) (hE2 n s) (E2T4 n s)
  have h7 := scN_blk (runE2 n s) 0 (fun t => Nat.zero_le _) (aE2 n s) 0 (E2T5 n s)
  have h8 := scN_rep (sbE2 n s) _ (sbE2_scN n s) n 0 (finE2 n s)
  have h9 := zig_scN (NE2 n s) (2 * n * LE2 n s) (hE2 n s) (zigU (kE2 n s) (kE2 n s + 2 * n * LE2 n s) (hE2 n s)
    (zup (kE2 n s) ((2 * n + 1) * LE2 n s) (hE2 n s) []))
  have h10 := zigU_scN (kE2 n s) (kE2 n s + 2 * n * LE2 n s) (hE2 n s)
    (zup (kE2 n s) ((2 * n + 1) * LE2 n s) (hE2 n s) [])
  have h11 := zup_scN (kE2 n s) ((2 * n + 1) * LE2 n s) (hE2 n s) []
  have eS : 4 * (XE2 n s + 1) + 2 + 2 + (4 * hE2 n s + 2) + n * (12 * hE2 n s + 6) + (4 * hE2 n s + 2) +
      (4 * hE2 n s + 2) + 4 * hE2 n s + aE2 n s = mE2 n s := by simp only [mE2, hE2, XE2, aE2, bE2]; ring
  have ea := e2_a n s
  simp only [YE2, E2T1, E2T2, E2T3, E2T4, E2T5, finE2] at *
  omega

lemma e2_kk : kE2 n s ^ 2 + 1 = (16*n^2*s^2 + 16*n^2*s + 8*n^2 + 48*n*s^2 + 56*n*s + 28*n + 36*s^2 + 48*s + 25) *
    mE2 n s := by simp only [kE2, mE2, LE2, aE2, bE2]; ring

set_option hygiene false in
/-- one step of the E2 path in ZMod m -/
local macro "stpE2" : tactic => `(tactic| first
  | exact eOI _
  | exact eIO _
  | (apply eOO; simp only [bE2, aE2, LE2, kE2, NE2, RE2, PE2, uE2, XE2, hE2, u1E2, spE2]; push_cast; zlc)
  | (apply eOOn; simp only [bE2, aE2, LE2, kE2, NE2, RE2, PE2, uE2, XE2, hE2, u1E2, spE2]; push_cast; zlc)
  | (apply sIp hkD; simp only [bE2, aE2, LE2, kE2, NE2, RE2, PE2, uE2, XE2, hE2, u1E2, spE2]; push_cast; zlc)
  | (apply sIm hkD; simp only [bE2, aE2, LE2, kE2, NE2, RE2, PE2, uE2, XE2, hE2, u1E2, spE2]; push_cast; zlc))

open Classical in
/-- **Family (E), b = 6n + 8, in Lean**: for b = 6n + 8, a = (2s + 1)b + 3, m = a² + b² and
k = (2n + 3)L + a, L = b + (2s + 1)a (so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal. -/
theorem ft_unifE2 {m : ℕ} [NeZero m] (hm : m = mE2 n s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (kE2 n s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (kE2 n s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have h0 : ((mE2 n s : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  simp only [mE2, aE2, bE2] at h0; push_cast at h0
  have hkD : ((kE2 n s : ℕ) : ZMod m) = (((kE2 n s : ℕ) : ℤ) : ZMod m) ∨
      ((kE2 n s : ℕ) : ZMod m) = -(((kE2 n s : ℕ) : ℤ) : ZMod m) := Or.inl (Int.cast_natCast _).symm
  have hkN : ((NE2 n s : ℕ) : ZMod m) = (((kE2 n s : ℕ) : ℤ) : ZMod m) ∨
      ((NE2 n s : ℕ) : ZMod m) = -(((kE2 n s : ℕ) : ℤ) : ZMod m) := Or.inr (by
    rw [Int.cast_natCast]; simp only [NE2, kE2, LE2, aE2, bE2]; push_cast; linear_combination h0)
  have hkk : (((kE2 n s : ℕ) : ℤ) : ZMod m) * (((kE2 n s : ℕ) : ℤ) : ZMod m) = -1 := by
    rw [Int.cast_natCast]; simp only [kE2, LE2, aE2, bE2]; push_cast
    linear_combination (16*(n:ZMod m)^2*(s:ZMod m)^2 + 16*(n:ZMod m)^2*(s:ZMod m) + 8*(n:ZMod m)^2 +
      48*(n:ZMod m)*(s:ZMod m)^2 + 56*(n:ZMod m)*(s:ZMod m) + 28*(n:ZMod m) + 36*(s:ZMod m)^2 +
      48*(s:ZMod m) + 25) * h0
  have hm3 : 3 ≤ m := by
    have : 64 ≤ bE2 n * bE2 n := by simp only [bE2]; nlinarith
    rw [hm]; simp only [mE2, sq]; omega
  have hpos : 0 < hE2 n s := by simp only [hE2]; omega
  refine ft_of_ylist (k := ((kE2 n s : ℕ) : ℤ)) hm3 hkk 1 1 (by ring) (YE2 n s) (by rw [length_YE2, hm])
    (by rw [hm]; exact cover_YE2 n s) ?_ (by rw [hm]; exact spokes_YE2 n s)
  -- J
  unfold YE2
  refine colE_chain (PE2 n s) (RE2 n s) (uE2 n s) 1 (NE2 n s) (XE2 n s) (E2T1 n s) hkN
    (by simp only [bE2, aE2, LE2, NE2, RE2, PE2]; push_cast; zlc)
    (by simp only [bE2, aE2, LE2, NE2, RE2, uE2]; push_cast; zlc) ?_
  unfold E2T1 E2T2
  simp only [jE2, sgE2, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try stpE2
  -- the early band
  unfold E2T3
  obtain ⟨r1, hr1⟩ := zig_head (NE2 n s) (2 * (n + 1) * LE2 n s) (hE2 n s) (E2T4 n s)
  rw [hr1, List.isChain_cons_cons]
  refine ⟨by stpE2, ?_⟩
  rw [← hr1]
  refine zig_chain _ _ _ _ hkN ?_
  -- the outer run
  unfold E2T4
  obtain ⟨r2, hr2⟩ : ∃ r, blk (runE2 n s) 0 (aE2 n s) (E2T5 n s) = (RE2 n s + 0, false) :: r :=
    ⟨blk (runE2 n s) 1 (2 * XE2 n s + 2) (E2T5 n s), by rw [e2_a]; rfl⟩
  rw [hr2, List.isChain_cons_cons]
  refine ⟨by stpE2, ?_⟩
  rw [← hr2]
  refine chain_blk' _ (runE2 n s) (fun t => (RE2 n s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) (aE2 n s) 0 _
    (by rw [e2_a]; omega) (fun t' ht' => ?_)
  · simp only [runE2, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpE2
  obtain rfl : t' = 2 * XE2 n s + 2 := by rw [e2_a] at ht'; omega
  -- the superblocks
  have hfin : ∃ r, finE2 n s = (2 * (0 + n) * LE2 n s, false) :: r := by
    obtain ⟨r, hr⟩ := zig_head (NE2 n s) (2 * n * LE2 n s) (hE2 n s) (zigU (kE2 n s) (kE2 n s + 2 * n * LE2 n s)
      (hE2 n s) (zup (kE2 n s) ((2 * n + 1) * LE2 n s) (hE2 n s) []))
    exact ⟨r, by rw [zero_add]; exact hr⟩
  unfold E2T5
  obtain ⟨r3, hr3⟩ := rep_head0 (sbE2 n s) (fun t => (2 * t * LE2 n s, false)) (fun t tl => zig_head _ _ _ _)
    n 0 (finE2 n s) hfin
  simp only [runE2, List.cons_append, List.nil_append]
  rw [hr3, List.isChain_cons_cons]
  refine ⟨by stpE2, ?_⟩
  rw [← hr3]
  refine rep_chain0 _ (sbE2 n s) (fun t => (2 * t * LE2 n s, false))
    (fun t => ((2 * t + 1) * LE2 n s + 2 * hE2 n s, false)) (fun t tl => zig_head _ _ _ _) (fun t tl h => ?_)
    (fun t => by stpE2) n 0 _ hfin ?_
  · unfold sbE2
    refine zig_chain _ _ _ _ hkN ?_
    obtain ⟨r4, hr4⟩ := zigU_head (kE2 n s) (kE2 n s + 2 * t * LE2 n s) (hE2 n s)
      (zigU (kE2 n s) ((2 * t + 1) * LE2 n s) (hE2 n s) tl)
    rw [hr4, List.isChain_cons_cons]
    refine ⟨by stpE2, ?_⟩
    rw [← hr4]
    refine zigU_chain _ _ _ _ hkD ?_
    obtain ⟨r5, hr5⟩ := zigU_head (kE2 n s) ((2 * t + 1) * LE2 n s) (hE2 n s) tl
    rw [hr5, List.isChain_cons_cons]
    refine ⟨by stpE2, ?_⟩
    rw [← hr5]
    exact zigU_chain _ _ _ _ hkD h
  · unfold finE2
    refine zig_chain _ _ _ _ hkN ?_
    obtain ⟨r6, hr6⟩ := zigU_head (kE2 n s) (kE2 n s + 2 * n * LE2 n s) (hE2 n s)
      (zup (kE2 n s) ((2 * n + 1) * LE2 n s) (hE2 n s) [])
    rw [hr6, List.isChain_cons_cons]
    refine ⟨by stpE2, ?_⟩
    rw [← hr6]
    refine zigU_chain _ _ _ _ hkD ?_
    obtain ⟨r7, hr7⟩ := zup_head' (kE2 n s) ((2 * n + 1) * LE2 n s) (hE2 n s) [] hpos
    rw [hr7, List.isChain_cons_cons]
    refine ⟨by stpE2, ?_⟩
    rw [← hr7]
    exact zup_chain_nil _ _ _ hpos hkD

end E2

/-! ## E4: b = 6n + 10 -/

section E4
variable (n s : ℕ)

def bE4 : ℕ := 6 * n + 10
/-- a = (2s + 1)b + 3 -/
def aE4 : ℕ := (2 * s + 1) * bE4 n + 3
/-- L = b + (2s + 1)a, the row length -/
def LE4 : ℕ := bE4 n + (2 * s + 1) * aE4 n s
def mE4 : ℕ := aE4 n s ^ 2 + bE4 n ^ 2
/-- k = (4n + 7)L + 2a -/
def kE4 : ℕ := (4 * n + 7) * LE4 n s + 2 * aE4 n s
/-- N = m − k -/
def NE4 : ℕ := (2 * n + 3) * LE4 n s + aE4 n s
/-- R = m − a -/
def RE4 : ℕ := bE4 n * LE4 n s + 2 * aE4 n s
/-- P = k − a (row b + 1) -/
def PE4 : ℕ := (4 * n + 7) * LE4 n s + aE4 n s
/-- u = m − a − k (row b − 1) -/
def uE4 : ℕ := (2 * n + 3) * LE4 n s
/-- X = (a − 3)/2 -/
def XE4 : ℕ := (2 * s + 1) * (3 * n + 5)
/-- h = (L − 1)/2 -/
def hE4 : ℕ := 3 * n + 5 + (2 * s + 1) * XE4 n s + 3 * s + 1
/-- u − 1 and its σ-partner (the single column) -/
def u1E4 : ℕ := 2 * (n + 1) * LE4 n s + 2 * hE4 n s
def spE4 : ℕ := 2 * (n + 1) * LE4 n s + 2 * hE4 n s + NE4 n s

lemma e4_m : mE4 n s = RE4 n s + aE4 n s := by simp only [mE4, RE4, LE4, aE4, bE4]; ring
lemma e4_L : LE4 n s = 2 * hE4 n s + 1 := by simp only [LE4, hE4, XE4, aE4, bE4]; ring
lemma e4_a : aE4 n s = 2 * XE4 n s + 3 := by simp only [aE4, XE4, bE4]; ring
lemma e4_u : uE4 n s = (n + 1) * (2 * LE4 n s) + LE4 n s := by simp only [uE4]; ring
lemma e4_uN : NE4 n s = uE4 n s + aE4 n s := by simp only [NE4, uE4]
lemma e4_P : PE4 n s = NE4 n s + (n + 2) * (2 * LE4 n s) := by simp only [PE4, NE4]; ring
lemma e4_k : kE4 n s = PE4 n s + aE4 n s := by simp only [PE4, kE4]; ring
lemma e4_R : RE4 n s = kE4 n s + (n + 1) * (2 * LE4 n s) + LE4 n s := by simp only [RE4, kE4, bE4]; ring
lemma e4_2N : 2 * NE4 n s + LE4 n s = kE4 n s := by simp only [kE4, NE4]; ring

def jE4 : List (ℕ × Bool) :=
  [(PE4 n s, false), (PE4 n s, true), (RE4 n s, true), (uE4 n s, true), (uE4 n s, false)]
def sgE4 : List (ℕ × Bool) := [(u1E4 n s, false), (u1E4 n s, true), (spE4 n s, true), (spE4 n s, false)]
def runE4 (t : ℕ) : List (ℕ × Bool) := [(RE4 n s + t, false)]
/-- superblock t: row pairs (6t, 6t − 1), (6t + 2, 6t + 1), (6t + 4, 6t + 3) -/
def sbE4 (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zig (NE4 n s) (2 * t * LE4 n s) (hE4 n s) (zig (NE4 n s) (NE4 n s + (2 * t + 1) * LE4 n s) (hE4 n s)
    (zigU (kE4 n s) ((2 * t + 1) * LE4 n s) (hE4 n s) tl))
/-- the last band (rows b − 4, b − 5), one column short -/
def finE4 : List (ℕ × Bool) := zevA (NE4 n s) (2 * (n + 1) * LE4 n s) (hE4 n s) []

def E4T5 : List (ℕ × Bool) := rep (sbE4 n s) 0 (n + 1) (finE4 n s)
def E4T4 : List (ℕ × Bool) := blk (runE4 n s) 0 (aE4 n s) (E4T5 n s)
def E4T3 : List (ℕ × Bool) := zig (NE4 n s) (NE4 n s + (2 * (n + 1) + 1) * LE4 n s) (hE4 n s) (E4T4 n s)
def E4T2 : List (ℕ × Bool) := sgE4 n s ++ E4T3 n s
def E4T1 : List (ℕ × Bool) := jE4 n s ++ E4T2 n s
/-- **the Hamiltonian path of family (E), b = 6n + 10** -/
def YE4 : List (ℕ × Bool) := blkD (colE (PE4 n s) (RE4 n s) (uE4 n s) 1) 0 (XE4 n s + 1) (E4T1 n s)

lemma mE4T1 {x : ℕ × Bool} (hx : x ∈ E4T1 n s) : x ∈ YE4 n s := mem_blkD_tl _ 0 _ hx _
lemma mE4j {x : ℕ × Bool} (hx : x ∈ jE4 n s) : x ∈ YE4 n s := mE4T1 n s (List.mem_append_left _ hx)
lemma mE4T2 {x : ℕ × Bool} (hx : x ∈ E4T2 n s) : x ∈ YE4 n s := mE4T1 n s (List.mem_append_right _ hx)
lemma mE4sg {x : ℕ × Bool} (hx : x ∈ sgE4 n s) : x ∈ YE4 n s := mE4T2 n s (List.mem_append_left _ hx)
lemma mE4T3 {x : ℕ × Bool} (hx : x ∈ E4T3 n s) : x ∈ YE4 n s := mE4T2 n s (List.mem_append_right _ hx)
lemma mE4T4 {x : ℕ × Bool} (hx : x ∈ E4T4 n s) : x ∈ YE4 n s := mE4T3 n s (zig_mem_tl _ _ _ _ hx)
lemma mE4run (t : ℕ) (ht : t < aE4 n s) : (RE4 n s + t, false) ∈ YE4 n s :=
  mE4T4 n s (mem_blk _ _ 0 _ t ht (by simp [runE4]))
lemma mE4T5 {x : ℕ × Bool} (hx : x ∈ E4T5 n s) : x ∈ YE4 n s := mE4T4 n s (mem_blk_tl _ _ _ _ hx)
lemma sbE4_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ sbE4 n s t tl :=
  zig_mem_tl _ _ _ _ (zig_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _ h))
lemma mE4sb {x : ℕ × Bool} (t : ℕ) (ht : t < n + 1) (hx : ∀ tl, x ∈ sbE4 n s t tl) : x ∈ YE4 n s :=
  mE4T5 n s (mem_rep (sbE4 n s) (sbE4_tl n s) t hx (n + 1) 0 _ (by omega) (by omega))
lemma mE4fin {x : ℕ × Bool} (hx : x ∈ finE4 n s) : x ∈ YE4 n s :=
  mE4T5 n s (mem_rep_tl (sbE4 n s) (sbE4_tl n s) _ _ _ hx)

/-- row pair (6t, 6t − 1): rows at 2tL and N + 2tL -/
lemma cB0 (t : ℕ) (ht : t ≤ n + 1) (w : ℕ) (hw : w ≤ 2 * hE4 n s) (c : Bool) :
    (2 * t * LE4 n s + w, c) ∈ YE4 n s ∧ (2 * t * LE4 n s + w + NE4 n s, c) ∈ YE4 n s := by
  rcases Nat.lt_or_ge t (n + 1) with h | h
  · exact ⟨mE4sb n s t h (fun tl => (zig_mem _ _ _ _ (2 * t * LE4 n s + w) c (by omega) (by omega)).1),
      mE4sb n s t h (fun tl => (zig_mem _ _ _ _ (2 * t * LE4 n s + w) c (by omega) (by omega)).2)⟩
  obtain rfl : t = n + 1 := by omega
  rcases Nat.lt_or_ge w (2 * hE4 n s) with hw' | hw'
  · exact ⟨mE4fin n s (zevA_mem _ _ _ _ (2 * (n + 1) * LE4 n s + w) c (by omega) (by omega)).1,
      mE4fin n s (zevA_mem _ _ _ _ (2 * (n + 1) * LE4 n s + w) c (by omega) (by omega)).2⟩
  obtain rfl : w = 2 * hE4 n s := by omega
  exact ⟨mE4sg n s (by cases c <;> simp [sgE4, u1E4]), mE4sg n s (by cases c <;> simp [sgE4, spE4])⟩

/-- row pair (6t + 2, 6t + 1): rows at N + (2t + 1)L and k + 2tL = 2N + (2t + 1)L -/
lemma cB1 (t : ℕ) (ht : t ≤ n + 1) (w : ℕ) (hw : w ≤ 2 * hE4 n s) (c : Bool) :
    (NE4 n s + (2 * t + 1) * LE4 n s + w, c) ∈ YE4 n s ∧
      (NE4 n s + (2 * t + 1) * LE4 n s + w + NE4 n s, c) ∈ YE4 n s := by
  rcases Nat.lt_or_ge t (n + 1) with h | h
  · exact ⟨mE4sb n s t h (fun tl => zig_mem_tl _ _ _ _
        (zig_mem _ _ _ _ (NE4 n s + (2 * t + 1) * LE4 n s + w) c (by omega) (by omega)).1),
      mE4sb n s t h (fun tl => zig_mem_tl _ _ _ _
        (zig_mem _ _ _ _ (NE4 n s + (2 * t + 1) * LE4 n s + w) c (by omega) (by omega)).2)⟩
  obtain rfl : t = n + 1 := by omega
  exact ⟨mE4T3 n s (zig_mem _ _ _ _ (NE4 n s + (2 * (n + 1) + 1) * LE4 n s + w) c (by omega) (by omega)).1,
    mE4T3 n s (zig_mem _ _ _ _ (NE4 n s + (2 * (n + 1) + 1) * LE4 n s + w) c (by omega) (by omega)).2⟩

/-- row pair (6t + 4, 6t + 3): rows at (2t + 1)L and k + (2t + 1)L -/
lemma cB2 (t : ℕ) (ht : t ≤ n) (w : ℕ) (hw : w ≤ 2 * hE4 n s) (c : Bool) :
    ((2 * t + 1) * LE4 n s + w, c) ∈ YE4 n s ∧ ((2 * t + 1) * LE4 n s + w + kE4 n s, c) ∈ YE4 n s :=
  ⟨mE4sb n s t (by omega) (fun tl => zig_mem_tl _ _ _ _ (zig_mem_tl _ _ _ _
      (zigU_mem _ _ _ _ ((2 * t + 1) * LE4 n s + w) c (by omega) (by omega)).1)),
    mE4sb n s t (by omega) (fun tl => zig_mem_tl _ _ _ _ (zig_mem_tl _ _ _ _
      (zigU_mem _ _ _ _ ((2 * t + 1) * LE4 n s + w) c (by omega) (by omega)).2))⟩

lemma cover_YE4 : ∀ y < mE4 n s, ∀ c, (y, c) ∈ YE4 n s := by
  intro y hy c
  have em := e4_m n s; have eL := e4_L n s; have ea := e4_a n s; have eu := e4_u n s; have euN := e4_uN n s
  have eP := e4_P n s; have ek := e4_k n s; have eR := e4_R n s; have e2N := e4_2N n s
  have hL0 : 0 < 2 * LE4 n s := by omega
  -- rows 3r: [0, u)
  rcases Nat.lt_or_ge y (uE4 n s) with g1 | g1
  · rcases Nat.lt_or_ge y ((n + 1) * (2 * LE4 n s)) with g | g
    · have hdm := Nat.div_add_mod y (2 * LE4 n s)
      have hlt := Nat.mod_lt y hL0
      have ht : y / (2 * LE4 n s) < n + 1 := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
      generalize y / (2 * LE4 n s) = t at hdm ht
      generalize y % (2 * LE4 n s) = w at hdm hlt
      have e1 : 2 * t * LE4 n s = 2 * LE4 n s * t := by ring
      have e2 : (2 * t + 1) * LE4 n s = 2 * LE4 n s * t + LE4 n s := by ring
      rcases Nat.lt_or_ge w (LE4 n s) with hw | hw
      · have h := (cB0 n s t (by omega) w (by omega) c).1
        rwa [show 2 * t * LE4 n s + w = y by omega] at h
      · have h := (cB2 n s t (by omega) (w - LE4 n s) (by omega) c).1
        rwa [show (2 * t + 1) * LE4 n s + (w - LE4 n s) = y by omega] at h
    · have e1 : 2 * (n + 1) * LE4 n s = (n + 1) * (2 * LE4 n s) := by ring
      have h := (cB0 n s (n + 1) le_rfl (y - (n + 1) * (2 * LE4 n s)) (by omega) c).1
      rwa [show 2 * (n + 1) * LE4 n s + (y - (n + 1) * (2 * LE4 n s)) = y by omega] at h
  -- row b − 1: [u, N), the upper cells of J
  rcases Nat.lt_or_ge y (NE4 n s) with g2 | g2
  · obtain ⟨x, rfl⟩ : ∃ x, y = uE4 n s + x := ⟨y - uE4 n s, by omega⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact mE4j n s (by cases c <;> simp [jE4])
    · have h : (uE4 n s + 1 + (x - 1), c) ∈ YE4 n s :=
        (colE_mem (PE4 n s) (RE4 n s) (uE4 n s) 1 (XE4 n s + 1) (E4T1 n s) (x - 1) (by omega) c).2.1
      rwa [show uE4 n s + 1 + (x - 1) = uE4 n s + x by omega] at h
  -- rows 3r − 1: [N, P)
  rcases Nat.lt_or_ge y (PE4 n s) with g3 | g3
  · have hdm := Nat.div_add_mod (y - NE4 n s) (2 * LE4 n s)
    have hlt := Nat.mod_lt (y - NE4 n s) hL0
    have ht : (y - NE4 n s) / (2 * LE4 n s) < n + 2 := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
    generalize (y - NE4 n s) / (2 * LE4 n s) = t at hdm ht
    generalize (y - NE4 n s) % (2 * LE4 n s) = w at hdm hlt
    have e1 : 2 * t * LE4 n s = 2 * LE4 n s * t := by ring
    have e2 : (2 * t + 1) * LE4 n s = 2 * LE4 n s * t + LE4 n s := by ring
    rcases Nat.lt_or_ge w (LE4 n s) with hw | hw
    · have h := (cB0 n s t (by omega) w (by omega) c).2
      rwa [show 2 * t * LE4 n s + w + NE4 n s = y by omega] at h
    · have h := (cB1 n s t (by omega) (w - LE4 n s) (by omega) c).1
      rwa [show NE4 n s + (2 * t + 1) * LE4 n s + (w - LE4 n s) = y by omega] at h
  -- row b + 1: [P, k), the lower cells of J
  rcases Nat.lt_or_ge y (kE4 n s) with g4 | g4
  · obtain ⟨x, rfl⟩ : ∃ x, y = PE4 n s + x := ⟨y - PE4 n s, by omega⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact mE4j n s (by cases c <;> simp [jE4])
    · have h : (PE4 n s + 1 + (x - 1), c) ∈ YE4 n s :=
        (colE_mem (PE4 n s) (RE4 n s) (uE4 n s) 1 (XE4 n s + 1) (E4T1 n s) (x - 1) (by omega) c).1
      rwa [show PE4 n s + 1 + (x - 1) = PE4 n s + x by omega] at h
  -- rows 3r + 1: [k, R)
  rcases Nat.lt_or_ge y (RE4 n s) with g5 | g5
  · rcases Nat.lt_or_ge (y - kE4 n s) ((n + 1) * (2 * LE4 n s)) with g | g
    · have hdm := Nat.div_add_mod (y - kE4 n s) (2 * LE4 n s)
      have hlt := Nat.mod_lt (y - kE4 n s) hL0
      have ht : (y - kE4 n s) / (2 * LE4 n s) < n + 1 := (Nat.div_lt_iff_lt_mul hL0).2 g
      generalize (y - kE4 n s) / (2 * LE4 n s) = t at hdm ht
      generalize (y - kE4 n s) % (2 * LE4 n s) = w at hdm hlt
      have e1 : 2 * t * LE4 n s = 2 * LE4 n s * t := by ring
      have e2 : (2 * t + 1) * LE4 n s = 2 * LE4 n s * t + LE4 n s := by ring
      rcases Nat.lt_or_ge w (LE4 n s) with hw | hw
      · have h := (cB1 n s t (by omega) w (by omega) c).2
        rwa [show NE4 n s + (2 * t + 1) * LE4 n s + w + NE4 n s = y by omega] at h
      · have h := (cB2 n s t (by omega) (w - LE4 n s) (by omega) c).2
        rwa [show (2 * t + 1) * LE4 n s + (w - LE4 n s) + kE4 n s = y by omega] at h
    · have e1 : (2 * (n + 1) + 1) * LE4 n s = (n + 1) * (2 * LE4 n s) + LE4 n s := by ring
      have h := (cB1 n s (n + 1) le_rfl (y - kE4 n s - (n + 1) * (2 * LE4 n s)) (by omega) c).2
      rwa [show NE4 n s + (2 * (n + 1) + 1) * LE4 n s + (y - kE4 n s - (n + 1) * (2 * LE4 n s)) + NE4 n s = y
        by omega] at h
  -- the crossing set R = [R, m)
  obtain ⟨x, rfl⟩ : ∃ x, y = RE4 n s + x := ⟨y - RE4 n s, by omega⟩
  cases c
  · exact mE4run n s x (by omega)
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact mE4j n s (by simp [jE4])
  · have h : (RE4 n s + 1 + (x - 1), true) ∈ YE4 n s :=
      (colE_mem (PE4 n s) (RE4 n s) (uE4 n s) 1 (XE4 n s + 1) (E4T1 n s) (x - 1) (by omega) true).2.2
    rwa [show RE4 n s + 1 + (x - 1) = RE4 n s + x by omega] at h

lemma sbE4_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (sbE4 n s t tl).length = (24 * hE4 n s + 12) + tl.length := by
  simp only [sbE4, zig_length, zigU_length]; ring

lemma length_YE4 : (YE4 n s).length = 2 * mE4 n s := by
  simp only [YE4, E4T1, E4T2, E4T3, E4T4, E4T5, finE4, colE_length, List.length_append, jE4, sgE4,
    List.length_cons, List.length_nil, zig_length, length_blk (runE4 n s) 1 (fun t => by simp [runE4]),
    length_rep (sbE4 n s) _ (sbE4_length n s), zevA_length]
  simp only [mE4, hE4, XE4, aE4, bE4]; ring

lemma sbE4_scN (t : ℕ) (tl : List (ℕ × Bool)) : (12 * hE4 n s + 6) + scN tl ≤ scN (sbE4 n s t tl) := by
  have h1 := zig_scN (NE4 n s) (2 * t * LE4 n s) (hE4 n s) (zig (NE4 n s) (NE4 n s + (2 * t + 1) * LE4 n s)
    (hE4 n s) (zigU (kE4 n s) ((2 * t + 1) * LE4 n s) (hE4 n s) tl))
  have h2 := zig_scN (NE4 n s) (NE4 n s + (2 * t + 1) * LE4 n s) (hE4 n s)
    (zigU (kE4 n s) ((2 * t + 1) * LE4 n s) (hE4 n s) tl)
  have h3 := zigU_scN (kE4 n s) ((2 * t + 1) * LE4 n s) (hE4 n s) tl
  unfold sbE4; omega

lemma spokes_YE4 : 2 * mE4 n s ≤ 3 * scN (YE4 n s) + 1 := by
  have h1 := colE_scN (PE4 n s) (RE4 n s) (uE4 n s) 1 (XE4 n s + 1) (E4T1 n s)
  have h2 := scN_append (jE4 n s) (E4T2 n s)
  have h3 : scN (jE4 n s) = 2 := by simp [jE4, scN]
  have h4 := scN_append (sgE4 n s) (E4T3 n s)
  have h5 : scN (sgE4 n s) = 2 := by simp [sgE4, scN]
  have h6 := zig_scN (NE4 n s) (NE4 n s + (2 * (n + 1) + 1) * LE4 n s) (hE4 n s) (E4T4 n s)
  have h7 := scN_blk (runE4 n s) 0 (fun t => Nat.zero_le _) (aE4 n s) 0 (E4T5 n s)
  have h8 := scN_rep (sbE4 n s) _ (sbE4_scN n s) (n + 1) 0 (finE4 n s)
  have h9 := zevA_scN (NE4 n s) (2 * (n + 1) * LE4 n s) (hE4 n s) []
  have eS : 4 * (XE4 n s + 1) + 2 + 2 + (4 * hE4 n s + 2) + (n + 1) * (12 * hE4 n s + 6) + 4 * hE4 n s +
      aE4 n s = mE4 n s := by simp only [mE4, hE4, XE4, aE4, bE4]; ring
  have ea := e4_a n s
  simp only [YE4, E4T1, E4T2, E4T3, E4T4, E4T5, finE4] at *
  omega

set_option hygiene false in
/-- one step of the E4 path in ZMod m -/
local macro "stpE4" : tactic => `(tactic| first
  | exact eOI _
  | exact eIO _
  | (apply eOO; simp only [bE4, aE4, LE4, kE4, NE4, RE4, PE4, uE4, XE4, hE4, u1E4, spE4]; push_cast; zlc)
  | (apply eOOn; simp only [bE4, aE4, LE4, kE4, NE4, RE4, PE4, uE4, XE4, hE4, u1E4, spE4]; push_cast; zlc)
  | (apply sIp hkD; simp only [bE4, aE4, LE4, kE4, NE4, RE4, PE4, uE4, XE4, hE4, u1E4, spE4]; push_cast; zlc)
  | (apply sIm hkD; simp only [bE4, aE4, LE4, kE4, NE4, RE4, PE4, uE4, XE4, hE4, u1E4, spE4]; push_cast; zlc))

open Classical in
/-- **Family (E), b = 6n + 10, in Lean**: for b = 6n + 10, a = (2s + 1)b + 3, m = a² + b² and
k = (4n + 7)L + 2a, L = b + (2s + 1)a (so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal. -/
theorem ft_unifE4 {m : ℕ} [NeZero m] (hm : m = mE4 n s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (kE4 n s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (kE4 n s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have h0 : ((mE4 n s : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  simp only [mE4, aE4, bE4] at h0; push_cast at h0
  have hkD : ((kE4 n s : ℕ) : ZMod m) = (((kE4 n s : ℕ) : ℤ) : ZMod m) ∨
      ((kE4 n s : ℕ) : ZMod m) = -(((kE4 n s : ℕ) : ℤ) : ZMod m) := Or.inl (Int.cast_natCast _).symm
  have hkN : ((NE4 n s : ℕ) : ZMod m) = (((kE4 n s : ℕ) : ℤ) : ZMod m) ∨
      ((NE4 n s : ℕ) : ZMod m) = -(((kE4 n s : ℕ) : ℤ) : ZMod m) := Or.inr (by
    rw [Int.cast_natCast]; simp only [NE4, kE4, LE4, aE4, bE4]; push_cast; linear_combination h0)
  have hkk : (((kE4 n s : ℕ) : ℤ) : ZMod m) * (((kE4 n s : ℕ) : ℤ) : ZMod m) = -1 := by
    rw [Int.cast_natCast]; simp only [kE4, LE4, aE4, bE4]; push_cast
    linear_combination 2 * (32*(n:ZMod m)^2*(s:ZMod m)^2 + 32*(n:ZMod m)^2*(s:ZMod m) + 16*(n:ZMod m)^2 +
      112*(n:ZMod m)*(s:ZMod m)^2 + 128*(n:ZMod m)*(s:ZMod m) + 64*(n:ZMod m) + 98*(s:ZMod m)^2 +
      126*(s:ZMod m) + 65) * h0
  have hm3 : 3 ≤ m := by
    have : 100 ≤ bE4 n * bE4 n := by simp only [bE4]; nlinarith
    rw [hm]; simp only [mE4, sq]; omega
  have hpos : 0 < hE4 n s := by simp only [hE4]; omega
  refine ft_of_ylist (k := ((kE4 n s : ℕ) : ℤ)) hm3 hkk 1 1 (by ring) (YE4 n s) (by rw [length_YE4, hm])
    (by rw [hm]; exact cover_YE4 n s) ?_ (by rw [hm]; exact spokes_YE4 n s)
  -- J
  unfold YE4
  refine colE_chain (PE4 n s) (RE4 n s) (uE4 n s) 1 (NE4 n s) (XE4 n s) (E4T1 n s) hkN
    (by simp only [bE4, aE4, LE4, NE4, RE4, PE4]; push_cast; zlc)
    (by simp only [bE4, aE4, LE4, NE4, RE4, uE4]; push_cast; zlc) ?_
  unfold E4T1 E4T2
  simp only [jE4, sgE4, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try stpE4
  -- the early band
  unfold E4T3
  obtain ⟨r1, hr1⟩ := zig_head (NE4 n s) (NE4 n s + (2 * (n + 1) + 1) * LE4 n s) (hE4 n s) (E4T4 n s)
  rw [hr1, List.isChain_cons_cons]
  refine ⟨by stpE4, ?_⟩
  rw [← hr1]
  refine zig_chain _ _ _ _ hkN ?_
  -- the outer run
  unfold E4T4
  obtain ⟨r2, hr2⟩ : ∃ r, blk (runE4 n s) 0 (aE4 n s) (E4T5 n s) = (RE4 n s + 0, false) :: r :=
    ⟨blk (runE4 n s) 1 (2 * XE4 n s + 2) (E4T5 n s), by rw [e4_a]; rfl⟩
  rw [hr2, List.isChain_cons_cons]
  refine ⟨by stpE4, ?_⟩
  rw [← hr2]
  refine chain_blk' _ (runE4 n s) (fun t => (RE4 n s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) (aE4 n s) 0 _
    (by rw [e4_a]; omega) (fun t' ht' => ?_)
  · simp only [runE4, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpE4
  obtain rfl : t' = 2 * XE4 n s + 2 := by rw [e4_a] at ht'; omega
  -- the superblocks
  have hfin : ∃ r, finE4 n s = (2 * (0 + (n + 1)) * LE4 n s, false) :: r := by
    obtain ⟨r, hr⟩ := zevA_head' (NE4 n s) (2 * (n + 1) * LE4 n s) (hE4 n s) [] hpos
    exact ⟨r, by rw [zero_add]; exact hr⟩
  unfold E4T5
  obtain ⟨r3, hr3⟩ := rep_head0 (sbE4 n s) (fun t => (2 * t * LE4 n s, false)) (fun t tl => zig_head _ _ _ _)
    (n + 1) 0 (finE4 n s) hfin
  simp only [runE4, List.cons_append, List.nil_append]
  rw [hr3, List.isChain_cons_cons]
  refine ⟨by stpE4, ?_⟩
  rw [← hr3]
  refine rep_chain0 _ (sbE4 n s) (fun t => (2 * t * LE4 n s, false))
    (fun t => ((2 * t + 1) * LE4 n s + 2 * hE4 n s, false)) (fun t tl => zig_head _ _ _ _) (fun t tl h => ?_)
    (fun t => by stpE4) (n + 1) 0 _ hfin ?_
  · unfold sbE4
    refine zig_chain _ _ _ _ hkN ?_
    obtain ⟨r4, hr4⟩ := zig_head (NE4 n s) (NE4 n s + (2 * t + 1) * LE4 n s) (hE4 n s)
      (zigU (kE4 n s) ((2 * t + 1) * LE4 n s) (hE4 n s) tl)
    rw [hr4, List.isChain_cons_cons]
    refine ⟨by stpE4, ?_⟩
    rw [← hr4]
    refine zig_chain _ _ _ _ hkN ?_
    obtain ⟨r5, hr5⟩ := zigU_head (kE4 n s) ((2 * t + 1) * LE4 n s) (hE4 n s) tl
    rw [hr5, List.isChain_cons_cons]
    refine ⟨by stpE4, ?_⟩
    rw [← hr5]
    exact zigU_chain _ _ _ _ hkD h
  · exact zevA_chain_nil _ _ _ hpos hkN

end E4

end FTGPU

#print axioms FTGPU.ft_unifE2
#print axioms FTGPU.ft_unifE4
