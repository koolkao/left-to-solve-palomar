/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPUnifB

/-!
# Building blocks for Theorem 9.12 (C), (D) in Lean (new in v1.16.0)

Shared by `FTGPUnifC` (a ≡ 1 (mod 2b)) and `FTGPUnifD` (a ≡ 2b − 1 (mod 2b)). Every block is a function
`List (ℕ × Bool) → List (ℕ × Bool)` (the block followed by the tail `tl`) with lemmas for its head, its length, its
spoke count, its cells, and the chain property: if the last cell of the block can be followed by `tl`, the whole
list is a σ/τ chain. Cells are rim positions (q = 1); every inner step is ±k through a hypothesis
`(L : ZMod m) = k ∨ (L : ZMod m) = −k`.

* `zup D y0 n`: an ascending band of 2n columns entered at the upper cell y0 + D;
* `zevA D y0 n`: an ascending band of 2n columns entered at the lower cell y0;
* `zerD D y0 n`: a descending band of 2n columns entered at the lower cell y0 + 2n − 1;
* `colC P M u x0 n` / `colE P M u x0 n`: n ascending / descending double columns of band 0, each through two
  inner R cells M + x (P + x → M + x → u + x are inner steps +L);
* `GCt L G B`: the 4-chain block of the C2 path (b = 4n + 6, Theorem C2 of
  `reviews/gp-uniform-fable-proof-CD.md`) on the cells [B, B + 4L), L = 2G + 4, entered at B and left at
  B + 4L − 1;
* `GDt L G g`: the 4-chain block of the D0 path on [g, g + 4L), entered at g + 4L − 1 and left at g;
* `rep f t n` / `repD f t n`: n blocks f t, …, f (t + n − 1) in ascending / descending order.

No `decide`: every lemma is symbolic.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

attribute [local irreducible] stepB emb

section Rep
variable {α : Type}

/-- n blocks f t, f (t + 1), …, f (t + n − 1), then `tl` -/
def rep (f : ℕ → List α → List α) : ℕ → ℕ → List α → List α
  | _, 0, tl => tl
  | t, n + 1, tl => f t (rep f (t + 1) n tl)

/-- n blocks f (t + n − 1), …, f t, then `tl` -/
def repD (f : ℕ → List α → List α) (t : ℕ) : ℕ → List α → List α
  | 0, tl => tl
  | n + 1, tl => f (t + n) (repD f t n tl)

variable (f : ℕ → List α → List α)

lemma rep_chain (R : α → α → Prop) (hd lst : ℕ → α) (hh : ∀ t tl, ∃ r, f t tl = hd t :: r)
    (hc : ∀ t tl, List.IsChain R (lst t :: tl) → List.IsChain R (f t tl)) (hl : ∀ t, R (lst t) (hd (t + 1))) :
    ∀ n t tl, List.IsChain R (lst (t + n) :: tl) → List.IsChain R (rep f t (n + 1) tl)
  | 0, t, tl, h => hc t tl h
  | n + 1, t, tl, h => by
    refine hc t _ ?_
    obtain ⟨r, hr⟩ := hh (t + 1) (rep f (t + 1 + 1) n tl)
    have ih := rep_chain R hd lst hh hc hl n (t + 1) tl (by rwa [show t + 1 + n = t + (n + 1) by omega])
    change List.IsChain R (lst t :: f (t + 1) (rep f (t + 1 + 1) n tl))
    rw [hr, List.isChain_cons_cons]
    exact ⟨hl t, hr ▸ ih⟩

lemma repD_chain (R : α → α → Prop) (hd lst : ℕ → α) (hh : ∀ t tl, ∃ r, f t tl = hd t :: r)
    (hc : ∀ t tl, List.IsChain R (lst t :: tl) → List.IsChain R (f t tl)) (hl : ∀ t, R (lst (t + 1)) (hd t))
    (t : ℕ) (tl : List α) (h : List.IsChain R (lst t :: tl)) : ∀ n, List.IsChain R (repD f t (n + 1) tl)
  | 0 => hc t tl h
  | n + 1 => by
    refine hc _ _ ?_
    obtain ⟨r, hr⟩ := hh (t + n) (repD f t n tl)
    have ih := repD_chain R hd lst hh hc hl t tl h n
    change List.IsChain R (lst (t + (n + 1)) :: f (t + n) (repD f t n tl))
    rw [hr, List.isChain_cons_cons]
    exact ⟨hl (t + n), hr ▸ ih⟩

lemma rep_head (hd : ℕ → α) (hh : ∀ t tl, ∃ r, f t tl = hd t :: r) (t n : ℕ) (tl : List α) :
    ∃ r, rep f t (n + 1) tl = hd t :: r := hh t _
lemma repD_head (hd : ℕ → α) (hh : ∀ t tl, ∃ r, f t tl = hd t :: r) (t n : ℕ) (tl : List α) :
    ∃ r, repD f t (n + 1) tl = hd (t + n) :: r := hh _ _

lemma mem_rep_tl (ht : ∀ t tl x, x ∈ tl → x ∈ f t tl) {x : α} : ∀ n t tl, x ∈ tl → x ∈ rep f t n tl
  | 0, _, _, h => h
  | n + 1, t, tl, h => ht _ _ _ (mem_rep_tl ht n (t + 1) tl h)
lemma mem_repD_tl (ht : ∀ t tl x, x ∈ tl → x ∈ f t tl) {x : α} (t : ℕ) (tl : List α) (h : x ∈ tl) :
    ∀ n, x ∈ repD f t n tl
  | 0 => h
  | n + 1 => ht _ _ _ (mem_repD_tl ht t tl h n)

lemma mem_rep (ht : ∀ t tl x, x ∈ tl → x ∈ f t tl) {x : α} (i : ℕ) (hx : ∀ tl, x ∈ f i tl) :
    ∀ n t tl, t ≤ i → i < t + n → x ∈ rep f t n tl
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | n + 1, t, tl, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact hx _
    · exact ht _ _ _ (mem_rep ht i hx n (t + 1) tl (by omega) (by omega))
lemma mem_repD (ht : ∀ t tl x, x ∈ tl → x ∈ f t tl) {x : α} (t : ℕ) (tl : List α) (i : ℕ)
    (hx : ∀ tl, x ∈ f (t + i) tl) : ∀ n, i < n → x ∈ repD f t n tl
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rcases Nat.lt_or_ge i n with h' | h'
    · exact ht _ _ _ (mem_repD ht t tl i hx n h')
    · obtain rfl : i = n := by omega
      exact hx _

lemma length_rep (c : ℕ) (hc : ∀ t tl, (f t tl).length = c + tl.length) :
    ∀ n t tl, (rep f t n tl).length = n * c + tl.length
  | 0, _, _ => by simp [rep]
  | n + 1, t, tl => by simp only [rep, hc, length_rep c hc n (t + 1) tl]; ring
lemma length_repD (c : ℕ) (hc : ∀ t tl, (f t tl).length = c + tl.length) (t : ℕ) (tl : List α) :
    ∀ n, (repD f t n tl).length = n * c + tl.length
  | 0 => by simp [repD]
  | n + 1 => by simp only [repD, hc, length_repD c hc t tl n]; ring

end Rep

lemma scN_rep (f : ℕ → List (ℕ × Bool) → List (ℕ × Bool)) (c : ℕ) (hc : ∀ t tl, c + scN tl ≤ scN (f t tl)) :
    ∀ n t tl, n * c + scN tl ≤ scN (rep f t n tl)
  | 0, _, _ => by simp [rep]
  | n + 1, t, tl => by
    have := hc t (rep f (t + 1) n tl); have := scN_rep f c hc n (t + 1) tl
    simp only [rep]; nlinarith
lemma scN_repD (f : ℕ → List (ℕ × Bool) → List (ℕ × Bool)) (c : ℕ) (hc : ∀ t tl, c + scN tl ≤ scN (f t tl))
    (t : ℕ) (tl : List (ℕ × Bool)) : ∀ n, n * c + scN tl ≤ scN (repD f t n tl)
  | 0 => by simp [repD]
  | n + 1 => by
    have := hc (t + n) (repD f t n tl); have := scN_repD f c hc t tl n
    simp only [repD]; nlinarith

/-! ## Inner steps ±L -/

section Steps
variable {m : ℕ} [NeZero m] {k : ℤ} {L : ℕ}

lemma sIp (hL : (L : ZMod m) = k ∨ (L : ZMod m) = -k) {a b : ℕ} (h : (b : ZMod m) = a + L) :
    stepB m k (emb 1 (a, true)) (emb 1 (b, true)) = true := by
  rcases hL with hL | hL
  · exact eII (by rw [h, hL]; ring)
  · exact eIIn (by rw [h, hL]; ring)
lemma sIm (hL : (L : ZMod m) = k ∨ (L : ZMod m) = -k) {a b : ℕ} (h : (a : ZMod m) = b + L) :
    stepB m k (emb 1 (a, true)) (emb 1 (b, true)) = true := by
  rcases hL with hL | hL
  · exact eIIn (by rw [h, hL]; ring)
  · exact eII (by rw [h, hL]; ring)

end Steps

/-! ## Two-column units and even bands -/

section Bands

/-- two ascending columns entered at the upper cell: y + D, y, then y + 1, y + 1 + D -/
def zzU (D y0 t : ℕ) : List (ℕ × Bool) :=
  [(y0 + 2*t + D, false), (y0 + 2*t + D, true), (y0 + 2*t, true), (y0 + 2*t, false),
   (y0 + 2*t + 1, false), (y0 + 2*t + 1, true), (y0 + 2*t + 1 + D, true), (y0 + 2*t + 1 + D, false)]

/-- ascending band of 2n columns y0, …, y0 + 2n − 1 against + D, entered at (y0 + D, O),
left at (y0 + 2n − 1 + D, O) -/
def zup (D y0 n : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) := blk (zzU D y0) 0 n tl
/-- ascending band of 2n columns entered at (y0, O), left at (y0 + 2n − 1, O) -/
def zevA (D y0 n : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) := blk (zz D y0) 0 n tl
/-- descending band of 2n columns entered at (y0 + 2n − 1, O), left at (y0, O) -/
def zerD (D y0 n : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) := blkD (zzr D y0) 0 n tl

lemma mem_blk2 (f : ℕ → List (ℕ × Bool)) (D y0 : ℕ)
    (hf : ∀ t s, (y0 + 2*t, s) ∈ f t ∧ (y0 + 2*t + 1, s) ∈ f t ∧ (y0 + 2*t + D, s) ∈ f t ∧
      (y0 + 2*t + 1 + D, s) ∈ f t)
    (n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y < y0 + 2 * n) :
    (y, s) ∈ blk f 0 n tl ∧ (y + D, s) ∈ blk f 0 n tl := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - y0)
  · have h : t < n := by omega
    obtain rfl : y = y0 + 2 * t := by omega
    exact ⟨mem_blk _ n 0 _ t h (by rw [zero_add]; exact (hf t s).1),
      mem_blk _ n 0 _ t h (by rw [zero_add]; exact (hf t s).2.2.1)⟩
  · have h : t < n := by omega
    obtain rfl : y = y0 + 2 * t + 1 := by omega
    exact ⟨mem_blk _ n 0 _ t h (by rw [zero_add]; exact (hf t s).2.1),
      mem_blk _ n 0 _ t h (by rw [zero_add]; exact (hf t s).2.2.2)⟩

lemma mem_blkD2 (f : ℕ → List (ℕ × Bool)) (D y0 : ℕ)
    (hf : ∀ t s, (y0 + 2*t, s) ∈ f t ∧ (y0 + 2*t + 1, s) ∈ f t ∧ (y0 + 2*t + D, s) ∈ f t ∧
      (y0 + 2*t + 1 + D, s) ∈ f t)
    (n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y < y0 + 2 * n) :
    (y, s) ∈ blkD f 0 n tl ∧ (y + D, s) ∈ blkD f 0 n tl := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - y0)
  · have h : t < n := by omega
    obtain rfl : y = y0 + 2 * t := by omega
    exact ⟨mem_blkD _ 0 tl t (by rw [zero_add]; exact (hf t s).1) n h,
      mem_blkD _ 0 tl t (by rw [zero_add]; exact (hf t s).2.2.1) n h⟩
  · have h : t < n := by omega
    obtain rfl : y = y0 + 2 * t + 1 := by omega
    exact ⟨mem_blkD _ 0 tl t (by rw [zero_add]; exact (hf t s).2.1) n h,
      mem_blkD _ 0 tl t (by rw [zero_add]; exact (hf t s).2.2.2) n h⟩

lemma zup_mem (D y0 n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y < y0 + 2 * n) :
    (y, s) ∈ zup D y0 n tl ∧ (y + D, s) ∈ zup D y0 n tl :=
  mem_blk2 _ D y0 (fun t s => by cases s <;> simp [zzU]) n tl y s h1 h2
lemma zevA_mem (D y0 n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y < y0 + 2 * n) :
    (y, s) ∈ zevA D y0 n tl ∧ (y + D, s) ∈ zevA D y0 n tl :=
  mem_blk2 _ D y0 (fun t s => by cases s <;> simp [zz]) n tl y s h1 h2
lemma zerD_mem (D y0 n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y < y0 + 2 * n) :
    (y, s) ∈ zerD D y0 n tl ∧ (y + D, s) ∈ zerD D y0 n tl :=
  mem_blkD2 _ D y0 (fun t s => by cases s <;> simp [zzr]) n tl y s h1 h2
lemma zup_mem_tl (D y0 n : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ zup D y0 n tl :=
  mem_blk_tl _ _ _ _ h
lemma zevA_mem_tl (D y0 n : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ zevA D y0 n tl :=
  mem_blk_tl _ _ _ _ h
lemma zerD_mem_tl (D y0 n : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ zerD D y0 n tl :=
  mem_blkD_tl _ _ _ h _

lemma zup_length (D y0 n : ℕ) (tl : List (ℕ × Bool)) : (zup D y0 n tl).length = 8 * n + tl.length := by
  rw [zup, length_blk (zzU D y0) 8 (fun t => by simp [zzU])]; ring
lemma zevA_length (D y0 n : ℕ) (tl : List (ℕ × Bool)) : (zevA D y0 n tl).length = 8 * n + tl.length := by
  rw [zevA, length_blk (zz D y0) 8 (fun t => by simp [zz])]; ring
lemma zerD_length (D y0 n : ℕ) (tl : List (ℕ × Bool)) : (zerD D y0 n tl).length = 8 * n + tl.length := by
  rw [zerD, length_blkD (zzr D y0) 8 (fun t => by simp [zzr])]; ring

lemma zup_scN (D y0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + scN tl ≤ scN (zup D y0 n tl) := by
  have := scN_blk (zzU D y0) 4 (fun t => by simp [zzU, scN]) n 0 tl
  unfold zup; omega
lemma zevA_scN (D y0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + scN tl ≤ scN (zevA D y0 n tl) := by
  have := scN_blk (zz D y0) 4 (fun t => by simp [zz, scN]) n 0 tl
  unfold zevA; omega
lemma zerD_scN (D y0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + scN tl ≤ scN (zerD D y0 n tl) := by
  have := scN_blkD (zzr D y0) 4 (fun t => by simp [zzr, scN]) 0 tl n
  unfold zerD; omega

lemma zup_head (D y0 n : ℕ) (tl : List (ℕ × Bool)) : ∃ r, zup D y0 (n + 1) tl = (y0 + 2 * 0 + D, false) :: r :=
  ⟨_, rfl⟩
lemma zevA_head (D y0 n : ℕ) (tl : List (ℕ × Bool)) : ∃ r, zevA D y0 (n + 1) tl = (y0 + 2 * 0, false) :: r :=
  ⟨_, rfl⟩
lemma zerD_head (D y0 n : ℕ) (tl : List (ℕ × Bool)) :
    ∃ r, zerD D y0 (n + 1) tl = (y0 + 2 * (0 + n) + 1, false) :: r :=
  blkD_head (zzr D y0) (fun t => (y0 + 2*t + 1, false)) (fun _ => ⟨_, rfl⟩) 0 n tl
lemma zevD_head (D y0 n : ℕ) (tl : List (ℕ × Bool)) :
    ∃ r, zevD D y0 (n + 1) tl = (y0 + 2 * (0 + n) + 1 + D, false) :: r :=
  blkD_head (zzu D y0) (fun t => (y0 + 2*t + 1 + D, false)) (fun _ => ⟨_, rfl⟩) 0 n tl

variable {m : ℕ} [NeZero m] {k : ℤ}

lemma zup_chain (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0 + 2*n + 1 + D, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zup D y0 (n + 1) tl) := by
  have hu : ∀ t (tl' : List (ℕ × Bool)), List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ((y0 + 2*t + 1 + D, false) :: tl') →
      List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zzU D y0 t ++ tl') := fun t tl' h => by
    simp only [zzU, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sIm hD (by push_cast; ring), eIO _, eOO (by push_cast; ring), eOI _,
      sIp hD (by push_cast; ring), eIO _, h⟩
  unfold zup
  refine chain_blk _ (zzU D y0) (fun t => (y0 + 2*t + D, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) n 0 tl
    (hu _ _ (by rwa [zero_add]))
  exact hu _ _ (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
                   exact eOO (by push_cast; ring))

lemma zevA_chain (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0 + 2*n + 1, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zevA D y0 (n + 1) tl) := by
  have hu : ∀ t (tl' : List (ℕ × Bool)), List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ((y0 + 2*t + 1, false) :: tl') →
      List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zz D y0 t ++ tl') := fun t tl' h => by
    simp only [zz, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sIp hD (by push_cast; ring), eIO _, eOO (by push_cast; ring), eOI _,
      sIm hD (by push_cast; ring), eIO _, h⟩
  unfold zevA
  refine chain_blk _ (zz D y0) (fun t => (y0 + 2*t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) n 0 tl
    (hu _ _ (by rwa [zero_add]))
  exact hu _ _ (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
                   exact eOO (by push_cast; ring))

lemma zerD_chain (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zerD D y0 (n + 1) tl) := by
  have hu : ∀ t (tl' : List (ℕ × Bool)), List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ((y0 + 2*t, false) :: tl') →
      List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zzr D y0 t ++ tl') := fun t tl' h => by
    simp only [zzr, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sIp hD (by push_cast; ring), eIO _, eOOn (by push_cast; ring), eOI _,
      sIm hD (by push_cast; ring), eIO _, h⟩
  unfold zerD
  refine chain_blkD _ (zzr D y0) (fun t => (y0 + 2*t + 1, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 tl
    (hu 0 tl (by simpa using htl)) n
  exact hu _ _ (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
                   exact eOOn (by push_cast; ring))

end Bands

/-! ## Band 0: double columns through the inner R cells -/

section Cols

/-- ascending double column: P + x → M + x → u + x, then u + x + 1 → M + x + 1 → P + x + 1 (x = x0 + 2t) -/
def colC (P M u x0 t : ℕ) : List (ℕ × Bool) :=
  [(P + x0 + 2*t, false), (P + x0 + 2*t, true), (M + x0 + 2*t, true), (u + x0 + 2*t, true),
   (u + x0 + 2*t, false), (u + x0 + 2*t + 1, false), (u + x0 + 2*t + 1, true), (M + x0 + 2*t + 1, true),
   (P + x0 + 2*t + 1, true), (P + x0 + 2*t + 1, false)]

/-- descending double column: P + x + 1 → M + x + 1 → u + x + 1, then u + x → M + x → P + x (x = x0 + 2t) -/
def colE (P M u x0 t : ℕ) : List (ℕ × Bool) :=
  [(P + x0 + 2*t + 1, false), (P + x0 + 2*t + 1, true), (M + x0 + 2*t + 1, true), (u + x0 + 2*t + 1, true),
   (u + x0 + 2*t + 1, false), (u + x0 + 2*t, false), (u + x0 + 2*t, true), (M + x0 + 2*t, true),
   (P + x0 + 2*t, true), (P + x0 + 2*t, false)]

lemma colC_mem (P M u x0 n : ℕ) (tl : List (ℕ × Bool)) (x : ℕ) (hx : x < 2 * n) (c : Bool) :
    (P + x0 + x, c) ∈ blk (colC P M u x0) 0 n tl ∧ (u + x0 + x, c) ∈ blk (colC P M u x0) 0 n tl ∧
      (M + x0 + x, true) ∈ blk (colC P M u x0) 0 n tl := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' x
  · subst ht
    have h : t < n := by omega
    exact ⟨mem_blk _ n 0 _ t h (by cases c <;> simp [colC]), mem_blk _ n 0 _ t h (by cases c <;> simp [colC]),
      mem_blk _ n 0 _ t h (by simp [colC])⟩
  · subst ht
    have h : t < n := by omega
    exact ⟨mem_blk _ n 0 _ t h (by cases c <;> simp [colC, add_assoc]),
      mem_blk _ n 0 _ t h (by cases c <;> simp [colC, add_assoc]), mem_blk _ n 0 _ t h (by simp [colC, add_assoc])⟩

lemma colE_mem (P M u x0 n : ℕ) (tl : List (ℕ × Bool)) (x : ℕ) (hx : x < 2 * n) (c : Bool) :
    (P + x0 + x, c) ∈ blkD (colE P M u x0) 0 n tl ∧ (u + x0 + x, c) ∈ blkD (colE P M u x0) 0 n tl ∧
      (M + x0 + x, true) ∈ blkD (colE P M u x0) 0 n tl := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' x
  · subst ht
    have h : t < n := by omega
    exact ⟨mem_blkD _ 0 tl t (by cases c <;> simp [colE]) n h, mem_blkD _ 0 tl t (by cases c <;> simp [colE]) n h,
      mem_blkD _ 0 tl t (by simp [colE]) n h⟩
  · subst ht
    have h : t < n := by omega
    exact ⟨mem_blkD _ 0 tl t (by cases c <;> simp [colE, add_assoc]) n h,
      mem_blkD _ 0 tl t (by cases c <;> simp [colE, add_assoc]) n h,
      mem_blkD _ 0 tl t (by simp [colE, add_assoc]) n h⟩

lemma colC_length (P M u x0 n : ℕ) (tl : List (ℕ × Bool)) :
    (blk (colC P M u x0) 0 n tl).length = 10 * n + tl.length := by
  rw [length_blk (colC P M u x0) 10 (fun t => by simp [colC])]; ring
lemma colE_length (P M u x0 n : ℕ) (tl : List (ℕ × Bool)) :
    (blkD (colE P M u x0) 0 n tl).length = 10 * n + tl.length := by
  rw [length_blkD (colE P M u x0) 10 (fun t => by simp [colE])]; ring
lemma colC_scN (P M u x0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + scN tl ≤ scN (blk (colC P M u x0) 0 n tl) := by
  have := scN_blk (colC P M u x0) 4 (fun t => by simp [colC, scN]) n 0 tl; omega
lemma colE_scN (P M u x0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + scN tl ≤ scN (blkD (colE P M u x0) 0 n tl) := by
  have := scN_blkD (colE P M u x0) 4 (fun t => by simp [colE, scN]) 0 tl n; omega

variable {m : ℕ} [NeZero m] {k : ℤ}

lemma colC_chain (P M u x0 L n : ℕ) (tl : List (ℕ × Bool)) (hL : (L : ZMod m) = k ∨ (L : ZMod m) = -k)
    (hPM : (M : ZMod m) = P + L) (hMu : (u : ZMod m) = M + L)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((P + x0 + 2*n + 1, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (blk (colC P M u x0) 0 (n + 1) tl) := by
  have hu : ∀ t (tl' : List (ℕ × Bool)), List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ((P + x0 + 2*t + 1, false) :: tl') →
      List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (colC P M u x0 t ++ tl') := fun t tl' h => by
    simp only [colC, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sIp hL (by push_cast; rw [hPM]; ring), sIp hL (by push_cast; rw [hMu]; ring), eIO _,
      eOO (by push_cast; ring), eOI _, sIm hL (by push_cast; rw [hMu]; ring),
      sIm hL (by push_cast; rw [hPM]; ring), eIO _, h⟩
  refine chain_blk _ (colC P M u x0) (fun t => (P + x0 + 2*t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) n 0 tl
    (hu _ _ (by rwa [zero_add]))
  exact hu _ _ (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
                   exact eOO (by push_cast; ring))

lemma colE_chain (P M u x0 L n : ℕ) (tl : List (ℕ × Bool)) (hL : (L : ZMod m) = k ∨ (L : ZMod m) = -k)
    (hPM : (M : ZMod m) = P + L) (hMu : (u : ZMod m) = M + L)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((P + x0, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (blkD (colE P M u x0) 0 (n + 1) tl) := by
  have hu : ∀ t (tl' : List (ℕ × Bool)), List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ((P + x0 + 2*t, false) :: tl') →
      List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (colE P M u x0 t ++ tl') := fun t tl' h => by
    simp only [colE, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sIp hL (by push_cast; rw [hPM]; ring), sIp hL (by push_cast; rw [hMu]; ring), eIO _,
      eOOn (by push_cast; ring), eOI _, sIm hL (by push_cast; rw [hMu]; ring),
      sIm hL (by push_cast; rw [hPM]; ring), eIO _, h⟩
  refine chain_blkD _ (colE P M u x0) (fun t => (P + x0 + 2*t + 1, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 tl
    (hu 0 tl (by simpa using htl)) n
  exact hu _ _ (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
                   exact eOOn (by push_cast; ring))

lemma colC_head (P M u x0 n : ℕ) (tl : List (ℕ × Bool)) :
    ∃ r, blk (colC P M u x0) 0 (n + 1) tl = (P + x0 + 2 * 0, false) :: r := ⟨_, rfl⟩
lemma colE_head (P M u x0 n : ℕ) (tl : List (ℕ × Bool)) :
    ∃ r, blkD (colE P M u x0) 0 (n + 1) tl = (P + x0 + 2 * (0 + n) + 1, false) :: r :=
  blkD_head (colE P M u x0) (fun t => (P + x0 + 2*t + 1, false)) (fun _ => ⟨_, rfl⟩) 0 n tl

end Cols

/-! ## The 4-chain blocks -/

section Blocks

/-- C-type block on [B, B + 4L), L = 2G + 4: a jump B → B + 3L, a descending band (chains 3, 4), a descending
band (chains 1, 2) and a jump B + L − 1 → B + 4L − 1 -/
def GCt (L G B : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  [(B, false), (B, true), (B + L, true), (B + 2*L, true), (B + 3*L, true), (B + 3*L, false),
    (B + 2*L + 2*G + 3, false)] ++
  zerD L (B + 2*L + 1) (G + 1) ([(B + 2*L, false), (B + L + 2*G + 3, false)] ++
    zevD L (B + 1) (G + 1) ([(B + L, false), (B + 2*G + 3, false), (B + 2*G + 3, true), (B + L + 2*G + 3, true),
      (B + 2*L + 2*G + 3, true), (B + 3*L + 2*G + 3, true), (B + 3*L + 2*G + 3, false)] ++ tl))

/-- D-type block on [g, g + 4L), L = 2G + 4: a jump g + 4L − 1 → g + L − 1, an ascending band (chains 1, 2), an
ascending band (chains 3, 4) and a jump g + 3L → g -/
def GDt (L G g : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  [(g + 3*L + 2*G + 3, false), (g + 3*L + 2*G + 3, true), (g + 2*L + 2*G + 3, true), (g + L + 2*G + 3, true),
    (g + 2*G + 3, true), (g + 2*G + 3, false), (g + L, false)] ++
  zup L (g + 1) (G + 1) ([(g + L + 2*G + 3, false), (g + 2*L, false)] ++
    zevA L (g + 2*L + 1) (G + 1) ([(g + 2*L + 2*G + 3, false), (g + 3*L, false), (g + 3*L, true),
      (g + 2*L, true), (g + L, true), (g, true), (g, false)] ++ tl))

lemma GCt_mem_tl (L G B : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ GCt L G B tl :=
  List.mem_append_right _ (zerD_mem_tl _ _ _ _ (List.mem_append_right _ (zevD_mem_tl _ _ _ _
    (List.mem_append_right _ h))))
lemma GDt_mem_tl (L G g : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ GDt L G g tl :=
  List.mem_append_right _ (zup_mem_tl _ _ _ _ (List.mem_append_right _ (zevA_mem_tl _ _ _ _
    (List.mem_append_right _ h))))

lemma GCt_mem (L G B : ℕ) (hL : L = 2 * G + 4) (tl : List (ℕ × Bool)) (y : ℕ) (c : Bool) (h1 : B ≤ y)
    (h2 : y < B + 4 * L) : (y, c) ∈ GCt L G B tl := by
  have m1 : ∀ {x}, x ∈ [(B, false), (B, true), (B + L, true), (B + 2*L, true), (B + 3*L, true),
      (B + 3*L, false), (B + 2*L + 2*G + 3, false)] → x ∈ GCt L G B tl := fun h => List.mem_append_left _ h
  have mZ : ∀ {x}, x ∈ zerD L (B + 2*L + 1) (G + 1) ([(B + 2*L, false), (B + L + 2*G + 3, false)] ++
      zevD L (B + 1) (G + 1) ([(B + L, false), (B + 2*G + 3, false), (B + 2*G + 3, true), (B + L + 2*G + 3, true),
      (B + 2*L + 2*G + 3, true), (B + 3*L + 2*G + 3, true), (B + 3*L + 2*G + 3, false)] ++ tl)) →
      x ∈ GCt L G B tl := fun h => List.mem_append_right _ h
  have m2 : ∀ {x}, x ∈ [(B + 2*L, false), (B + L + 2*G + 3, false)] → x ∈ GCt L G B tl :=
    fun h => mZ (zerD_mem_tl _ _ _ _ (List.mem_append_left _ h))
  have mV : ∀ {x}, x ∈ zevD L (B + 1) (G + 1) ([(B + L, false), (B + 2*G + 3, false), (B + 2*G + 3, true),
      (B + L + 2*G + 3, true), (B + 2*L + 2*G + 3, true), (B + 3*L + 2*G + 3, true),
      (B + 3*L + 2*G + 3, false)] ++ tl) → x ∈ GCt L G B tl :=
    fun h => mZ (zerD_mem_tl _ _ _ _ (List.mem_append_right _ h))
  have m3 : ∀ {x}, x ∈ [(B + L, false), (B + 2*G + 3, false), (B + 2*G + 3, true), (B + L + 2*G + 3, true),
      (B + 2*L + 2*G + 3, true), (B + 3*L + 2*G + 3, true), (B + 3*L + 2*G + 3, false)] → x ∈ GCt L G B tl :=
    fun h => mV (zevD_mem_tl _ _ _ _ (List.mem_append_left _ h))
  rcases Nat.lt_or_ge y (B + 1) with h | h
  · obtain rfl : y = B := by omega
    exact m1 (by cases c <;> simp)
  rcases Nat.lt_or_ge y (B + 2*G + 3) with h' | h'
  · exact mV (zevD_mem L (B + 1) (G + 1) _ y c h (by omega)).1
  rcases Nat.lt_or_ge y (B + L) with h3 | h3
  · obtain rfl : y = B + 2*G + 3 := by omega
    exact m3 (by cases c <;> simp)
  rcases Nat.lt_or_ge y (B + L + 1) with h4 | h4
  · obtain rfl : y = B + L := by omega
    cases c
    · exact m3 (by simp)
    · exact m1 (by simp)
  rcases Nat.lt_or_ge y (B + L + 2*G + 3) with h5 | h5
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + L := ⟨y - L, by omega⟩
    exact mV (zevD_mem L (B + 1) (G + 1) _ y' c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (B + 2*L) with h6 | h6
  · obtain rfl : y = B + L + 2*G + 3 := by omega
    cases c
    · exact m2 (by simp)
    · exact m3 (by simp)
  rcases Nat.lt_or_ge y (B + 2*L + 1) with h7 | h7
  · obtain rfl : y = B + 2*L := by omega
    cases c
    · exact m2 (by simp)
    · exact m1 (by simp)
  rcases Nat.lt_or_ge y (B + 2*L + 2*G + 3) with h8 | h8
  · exact mZ (zerD_mem L (B + 2*L + 1) (G + 1) _ y c h7 (by omega)).1
  rcases Nat.lt_or_ge y (B + 3*L) with h9 | h9
  · obtain rfl : y = B + 2*L + 2*G + 3 := by omega
    cases c
    · exact m1 (by simp)
    · exact m3 (by simp)
  rcases Nat.lt_or_ge y (B + 3*L + 1) with h10 | h10
  · obtain rfl : y = B + 3*L := by omega
    exact m1 (by cases c <;> simp)
  rcases Nat.lt_or_ge y (B + 3*L + 2*G + 3) with h11 | h11
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + L := ⟨y - L, by omega⟩
    exact mZ (zerD_mem L (B + 2*L + 1) (G + 1) _ y' c (by omega) (by omega)).2
  obtain rfl : y = B + 3*L + 2*G + 3 := by omega
  exact m3 (by cases c <;> simp)

lemma GDt_mem (L G g : ℕ) (hL : L = 2 * G + 4) (tl : List (ℕ × Bool)) (y : ℕ) (c : Bool) (h1 : g ≤ y)
    (h2 : y < g + 4 * L) : (y, c) ∈ GDt L G g tl := by
  have m1 : ∀ {x}, x ∈ [(g + 3*L + 2*G + 3, false), (g + 3*L + 2*G + 3, true), (g + 2*L + 2*G + 3, true),
      (g + L + 2*G + 3, true), (g + 2*G + 3, true), (g + 2*G + 3, false), (g + L, false)] → x ∈ GDt L G g tl :=
    fun h => List.mem_append_left _ h
  have mZ : ∀ {x}, x ∈ zup L (g + 1) (G + 1) ([(g + L + 2*G + 3, false), (g + 2*L, false)] ++
      zevA L (g + 2*L + 1) (G + 1) ([(g + 2*L + 2*G + 3, false), (g + 3*L, false), (g + 3*L, true),
      (g + 2*L, true), (g + L, true), (g, true), (g, false)] ++ tl)) → x ∈ GDt L G g tl :=
    fun h => List.mem_append_right _ h
  have m2 : ∀ {x}, x ∈ [(g + L + 2*G + 3, false), (g + 2*L, false)] → x ∈ GDt L G g tl :=
    fun h => mZ (zup_mem_tl _ _ _ _ (List.mem_append_left _ h))
  have mV : ∀ {x}, x ∈ zevA L (g + 2*L + 1) (G + 1) ([(g + 2*L + 2*G + 3, false), (g + 3*L, false),
      (g + 3*L, true), (g + 2*L, true), (g + L, true), (g, true), (g, false)] ++ tl) → x ∈ GDt L G g tl :=
    fun h => mZ (zup_mem_tl _ _ _ _ (List.mem_append_right _ h))
  have m3 : ∀ {x}, x ∈ [(g + 2*L + 2*G + 3, false), (g + 3*L, false), (g + 3*L, true), (g + 2*L, true),
      (g + L, true), (g, true), (g, false)] → x ∈ GDt L G g tl :=
    fun h => mV (zevA_mem_tl _ _ _ _ (List.mem_append_left _ h))
  rcases Nat.lt_or_ge y (g + 1) with h | h
  · obtain rfl : y = g := by omega
    exact m3 (by cases c <;> simp)
  rcases Nat.lt_or_ge y (g + 2*G + 3) with h' | h'
  · exact mZ (zup_mem L (g + 1) (G + 1) _ y c h (by omega)).1
  rcases Nat.lt_or_ge y (g + L) with h3 | h3
  · obtain rfl : y = g + 2*G + 3 := by omega
    exact m1 (by cases c <;> simp)
  rcases Nat.lt_or_ge y (g + L + 1) with h4 | h4
  · obtain rfl : y = g + L := by omega
    cases c
    · exact m1 (by simp)
    · exact m3 (by simp)
  rcases Nat.lt_or_ge y (g + L + 2*G + 3) with h5 | h5
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + L := ⟨y - L, by omega⟩
    exact mZ (zup_mem L (g + 1) (G + 1) _ y' c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (g + 2*L) with h6 | h6
  · obtain rfl : y = g + L + 2*G + 3 := by omega
    cases c
    · exact m2 (by simp)
    · exact m1 (by simp)
  rcases Nat.lt_or_ge y (g + 2*L + 1) with h7 | h7
  · obtain rfl : y = g + 2*L := by omega
    cases c
    · exact m2 (by simp)
    · exact m3 (by simp)
  rcases Nat.lt_or_ge y (g + 2*L + 2*G + 3) with h8 | h8
  · exact mV (zevA_mem L (g + 2*L + 1) (G + 1) _ y c h7 (by omega)).1
  rcases Nat.lt_or_ge y (g + 3*L) with h9 | h9
  · obtain rfl : y = g + 2*L + 2*G + 3 := by omega
    cases c
    · exact m3 (by simp)
    · exact m1 (by simp)
  rcases Nat.lt_or_ge y (g + 3*L + 1) with h10 | h10
  · obtain rfl : y = g + 3*L := by omega
    exact m3 (by cases c <;> simp)
  rcases Nat.lt_or_ge y (g + 3*L + 2*G + 3) with h11 | h11
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + L := ⟨y - L, by omega⟩
    exact mV (zevA_mem L (g + 2*L + 1) (G + 1) _ y' c (by omega) (by omega)).2
  obtain rfl : y = g + 3*L + 2*G + 3 := by omega
  exact m1 (by cases c <;> simp)

lemma GCt_length (L G B : ℕ) (tl : List (ℕ × Bool)) : (GCt L G B tl).length = 16 * G + 32 + tl.length := by
  simp only [GCt, List.length_append, zerD_length, zevD_length, List.length_cons, List.length_nil]; ring
lemma GDt_length (L G g : ℕ) (tl : List (ℕ × Bool)) : (GDt L G g tl).length = 16 * G + 32 + tl.length := by
  simp only [GDt, List.length_append, zup_length, zevA_length, List.length_cons, List.length_nil]; ring

lemma GCt_scN (L G B : ℕ) (tl : List (ℕ × Bool)) : 8 * G + 12 + scN tl ≤ scN (GCt L G B tl) := by
  unfold GCt
  refine le_trans ?_ (scN_append _ _)
  refine le_trans ?_ (Nat.add_le_add_left (zerD_scN _ _ _ _) _)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left (scN_append _ _) _) _)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (zevD_scN _ _ _ _) _) _) _)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (scN_append _ _) _) _) _) _)
  simp [scN]; omega
lemma GDt_scN (L G g : ℕ) (tl : List (ℕ × Bool)) : 8 * G + 12 + scN tl ≤ scN (GDt L G g tl) := by
  unfold GDt
  refine le_trans ?_ (scN_append _ _)
  refine le_trans ?_ (Nat.add_le_add_left (zup_scN _ _ _ _) _)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left (scN_append _ _) _) _)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (zevA_scN _ _ _ _) _) _) _)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (scN_append _ _) _) _) _) _)
  simp [scN]; omega

lemma GCt_head (L G B : ℕ) (tl : List (ℕ × Bool)) : ∃ r, GCt L G B tl = (B, false) :: r := ⟨_, rfl⟩
lemma GDt_head (L G g : ℕ) (tl : List (ℕ × Bool)) : ∃ r, GDt L G g tl = (g + 3*L + 2*G + 3, false) :: r :=
  ⟨_, rfl⟩

variable {m : ℕ} [NeZero m] {k : ℤ}

lemma GCt_chain (L G B : ℕ) (hL : L = 2 * G + 4) (hk : (L : ZMod m) = k ∨ (L : ZMod m) = -k)
    (tl : List (ℕ × Bool))
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((B + 3*L + 2*G + 3, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (GCt L G B tl) := by
  subst hL
  unfold GCt
  obtain ⟨r1, hr1⟩ := zerD_head (2 * G + 4) (B + 2 * (2 * G + 4) + 1) G ([(B + 2 * (2 * G + 4), false),
    (B + (2 * G + 4) + 2 * G + 3, false)] ++ zevD (2 * G + 4) (B + 1) (G + 1) ([(B + (2 * G + 4), false),
    (B + 2 * G + 3, false), (B + 2 * G + 3, true), (B + (2 * G + 4) + 2 * G + 3, true),
    (B + 2 * (2 * G + 4) + 2 * G + 3, true), (B + 3 * (2 * G + 4) + 2 * G + 3, true),
    (B + 3 * (2 * G + 4) + 2 * G + 3, false)] ++ tl))
  rw [hr1]
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨eOI _, sIp hk (by push_cast; ring), sIp hk (by push_cast; ring), sIp hk (by push_cast; ring), eIO _,
    eOOn (by push_cast; ring), eOOn (by push_cast; ring), ?_⟩
  rw [← hr1]
  refine zerD_chain _ _ _ _ hk ?_
  obtain ⟨r2, hr2⟩ := zevD_head (2 * G + 4) (B + 1) G ([(B + (2 * G + 4), false),
    (B + 2 * G + 3, false), (B + 2 * G + 3, true), (B + (2 * G + 4) + 2 * G + 3, true),
    (B + 2 * (2 * G + 4) + 2 * G + 3, true), (B + 3 * (2 * G + 4) + 2 * G + 3, true),
    (B + 3 * (2 * G + 4) + 2 * G + 3, false)] ++ tl)
  rw [hr2]
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨eOOn (by push_cast; ring), eOOn (by push_cast; ring), eOOn (by push_cast; ring), ?_⟩
  rw [← hr2]
  refine zevD_chain _ _ _ _ hk ?_
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
  exact ⟨eOOn (by push_cast; ring), eOOn (by push_cast; ring), eOI _, sIp hk (by push_cast; ring),
    sIp hk (by push_cast; ring), sIp hk (by push_cast; ring), eIO _, htl⟩

lemma GDt_chain (L G g : ℕ) (hL : L = 2 * G + 4) (hk : (L : ZMod m) = k ∨ (L : ZMod m) = -k)
    (tl : List (ℕ × Bool))
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((g, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (GDt L G g tl) := by
  subst hL
  unfold GDt
  obtain ⟨r1, hr1⟩ := zup_head (2 * G + 4) (g + 1) G ([(g + (2 * G + 4) + 2 * G + 3, false),
    (g + 2 * (2 * G + 4), false)] ++ zevA (2 * G + 4) (g + 2 * (2 * G + 4) + 1) (G + 1)
    ([(g + 2 * (2 * G + 4) + 2 * G + 3, false), (g + 3 * (2 * G + 4), false), (g + 3 * (2 * G + 4), true),
      (g + 2 * (2 * G + 4), true), (g + (2 * G + 4), true), (g, true), (g, false)] ++ tl))
  rw [hr1]
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨eOI _, sIm hk (by push_cast; ring), sIm hk (by push_cast; ring), sIm hk (by push_cast; ring), eIO _,
    eOO (by push_cast; ring), eOO (by push_cast; ring), ?_⟩
  rw [← hr1]
  refine zup_chain _ _ _ _ hk ?_
  obtain ⟨r2, hr2⟩ := zevA_head (2 * G + 4) (g + 2 * (2 * G + 4) + 1) G
    ([(g + 2 * (2 * G + 4) + 2 * G + 3, false), (g + 3 * (2 * G + 4), false), (g + 3 * (2 * G + 4), true),
      (g + 2 * (2 * G + 4), true), (g + (2 * G + 4), true), (g, true), (g, false)] ++ tl)
  rw [hr2]
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨eOO (by push_cast; ring), eOO (by push_cast; ring), eOO (by push_cast; ring), ?_⟩
  rw [← hr2]
  refine zevA_chain _ _ _ _ hk ?_
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
  exact ⟨eOO (by push_cast; ring), eOO (by push_cast; ring), eOI _, sIm hk (by push_cast; ring),
    sIm hk (by push_cast; ring), sIm hk (by push_cast; ring), eIO _, htl⟩

end Blocks

end FTGPU
