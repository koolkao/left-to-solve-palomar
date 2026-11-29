/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPFam

/-!
# Theorem 9.12 (A) in Lean for every even b ≥ 4 and every s (new in v1.15.0)

Class (A): b = 2n + 4 even, a = (2s + 1)b + 1 (so a ≡ b + 1 (mod 2b)), m = a² + b², k = Λ = b + (2s + 1)a.
Then bΛ = m − a, so bk ≡ −a (mod m), and Λ² + 1 = ((2s + 1)² + 1)·m, so k² ≡ −1.

The Hamiltonian path is the σ/τ path of `reviews/gp-uniform-fable-proof-AB.md` §2 (Theorem A), written in rim
coordinates: the vertex label of a cell is its rim position x ∈ [0, m) (vertex (x, side), q = 1), with
R = [m − a, m) the crossing set. With u = Λ − a, P = (b − 1)Λ, M = bΛ = m − a, B = m − Λ:

* A0, (a − 1)/2 double columns `colA0 t` (band 0: cells (i, 1) = u + 1 + 2t and top(i) = P + 1 + 2t, joined
  through the inner R cell M + 1 + 2t);
* A_r for r = 2, 4, …, b − 2, the zigzag bands `zig Λ ((2ρ + 1)Λ) ((Λ − 1)/2)` (chains r and r + 1, σ = +Λ);
* A′ (4 cells) and the outer R run M, …, m − 1 (the τ-bridge back to 0);
* A_S, the zigzag band `zig B 0 ((Λ − a − 2)/2)` (chain 1 against chain b, σ = −Λ), ending at q = m − a − 2.

Everything is symbolic in (n, s): no `decide`, no `native_decide`.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

section Gen
variable {α : Type}

lemma blk_append (f : ℕ → List α) (l : List α) :
    ∀ (n t : ℕ) (tl : List α), blk f t n tl ++ l = blk f t n (tl ++ l)
  | 0, _, _ => rfl
  | n + 1, t, tl => by simp [blk, blk_append f l n (t + 1) tl]

lemma chain_blk' (R : α → α → Prop) (f : ℕ → List α) (hd : ℕ → α) (hf : ∀ t, ∃ r, f t = hd t :: r)
    (hin : ∀ t, List.IsChain R (f t ++ [hd (t + 1)])) (n t : ℕ) (tl : List α) (hn : 0 < n)
    (h : ∀ t', t' + 1 = t + n → List.IsChain R (f t' ++ tl)) : List.IsChain R (blk f t n tl) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact chain_blk R f hd hf hin n' t tl (h _ (by omega))

lemma chain_app (R : α → α → Prop) (l1 : List α) (a : α) (l2 r : List α) (he : l2 = a :: r)
    (h1 : List.IsChain R (l1 ++ [a])) (h2 : List.IsChain R l2) : List.IsChain R (l1 ++ l2) := by
  subst he; exact chain_join R l1 a r h1 h2

end Gen

section Steps
variable {m : ℕ} {k : ℤ}

lemma eOOn {q : ZMod m} {a b : ℕ} (h : q * (a : ZMod m) = q * b + 1) :
    stepB m k (emb q (a, false)) (emb q (b, false)) = true := by simp [emb, stepB, h]
lemma eIIn {q : ZMod m} {a b : ℕ} (h : q * (a : ZMod m) = q * b + (k : ZMod m)) :
    stepB m k (emb q (a, true)) (emb q (b, true)) = true := by simp [emb, stepB, h]

end Steps

attribute [local irreducible] stepB emb

/-! ## Zigzag bands -/

section Zig

/-- two columns of a zigzag band: cells y, y + 1 (one chain) against y + D, y + 1 + D (σ-partners) -/
def zz (D y0 t : ℕ) : List (ℕ × Bool) :=
  [(y0 + 2*t, false), (y0 + 2*t, true), (y0 + 2*t + D, true), (y0 + 2*t + D, false),
   (y0 + 2*t + 1 + D, false), (y0 + 2*t + 1 + D, true), (y0 + 2*t + 1, true), (y0 + 2*t + 1, false)]

/-- a zigzag band of 2n + 1 columns (cells y0, …, y0 + 2n against y0 + D, …), followed by `tl` -/
def zig (D y0 n : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  blk (zz D y0) 0 n ([(y0 + 2*n, false), (y0 + 2*n, true), (y0 + 2*n + D, true), (y0 + 2*n + D, false)] ++ tl)

lemma zig_append (D y0 n : ℕ) (tl l : List (ℕ × Bool)) : zig D y0 n tl ++ l = zig D y0 n (tl ++ l) := by
  simp [zig, blk_append]

lemma zig_head (D y0 n : ℕ) (tl : List (ℕ × Bool)) : ∃ r, zig D y0 n tl = (y0, false) :: r := by
  cases n <;> exact ⟨_, rfl⟩

lemma zig_length (D y0 n : ℕ) (tl : List (ℕ × Bool)) : (zig D y0 n tl).length = 8 * n + 4 + tl.length := by
  rw [zig, length_blk (zz D y0) 8 (fun t => by simp [zz])]
  simp only [List.length_append, List.length_cons, List.length_nil]; ring

lemma zig_scN (D y0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + 2 + scN tl ≤ scN (zig D y0 n tl) := by
  have h1 := scN_blk (zz D y0) 4 (fun t => by simp [zz, scN]) n 0
    ([(y0 + 2*n, false), (y0 + 2*n, true), (y0 + 2*n + D, true), (y0 + 2*n + D, false)] ++ tl)
  have h2 := scN_append [(y0 + 2*n, false), (y0 + 2*n, true), (y0 + 2*n + D, true), (y0 + 2*n + D, false)] tl
  have h3 : scN [(y0 + 2*n, false), (y0 + 2*n, true), (y0 + 2*n + D, true), (y0 + 2*n + D, false)] = 2 := by
    simp [scN]
  unfold zig; omega

lemma zig_mem_tl (D y0 n : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ zig D y0 n tl :=
  mem_blk_tl _ _ _ _ (List.mem_append_right _ h)

lemma zig_mem (D y0 n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y ≤ y0 + 2 * n) :
    (y, s) ∈ zig D y0 n tl ∧ (y + D, s) ∈ zig D y0 n tl := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - y0)
  · rcases Nat.lt_or_ge t n with h | h
    · obtain rfl : y = y0 + 2 * (0 + t) := by omega
      exact ⟨mem_blk _ n 0 _ t h (by cases s <;> simp [zz]), mem_blk _ n 0 _ t h (by cases s <;> simp [zz])⟩
    · obtain rfl : y = y0 + 2 * n := by omega
      exact ⟨mem_blk_tl _ n 0 _ (by cases s <;> simp), mem_blk_tl _ n 0 _ (by cases s <;> simp)⟩
  · have h : t < n := by omega
    obtain rfl : y = y0 + 2 * (0 + t) + 1 := by omega
    exact ⟨mem_blk _ n 0 _ t h (by cases s <;> simp [zz]), mem_blk _ n 0 _ t h (by cases s <;> simp [zz])⟩

variable {m : ℕ} [NeZero m] {k : ℤ}

/-- the σ-step of a zigzag band is ±k -/
lemma zig_chain (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0 + 2*n + D, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zig D y0 n tl) := by
  have sI : ∀ y : ℕ, stepB m k (emb 1 (y, true)) (emb 1 (y + D, true)) = true := fun y => by
    rcases hD with h | h
    · exact eII (by push_cast; rw [h]; ring)
    · exact eIIn (by push_cast; rw [h]; ring)
  have sI' : ∀ y : ℕ, stepB m k (emb 1 (y + 1 + D, true)) (emb 1 (y + 1, true)) = true := fun y => by
    rcases hD with h | h
    · exact eIIn (by push_cast; rw [h]; ring)
    · exact eII (by push_cast; rw [h]; ring)
  have hsing : ∀ y : ℕ, List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ([(y, false), (y, true), (y + D, true), (y + D, false)] ++ tl) ↔
      List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y + D, false) :: tl) := fun y => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨fun h => h.2.2.2, fun h => ⟨eOI _, sI y, eIO _, h⟩⟩
  unfold zig
  cases n with
  | zero => exact (hsing y0).2 htl
  | succ n =>
    refine chain_blk _ (zz D y0) (fun t => (y0 + 2*t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) n 0 _ ?_
    · simp only [zz, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨eOI _, sI _, eIO _, eOO (by push_cast; ring), eOI _, sI' _, eIO _, eOO (by push_cast; ring)⟩
    · refine chain_app _ _ (y0 + 2*(n+1), false) _ _ rfl ?_ ((hsing _).2 htl)
      simp only [zz, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨eOI _, sI _, eIO _, eOO (by push_cast; ring), eOI _, sI' _, eIO _, eOO (by push_cast; ring)⟩

end Zig

/-! ## Class (A) -/

section ClassA
variable (n s : ℕ)

/-- b = 2n + 4 -/
def bA : ℕ := 2 * n + 4
/-- a = (2s + 1)b + 1 -/
def aA : ℕ := (2 * s + 1) * bA n + 1
/-- Λ = b + (2s + 1)a, the chain length and the inner step k -/
def LA : ℕ := bA n + (2 * s + 1) * aA n s
/-- m = a² + b² -/
def mA : ℕ := aA n s ^ 2 + bA n ^ 2
/-- P = (b − 1)Λ -/
def PA : ℕ := (2 * n + 3) * LA n s
/-- M = bΛ = m − a -/
def MA : ℕ := bA n * LA n s
/-- u = Λ − a -/
def uA : ℕ := bA n + 2 * s * aA n s
/-- B = P + a = m − Λ -/
def BA : ℕ := PA n s + aA n s
/-- (a − 1)/2 -/
def hA : ℕ := (2 * s + 1) * (n + 2)
/-- (Λ − 1)/2 -/
def hLA : ℕ := (n + 2) + (2 * s + 1) ^ 2 * (n + 2) + s
/-- (Λ − a − 2)/2 -/
def hSA : ℕ := n + 1 + s * aA n s

lemma e_m : mA n s = MA n s + aA n s := by simp only [mA, MA, aA, LA, bA]; ring
lemma e_M : MA n s = PA n s + LA n s := by simp only [MA, PA, bA]; ring
lemma e_L : LA n s = uA n s + aA n s := by simp only [LA, uA]; ring
lemma e_L2 : LA n s = 2 * hLA n s + 1 := by simp only [LA, hLA, aA, bA]; ring
lemma e_a : aA n s = 2 * hA n s + 1 := by simp only [aA, hA, bA]; ring
lemma e_u : uA n s = 2 * hSA n s + 2 := by simp only [uA, hSA, bA]; ring
lemma e_P : PA n s = (n + 1) * (2 * LA n s) + LA n s := by simp only [PA]; ring
lemma e_kk : LA n s ^ 2 + 1 = ((2 * s + 1) ^ 2 + 1) * mA n s := by simp only [LA, mA, aA, bA]; ring

/-- A0: double column t of band 0 -/
def colA0 (t : ℕ) : List (ℕ × Bool) :=
  [(uA n s + 1 + 2*t, false), (uA n s + 1 + 2*t, true), (MA n s + 1 + 2*t, true), (PA n s + 1 + 2*t, true),
   (PA n s + 1 + 2*t, false), (PA n s + 1 + 2*t + 1, false), (PA n s + 1 + 2*t + 1, true),
   (MA n s + 1 + 2*t + 1, true), (uA n s + 1 + 2*t + 1, true), (uA n s + 1 + 2*t + 1, false)]

/-- A_r, r = 2ρ + 2: chains r and r + 1 -/
def bandA (ρ : ℕ) : List (ℕ × Bool) := zig (LA n s) ((2 * ρ + 1) * LA n s) (hLA n s) []

/-- A′ (four cells, with the inner R cell M) -/
def primeA : List (ℕ × Bool) :=
  [(PA n s, false), (PA n s, true), (MA n s, true), (uA n s, true), (uA n s, false), (2 * hSA n s + 1, false),
   (2 * hSA n s + 1, true), (PA n s + 2 * hLA n s, true), (PA n s + 2 * hLA n s, false)]

/-- the outer R run M, …, m − 1 (the τ-bridge) -/
def runA (t : ℕ) : List (ℕ × Bool) := [(MA n s + t, false)]

def T4 : List (ℕ × Bool) := zig (BA n s) 0 (hSA n s) []
def T3 : List (ℕ × Bool) := blk (runA n s) 0 (aA n s) (T4 n s)
def T1 : List (ℕ × Bool) := blk (bandA n s) 0 (n + 1) (primeA n s ++ T3 n s)

/-- **the Hamiltonian path of Theorem 9.12 (A)** -/
def YA : List (ℕ × Bool) := blk (colA0 n s) 0 (hA n s) (T1 n s)

lemma memC {x : ℕ × Bool} (t : ℕ) (ht : t < hA n s) (hx : x ∈ colA0 n s t) : x ∈ YA n s :=
  mem_blk _ _ 0 _ t ht (by simpa using hx)
lemma memT1 {x : ℕ × Bool} (hx : x ∈ T1 n s) : x ∈ YA n s := mem_blk_tl _ _ _ _ hx
lemma memB {x : ℕ × Bool} (ρ : ℕ) (hρ : ρ < n + 1) (hx : x ∈ bandA n s ρ) : x ∈ YA n s :=
  memT1 n s (mem_blk _ _ 0 _ ρ hρ (by simpa using hx))
lemma memP {x : ℕ × Bool} (hx : x ∈ primeA n s) : x ∈ YA n s :=
  memT1 n s (mem_blk_tl _ _ _ _ (List.mem_append_left _ hx))
lemma memT3 {x : ℕ × Bool} (hx : x ∈ T3 n s) : x ∈ YA n s :=
  memT1 n s (mem_blk_tl _ _ _ _ (List.mem_append_right _ hx))
lemma memR (t : ℕ) (ht : t < aA n s) : (MA n s + t, false) ∈ YA n s :=
  memT3 n s (mem_blk _ _ 0 _ t ht (by simp [runA]))
lemma memT4 {x : ℕ × Bool} (hx : x ∈ T4 n s) : x ∈ YA n s := memT3 n s (mem_blk_tl _ _ _ _ hx)

lemma length_YA : (YA n s).length = 2 * mA n s := by
  have hb : ∀ ρ, (bandA n s ρ).length = 8 * hLA n s + 4 := fun ρ => by simp [bandA, zig_length]
  simp only [YA, T1, T3, T4, length_blk (colA0 n s) 10 (fun t => by simp [colA0]), length_blk (bandA n s) _ hb,
    length_blk (runA n s) 1 (fun t => by simp [runA]), List.length_append, zig_length, primeA, List.length_cons,
    List.length_nil]
  have := e_m n s; have := e_M n s; have := e_L n s; have := e_L2 n s; have := e_a n s; have := e_u n s
  have := e_P n s
  have h1 : (n + 1) * (8 * hLA n s + 4) = 2 * ((n + 1) * (2 * LA n s)) := by rw [e_L2]; ring
  omega

lemma spokes_YA : MA n s ≤ scN (YA n s) := by
  have h1 := scN_blk (colA0 n s) 4 (fun t => by simp [colA0, scN]) (hA n s) 0 (T1 n s)
  have h2 := scN_blk (bandA n s) (4 * hLA n s + 2)
    (fun ρ => le_trans (by simp [scN]) (zig_scN (LA n s) ((2 * ρ + 1) * LA n s) (hLA n s) []))
    (n + 1) 0 (primeA n s ++ T3 n s)
  have h3 := scN_append (primeA n s) (T3 n s)
  have h4 : scN (primeA n s) = 4 := by simp [primeA, scN]
  have h5 := scN_blk (runA n s) 0 (fun t => Nat.zero_le _) (aA n s) 0 (T4 n s)
  have h6 := zig_scN (BA n s) 0 (hSA n s) []
  have := e_m n s; have := e_M n s; have := e_L n s; have := e_L2 n s; have := e_a n s; have := e_u n s
  have := e_P n s
  have e7 : (n + 1) * (4 * hLA n s + 2) = (n + 1) * (2 * LA n s) := by rw [e_L2]; ring
  simp only [YA, T1, T3, T4] at *
  have e8 : MA n s = (n + 1) * (2 * LA n s) + 2 * LA n s := by rw [e_M, e_P]; ring
  simp [scN] at h6
  omega

lemma cover_YA : ∀ y < mA n s, ∀ c, (y, c) ∈ YA n s := by
  intro y hy c
  have := e_m n s; have := e_M n s; have := e_L n s; have hL2 := e_L2 n s; have := e_a n s
  have := e_u n s; have hP := e_P n s
  have hB : BA n s = PA n s + aA n s := rfl
  -- 1: chain 1 below A′: the top row of A_S
  rcases Nat.lt_or_ge y (2 * hSA n s + 1) with h | h
  · exact memT4 n s (zig_mem _ 0 _ _ y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (uA n s + 1) with h' | h'
  · rcases (by omega : y = 2 * hSA n s + 1 ∨ y = uA n s) with rfl | rfl <;>
      exact memP n s (by cases c <;> simp [primeA])
  -- 2: the rest of chain 1: (i, 1) cells of A0
  rcases Nat.lt_or_ge y (LA n s) with h2 | h2
  · obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - (uA n s + 1))
    · obtain rfl : y = uA n s + 1 + 2 * t := by omega
      exact memC n s t (by omega) (by cases c <;> simp [colA0])
    · obtain rfl : y = uA n s + 1 + 2 * t + 1 := by omega
      exact memC n s t (by omega) (by cases c <;> simp [colA0])
  -- 3: chains 2, …, b − 1: the bands A_r
  rcases Nat.lt_or_ge y (PA n s) with h3 | h3
  · have hL0 : 0 < 2 * LA n s := by omega
    have hdm := Nat.div_add_mod (y - LA n s) (2 * LA n s)
    have hlt := Nat.mod_lt (y - LA n s) hL0
    have hρ : (y - LA n s) / (2 * LA n s) < n + 1 := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
    generalize (y - LA n s) / (2 * LA n s) = ρ at hdm hρ
    generalize (y - LA n s) % (2 * LA n s) = w at hdm hlt
    have hy0 : (2 * ρ + 1) * LA n s = 2 * LA n s * ρ + LA n s := by ring
    rcases Nat.lt_or_ge w (LA n s) with hw | hw
    · exact memB n s ρ hρ (zig_mem _ _ _ _ y c (by omega) (by omega)).1
    · have := (zig_mem (LA n s) ((2 * ρ + 1) * LA n s) (hLA n s) [] (y - LA n s) c (by omega) (by omega)).2
      rw [show y - LA n s + LA n s = y by omega] at this
      exact memB n s ρ hρ this
  -- 4: chain b: A′, top(i) cells of A0, the bottom row of A_S, A′
  rcases Nat.lt_or_ge y (PA n s + 1) with h4 | h4
  · obtain rfl : y = PA n s := by omega
    exact memP n s (by cases c <;> simp [primeA])
  rcases Nat.lt_or_ge y (BA n s) with h5 | h5
  · obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - (PA n s + 1))
    · obtain rfl : y = PA n s + 1 + 2 * t := by omega
      exact memC n s t (by omega) (by cases c <;> simp [colA0])
    · obtain rfl : y = PA n s + 1 + 2 * t + 1 := by omega
      exact memC n s t (by omega) (by cases c <;> simp [colA0])
  rcases Nat.lt_or_ge y (MA n s - 1) with h6 | h6
  · have := (zig_mem (BA n s) 0 (hSA n s) [] (y - BA n s) c (by omega) (by omega)).2
    rw [show y - BA n s + BA n s = y by omega] at this
    exact memT4 n s this
  rcases Nat.lt_or_ge y (MA n s) with h7 | h7
  · obtain rfl : y = PA n s + 2 * hLA n s := by omega
    exact memP n s (by cases c <;> simp [primeA])
  -- 5: the crossing set R = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MA n s + t := ⟨y - MA n s, by omega⟩
    exact memR n s t (by omega)
  · rcases Nat.lt_or_ge y (MA n s + 1) with h8 | h8
    · obtain rfl : y = MA n s := by omega
      exact memP n s (by simp [primeA])
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - (MA n s + 1))
    · obtain rfl : y = MA n s + 1 + 2 * t := by omega
      exact memC n s t (by omega) (by simp [colA0])
    · obtain rfl : y = MA n s + 1 + 2 * t + 1 := by omega
      exact memC n s t (by omega) (by simp [colA0])

set_option hygiene false in
/-- one step of the (A) path in ZMod m: a spoke, or a rim/inner step, after rewriting every atom into the
basis (hSA, hA) with the relations rL … rB (M ≡ −a since m = M + a ≡ 0) -/
local macro "stpA" : tactic => `(tactic| first
  | exact eOI _
  | exact eIO _
  | (apply eOO; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, rL, ra, ru, rhL, rM, rP, rB]; ring1)
  | (apply eOOn; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, rL, ra, ru, rhL, rM, rP, rB]; ring1)
  | (apply eII; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, rL, ra, ru, rhL, rM, rP, rB]; ring1)
  | (apply eIIn; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, rL, ra, ru, rhL, rM, rP, rB]; ring1))

open Classical in
/-- **Theorem 9.12 (A) in Lean**: for b = 2n + 4, a = (2s + 1)b + 1, m = a² + b² and k = Λ = b + (2s + 1)a
(so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal (the #339 conclusion). -/
theorem ft_unifA {m : ℕ} [NeZero m] (hm : m = mA n s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (LA n s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (LA n s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  subst hm
  have em := e_m n s; have eM := e_M n s; have eL := e_L n s; have eL2 := e_L2 n s; have ea := e_a n s
  have eu := e_u n s
  have h0 : ((mA n s : ℕ) : ZMod (mA n s)) = 0 := ZMod.natCast_self _
  -- the basis relations in ZMod m
  have ra : ((aA n s : ℕ) : ZMod (mA n s)) = 2 * (hA n s : ZMod (mA n s)) + 1 := by rw [ea]; push_cast; ring
  have ru : ((uA n s : ℕ) : ZMod (mA n s)) = 2 * (hSA n s : ZMod (mA n s)) + 2 := by rw [eu]; push_cast; ring
  have rL : ((LA n s : ℕ) : ZMod (mA n s)) = 2 * (hSA n s : ZMod (mA n s)) + 2 * (hA n s : ZMod (mA n s)) + 3 := by
    rw [eL, eu, ea]; push_cast; ring
  have rhL : ((hLA n s : ℕ) : ZMod (mA n s)) = (hSA n s : ZMod (mA n s)) + (hA n s : ZMod (mA n s)) + 1 := by
    have : hLA n s = hSA n s + hA n s + 1 := by omega
    rw [this]; push_cast; ring
  have rM : ((MA n s : ℕ) : ZMod (mA n s)) = -(2 * (hA n s : ZMod (mA n s)) + 1) := by
    have h : ((MA n s : ℕ) : ZMod (mA n s)) + ((aA n s : ℕ) : ZMod (mA n s)) = 0 := by
      rw [← Nat.cast_add, ← em]; exact h0
    rw [← ra]; linear_combination h
  have rP : ((PA n s : ℕ) : ZMod (mA n s)) =
      -(2 * (hA n s : ZMod (mA n s)) + 1) - (2 * (hSA n s : ZMod (mA n s)) + 2 * (hA n s : ZMod (mA n s)) + 3) := by
    rw [← rM, ← rL, eM]; push_cast; ring
  have rB : ((BA n s : ℕ) : ZMod (mA n s)) = -(2 * (hSA n s : ZMod (mA n s)) + 2 * (hA n s : ZMod (mA n s)) + 3) := by
    simp only [BA, Nat.cast_add, rP, ra]; ring
  have hkk : ((LA n s : ℤ) : ZMod (mA n s)) * ((LA n s : ℤ) : ZMod (mA n s)) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (mA n s))) (e_kk n s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, h0, mul_zero] at h
    push_cast; linear_combination h
  have hm3 : 3 ≤ mA n s := by
    have hb4 : 4 ≤ bA n := by simp only [bA]; omega
    have := Nat.mul_le_mul hb4 hb4
    simp only [mA, sq]; omega
  refine ft_of_ylist (k := (LA n s : ℤ)) hm3 hkk 1 1 (by ring) (YA n s) (length_YA n s)
    (cover_YA n s) ?_ ?_
  rotate_left
  · -- spokes: 2m ≤ 3(m − a) + 1
    have h := spokes_YA n s
    have h1 : 4 * aA n s ≤ MA n s := by
      simp only [MA, bA]; rw [eL]; nlinarith
    omega
  -- the chain
  have hkD : ((LA n s : ℕ) : ZMod (mA n s)) = ((LA n s : ℤ) : ZMod (mA n s)) := (Int.cast_natCast _).symm
  unfold YA
  refine chain_blk' _ (colA0 n s) (fun t => (uA n s + 1 + 2 * t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_)
    (hA n s) 0 _ (by simp only [hA]; positivity) (fun t' ht' => ?_)
  · simp only [colA0, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> stpA
  -- A0 → A_2
  obtain ⟨r1, hr1⟩ := zig_head (LA n s) ((2 * 0 + 1) * LA n s) (hLA n s) (([] : List (ℕ × Bool)) ++
    blk (bandA n s) (0 + 1) n (primeA n s ++ T3 n s))
  refine chain_app _ _ ((2 * 0 + 1) * LA n s, false) _ (r1) ?_ ?_ ?_
  · unfold T1; simp only [blk, bandA, zig_append]; exact hr1
  · simp only [colA0, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    any_goals stpA
    apply eOO
    have ht'' : (t' : ZMod (mA n s)) + 1 = hA n s := by
      rw [← Nat.cast_one, ← Nat.cast_add, show t' + 1 = hA n s by omega]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, rL, ru]
    linear_combination (-2 : ZMod (mA n s)) * ht''
  -- the bands A_r
  unfold T1
  refine chain_blk' _ (bandA n s) (fun ρ => ((2 * ρ + 1) * LA n s, false)) (fun ρ => zig_head _ _ _ _)
    (fun ρ => ?_) (n + 1) 0 _ (by omega) (fun ρ' hρ' => ?_)
  · rw [bandA, zig_append]
    refine zig_chain _ _ _ _ (Or.inl hkD) ?_
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpA
  have e : ρ' = n := by omega
  subst ρ'
  rw [bandA, zig_append]
  refine zig_chain _ _ _ _ (Or.inl hkD) ?_
  -- A_{b−2} → A′ → R run → A_S
  simp only [List.nil_append, primeA, List.cons_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply eOO
    rw [show PA n s = (2 * n + 1) * LA n s + 2 * hLA n s + LA n s + 1 by simp only [PA]; rw [eL2]; ring]
    push_cast; ring
  all_goals try stpA
  unfold T3
  obtain ⟨r2, hr2⟩ : ∃ r, blk (runA n s) 0 (aA n s) (T4 n s) = (MA n s + 0, false) :: r := by
    exact ⟨blk (runA n s) 1 (2 * hA n s) (T4 n s), by rw [ea]; rfl⟩
  rw [hr2, List.isChain_cons_cons]
  refine ⟨by stpA, ?_⟩
  rw [← hr2]
  refine chain_blk' _ (runA n s) (fun t => (MA n s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) (aA n s) 0 _
    (by omega) (fun t' ht' => ?_)
  · simp only [runA, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpA
  obtain rfl : t' = 2 * hA n s := by omega
  obtain ⟨r3, hr3⟩ := zig_head (BA n s) 0 (hSA n s) []
  refine chain_app _ _ (0, false) _ r3 hr3 ?_ ?_
  · simp only [runA, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpA
  · refine zig_chain _ _ _ _ (Or.inr (by rw [rB, ← hkD, rL])) (by simp)

end ClassA

end FTGPU

#print axioms FTGPU.ft_unifA
