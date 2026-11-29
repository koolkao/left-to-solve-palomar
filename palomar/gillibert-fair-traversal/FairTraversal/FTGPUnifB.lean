/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPUnifA

/-!
# Theorem 9.12 (B) in Lean for every even b ≥ 4 and every s (new in v1.15.0)

Class (B): b = 2n + 4, a = (2s + 1)b − 1 (so a ≡ b − 1 (mod 2b); s = 0 is a = b − 1), m = a² + b²,
Λ′ = b + 2sa, Λ = Λ′ + a = b + (2s + 1)a. Then bΛ = m + a, so k = −Λ has bk ≡ −a (mod m), and again
Λ² + 1 = ((2s + 1)² + 1)·m.

The path is Theorem B of `reviews/gp-uniform-fable-proof-AB.md` §3 in rim coordinates (q = 1, R = [m − a, m)),
with M = m − a, y₃ = (2n + 1)Λ + Λ′ and U = y₃ + Λ′:

* B_E: the descending zigzag band `zigD Λ 0 (Λ′/2 − 1)` (chain cells 0 … Λ′ − 2 against +Λ), ending at x = 0;
* the τ-bridge: the outer R run m − 1, …, M (descending);
* B_F: the descending band `zevD Λ y₃ (Λ′/2)` (cells y₃ … y₃ + Λ′ − 1 against +Λ, entered from the top cell);
* B_0: band 0, descending double columns `colB` through the inner R cells, and its last column;
* B′ (one column) and B_G: the ascending bands `zig Λ (Λ′ + (2ρ + 1)Λ) ((Λ − 1)/2)`, ρ < n, ending at q.

The descending blocks use `blkD f t n tl = f (t + n − 1) ++ … ++ f t ++ tl`. Symbolic in (n, s), no `decide`.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

attribute [local irreducible] stepB emb

section GenD
variable {α : Type}

/-- descending blocks `f (t + n − 1) ++ … ++ f (t + 1) ++ f t`, followed by `tl` -/
def blkD (f : ℕ → List α) (t : ℕ) : ℕ → List α → List α
  | 0, tl => tl
  | n + 1, tl => f (t + n) ++ blkD f t n tl

lemma chain_blkD (R : α → α → Prop) (f : ℕ → List α) (hd : ℕ → α) (hf : ∀ t, ∃ r, f t = hd t :: r)
    (hin : ∀ t, List.IsChain R (f (t + 1) ++ [hd t])) (t : ℕ) (tl : List α) (h0 : List.IsChain R (f t ++ tl)) :
    ∀ n, List.IsChain R (blkD f t (n + 1) tl)
  | 0 => by simpa [blkD] using h0
  | n + 1 => by
    have ih := chain_blkD R f hd hf hin t tl h0 n
    obtain ⟨r, hr⟩ := hf (t + n)
    have e : blkD f t (n + 1) tl = hd (t + n) :: (r ++ blkD f t n tl) := by simp [blkD, hr]
    show List.IsChain R (f (t + (n + 1)) ++ blkD f t (n + 1) tl)
    rw [e] at ih ⊢
    exact chain_join R _ _ _ (by rw [show t + (n + 1) = t + n + 1 by omega]; exact hin (t + n)) ih

lemma blkD_head (f : ℕ → List α) (hd : ℕ → α) (hf : ∀ t, ∃ r, f t = hd t :: r) (t n : ℕ) (tl : List α) :
    ∃ r, blkD f t (n + 1) tl = hd (t + n) :: r := by
  obtain ⟨r, hr⟩ := hf (t + n); exact ⟨r ++ blkD f t n tl, by simp [blkD, hr]⟩

lemma mem_blkD_tl (f : ℕ → List α) {x : α} (t : ℕ) (tl : List α) (h : x ∈ tl) : ∀ n, x ∈ blkD f t n tl
  | 0 => h
  | n + 1 => List.mem_append_right _ (mem_blkD_tl f t tl h n)

lemma mem_blkD (f : ℕ → List α) {x : α} (t : ℕ) (tl : List α) (i : ℕ) (hx : x ∈ f (t + i)) :
    ∀ n, i < n → x ∈ blkD f t n tl
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hi => by
    rcases Nat.lt_or_ge i n with h | h
    · exact List.mem_append_right _ (mem_blkD f t tl i hx n h)
    · obtain rfl : i = n := by omega
      exact List.mem_append_left _ hx

lemma length_blkD (f : ℕ → List α) (c : ℕ) (hc : ∀ t, (f t).length = c) (t : ℕ) (tl : List α) :
    ∀ n, (blkD f t n tl).length = n * c + tl.length
  | 0 => by simp [blkD]
  | n + 1 => by simp only [blkD, List.length_append, hc, length_blkD f c hc t tl n]; ring

lemma scN_blkD (f : ℕ → List (ℕ × Bool)) (c : ℕ) (hc : ∀ t, c ≤ scN (f t)) (t : ℕ) (tl : List (ℕ × Bool)) :
    ∀ n, n * c + scN tl ≤ scN (blkD f t n tl)
  | 0 => by simp [blkD]
  | n + 1 => by
    have h1 := scN_append (f (t + n)) (blkD f t n tl)
    have h2 := scN_blkD f c hc t tl n
    have h3 := hc (t + n)
    simp only [blkD]
    nlinarith

end GenD

/-! ## Descending zigzag bands -/

section ZigD

/-- two columns, descending, entered at the lower chain: y + 1, y + 1 + D, then y + D, y -/
def zzr (D y0 t : ℕ) : List (ℕ × Bool) :=
  [(y0 + 2*t + 1, false), (y0 + 2*t + 1, true), (y0 + 2*t + 1 + D, true), (y0 + 2*t + 1 + D, false),
   (y0 + 2*t + D, false), (y0 + 2*t + D, true), (y0 + 2*t, true), (y0 + 2*t, false)]

/-- two columns, descending, entered at the upper chain: y + 1 + D, y + 1, then y, y + D -/
def zzu (D y0 t : ℕ) : List (ℕ × Bool) :=
  [(y0 + 2*t + 1 + D, false), (y0 + 2*t + 1 + D, true), (y0 + 2*t + 1, true), (y0 + 2*t + 1, false),
   (y0 + 2*t, false), (y0 + 2*t, true), (y0 + 2*t + D, true), (y0 + 2*t + D, false)]

/-- descending band of 2n + 1 columns y0 + 2n, …, y0 (entered at the top cell y0 + 2n + D), ending at (y0, O) -/
def zigD (D y0 n : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  [(y0 + 2*n + D, false), (y0 + 2*n + D, true), (y0 + 2*n, true), (y0 + 2*n, false)] ++ blkD (zzr D y0) 0 n tl

/-- descending band of 2n columns y0 + 2n − 1, …, y0 (entered at y0 + 2n − 1 + D), ending at (y0 + D, O) -/
def zevD (D y0 n : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) := blkD (zzu D y0) 0 n tl

lemma zigD_mem_tl (D y0 n : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ zigD D y0 n tl :=
  List.mem_append_right _ (mem_blkD_tl _ 0 tl h n)
lemma zevD_mem_tl (D y0 n : ℕ) (tl : List (ℕ × Bool)) {x : ℕ × Bool} (h : x ∈ tl) : x ∈ zevD D y0 n tl :=
  mem_blkD_tl _ 0 tl h n

lemma zigD_mem (D y0 n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y ≤ y0 + 2 * n) :
    (y, s) ∈ zigD D y0 n tl ∧ (y + D, s) ∈ zigD D y0 n tl := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - y0)
  · rcases Nat.lt_or_ge t n with h | h
    · obtain rfl : y = y0 + 2 * (0 + t) := by omega
      exact ⟨List.mem_append_right _ (mem_blkD _ 0 tl t (by cases s <;> simp [zzr]) n h),
        List.mem_append_right _ (mem_blkD _ 0 tl t (by cases s <;> simp [zzr]) n h)⟩
    · obtain rfl : y = y0 + 2 * n := by omega
      exact ⟨List.mem_append_left _ (by cases s <;> simp), List.mem_append_left _ (by cases s <;> simp)⟩
  · have h : t < n := by omega
    obtain rfl : y = y0 + 2 * (0 + t) + 1 := by omega
    exact ⟨List.mem_append_right _ (mem_blkD _ 0 tl t (by cases s <;> simp [zzr]) n h),
      List.mem_append_right _ (mem_blkD _ 0 tl t (by cases s <;> simp [zzr]) n h)⟩

lemma zevD_mem (D y0 n : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (s : Bool) (h1 : y0 ≤ y) (h2 : y < y0 + 2 * n) :
    (y, s) ∈ zevD D y0 n tl ∧ (y + D, s) ∈ zevD D y0 n tl := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - y0)
  · have h : t < n := by omega
    obtain rfl : y = y0 + 2 * (0 + t) := by omega
    exact ⟨mem_blkD _ 0 tl t (by cases s <;> simp [zzu]) n h, mem_blkD _ 0 tl t (by cases s <;> simp [zzu]) n h⟩
  · have h : t < n := by omega
    obtain rfl : y = y0 + 2 * (0 + t) + 1 := by omega
    exact ⟨mem_blkD _ 0 tl t (by cases s <;> simp [zzu]) n h, mem_blkD _ 0 tl t (by cases s <;> simp [zzu]) n h⟩

lemma zigD_length (D y0 n : ℕ) (tl : List (ℕ × Bool)) : (zigD D y0 n tl).length = 8 * n + 4 + tl.length := by
  rw [zigD, List.length_append, length_blkD (zzr D y0) 8 (fun t => by simp [zzr])]
  simp only [List.length_cons, List.length_nil]; ring
lemma zevD_length (D y0 n : ℕ) (tl : List (ℕ × Bool)) : (zevD D y0 n tl).length = 8 * n + tl.length := by
  rw [zevD, length_blkD (zzu D y0) 8 (fun t => by simp [zzu])]; ring

lemma zigD_scN (D y0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + 2 + scN tl ≤ scN (zigD D y0 n tl) := by
  have h1 := scN_blkD (zzr D y0) 4 (fun t => by simp [zzr, scN]) 0 tl n
  have h2 := scN_append [(y0 + 2*n + D, false), (y0 + 2*n + D, true), (y0 + 2*n, true), (y0 + 2*n, false)]
    (blkD (zzr D y0) 0 n tl)
  have h3 : scN [(y0 + 2*n + D, false), (y0 + 2*n + D, true), (y0 + 2*n, true), (y0 + 2*n, false)] = 2 := by
    simp [scN]
  unfold zigD; omega
lemma zevD_scN (D y0 n : ℕ) (tl : List (ℕ × Bool)) : 4 * n + scN tl ≤ scN (zevD D y0 n tl) := by
  have h1 := scN_blkD (zzu D y0) 4 (fun t => by simp [zzu, scN]) 0 tl n
  unfold zevD; omega

variable {m : ℕ} [NeZero m] {k : ℤ}

lemma zigD_chain (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zigD D y0 n tl) := by
  have sI : ∀ y : ℕ, stepB m k (emb 1 (y + D, true)) (emb 1 (y, true)) = true := fun y => by
    rcases hD with h | h
    · exact eIIn (by push_cast; rw [h]; ring)
    · exact eII (by push_cast; rw [h]; ring)
  have sI' : ∀ y : ℕ, stepB m k (emb 1 (y, true)) (emb 1 (y + D, true)) = true := fun y => by
    rcases hD with h | h
    · exact eII (by push_cast; rw [h]; ring)
    · exact eIIn (by push_cast; rw [h]; ring)
  have hu : ∀ t (tl' : List (ℕ × Bool)), List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ((y0 + 2*t, false) :: tl') →
      List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zzr D y0 t ++ tl') := fun t tl' h => by
    simp only [zzr, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sI' _, eIO _, eOOn (by push_cast; ring), eOI _, sI _, eIO _, h⟩
  unfold zigD
  cases n with
  | zero =>
    simp only [blkD, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sI _, eIO _, htl⟩
  | succ n =>
    obtain ⟨r, hr⟩ := blkD_head (zzr D y0) (fun t => (y0 + 2*t + 1, false)) (fun t => ⟨_, rfl⟩) 0 n tl
    rw [hr]
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    refine ⟨eOI _, sI _, eIO _, eOOn (by push_cast; ring), ?_⟩
    rw [← hr]
    refine chain_blkD _ (zzr D y0) (fun t => (y0 + 2*t + 1, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 tl
      (hu 0 tl htl) n
    exact hu _ _ (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
                     exact eOOn (by push_cast; ring))

lemma zevD_chain (D y0 n : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y0 + D, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zevD D y0 (n + 1) tl) := by
  have sI : ∀ y : ℕ, stepB m k (emb 1 (y + D, true)) (emb 1 (y, true)) = true := fun y => by
    rcases hD with h | h
    · exact eIIn (by push_cast; rw [h]; ring)
    · exact eII (by push_cast; rw [h]; ring)
  have sI' : ∀ y : ℕ, stepB m k (emb 1 (y, true)) (emb 1 (y + D, true)) = true := fun y => by
    rcases hD with h | h
    · exact eII (by push_cast; rw [h]; ring)
    · exact eIIn (by push_cast; rw [h]; ring)
  have hu : ∀ t (tl' : List (ℕ × Bool)), List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true)
      ((y0 + 2*t + D, false) :: tl') →
      List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (zzu D y0 t ++ tl') := fun t tl' h => by
    simp only [zzu, List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨eOI _, sI _, eIO _, eOOn (by push_cast; ring), eOI _, sI' _, eIO _, h⟩
  unfold zevD
  refine chain_blkD _ (zzu D y0) (fun t => (y0 + 2*t + 1 + D, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 tl
    (hu 0 tl htl) n
  exact hu _ _ (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
                   exact eOOn (by push_cast; ring))

end ZigD

/-! ## Class (B) -/

section ClassB
variable (n s : ℕ)

/-- b = 2n + 4 (as `bA`), a = (2s + 1)b − 1 -/
def aB : ℕ := 2 * s * (2 * n + 4) + 2 * n + 3
/-- Λ′ = b + 2sa -/
def LpB : ℕ := 2 * n + 4 + 2 * s * aB n s
/-- Λ = Λ′ + a -/
def LB : ℕ := LpB n s + aB n s
def mB : ℕ := aB n s ^ 2 + (2 * n + 4) ^ 2
/-- M = m − a = (b − 2)Λ + 2Λ′ -/
def MB : ℕ := (2 * n + 2) * LB n s + 2 * LpB n s
/-- y₃ = (2n + 1)Λ + Λ′ -/
def y3B : ℕ := (2 * n + 1) * LB n s + LpB n s
/-- U = y₃ + Λ′ -/
def UB : ℕ := y3B n s + LpB n s
/-- Λ′/2 − 1 -/
def h1B : ℕ := n + 1 + s * aB n s
/-- (a − 1)/2 − 1 -/
def hAB : ℕ := 2 * s * (n + 2) + n
/-- (Λ − 1)/2 -/
def hLB : ℕ := h1B n s + hAB n s + 2

lemma f_m : mB n s = MB n s + aB n s := by simp only [mB, MB, LB, LpB, aB]; ring
lemma f_Lp : LpB n s = 2 * h1B n s + 2 := by simp only [LpB, h1B]; ring
lemma f_a : aB n s = 2 * hAB n s + 3 := by simp only [aB, hAB]; ring
lemma f_L2 : LB n s = 2 * hLB n s + 1 := by simp only [LB, hLB, f_Lp, f_a]; ring
lemma f_M : MB n s = y3B n s + LB n s + LpB n s := by simp only [MB, y3B]; ring
lemma f_y3 : y3B n s = n * (2 * LB n s) + LB n s + LpB n s := by simp only [y3B]; ring
lemma f_kk : LB n s ^ 2 + 1 = ((2 * s + 1) ^ 2 + 1) * mB n s := by simp only [LB, LpB, mB, aB]; ring

/-- the outer R run (descending) -/
def runB (t : ℕ) : List (ℕ × Bool) := [(MB n s + t, false)]

/-- B_0: a descending double column of band 0 (through the inner R cells M + 2t + 2, M + 2t + 1) -/
def colB (t : ℕ) : List (ℕ × Bool) :=
  [(UB n s + 2*t + 2, false), (UB n s + 2*t + 2, true), (MB n s + 2*t + 2, true), (LpB n s + 2*t + 2, true),
   (LpB n s + 2*t + 2, false), (LpB n s + 2*t + 1, false), (LpB n s + 2*t + 1, true), (MB n s + 2*t + 1, true),
   (UB n s + 2*t + 1, true), (UB n s + 2*t + 1, false)]

/-- B_G, band ρ -/
def bandB (ρ : ℕ) : List (ℕ × Bool) := zig (LB n s) (LpB n s + (2 * ρ + 1) * LB n s) (hLB n s) []

/-- the last column of B_0 and B′ -/
def tailB : List (ℕ × Bool) :=
  [(UB n s, false), (UB n s, true), (MB n s, true), (LpB n s, true), (LpB n s, false), (2 * h1B n s + 1, false),
   (2 * h1B n s + 1, true), (2 * h1B n s + 1 + LB n s, true), (2 * h1B n s + 1 + LB n s, false)]

def S5 : List (ℕ × Bool) := tailB n s ++ blk (bandB n s) 0 n []
def S4 : List (ℕ × Bool) := blkD (colB n s) 0 (hAB n s + 1) (S5 n s)
def S3 : List (ℕ × Bool) := zevD (LB n s) (y3B n s) (h1B n s + 1) (S4 n s)
def S2 : List (ℕ × Bool) := blkD (runB n s) 0 (aB n s) (S3 n s)

/-- **the Hamiltonian path of Theorem 9.12 (B)** -/
def YB : List (ℕ × Bool) := zigD (LB n s) 0 (h1B n s) (S2 n s)

lemma mS2 {x : ℕ × Bool} (hx : x ∈ S2 n s) : x ∈ YB n s := zigD_mem_tl _ _ _ _ hx
lemma mS3 {x : ℕ × Bool} (hx : x ∈ S3 n s) : x ∈ YB n s := mS2 n s (mem_blkD_tl _ _ _ hx _)
lemma mS4 {x : ℕ × Bool} (hx : x ∈ S4 n s) : x ∈ YB n s := mS3 n s (zevD_mem_tl _ _ _ _ hx)
lemma mS5 {x : ℕ × Bool} (hx : x ∈ S5 n s) : x ∈ YB n s := mS4 n s (mem_blkD_tl _ _ _ hx _)
lemma mTail {x : ℕ × Bool} (hx : x ∈ tailB n s) : x ∈ YB n s := mS5 n s (List.mem_append_left _ hx)
lemma mBand {x : ℕ × Bool} (ρ : ℕ) (hρ : ρ < n) (hx : x ∈ bandB n s ρ) : x ∈ YB n s :=
  mS5 n s (List.mem_append_right _ (mem_blk _ _ 0 _ ρ hρ (by simpa using hx)))
lemma mCol {x : ℕ × Bool} (t : ℕ) (ht : t < hAB n s + 1) (hx : x ∈ colB n s t) : x ∈ YB n s :=
  mS4 n s (mem_blkD _ 0 _ t (by simpa using hx) _ ht)
lemma mRun (t : ℕ) (ht : t < aB n s) : (MB n s + t, false) ∈ YB n s :=
  mS2 n s (mem_blkD _ 0 _ t (by simp [runB]) _ ht)

lemma length_YB : (YB n s).length = 2 * mB n s := by
  have hb : ∀ ρ, (bandB n s ρ).length = 8 * hLB n s + 4 := fun ρ => by simp [bandB, zig_length]
  simp only [YB, S2, S3, S4, S5, zigD_length, zevD_length, length_blkD (runB n s) 1 (fun t => by simp [runB]),
    length_blkD (colB n s) 10 (fun t => by simp [colB]), List.length_append, length_blk (bandB n s) _ hb, tailB,
    List.length_cons, List.length_nil]
  have := f_m n s; have := f_Lp n s; have := f_a n s; have := f_L2 n s; have := f_M n s; have := f_y3 n s
  have : hLB n s = h1B n s + hAB n s + 2 := rfl
  have : LB n s = LpB n s + aB n s := rfl
  have h1 : n * (8 * hLB n s + 4) = 2 * (n * (2 * LB n s)) := by rw [f_L2]; ring
  omega

lemma spokes_YB : MB n s ≤ scN (YB n s) := by
  have h1 := zigD_scN (LB n s) 0 (h1B n s) (S2 n s)
  have h2 := scN_blkD (runB n s) 0 (fun t => Nat.zero_le _) 0 (S3 n s) (aB n s)
  have h3 := zevD_scN (LB n s) (y3B n s) (h1B n s + 1) (S4 n s)
  have h4 := scN_blkD (colB n s) 4 (fun t => by simp [colB, scN]) 0 (S5 n s) (hAB n s + 1)
  have h5 := scN_append (tailB n s) (blk (bandB n s) 0 n [])
  have h6 : scN (tailB n s) = 4 := by simp [tailB, scN]
  have h7 := scN_blk (bandB n s) (4 * hLB n s + 2)
    (fun ρ => le_trans (by simp [scN]) (zig_scN (LB n s) _ (hLB n s) [])) n 0 []
  have := f_m n s; have := f_Lp n s; have := f_a n s; have := f_L2 n s; have := f_M n s; have := f_y3 n s
  have e7 : n * (4 * hLB n s + 2) = n * (2 * LB n s) := by rw [f_L2]; ring
  have : hLB n s = h1B n s + hAB n s + 2 := rfl
  have : LB n s = LpB n s + aB n s := rfl
  simp only [YB, S2, S3, S4, S5] at *
  omega

lemma cover_YB : ∀ y < mB n s, ∀ c, (y, c) ∈ YB n s := by
  intro y hy c
  have := f_m n s; have := f_Lp n s; have := f_a n s; have := f_L2 n s; have := f_M n s; have hy3 := f_y3 n s
  have hL : LB n s = LpB n s + aB n s := rfl
  have hU : UB n s = y3B n s + LpB n s := rfl
  -- chain 1 up to Λ′ − 2: B_E lower row
  rcases Nat.lt_or_ge y (2 * h1B n s + 1) with h | h
  · exact (zigD_mem _ 0 _ _ y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (LpB n s) with h' | h'
  · obtain rfl : y = 2 * h1B n s + 1 := by omega
    exact mTail n s (by cases c <;> simp [tailB])
  -- [Λ′, Λ): band 0, lower cells
  rcases Nat.lt_or_ge y (LB n s) with h2 | h2
  · rcases Nat.lt_or_ge y (LpB n s + 1) with h2' | h2'
    · obtain rfl : y = LpB n s := by omega
      exact mTail n s (by cases c <;> simp [tailB])
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - (LpB n s + 1))
    · obtain rfl : y = LpB n s + 2 * t + 1 := by omega
      exact mCol n s t (by omega) (by cases c <;> simp [colB])
    · obtain rfl : y = LpB n s + 2 * t + 2 := by omega
      exact mCol n s t (by omega) (by cases c <;> simp [colB])
  -- [Λ, Λ + Λ′): B_E upper row and B′
  rcases Nat.lt_or_ge y (LB n s + 2 * h1B n s + 1) with h3 | h3
  · have := (zigD_mem (LB n s) 0 (h1B n s) (S2 n s) (y - LB n s) c (by omega) (by omega)).2
    rwa [show y - LB n s + LB n s = y by omega] at this
  rcases Nat.lt_or_ge y (LpB n s + LB n s) with h4 | h4
  · obtain rfl : y = 2 * h1B n s + 1 + LB n s := by omega
    exact mTail n s (by cases c <;> simp [tailB])
  -- [Λ′ + Λ, y₃): the bands B_G
  rcases Nat.lt_or_ge y (y3B n s) with h5 | h5
  · have hL0 : 0 < 2 * LB n s := by omega
    have hdm := Nat.div_add_mod (y - (LpB n s + LB n s)) (2 * LB n s)
    have hlt := Nat.mod_lt (y - (LpB n s + LB n s)) hL0
    have hρ : (y - (LpB n s + LB n s)) / (2 * LB n s) < n := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
    generalize (y - (LpB n s + LB n s)) / (2 * LB n s) = ρ at hdm hρ
    generalize (y - (LpB n s + LB n s)) % (2 * LB n s) = w at hdm hlt
    have hy0 : LpB n s + (2 * ρ + 1) * LB n s = LpB n s + 2 * LB n s * ρ + LB n s := by ring
    rcases Nat.lt_or_ge w (LB n s) with hw | hw
    · exact mBand n s ρ hρ (zig_mem _ _ _ _ y c (by omega) (by omega)).1
    · have := (zig_mem (LB n s) (LpB n s + (2 * ρ + 1) * LB n s) (hLB n s) [] (y - LB n s) c
        (by omega) (by omega)).2
      rw [show y - LB n s + LB n s = y by omega] at this
      exact mBand n s ρ hρ this
  -- [y₃, U): B_F lower row
  rcases Nat.lt_or_ge y (UB n s) with h6 | h6
  · exact mS3 n s (zevD_mem _ _ _ _ y c (by omega) (by omega)).1
  -- [U, y₃ + Λ): band 0, upper cells
  rcases Nat.lt_or_ge y (y3B n s + LB n s) with h7 | h7
  · rcases Nat.lt_or_ge y (UB n s + 1) with h7' | h7'
    · obtain rfl : y = UB n s := by omega
      exact mTail n s (by cases c <;> simp [tailB])
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - (UB n s + 1))
    · obtain rfl : y = UB n s + 2 * t + 1 := by omega
      exact mCol n s t (by omega) (by cases c <;> simp [colB])
    · obtain rfl : y = UB n s + 2 * t + 2 := by omega
      exact mCol n s t (by omega) (by cases c <;> simp [colB])
  -- [y₃ + Λ, M): B_F upper row
  rcases Nat.lt_or_ge y (MB n s) with h8 | h8
  · have := (zevD_mem (LB n s) (y3B n s) (h1B n s + 1) (S4 n s) (y - LB n s) c (by omega) (by omega)).2
    rw [show y - LB n s + LB n s = y by omega] at this
    exact mS3 n s this
  -- R = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MB n s + t := ⟨y - MB n s, by omega⟩
    exact mRun n s t (by omega)
  · rcases Nat.lt_or_ge y (MB n s + 1) with h9 | h9
    · obtain rfl : y = MB n s := by omega
      exact mTail n s (by simp [tailB])
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (y - (MB n s + 1))
    · obtain rfl : y = MB n s + 2 * t + 1 := by omega
      exact mCol n s t (by omega) (by simp [colB])
    · obtain rfl : y = MB n s + 2 * t + 2 := by omega
      exact mCol n s t (by omega) (by simp [colB])

set_option hygiene false in
/-- one step of the (B) path in ZMod m, after rewriting every atom into the basis (h1B, hAB) -/
local macro "stpB" : tactic => `(tactic| first
  | exact eOI _
  | exact eIO _
  | (apply eOO; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_neg, Int.cast_natCast, rLp, ra, rL, rhL, rM, ry3, rU]; ring1)
  | (apply eOOn; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_neg, Int.cast_natCast, rLp, ra, rL, rhL, rM, ry3, rU]; ring1)
  | (apply eII; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_neg, Int.cast_natCast, rLp, ra, rL, rhL, rM, ry3, rU]; ring1)
  | (apply eIIn; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_neg, Int.cast_natCast, rLp, ra, rL, rhL, rM, ry3, rU]; ring1))

open Classical in
/-- **Theorem 9.12 (B) in Lean**: for b = 2n + 4, a = (2s + 1)b − 1, m = a² + b² and k = −Λ, Λ = b + (2s + 1)a
(so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal (the #339 conclusion). -/
theorem ft_unifB {m : ℕ} [NeZero m] (hm : m = mB n s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (-(LB n s : ℤ))).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (-(LB n s : ℤ))).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  subst hm
  have em := f_m n s; have eLp := f_Lp n s; have ea := f_a n s; have eL2 := f_L2 n s; have eM := f_M n s
  have hL : LB n s = LpB n s + aB n s := rfl
  have h0 : ((mB n s : ℕ) : ZMod (mB n s)) = 0 := ZMod.natCast_self _
  have rLp : ((LpB n s : ℕ) : ZMod (mB n s)) = 2 * (h1B n s : ZMod (mB n s)) + 2 := by rw [eLp]; push_cast; ring
  have ra : ((aB n s : ℕ) : ZMod (mB n s)) = 2 * (hAB n s : ZMod (mB n s)) + 3 := by rw [ea]; push_cast; ring
  have rL : ((LB n s : ℕ) : ZMod (mB n s)) = 2 * (h1B n s : ZMod (mB n s)) + 2 * (hAB n s : ZMod (mB n s)) + 5 := by
    rw [hL, eLp, ea]; push_cast; ring
  have rhL : ((hLB n s : ℕ) : ZMod (mB n s)) = (h1B n s : ZMod (mB n s)) + (hAB n s : ZMod (mB n s)) + 2 := by
    simp only [hLB]; push_cast; ring
  have rM : ((MB n s : ℕ) : ZMod (mB n s)) = -(2 * (hAB n s : ZMod (mB n s)) + 3) := by
    have h : ((MB n s : ℕ) : ZMod (mB n s)) + ((aB n s : ℕ) : ZMod (mB n s)) = 0 := by
      rw [← Nat.cast_add, ← em]; exact h0
    rw [← ra]; linear_combination h
  have ry3 : ((y3B n s : ℕ) : ZMod (mB n s)) = -(2 * (hAB n s : ZMod (mB n s)) + 3) -
      (2 * (h1B n s : ZMod (mB n s)) + 2 * (hAB n s : ZMod (mB n s)) + 5) - (2 * (h1B n s : ZMod (mB n s)) + 2) := by
    rw [← rM, ← rL, ← rLp, eM]; push_cast; ring
  have rU : ((UB n s : ℕ) : ZMod (mB n s)) = -(2 * (hAB n s : ZMod (mB n s)) + 3) -
      (2 * (h1B n s : ZMod (mB n s)) + 2 * (hAB n s : ZMod (mB n s)) + 5) := by
    simp only [UB, Nat.cast_add, ry3, rLp]; ring
  have hkk : ((-(LB n s : ℤ) : ℤ) : ZMod (mB n s)) * ((-(LB n s : ℤ) : ℤ) : ZMod (mB n s)) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (mB n s))) (f_kk n s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, h0, mul_zero] at h
    push_cast; linear_combination h
  have hm3 : 3 ≤ mB n s := by
    have : 16 ≤ (2 * n + 4) * (2 * n + 4) := by nlinarith
    simp only [mB, sq]; omega
  have hkD : ((LB n s : ℕ) : ZMod (mB n s)) = -((-(LB n s : ℤ) : ℤ) : ZMod (mB n s)) := by simp
  refine ft_of_ylist (k := -(LB n s : ℤ)) hm3 hkk 1 1 (by ring) (YB n s) (length_YB n s)
    (cover_YB n s) ?_ ?_
  rotate_left
  · have h := spokes_YB n s
    have h1 : 2 * aB n s ≤ MB n s := by simp only [MB]; rw [hL]; nlinarith
    omega
  -- B_E, ending at x = 0, then the bridge
  unfold YB
  refine zigD_chain _ _ _ _ (Or.inr hkD) ?_
  unfold S2
  rw [ea]
  obtain ⟨r2, hr2⟩ := blkD_head (runB n s) (fun t => (MB n s + t, false)) (fun t => ⟨_, rfl⟩) 0
    (2 * hAB n s + 2) (S3 n s)
  rw [hr2, List.isChain_cons_cons]
  refine ⟨by stpB, ?_⟩
  rw [← hr2]
  refine chain_blkD _ (runB n s) (fun t => (MB n s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 _ ?_ _
  · simp only [runB, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpB
  -- the bridge → B_F
  unfold S3 zevD runB
  obtain ⟨r3, hr3⟩ := blkD_head (zzu (LB n s) (y3B n s)) (fun t => (y3B n s + 2 * t + 1 + LB n s, false))
    (fun t => ⟨_, rfl⟩) 0 (h1B n s) (S4 n s)
  rw [List.singleton_append, hr3, List.isChain_cons_cons]
  refine ⟨by stpB, ?_⟩
  rw [← hr3]
  refine zevD_chain _ _ _ _ (Or.inr hkD) ?_
  -- B_F → B_0
  unfold S4
  obtain ⟨r4, hr4⟩ := blkD_head (colB n s) (fun t => (UB n s + 2 * t + 2, false)) (fun t => ⟨_, rfl⟩) 0
    (hAB n s) (S5 n s)
  rw [hr4, List.isChain_cons_cons]
  refine ⟨by stpB, ?_⟩
  rw [← hr4]
  refine chain_blkD _ (colB n s) (fun t => (UB n s + 2 * t + 2, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 _ ?_ _
  · simp only [colB, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> stpB
  -- B_0 → its last column → B′ → B_G
  unfold S5
  simp only [colB, tailB, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try stpB
  cases n with
  | zero => simp [blk]
  | succ n =>
    obtain ⟨r5, hr5⟩ := zig_head (LB (n + 1) s) (LpB (n + 1) s + (2 * 0 + 1) * LB (n + 1) s) (hLB (n + 1) s)
      ([] ++ blk (bandB (n + 1) s) (0 + 1) n [])
    have e5 : blk (bandB (n + 1) s) 0 (n + 1) [] = (LpB (n + 1) s + (2 * 0 + 1) * LB (n + 1) s, false) :: r5 := by
      simp only [blk, bandB, zig_append]; exact hr5
    rw [e5, List.isChain_cons_cons]
    refine ⟨by stpB, ?_⟩
    rw [← e5]
    refine chain_blk' _ (bandB (n + 1) s) (fun ρ => (LpB (n + 1) s + (2 * ρ + 1) * LB (n + 1) s, false))
      (fun ρ => zig_head _ _ _ _) (fun ρ => ?_) (n + 1) 0 _ (by omega) (fun ρ' _ => ?_)
    · rw [bandB, zig_append]
      refine zig_chain _ _ _ _ (Or.inr hkD) ?_
      simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
      stpB
    · rw [bandB, zig_append]
      exact zig_chain _ _ _ _ (Or.inr hkD) (by simp)

end ClassB

end FTGPU

#print axioms FTGPU.ft_unifB
