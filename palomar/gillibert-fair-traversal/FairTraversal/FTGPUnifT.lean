/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPUnifE
public import FairTraversal.FTGPUnifF

/-!
# Families (T1), (T2) in Lean: a ≡ c (mod 2b) with c = (b + 1)/3 or c = (b − 3)/3 (new)

Row-only rule (D = ∅), m = a² + b², bk ≡ −a (mod m), R = [m − a, m), a = 2sb + c. Write Λ₀ = b + 2sa (chain length
of the short chains), Λ₁ = Λ₀ + a (long chains); chain n (in rim order) starts at (n − 1)Λ₀ + ⌊(n − 1)c/b⌋·a.

* **(T1)** b = 6β + 8 (b ≡ 2 (mod 6), b ≥ 8), c = 2β + 3 = (b + 1)/3, ends (−2, b − c), (−1, c). Here
  k = 3Λ₀ + a (bk + a = 3m, k² + 1 = (36s² + 12s + 10)m). The path is: two descending bands of width Λ₀ against
  N = m − k with the outer R run between them, one column, an ascending band, the a columns crossing R (`colC`), and
  then β triples of ascending bands (Λ₀, Λ₀, Λ₁ against +k) and a last band of Λ₀ − 1 columns.
* **(T2)** b ≡ 0 (mod 6), b ≥ 18, c = (b − 3)/3, gcd(c, b) = 1 (i.e. b ≡ 0, 6 (mod 18)), ends (−2, b − c − 1),
  (−1, c + 1). Case T2a: b = 18j + 18, k = (12j + 11)Λ₀ + (4j + 3)a; case T2b: b = 18j + 24,
  k = (6j + 7)Λ₀ + (2j + 2)a. The path: a descending band, the a columns crossing R (`colE`), a descending band, one
  column, an ascending band, the outer R run, and then ascending bands against ±k in super-blocks of nine (period 6
  in the chain index), and a tail.

The vertex lists were read off the rule's σ/τ path and checked equal to it for every b ≤ 60, s ≤ 4 by
`code/gp/gen3/unif/protoT.py`. Everything is symbolic in (β, s) resp. (j, s): no `decide`, no `native_decide`.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

attribute [local irreducible] stepB emb

/-- `x = 2(ρK) + w` with ρ < n, w < 2K -/
lemma dsplitT (x K n : ℕ) (hK : 0 < K) (hx : x < 2 * (n * K)) :
    ∃ ρ w, ρ < n ∧ w < 2 * K ∧ x = 2 * (ρ * K) + w := dsplit x K n hK hx

/-! ## T1: b = 6β + 8 -/

section T1
variable (β s : ℕ)

def bT1 : ℕ := 6 * β + 8
/-- a = 2sb + (2β + 3) -/
def aT1 : ℕ := 2 * s * bT1 β + 2 * β + 3
/-- a = 2nA + 3 -/
def nAT1 : ℕ := s * bT1 β + β
/-- Λ₀ = 2sa + b = 2hP + 2 -/
def L0T1 : ℕ := 2 * s * aT1 β s + bT1 β
def hPT1 : ℕ := s * aT1 β s + 3 * β + 3
/-- Λ₁ = Λ₀ + a = 2hL + 3 -/
def L1T1 : ℕ := L0T1 β s + aT1 β s
def hLT1 : ℕ := hPT1 β s + nAT1 β s + 1
/-- k = 3Λ₀ + a -/
def kT1 : ℕ := 3 * L0T1 β s + aT1 β s
def mT1 : ℕ := aT1 β s ^ 2 + bT1 β ^ 2
/-- N = m − k -/
def NT1 : ℕ := (6 * β + 5) * L0T1 β s + (2 * β + 2) * aT1 β s
/-- M = m − a -/
def MT1 : ℕ := (6 * β + 8) * L0T1 β s + (2 * β + 2) * aT1 β s
/-- the single column: (2β + 1)k + Λ₀ − 1 -/
def spT1 : ℕ := 2 * (β * kT1 β s) + kT1 β s + 2 * hPT1 β s + 1
def PT1 : ℕ := 2 * (β * kT1 β s) + kT1 β s + 2 * L0T1 β s
def uT1 : ℕ := 3 * L0T1 β s

lemma t1_a : aT1 β s = 2 * nAT1 β s + 3 := by simp only [aT1, nAT1]; ring
lemma t1_L0 : L0T1 β s = 2 * hPT1 β s + 2 := by simp only [L0T1, hPT1, bT1]; ring
lemma t1_L1 : L1T1 β s = 2 * hLT1 β s + 3 := by
  have := t1_a β s; have := t1_L0 β s; simp only [L1T1, hLT1]; omega
lemma t1_m : mT1 β s + L0T1 β s = 2 * (β * kT1 β s) + 3 * kT1 β s := by
  simp only [mT1, kT1, L0T1, aT1, bT1]; ring
lemma t1_N : NT1 β s + L0T1 β s = 2 * (β * kT1 β s) + 2 * kT1 β s := by
  simp only [NT1, kT1]; ring
lemma t1_M : MT1 β s = 2 * (β * kT1 β s) + 2 * kT1 β s + 2 * L0T1 β s := by
  simp only [MT1, kT1]; ring
lemma t1_Nk : mT1 β s = NT1 β s + kT1 β s := by
  simp only [mT1, NT1, kT1, L0T1, aT1, bT1]; ring
lemma t1_Ma : mT1 β s = MT1 β s + aT1 β s := by
  simp only [mT1, MT1, L0T1, aT1, bT1]; ring
lemma t1_kk : kT1 β s ^ 2 + 1 = (36 * s ^ 2 + 12 * s + 10) * mT1 β s := by
  simp only [kT1, mT1, L0T1, aT1, bT1]; ring
lemma t1_bk : bT1 β * kT1 β s + aT1 β s = 3 * mT1 β s := by
  simp only [kT1, mT1, L0T1, aT1, bT1]; ring

/-- one triple: Λ₀ columns at (2t + 1)k (entered low), Λ₀ columns at Λ₀ + 2tk (entered high),
Λ₁ columns at (2t + 1)k + 2Λ₀ (entered low), all against +k -/
def tripT1 (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zevA (kT1 β s) (2 * (t * kT1 β s) + kT1 β s) (hPT1 β s + 1)
    (zup (kT1 β s) (L0T1 β s + 2 * (t * kT1 β s)) (hPT1 β s + 1)
      (zig (kT1 β s) (2 * (t * kT1 β s) + kT1 β s + 2 * L0T1 β s) (hLT1 β s + 1) tl))
def runT1 (t : ℕ) : List (ℕ × Bool) := [(MT1 β s + t, false)]
def jT1 : List (ℕ × Bool) :=
  [(PT1 β s + 2 * (nAT1 β s + 1), false), (PT1 β s + 2 * (nAT1 β s + 1), true),
   (MT1 β s + 2 * (nAT1 β s + 1), true), (uT1 β s + 2 * (nAT1 β s + 1), true),
   (uT1 β s + 2 * (nAT1 β s + 1), false)]
def finT1 : List (ℕ × Bool) := zig (kT1 β s) (2 * (β * kT1 β s) + kT1 β s) (hPT1 β s) []

def T1e : List (ℕ × Bool) := rep (tripT1 β s) 0 β (finT1 β s)
def T1d : List (ℕ × Bool) := blk (colC (PT1 β s) (MT1 β s) (uT1 β s) 0) 0 (nAT1 β s + 1) (jT1 β s ++ T1e β s)
def T1c : List (ℕ × Bool) :=
  c1U (spT1 β s) (kT1 β s) ++ zup (kT1 β s) (L0T1 β s + 2 * (β * kT1 β s)) (hPT1 β s + 1) (T1d β s)
def T1b : List (ℕ × Bool) := zevD (NT1 β s) (2 * L0T1 β s) (hPT1 β s + 1) (T1c β s)
def T1a : List (ℕ × Bool) := blkD (runT1 β s) 0 (aT1 β s) (T1b β s)
/-- **the Hamiltonian path of family (T1), b = 6β + 8** -/
def YT1 : List (ℕ × Bool) := zerD (NT1 β s) 0 (hPT1 β s + 1) (T1a β s)

lemma tripT1_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ tripT1 β s t tl :=
  zevA_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zig_mem_tl _ _ _ _ h))

lemma t1mA {x : ℕ × Bool} (hx : x ∈ T1a β s) : x ∈ YT1 β s := zerD_mem_tl _ _ _ _ hx
lemma t1mRun (t : ℕ) (ht : t < aT1 β s) : (MT1 β s + t, false) ∈ YT1 β s :=
  t1mA β s (mem_blkD _ 0 _ t (by simp [runT1]) _ ht)
lemma t1mB {x : ℕ × Bool} (hx : x ∈ T1b β s) : x ∈ YT1 β s := t1mA β s (mem_blkD_tl _ _ _ hx _)
lemma t1mC {x : ℕ × Bool} (hx : x ∈ T1c β s) : x ∈ YT1 β s := t1mB β s (zevD_mem_tl _ _ _ _ hx)
lemma t1mD {x : ℕ × Bool} (hx : x ∈ T1d β s) : x ∈ YT1 β s :=
  t1mC β s (List.mem_append_right _ (zup_mem_tl _ _ _ _ hx))
lemma t1mJ {x : ℕ × Bool} (hx : x ∈ jT1 β s) : x ∈ YT1 β s :=
  t1mD β s (mem_blk_tl _ _ _ _ (List.mem_append_left _ hx))
lemma t1mE {x : ℕ × Bool} (hx : x ∈ T1e β s) : x ∈ YT1 β s :=
  t1mD β s (mem_blk_tl _ _ _ _ (List.mem_append_right _ hx))
lemma t1mTrip {x : ℕ × Bool} (ρ : ℕ) (hρ : ρ < β) (hx : ∀ tl, x ∈ tripT1 β s ρ tl) : x ∈ YT1 β s :=
  t1mE β s (mem_rep (tripT1 β s) (tripT1_tl β s) ρ hx β 0 _ (by omega) (by omega))
lemma t1mFin {x : ℕ × Bool} (hx : x ∈ finT1 β s) : x ∈ YT1 β s :=
  t1mE β s (mem_rep_tl (tripT1 β s) (tripT1_tl β s) _ _ _ hx)

/-- the bands at Λ₀ + 2tk (t ≤ β), against +k -/
lemma t1mZup (t : ℕ) (ht : t ≤ β) (w : ℕ) (hw : w < L0T1 β s) (c : Bool) :
    (L0T1 β s + 2 * (t * kT1 β s) + w, c) ∈ YT1 β s ∧
      (L0T1 β s + 2 * (t * kT1 β s) + w + kT1 β s, c) ∈ YT1 β s := by
  have := t1_L0 β s
  rcases Nat.lt_or_ge t β with h | h
  · exact ⟨t1mTrip β s t h (fun tl => zevA_mem_tl _ _ _ _ (zup_mem _ _ _ _ _ c (by omega) (by omega)).1),
      t1mTrip β s t h (fun tl => zevA_mem_tl _ _ _ _ (zup_mem _ _ _ _ _ c (by omega) (by omega)).2)⟩
  · obtain rfl : β = t := by omega
    exact ⟨t1mC β s (List.mem_append_right _ (zup_mem _ _ _ _ _ c (by omega) (by omega)).1),
      t1mC β s (List.mem_append_right _ (zup_mem _ _ _ _ _ c (by omega) (by omega)).2)⟩

/-- the bands at (2t + 1)k (t < β, width Λ₀; t = β, width Λ₀ − 1 and the single column) -/
lemma t1mZevA (t : ℕ) (ht : t ≤ β) (w : ℕ) (hw : w < L0T1 β s) (c : Bool) :
    (2 * (t * kT1 β s) + kT1 β s + w, c) ∈ YT1 β s ∧
      (2 * (t * kT1 β s) + kT1 β s + w + kT1 β s, c) ∈ YT1 β s := by
  have := t1_L0 β s
  rcases Nat.lt_or_ge t β with h | h
  · exact ⟨t1mTrip β s t h (fun tl => (zevA_mem _ _ _ _ _ c (by omega) (by omega)).1),
      t1mTrip β s t h (fun tl => (zevA_mem _ _ _ _ _ c (by omega) (by omega)).2)⟩
  · obtain rfl : β = t := by omega
    rcases Nat.lt_or_ge w (L0T1 β s - 1) with h' | h'
    · exact ⟨t1mFin β s (zig_mem _ _ _ _ _ c (by omega) (by omega)).1,
        t1mFin β s (zig_mem _ _ _ _ _ c (by omega) (by omega)).2⟩
    · have e : 2 * (β * kT1 β s) + kT1 β s + w = spT1 β s := by simp only [spT1]; omega
      rw [e]
      exact ⟨t1mC β s (List.mem_append_left _ (c1U_mem _ _ c).1),
        t1mC β s (List.mem_append_left _ (c1U_mem _ _ c).2)⟩

/-- the bands at (2t + 1)k + 2Λ₀ (t < β), width Λ₁ -/
lemma t1mZig (t : ℕ) (ht : t < β) (w : ℕ) (hw : w < L1T1 β s) (c : Bool) :
    (2 * (t * kT1 β s) + kT1 β s + 2 * L0T1 β s + w, c) ∈ YT1 β s ∧
      (2 * (t * kT1 β s) + kT1 β s + 2 * L0T1 β s + w + kT1 β s, c) ∈ YT1 β s := by
  have := t1_L1 β s
  exact ⟨t1mTrip β s t ht (fun tl => zevA_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _
      (zig_mem _ _ _ _ _ c (by omega) (by omega)).1)),
    t1mTrip β s t ht (fun tl => zevA_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _
      (zig_mem _ _ _ _ _ c (by omega) (by omega)).2))⟩

lemma cover_YT1 : ∀ y < mT1 β s, ∀ c, (y, c) ∈ YT1 β s := by
  intro y hy c
  have := t1_a β s; have := t1_L0 β s; have := t1_L1 β s; have := t1_m β s; have := t1_N β s
  have := t1_M β s; have := t1_Ma β s
  have hL1 : L1T1 β s = L0T1 β s + aT1 β s := rfl
  have hk : kT1 β s = 3 * L0T1 β s + aT1 β s := rfl
  have : PT1 β s = 2 * (β * kT1 β s) + kT1 β s + 2 * L0T1 β s := rfl
  have : uT1 β s = 3 * L0T1 β s := rfl
  -- [0, Λ₀): the first band (lower cells)
  rcases Nat.lt_or_ge y (L0T1 β s) with i1 | i1
  · exact (zerD_mem _ 0 _ _ y c (by omega) (by omega)).1
  -- [Λ₀, 2Λ₀): the band at Λ₀ (t = 0)
  rcases Nat.lt_or_ge y (2 * L0T1 β s) with i2 | i2
  · have h := (t1mZup β s 0 (by omega) (y - L0T1 β s) (by omega) c).1
    rwa [show L0T1 β s + 2 * (0 * kT1 β s) + (y - L0T1 β s) = y by simp only [zero_mul, mul_zero, add_zero]; omega] at h
  -- [2Λ₀, 3Λ₀): the third band (lower cells)
  rcases Nat.lt_or_ge y (3 * L0T1 β s) with i3 | i3
  · exact t1mB β s (zevD_mem _ _ _ _ y c (by omega) (by omega)).1
  -- [3Λ₀, k): the R-crossing columns, u side
  rcases Nat.lt_or_ge y (kT1 β s) with i4 | i4
  · rcases Nat.lt_or_ge y (uT1 β s + 2 * (nAT1 β s + 1)) with i5 | i5
    · obtain ⟨x, rfl⟩ : ∃ x, y = uT1 β s + 0 + x := ⟨y - uT1 β s, by omega⟩
      exact t1mD β s (colC_mem _ _ _ 0 _ _ x (by omega) c).2.1
    · obtain rfl : y = uT1 β s + 2 * (nAT1 β s + 1) := by omega
      exact t1mJ β s (by cases c <;> simp [jT1])
  -- [k, (2β + 1)k): the triples
  rcases Nat.lt_or_ge y (2 * (β * kT1 β s) + kT1 β s) with i6 | i6
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplitT (y - kT1 β s) (kT1 β s) β (by omega) (by omega)
    rcases Nat.lt_or_ge w (L0T1 β s) with j1 | j1
    · have h := (t1mZevA β s ρ (by omega) w j1 c).1
      rwa [show 2 * (ρ * kT1 β s) + kT1 β s + w = y by omega] at h
    rcases Nat.lt_or_ge w (2 * L0T1 β s) with j2 | j2
    · have h := (t1mZup β s ρ (by omega) (w - L0T1 β s) (by omega) c).2
      rwa [show L0T1 β s + 2 * (ρ * kT1 β s) + (w - L0T1 β s) + kT1 β s = y by omega] at h
    rcases Nat.lt_or_ge w (kT1 β s) with j3 | j3
    · have h := (t1mZig β s ρ hρ (w - 2 * L0T1 β s) (by omega) c).1
      rwa [show 2 * (ρ * kT1 β s) + kT1 β s + 2 * L0T1 β s + (w - 2 * L0T1 β s) = y by omega] at h
    rcases Nat.lt_or_ge w (kT1 β s + L0T1 β s) with j4 | j4
    · have h := (t1mZevA β s ρ (by omega) (w - kT1 β s) (by omega) c).2
      rwa [show 2 * (ρ * kT1 β s) + kT1 β s + (w - kT1 β s) + kT1 β s = y by omega] at h
    rcases Nat.lt_or_ge w (kT1 β s + 2 * L0T1 β s) with j5 | j5
    · have e : (ρ + 1) * kT1 β s = ρ * kT1 β s + kT1 β s := by ring
      have h := (t1mZup β s (ρ + 1) (by omega) (w - kT1 β s - L0T1 β s) (by omega) c).1
      rwa [show L0T1 β s + 2 * ((ρ + 1) * kT1 β s) + (w - kT1 β s - L0T1 β s) = y by omega] at h
    · have h := (t1mZig β s ρ hρ (w - kT1 β s - 2 * L0T1 β s) (by omega) c).2
      rwa [show 2 * (ρ * kT1 β s) + kT1 β s + 2 * L0T1 β s + (w - kT1 β s - 2 * L0T1 β s) + kT1 β s = y
        by omega] at h
  -- [(2β + 1)k, (2β + 2)k)
  rcases Nat.lt_or_ge y (2 * (β * kT1 β s) + kT1 β s + L0T1 β s) with i7 | i7
  · have h := (t1mZevA β s β le_rfl (y - (2 * (β * kT1 β s) + kT1 β s)) (by omega) c).1
    rwa [show 2 * (β * kT1 β s) + kT1 β s + (y - (2 * (β * kT1 β s) + kT1 β s)) = y by omega] at h
  rcases Nat.lt_or_ge y (2 * (β * kT1 β s) + kT1 β s + 2 * L0T1 β s) with i8 | i8
  · have h := (t1mZup β s β le_rfl (y - (2 * (β * kT1 β s) + kT1 β s + L0T1 β s)) (by omega) c).2
    rwa [show L0T1 β s + 2 * (β * kT1 β s) + (y - (2 * (β * kT1 β s) + kT1 β s + L0T1 β s)) + kT1 β s = y
      by omega] at h
  rcases Nat.lt_or_ge y (PT1 β s + 2 * (nAT1 β s + 1)) with i9 | i9
  · obtain ⟨x, rfl⟩ : ∃ x, y = PT1 β s + 0 + x := ⟨y - PT1 β s, by omega⟩
    exact t1mD β s (colC_mem _ _ _ 0 _ _ x (by omega) c).1
  rcases Nat.lt_or_ge y (PT1 β s + 2 * (nAT1 β s + 1) + 1) with i10 | i10
  · obtain rfl : y = PT1 β s + 2 * (nAT1 β s + 1) := by omega
    exact t1mJ β s (by cases c <;> simp [jT1])
  -- the first band (upper cells)
  rcases Nat.lt_or_ge y (2 * (β * kT1 β s) + 2 * kT1 β s) with i11 | i11
  · have h := (zerD_mem (NT1 β s) 0 (hPT1 β s + 1) (T1a β s) (y - NT1 β s) c (by omega) (by omega)).2
    rwa [show y - NT1 β s + NT1 β s = y by omega] at h
  -- [(2β + 2)k, M)
  rcases Nat.lt_or_ge y (2 * (β * kT1 β s) + 2 * kT1 β s + L0T1 β s) with i12 | i12
  · have h := (t1mZevA β s β le_rfl (y - (2 * (β * kT1 β s) + 2 * kT1 β s)) (by omega) c).2
    rwa [show 2 * (β * kT1 β s) + kT1 β s + (y - (2 * (β * kT1 β s) + 2 * kT1 β s)) + kT1 β s = y
      by omega] at h
  rcases Nat.lt_or_ge y (MT1 β s) with i13 | i13
  · have h := (zevD_mem (NT1 β s) (2 * L0T1 β s) (hPT1 β s + 1) (T1c β s) (y - NT1 β s) c (by omega)
      (by omega)).2
    rw [show y - NT1 β s + NT1 β s = y by omega] at h
    exact t1mB β s h
  -- R = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MT1 β s + t := ⟨y - MT1 β s, by omega⟩
    exact t1mRun β s t (by omega)
  rcases Nat.lt_or_ge y (MT1 β s + 2 * (nAT1 β s + 1)) with i14 | i14
  · obtain ⟨x, rfl⟩ : ∃ x, y = MT1 β s + 0 + x := ⟨y - MT1 β s, by omega⟩
    exact t1mD β s (colC_mem _ _ _ 0 _ _ x (by omega) true).2.2
  obtain rfl : y = MT1 β s + 2 * (nAT1 β s + 1) := by omega
  exact t1mJ β s (by simp [jT1])

lemma tripT1_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (tripT1 β s t tl).length = (16 * (hPT1 β s + 1) + 8 * (hLT1 β s + 1) + 4) + tl.length := by
  simp only [tripT1, zevA_length, zup_length, zig_length]; ring

lemma length_YT1 : (YT1 β s).length = 2 * mT1 β s := by
  simp only [YT1, T1a, T1b, T1c, T1d, T1e, finT1, jT1, zerD_length, zevD_length, zup_length, zig_length,
    length_blkD (runT1 β s) 1 (fun t => by simp [runT1]), colC_length, List.length_append, c1U_length,
    length_rep (tripT1 β s) _ (tripT1_length β s), List.length_cons, List.length_nil]
  simp only [mT1, hPT1, hLT1, nAT1, aT1, bT1]; ring

lemma tripT1_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (8 * (hPT1 β s + 1) + 4 * (hLT1 β s + 1) + 2) + scN tl ≤ scN (tripT1 β s t tl) := by
  have h3 := zig_scN (kT1 β s) (2 * (t * kT1 β s) + kT1 β s + 2 * L0T1 β s) (hLT1 β s + 1) tl
  have h2 := zup_scN (kT1 β s) (L0T1 β s + 2 * (t * kT1 β s)) (hPT1 β s + 1)
    (zig (kT1 β s) (2 * (t * kT1 β s) + kT1 β s + 2 * L0T1 β s) (hLT1 β s + 1) tl)
  have h1 := zevA_scN (kT1 β s) (2 * (t * kT1 β s) + kT1 β s) (hPT1 β s + 1)
    (zup (kT1 β s) (L0T1 β s + 2 * (t * kT1 β s)) (hPT1 β s + 1)
      (zig (kT1 β s) (2 * (t * kT1 β s) + kT1 β s + 2 * L0T1 β s) (hLT1 β s + 1) tl))
  unfold tripT1; omega

lemma spokes_YT1 : 2 * mT1 β s ≤ 3 * scN (YT1 β s) + 1 := by
  have h1 := zerD_scN (NT1 β s) 0 (hPT1 β s + 1) (T1a β s)
  have h2 := scN_blkD (runT1 β s) 0 (fun _ => Nat.zero_le _) 0 (T1b β s) (aT1 β s)
  have h3 := zevD_scN (NT1 β s) (2 * L0T1 β s) (hPT1 β s + 1) (T1c β s)
  have h4 := scN_c1U (spT1 β s) (kT1 β s) (zup (kT1 β s) (L0T1 β s + 2 * (β * kT1 β s)) (hPT1 β s + 1) (T1d β s))
  have h5 := zup_scN (kT1 β s) (L0T1 β s + 2 * (β * kT1 β s)) (hPT1 β s + 1) (T1d β s)
  have h6 := colC_scN (PT1 β s) (MT1 β s) (uT1 β s) 0 (nAT1 β s + 1) (jT1 β s ++ T1e β s)
  have h7 := scN_append (jT1 β s) (T1e β s)
  have h8 : scN (jT1 β s) = 2 := by simp [jT1, scN]
  have h9 := scN_rep (tripT1 β s) _ (tripT1_scN β s) β 0 (finT1 β s)
  have h10 := zig_scN (kT1 β s) (2 * (β * kT1 β s) + kT1 β s) (hPT1 β s) []
  have eS : 4 * (hPT1 β s + 1) + 0 + 4 * (hPT1 β s + 1) + 2 + 4 * (hPT1 β s + 1) + 4 * (nAT1 β s + 1) + 2 +
      β * (8 * (hPT1 β s + 1) + 4 * (hLT1 β s + 1) + 2) + (4 * hPT1 β s + 2) + aT1 β s = mT1 β s := by
    simp only [mT1, hPT1, hLT1, nAT1, aT1, bT1]; ring
  have ea := t1_a β s
  have h3a : 3 * aT1 β s ≤ mT1 β s := by
    have : 3 ≤ aT1 β s := by omega
    simp only [mT1]; nlinarith
  simp only [YT1, T1a, T1b, T1c, T1d, T1e, finT1, mul_zero] at *
  omega

set_option hygiene false in
/-- a polynomial identity mod m in (β, s, t) -/
local macro "zT1" : tactic => `(tactic| ((simp only [bT1, aT1, nAT1, L0T1, hPT1, L1T1, hLT1, kT1, NT1, MT1,
    spT1, PT1, uT1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_pow]) <;>
  first | ring1 | linear_combination h0 | linear_combination -h0))

set_option hygiene false in
/-- one step of the (T1) path -/
local macro "sT1" : tactic => `(tactic| (try beta_reduce) <;> first
  | (apply eOO; zT1)
  | (apply eOOn; zT1)
  | (apply sIp hDk; zT1)
  | (apply sIm hDk; zT1)
  | (apply sIp hDN; zT1)
  | (apply sIm hDN; zT1)
  | exact eOI _
  | exact eIO _)

open Classical in
/-- **Family (T1), b = 6β + 8, in Lean**: for b = 6β + 8, a = 2sb + 2β + 3, m = a² + b² and k = 3Λ₀ + a,
Λ₀ = b + 2sa (so bk + a = 3m), GP(m, k) has Fair Traversal. -/
theorem ft_unifT1 {m : ℕ} [NeZero m] (hm : m = mT1 β s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (kT1 β s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (kT1 β s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have hm0 : ((mT1 β s : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  have h0 := hm0
  simp only [mT1, bT1, aT1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h0
  have hDk : ((kT1 β s : ℕ) : ZMod m) = (((kT1 β s : ℕ) : ℤ) : ZMod m) ∨
      ((kT1 β s : ℕ) : ZMod m) = -(((kT1 β s : ℕ) : ℤ) : ZMod m) := Or.inl (Int.cast_natCast _).symm
  have hDN : ((NT1 β s : ℕ) : ZMod m) = (((kT1 β s : ℕ) : ℤ) : ZMod m) ∨
      ((NT1 β s : ℕ) : ZMod m) = -(((kT1 β s : ℕ) : ℤ) : ZMod m) := Or.inr (by
    rw [Int.cast_natCast]
    have h := congrArg (fun x : ℕ => (x : ZMod m)) (t1_Nk β s)
    simp only [Nat.cast_add, hm0] at h
    linear_combination -h)
  have hkk : (((kT1 β s : ℕ) : ℤ) : ZMod m) * (((kT1 β s : ℕ) : ℤ) : ZMod m) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) (t1_kk β s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, hm0, mul_zero] at h
    rw [Int.cast_natCast]; linear_combination h
  have hm3 : 3 ≤ m := by
    have : 3 ≤ bT1 β ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ bT1 β by simp only [bT1]; omega) 2)
    rw [hm, mT1]; exact le_trans this (Nat.le_add_left _ _)
  refine ft_of_ylist (k := ((kT1 β s : ℕ) : ℤ)) hm3 hkk 1 1 (by ring) (YT1 β s) (by rw [hm]; exact length_YT1 β s)
    (by rw [hm]; exact cover_YT1 β s) ?_ (by rw [hm]; exact spokes_YT1 β s)
  -- the triples
  have hc : ∀ t tl, List.IsChain (fun a b => stepB m ((kT1 β s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((2 * (t * kT1 β s) + kT1 β s + 2 * L0T1 β s + 2 * (hLT1 β s + 1) + kT1 β s, false) :: tl) →
      List.IsChain (fun a b => stepB m ((kT1 β s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (tripT1 β s t tl) := by
    intro t tl h
    unfold tripT1
    refine zevA_chain _ _ _ _ hDk ?_
    refine jn (zup_head _ _ _ _) (by sT1) (zup_chain _ _ _ _ hDk ?_)
    exact jn (zig_head _ _ _ _) (by sT1) (zig_chain _ _ _ _ hDk h)
  have hfin : ∃ r, finT1 β s = (2 * ((0 + β) * kT1 β s) + kT1 β s + 2 * 0, false) :: r := by
    obtain ⟨r, hr⟩ := zig_head (kT1 β s) (2 * (β * kT1 β s) + kT1 β s) (hPT1 β s) []
    exact ⟨r, by rw [zero_add, mul_zero, add_zero]; exact hr⟩
  have hE : List.IsChain (fun a b => stepB m ((kT1 β s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (T1e β s) := by
    unfold T1e
    refine rep_chain0 _ (tripT1 β s) (fun t => (2 * (t * kT1 β s) + kT1 β s + 2 * 0, false))
      (fun t => (2 * (t * kT1 β s) + kT1 β s + 2 * L0T1 β s + 2 * (hLT1 β s + 1) + kT1 β s, false))
      (fun t tl => zevA_head _ _ _ _) hc (fun t => by sT1) β 0 _ hfin ?_
    exact zig_chain _ _ _ _ hDk (List.isChain_singleton _)
  have hE0 : ∃ r, T1e β s = (2 * (0 * kT1 β s) + kT1 β s + 2 * 0, false) :: r := by
    obtain ⟨r, hr⟩ := rep_head0 (tripT1 β s) (fun t => (2 * (t * kT1 β s) + kT1 β s + 2 * 0, false))
      (fun t tl => zevA_head _ _ _ _) β 0 (finT1 β s) hfin
    exact ⟨r, hr⟩
  unfold YT1
  refine zerD_chain _ _ _ _ hDN ?_
  unfold T1a
  rw [show aT1 β s = (2 * nAT1 β s + 2) + 1 by rw [t1_a]]
  refine jn (blkD_head (runT1 β s) (fun t => (MT1 β s + t, false)) (fun t => ⟨_, rfl⟩) 0 _ _) (by sT1) ?_
  refine chain_blkD _ (runT1 β s) (fun t => (MT1 β s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 _ ?_ _
  · simp only [runT1, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    sT1
  simp only [runT1, List.cons_append, List.nil_append]
  unfold T1b
  refine jn (zevD_head _ _ _ _) (by sT1) (zevD_chain _ _ _ _ hDN ?_)
  unfold T1c
  refine jn (c1U_head _ _ _) (by sT1) (c1U_chain _ _ _ hDk ?_)
  refine jn (zup_head _ _ _ _) (by sT1) (zup_chain _ _ _ _ hDk ?_)
  unfold T1d
  refine jn (colC_head _ _ _ _ _ _) (by sT1) (colC_chain _ _ _ _ _ _ _ hDk (by zT1) (by zT1) ?_)
  simp only [jT1, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨by sT1, by sT1, by sT1, by sT1, by sT1, ?_⟩
  obtain ⟨r, hr⟩ := hE0
  rw [hr, List.isChain_cons_cons]
  exact ⟨by sT1, hr ▸ hE⟩

/-- **Family (T1) for every k with bk ≡ −a**: b ≥ 8, b ≡ 2 (mod 6), a ≡ (b + 1)/3 (mod 2b) -/
theorem ft_unifT1_core {m : ℕ} [NeZero m] (a b : ℕ) (k : ℤ) (hb : 8 ≤ b) (hb6 : b % 6 = 2)
    (ha : a % (2 * b) = (b + 1) / 3) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (u v : Fin r → ZMod m × Bool) (P : ∀ i, (gp m k).Walk (u i) (v i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m k).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  obtain ⟨β, rfl⟩ : ∃ β, b = 6 * β + 8 := ⟨(b - 8) / 6, by omega⟩
  have hdm := Nat.div_add_mod a (2 * (6 * β + 8))
  generalize a / (2 * (6 * β + 8)) = s at hdm
  rw [ha, show (6 * β + 8 + 1) / 3 = 2 * β + 3 by omega] at hdm
  obtain rfl : a = aT1 β s := by simp only [aT1, bT1]; rw [← hdm]; ring
  have hm' : m = mT1 β s := hm
  have h0 : ((mT1 β s : ℕ) : ZMod m) = 0 := by rw [← hm']; exact ZMod.natCast_self m
  have hk' : (((6 * β + 8 : ℕ) : ℤ) * k + ((aT1 β s : ℕ) : ℤ) : ZMod m) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
    push_cast at this ⊢; exact this
  have hkm : ((k : ℤ) : ZMod m) = (((kT1 β s : ℕ) : ℤ) : ZMod m) := by
    simp only [mT1, kT1, L0T1, aT1, bT1] at h0 hk' ⊢
    push_cast at h0 hk' ⊢
    linear_combination (-3 * (3 * (2 * (s : ZMod m) * (2 * (s : ZMod m) * (6 * (β : ZMod m) + 8) +
      2 * (β : ZMod m) + 3) + (6 * (β : ZMod m) + 8)) + (2 * (s : ZMod m) * (6 * (β : ZMod m) + 8) +
      2 * (β : ZMod m) + 3)) - 6 * (s : ZMod m) - 1) * hk' + (9 * (k : ZMod m) + 18 * (s : ZMod m) + 3) * h0
  rw [gp_castF m k _ hkm]
  exact ft_unifT1 β s hm'

end T1

/-! ## T2a: b = 18j + 18 -/

/-- the upper cell of a column, from the lower one -/
lemma memUp {l : List (ℕ × Bool)} {D y : ℕ} {c : Bool} (hD : D ≤ y) (h : (y - D + D, c) ∈ l) : (y, c) ∈ l := by
  rwa [Nat.sub_add_cancel hD] at h

lemma three_unitT (m a b : ℕ) (hb3 : b % 3 = 0) (ha3 : a % 3 ≠ 0) (hm : m = a ^ 2 + b ^ 2) :
    IsUnit ((3 : ℕ) : ZMod m) := by
  rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h3
  have e : (a ^ 2 + b ^ 2) % 3 = ((a % 3) ^ 2 + (b % 3) ^ 2) % 3 := by simp [Nat.add_mod, Nat.pow_mod]
  have key : ((a % 3) ^ 2 + (b % 3) ^ 2) % 3 = 0 := by rw [← e, ← hm]; omega
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h1 | h1 <;> simp [h1, hb3] at key

section T2a
variable (j s : ℕ)

def bTa : ℕ := 18 * j + 18
/-- a = 2sb + (6j + 5) -/
def aTa : ℕ := 2 * s * bTa j + 6 * j + 5
def nATa : ℕ := s * bTa j + 3 * j + 1
/-- Λ₀ = 2sa + b = 2hP + 2 -/
def L0Ta : ℕ := 2 * s * aTa j s + bTa j
def hPTa : ℕ := s * aTa j s + 9 * j + 8
def L1Ta : ℕ := L0Ta j s + aTa j s
def hLTa : ℕ := hPTa j s + nATa j s + 1
/-- the half period (three chains) -/
def QTa : ℕ := 3 * L0Ta j s + aTa j s
def mTa : ℕ := aTa j s ^ 2 + bTa j ^ 2
/-- k = (12j + 11)Λ₀ + (4j + 3)a -/
def KTa : ℕ := 4 * (j * QTa j s) + 11 * L0Ta j s + 3 * aTa j s
/-- N = m − k -/
def NTa : ℕ := 2 * (j * QTa j s) + 7 * L0Ta j s + 2 * aTa j s
def MTa : ℕ := 6 * (j * QTa j s) + 18 * L0Ta j s + 4 * aTa j s
def PETa : ℕ := 2 * (j * QTa j s) + 7 * L0Ta j s + aTa j s
def UETa : ℕ := 4 * (j * QTa j s) + 11 * L0Ta j s + 2 * aTa j s
def sgTa : ℕ := 2 * (j * QTa j s) + 5 * L0Ta j s + aTa j s + 2 * hPTa j s + 1
def p1Ta : ℕ := 2 * (j * QTa j s) + 4 * L0Ta j s + aTa j s
def p3Ta : ℕ := 2 * (j * QTa j s) + 6 * L0Ta j s + aTa j s
def p5Ta : ℕ := 4 * (j * QTa j s) + 10 * L0Ta j s + 2 * aTa j s

lemma ta_a : aTa j s = 2 * nATa j s + 3 := by simp only [aTa, nATa, bTa]; ring
lemma ta_L0 : L0Ta j s = 2 * hPTa j s + 2 := by simp only [L0Ta, hPTa, bTa]; ring
lemma ta_L1 : L1Ta j s = 2 * hLTa j s + 3 := by
  have := ta_a j s; have := ta_L0 j s; simp only [L1Ta, hLTa]; omega
lemma ta_m : mTa j s = KTa j s + NTa j s := by
  simp only [mTa, KTa, NTa, QTa, L0Ta, aTa, bTa]; ring
lemma ta_Ma : mTa j s = MTa j s + aTa j s := by
  simp only [mTa, MTa, QTa, L0Ta, aTa, bTa]; ring
lemma ta_kk : KTa j s ^ 2 + 1 = (576 * j ^ 2 * s ^ 2 + 192 * j ^ 2 * s + 160 * j ^ 2 + 1056 * j * s ^ 2 +
    320 * j * s + 288 * j + 484 * s ^ 2 + 132 * s + 130) * mTa j s := by
  simp only [mTa, KTa, QTa, L0Ta, aTa, bTa]; ring

/-- s3(t): chains 2 + 6t (+k), 3 + 6t (+N), 4 + 6t (+k, long) -/
def s3Ta (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zevA (KTa j s) (L0Ta j s + 2 * (t * QTa j s)) (hPTa j s + 1)
    (zevA (NTa j s) (2 * L0Ta j s + 2 * (t * QTa j s)) (hPTa j s + 1)
      (zig (KTa j s) (3 * L0Ta j s + 2 * (t * QTa j s)) (hLTa j s + 1) tl))
/-- s1(t): chains 6j + 9 + 6t (+N), 6 + 6t (+k), 6j + 11 + 6t (+N, long), all entered high -/
def s1Ta (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zup (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 8 * L0Ta j s + 2 * aTa j s) (hPTa j s + 1)
    (zup (KTa j s) (2 * (t * QTa j s) + 5 * L0Ta j s + aTa j s) (hPTa j s + 1)
      (zigU (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 10 * L0Ta j s + 2 * aTa j s) (hLTa j s + 1) tl))
/-- s2(t): chains 5 + 6t (+N), 6j + 13 + 6t (+N), 7 + 6t (+N, long) -/
def s2Ta (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zup (NTa j s) (2 * (t * QTa j s) + 4 * L0Ta j s + aTa j s) (hPTa j s + 1)
    (zevA (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 12 * L0Ta j s + 3 * aTa j s) (hPTa j s + 1)
      (zigU (NTa j s) (2 * (t * QTa j s) + 6 * L0Ta j s + aTa j s) (hLTa j s + 1) tl))
/-- the super-block: nine bands -/
def sbTa (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) := s1Ta j s t (s2Ta j s t (s3Ta j s (t + 1) tl))
def tailTa : List (ℕ × Bool) :=
  zup (NTa j s) (2 * (j * QTa j s) + 2 * (j * QTa j s) + 8 * L0Ta j s + 2 * aTa j s) (hPTa j s + 1)
    (zigU (KTa j s) (2 * (j * QTa j s) + 5 * L0Ta j s + aTa j s) (hPTa j s) [])
def runTa (t : ℕ) : List (ℕ × Bool) := [(MTa j s + t, false)]
def jTa : List (ℕ × Bool) :=
  [(UETa j s + 2 * (nATa j s + 1), false), (UETa j s + 2 * (nATa j s + 1), true),
   (MTa j s + 2 * (nATa j s + 1), true), (PETa j s + 2 * (nATa j s + 1), true),
   (PETa j s + 2 * (nATa j s + 1), false)]

def Ta6 : List (ℕ × Bool) := rep (sbTa j s) 0 j (tailTa j s)
def Ta5 : List (ℕ × Bool) := zevA (NTa j s) 0 (hPTa j s + 1) (s3Ta j s 0 (Ta6 j s))
def Ta4 : List (ℕ × Bool) := blk (runTa j s) 0 (aTa j s) (Ta5 j s)
def Ta3 : List (ℕ × Bool) :=
  zerD (NTa j s) (p3Ta j s) (hPTa j s + 1) (c1L (sgTa j s) (KTa j s) ++ zup (NTa j s) (p5Ta j s) (hPTa j s + 1) (Ta4 j s))
def Ta2 : List (ℕ × Bool) := blkD (colE (PETa j s) (MTa j s) (UETa j s) 0) 0 (nATa j s + 1) (Ta3 j s)
/-- **the Hamiltonian path of family (T2), b = 18j + 18** -/
def YTa : List (ℕ × Bool) := zevD (NTa j s) (p1Ta j s) (hPTa j s + 1) (jTa j s ++ Ta2 j s)

lemma s3Ta_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ s3Ta j s t tl :=
  zevA_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zig_mem_tl _ _ _ _ h))
lemma s1Ta_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ s1Ta j s t tl :=
  zup_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _ h))
lemma s2Ta_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ s2Ta j s t tl :=
  zup_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _ h))
lemma sbTa_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ sbTa j s t tl :=
  s1Ta_tl j s _ _ _ (s2Ta_tl j s _ _ _ (s3Ta_tl j s _ _ _ h))

lemma taM2 {x : ℕ × Bool} (hx : x ∈ Ta2 j s) : x ∈ YTa j s :=
  zevD_mem_tl _ _ _ _ (List.mem_append_right _ hx)
lemma taMj {x : ℕ × Bool} (hx : x ∈ jTa j s) : x ∈ YTa j s :=
  zevD_mem_tl _ _ _ _ (List.mem_append_left _ hx)
lemma taM3 {x : ℕ × Bool} (hx : x ∈ Ta3 j s) : x ∈ YTa j s := taM2 j s (mem_blkD_tl _ _ _ hx _)
lemma taMc {x : ℕ × Bool} (hx : x ∈ c1L (sgTa j s) (KTa j s)) : x ∈ YTa j s :=
  taM3 j s (zerD_mem_tl _ _ _ _ (List.mem_append_left _ hx))
lemma taM4 {x : ℕ × Bool} (hx : x ∈ Ta4 j s) : x ∈ YTa j s :=
  taM3 j s (zerD_mem_tl _ _ _ _ (List.mem_append_right _ (zup_mem_tl _ _ _ _ hx)))
lemma taMRun (t : ℕ) (ht : t < aTa j s) : (MTa j s + t, false) ∈ YTa j s :=
  taM4 j s (mem_blk _ _ 0 _ t ht (by simp [runTa]))
lemma taM5 {x : ℕ × Bool} (hx : x ∈ Ta5 j s) : x ∈ YTa j s := taM4 j s (mem_blk_tl _ _ _ _ hx)
lemma taM6 {x : ℕ × Bool} (hx : x ∈ Ta6 j s) : x ∈ YTa j s :=
  taM5 j s (zevA_mem_tl _ _ _ _ (s3Ta_tl j s _ _ _ hx))
lemma taMsb {x : ℕ × Bool} (ρ : ℕ) (hρ : ρ < j) (hx : ∀ tl, x ∈ sbTa j s ρ tl) : x ∈ YTa j s :=
  taM6 j s (mem_rep (sbTa j s) (sbTa_tl j s) ρ hx j 0 _ (by omega) (by omega))
lemma taMtail {x : ℕ × Bool} (hx : x ∈ tailTa j s) : x ∈ YTa j s :=
  taM6 j s (mem_rep_tl (sbTa j s) (sbTa_tl j s) _ _ _ hx)
lemma taS3 {x : ℕ × Bool} (t : ℕ) (ht : t ≤ j) (hx : ∀ tl, x ∈ s3Ta j s t tl) : x ∈ YTa j s := by
  rcases Nat.eq_zero_or_pos t with rfl | h
  · exact taM5 j s (zevA_mem_tl _ _ _ _ (hx _))
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact taMsb j s t' (by omega) (fun tl => s1Ta_tl j s _ _ _ (s2Ta_tl j s _ _ _ (hx _)))
lemma taS1 {x : ℕ × Bool} (t : ℕ) (ht : t < j) (hx : ∀ tl, x ∈ s1Ta j s t tl) : x ∈ YTa j s :=
  taMsb j s t ht (fun tl => hx _)
lemma taS2 {x : ℕ × Bool} (t : ℕ) (ht : t < j) (hx : ∀ tl, x ∈ s2Ta j s t tl) : x ∈ YTa j s :=
  taMsb j s t ht (fun tl => s1Ta_tl j s _ _ _ (hx _))

/-! band membership: for y in the lower chain, (y, c) and (y + D, c) are on the path -/

lemma ta3a (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : L0Ta j s + 2 * (t * QTa j s) ≤ y)
    (h2 : y < 2 * L0Ta j s + 2 * (t * QTa j s)) : (y, c) ∈ YTa j s ∧ (y + KTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  exact ⟨taS3 j s t ht (fun tl => (zevA_mem _ _ _ _ y c h1 (by omega)).1),
    taS3 j s t ht (fun tl => (zevA_mem _ _ _ _ y c h1 (by omega)).2)⟩
lemma ta3b (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : 2 * L0Ta j s + 2 * (t * QTa j s) ≤ y)
    (h2 : y < 3 * L0Ta j s + 2 * (t * QTa j s)) : (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  exact ⟨taS3 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zevA_mem _ _ _ _ y c h1 (by omega)).1),
    taS3 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zevA_mem _ _ _ _ y c h1 (by omega)).2)⟩
lemma ta3c (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : 3 * L0Ta j s + 2 * (t * QTa j s) ≤ y)
    (h2 : y < 3 * L0Ta j s + 2 * (t * QTa j s) + L1Ta j s) : (y, c) ∈ YTa j s ∧ (y + KTa j s, c) ∈ YTa j s := by
  have := ta_L1 j s
  exact ⟨taS3 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zig_mem _ _ _ _ y c h1 (by omega)).1)),
    taS3 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zig_mem _ _ _ _ y c h1 (by omega)).2))⟩
lemma ta1a (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool)
    (h1 : 2 * (j * QTa j s) + 2 * (t * QTa j s) + 8 * L0Ta j s + 2 * aTa j s ≤ y)
    (h2 : y < 2 * (j * QTa j s) + 2 * (t * QTa j s) + 9 * L0Ta j s + 2 * aTa j s) :
    (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  rcases Nat.lt_or_ge t j with h | h
  · exact ⟨taS1 j s t h (fun tl => (zup_mem _ _ _ _ y c h1 (by omega)).1),
      taS1 j s t h (fun tl => (zup_mem _ _ _ _ y c h1 (by omega)).2)⟩
  · obtain rfl : j = t := by omega
    exact ⟨taMtail j s (zup_mem _ _ _ _ y c h1 (by omega)).1, taMtail j s (zup_mem _ _ _ _ y c h1 (by omega)).2⟩
lemma ta1b (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : 2 * (t * QTa j s) + 5 * L0Ta j s + aTa j s ≤ y)
    (h2 : y < 2 * (t * QTa j s) + 6 * L0Ta j s + aTa j s) : (y, c) ∈ YTa j s ∧ (y + KTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  rcases Nat.lt_or_ge t j with h | h
  · exact ⟨taS1 j s t h (fun tl => zup_mem_tl _ _ _ _ (zup_mem _ _ _ _ y c h1 (by omega)).1),
      taS1 j s t h (fun tl => zup_mem_tl _ _ _ _ (zup_mem _ _ _ _ y c h1 (by omega)).2)⟩
  · obtain rfl : j = t := by omega
    rcases Nat.lt_or_ge y (sgTa j s) with h' | h'
    · exact ⟨taMtail j s (zup_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by simp only [sgTa] at h'; omega)).1),
        taMtail j s (zup_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by simp only [sgTa] at h'; omega)).2)⟩
    · obtain rfl : y = sgTa j s := by simp only [sgTa] at h' ⊢; omega
      exact ⟨taMc j s (c1L_mem _ _ c).1, taMc j s (c1L_mem _ _ c).2⟩
lemma ta1c (t : ℕ) (ht : t < j) (y : ℕ) (c : Bool)
    (h1 : 2 * (j * QTa j s) + 2 * (t * QTa j s) + 10 * L0Ta j s + 2 * aTa j s ≤ y)
    (h2 : y < 2 * (j * QTa j s) + 2 * (t * QTa j s) + 10 * L0Ta j s + 2 * aTa j s + L1Ta j s) :
    (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L1 j s
  exact ⟨taS1 j s t ht (fun tl => zup_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by omega)).1)),
    taS1 j s t ht (fun tl => zup_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by omega)).2))⟩
lemma ta2a (t : ℕ) (ht : t < j) (y : ℕ) (c : Bool) (h1 : 2 * (t * QTa j s) + 4 * L0Ta j s + aTa j s ≤ y)
    (h2 : y < 2 * (t * QTa j s) + 5 * L0Ta j s + aTa j s) : (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  exact ⟨taS2 j s t ht (fun tl => (zup_mem _ _ _ _ y c h1 (by omega)).1),
    taS2 j s t ht (fun tl => (zup_mem _ _ _ _ y c h1 (by omega)).2)⟩
lemma ta2b (t : ℕ) (ht : t < j) (y : ℕ) (c : Bool)
    (h1 : 2 * (j * QTa j s) + 2 * (t * QTa j s) + 12 * L0Ta j s + 3 * aTa j s ≤ y)
    (h2 : y < 2 * (j * QTa j s) + 2 * (t * QTa j s) + 13 * L0Ta j s + 3 * aTa j s) :
    (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  exact ⟨taS2 j s t ht (fun tl => zup_mem_tl _ _ _ _ (zevA_mem _ _ _ _ y c h1 (by omega)).1),
    taS2 j s t ht (fun tl => zup_mem_tl _ _ _ _ (zevA_mem _ _ _ _ y c h1 (by omega)).2)⟩
lemma ta2c (t : ℕ) (ht : t < j) (y : ℕ) (c : Bool) (h1 : 2 * (t * QTa j s) + 6 * L0Ta j s + aTa j s ≤ y)
    (h2 : y < 2 * (t * QTa j s) + 6 * L0Ta j s + aTa j s + L1Ta j s) :
    (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L1 j s
  exact ⟨taS2 j s t ht (fun tl => zup_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by omega)).1)),
    taS2 j s t ht (fun tl => zup_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by omega)).2))⟩
lemma taX (y : ℕ) (c : Bool) (h2 : y < L0Ta j s) : (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  exact ⟨taM5 j s (zevA_mem _ _ _ _ y c (Nat.zero_le _) (by omega)).1,
    taM5 j s (zevA_mem _ _ _ _ y c (Nat.zero_le _) (by omega)).2⟩
lemma taB1 (y : ℕ) (c : Bool) (h1 : p1Ta j s ≤ y) (h2 : y < p1Ta j s + L0Ta j s) :
    (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  exact ⟨(zevD_mem _ _ _ _ y c h1 (by omega)).1, (zevD_mem _ _ _ _ y c h1 (by omega)).2⟩
lemma taB3 (y : ℕ) (c : Bool) (h1 : p3Ta j s ≤ y) (h2 : y < p3Ta j s + L0Ta j s) :
    (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  exact ⟨taM3 j s (zerD_mem _ _ _ _ y c h1 (by omega)).1, taM3 j s (zerD_mem _ _ _ _ y c h1 (by omega)).2⟩
lemma taB5 (y : ℕ) (c : Bool) (h1 : p5Ta j s ≤ y) (h2 : y < p5Ta j s + L0Ta j s) :
    (y, c) ∈ YTa j s ∧ (y + NTa j s, c) ∈ YTa j s := by
  have := ta_L0 j s
  exact ⟨taM3 j s (zerD_mem_tl _ _ _ _ (List.mem_append_right _ (zup_mem _ _ _ _ y c h1 (by omega)).1)),
    taM3 j s (zerD_mem_tl _ _ _ _ (List.mem_append_right _ (zup_mem _ _ _ _ y c h1 (by omega)).2))⟩
/-- the a columns crossing R -/
lemma taJ (x : ℕ) (hx : x < aTa j s) (c : Bool) :
    (PETa j s + x, c) ∈ YTa j s ∧ (UETa j s + x, c) ∈ YTa j s ∧ (MTa j s + x, true) ∈ YTa j s := by
  have := ta_a j s
  rcases Nat.lt_or_ge x (2 * (nATa j s + 1)) with h | h
  · have h' := colE_mem (PETa j s) (MTa j s) (UETa j s) 0 (nATa j s + 1) (Ta3 j s) x h c
    simp only [add_zero] at h'
    exact ⟨taM2 j s h'.1, taM2 j s h'.2.1, taM2 j s h'.2.2⟩
  · obtain rfl : x = 2 * (nATa j s + 1) := by omega
    exact ⟨taMj j s (by cases c <;> simp [jTa]), taMj j s (by cases c <;> simp [jTa]), taMj j s (by simp [jTa])⟩

lemma cover_YTa : ∀ y < mTa j s, ∀ c, (y, c) ∈ YTa j s := by
  intro y hy c
  have := ta_a j s; have := ta_L0 j s; have := ta_L1 j s; have := ta_m j s; have := ta_Ma j s
  have hL1 : L1Ta j s = L0Ta j s + aTa j s := rfl
  have hQ : QTa j s = 3 * L0Ta j s + aTa j s := rfl
  have hK : KTa j s = 4 * (j * QTa j s) + 11 * L0Ta j s + 3 * aTa j s := rfl
  have hN : NTa j s = 2 * (j * QTa j s) + 7 * L0Ta j s + 2 * aTa j s := rfl
  have hM : MTa j s = 6 * (j * QTa j s) + 18 * L0Ta j s + 4 * aTa j s := rfl
  have : PETa j s = 2 * (j * QTa j s) + 7 * L0Ta j s + aTa j s := rfl
  have : UETa j s = 4 * (j * QTa j s) + 11 * L0Ta j s + 2 * aTa j s := rfl
  have : p1Ta j s = 2 * (j * QTa j s) + 4 * L0Ta j s + aTa j s := rfl
  have : p3Ta j s = 2 * (j * QTa j s) + 6 * L0Ta j s + aTa j s := rfl
  have : p5Ta j s = 4 * (j * QTa j s) + 10 * L0Ta j s + 2 * aTa j s := rfl
  have hQ0 : 0 < QTa j s := by omega
  -- region I: lower cells
  rcases Nat.lt_or_ge y (L0Ta j s) with i | i
  · exact (taX j s y c i).1
  rcases Nat.lt_or_ge y (L0Ta j s + 2 * (j * QTa j s)) with i | i
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplitT (y - L0Ta j s) (QTa j s) j hQ0 (by omega)
    rcases Nat.lt_or_ge w (L0Ta j s) with i' | i'
    · exact (ta3a j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (2 * L0Ta j s) with i' | i'
    · exact (ta3b j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (3 * L0Ta j s + aTa j s) with i' | i'
    · exact (ta3c j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (4 * L0Ta j s + aTa j s) with i' | i'
    · exact (ta2a j s ρ hρ y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (5 * L0Ta j s + aTa j s) with i' | i'
    · exact (ta1b j s ρ (by omega) y c (by omega) (by omega)).1
    · exact (ta2c j s ρ hρ y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTa j s) + 2 * L0Ta j s) with i | i
  · exact (ta3a j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTa j s) + 3 * L0Ta j s) with i | i
  · exact (ta3b j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTa j s) + 4 * L0Ta j s + aTa j s) with i | i
  · exact (ta3c j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTa j s) + 5 * L0Ta j s + aTa j s) with i | i
  · exact (taB1 j s y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTa j s) + 6 * L0Ta j s + aTa j s) with i | i
  · exact (ta1b j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTa j s) + 7 * L0Ta j s + aTa j s) with i | i
  · exact (taB3 j s y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (NTa j s) with i | i
  · have h := (taJ j s (y - PETa j s) (by omega) c).1
    rwa [show PETa j s + (y - PETa j s) = y by omega] at h
  -- region II
  rcases Nat.lt_or_ge y (NTa j s + L0Ta j s) with i | i
  · exact memUp (by omega) (taX j s (y - NTa j s) c (by omega)).2
  rcases Nat.lt_or_ge y (2 * (j * QTa j s) + 8 * L0Ta j s + 2 * aTa j s + 2 * (j * QTa j s)) with i | i
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplitT (y - (2 * (j * QTa j s) + 8 * L0Ta j s + 2 * aTa j s)) (QTa j s) j
      hQ0 (by omega)
    rcases Nat.lt_or_ge w (L0Ta j s) with i' | i'
    · exact (ta1a j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (2 * L0Ta j s) with i' | i'
    · exact memUp (by omega) (ta3b j s ρ (by omega) (y - NTa j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (3 * L0Ta j s + aTa j s) with i' | i'
    · exact (ta1c j s ρ hρ y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (4 * L0Ta j s + aTa j s) with i' | i'
    · exact memUp (by omega) (ta2a j s ρ hρ (y - NTa j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (5 * L0Ta j s + aTa j s) with i' | i'
    · exact (ta2b j s ρ hρ y c (by omega) (by omega)).1
    · exact memUp (by omega) (ta2c j s ρ hρ (y - NTa j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (4 * (j * QTa j s) + 9 * L0Ta j s + 2 * aTa j s) with i | i
  · exact (ta1a j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (4 * (j * QTa j s) + 10 * L0Ta j s + 2 * aTa j s) with i | i
  · exact memUp (by omega) (ta3b j s j le_rfl (y - NTa j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (UETa j s) with i | i
  · exact (taB5 j s y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (UETa j s + aTa j s) with i | i
  · have h := (taJ j s (y - UETa j s) (by omega) c).2.1
    rwa [show UETa j s + (y - UETa j s) = y by omega] at h
  rcases Nat.lt_or_ge y (4 * (j * QTa j s) + 12 * L0Ta j s + 3 * aTa j s) with i | i
  · exact memUp (by omega) (taB1 j s (y - NTa j s) c (by omega) (by omega)).2
  -- region III
  rcases Nat.lt_or_ge y (4 * (j * QTa j s) + 13 * L0Ta j s + 3 * aTa j s) with i | i
  · exact memUp (by omega) (ta3a j s 0 (by omega) (y - KTa j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (4 * (j * QTa j s) + 14 * L0Ta j s + 3 * aTa j s) with i | i
  · exact memUp (by omega) (taB3 j s (y - NTa j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (4 * (j * QTa j s) + 14 * L0Ta j s + 3 * aTa j s + 2 * (j * QTa j s)) with i | i
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplitT (y - (4 * (j * QTa j s) + 14 * L0Ta j s + 3 * aTa j s)) (QTa j s) j
      hQ0 (by omega)
    rcases Nat.lt_or_ge w (L0Ta j s + aTa j s) with i' | i'
    · exact memUp (by omega) (ta3c j s ρ (by omega) (y - KTa j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (2 * L0Ta j s + aTa j s) with i' | i'
    · exact memUp (by omega) (ta1a j s ρ (by omega) (y - NTa j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (3 * L0Ta j s + aTa j s) with i' | i'
    · exact memUp (by omega) (ta1b j s ρ (by omega) (y - KTa j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (4 * L0Ta j s + 2 * aTa j s) with i' | i'
    · exact memUp (by omega) (ta1c j s ρ hρ (y - NTa j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (5 * L0Ta j s + 2 * aTa j s) with i' | i'
    · have e : (ρ + 1) * QTa j s = ρ * QTa j s + QTa j s := by ring
      exact memUp (by omega) (ta3a j s (ρ + 1) (by omega) (y - KTa j s) c (by omega) (by omega)).2
    · exact memUp (by omega) (ta2b j s ρ hρ (y - NTa j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (6 * (j * QTa j s) + 15 * L0Ta j s + 4 * aTa j s) with i | i
  · exact memUp (by omega) (ta3c j s j le_rfl (y - KTa j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (6 * (j * QTa j s) + 16 * L0Ta j s + 4 * aTa j s) with i | i
  · exact memUp (by omega) (ta1a j s j le_rfl (y - NTa j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (6 * (j * QTa j s) + 17 * L0Ta j s + 4 * aTa j s) with i | i
  · exact memUp (by omega) (ta1b j s j le_rfl (y - KTa j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (MTa j s) with i | i
  · exact memUp (by omega) (taB5 j s (y - NTa j s) c (by omega) (by omega)).2
  -- R = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MTa j s + t := ⟨y - MTa j s, by omega⟩
    exact taMRun j s t (by omega)
  · have h := (taJ j s (y - MTa j s) (by omega) false).2.2
    rwa [show MTa j s + (y - MTa j s) = y by omega] at h

lemma s3Ta_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (s3Ta j s t tl).length = (16 * (hPTa j s + 1) + 8 * (hLTa j s + 1) + 4) + tl.length := by
  simp only [s3Ta, zevA_length, zig_length]; ring
lemma sbTa_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (sbTa j s t tl).length = 3 * (16 * (hPTa j s + 1) + 8 * (hLTa j s + 1) + 4) + tl.length := by
  simp only [sbTa, s1Ta, s2Ta, s3Ta, zevA_length, zup_length, zig_length, zigU_length]; ring

lemma length_YTa : (YTa j s).length = 2 * mTa j s := by
  simp only [YTa, Ta2, Ta3, Ta4, Ta5, Ta6, tailTa, jTa, zevD_length, colE_length, zerD_length, zup_length,
    zigU_length, zevA_length, length_blk (runTa j s) 1 (fun t => by simp [runTa]), List.length_append,
    c1L_length, s3Ta_length, length_rep (sbTa j s) _ (sbTa_length j s), List.length_cons, List.length_nil]
  simp only [mTa, hPTa, hLTa, nATa, aTa, bTa]; ring

lemma s3Ta_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (8 * (hPTa j s + 1) + 4 * (hLTa j s + 1) + 2) + scN tl ≤ scN (s3Ta j s t tl) := by
  unfold s3Ta
  have h3 := zig_scN (KTa j s) (3 * L0Ta j s + 2 * (t * QTa j s)) (hLTa j s + 1) tl
  have h2 := zevA_scN (NTa j s) (2 * L0Ta j s + 2 * (t * QTa j s)) (hPTa j s + 1)
    (zig (KTa j s) (3 * L0Ta j s + 2 * (t * QTa j s)) (hLTa j s + 1) tl)
  have h1 := zevA_scN (KTa j s) (L0Ta j s + 2 * (t * QTa j s)) (hPTa j s + 1)
    (zevA (NTa j s) (2 * L0Ta j s + 2 * (t * QTa j s)) (hPTa j s + 1)
      (zig (KTa j s) (3 * L0Ta j s + 2 * (t * QTa j s)) (hLTa j s + 1) tl))
  omega
lemma s1Ta_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (8 * (hPTa j s + 1) + 4 * (hLTa j s + 1) + 2) + scN tl ≤ scN (s1Ta j s t tl) := by
  unfold s1Ta
  have h3 := zigU_scN (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 10 * L0Ta j s + 2 * aTa j s)
    (hLTa j s + 1) tl
  have h2 := zup_scN (KTa j s) (2 * (t * QTa j s) + 5 * L0Ta j s + aTa j s) (hPTa j s + 1)
    (zigU (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 10 * L0Ta j s + 2 * aTa j s) (hLTa j s + 1) tl)
  have h1 := zup_scN (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 8 * L0Ta j s + 2 * aTa j s) (hPTa j s + 1)
    (zup (KTa j s) (2 * (t * QTa j s) + 5 * L0Ta j s + aTa j s) (hPTa j s + 1)
      (zigU (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 10 * L0Ta j s + 2 * aTa j s) (hLTa j s + 1) tl))
  omega
lemma s2Ta_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (8 * (hPTa j s + 1) + 4 * (hLTa j s + 1) + 2) + scN tl ≤ scN (s2Ta j s t tl) := by
  unfold s2Ta
  have h3 := zigU_scN (NTa j s) (2 * (t * QTa j s) + 6 * L0Ta j s + aTa j s) (hLTa j s + 1) tl
  have h2 := zevA_scN (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 12 * L0Ta j s + 3 * aTa j s)
    (hPTa j s + 1) (zigU (NTa j s) (2 * (t * QTa j s) + 6 * L0Ta j s + aTa j s) (hLTa j s + 1) tl)
  have h1 := zup_scN (NTa j s) (2 * (t * QTa j s) + 4 * L0Ta j s + aTa j s) (hPTa j s + 1)
    (zevA (NTa j s) (2 * (j * QTa j s) + 2 * (t * QTa j s) + 12 * L0Ta j s + 3 * aTa j s) (hPTa j s + 1)
      (zigU (NTa j s) (2 * (t * QTa j s) + 6 * L0Ta j s + aTa j s) (hLTa j s + 1) tl))
  omega
lemma sbTa_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    3 * (8 * (hPTa j s + 1) + 4 * (hLTa j s + 1) + 2) + scN tl ≤ scN (sbTa j s t tl) := by
  unfold sbTa
  have h3 := s3Ta_scN j s (t + 1) tl
  have h2 := s2Ta_scN j s t (s3Ta j s (t + 1) tl)
  have h1 := s1Ta_scN j s t (s2Ta j s t (s3Ta j s (t + 1) tl))
  omega

lemma spokes_YTa : 2 * mTa j s ≤ 3 * scN (YTa j s) + 1 := by
  have h1 := zevD_scN (NTa j s) (p1Ta j s) (hPTa j s + 1) (jTa j s ++ Ta2 j s)
  have h2 := scN_append (jTa j s) (Ta2 j s)
  have h3 : scN (jTa j s) = 2 := by simp [jTa, scN]
  have h4 := colE_scN (PETa j s) (MTa j s) (UETa j s) 0 (nATa j s + 1) (Ta3 j s)
  have h5 := zerD_scN (NTa j s) (p3Ta j s) (hPTa j s + 1)
    (c1L (sgTa j s) (KTa j s) ++ zup (NTa j s) (p5Ta j s) (hPTa j s + 1) (Ta4 j s))
  have h6 := scN_c1L (sgTa j s) (KTa j s) (zup (NTa j s) (p5Ta j s) (hPTa j s + 1) (Ta4 j s))
  have h7 := zup_scN (NTa j s) (p5Ta j s) (hPTa j s + 1) (Ta4 j s)
  have h8 := scN_blk (runTa j s) 0 (fun _ => Nat.zero_le _) (aTa j s) 0 (Ta5 j s)
  have h9 := zevA_scN (NTa j s) 0 (hPTa j s + 1) (s3Ta j s 0 (Ta6 j s))
  have h10 := s3Ta_scN j s 0 (Ta6 j s)
  have h11 := scN_rep (sbTa j s) _ (sbTa_scN j s) j 0 (tailTa j s)
  have h12 := zup_scN (NTa j s) (2 * (j * QTa j s) + 2 * (j * QTa j s) + 8 * L0Ta j s + 2 * aTa j s)
    (hPTa j s + 1) (zigU (KTa j s) (2 * (j * QTa j s) + 5 * L0Ta j s + aTa j s) (hPTa j s) [])
  have h13 := zigU_scN (KTa j s) (2 * (j * QTa j s) + 5 * L0Ta j s + aTa j s) (hPTa j s) []
  have eS : 4 * (hPTa j s + 1) + 2 + 4 * (nATa j s + 1) + 4 * (hPTa j s + 1) + 2 + 4 * (hPTa j s + 1) +
      4 * (hPTa j s + 1) + (8 * (hPTa j s + 1) + 4 * (hLTa j s + 1) + 2) +
      j * (3 * (8 * (hPTa j s + 1) + 4 * (hLTa j s + 1) + 2)) + 4 * (hPTa j s + 1) + (4 * hPTa j s + 2) +
      aTa j s = mTa j s := by
    simp only [mTa, hPTa, hLTa, nATa, aTa, bTa]; ring
  have ea := ta_a j s
  have h3a : 3 * aTa j s ≤ mTa j s := by
    have : 3 ≤ aTa j s := by omega
    simp only [mTa]; nlinarith
  simp only [YTa, Ta2, Ta3, Ta4, Ta5, Ta6, tailTa, mul_zero] at *
  omega

set_option hygiene false in
/-- a polynomial identity mod m in (j, s, t) -/
local macro "zTa" : tactic => `(tactic| ((simp only [bTa, aTa, nATa, L0Ta, hPTa, L1Ta, hLTa, QTa, KTa, NTa, MTa,
    PETa, UETa, sgTa, p1Ta, p3Ta, p5Ta, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    Nat.cast_pow]) <;>
  first | ring1 | linear_combination h0 | linear_combination -h0))

set_option hygiene false in
/-- one step of the (T2a) path -/
local macro "sTa" : tactic => `(tactic| (try beta_reduce) <;> first
  | (apply eOO; zTa)
  | (apply eOOn; zTa)
  | (apply sIp hDK; zTa)
  | (apply sIm hDK; zTa)
  | (apply sIp hDN; zTa)
  | (apply sIm hDN; zTa)
  | exact eOI _
  | exact eIO _)

open Classical in
/-- **Family (T2), b = 18j + 18, in Lean**: for b = 18j + 18, a = 2sb + 6j + 5, m = a² + b² and
k = (12j + 11)Λ₀ + (4j + 3)a, Λ₀ = b + 2sa (so bk + a = (12j + 11)m), GP(m, k) has Fair Traversal. -/
theorem ft_unifT2a {m : ℕ} [NeZero m] (hm : m = mTa j s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (KTa j s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (KTa j s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have hm0 : ((mTa j s : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  have h0 := hm0
  simp only [mTa, bTa, aTa, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h0
  have hDK : ((KTa j s : ℕ) : ZMod m) = (((KTa j s : ℕ) : ℤ) : ZMod m) ∨
      ((KTa j s : ℕ) : ZMod m) = -(((KTa j s : ℕ) : ℤ) : ZMod m) := Or.inl (Int.cast_natCast _).symm
  have hDN : ((NTa j s : ℕ) : ZMod m) = (((KTa j s : ℕ) : ℤ) : ZMod m) ∨
      ((NTa j s : ℕ) : ZMod m) = -(((KTa j s : ℕ) : ℤ) : ZMod m) := Or.inr (by
    rw [Int.cast_natCast]
    have h := congrArg (fun x : ℕ => (x : ZMod m)) (ta_m j s)
    simp only [Nat.cast_add, hm0] at h
    linear_combination -h)
  have hkk : (((KTa j s : ℕ) : ℤ) : ZMod m) * (((KTa j s : ℕ) : ℤ) : ZMod m) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) (ta_kk j s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, hm0, mul_zero] at h
    rw [Int.cast_natCast]; linear_combination h
  have hm3 : 3 ≤ m := by
    have : 3 ≤ bTa j ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ bTa j by simp only [bTa]; omega) 2)
    rw [hm, mTa]; exact le_trans this (Nat.le_add_left _ _)
  refine ft_of_ylist (k := ((KTa j s : ℕ) : ℤ)) hm3 hkk 1 1 (by ring) (YTa j s) (by rw [hm]; exact length_YTa j s)
    (by rw [hm]; exact cover_YTa j s) ?_ (by rw [hm]; exact spokes_YTa j s)
  -- the blocks
  have hc3 : ∀ t tl, List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((3 * L0Ta j s + 2 * (t * QTa j s) + 2 * (hLTa j s + 1) + KTa j s, false) :: tl) →
      List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (s3Ta j s t tl) := by
    intro t tl h
    unfold s3Ta
    refine zevA_chain _ _ _ _ hDK ?_
    refine jn (zevA_head _ _ _ _) (by sTa) (zevA_chain _ _ _ _ hDN ?_)
    exact jn (zig_head _ _ _ _) (by sTa) (zig_chain _ _ _ _ hDK h)
  have hc1 : ∀ t tl, List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((2 * (j * QTa j s) + 2 * (t * QTa j s) + 10 * L0Ta j s + 2 * aTa j s + 2 * (hLTa j s + 1), false) :: tl) →
      List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (s1Ta j s t tl) := by
    intro t tl h
    unfold s1Ta
    refine zup_chain _ _ _ _ hDN ?_
    refine jn (zup_head _ _ _ _) (by sTa) (zup_chain _ _ _ _ hDK ?_)
    exact jn (zigU_head _ _ _ _) (by sTa) (zigU_chain _ _ _ _ hDN h)
  have hc2 : ∀ t tl, List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((2 * (t * QTa j s) + 6 * L0Ta j s + aTa j s + 2 * (hLTa j s + 1), false) :: tl) →
      List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (s2Ta j s t tl) := by
    intro t tl h
    unfold s2Ta
    refine zup_chain _ _ _ _ hDN ?_
    refine jn (zevA_head _ _ _ _) (by sTa) (zevA_chain _ _ _ _ hDN ?_)
    exact jn (zigU_head _ _ _ _) (by sTa) (zigU_chain _ _ _ _ hDN h)
  have hcb : ∀ t tl, List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((3 * L0Ta j s + 2 * ((t + 1) * QTa j s) + 2 * (hLTa j s + 1) + KTa j s, false) :: tl) →
      List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (sbTa j s t tl) := by
    intro t tl h
    unfold sbTa
    refine hc1 t _ (jn (zup_head _ _ _ _) (by sTa) (hc2 t _ (jn (zevA_head _ _ _ _) (by sTa) (hc3 (t + 1) tl h))))
  have hfin : ∃ r, tailTa j s =
      (2 * (j * QTa j s) + 2 * ((0 + j) * QTa j s) + 8 * L0Ta j s + 2 * aTa j s + 2 * 0 + NTa j s, false) :: r := by
    obtain ⟨r, hr⟩ := zup_head (NTa j s) (2 * (j * QTa j s) + 2 * (j * QTa j s) + 8 * L0Ta j s + 2 * aTa j s)
      (hPTa j s) (zigU (KTa j s) (2 * (j * QTa j s) + 5 * L0Ta j s + aTa j s) (hPTa j s) [])
    exact ⟨r, by rw [zero_add]; exact hr⟩
  have h6 : List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (Ta6 j s) := by
    unfold Ta6
    refine rep_chain0 _ (sbTa j s)
      (fun t => (2 * (j * QTa j s) + 2 * (t * QTa j s) + 8 * L0Ta j s + 2 * aTa j s + 2 * 0 + NTa j s, false))
      (fun t => (3 * L0Ta j s + 2 * ((t + 1) * QTa j s) + 2 * (hLTa j s + 1) + KTa j s, false))
      (fun t tl => zup_head _ _ _ _) hcb (fun t => by sTa) j 0 _ hfin ?_
    unfold tailTa
    refine zup_chain _ _ _ _ hDN ?_
    exact jn (zigU_head _ _ _ _) (by sTa) (zigU_chain _ _ _ _ hDK (List.isChain_singleton _))
  obtain ⟨r6, hr6⟩ := rep_head0 (sbTa j s)
    (fun t => (2 * (j * QTa j s) + 2 * (t * QTa j s) + 8 * L0Ta j s + 2 * aTa j s + 2 * 0 + NTa j s, false))
    (fun t tl => zup_head _ _ _ _) j 0 (tailTa j s) hfin
  have h5 : List.IsChain (fun a b => stepB m ((KTa j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (Ta5 j s) := by
    unfold Ta5
    refine zevA_chain _ _ _ _ hDN ?_
    refine jn (zevA_head _ _ _ _) (by sTa) (hc3 0 _ ?_)
    unfold Ta6 at h6 ⊢
    rw [hr6] at h6 ⊢
    exact List.isChain_cons_cons.2 ⟨by sTa, h6⟩
  -- the start
  unfold YTa
  refine zevD_chain _ _ _ _ hDN ?_
  simp only [jTa, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨by sTa, by sTa, by sTa, by sTa, by sTa, ?_⟩
  unfold Ta2
  refine jn (colE_head _ _ _ _ _ _) (by sTa) (colE_chain _ _ _ _ _ _ _ hDK (by zTa) (by zTa) ?_)
  unfold Ta3
  refine jn (zerD_head _ _ _ _) (by sTa) (zerD_chain _ _ _ _ hDN ?_)
  refine jn (c1L_head _ _ _) (by sTa) (c1L_chain _ _ _ hDK ?_)
  refine jn (zup_head _ _ _ _) (by sTa) (zup_chain _ _ _ _ hDN ?_)
  unfold Ta4
  obtain ⟨r2, hr2⟩ : ∃ r, blk (runTa j s) 0 (aTa j s) (Ta5 j s) = (MTa j s + 0, false) :: r :=
    ⟨blk (runTa j s) 1 (2 * nATa j s + 2) (Ta5 j s), by rw [ta_a]; rfl⟩
  rw [hr2, List.isChain_cons_cons]
  refine ⟨by sTa, ?_⟩
  rw [← hr2]
  refine chain_blk' _ (runTa j s) (fun t => (MTa j s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) (aTa j s) 0 _
    (by rw [ta_a]; omega) (fun t' ht' => ?_)
  · simp only [runTa, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    sTa
  obtain rfl : t' = 2 * nATa j s + 2 := by rw [ta_a] at ht'; omega
  simp only [runTa, List.cons_append, List.nil_append]
  unfold Ta5 at h5 ⊢
  obtain ⟨r5, hr5⟩ := zevA_head (NTa j s) 0 (hPTa j s) (s3Ta j s 0 (Ta6 j s))
  rw [hr5] at h5 ⊢
  exact List.isChain_cons_cons.2 ⟨by sTa, h5⟩

end T2a

/-! ## T2b: b = 18j + 24 -/

section T2b
variable (j s : ℕ)

def bTb : ℕ := 18 * j + 24
/-- a = 2sb + (6j + 7) -/
def aTb : ℕ := 2 * s * bTb j + 6 * j + 7
def nATb : ℕ := s * bTb j + 3 * j + 2
/-- Λ₀ = 2sa + b = 2hP + 2 -/
def L0Tb : ℕ := 2 * s * aTb j s + bTb j
def hPTb : ℕ := s * aTb j s + 9 * j + 11
def L1Tb : ℕ := L0Tb j s + aTb j s
def hLTb : ℕ := hPTb j s + nATb j s + 1
/-- the half period (three chains) -/
def QTb : ℕ := 3 * L0Tb j s + aTb j s
def mTb : ℕ := aTb j s ^ 2 + bTb j ^ 2
/-- k = (6j + 7)Λ₀ + (2j + 2)a -/
def KTb : ℕ := 2 * (j * QTb j s) + 7 * L0Tb j s + 2 * aTb j s
/-- N = m − k -/
def NTb : ℕ := 4 * (j * QTb j s) + 17 * L0Tb j s + 5 * aTb j s
def MTb : ℕ := 6 * (j * QTb j s) + 24 * L0Tb j s + 6 * aTb j s
def PETb : ℕ := 4 * (j * QTb j s) + 17 * L0Tb j s + 4 * aTb j s
def UETb : ℕ := 2 * (j * QTb j s) + 7 * L0Tb j s + aTb j s
def sgTb : ℕ := 2 * (j * QTb j s) + 2 * (j * QTb j s) + 15 * L0Tb j s + 4 * aTb j s + 2 * hPTb j s + 1
def p1Tb : ℕ := 2 * (j * QTb j s) + 7 * L0Tb j s + 2 * aTb j s
def p3Tb : ℕ := 2 * (j * QTb j s) + 9 * L0Tb j s + 2 * aTb j s
def p5Tb : ℕ := 2 * (j * QTb j s) + 6 * L0Tb j s + aTb j s

lemma tb_a : aTb j s = 2 * nATb j s + 3 := by simp only [aTb, nATb, bTb]; ring
lemma tb_L0 : L0Tb j s = 2 * hPTb j s + 2 := by simp only [L0Tb, hPTb, bTb]; ring
lemma tb_L1 : L1Tb j s = 2 * hLTb j s + 3 := by
  have := tb_a j s; have := tb_L0 j s; simp only [L1Tb, hLTb]; omega
lemma tb_m : mTb j s = KTb j s + NTb j s := by
  simp only [mTb, KTb, NTb, QTb, L0Tb, aTb, bTb]; ring
lemma tb_Ma : mTb j s = MTb j s + aTb j s := by
  simp only [mTb, MTb, QTb, L0Tb, aTb, bTb]; ring
lemma tb_kk : KTb j s ^ 2 + 1 = (144 * j ^ 2 * s ^ 2 + 48 * j ^ 2 * s + 40 * j ^ 2 + 336 * j * s ^ 2 +
    104 * j * s + 92 * j + 196 * s ^ 2 + 56 * s + 53) * mTb j s := by
  simp only [mTb, KTb, QTb, L0Tb, aTb, bTb]; ring

/-- s3(t): chains 2 + 6t (+k), 3 + 6t (+N), 4 + 6t (+k, long) -/
def s3Tb (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zevA (KTb j s) (L0Tb j s + 2 * (t * QTb j s)) (hPTb j s + 1)
    (zevA (NTb j s) (2 * L0Tb j s + 2 * (t * QTb j s)) (hPTb j s + 1)
      (zig (KTb j s) (3 * L0Tb j s + 2 * (t * QTb j s)) (hLTb j s + 1) tl))
/-- s1(t): chains 6j + 12 + 6t (+k, low), 6 + 6t (+k, high), 6j + 14 + 6t (+k, long, low) -/
def s1Tb (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zevA (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 11 * L0Tb j s + 3 * aTb j s) (hPTb j s + 1)
    (zup (KTb j s) (2 * (t * QTb j s) + 5 * L0Tb j s + aTb j s) (hPTb j s + 1)
      (zig (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 13 * L0Tb j s + 3 * aTb j s) (hLTb j s + 1) tl))
/-- s2(t): chains 5 + 6t (+N), 6j + 16 + 6t (+k), 7 + 6t (+N, long), all entered high -/
def s2Tb (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zup (NTb j s) (2 * (t * QTb j s) + 4 * L0Tb j s + aTb j s) (hPTb j s + 1)
    (zup (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 15 * L0Tb j s + 4 * aTb j s) (hPTb j s + 1)
      (zigU (NTb j s) (2 * (t * QTb j s) + 6 * L0Tb j s + aTb j s) (hLTb j s + 1) tl))
/-- the super-block: nine bands -/
def sbTb (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) := s1Tb j s t (s2Tb j s t (s3Tb j s (t + 1) tl))
def tlTb : List (ℕ × Bool) :=
  zup (NTb j s) (2 * (j * QTb j s) + 4 * L0Tb j s + aTb j s) (hPTb j s + 1)
    (zigU (KTb j s) (2 * (j * QTb j s) + 2 * (j * QTb j s) + 15 * L0Tb j s + 4 * aTb j s) (hPTb j s) [])
def tailTb : List (ℕ × Bool) := s1Tb j s j (tlTb j s)
def runTb (t : ℕ) : List (ℕ × Bool) := [(MTb j s + t, false)]
def jTb : List (ℕ × Bool) :=
  [(UETb j s + 2 * (nATb j s + 1), false), (UETb j s + 2 * (nATb j s + 1), true),
   (MTb j s + 2 * (nATb j s + 1), true), (PETb j s + 2 * (nATb j s + 1), true),
   (PETb j s + 2 * (nATb j s + 1), false)]

def Tb6 : List (ℕ × Bool) := rep (sbTb j s) 0 j (tailTb j s)
def Tb5 : List (ℕ × Bool) := zevA (NTb j s) 0 (hPTb j s + 1) (s3Tb j s 0 (Tb6 j s))
def Tb4 : List (ℕ × Bool) := blk (runTb j s) 0 (aTb j s) (Tb5 j s)
def Tb3 : List (ℕ × Bool) :=
  zevD (KTb j s) (p3Tb j s) (hPTb j s + 1) (c1L (sgTb j s) (KTb j s) ++ zup (NTb j s) (p5Tb j s) (hPTb j s + 1) (Tb4 j s))
def Tb2 : List (ℕ × Bool) := blkD (colE (PETb j s) (MTb j s) (UETb j s) 0) 0 (nATb j s + 1) (Tb3 j s)
/-- **the Hamiltonian path of family (T2), b = 18j + 18** -/
def YTb : List (ℕ × Bool) := zerD (KTb j s) (p1Tb j s) (hPTb j s + 1) (jTb j s ++ Tb2 j s)

lemma s3Tb_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ s3Tb j s t tl :=
  zevA_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zig_mem_tl _ _ _ _ h))
lemma s1Tb_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ s1Tb j s t tl :=
  zevA_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zig_mem_tl _ _ _ _ h))
lemma s2Tb_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ s2Tb j s t tl :=
  zup_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zigU_mem_tl _ _ _ _ h))
lemma sbTb_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ sbTb j s t tl :=
  s1Tb_tl j s _ _ _ (s2Tb_tl j s _ _ _ (s3Tb_tl j s _ _ _ h))

lemma tbM2 {x : ℕ × Bool} (hx : x ∈ Tb2 j s) : x ∈ YTb j s :=
  zerD_mem_tl _ _ _ _ (List.mem_append_right _ hx)
lemma tbMj {x : ℕ × Bool} (hx : x ∈ jTb j s) : x ∈ YTb j s :=
  zerD_mem_tl _ _ _ _ (List.mem_append_left _ hx)
lemma tbM3 {x : ℕ × Bool} (hx : x ∈ Tb3 j s) : x ∈ YTb j s := tbM2 j s (mem_blkD_tl _ _ _ hx _)
lemma tbMc {x : ℕ × Bool} (hx : x ∈ c1L (sgTb j s) (KTb j s)) : x ∈ YTb j s :=
  tbM3 j s (zevD_mem_tl _ _ _ _ (List.mem_append_left _ hx))
lemma tbM4 {x : ℕ × Bool} (hx : x ∈ Tb4 j s) : x ∈ YTb j s :=
  tbM3 j s (zevD_mem_tl _ _ _ _ (List.mem_append_right _ (zup_mem_tl _ _ _ _ hx)))
lemma tbMRun (t : ℕ) (ht : t < aTb j s) : (MTb j s + t, false) ∈ YTb j s :=
  tbM4 j s (mem_blk _ _ 0 _ t ht (by simp [runTb]))
lemma tbM5 {x : ℕ × Bool} (hx : x ∈ Tb5 j s) : x ∈ YTb j s := tbM4 j s (mem_blk_tl _ _ _ _ hx)
lemma tbM6 {x : ℕ × Bool} (hx : x ∈ Tb6 j s) : x ∈ YTb j s :=
  tbM5 j s (zevA_mem_tl _ _ _ _ (s3Tb_tl j s _ _ _ hx))
lemma tbMsb {x : ℕ × Bool} (ρ : ℕ) (hρ : ρ < j) (hx : ∀ tl, x ∈ sbTb j s ρ tl) : x ∈ YTb j s :=
  tbM6 j s (mem_rep (sbTb j s) (sbTb_tl j s) ρ hx j 0 _ (by omega) (by omega))
lemma tbMtail {x : ℕ × Bool} (hx : x ∈ tailTb j s) : x ∈ YTb j s :=
  tbM6 j s (mem_rep_tl (sbTb j s) (sbTb_tl j s) _ _ _ hx)
lemma tbS3 {x : ℕ × Bool} (t : ℕ) (ht : t ≤ j) (hx : ∀ tl, x ∈ s3Tb j s t tl) : x ∈ YTb j s := by
  rcases Nat.eq_zero_or_pos t with rfl | h
  · exact tbM5 j s (zevA_mem_tl _ _ _ _ (hx _))
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact tbMsb j s t' (by omega) (fun tl => s1Tb_tl j s _ _ _ (s2Tb_tl j s _ _ _ (hx _)))
lemma tbS1 {x : ℕ × Bool} (t : ℕ) (ht : t ≤ j) (hx : ∀ tl, x ∈ s1Tb j s t tl) : x ∈ YTb j s := by
  rcases Nat.lt_or_ge t j with h | h
  · exact tbMsb j s t h (fun tl => hx _)
  · obtain rfl : j = t := by omega
    exact tbMtail j s (hx _)
lemma tbMtl {x : ℕ × Bool} (hx : x ∈ tlTb j s) : x ∈ YTb j s := tbMtail j s (s1Tb_tl j s _ _ _ hx)
lemma tbS2 {x : ℕ × Bool} (t : ℕ) (ht : t < j) (hx : ∀ tl, x ∈ s2Tb j s t tl) : x ∈ YTb j s :=
  tbMsb j s t ht (fun tl => s1Tb_tl j s _ _ _ (hx _))

/-! band membership: for y in the lower chain, (y, c) and (y + D, c) are on the path -/

lemma tb3a (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : L0Tb j s + 2 * (t * QTb j s) ≤ y)
    (h2 : y < 2 * L0Tb j s + 2 * (t * QTb j s)) : (y, c) ∈ YTb j s ∧ (y + KTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  exact ⟨tbS3 j s t ht (fun tl => (zevA_mem _ _ _ _ y c h1 (by omega)).1),
    tbS3 j s t ht (fun tl => (zevA_mem _ _ _ _ y c h1 (by omega)).2)⟩
lemma tb3b (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : 2 * L0Tb j s + 2 * (t * QTb j s) ≤ y)
    (h2 : y < 3 * L0Tb j s + 2 * (t * QTb j s)) : (y, c) ∈ YTb j s ∧ (y + NTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  exact ⟨tbS3 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zevA_mem _ _ _ _ y c h1 (by omega)).1),
    tbS3 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zevA_mem _ _ _ _ y c h1 (by omega)).2)⟩
lemma tb3c (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : 3 * L0Tb j s + 2 * (t * QTb j s) ≤ y)
    (h2 : y < 3 * L0Tb j s + 2 * (t * QTb j s) + L1Tb j s) : (y, c) ∈ YTb j s ∧ (y + KTb j s, c) ∈ YTb j s := by
  have := tb_L1 j s
  exact ⟨tbS3 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zig_mem _ _ _ _ y c h1 (by omega)).1)),
    tbS3 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zevA_mem_tl _ _ _ _ (zig_mem _ _ _ _ y c h1 (by omega)).2))⟩
lemma tb1a (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool)
    (h1 : 2 * (j * QTb j s) + 2 * (t * QTb j s) + 11 * L0Tb j s + 3 * aTb j s ≤ y)
    (h2 : y < 2 * (j * QTb j s) + 2 * (t * QTb j s) + 12 * L0Tb j s + 3 * aTb j s) :
    (y, c) ∈ YTb j s ∧ (y + KTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  exact ⟨tbS1 j s t ht (fun tl => (zevA_mem _ _ _ _ y c h1 (by omega)).1),
    tbS1 j s t ht (fun tl => (zevA_mem _ _ _ _ y c h1 (by omega)).2)⟩
lemma tb1b (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : 2 * (t * QTb j s) + 5 * L0Tb j s + aTb j s ≤ y)
    (h2 : y < 2 * (t * QTb j s) + 6 * L0Tb j s + aTb j s) : (y, c) ∈ YTb j s ∧ (y + KTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  exact ⟨tbS1 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zup_mem _ _ _ _ y c h1 (by omega)).1),
    tbS1 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zup_mem _ _ _ _ y c h1 (by omega)).2)⟩
lemma tb1c (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool)
    (h1 : 2 * (j * QTb j s) + 2 * (t * QTb j s) + 13 * L0Tb j s + 3 * aTb j s ≤ y)
    (h2 : y < 2 * (j * QTb j s) + 2 * (t * QTb j s) + 13 * L0Tb j s + 3 * aTb j s + L1Tb j s) :
    (y, c) ∈ YTb j s ∧ (y + KTb j s, c) ∈ YTb j s := by
  have := tb_L1 j s
  exact ⟨tbS1 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zig_mem _ _ _ _ y c h1 (by omega)).1)),
    tbS1 j s t ht (fun tl => zevA_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zig_mem _ _ _ _ y c h1 (by omega)).2))⟩
lemma tb2a (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool) (h1 : 2 * (t * QTb j s) + 4 * L0Tb j s + aTb j s ≤ y)
    (h2 : y < 2 * (t * QTb j s) + 5 * L0Tb j s + aTb j s) : (y, c) ∈ YTb j s ∧ (y + NTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  rcases Nat.lt_or_ge t j with h | h
  · exact ⟨tbS2 j s t h (fun tl => (zup_mem _ _ _ _ y c h1 (by omega)).1),
      tbS2 j s t h (fun tl => (zup_mem _ _ _ _ y c h1 (by omega)).2)⟩
  · obtain rfl : j = t := by omega
    exact ⟨tbMtl j s (zup_mem _ _ _ _ y c h1 (by omega)).1, tbMtl j s (zup_mem _ _ _ _ y c h1 (by omega)).2⟩
lemma tb2b (t : ℕ) (ht : t ≤ j) (y : ℕ) (c : Bool)
    (h1 : 2 * (j * QTb j s) + 2 * (t * QTb j s) + 15 * L0Tb j s + 4 * aTb j s ≤ y)
    (h2 : y < 2 * (j * QTb j s) + 2 * (t * QTb j s) + 16 * L0Tb j s + 4 * aTb j s) :
    (y, c) ∈ YTb j s ∧ (y + KTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  rcases Nat.lt_or_ge t j with h | h
  · exact ⟨tbS2 j s t h (fun tl => zup_mem_tl _ _ _ _ (zup_mem _ _ _ _ y c h1 (by omega)).1),
      tbS2 j s t h (fun tl => zup_mem_tl _ _ _ _ (zup_mem _ _ _ _ y c h1 (by omega)).2)⟩
  · obtain rfl : j = t := by omega
    rcases Nat.lt_or_ge y (sgTb j s) with h' | h'
    · exact ⟨tbMtl j s (zup_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by simp only [sgTb] at h'; omega)).1),
        tbMtl j s (zup_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by simp only [sgTb] at h'; omega)).2)⟩
    · obtain rfl : y = sgTb j s := by simp only [sgTb] at h' ⊢; omega
      exact ⟨tbMc j s (c1L_mem _ _ c).1, tbMc j s (c1L_mem _ _ c).2⟩
lemma tb2c (t : ℕ) (ht : t < j) (y : ℕ) (c : Bool) (h1 : 2 * (t * QTb j s) + 6 * L0Tb j s + aTb j s ≤ y)
    (h2 : y < 2 * (t * QTb j s) + 6 * L0Tb j s + aTb j s + L1Tb j s) :
    (y, c) ∈ YTb j s ∧ (y + NTb j s, c) ∈ YTb j s := by
  have := tb_L1 j s
  exact ⟨tbS2 j s t ht (fun tl => zup_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by omega)).1)),
    tbS2 j s t ht (fun tl => zup_mem_tl _ _ _ _ (zup_mem_tl _ _ _ _ (zigU_mem _ _ _ _ y c h1 (by omega)).2))⟩
lemma tbX (y : ℕ) (c : Bool) (h2 : y < L0Tb j s) : (y, c) ∈ YTb j s ∧ (y + NTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  exact ⟨tbM5 j s (zevA_mem _ _ _ _ y c (Nat.zero_le _) (by omega)).1,
    tbM5 j s (zevA_mem _ _ _ _ y c (Nat.zero_le _) (by omega)).2⟩
lemma tbB1 (y : ℕ) (c : Bool) (h1 : p1Tb j s ≤ y) (h2 : y < p1Tb j s + L0Tb j s) :
    (y, c) ∈ YTb j s ∧ (y + KTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  exact ⟨(zerD_mem _ _ _ _ y c h1 (by omega)).1, (zerD_mem _ _ _ _ y c h1 (by omega)).2⟩
lemma tbB3 (y : ℕ) (c : Bool) (h1 : p3Tb j s ≤ y) (h2 : y < p3Tb j s + L0Tb j s) :
    (y, c) ∈ YTb j s ∧ (y + KTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  exact ⟨tbM3 j s (zevD_mem _ _ _ _ y c h1 (by omega)).1, tbM3 j s (zevD_mem _ _ _ _ y c h1 (by omega)).2⟩
lemma tbB5 (y : ℕ) (c : Bool) (h1 : p5Tb j s ≤ y) (h2 : y < p5Tb j s + L0Tb j s) :
    (y, c) ∈ YTb j s ∧ (y + NTb j s, c) ∈ YTb j s := by
  have := tb_L0 j s
  exact ⟨tbM3 j s (zevD_mem_tl _ _ _ _ (List.mem_append_right _ (zup_mem _ _ _ _ y c h1 (by omega)).1)),
    tbM3 j s (zevD_mem_tl _ _ _ _ (List.mem_append_right _ (zup_mem _ _ _ _ y c h1 (by omega)).2))⟩
lemma tbJ (x : ℕ) (hx : x < aTb j s) (c : Bool) :
    (PETb j s + x, c) ∈ YTb j s ∧ (UETb j s + x, c) ∈ YTb j s ∧ (MTb j s + x, true) ∈ YTb j s := by
  have := tb_a j s
  rcases Nat.lt_or_ge x (2 * (nATb j s + 1)) with h | h
  · have h' := colE_mem (PETb j s) (MTb j s) (UETb j s) 0 (nATb j s + 1) (Tb3 j s) x h c
    simp only [add_zero] at h'
    exact ⟨tbM2 j s h'.1, tbM2 j s h'.2.1, tbM2 j s h'.2.2⟩
  · obtain rfl : x = 2 * (nATb j s + 1) := by omega
    exact ⟨tbMj j s (by cases c <;> simp [jTb]), tbMj j s (by cases c <;> simp [jTb]), tbMj j s (by simp [jTb])⟩

lemma cover_YTb : ∀ y < mTb j s, ∀ c, (y, c) ∈ YTb j s := by
  intro y hy c
  have := tb_a j s; have := tb_L0 j s; have := tb_L1 j s; have := tb_m j s; have := tb_Ma j s
  have hL1 : L1Tb j s = L0Tb j s + aTb j s := rfl
  have hQ : QTb j s = 3 * L0Tb j s + aTb j s := rfl
  have hK : KTb j s = 2 * (j * QTb j s) + 7 * L0Tb j s + 2 * aTb j s := rfl
  have hN : NTb j s = 4 * (j * QTb j s) + 17 * L0Tb j s + 5 * aTb j s := rfl
  have hM : MTb j s = 6 * (j * QTb j s) + 24 * L0Tb j s + 6 * aTb j s := rfl
  have : PETb j s = 4 * (j * QTb j s) + 17 * L0Tb j s + 4 * aTb j s := rfl
  have : UETb j s = 2 * (j * QTb j s) + 7 * L0Tb j s + aTb j s := rfl
  have : p1Tb j s = 2 * (j * QTb j s) + 7 * L0Tb j s + 2 * aTb j s := rfl
  have : p3Tb j s = 2 * (j * QTb j s) + 9 * L0Tb j s + 2 * aTb j s := rfl
  have : p5Tb j s = 2 * (j * QTb j s) + 6 * L0Tb j s + aTb j s := rfl
  have hQ0 : 0 < QTb j s := by omega
  -- region I
  rcases Nat.lt_or_ge y (L0Tb j s) with i | i
  · exact (tbX j s y c i).1
  rcases Nat.lt_or_ge y (L0Tb j s + 2 * (j * QTb j s)) with i | i
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplitT (y - L0Tb j s) (QTb j s) j hQ0 (by omega)
    rcases Nat.lt_or_ge w (L0Tb j s) with i' | i'
    · exact (tb3a j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (2 * L0Tb j s) with i' | i'
    · exact (tb3b j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (3 * L0Tb j s + aTb j s) with i' | i'
    · exact (tb3c j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (4 * L0Tb j s + aTb j s) with i' | i'
    · exact (tb2a j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (5 * L0Tb j s + aTb j s) with i' | i'
    · exact (tb1b j s ρ (by omega) y c (by omega) (by omega)).1
    · exact (tb2c j s ρ hρ y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTb j s) + 2 * L0Tb j s) with i | i
  · exact (tb3a j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTb j s) + 3 * L0Tb j s) with i | i
  · exact (tb3b j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTb j s) + 4 * L0Tb j s + aTb j s) with i | i
  · exact (tb3c j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTb j s) + 5 * L0Tb j s + aTb j s) with i | i
  · exact (tb2a j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTb j s) + 6 * L0Tb j s + aTb j s) with i | i
  · exact (tb1b j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (UETb j s) with i | i
  · exact (tbB5 j s y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (KTb j s) with i | i
  · have h := (tbJ j s (y - UETb j s) (by omega) c).2.1
    rwa [show UETb j s + (y - UETb j s) = y by omega] at h
  rcases Nat.lt_or_ge y (KTb j s + L0Tb j s) with i | i
  · exact (tbB1 j s y c (by omega) (by omega)).1
  -- region II
  rcases Nat.lt_or_ge y (2 * (j * QTb j s) + 9 * L0Tb j s + 2 * aTb j s) with i | i
  · exact memUp (by omega) (tb3a j s 0 (by omega) (y - KTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (2 * (j * QTb j s) + 10 * L0Tb j s + 2 * aTb j s) with i | i
  · exact (tbB3 j s y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (2 * (j * QTb j s) + 10 * L0Tb j s + 2 * aTb j s + 2 * (j * QTb j s)) with i | i
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplitT (y - (2 * (j * QTb j s) + 10 * L0Tb j s + 2 * aTb j s)) (QTb j s) j
      hQ0 (by omega)
    rcases Nat.lt_or_ge w (L0Tb j s + aTb j s) with i' | i'
    · exact memUp (by omega) (tb3c j s ρ (by omega) (y - KTb j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (2 * L0Tb j s + aTb j s) with i' | i'
    · exact (tb1a j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (3 * L0Tb j s + aTb j s) with i' | i'
    · exact memUp (by omega) (tb1b j s ρ (by omega) (y - KTb j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (4 * L0Tb j s + 2 * aTb j s) with i' | i'
    · exact (tb1c j s ρ (by omega) y c (by omega) (by omega)).1
    rcases Nat.lt_or_ge w (5 * L0Tb j s + 2 * aTb j s) with i' | i'
    · have e : (ρ + 1) * QTb j s = ρ * QTb j s + QTb j s := by ring
      exact memUp (by omega) (tb3a j s (ρ + 1) (by omega) (y - KTb j s) c (by omega) (by omega)).2
    · exact (tb2b j s ρ (by omega) y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (4 * (j * QTb j s) + 11 * L0Tb j s + 3 * aTb j s) with i | i
  · exact memUp (by omega) (tb3c j s j le_rfl (y - KTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (4 * (j * QTb j s) + 12 * L0Tb j s + 3 * aTb j s) with i | i
  · exact (tb1a j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (4 * (j * QTb j s) + 13 * L0Tb j s + 3 * aTb j s) with i | i
  · exact memUp (by omega) (tb1b j s j le_rfl (y - KTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (4 * (j * QTb j s) + 14 * L0Tb j s + 4 * aTb j s) with i | i
  · exact (tb1c j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (4 * (j * QTb j s) + 15 * L0Tb j s + 4 * aTb j s) with i | i
  · exact memUp (by omega) (tbB1 j s (y - KTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (4 * (j * QTb j s) + 16 * L0Tb j s + 4 * aTb j s) with i | i
  · exact (tb2b j s j le_rfl y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (PETb j s) with i | i
  · exact memUp (by omega) (tbB3 j s (y - KTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (NTb j s) with i | i
  · have h := (tbJ j s (y - PETb j s) (by omega) c).1
    rwa [show PETb j s + (y - PETb j s) = y by omega] at h
  -- region III
  rcases Nat.lt_or_ge y (NTb j s + L0Tb j s) with i | i
  · exact memUp (by omega) (tbX j s (y - NTb j s) c (by omega)).2
  rcases Nat.lt_or_ge y (4 * (j * QTb j s) + 18 * L0Tb j s + 5 * aTb j s + 2 * (j * QTb j s)) with i | i
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplitT (y - (4 * (j * QTb j s) + 18 * L0Tb j s + 5 * aTb j s)) (QTb j s) j
      hQ0 (by omega)
    rcases Nat.lt_or_ge w (L0Tb j s) with i' | i'
    · exact memUp (by omega) (tb1a j s ρ (by omega) (y - KTb j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (2 * L0Tb j s) with i' | i'
    · exact memUp (by omega) (tb3b j s ρ (by omega) (y - NTb j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (3 * L0Tb j s + aTb j s) with i' | i'
    · exact memUp (by omega) (tb1c j s ρ (by omega) (y - KTb j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (4 * L0Tb j s + aTb j s) with i' | i'
    · exact memUp (by omega) (tb2a j s ρ (by omega) (y - NTb j s) c (by omega) (by omega)).2
    rcases Nat.lt_or_ge w (5 * L0Tb j s + aTb j s) with i' | i'
    · exact memUp (by omega) (tb2b j s ρ (by omega) (y - KTb j s) c (by omega) (by omega)).2
    · exact memUp (by omega) (tb2c j s ρ hρ (y - NTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (6 * (j * QTb j s) + 19 * L0Tb j s + 5 * aTb j s) with i | i
  · exact memUp (by omega) (tb1a j s j le_rfl (y - KTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (6 * (j * QTb j s) + 20 * L0Tb j s + 5 * aTb j s) with i | i
  · exact memUp (by omega) (tb3b j s j le_rfl (y - NTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (6 * (j * QTb j s) + 21 * L0Tb j s + 6 * aTb j s) with i | i
  · exact memUp (by omega) (tb1c j s j le_rfl (y - KTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (6 * (j * QTb j s) + 22 * L0Tb j s + 6 * aTb j s) with i | i
  · exact memUp (by omega) (tb2a j s j le_rfl (y - NTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (6 * (j * QTb j s) + 23 * L0Tb j s + 6 * aTb j s) with i | i
  · exact memUp (by omega) (tb2b j s j le_rfl (y - KTb j s) c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (MTb j s) with i | i
  · exact memUp (by omega) (tbB5 j s (y - NTb j s) c (by omega) (by omega)).2
  -- R = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MTb j s + t := ⟨y - MTb j s, by omega⟩
    exact tbMRun j s t (by omega)
  · have h := (tbJ j s (y - MTb j s) (by omega) false).2.2
    rwa [show MTb j s + (y - MTb j s) = y by omega] at h

lemma s3Tb_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (s3Tb j s t tl).length = (16 * (hPTb j s + 1) + 8 * (hLTb j s + 1) + 4) + tl.length := by
  simp only [s3Tb, zevA_length, zig_length]; ring
lemma sbTb_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (sbTb j s t tl).length = 3 * (16 * (hPTb j s + 1) + 8 * (hLTb j s + 1) + 4) + tl.length := by
  simp only [sbTb, s1Tb, s2Tb, s3Tb, zevA_length, zup_length, zig_length, zigU_length]; ring

lemma s3Tb_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (8 * (hPTb j s + 1) + 4 * (hLTb j s + 1) + 2) + scN tl ≤ scN (s3Tb j s t tl) := by
  unfold s3Tb
  have h3 := zig_scN (KTb j s) (3 * L0Tb j s + 2 * (t * QTb j s)) (hLTb j s + 1) tl
  have h2 := zevA_scN (NTb j s) (2 * L0Tb j s + 2 * (t * QTb j s)) (hPTb j s + 1)
    (zig (KTb j s) (3 * L0Tb j s + 2 * (t * QTb j s)) (hLTb j s + 1) tl)
  have h1 := zevA_scN (KTb j s) (L0Tb j s + 2 * (t * QTb j s)) (hPTb j s + 1)
    (zevA (NTb j s) (2 * L0Tb j s + 2 * (t * QTb j s)) (hPTb j s + 1)
      (zig (KTb j s) (3 * L0Tb j s + 2 * (t * QTb j s)) (hLTb j s + 1) tl))
  omega
lemma s1Tb_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (s1Tb j s t tl).length = (16 * (hPTb j s + 1) + 8 * (hLTb j s + 1) + 4) + tl.length := by
  simp only [s1Tb, zevA_length, zup_length, zig_length]; ring

lemma length_YTb : (YTb j s).length = 2 * mTb j s := by
  simp only [YTb, Tb2, Tb3, Tb4, Tb5, Tb6, tailTb, tlTb, jTb, zevD_length, colE_length, zerD_length, zup_length,
    zigU_length, zevA_length, length_blk (runTb j s) 1 (fun t => by simp [runTb]), List.length_append,
    c1L_length, s3Tb_length, s1Tb_length, length_rep (sbTb j s) _ (sbTb_length j s), List.length_cons,
    List.length_nil]
  simp only [mTb, hPTb, hLTb, nATb, aTb, bTb]; ring

lemma s1Tb_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (8 * (hPTb j s + 1) + 4 * (hLTb j s + 1) + 2) + scN tl ≤ scN (s1Tb j s t tl) := by
  unfold s1Tb
  have h3 := zig_scN (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 13 * L0Tb j s + 3 * aTb j s)
    (hLTb j s + 1) tl
  have h2 := zup_scN (KTb j s) (2 * (t * QTb j s) + 5 * L0Tb j s + aTb j s) (hPTb j s + 1)
    (zig (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 13 * L0Tb j s + 3 * aTb j s) (hLTb j s + 1) tl)
  have h1 := zevA_scN (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 11 * L0Tb j s + 3 * aTb j s)
    (hPTb j s + 1) (zup (KTb j s) (2 * (t * QTb j s) + 5 * L0Tb j s + aTb j s) (hPTb j s + 1)
      (zig (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 13 * L0Tb j s + 3 * aTb j s) (hLTb j s + 1) tl))
  omega
lemma s2Tb_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (8 * (hPTb j s + 1) + 4 * (hLTb j s + 1) + 2) + scN tl ≤ scN (s2Tb j s t tl) := by
  unfold s2Tb
  have h3 := zigU_scN (NTb j s) (2 * (t * QTb j s) + 6 * L0Tb j s + aTb j s) (hLTb j s + 1) tl
  have h2 := zup_scN (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 15 * L0Tb j s + 4 * aTb j s)
    (hPTb j s + 1) (zigU (NTb j s) (2 * (t * QTb j s) + 6 * L0Tb j s + aTb j s) (hLTb j s + 1) tl)
  have h1 := zup_scN (NTb j s) (2 * (t * QTb j s) + 4 * L0Tb j s + aTb j s) (hPTb j s + 1)
    (zup (KTb j s) (2 * (j * QTb j s) + 2 * (t * QTb j s) + 15 * L0Tb j s + 4 * aTb j s) (hPTb j s + 1)
      (zigU (NTb j s) (2 * (t * QTb j s) + 6 * L0Tb j s + aTb j s) (hLTb j s + 1) tl))
  omega
lemma sbTb_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    3 * (8 * (hPTb j s + 1) + 4 * (hLTb j s + 1) + 2) + scN tl ≤ scN (sbTb j s t tl) := by
  unfold sbTb
  have h3 := s3Tb_scN j s (t + 1) tl
  have h2 := s2Tb_scN j s t (s3Tb j s (t + 1) tl)
  have h1 := s1Tb_scN j s t (s2Tb j s t (s3Tb j s (t + 1) tl))
  omega

lemma spokes_YTb : 2 * mTb j s ≤ 3 * scN (YTb j s) + 1 := by
  have h1 := zerD_scN (KTb j s) (p1Tb j s) (hPTb j s + 1) (jTb j s ++ Tb2 j s)
  have h2 := scN_append (jTb j s) (Tb2 j s)
  have h3 : scN (jTb j s) = 2 := by simp [jTb, scN]
  have h4 := colE_scN (PETb j s) (MTb j s) (UETb j s) 0 (nATb j s + 1) (Tb3 j s)
  have h5 := zevD_scN (KTb j s) (p3Tb j s) (hPTb j s + 1)
    (c1L (sgTb j s) (KTb j s) ++ zup (NTb j s) (p5Tb j s) (hPTb j s + 1) (Tb4 j s))
  have h6 := scN_c1L (sgTb j s) (KTb j s) (zup (NTb j s) (p5Tb j s) (hPTb j s + 1) (Tb4 j s))
  have h7 := zup_scN (NTb j s) (p5Tb j s) (hPTb j s + 1) (Tb4 j s)
  have h8 := scN_blk (runTb j s) 0 (fun _ => Nat.zero_le _) (aTb j s) 0 (Tb5 j s)
  have h9 := zevA_scN (NTb j s) 0 (hPTb j s + 1) (s3Tb j s 0 (Tb6 j s))
  have h10 := s3Tb_scN j s 0 (Tb6 j s)
  have h11 := scN_rep (sbTb j s) _ (sbTb_scN j s) j 0 (tailTb j s)
  have h11' := s1Tb_scN j s j (tlTb j s)
  have h12 := zup_scN (NTb j s) (2 * (j * QTb j s) + 4 * L0Tb j s + aTb j s)
    (hPTb j s + 1) (zigU (KTb j s) (2 * (j * QTb j s) + 2 * (j * QTb j s) + 15 * L0Tb j s + 4 * aTb j s) (hPTb j s) [])
  have h13 := zigU_scN (KTb j s) (2 * (j * QTb j s) + 2 * (j * QTb j s) + 15 * L0Tb j s + 4 * aTb j s) (hPTb j s) []
  have eS : 4 * (hPTb j s + 1) + 2 + 4 * (nATb j s + 1) + 4 * (hPTb j s + 1) + 2 + 4 * (hPTb j s + 1) +
      4 * (hPTb j s + 1) + (8 * (hPTb j s + 1) + 4 * (hLTb j s + 1) + 2) +
      j * (3 * (8 * (hPTb j s + 1) + 4 * (hLTb j s + 1) + 2)) + (8 * (hPTb j s + 1) + 4 * (hLTb j s + 1) + 2) +
      4 * (hPTb j s + 1) + (4 * hPTb j s + 2) + aTb j s = mTb j s := by
    simp only [mTb, hPTb, hLTb, nATb, aTb, bTb]; ring
  have ea := tb_a j s
  have h3a : 3 * aTb j s ≤ mTb j s := by
    have : 3 ≤ aTb j s := by omega
    simp only [mTb]; nlinarith
  simp only [YTb, Tb2, Tb3, Tb4, Tb5, Tb6, tailTb, tlTb, mul_zero] at *
  omega

set_option hygiene false in
/-- a polynomial identity mod m in (j, s, t) -/
local macro "zTb" : tactic => `(tactic| ((simp only [bTb, aTb, nATb, L0Tb, hPTb, L1Tb, hLTb, QTb, KTb, NTb, MTb,
    PETb, UETb, sgTb, p1Tb, p3Tb, p5Tb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    Nat.cast_pow]) <;>
  first | ring1 | linear_combination h0 | linear_combination -h0))

set_option hygiene false in
/-- one step of the (T2b) path -/
local macro "sTb" : tactic => `(tactic| (try beta_reduce) <;> first
  | (apply eOO; zTb)
  | (apply eOOn; zTb)
  | (apply sIp hDK; zTb)
  | (apply sIm hDK; zTb)
  | (apply sIp hDN; zTb)
  | (apply sIm hDN; zTb)
  | exact eOI _
  | exact eIO _)

open Classical in
/-- **Family (T2), b = 18j + 24, in Lean**: for b = 18j + 24, a = 2sb + 6j + 7, m = a² + b² and
k = (6j + 7)Λ₀ + (2j + 2)a, Λ₀ = b + 2sa (so bk + a = (6j + 7)m), GP(m, k) has Fair Traversal. -/
theorem ft_unifT2b {m : ℕ} [NeZero m] (hm : m = mTb j s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (KTb j s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (KTb j s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have hm0 : ((mTb j s : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  have h0 := hm0
  simp only [mTb, bTb, aTb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h0
  have hDK : ((KTb j s : ℕ) : ZMod m) = (((KTb j s : ℕ) : ℤ) : ZMod m) ∨
      ((KTb j s : ℕ) : ZMod m) = -(((KTb j s : ℕ) : ℤ) : ZMod m) := Or.inl (Int.cast_natCast _).symm
  have hDN : ((NTb j s : ℕ) : ZMod m) = (((KTb j s : ℕ) : ℤ) : ZMod m) ∨
      ((NTb j s : ℕ) : ZMod m) = -(((KTb j s : ℕ) : ℤ) : ZMod m) := Or.inr (by
    rw [Int.cast_natCast]
    have h := congrArg (fun x : ℕ => (x : ZMod m)) (tb_m j s)
    simp only [Nat.cast_add, hm0] at h
    linear_combination -h)
  have hkk : (((KTb j s : ℕ) : ℤ) : ZMod m) * (((KTb j s : ℕ) : ℤ) : ZMod m) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) (tb_kk j s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, hm0, mul_zero] at h
    rw [Int.cast_natCast]; linear_combination h
  have hm3 : 3 ≤ m := by
    have : 3 ≤ bTb j ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ bTb j by simp only [bTb]; omega) 2)
    rw [hm, mTb]; exact le_trans this (Nat.le_add_left _ _)
  refine ft_of_ylist (k := ((KTb j s : ℕ) : ℤ)) hm3 hkk 1 1 (by ring) (YTb j s) (by rw [hm]; exact length_YTb j s)
    (by rw [hm]; exact cover_YTb j s) ?_ (by rw [hm]; exact spokes_YTb j s)
  -- the blocks
  have hc3 : ∀ t tl, List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((3 * L0Tb j s + 2 * (t * QTb j s) + 2 * (hLTb j s + 1) + KTb j s, false) :: tl) →
      List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (s3Tb j s t tl) := by
    intro t tl h
    unfold s3Tb
    refine zevA_chain _ _ _ _ hDK ?_
    refine jn (zevA_head _ _ _ _) (by sTb) (zevA_chain _ _ _ _ hDN ?_)
    exact jn (zig_head _ _ _ _) (by sTb) (zig_chain _ _ _ _ hDK h)
  have hc1 : ∀ t tl, List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((2 * (j * QTb j s) + 2 * (t * QTb j s) + 13 * L0Tb j s + 3 * aTb j s + 2 * (hLTb j s + 1) + KTb j s, false)
        :: tl) →
      List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (s1Tb j s t tl) := by
    intro t tl h
    unfold s1Tb
    refine zevA_chain _ _ _ _ hDK ?_
    refine jn (zup_head _ _ _ _) (by sTb) (zup_chain _ _ _ _ hDK ?_)
    exact jn (zig_head _ _ _ _) (by sTb) (zig_chain _ _ _ _ hDK h)
  have hc2 : ∀ t tl, List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((2 * (t * QTb j s) + 6 * L0Tb j s + aTb j s + 2 * (hLTb j s + 1), false) :: tl) →
      List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (s2Tb j s t tl) := by
    intro t tl h
    unfold s2Tb
    refine zup_chain _ _ _ _ hDN ?_
    refine jn (zup_head _ _ _ _) (by sTb) (zup_chain _ _ _ _ hDK ?_)
    exact jn (zigU_head _ _ _ _) (by sTb) (zigU_chain _ _ _ _ hDN h)
  have hcb : ∀ t tl, List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true)
      ((3 * L0Tb j s + 2 * ((t + 1) * QTb j s) + 2 * (hLTb j s + 1) + KTb j s, false) :: tl) →
      List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (sbTb j s t tl) := by
    intro t tl h
    unfold sbTb
    refine hc1 t _ (jn (zup_head _ _ _ _) (by sTb) (hc2 t _ (jn (zevA_head _ _ _ _) (by sTb) (hc3 (t + 1) tl h))))
  have hfin : ∃ r, tailTb j s =
      (2 * (j * QTb j s) + 2 * ((0 + j) * QTb j s) + 11 * L0Tb j s + 3 * aTb j s + 2 * 0, false) :: r := by
    obtain ⟨r, hr⟩ := zevA_head (KTb j s) (2 * (j * QTb j s) + 2 * (j * QTb j s) + 11 * L0Tb j s + 3 * aTb j s)
      (hPTb j s) (zup (KTb j s) (2 * (j * QTb j s) + 5 * L0Tb j s + aTb j s) (hPTb j s + 1)
        (zig (KTb j s) (2 * (j * QTb j s) + 2 * (j * QTb j s) + 13 * L0Tb j s + 3 * aTb j s) (hLTb j s + 1)
          (tlTb j s)))
    exact ⟨r, by rw [zero_add]; exact hr⟩
  have h6 : List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (Tb6 j s) := by
    unfold Tb6
    refine rep_chain0 _ (sbTb j s)
      (fun t => (2 * (j * QTb j s) + 2 * (t * QTb j s) + 11 * L0Tb j s + 3 * aTb j s + 2 * 0, false))
      (fun t => (3 * L0Tb j s + 2 * ((t + 1) * QTb j s) + 2 * (hLTb j s + 1) + KTb j s, false))
      (fun t tl => zevA_head _ _ _ _) hcb (fun t => by sTb) j 0 _ hfin ?_
    unfold tailTb
    refine hc1 j _ ?_
    unfold tlTb
    refine jn (zup_head _ _ _ _) (by sTb) (zup_chain _ _ _ _ hDN ?_)
    exact jn (zigU_head _ _ _ _) (by sTb) (zigU_chain _ _ _ _ hDK (List.isChain_singleton _))
  obtain ⟨r6, hr6⟩ := rep_head0 (sbTb j s)
    (fun t => (2 * (j * QTb j s) + 2 * (t * QTb j s) + 11 * L0Tb j s + 3 * aTb j s + 2 * 0, false))
    (fun t tl => zevA_head _ _ _ _) j 0 (tailTb j s) hfin
  have h5 : List.IsChain (fun a b => stepB m ((KTb j s : ℕ) : ℤ) (emb 1 a) (emb 1 b) = true) (Tb5 j s) := by
    unfold Tb5
    refine zevA_chain _ _ _ _ hDN ?_
    refine jn (zevA_head _ _ _ _) (by sTb) (hc3 0 _ ?_)
    unfold Tb6 at h6 ⊢
    rw [hr6] at h6 ⊢
    exact List.isChain_cons_cons.2 ⟨by sTb, h6⟩
  -- the start
  unfold YTb
  refine zerD_chain _ _ _ _ hDK ?_
  simp only [jTb, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨by sTb, by sTb, by sTb, by sTb, by sTb, ?_⟩
  unfold Tb2
  refine jn (colE_head _ _ _ _ _ _) (by sTb) (colE_chain _ _ _ _ _ _ _ hDK (by zTb) (by zTb) ?_)
  unfold Tb3
  refine jn (zevD_head _ _ _ _) (by sTb) (zevD_chain _ _ _ _ hDK ?_)
  refine jn (c1L_head _ _ _) (by sTb) (c1L_chain _ _ _ hDK ?_)
  refine jn (zup_head _ _ _ _) (by sTb) (zup_chain _ _ _ _ hDN ?_)
  unfold Tb4
  obtain ⟨r2, hr2⟩ : ∃ r, blk (runTb j s) 0 (aTb j s) (Tb5 j s) = (MTb j s + 0, false) :: r :=
    ⟨blk (runTb j s) 1 (2 * nATb j s + 2) (Tb5 j s), by rw [tb_a]; rfl⟩
  rw [hr2, List.isChain_cons_cons]
  refine ⟨by sTb, ?_⟩
  rw [← hr2]
  refine chain_blk' _ (runTb j s) (fun t => (MTb j s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) (aTb j s) 0 _
    (by rw [tb_a]; omega) (fun t' ht' => ?_)
  · simp only [runTb, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    sTb
  obtain rfl : t' = 2 * nATb j s + 2 := by rw [tb_a] at ht'; omega
  simp only [runTb, List.cons_append, List.nil_append]
  unfold Tb5 at h5 ⊢
  obtain ⟨r5, hr5⟩ := zevA_head (NTb j s) 0 (hPTb j s) (s3Tb j s 0 (Tb6 j s))
  rw [hr5] at h5 ⊢
  exact List.isChain_cons_cons.2 ⟨by sTb, h5⟩

end T2b

/-! ## The class (T2) for every admissible (a, b) and every k with bk ≡ −a (mod m) -/

lemma ta_bK (j s : ℕ) : bTa j * KTa j s + aTa j s = (12 * j + 11) * mTa j s := by
  simp only [mTa, KTa, QTa, L0Ta, aTa, bTa]; ring
lemma tb_bK (j s : ℕ) : bTb j * KTb j s + aTb j s = (6 * j + 7) * mTb j s := by
  simp only [mTb, KTb, QTb, L0Tb, aTb, bTb]; ring

open Classical in
/-- **Family (T2) for every k with bk ≡ −a**: b ≥ 18, b ≡ 0 (mod 6), gcd((b − 3)/3, b) = 1,
a ≡ (b − 3)/3 (mod 2b) (via `ft_unifT2a` for b ≡ 0, `ft_unifT2b` for b ≡ 6 (mod 18)). -/
theorem ft_unifT2_core {m : ℕ} [NeZero m] (a b : ℕ) (k : ℤ) (hb : 18 ≤ b) (hb6 : b % 6 = 0)
    (hcop : Nat.gcd ((b - 3) / 3) b = 1) (ha : a % (2 * b) = (b - 3) / 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (u v : Fin r → ZMod m × Bool) (P : ∀ i, (gp m k).Walk (u i) (v i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m k).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have h18 : b % 18 = 0 ∨ b % 18 = 6 := by
    by_contra hc
    have h3c : 3 ∣ (b - 3) / 3 := by omega
    have h3b : 3 ∣ b := by omega
    have h := Nat.dvd_gcd h3c h3b
    rw [hcop] at h
    exact absurd h (by norm_num)
  have hdm := Nat.div_add_mod a (2 * b)
  generalize a / (2 * b) = s at hdm
  rw [ha] at hdm
  have hk' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  push_cast at hk'
  rcases h18 with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, b = bTa j := ⟨(b - 18) / 18, by simp only [bTa]; omega⟩
    have eb : bTa j = 18 * j + 18 := rfl
    rw [show (bTa j - 3) / 3 = 6 * j + 5 by omega] at hdm
    obtain rfl : a = aTa j s := by simp only [aTa]; rw [← hdm]; ring
    have hm' : m = mTa j s := hm
    have h0 : ((mTa j s : ℕ) : ZMod m) = 0 := by rw [← hm']; exact ZMod.natCast_self m
    have hu := three_unitT m (aTa j s) (bTa j) (by omega)
      (by have : aTa j s = 3 * (2 * s * (6 * j + 6) + 2 * j + 1) + 2 := by simp only [aTa, bTa]; ring
          omega) hm
    have hbK := congrArg (fun x : ℕ => (x : ZMod m)) (ta_bK j s)
    have he := congrArg (fun x : ℕ => (x : ZMod m))
      (show (6 * s + 1) * bTa j = 3 * aTa j s + 3 by simp only [aTa, bTa]; ring)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hbK he
    have h3 : ((3 : ℕ) : ZMod m) * ((k : ZMod m) - (KTa j s : ZMod m)) = 0 := by
      push_cast
      linear_combination ((KTa j s : ZMod m) - (k : ZMod m)) * he +
        (6 * (s : ZMod m) + 1 + 3 * (KTa j s : ZMod m)) * hk' -
        (6 * (s : ZMod m) + 1 + 3 * (k : ZMod m)) * hbK -
        (6 * (s : ZMod m) + 1 + 3 * (k : ZMod m)) * (12 * (j : ZMod m) + 11) * h0
    have hx := (IsUnit.mul_right_eq_zero hu).1 h3
    have hkm : ((k : ℤ) : ZMod m) = (((KTa j s : ℕ) : ℤ) : ZMod m) := by
      push_cast; linear_combination hx
    rw [gp_castF m k _ hkm]
    exact ft_unifT2a j s hm'
  · obtain ⟨j, rfl⟩ : ∃ j, b = bTb j := ⟨(b - 24) / 18, by simp only [bTb]; omega⟩
    have eb : bTb j = 18 * j + 24 := rfl
    rw [show (bTb j - 3) / 3 = 6 * j + 7 by omega] at hdm
    obtain rfl : a = aTb j s := by simp only [aTb]; rw [← hdm]; ring
    have hm' : m = mTb j s := hm
    have h0 : ((mTb j s : ℕ) : ZMod m) = 0 := by rw [← hm']; exact ZMod.natCast_self m
    have hu := three_unitT m (aTb j s) (bTb j) (by omega)
      (by have : aTb j s = 3 * (2 * s * (6 * j + 8) + 2 * j + 2) + 1 := by simp only [aTb, bTb]; ring
          omega) hm
    have hbK := congrArg (fun x : ℕ => (x : ZMod m)) (tb_bK j s)
    have he := congrArg (fun x : ℕ => (x : ZMod m))
      (show (6 * s + 1) * bTb j = 3 * aTb j s + 3 by simp only [aTb, bTb]; ring)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hbK he
    have h3 : ((3 : ℕ) : ZMod m) * ((k : ZMod m) - (KTb j s : ZMod m)) = 0 := by
      push_cast
      linear_combination ((KTb j s : ZMod m) - (k : ZMod m)) * he +
        (6 * (s : ZMod m) + 1 + 3 * (KTb j s : ZMod m)) * hk' -
        (6 * (s : ZMod m) + 1 + 3 * (k : ZMod m)) * hbK -
        (6 * (s : ZMod m) + 1 + 3 * (k : ZMod m)) * (6 * (j : ZMod m) + 7) * h0
    have hx := (IsUnit.mul_right_eq_zero hu).1 h3
    have hkm : ((k : ℤ) : ZMod m) = (((KTb j s : ℕ) : ℤ) : ZMod m) := by
      push_cast; linear_combination hx
    rw [gp_castF m k _ hkm]
    exact ft_unifT2b j s hm'

end FTGPU

#print axioms FTGPU.ft_unifT1
#print axioms FTGPU.ft_unifT1_core
#print axioms FTGPU.ft_unifT2a
#print axioms FTGPU.ft_unifT2b
#print axioms FTGPU.ft_unifT2_core
