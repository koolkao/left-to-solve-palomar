/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPUnifG

/-!
# Theorem 9.12 (D) in Lean for every even b ≥ 4 and every s ≥ 0 (new in v1.16.0)

Class (D): a = 2(s + 1)b − 1 (a ≡ 2b − 1 (mod 2b)), m = a² + b², Λ = b + 2(s + 1)a, k = −Λ. Then bΛ = m + a, so
bk ≡ −a (mod m), and Λ² + 1 = (4(s + 1)² + 1)·m, so k² ≡ −1. In the Lean names a = 2X + 3.

The paths are Theorems D0 (b = 4n + 4) and D2 (b = 4n + 6) of `reviews/gp-uniform-fable-proof-CD.md` in rim
coordinates (q = 1; R₀ = [M, m) is the outer run, the D cells of R are handled inside the blocks and end pieces;
M = m − a, P = M − Λ, u = Λ − a):

* D0: the band `zerD Λ 0` (chains 0, 1), the outer run R₀ (m − 1, …, M, descending), the band `zigD Λ (m − 2Λ)`,
  n blocks `GDt` on [Λ + u + 4iΛ, Λ + u + 4(i + 1)Λ) (descending i), a 9-cell piece and band 0 as (a − 1)/2
  double columns `colC P M u 1`;
* D2: the band `zig Λ 1`, 2 cells (Λ + u − 1, Λ + u), the band `zevA Λ (Λ + u + 1)`, 1 cell (2Λ + u − 1), an 11-cell piece (2Λ + u → M, P → P − 1 → M − 1), the run
  M, …, m − 1, a 9-cell piece (0 → Λ, Λ − 1 → m − 1 → m − 1 − Λ), (a − 3)/2 descending double columns
  `colE P M u 2`, a 12-cell piece, n blocks `GCt` on [3Λ + u + 4jΛ, 3Λ + u + 4(j + 1)Λ) and the band
  `zevA Λ ((b − 3)Λ + u)`.

Everything is symbolic in (n, s): no `decide`.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

attribute [local irreducible] stepB emb

/-! ## D0: b = 4n + 4 -/

section D0
variable (n s : ℕ)

def bD0 : ℕ := 4 * n + 4
/-- X = (a − 3)/2 -/
def XD0 : ℕ := 4 * (s + 1) * n + 4 * s + 2
/-- a = 2(s + 1)b − 1 = 2X + 3 -/
def aD0 : ℕ := 2 * XD0 n s + 3
/-- Λ = b + 2(s + 1)a -/
def LD0 : ℕ := bD0 n + 2 * (s + 1) * aD0 n s
def mD0 : ℕ := aD0 n s ^ 2 + bD0 n ^ 2
/-- H = (Λ − a − 3)/2 -/
def HD0 : ℕ := (2 * s + 1) * (XD0 n s + 1) + s + 2 * n + 1
/-- u = Λ − a -/
def uD0 : ℕ := 2 * HD0 n s + 3
/-- v = Λ − 2a -/
def vD0 : ℕ := bD0 n + 2 * s * aD0 n s
/-- M = m − a = (b − 1)Λ + v -/
def MD0 : ℕ := (4 * n + 3) * LD0 n s + vD0 n s
/-- P = M − Λ -/
def PD0 : ℕ := (4 * n + 2) * LD0 n s + vD0 n s
/-- Z = m − 2Λ = (b − 3)Λ + u -/
def ZD0 : ℕ := (4 * n + 1) * LD0 n s + uD0 n s
/-- G = (Λ − 4)/2 -/
def GD0 : ℕ := XD0 n s + HD0 n s + 1

lemma d0_m : mD0 n s = MD0 n s + aD0 n s := by simp only [mD0, MD0, aD0, LD0, bD0, vD0, XD0]; ring
lemma d0_M : MD0 n s = PD0 n s + LD0 n s := by simp only [MD0, PD0]; ring
lemma d0_L : LD0 n s = 2 * XD0 n s + 2 * HD0 n s + 6 := by simp only [LD0, XD0, HD0, aD0, bD0]; ring
lemma d0_u : uD0 n s + aD0 n s = LD0 n s := by rw [d0_L]; simp only [uD0, aD0]; ring
lemma d0_G : LD0 n s = 2 * GD0 n s + 4 := by rw [d0_L, GD0]; ring
lemma d0_Z : ZD0 n s + 2 * LD0 n s = mD0 n s := by
  simp only [ZD0, mD0, LD0, uD0, HD0, aD0, XD0, bD0]; ring
lemma d0_P : PD0 n s = ZD0 n s + 2 * HD0 n s + 3 := by
  simp only [PD0, ZD0, uD0, vD0, LD0, HD0, aD0, XD0, bD0]; ring
lemma d0_kk : LD0 n s ^ 2 + 1 = (4 * (s + 1) ^ 2 + 1) * mD0 n s := by
  simp only [LD0, mD0, aD0, XD0, bD0]; ring

def runD0 (t : ℕ) : List (ℕ × Bool) := [(MD0 n s + t, false)]
def litD0 : List (ℕ × Bool) :=
  [(LD0 n s + 2 * HD0 n s + 2, false), (LD0 n s + 2 * HD0 n s + 2, true), (2 * HD0 n s + 2, true),
   (2 * HD0 n s + 2, false), (uD0 n s, false), (uD0 n s, true), (MD0 n s, true), (PD0 n s, true), (PD0 n s, false)]
def blkD0 (i : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  GDt (LD0 n s) (GD0 n s) (LD0 n s + uD0 n s + 4 * i * LD0 n s) tl

def D0T5 : List (ℕ × Bool) := blk (colC (PD0 n s) (MD0 n s) (uD0 n s) 1) 0 (XD0 n s + 1) []
def D0T4 : List (ℕ × Bool) := litD0 n s ++ D0T5 n s
def D0T3 : List (ℕ × Bool) := repD (blkD0 n s) 0 n (D0T4 n s)
def D0T2 : List (ℕ × Bool) := zigD (LD0 n s) (ZD0 n s) (HD0 n s + 1) (D0T3 n s)
def D0T1 : List (ℕ × Bool) := blkD (runD0 n s) 0 (aD0 n s) (D0T2 n s)
/-- **the Hamiltonian path of Theorem 9.12 (D), b = 4n + 4** -/
def YD0p : List (ℕ × Bool) := zerD (LD0 n s) 0 (HD0 n s + 1) (D0T1 n s)

lemma d0mT1 {x : ℕ × Bool} (hx : x ∈ D0T1 n s) : x ∈ YD0p n s := zerD_mem_tl _ _ _ _ hx
lemma d0mRun (t : ℕ) (ht : t < aD0 n s) : (MD0 n s + t, false) ∈ YD0p n s :=
  d0mT1 n s (mem_blkD _ 0 _ t (by simp [runD0]) _ ht)
lemma d0mT2 {x : ℕ × Bool} (hx : x ∈ D0T2 n s) : x ∈ YD0p n s := d0mT1 n s (mem_blkD_tl _ _ _ hx _)
lemma d0mT3 {x : ℕ × Bool} (hx : x ∈ D0T3 n s) : x ∈ YD0p n s := d0mT2 n s (zigD_mem_tl _ _ _ _ hx)
lemma d0mBlk (i : ℕ) (hi : i < n) (y : ℕ) (c : Bool) (h1 : LD0 n s + uD0 n s + 4 * i * LD0 n s ≤ y)
    (h2 : y < LD0 n s + uD0 n s + 4 * i * LD0 n s + 4 * LD0 n s) : (y, c) ∈ YD0p n s :=
  d0mT3 n s (mem_repD (blkD0 n s) (fun _ _ _ h => GDt_mem_tl _ _ _ _ h) 0 _ i
    (fun tl => by rw [zero_add]; exact GDt_mem _ _ _ (d0_G n s) tl y c h1 h2) n hi)
lemma d0mT4 {x : ℕ × Bool} (hx : x ∈ D0T4 n s) : x ∈ YD0p n s :=
  d0mT3 n s (mem_repD_tl (blkD0 n s) (fun _ _ _ h => GDt_mem_tl _ _ _ _ h) _ _ hx _)
lemma d0mLit {x : ℕ × Bool} (hx : x ∈ litD0 n s) : x ∈ YD0p n s := d0mT4 n s (List.mem_append_left _ hx)
lemma d0mT5 {x : ℕ × Bool} (hx : x ∈ D0T5 n s) : x ∈ YD0p n s := d0mT4 n s (List.mem_append_right _ hx)

lemma length_YD0 : (YD0p n s).length = 2 * mD0 n s := by
  simp only [YD0p, D0T1, D0T2, D0T3, D0T4, D0T5, zerD_length, zigD_length,
    length_blkD (runD0 n s) 1 (fun t => by simp [runD0]),
    List.length_append, length_repD (blkD0 n s) (16 * GD0 n s + 32) (fun t tl => GDt_length _ _ _ _),
    colC_length, litD0, List.length_cons, List.length_nil]
  have := d0_m n s; have := d0_M n s; have := d0_L n s; have hG := d0_G n s; have := d0_Z n s
  have := d0_P n s; have := d0_u n s
  have e1 : n * (16 * GD0 n s + 32) = 8 * (n * LD0 n s) := by rw [hG]; ring
  have e2 : ZD0 n s = 4 * (n * LD0 n s) + LD0 n s + uD0 n s := by simp only [ZD0]; ring
  simp only [aD0, uD0] at *
  omega

lemma spokes_YD0 : 4 * (n * LD0 n s) + 8 * HD0 n s + 4 * XD0 n s + 18 ≤ scN (YD0p n s) + 4 * n := by
  have h1 := zerD_scN (LD0 n s) 0 (HD0 n s + 1) (D0T1 n s)
  have h2 := scN_blkD (runD0 n s) 0 (fun t => Nat.zero_le _) 0 (D0T2 n s) (aD0 n s)
  have h3 := zigD_scN (LD0 n s) (ZD0 n s) (HD0 n s + 1) (D0T3 n s)
  have h4 := scN_repD (blkD0 n s) (8 * GD0 n s + 12) (fun t tl => GDt_scN _ _ _ _) 0 (D0T4 n s) n
  have h5 := scN_append (litD0 n s) (D0T5 n s)
  have h6 : scN (litD0 n s) = 4 := by simp [litD0, scN]
  have h7 := colC_scN (PD0 n s) (MD0 n s) (uD0 n s) 1 (XD0 n s + 1) []
  have hG := d0_G n s
  have e1 : n * (8 * GD0 n s + 12) + 4 * n = 4 * (n * LD0 n s) := by rw [hG]; ring
  simp only [YD0p, D0T1, D0T2, D0T3, D0T4, D0T5] at *
  omega

lemma d0_spk (sc : ℕ) (h : 4 * (n * LD0 n s) + 8 * HD0 n s + 4 * XD0 n s + 18 ≤ sc + 4 * n) :
    2 * mD0 n s ≤ 3 * sc + 1 := by
  have := d0_L n s
  have e1 : mD0 n s = 4 * (n * LD0 n s) + LD0 n s + uD0 n s + 2 * LD0 n s := by
    rw [← d0_Z]; simp only [ZD0]; ring
  have e2 : 3 * n ≤ n * LD0 n s := by
    have h3 : 3 ≤ LD0 n s := by omega
    nlinarith
  simp only [uD0] at e1
  omega

lemma cover_YD0 : ∀ y < mD0 n s, ∀ c, (y, c) ∈ YD0p n s := by
  intro y hy c
  have := d0_m n s; have := d0_M n s; have := d0_L n s; have := d0_u n s; have := d0_Z n s
  have := d0_P n s
  have hZ : ZD0 n s = LD0 n s + uD0 n s + n * (4 * LD0 n s) := by simp only [ZD0]; ring
  have ha : aD0 n s = 2 * XD0 n s + 3 := rfl
  have hu : uD0 n s = 2 * HD0 n s + 3 := rfl
  rcases Nat.lt_or_ge y (2 * HD0 n s + 2) with h1 | h1
  · exact (zerD_mem _ 0 _ _ y c (by omega) (by omega)).1
  rcases Nat.lt_or_ge y (uD0 n s + 1) with h2 | h2
  · rcases (by omega : y = 2 * HD0 n s + 2 ∨ y = uD0 n s) with rfl | rfl <;>
      exact d0mLit n s (by cases c <;> simp [litD0])
  rcases Nat.lt_or_ge y (LD0 n s) with h3 | h3
  · obtain ⟨x, rfl⟩ : ∃ x, y = uD0 n s + 1 + x := ⟨y - (uD0 n s + 1), by omega⟩
    exact d0mT5 n s (colC_mem _ _ _ 1 _ _ x (by omega) c).2.1
  rcases Nat.lt_or_ge y (LD0 n s + 2 * HD0 n s + 2) with h4 | h4
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + LD0 n s := ⟨y - LD0 n s, by omega⟩
    exact (zerD_mem _ 0 _ _ y' c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (LD0 n s + uD0 n s) with h5 | h5
  · obtain rfl : y = LD0 n s + 2 * HD0 n s + 2 := by omega
    exact d0mLit n s (by cases c <;> simp [litD0])
  -- the blocks
  rcases Nat.lt_or_ge y (ZD0 n s) with h6 | h6
  · have hL0 : 0 < 4 * LD0 n s := by omega
    have hdm := Nat.div_add_mod (y - (LD0 n s + uD0 n s)) (4 * LD0 n s)
    have hlt := Nat.mod_lt (y - (LD0 n s + uD0 n s)) hL0
    have hi : (y - (LD0 n s + uD0 n s)) / (4 * LD0 n s) < n := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
    generalize (y - (LD0 n s + uD0 n s)) / (4 * LD0 n s) = i at hdm hi
    generalize (y - (LD0 n s + uD0 n s)) % (4 * LD0 n s) = w at hdm hlt
    have e : 4 * i * LD0 n s = 4 * LD0 n s * i := by ring
    exact d0mBlk n s i hi y c (by omega) (by omega)
  -- the band zigD, lower row; P; band 0 (P side); the upper row
  rcases Nat.lt_or_ge y (PD0 n s) with h7 | h7
  · exact d0mT2 n s (zigD_mem _ _ _ _ y c h6 (by omega)).1
  rcases Nat.lt_or_ge y (PD0 n s + 1) with h8 | h8
  · obtain rfl : y = PD0 n s := by omega
    exact d0mLit n s (by cases c <;> simp [litD0])
  rcases Nat.lt_or_ge y (PD0 n s + 1 + 2 * (XD0 n s + 1)) with h9 | h9
  · obtain ⟨x, rfl⟩ : ∃ x, y = PD0 n s + 1 + x := ⟨y - (PD0 n s + 1), by omega⟩
    exact d0mT5 n s (colC_mem _ _ _ 1 _ _ x (by omega) c).1
  rcases Nat.lt_or_ge y (MD0 n s) with h10 | h10
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + LD0 n s := ⟨y - LD0 n s, by omega⟩
    exact d0mT2 n s (zigD_mem _ _ _ _ y' c (by omega) (by omega)).2
  -- R₀ = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MD0 n s + t := ⟨y - MD0 n s, by omega⟩
    exact d0mRun n s t (by omega)
  rcases Nat.lt_or_ge y (MD0 n s + 1) with h11 | h11
  · obtain rfl : y = MD0 n s := by omega
    exact d0mLit n s (by simp [litD0])
  obtain ⟨x, rfl⟩ : ∃ x, y = MD0 n s + 1 + x := ⟨y - (MD0 n s + 1), by omega⟩
  exact d0mT5 n s (colC_mem _ _ _ 1 _ _ x (by omega) true).2.2

set_option hygiene false in
/-- one step of the D0 path in ZMod m, in the basis (XD0, HD0) -/
local macro "stpD0" : tactic => `(tactic| first
  | exact eOI _
  | exact eIO _
  | (apply eOO; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rZ]; ring1)
  | (apply eOOn; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rZ]; ring1)
  | (apply sIp hkD; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rZ]; ring1)
  | (apply sIm hkD; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rZ]; ring1))

open Classical in
/-- **Theorem 9.12 (D), b = 4n + 4, in Lean**: for b = 4n + 4, a = 2(s + 1)b − 1, m = a² + b² and k = −Λ,
Λ = b + 2(s + 1)a (so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal (the #339 conclusion). -/
theorem ft_unifD0 {m : ℕ} [NeZero m] (hm : m = mD0 n s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (-(LD0 n s : ℤ))).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (-(LD0 n s : ℤ))).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  subst hm
  have em := d0_m n s; have eM := d0_M n s; have eL := d0_L n s; have eZ := d0_Z n s
  have h0 : ((mD0 n s : ℕ) : ZMod (mD0 n s)) = 0 := ZMod.natCast_self _
  have ra : ((aD0 n s : ℕ) : ZMod (mD0 n s)) = 2 * (XD0 n s : ZMod (mD0 n s)) + 3 := by
    simp only [aD0]; push_cast; ring
  have rL : ((LD0 n s : ℕ) : ZMod (mD0 n s)) =
      2 * (XD0 n s : ZMod (mD0 n s)) + 2 * (HD0 n s : ZMod (mD0 n s)) + 6 := by rw [eL]; push_cast; ring
  have rG : ((GD0 n s : ℕ) : ZMod (mD0 n s)) = (XD0 n s : ZMod (mD0 n s)) + (HD0 n s : ZMod (mD0 n s)) + 1 := by
    simp only [GD0]; push_cast; ring
  have ru : ((uD0 n s : ℕ) : ZMod (mD0 n s)) = 2 * (HD0 n s : ZMod (mD0 n s)) + 3 := by
    simp only [uD0]; push_cast; ring
  have rM : ((MD0 n s : ℕ) : ZMod (mD0 n s)) = -(2 * (XD0 n s : ZMod (mD0 n s)) + 3) := by
    have h : ((MD0 n s : ℕ) : ZMod (mD0 n s)) + ((aD0 n s : ℕ) : ZMod (mD0 n s)) = 0 := by
      rw [← Nat.cast_add, ← em]; exact h0
    rw [← ra]; linear_combination h
  have rP : ((PD0 n s : ℕ) : ZMod (mD0 n s)) = -(2 * (XD0 n s : ZMod (mD0 n s)) + 3) -
      (2 * (XD0 n s : ZMod (mD0 n s)) + 2 * (HD0 n s : ZMod (mD0 n s)) + 6) := by
    rw [← rM, ← rL, eM]; push_cast; ring
  have rZ : ((ZD0 n s : ℕ) : ZMod (mD0 n s)) =
      -(2 * (2 * (XD0 n s : ZMod (mD0 n s)) + 2 * (HD0 n s : ZMod (mD0 n s)) + 6)) := by
    have h : ((ZD0 n s : ℕ) : ZMod (mD0 n s)) + 2 * ((LD0 n s : ℕ) : ZMod (mD0 n s)) = 0 := by
      rw [← h0, ← eZ]; push_cast; ring
    rw [← rL]; linear_combination h
  have hkk : ((-(LD0 n s : ℤ) : ℤ) : ZMod (mD0 n s)) * ((-(LD0 n s : ℤ) : ℤ) : ZMod (mD0 n s)) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (mD0 n s))) (d0_kk n s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, h0, mul_zero] at h
    push_cast; linear_combination h
  have hm3 : 3 ≤ mD0 n s := by
    have : 16 ≤ bD0 n * bD0 n := by simp only [bD0]; nlinarith
    simp only [mD0, sq]; omega
  have hkD : ((LD0 n s : ℕ) : ZMod (mD0 n s)) = ((-(LD0 n s : ℤ) : ℤ) : ZMod (mD0 n s)) ∨
      ((LD0 n s : ℕ) : ZMod (mD0 n s)) = -((-(LD0 n s : ℤ) : ℤ) : ZMod (mD0 n s)) := Or.inr (by simp)
  refine ft_of_ylist (k := -(LD0 n s : ℤ)) hm3 hkk 1 1 (by ring) (YD0p n s) (length_YD0 n s)
    (cover_YD0 n s) ?_ ?_
  rotate_left
  · exact d0_spk n s _ (spokes_YD0 n s)
  -- the piece after the blocks, entered from (L + u, O)
  have hF : List.IsChain (fun a b => stepB (mD0 n s) (-(LD0 n s : ℤ)) (emb 1 a) (emb 1 b) = true)
      ((LD0 n s + uD0 n s, false) :: D0T4 n s) := by
    unfold D0T4 D0T5
    obtain ⟨r5, hr5⟩ := colC_head (PD0 n s) (MD0 n s) (uD0 n s) 1 (XD0 n s) []
    simp only [litD0, List.cons_append, List.nil_append, List.isChain_cons_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try stpD0
    rw [hr5, List.isChain_cons_cons]
    refine ⟨by stpD0, ?_⟩
    rw [← hr5]
    exact colC_chain _ _ _ _ _ _ _ hkD (by rw [rM, rP, rL]; ring) (by rw [ru, rM, rL]; ring) (by simp)
  -- the band zerD, the run, the band zigD
  unfold YD0p
  refine zerD_chain _ _ _ _ hkD ?_
  unfold D0T1
  obtain ⟨r1, hr1⟩ := blkD_head (runD0 n s) (fun t => (MD0 n s + t, false)) (fun _ => ⟨_, rfl⟩) 0
    (2 * XD0 n s + 2) (D0T2 n s)
  rw [show aD0 n s = 2 * XD0 n s + 2 + 1 from rfl, hr1, List.isChain_cons_cons]
  refine ⟨by stpD0, ?_⟩
  rw [← hr1]
  refine chain_blkD _ (runD0 n s) (fun t => (MD0 n s + t, false)) (fun _ => ⟨_, rfl⟩) (fun t => ?_) 0 _ ?_ _
  · simp only [runD0, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpD0
  unfold D0T2 runD0
  obtain ⟨r3, hr3⟩ : ∃ r, zigD (LD0 n s) (ZD0 n s) (HD0 n s + 1) (D0T3 n s) =
      (ZD0 n s + 2 * (HD0 n s + 1) + LD0 n s, false) :: r := ⟨_, rfl⟩
  rw [hr3, List.singleton_append, List.isChain_cons_cons]
  refine ⟨by stpD0, ?_⟩
  rw [← hr3]
  refine zigD_chain _ _ _ _ hkD ?_
  -- the blocks (none if n = 0), then hF
  unfold D0T3
  cases n with
  | zero =>
    rw [show ZD0 0 s = LD0 0 s + uD0 0 s by simp only [ZD0]; ring]
    exact hF
  | succ n =>
    obtain ⟨r2, hr2⟩ := repD_head (blkD0 (n + 1) s)
      (fun i => (LD0 (n + 1) s + uD0 (n + 1) s + 4 * i * LD0 (n + 1) s + 3 * LD0 (n + 1) s +
        2 * GD0 (n + 1) s + 3, false)) (fun i tl => GDt_head _ _ _ tl) 0 n (D0T4 (n + 1) s)
    rw [hr2, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · apply eOOn
      rw [show ZD0 (n + 1) s = LD0 (n + 1) s + uD0 (n + 1) s + 4 * (0 + n) * LD0 (n + 1) s + 3 * LD0 (n + 1) s +
        2 * GD0 (n + 1) s + 3 + 1 by simp only [ZD0]; rw [d0_G]; ring]
      push_cast; ring
    rw [← hr2]
    refine repD_chain (blkD0 (n + 1) s) _
      (fun i => (LD0 (n + 1) s + uD0 (n + 1) s + 4 * i * LD0 (n + 1) s + 3 * LD0 (n + 1) s +
        2 * GD0 (n + 1) s + 3, false))
      (fun i => (LD0 (n + 1) s + uD0 (n + 1) s + 4 * i * LD0 (n + 1) s, false))
      (fun i tl => GDt_head _ _ _ tl) (fun i tl h => GDt_chain _ _ _ (d0_G (n + 1) s) hkD tl h)
      (fun i => by stpD0) 0 _
      (by rw [show LD0 (n + 1) s + uD0 (n + 1) s + 4 * 0 * LD0 (n + 1) s = LD0 (n + 1) s + uD0 (n + 1) s by ring]
          exact hF) n

end D0

/-! ## D2: b = 4n + 6 -/

section D2
variable (n s : ℕ)

def bD2 : ℕ := 4 * n + 6
/-- X = (a − 3)/2 -/
def XD2 : ℕ := 4 * (s + 1) * n + 6 * s + 4
/-- a = 2(s + 1)b − 1 = 2X + 3 -/
def aD2 : ℕ := 2 * XD2 n s + 3
/-- Λ = b + 2(s + 1)a -/
def LD2 : ℕ := bD2 n + 2 * (s + 1) * aD2 n s
def mD2 : ℕ := aD2 n s ^ 2 + bD2 n ^ 2
/-- H = (Λ − a − 3)/2 -/
def HD2 : ℕ := (2 * s + 1) * XD2 n s + 3 * s + 2 * n + 3
/-- u = Λ − a -/
def uD2 : ℕ := 2 * HD2 n s + 3
/-- P1 = P − 1 = M − Λ − 1 -/
def P1D2 : ℕ := (4 * n + 4) * LD2 n s + (4 * n + 5 + 2 * s * aD2 n s)
/-- M1 = M − 1 = m − a − 1 -/
def M1D2 : ℕ := P1D2 n s + LD2 n s
/-- E = (b − 3)Λ + u = m − 2Λ -/
def ED2 : ℕ := (4 * n + 3) * LD2 n s + uD2 n s
/-- G = (Λ − 4)/2 -/
def GD2 : ℕ := XD2 n s + HD2 n s + 1

lemma d2_m : mD2 n s = M1D2 n s + 1 + aD2 n s := by
  simp only [mD2, M1D2, P1D2, aD2, LD2, bD2, XD2]; ring
lemma d2_L : LD2 n s = 2 * XD2 n s + 2 * HD2 n s + 6 := by simp only [LD2, XD2, HD2, aD2, bD2]; ring
lemma d2_G : LD2 n s = 2 * GD2 n s + 4 := by rw [d2_L, GD2]; ring
lemma d2_E : ED2 n s + 2 * LD2 n s = mD2 n s := by
  simp only [ED2, mD2, LD2, uD2, HD2, aD2, XD2, bD2]; ring
lemma d2_P : P1D2 n s = ED2 n s + 2 * HD2 n s + 2 := by
  simp only [P1D2, ED2, uD2, LD2, HD2, aD2, XD2, bD2]; ring
lemma d2_kk : LD2 n s ^ 2 + 1 = (4 * (s + 1) ^ 2 + 1) * mD2 n s := by
  simp only [LD2, mD2, aD2, XD2, bD2]; ring

def lit2D2 : List (ℕ × Bool) :=
  [(2 * XD2 n s + 2 * HD2 n s + 5 + uD2 n s, false), (LD2 n s + uD2 n s, false)]
def lit1D2 : List (ℕ × Bool) := [(LD2 n s + (2 * XD2 n s + 2 * HD2 n s + 5) + uD2 n s, false)]
def lit11D2 : List (ℕ × Bool) :=
  [(2 * LD2 n s + uD2 n s, false), (2 * LD2 n s + uD2 n s, true), (LD2 n s + uD2 n s, true), (uD2 n s, true),
   (M1D2 n s + 1, true), (P1D2 n s + 1, true), (P1D2 n s + 1, false), (P1D2 n s, false), (P1D2 n s, true),
   (M1D2 n s, true), (M1D2 n s, false)]
def runD2 (t : ℕ) : List (ℕ × Bool) := [(M1D2 n s + 1 + t, false)]
def lit9D2 : List (ℕ × Bool) :=
  [(0, false), (0, true), (LD2 n s, true), (LD2 n s, false), (2 * XD2 n s + 2 * HD2 n s + 5, false),
   (2 * XD2 n s + 2 * HD2 n s + 5, true), (M1D2 n s + 1 + 2 * XD2 n s + 2, true),
   (P1D2 n s + 1 + 2 * XD2 n s + 2, true), (P1D2 n s + 1 + 2 * XD2 n s + 2, false)]
def lit12D2 : List (ℕ × Bool) :=
  [(P1D2 n s + 2, false), (P1D2 n s + 2, true), (M1D2 n s + 2, true), (uD2 n s + 1, true), (uD2 n s + 1, false),
   (uD2 n s, false), (2 * HD2 n s + 2, false), (2 * HD2 n s + 2, true),
   (2 * XD2 n s + 2 * HD2 n s + 5 + uD2 n s, true), (LD2 n s + (2 * XD2 n s + 2 * HD2 n s + 5) + uD2 n s, true),
   (2 * LD2 n s + (2 * XD2 n s + 2 * HD2 n s + 5) + uD2 n s, true),
   (2 * LD2 n s + (2 * XD2 n s + 2 * HD2 n s + 5) + uD2 n s, false)]
def blkD2 (j : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  GCt (LD2 n s) (GD2 n s) (3 * LD2 n s + uD2 n s + 4 * j * LD2 n s) tl

def D2T10 : List (ℕ × Bool) := zevA (LD2 n s) (ED2 n s) (HD2 n s + 1) []
def D2T9 : List (ℕ × Bool) := rep (blkD2 n s) 0 n (D2T10 n s)
def D2T8 : List (ℕ × Bool) := lit12D2 n s ++ D2T9 n s
def D2T7 : List (ℕ × Bool) := blkD (colE (P1D2 n s + 1) (M1D2 n s + 1) (uD2 n s) 2) 0 (XD2 n s) (D2T8 n s)
def D2T6 : List (ℕ × Bool) := lit9D2 n s ++ D2T7 n s
def D2T5 : List (ℕ × Bool) := blk (runD2 n s) 0 (aD2 n s) (D2T6 n s)
def D2T4 : List (ℕ × Bool) := lit11D2 n s ++ D2T5 n s
def D2T3 : List (ℕ × Bool) := lit1D2 n s ++ D2T4 n s
def D2T2 : List (ℕ × Bool) := zevA (LD2 n s) (LD2 n s + uD2 n s + 1) (GD2 n s + 1) (D2T3 n s)
def D2T1 : List (ℕ × Bool) := lit2D2 n s ++ D2T2 n s
/-- **the Hamiltonian path of Theorem 9.12 (D), b = 4n + 6** -/
def YD2p : List (ℕ × Bool) := zig (LD2 n s) 1 (HD2 n s) (D2T1 n s)

lemma d2mT1 {x : ℕ × Bool} (hx : x ∈ D2T1 n s) : x ∈ YD2p n s := zig_mem_tl _ _ _ _ hx
lemma d2mLit2 {x : ℕ × Bool} (hx : x ∈ lit2D2 n s) : x ∈ YD2p n s := d2mT1 n s (List.mem_append_left _ hx)
lemma d2mT2 {x : ℕ × Bool} (hx : x ∈ D2T2 n s) : x ∈ YD2p n s := d2mT1 n s (List.mem_append_right _ hx)
lemma d2mT3 {x : ℕ × Bool} (hx : x ∈ D2T3 n s) : x ∈ YD2p n s := d2mT2 n s (zevA_mem_tl _ _ _ _ hx)
lemma d2mLit1 {x : ℕ × Bool} (hx : x ∈ lit1D2 n s) : x ∈ YD2p n s := d2mT3 n s (List.mem_append_left _ hx)
lemma d2mT4 {x : ℕ × Bool} (hx : x ∈ D2T4 n s) : x ∈ YD2p n s := d2mT3 n s (List.mem_append_right _ hx)
lemma d2mLit11 {x : ℕ × Bool} (hx : x ∈ lit11D2 n s) : x ∈ YD2p n s := d2mT4 n s (List.mem_append_left _ hx)
lemma d2mT5 {x : ℕ × Bool} (hx : x ∈ D2T5 n s) : x ∈ YD2p n s := d2mT4 n s (List.mem_append_right _ hx)
lemma d2mRun (t : ℕ) (ht : t < aD2 n s) : (M1D2 n s + 1 + t, false) ∈ YD2p n s :=
  d2mT5 n s (mem_blk _ _ 0 _ t ht (by simp [runD2]))
lemma d2mT6 {x : ℕ × Bool} (hx : x ∈ D2T6 n s) : x ∈ YD2p n s := d2mT5 n s (mem_blk_tl _ _ _ _ hx)
lemma d2mLit9 {x : ℕ × Bool} (hx : x ∈ lit9D2 n s) : x ∈ YD2p n s := d2mT6 n s (List.mem_append_left _ hx)
lemma d2mT7 {x : ℕ × Bool} (hx : x ∈ D2T7 n s) : x ∈ YD2p n s := d2mT6 n s (List.mem_append_right _ hx)
lemma d2mT8 {x : ℕ × Bool} (hx : x ∈ D2T8 n s) : x ∈ YD2p n s := d2mT7 n s (mem_blkD_tl _ _ _ hx _)
lemma d2mLit12 {x : ℕ × Bool} (hx : x ∈ lit12D2 n s) : x ∈ YD2p n s := d2mT8 n s (List.mem_append_left _ hx)
lemma d2mT9 {x : ℕ × Bool} (hx : x ∈ D2T9 n s) : x ∈ YD2p n s := d2mT8 n s (List.mem_append_right _ hx)
lemma d2mBlk (j : ℕ) (hj : j < n) (y : ℕ) (c : Bool) (h1 : 3 * LD2 n s + uD2 n s + 4 * j * LD2 n s ≤ y)
    (h2 : y < 3 * LD2 n s + uD2 n s + 4 * j * LD2 n s + 4 * LD2 n s) : (y, c) ∈ YD2p n s :=
  d2mT9 n s (mem_rep (blkD2 n s) (fun _ _ _ h => GCt_mem_tl _ _ _ _ h) j
    (fun tl => GCt_mem _ _ _ (d2_G n s) tl y c h1 h2) n 0 _ (by omega) (by omega))
lemma d2mT10 {x : ℕ × Bool} (hx : x ∈ D2T10 n s) : x ∈ YD2p n s :=
  d2mT9 n s (mem_rep_tl (blkD2 n s) (fun _ _ _ h => GCt_mem_tl _ _ _ _ h) _ _ _ hx)

lemma length_YD2 : (YD2p n s).length = 2 * mD2 n s := by
  simp only [YD2p, D2T1, D2T2, D2T3, D2T4, D2T5, D2T6, D2T7, D2T8, D2T9, D2T10, zig_length, zevA_length,
    length_blk (runD2 n s) 1 (fun t => by simp [runD2]), colE_length,
    List.length_append, length_rep (blkD2 n s) (16 * GD2 n s + 32) (fun t tl => GCt_length _ _ _ _),
    lit2D2, lit1D2, lit11D2, lit9D2, lit12D2, List.length_cons, List.length_nil]
  have := d2_L n s; have hG := d2_G n s; have hE := d2_E n s
  have e1 : n * (16 * GD2 n s + 32) = 8 * (n * LD2 n s) := by rw [hG]; ring
  have e2 : ED2 n s = 4 * (n * LD2 n s) + 3 * LD2 n s + uD2 n s := by simp only [ED2]; ring
  simp only [aD2, uD2, GD2] at *
  omega

lemma spokes_YD2 :
    4 * (n * LD2 n s) + 8 * HD2 n s + 4 * GD2 n s + 4 * XD2 n s + 22 ≤ scN (YD2p n s) + 4 * n := by
  have h1 := zig_scN (LD2 n s) 1 (HD2 n s) (D2T1 n s)
  have h2 := scN_append (lit2D2 n s) (D2T2 n s)
  have h3 := zevA_scN (LD2 n s) (LD2 n s + uD2 n s + 1) (GD2 n s + 1) (D2T3 n s)
  have h4 := scN_append (lit1D2 n s) (D2T4 n s)
  have h5 := scN_append (lit11D2 n s) (D2T5 n s)
  have h6 : scN (lit11D2 n s) = 4 := by simp [lit11D2, scN]
  have h7 := scN_blk (runD2 n s) 0 (fun t => Nat.zero_le _) (aD2 n s) 0 (D2T6 n s)
  have h8 := scN_append (lit9D2 n s) (D2T7 n s)
  have h9 : scN (lit9D2 n s) = 4 := by simp [lit9D2, scN]
  have h10 := colE_scN (P1D2 n s + 1) (M1D2 n s + 1) (uD2 n s) 2 (XD2 n s) (D2T8 n s)
  have h11 := scN_append (lit12D2 n s) (D2T9 n s)
  have h12 : scN (lit12D2 n s) = 4 := by simp [lit12D2, scN]
  have h13 := scN_rep (blkD2 n s) (8 * GD2 n s + 12) (fun t tl => GCt_scN _ _ _ _) n 0 (D2T10 n s)
  have h14 := zevA_scN (LD2 n s) (ED2 n s) (HD2 n s + 1) []
  have hG := d2_G n s
  have e1 : n * (8 * GD2 n s + 12) + 4 * n = 4 * (n * LD2 n s) := by rw [hG]; ring
  simp only [YD2p, D2T1, D2T2, D2T3, D2T4, D2T5, D2T6, D2T7, D2T8, D2T9, D2T10] at *
  omega

lemma d2_spk (sc : ℕ) (h : 4 * (n * LD2 n s) + 8 * HD2 n s + 4 * GD2 n s + 4 * XD2 n s + 22 ≤ sc + 4 * n) :
    2 * mD2 n s ≤ 3 * sc + 1 := by
  have := d2_L n s
  have e1 : mD2 n s = 4 * (n * LD2 n s) + 5 * LD2 n s + uD2 n s := by
    rw [← d2_E]; simp only [ED2]; ring
  have e2 : 3 * n ≤ n * LD2 n s := by
    have h3 : 3 ≤ LD2 n s := by omega
    nlinarith
  simp only [uD2, GD2] at *
  omega

lemma cover_YD2 : ∀ y < mD2 n s, ∀ c, (y, c) ∈ YD2p n s := by
  intro y hy c
  have := d2_m n s; have := d2_L n s; have hG := d2_G n s; have := d2_E n s; have := d2_P n s
  have hM : M1D2 n s = P1D2 n s + LD2 n s := rfl
  have hE : ED2 n s = 3 * LD2 n s + uD2 n s + n * (4 * LD2 n s) := by simp only [ED2]; ring
  have ha : aD2 n s = 2 * XD2 n s + 3 := rfl
  have hu : uD2 n s = 2 * HD2 n s + 3 := rfl
  rcases Nat.lt_or_ge y 1 with h0 | h0
  · obtain rfl : y = 0 := by omega
    exact d2mLit9 n s (by cases c <;> simp [lit9D2])
  rcases Nat.lt_or_ge y (2 * HD2 n s + 2) with h1 | h1
  · exact (zig_mem _ 1 _ _ y c h0 (by omega)).1
  rcases Nat.lt_or_ge y (uD2 n s + 2) with h2 | h2
  · rcases (by omega : y = 2 * HD2 n s + 2 ∨ y = uD2 n s ∨ y = uD2 n s + 1) with rfl | rfl | rfl
    · exact d2mLit12 n s (by cases c <;> simp [lit12D2])
    · cases c
      · exact d2mLit12 n s (by simp [lit12D2])
      · exact d2mLit11 n s (by simp [lit11D2])
    · exact d2mLit12 n s (by cases c <;> simp [lit12D2])
  rcases Nat.lt_or_ge y (uD2 n s + 2 + 2 * XD2 n s) with h3 | h3
  · obtain ⟨x, rfl⟩ : ∃ x, y = uD2 n s + 2 + x := ⟨y - (uD2 n s + 2), by omega⟩
    exact d2mT7 n s (colE_mem _ _ _ 2 _ _ x (by omega) c).2.1
  rcases Nat.lt_or_ge y (LD2 n s + 1) with h4 | h4
  · rcases (by omega : y = 2 * XD2 n s + 2 * HD2 n s + 5 ∨ y = LD2 n s) with rfl | rfl <;>
      exact d2mLit9 n s (by cases c <;> simp [lit9D2])
  rcases Nat.lt_or_ge y (LD2 n s + 2 * HD2 n s + 2) with h5 | h5
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + LD2 n s := ⟨y - LD2 n s, by omega⟩
    exact (zig_mem _ 1 _ _ y' c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (LD2 n s + uD2 n s + 1) with h6 | h6
  · rcases (by omega : y = 2 * XD2 n s + 2 * HD2 n s + 5 + uD2 n s ∨ y = LD2 n s + uD2 n s) with rfl | rfl
    · cases c
      · exact d2mLit2 n s (by simp [lit2D2])
      · exact d2mLit12 n s (by simp [lit12D2])
    · cases c
      · exact d2mLit2 n s (by simp [lit2D2])
      · exact d2mLit11 n s (by simp [lit11D2])
  rcases Nat.lt_or_ge y (LD2 n s + (2 * XD2 n s + 2 * HD2 n s + 5) + uD2 n s) with h7 | h7
  · exact d2mT2 n s (zevA_mem _ _ _ _ y c h6 (by omega)).1
  rcases Nat.lt_or_ge y (2 * LD2 n s + uD2 n s + 1) with h8 | h8
  · rcases (by omega : y = LD2 n s + (2 * XD2 n s + 2 * HD2 n s + 5) + uD2 n s ∨ y = 2 * LD2 n s + uD2 n s)
      with rfl | rfl
    · cases c
      · exact d2mLit1 n s (by simp [lit1D2])
      · exact d2mLit12 n s (by simp [lit12D2])
    · exact d2mLit11 n s (by cases c <;> simp [lit11D2])
  rcases Nat.lt_or_ge y (2 * LD2 n s + (2 * XD2 n s + 2 * HD2 n s + 5) + uD2 n s) with h9 | h9
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + LD2 n s := ⟨y - LD2 n s, by omega⟩
    exact d2mT2 n s (zevA_mem _ _ _ _ y' c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (3 * LD2 n s + uD2 n s) with h10 | h10
  · obtain rfl : y = 2 * LD2 n s + (2 * XD2 n s + 2 * HD2 n s + 5) + uD2 n s := by omega
    exact d2mLit12 n s (by cases c <;> simp [lit12D2])
  -- the blocks
  rcases Nat.lt_or_ge y (ED2 n s) with h11 | h11
  · have hL0 : 0 < 4 * LD2 n s := by omega
    have hdm := Nat.div_add_mod (y - (3 * LD2 n s + uD2 n s)) (4 * LD2 n s)
    have hlt := Nat.mod_lt (y - (3 * LD2 n s + uD2 n s)) hL0
    have hj : (y - (3 * LD2 n s + uD2 n s)) / (4 * LD2 n s) < n := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
    generalize (y - (3 * LD2 n s + uD2 n s)) / (4 * LD2 n s) = j at hdm hj
    generalize (y - (3 * LD2 n s + uD2 n s)) % (4 * LD2 n s) = w at hdm hlt
    have e : 4 * j * LD2 n s = 4 * LD2 n s * j := by ring
    exact d2mBlk n s j hj y c (by omega) (by omega)
  -- the last band (lower row), P − 1, P, P + 1, band 0 (P side), the last band (upper row), M − 1
  rcases Nat.lt_or_ge y (P1D2 n s) with h12 | h12
  · exact d2mT10 n s (zevA_mem _ _ _ _ y c h11 (by omega)).1
  rcases Nat.lt_or_ge y (P1D2 n s + 3) with h13 | h13
  · rcases (by omega : y = P1D2 n s ∨ y = P1D2 n s + 1 ∨ y = P1D2 n s + 2) with rfl | rfl | rfl
    · exact d2mLit11 n s (by cases c <;> simp [lit11D2])
    · exact d2mLit11 n s (by cases c <;> simp [lit11D2])
    · exact d2mLit12 n s (by cases c <;> simp [lit12D2])
  rcases Nat.lt_or_ge y (P1D2 n s + 3 + 2 * XD2 n s) with h14 | h14
  · obtain ⟨x, rfl⟩ : ∃ x, y = P1D2 n s + 1 + 2 + x := ⟨y - (P1D2 n s + 3), by omega⟩
    exact d2mT7 n s (colE_mem _ _ _ 2 _ _ x (by omega) c).1
  rcases Nat.lt_or_ge y (P1D2 n s + 3 + 2 * XD2 n s + 1) with h15 | h15
  · obtain rfl : y = P1D2 n s + 1 + 2 * XD2 n s + 2 := by omega
    exact d2mLit9 n s (by cases c <;> simp [lit9D2])
  rcases Nat.lt_or_ge y (M1D2 n s) with h16 | h16
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + LD2 n s := ⟨y - LD2 n s, by omega⟩
    exact d2mT10 n s (zevA_mem _ _ _ _ y' c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (M1D2 n s + 1) with h17 | h17
  · obtain rfl : y = M1D2 n s := by omega
    exact d2mLit11 n s (by cases c <;> simp [lit11D2])
  -- R₀ = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = M1D2 n s + 1 + t := ⟨y - (M1D2 n s + 1), by omega⟩
    exact d2mRun n s t (by omega)
  rcases Nat.lt_or_ge y (M1D2 n s + 3) with h18 | h18
  · rcases (by omega : y = M1D2 n s + 1 ∨ y = M1D2 n s + 2) with rfl | rfl
    · exact d2mLit11 n s (by simp [lit11D2])
    · exact d2mLit12 n s (by simp [lit12D2])
  rcases Nat.lt_or_ge y (M1D2 n s + 3 + 2 * XD2 n s) with h19 | h19
  · obtain ⟨x, rfl⟩ : ∃ x, y = M1D2 n s + 1 + 2 + x := ⟨y - (M1D2 n s + 3), by omega⟩
    exact d2mT7 n s (colE_mem _ _ _ 2 _ _ x (by omega) true).2.2
  obtain rfl : y = M1D2 n s + 1 + 2 * XD2 n s + 2 := by omega
  exact d2mLit9 n s (by simp [lit9D2])

set_option hygiene false in
/-- one step of the D2 path in ZMod m, in the basis (XD2, HD2) -/
local macro "stpD2" : tactic => `(tactic| first
  | exact eOI _
  | exact eIO _
  | (apply eOO; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM1, rP1]; ring1)
  | (apply eOOn; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM1, rP1]; ring1)
  | (apply sIp hkD; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM1, rP1]; ring1)
  | (apply sIm hkD; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM1, rP1]; ring1))

open Classical in
/-- **Theorem 9.12 (D), b = 4n + 6, in Lean**: for b = 4n + 6, a = 2(s + 1)b − 1, m = a² + b² and k = −Λ,
Λ = b + 2(s + 1)a (so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal (the #339 conclusion). -/
theorem ft_unifD2 {m : ℕ} [NeZero m] (hm : m = mD2 n s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (-(LD2 n s : ℤ))).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (-(LD2 n s : ℤ))).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  subst hm
  have em := d2_m n s; have eL := d2_L n s; have eE := d2_E n s
  have h0 : ((mD2 n s : ℕ) : ZMod (mD2 n s)) = 0 := ZMod.natCast_self _
  have ra : ((aD2 n s : ℕ) : ZMod (mD2 n s)) = 2 * (XD2 n s : ZMod (mD2 n s)) + 3 := by
    simp only [aD2]; push_cast; ring
  have rL : ((LD2 n s : ℕ) : ZMod (mD2 n s)) =
      2 * (XD2 n s : ZMod (mD2 n s)) + 2 * (HD2 n s : ZMod (mD2 n s)) + 6 := by rw [eL]; push_cast; ring
  have rG : ((GD2 n s : ℕ) : ZMod (mD2 n s)) = (XD2 n s : ZMod (mD2 n s)) + (HD2 n s : ZMod (mD2 n s)) + 1 := by
    simp only [GD2]; push_cast; ring
  have ru : ((uD2 n s : ℕ) : ZMod (mD2 n s)) = 2 * (HD2 n s : ZMod (mD2 n s)) + 3 := by
    simp only [uD2]; push_cast; ring
  have rM1 : ((M1D2 n s : ℕ) : ZMod (mD2 n s)) = -(2 * (XD2 n s : ZMod (mD2 n s)) + 3) - 1 := by
    have h : ((M1D2 n s : ℕ) : ZMod (mD2 n s)) + 1 + ((aD2 n s : ℕ) : ZMod (mD2 n s)) = 0 := by
      rw [← h0, em]; push_cast; ring
    rw [← ra]; linear_combination h
  have rP1 : ((P1D2 n s : ℕ) : ZMod (mD2 n s)) = -(2 * (XD2 n s : ZMod (mD2 n s)) + 3) - 1 -
      (2 * (XD2 n s : ZMod (mD2 n s)) + 2 * (HD2 n s : ZMod (mD2 n s)) + 6) := by
    rw [← rM1, ← rL]; simp only [M1D2]; push_cast; ring
  have hkk : ((-(LD2 n s : ℤ) : ℤ) : ZMod (mD2 n s)) * ((-(LD2 n s : ℤ) : ℤ) : ZMod (mD2 n s)) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (mD2 n s))) (d2_kk n s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, h0, mul_zero] at h
    push_cast; linear_combination h
  have hm3 : 3 ≤ mD2 n s := by
    have : 36 ≤ bD2 n * bD2 n := by simp only [bD2]; nlinarith
    simp only [mD2, sq]; omega
  have hkD : ((LD2 n s : ℕ) : ZMod (mD2 n s)) = ((-(LD2 n s : ℤ) : ℤ) : ZMod (mD2 n s)) ∨
      ((LD2 n s : ℕ) : ZMod (mD2 n s)) = -((-(LD2 n s : ℤ) : ℤ) : ZMod (mD2 n s)) := Or.inr (by simp)
  refine ft_of_ylist (k := -(LD2 n s : ℤ)) hm3 hkk 1 1 (by ring) (YD2p n s) (length_YD2 n s)
    (cover_YD2 n s) ?_ ?_
  rotate_left
  · exact d2_spk n s _ (spokes_YD2 n s)
  -- the band zig, lit2, the band zevA
  unfold YD2p
  refine zig_chain _ _ _ _ hkD ?_
  unfold D2T1 D2T2
  obtain ⟨r1, hr1⟩ := zevA_head (LD2 n s) (LD2 n s + uD2 n s + 1) (GD2 n s) (D2T3 n s)
  rw [hr1]
  simp only [lit2D2, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨by stpD2, by stpD2, by stpD2, ?_⟩
  rw [← hr1]
  refine zevA_chain _ _ _ _ hkD ?_
  -- lit1, lit11
  unfold D2T3 D2T4
  simp only [lit1D2, lit11D2, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try stpD2
  -- the run
  unfold D2T5
  obtain ⟨r2, hr2⟩ : ∃ r, blk (runD2 n s) 0 (aD2 n s) (D2T6 n s) = (M1D2 n s + 1 + 0, false) :: r :=
    ⟨blk (runD2 n s) 1 (2 * XD2 n s + 2) (D2T6 n s), rfl⟩
  rw [hr2, List.isChain_cons_cons]
  refine ⟨by stpD2, ?_⟩
  rw [← hr2]
  refine chain_blk' _ (runD2 n s) (fun t => (M1D2 n s + 1 + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_)
    (aD2 n s) 0 _ (by simp only [aD2]; omega) (fun t' ht' => ?_)
  · simp only [runD2, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpD2
  obtain rfl : t' = 2 * XD2 n s + 2 := by simp only [aD2] at ht'; omega
  -- lit9
  unfold D2T6
  simp only [runD2, lit9D2, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try stpD2
  -- the descending double columns
  have hPM : ((M1D2 n s + 1 : ℕ) : ZMod (mD2 n s)) = ((P1D2 n s + 1 : ℕ) : ZMod (mD2 n s)) + (LD2 n s : ℕ) := by
    simp only [M1D2]; push_cast; ring
  have hMu : ((uD2 n s : ℕ) : ZMod (mD2 n s)) = ((M1D2 n s + 1 : ℕ) : ZMod (mD2 n s)) + (LD2 n s : ℕ) := by
    push_cast; rw [ru, rM1, rL]; ring
  have hX1 : 1 ≤ XD2 n s := by simp only [XD2]; omega
  obtain ⟨X', hX'⟩ : ∃ X', XD2 n s = X' + 1 := ⟨XD2 n s - 1, by omega⟩
  unfold D2T7
  rw [hX']
  obtain ⟨r3, hr3⟩ := colE_head (P1D2 n s + 1) (M1D2 n s + 1) (uD2 n s) 2 X' (D2T8 n s)
  rw [hr3, List.isChain_cons_cons]
  refine ⟨by apply eOOn; push_cast; ring, ?_⟩
  rw [← hr3]
  refine colE_chain _ _ _ _ _ _ _ hkD hPM hMu ?_
  -- lit12
  unfold D2T8
  simp only [lit12D2, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try stpD2
  -- the blocks (none if n = 0), then the last band
  unfold D2T9 D2T10
  cases n with
  | zero =>
    obtain ⟨r4, hr4⟩ := zevA_head (LD2 0 s) (ED2 0 s) (HD2 0 s) []
    simp only [rep]
    rw [hr4, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · apply eOO
      rw [show ED2 0 s + 2 * 0 = 2 * LD2 0 s + (2 * XD2 0 s + 2 * HD2 0 s + 5) + uD2 0 s + 1 by
        simp only [ED2]; rw [d2_L]; ring]
      push_cast; ring
    rw [← hr4]
    exact zevA_chain _ _ _ _ hkD (by simp)
  | succ n =>
    obtain ⟨r2, hr2⟩ := rep_head (blkD2 (n + 1) s)
      (fun j => (3 * LD2 (n + 1) s + uD2 (n + 1) s + 4 * j * LD2 (n + 1) s, false))
      (fun j tl => GCt_head _ _ _ tl) 0 n (zevA (LD2 (n + 1) s) (ED2 (n + 1) s) (HD2 (n + 1) s + 1) [])
    rw [hr2, List.isChain_cons_cons]
    refine ⟨by stpD2, ?_⟩
    rw [← hr2]
    refine rep_chain (blkD2 (n + 1) s) _ (fun j => (3 * LD2 (n + 1) s + uD2 (n + 1) s + 4 * j * LD2 (n + 1) s, false))
      (fun j => (3 * LD2 (n + 1) s + uD2 (n + 1) s + 4 * j * LD2 (n + 1) s + 3 * LD2 (n + 1) s +
        2 * GD2 (n + 1) s + 3, false))
      (fun j tl => GCt_head _ _ _ tl) (fun j tl h => GCt_chain _ _ _ (d2_G (n + 1) s) hkD tl h)
      (fun j => by stpD2) n 0 _ ?_
    obtain ⟨r4, hr4⟩ := zevA_head (LD2 (n + 1) s) (ED2 (n + 1) s) (HD2 (n + 1) s) []
    rw [hr4, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · apply eOO
      rw [show ED2 (n + 1) s + 2 * 0 = 3 * LD2 (n + 1) s + uD2 (n + 1) s + 4 * (0 + n) * LD2 (n + 1) s +
          3 * LD2 (n + 1) s + 2 * GD2 (n + 1) s + 3 + 1 by simp only [ED2]; rw [d2_G]; ring]
      push_cast; ring
    rw [← hr4]
    exact zevA_chain _ _ _ _ hkD (by simp)

end D2

end FTGPU

#print axioms FTGPU.ft_unifD0
#print axioms FTGPU.ft_unifD2
