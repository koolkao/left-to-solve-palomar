/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPUnifG

/-!
# Theorem 9.12 (C) in Lean for every even b ≥ 4 and every s ≥ 1 (new in v1.16.0)

Class (C): a = 2sb + 1 (a ≡ 1 (mod 2b), s ≥ 1), m = a² + b², Λ = b + 2sa, k = Λ. Then bΛ = m − a, so
bk ≡ −a (mod m), and Λ² + 1 = (4s² + 1)·m, so k² ≡ −1. In the Lean names s ≥ 1 is written s + 1.

The paths are Theorems C2 (b = 4n + 6) and C0 (b = 4n + 4) of `reviews/gp-uniform-fable-proof-CD.md` in rim
coordinates (q = 1; R₀ = [M, m) is the outer run, the D cells of R are handled inside the blocks and end pieces;
M = bΛ = m − a, P = M − Λ, u = Λ − a, N = m − Λ):

* C2: the band `zup N 1` (chain 0 against chain b − 1, σ = −Λ), the outer run R₀ = [M, m), a 9-cell piece
  (0 → N, N − 1 → m − 1 → Λ − 1), n + 1 blocks `GCt` on [(4ρ + 1)Λ, (4ρ + 5)Λ), and band 0 as (a − 1)/2 ascending
  double columns `colC P M u 0`;
* C0: the band `zig N 1`, the run M − 1, …, m − 1, the same 9-cell piece, n blocks `GCt`, a final 3-chain piece
  (chains b − 3, b − 2, b − 1 with the band `zup Λ`), and band 0 as (a − 3)/2 double columns `colC P M u 1` and a
  last column.

Everything is symbolic in (n, s): no `decide`.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

attribute [local irreducible] stepB emb

/-! ## C2: b = 4n + 6 -/

section C2
variable (n s : ℕ)

def bC2 : ℕ := 4 * n + 6
/-- a = 2(s + 1)b + 1 -/
def aC2 : ℕ := 2 * (s + 1) * bC2 n + 1
/-- Λ = b + 2(s + 1)a -/
def LC2 : ℕ := bC2 n + 2 * (s + 1) * aC2 n s
def mC2 : ℕ := aC2 n s ^ 2 + bC2 n ^ 2
/-- M = bΛ = m − a -/
def MC2 : ℕ := bC2 n * LC2 n s
/-- P = (b − 1)Λ = M − Λ -/
def PC2 : ℕ := (4 * n + 5) * LC2 n s
/-- N = P + a = m − Λ -/
def NC2 : ℕ := PC2 n s + aC2 n s
/-- u = Λ − a -/
def uC2 : ℕ := bC2 n + (2 * s + 1) * aC2 n s
/-- X = (a − 1)/2 -/
def XC2 : ℕ := (s + 1) * bC2 n
/-- Yp = (Λ − a − 3)/2 -/
def YC2 : ℕ := (2 * s + 1) * (s + 1) * bC2 n + s + 2 * n + 2
/-- G = (Λ − 4)/2 -/
def GC2 : ℕ := XC2 n s + YC2 n s

lemma c2_m : mC2 n s = MC2 n s + aC2 n s := by simp only [mC2, MC2, aC2, LC2, bC2]; ring
lemma c2_M : MC2 n s = PC2 n s + LC2 n s := by simp only [MC2, PC2, bC2]; ring
lemma c2_a : aC2 n s = 2 * XC2 n s + 1 := by simp only [aC2, XC2]; ring
lemma c2_L : LC2 n s = 2 * XC2 n s + 2 * YC2 n s + 4 := by simp only [LC2, XC2, YC2, aC2, bC2]; ring
lemma c2_u : uC2 n s = 2 * YC2 n s + 3 := by simp only [uC2, YC2, aC2, bC2]; ring
lemma c2_G : LC2 n s = 2 * GC2 n s + 4 := by rw [c2_L, GC2]; ring
lemma c2_kk : LC2 n s ^ 2 + 1 = (4 * (s + 1) ^ 2 + 1) * mC2 n s := by simp only [LC2, mC2, aC2, bC2]; ring

def runC2 (t : ℕ) : List (ℕ × Bool) := [(MC2 n s + t, false)]
/-- the 9-cell piece: (0, O) → N, then N − 1 → m − 1 → Λ − 1 -/
def litC2 : List (ℕ × Bool) :=
  [(0, false), (0, true), (NC2 n s, true), (NC2 n s, false), (PC2 n s + 2 * XC2 n s, false),
   (PC2 n s + 2 * XC2 n s, true), (MC2 n s + 2 * XC2 n s, true), (2 * XC2 n s + 2 * YC2 n s + 3, true),
   (2 * XC2 n s + 2 * YC2 n s + 3, false)]
def blkC2 (ρ : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) := GCt (LC2 n s) (GC2 n s) ((4 * ρ + 1) * LC2 n s) tl

def C2T4 : List (ℕ × Bool) := blk (colC (PC2 n s) (MC2 n s) (uC2 n s) 0) 0 (XC2 n s) []
def C2T3 : List (ℕ × Bool) := rep (blkC2 n s) 0 (n + 1) (C2T4 n s)
def C2T2 : List (ℕ × Bool) := litC2 n s ++ C2T3 n s
def C2T1 : List (ℕ × Bool) := blk (runC2 n s) 0 (aC2 n s) (C2T2 n s)
/-- **the Hamiltonian path of Theorem 9.12 (C), b = 4n + 6** -/
def YC2p : List (ℕ × Bool) := zup (NC2 n s) 1 (YC2 n s + 1) (C2T1 n s)

lemma c2mT1 {x : ℕ × Bool} (hx : x ∈ C2T1 n s) : x ∈ YC2p n s := zup_mem_tl _ _ _ _ hx
lemma c2mRun (t : ℕ) (ht : t < aC2 n s) : (MC2 n s + t, false) ∈ YC2p n s :=
  c2mT1 n s (mem_blk _ _ 0 _ t ht (by simp [runC2]))
lemma c2mT2 {x : ℕ × Bool} (hx : x ∈ C2T2 n s) : x ∈ YC2p n s := c2mT1 n s (mem_blk_tl _ _ _ _ hx)
lemma c2mLit {x : ℕ × Bool} (hx : x ∈ litC2 n s) : x ∈ YC2p n s := c2mT2 n s (List.mem_append_left _ hx)
lemma c2mT3 {x : ℕ × Bool} (hx : x ∈ C2T3 n s) : x ∈ YC2p n s := c2mT2 n s (List.mem_append_right _ hx)
lemma c2mBlk (ρ : ℕ) (hρ : ρ < n + 1) (y : ℕ) (c : Bool) (h1 : (4 * ρ + 1) * LC2 n s ≤ y)
    (h2 : y < (4 * ρ + 1) * LC2 n s + 4 * LC2 n s) : (y, c) ∈ YC2p n s :=
  c2mT3 n s (mem_rep (blkC2 n s) (fun _ _ _ h => GCt_mem_tl _ _ _ _ h) ρ
    (fun tl => GCt_mem _ _ _ (c2_G n s) tl y c h1 h2) (n + 1) 0 _ (by omega) (by omega))
lemma c2mT4 {x : ℕ × Bool} (hx : x ∈ C2T4 n s) : x ∈ YC2p n s :=
  c2mT3 n s (mem_rep_tl (blkC2 n s) (fun _ _ _ h => GCt_mem_tl _ _ _ _ h) _ _ _ hx)

lemma length_YC2 : (YC2p n s).length = 2 * mC2 n s := by
  simp only [YC2p, C2T1, C2T2, C2T3, C2T4, zup_length, length_blk (runC2 n s) 1 (fun t => by simp [runC2]),
    List.length_append, length_rep (blkC2 n s) (16 * GC2 n s + 32) (fun t tl => GCt_length _ _ _ _),
    colC_length, litC2, List.length_cons, List.length_nil]
  have := c2_m n s; have := c2_M n s; have := c2_a n s; have := c2_L n s; have hG := c2_G n s
  have e1 : (n + 1) * (16 * GC2 n s + 32) = 8 * ((n + 1) * LC2 n s) := by rw [hG]; ring
  have e2 : MC2 n s = 4 * ((n + 1) * LC2 n s) + 2 * LC2 n s := by simp only [MC2, bC2]; ring
  omega

lemma spokes_YC2 : 4 * ((n + 1) * LC2 n s) + 4 * XC2 n s + 4 * YC2 n s + 8 ≤ scN (YC2p n s) + 4 * (n + 1) := by
  have h1 := zup_scN (NC2 n s) 1 (YC2 n s + 1) (C2T1 n s)
  have h2 := scN_blk (runC2 n s) 0 (fun t => Nat.zero_le _) (aC2 n s) 0 (C2T2 n s)
  have h3 := scN_append (litC2 n s) (C2T3 n s)
  have h4 : scN (litC2 n s) = 4 := by simp [litC2, scN]
  have h5 := scN_rep (blkC2 n s) (8 * GC2 n s + 12) (fun t tl => GCt_scN _ _ _ _) (n + 1) 0 (C2T4 n s)
  have h6 := colC_scN (PC2 n s) (MC2 n s) (uC2 n s) 0 (XC2 n s) []
  have hG := c2_G n s; have := c2_L n s
  have e1 : (n + 1) * (8 * GC2 n s + 12) + 4 * (n + 1) = 4 * ((n + 1) * LC2 n s) := by rw [hG]; ring
  simp only [YC2p, C2T1, C2T2, C2T3, C2T4] at *
  omega

lemma c2_spk (sc : ℕ) (h : 4 * ((n + 1) * LC2 n s) + 4 * XC2 n s + 4 * YC2 n s + 8 ≤ sc + 4 * (n + 1)) :
    2 * mC2 n s ≤ 3 * sc + 1 := by
  have := c2_m n s; have := c2_a n s; have := c2_L n s
  have e1 : MC2 n s = 4 * ((n + 1) * LC2 n s) + 2 * LC2 n s := by simp only [MC2, bC2]; ring
  have e2 : 3 * (n + 1) ≤ (n + 1) * LC2 n s := by
    have h3 : 3 ≤ LC2 n s := by omega
    nlinarith
  omega

lemma cover_YC2 : ∀ y < mC2 n s, ∀ c, (y, c) ∈ YC2p n s := by
  intro y hy c
  have := c2_m n s; have hM := c2_M n s; have := c2_a n s; have := c2_L n s; have := c2_u n s
  have hN : NC2 n s = PC2 n s + aC2 n s := rfl
  have hP : PC2 n s = (n + 1) * (4 * LC2 n s) + LC2 n s := by simp only [PC2]; ring
  -- y = 0
  rcases Nat.lt_or_ge y 1 with h0 | h0
  · obtain rfl : y = 0 := by omega
    exact c2mLit n s (by cases c <;> simp [litC2])
  -- chain 0: the band zup (lower row), band 0 (u side), Λ − 1
  rcases Nat.lt_or_ge y (uC2 n s) with h1 | h1
  · exact (zup_mem _ 1 _ _ y c h0 (by omega)).1
  rcases Nat.lt_or_ge y (uC2 n s + 2 * XC2 n s) with h2 | h2
  · obtain ⟨x, rfl⟩ : ∃ x, y = uC2 n s + 0 + x := ⟨y - uC2 n s, by omega⟩
    exact c2mT4 n s (colC_mem _ _ _ 0 _ [] x (by omega) c).2.1
  rcases Nat.lt_or_ge y (LC2 n s) with h3 | h3
  · obtain rfl : y = 2 * XC2 n s + 2 * YC2 n s + 3 := by omega
    exact c2mLit n s (by cases c <;> simp [litC2])
  -- chains 1, …, b − 2: the blocks
  rcases Nat.lt_or_ge y (PC2 n s) with h4 | h4
  · have hL0 : 0 < 4 * LC2 n s := by omega
    have hdm := Nat.div_add_mod (y - LC2 n s) (4 * LC2 n s)
    have hlt := Nat.mod_lt (y - LC2 n s) hL0
    have hρ : (y - LC2 n s) / (4 * LC2 n s) < n + 1 := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
    generalize (y - LC2 n s) / (4 * LC2 n s) = ρ at hdm hρ
    generalize (y - LC2 n s) % (4 * LC2 n s) = w at hdm hlt
    have e : (4 * ρ + 1) * LC2 n s = 4 * LC2 n s * ρ + LC2 n s := by ring
    exact c2mBlk n s ρ hρ y c (by omega) (by omega)
  -- chain b − 1: band 0 (P side), N − 1, N, the band zup (upper row)
  rcases Nat.lt_or_ge y (PC2 n s + 2 * XC2 n s) with h5 | h5
  · obtain ⟨x, rfl⟩ : ∃ x, y = PC2 n s + 0 + x := ⟨y - PC2 n s, by omega⟩
    exact c2mT4 n s (colC_mem _ _ _ 0 _ [] x (by omega) c).1
  rcases Nat.lt_or_ge y (NC2 n s + 1) with h6 | h6
  · rcases (by omega : y = PC2 n s + 2 * XC2 n s ∨ y = NC2 n s) with rfl | rfl <;>
      exact c2mLit n s (by cases c <;> simp [litC2])
  rcases Nat.lt_or_ge y (MC2 n s) with h7 | h7
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + NC2 n s := ⟨y - NC2 n s, by omega⟩
    exact (zup_mem _ 1 _ _ y' c (by omega) (by omega)).2
  -- R₀ = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MC2 n s + t := ⟨y - MC2 n s, by omega⟩
    exact c2mRun n s t (by omega)
  rcases Nat.lt_or_ge y (MC2 n s + 2 * XC2 n s) with h8 | h8
  · obtain ⟨x, rfl⟩ : ∃ x, y = MC2 n s + 0 + x := ⟨y - MC2 n s, by omega⟩
    exact c2mT4 n s (colC_mem _ _ _ 0 _ [] x (by omega) true).2.2
  obtain rfl : y = MC2 n s + 2 * XC2 n s := by omega
  exact c2mLit n s (by simp [litC2])

set_option hygiene false in
/-- one step of the C2 path in ZMod m, in the basis (XC2, YC2) -/
local macro "stpC2" : tactic => `(tactic| first
  | exact eOI _
  | exact eIO _
  | (apply eOO; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rN]; ring1)
  | (apply eOOn; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rN]; ring1)
  | (apply sIp hkD; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rN]; ring1)
  | (apply sIm hkD; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rN]; ring1))

open Classical in
/-- **Theorem 9.12 (C), b = 4n + 6, in Lean**: for b = 4n + 6, a = 2(s + 1)b + 1, m = a² + b² and
k = Λ = b + 2(s + 1)a (so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal (the #339 conclusion). -/
theorem ft_unifC2 {m : ℕ} [NeZero m] (hm : m = mC2 n s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (LC2 n s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (LC2 n s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  subst hm
  have em := c2_m n s; have eM := c2_M n s; have ea := c2_a n s; have eL := c2_L n s; have eu := c2_u n s
  have h0 : ((mC2 n s : ℕ) : ZMod (mC2 n s)) = 0 := ZMod.natCast_self _
  have ra : ((aC2 n s : ℕ) : ZMod (mC2 n s)) = 2 * (XC2 n s : ZMod (mC2 n s)) + 1 := by rw [ea]; push_cast; ring
  have rL : ((LC2 n s : ℕ) : ZMod (mC2 n s)) =
      2 * (XC2 n s : ZMod (mC2 n s)) + 2 * (YC2 n s : ZMod (mC2 n s)) + 4 := by rw [eL]; push_cast; ring
  have rG : ((GC2 n s : ℕ) : ZMod (mC2 n s)) = (XC2 n s : ZMod (mC2 n s)) + (YC2 n s : ZMod (mC2 n s)) := by
    simp only [GC2]; push_cast; ring
  have ru : ((uC2 n s : ℕ) : ZMod (mC2 n s)) = 2 * (YC2 n s : ZMod (mC2 n s)) + 3 := by rw [eu]; push_cast; ring
  have rM : ((MC2 n s : ℕ) : ZMod (mC2 n s)) = -(2 * (XC2 n s : ZMod (mC2 n s)) + 1) := by
    have h : ((MC2 n s : ℕ) : ZMod (mC2 n s)) + ((aC2 n s : ℕ) : ZMod (mC2 n s)) = 0 := by
      rw [← Nat.cast_add, ← em]; exact h0
    rw [← ra]; linear_combination h
  have rP : ((PC2 n s : ℕ) : ZMod (mC2 n s)) =
      -(2 * (XC2 n s : ZMod (mC2 n s)) + 1) - (2 * (XC2 n s : ZMod (mC2 n s)) + 2 * (YC2 n s : ZMod (mC2 n s)) + 4) := by
    rw [← rM, ← rL, eM]; push_cast; ring
  have rN : ((NC2 n s : ℕ) : ZMod (mC2 n s)) =
      -(2 * (XC2 n s : ZMod (mC2 n s)) + 2 * (YC2 n s : ZMod (mC2 n s)) + 4) := by
    simp only [NC2, Nat.cast_add, rP, ra]; ring
  have hkk : ((LC2 n s : ℤ) : ZMod (mC2 n s)) * ((LC2 n s : ℤ) : ZMod (mC2 n s)) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (mC2 n s))) (c2_kk n s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, h0, mul_zero] at h
    push_cast; linear_combination h
  have hm3 : 3 ≤ mC2 n s := by
    have : 36 ≤ bC2 n * bC2 n := by simp only [bC2]; nlinarith
    simp only [mC2, sq]; omega
  have hkD : ((LC2 n s : ℕ) : ZMod (mC2 n s)) = ((LC2 n s : ℤ) : ZMod (mC2 n s)) ∨
      ((LC2 n s : ℕ) : ZMod (mC2 n s)) = -((LC2 n s : ℤ) : ZMod (mC2 n s)) := Or.inl (Int.cast_natCast _).symm
  have hkN : ((NC2 n s : ℕ) : ZMod (mC2 n s)) = ((LC2 n s : ℤ) : ZMod (mC2 n s)) ∨
      ((NC2 n s : ℕ) : ZMod (mC2 n s)) = -((LC2 n s : ℤ) : ZMod (mC2 n s)) := Or.inr (by
    rw [Int.cast_natCast, rN, rL])
  refine ft_of_ylist (k := (LC2 n s : ℤ)) hm3 hkk 1 1 (by ring) (YC2p n s) (length_YC2 n s)
    (cover_YC2 n s) ?_ ?_
  rotate_left
  · exact c2_spk n s _ (spokes_YC2 n s)
  -- the band zup, then the run
  unfold YC2p
  refine zup_chain _ _ _ _ hkN ?_
  unfold C2T1
  obtain ⟨r1, hr1⟩ : ∃ r, blk (runC2 n s) 0 (aC2 n s) (C2T2 n s) = (MC2 n s + 0, false) :: r :=
    ⟨blk (runC2 n s) 1 (2 * XC2 n s) (C2T2 n s), by rw [ea]; rfl⟩
  rw [hr1, List.isChain_cons_cons]
  refine ⟨by stpC2, ?_⟩
  rw [← hr1]
  refine chain_blk' _ (runC2 n s) (fun t => (MC2 n s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) (aC2 n s) 0 _
    (by omega) (fun t' ht' => ?_)
  · simp only [runC2, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpC2
  obtain rfl : t' = 2 * XC2 n s := by omega
  -- the 9-cell piece
  unfold C2T2 C2T3
  simp only [runC2, litC2, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try stpC2
  -- the blocks
  obtain ⟨r2, hr2⟩ := rep_head (blkC2 n s) (fun ρ => ((4 * ρ + 1) * LC2 n s, false))
    (fun ρ tl => GCt_head _ _ _ tl) 0 n (C2T4 n s)
  rw [hr2, List.isChain_cons_cons]
  refine ⟨by stpC2, ?_⟩
  rw [← hr2]
  refine rep_chain _ _ (fun ρ => ((4 * ρ + 1) * LC2 n s, false))
    (fun ρ => ((4 * ρ + 1) * LC2 n s + 3 * LC2 n s + 2 * GC2 n s + 3, false)) (fun ρ tl => GCt_head _ _ _ tl)
    (fun ρ tl h => GCt_chain _ _ _ (c2_G n s) hkD tl h) (fun ρ => by stpC2) n 0 _ ?_
  -- band 0
  unfold C2T4
  have hX1 : 1 ≤ XC2 n s := by simp only [XC2, bC2]; nlinarith
  obtain ⟨X', hX'⟩ : ∃ X', XC2 n s = X' + 1 := ⟨XC2 n s - 1, by omega⟩
  rw [hX']
  obtain ⟨r3, hr3⟩ := colC_head (PC2 n s) (MC2 n s) (uC2 n s) 0 X' []
  rw [hr3, List.isChain_cons_cons]
  refine ⟨?_, ?_⟩
  · apply eOO
    rw [show PC2 n s + 0 + 2 * 0 = (4 * (0 + n) + 1) * LC2 n s + 3 * LC2 n s + 2 * GC2 n s + 3 + 1 by
      simp only [PC2]; rw [c2_G]; ring]
    push_cast; ring
  rw [← hr3]
  exact colC_chain _ _ _ _ _ _ _ hkD (by rw [rM, rP, rL]; ring) (by rw [ru, rM, rL]; ring) (by simp)

end C2

/-! ## C0: b = 4n + 4 -/

section C0
variable (n s : ℕ)

def bC0 : ℕ := 4 * n + 4
/-- a = 2(s + 1)b + 1 -/
def aC0 : ℕ := 2 * (s + 1) * bC0 n + 1
/-- Λ = b + 2(s + 1)a -/
def LC0 : ℕ := bC0 n + 2 * (s + 1) * aC0 n s
def mC0 : ℕ := aC0 n s ^ 2 + bC0 n ^ 2
/-- M = bΛ = m − a -/
def MC0 : ℕ := bC0 n * LC0 n s
/-- P = (b − 1)Λ, Q = (b − 2)Λ, R = (b − 3)Λ -/
def PC0 : ℕ := (4 * n + 3) * LC0 n s
def QC0 : ℕ := (4 * n + 2) * LC0 n s
def RC0 : ℕ := (4 * n + 1) * LC0 n s
/-- N = P + a = m − Λ -/
def NC0 : ℕ := PC0 n s + aC0 n s
/-- u = Λ − a -/
def uC0 : ℕ := bC0 n + (2 * s + 1) * aC0 n s
/-- X = (a − 3)/2 -/
def XC0 : ℕ := 4 * (s + 1) * n + 4 * s + 3
/-- Y = (Λ − a − 3)/2 -/
def YC0 : ℕ := (2 * s + 1) * XC0 n s + 3 * s + 2 * n + 2
/-- G = (Λ − 4)/2 -/
def GC0 : ℕ := XC0 n s + YC0 n s + 1

lemma c0_m : mC0 n s = MC0 n s + aC0 n s := by simp only [mC0, MC0, aC0, LC0, bC0]; ring
lemma c0_M : MC0 n s = PC0 n s + LC0 n s := by simp only [MC0, PC0, bC0]; ring
lemma c0_P : PC0 n s = QC0 n s + LC0 n s := by simp only [PC0, QC0]; ring
lemma c0_Q : QC0 n s = RC0 n s + LC0 n s := by simp only [RC0, QC0]; ring
lemma c0_a : aC0 n s = 2 * XC0 n s + 3 := by simp only [aC0, XC0, bC0]; ring
lemma c0_L : LC0 n s = 2 * XC0 n s + 2 * YC0 n s + 6 := by simp only [LC0, XC0, YC0, aC0, bC0]; ring
lemma c0_u : uC0 n s = 2 * YC0 n s + 3 := by simp only [uC0, YC0, XC0, aC0, bC0]; ring
lemma c0_G : LC0 n s = 2 * GC0 n s + 4 := by rw [c0_L, GC0]; ring
lemma c0_kk : LC0 n s ^ 2 + 1 = (4 * (s + 1) ^ 2 + 1) * mC0 n s := by simp only [LC0, mC0, aC0, bC0]; ring

/-- the outer run M − 1, …, m − 1 -/
def runC0 (t : ℕ) : List (ℕ × Bool) := [(NC0 n s + 2 * YC0 n s + 2 + t, false)]
def litC0 : List (ℕ × Bool) :=
  [(0, false), (0, true), (NC0 n s, true), (NC0 n s, false), (PC0 n s + 2 * XC0 n s + 2, false),
   (PC0 n s + 2 * XC0 n s + 2, true), (MC0 n s + 2 * XC0 n s + 2, true), (2 * XC0 n s + 2 * YC0 n s + 5, true),
   (2 * XC0 n s + 2 * YC0 n s + 5, false)]
def blkC0 (ρ : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) := GCt (LC0 n s) (GC0 n s) ((4 * ρ + 1) * LC0 n s) tl
/-- the final 3-chain piece, first part: R → Q → P → M → u, u − 1 → M − 1 → P − 1 → Q − 1, Q -/
def finC0 : List (ℕ × Bool) :=
  [(RC0 n s, false), (RC0 n s, true), (QC0 n s, true), (PC0 n s, true), (MC0 n s, true), (uC0 n s, true),
   (uC0 n s, false), (2 * YC0 n s + 2, false), (2 * YC0 n s + 2, true),
   (PC0 n s + 2 * XC0 n s + 2 * YC0 n s + 5, true), (QC0 n s + 2 * XC0 n s + 2 * YC0 n s + 5, true),
   (RC0 n s + 2 * XC0 n s + 2 * YC0 n s + 5, true), (RC0 n s + 2 * XC0 n s + 2 * YC0 n s + 5, false),
   (QC0 n s, false)]
def fin2C0 : List (ℕ × Bool) := [(QC0 n s + 2 * XC0 n s + 2 * YC0 n s + 5, false), (PC0 n s, false)]
/-- the last column of band 0 -/
def fin5C0 : List (ℕ × Bool) :=
  [(PC0 n s + 2 * XC0 n s + 1, false), (PC0 n s + 2 * XC0 n s + 1, true), (MC0 n s + 2 * XC0 n s + 1, true),
   (2 * XC0 n s + 2 * YC0 n s + 4, true), (2 * XC0 n s + 2 * YC0 n s + 4, false)]

def C0T6 : List (ℕ × Bool) := blk (colC (PC0 n s) (MC0 n s) (uC0 n s) 1) 0 (XC0 n s) (fin5C0 n s)
def C0T5 : List (ℕ × Bool) := finC0 n s ++ zup (LC0 n s) (RC0 n s + 1) (GC0 n s + 1) (fin2C0 n s ++ C0T6 n s)
def C0T3 : List (ℕ × Bool) := rep (blkC0 n s) 0 n (C0T5 n s)
def C0T2 : List (ℕ × Bool) := litC0 n s ++ C0T3 n s
def C0T1 : List (ℕ × Bool) := blk (runC0 n s) 0 (aC0 n s + 1) (C0T2 n s)
/-- **the Hamiltonian path of Theorem 9.12 (C), b = 4n + 4** -/
def YC0p : List (ℕ × Bool) := zig (NC0 n s) 1 (YC0 n s) (C0T1 n s)

lemma c0mT1 {x : ℕ × Bool} (hx : x ∈ C0T1 n s) : x ∈ YC0p n s := zig_mem_tl _ _ _ _ hx
lemma c0mRun (t : ℕ) (ht : t < aC0 n s + 1) : (NC0 n s + 2 * YC0 n s + 2 + t, false) ∈ YC0p n s :=
  c0mT1 n s (mem_blk _ _ 0 _ t ht (by simp [runC0]))
lemma c0mT2 {x : ℕ × Bool} (hx : x ∈ C0T2 n s) : x ∈ YC0p n s := c0mT1 n s (mem_blk_tl _ _ _ _ hx)
lemma c0mLit {x : ℕ × Bool} (hx : x ∈ litC0 n s) : x ∈ YC0p n s := c0mT2 n s (List.mem_append_left _ hx)
lemma c0mT3 {x : ℕ × Bool} (hx : x ∈ C0T3 n s) : x ∈ YC0p n s := c0mT2 n s (List.mem_append_right _ hx)
lemma c0mBlk (ρ : ℕ) (hρ : ρ < n) (y : ℕ) (c : Bool) (h1 : (4 * ρ + 1) * LC0 n s ≤ y)
    (h2 : y < (4 * ρ + 1) * LC0 n s + 4 * LC0 n s) : (y, c) ∈ YC0p n s :=
  c0mT3 n s (mem_rep (blkC0 n s) (fun _ _ _ h => GCt_mem_tl _ _ _ _ h) ρ
    (fun tl => GCt_mem _ _ _ (c0_G n s) tl y c h1 h2) n 0 _ (by omega) (by omega))
lemma c0mT5 {x : ℕ × Bool} (hx : x ∈ C0T5 n s) : x ∈ YC0p n s :=
  c0mT3 n s (mem_rep_tl (blkC0 n s) (fun _ _ _ h => GCt_mem_tl _ _ _ _ h) _ _ _ hx)
lemma c0mFin {x : ℕ × Bool} (hx : x ∈ finC0 n s) : x ∈ YC0p n s := c0mT5 n s (List.mem_append_left _ hx)
lemma c0mZ {x : ℕ × Bool} (hx : x ∈ zup (LC0 n s) (RC0 n s + 1) (GC0 n s + 1) (fin2C0 n s ++ C0T6 n s)) :
    x ∈ YC0p n s := c0mT5 n s (List.mem_append_right _ hx)
lemma c0mFin2 {x : ℕ × Bool} (hx : x ∈ fin2C0 n s) : x ∈ YC0p n s :=
  c0mZ n s (zup_mem_tl _ _ _ _ (List.mem_append_left _ hx))
lemma c0mT6 {x : ℕ × Bool} (hx : x ∈ C0T6 n s) : x ∈ YC0p n s :=
  c0mZ n s (zup_mem_tl _ _ _ _ (List.mem_append_right _ hx))
lemma c0mFin5 {x : ℕ × Bool} (hx : x ∈ fin5C0 n s) : x ∈ YC0p n s := c0mT6 n s (mem_blk_tl _ _ _ _ hx)

lemma length_YC0 : (YC0p n s).length = 2 * mC0 n s := by
  simp only [YC0p, C0T1, C0T2, C0T3, C0T5, C0T6, zig_length, zup_length,
    length_blk (runC0 n s) 1 (fun t => by simp [runC0]),
    List.length_append, length_rep (blkC0 n s) (16 * GC0 n s + 32) (fun t tl => GCt_length _ _ _ _),
    colC_length, litC0, finC0, fin2C0, fin5C0, List.length_cons, List.length_nil]
  have := c0_m n s; have := c0_M n s; have := c0_a n s; have := c0_L n s; have hG := c0_G n s
  have e1 : n * (16 * GC0 n s + 32) = 8 * (n * LC0 n s) := by rw [hG]; ring
  have e2 : MC0 n s = 4 * (n * LC0 n s) + 4 * LC0 n s := by simp only [MC0, bC0]; ring
  omega

lemma spokes_YC0 : 4 * (n * LC0 n s) + 4 * YC0 n s + 4 * GC0 n s + 4 * XC0 n s + 16 ≤ scN (YC0p n s) + 4 * n := by
  have h1 := zig_scN (NC0 n s) 1 (YC0 n s) (C0T1 n s)
  have h2 := scN_blk (runC0 n s) 0 (fun t => Nat.zero_le _) (aC0 n s + 1) 0 (C0T2 n s)
  have h3 := scN_append (litC0 n s) (C0T3 n s)
  have h4 : scN (litC0 n s) = 4 := by simp [litC0, scN]
  have h5 := scN_rep (blkC0 n s) (8 * GC0 n s + 12) (fun t tl => GCt_scN _ _ _ _) n 0 (C0T5 n s)
  have h6 := scN_append (finC0 n s) (zup (LC0 n s) (RC0 n s + 1) (GC0 n s + 1) (fin2C0 n s ++ C0T6 n s))
  have h7 : scN (finC0 n s) = 4 := by simp [finC0, scN]
  have h8 := zup_scN (LC0 n s) (RC0 n s + 1) (GC0 n s + 1) (fin2C0 n s ++ C0T6 n s)
  have h9 := scN_append (fin2C0 n s) (C0T6 n s)
  have h10 := colC_scN (PC0 n s) (MC0 n s) (uC0 n s) 1 (XC0 n s) (fin5C0 n s)
  have h11 : scN (fin5C0 n s) = 2 := by simp [fin5C0, scN]
  have hG := c0_G n s
  have e1 : n * (8 * GC0 n s + 12) + 4 * n = 4 * (n * LC0 n s) := by rw [hG]; ring
  simp only [YC0p, C0T1, C0T2, C0T3, C0T5, C0T6] at *
  omega

lemma c0_spk (sc : ℕ) (h : 4 * (n * LC0 n s) + 4 * YC0 n s + 4 * GC0 n s + 4 * XC0 n s + 16 ≤ sc + 4 * n) :
    2 * mC0 n s ≤ 3 * sc + 1 := by
  have := c0_m n s; have := c0_a n s; have := c0_L n s; have := c0_G n s
  have e1 : MC0 n s = 4 * (n * LC0 n s) + 4 * LC0 n s := by simp only [MC0, bC0]; ring
  have e2 : 3 * n ≤ n * LC0 n s := by
    have h3 : 3 ≤ LC0 n s := by omega
    nlinarith
  omega

lemma cover_YC0 : ∀ y < mC0 n s, ∀ c, (y, c) ∈ YC0p n s := by
  intro y hy c
  have := c0_m n s; have hM := c0_M n s; have := c0_P n s; have := c0_Q n s; have := c0_a n s
  have := c0_L n s; have := c0_u n s; have := c0_G n s
  have hN : NC0 n s = PC0 n s + aC0 n s := rfl
  have hR : RC0 n s = n * (4 * LC0 n s) + LC0 n s := by simp only [RC0]; ring
  rcases Nat.lt_or_ge y 1 with h0 | h0
  · obtain rfl : y = 0 := by omega
    exact c0mLit n s (by cases c <;> simp [litC0])
  rcases Nat.lt_or_ge y (2 * YC0 n s + 2) with h1 | h1
  · exact (zig_mem _ 1 _ _ y c h0 (by omega)).1
  rcases Nat.lt_or_ge y (uC0 n s + 1) with h2 | h2
  · rcases (by omega : y = 2 * YC0 n s + 2 ∨ y = uC0 n s) with rfl | rfl <;>
      exact c0mFin n s (by cases c <;> simp [finC0])
  rcases Nat.lt_or_ge y (uC0 n s + 1 + 2 * XC0 n s) with h3 | h3
  · obtain ⟨x, rfl⟩ : ∃ x, y = uC0 n s + 1 + x := ⟨y - (uC0 n s + 1), by omega⟩
    exact c0mT6 n s (colC_mem _ _ _ 1 _ _ x (by omega) c).2.1
  rcases Nat.lt_or_ge y (LC0 n s) with h4 | h4
  · rcases (by omega : y = 2 * XC0 n s + 2 * YC0 n s + 4 ∨ y = 2 * XC0 n s + 2 * YC0 n s + 5) with rfl | rfl
    · exact c0mFin5 n s (by cases c <;> simp [fin5C0])
    · exact c0mLit n s (by cases c <;> simp [litC0])
  -- the blocks
  rcases Nat.lt_or_ge y (RC0 n s) with h5 | h5
  · have hL0 : 0 < 4 * LC0 n s := by omega
    have hdm := Nat.div_add_mod (y - LC0 n s) (4 * LC0 n s)
    have hlt := Nat.mod_lt (y - LC0 n s) hL0
    have hρ : (y - LC0 n s) / (4 * LC0 n s) < n := (Nat.div_lt_iff_lt_mul hL0).2 (by omega)
    generalize (y - LC0 n s) / (4 * LC0 n s) = ρ at hdm hρ
    generalize (y - LC0 n s) % (4 * LC0 n s) = w at hdm hlt
    have e : (4 * ρ + 1) * LC0 n s = 4 * LC0 n s * ρ + LC0 n s := by ring
    exact c0mBlk n s ρ hρ y c (by omega) (by omega)
  -- chains b − 3, b − 2: the final piece
  rcases Nat.lt_or_ge y (RC0 n s + 1) with h6 | h6
  · obtain rfl : y = RC0 n s := by omega
    exact c0mFin n s (by cases c <;> simp [finC0])
  rcases Nat.lt_or_ge y (RC0 n s + 2 * GC0 n s + 3) with h7 | h7
  · exact c0mZ n s (zup_mem _ _ _ _ y c h6 (by omega)).1
  rcases Nat.lt_or_ge y (QC0 n s + 1) with h8 | h8
  · rcases (by omega : y = RC0 n s + 2 * XC0 n s + 2 * YC0 n s + 5 ∨ y = QC0 n s) with rfl | rfl <;>
      exact c0mFin n s (by cases c <;> simp [finC0])
  rcases Nat.lt_or_ge y (QC0 n s + 2 * GC0 n s + 3) with h9 | h9
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + LC0 n s := ⟨y - LC0 n s, by omega⟩
    exact c0mZ n s (zup_mem _ _ _ _ y' c (by omega) (by omega)).2
  rcases Nat.lt_or_ge y (PC0 n s + 1) with h10 | h10
  · rcases (by omega : y = QC0 n s + 2 * XC0 n s + 2 * YC0 n s + 5 ∨ y = PC0 n s) with rfl | rfl
    · cases c
      · exact c0mFin2 n s (by simp [fin2C0])
      · exact c0mFin n s (by simp [finC0])
    · cases c
      · exact c0mFin2 n s (by simp [fin2C0])
      · exact c0mFin n s (by simp [finC0])
  -- chain b − 1
  rcases Nat.lt_or_ge y (PC0 n s + 1 + 2 * XC0 n s) with h11 | h11
  · obtain ⟨x, rfl⟩ : ∃ x, y = PC0 n s + 1 + x := ⟨y - (PC0 n s + 1), by omega⟩
    exact c0mT6 n s (colC_mem _ _ _ 1 _ _ x (by omega) c).1
  rcases Nat.lt_or_ge y (NC0 n s + 1) with h12 | h12
  · rcases (by omega : y = PC0 n s + 2 * XC0 n s + 1 ∨ y = PC0 n s + 2 * XC0 n s + 2 ∨ y = NC0 n s)
      with rfl | rfl | rfl
    · exact c0mFin5 n s (by cases c <;> simp [fin5C0])
    · exact c0mLit n s (by cases c <;> simp [litC0])
    · exact c0mLit n s (by cases c <;> simp [litC0])
  rcases Nat.lt_or_ge y (NC0 n s + 2 * YC0 n s + 2) with h13 | h13
  · obtain ⟨y', rfl⟩ : ∃ y', y = y' + NC0 n s := ⟨y - NC0 n s, by omega⟩
    exact (zig_mem _ 1 _ _ y' c (by omega) (by omega)).2
  -- M − 1 and R₀ = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = NC0 n s + 2 * YC0 n s + 2 + t := ⟨y - (NC0 n s + 2 * YC0 n s + 2), by omega⟩
    exact c0mRun n s t (by omega)
  rcases Nat.lt_or_ge y (MC0 n s + 1) with h14 | h14
  · rcases (by omega : y = PC0 n s + 2 * XC0 n s + 2 * YC0 n s + 5 ∨ y = MC0 n s) with rfl | rfl <;>
      exact c0mFin n s (by simp [finC0])
  rcases Nat.lt_or_ge y (MC0 n s + 1 + 2 * XC0 n s) with h15 | h15
  · obtain ⟨x, rfl⟩ : ∃ x, y = MC0 n s + 1 + x := ⟨y - (MC0 n s + 1), by omega⟩
    exact c0mT6 n s (colC_mem _ _ _ 1 _ _ x (by omega) true).2.2
  rcases (by omega : y = MC0 n s + 2 * XC0 n s + 1 ∨ y = MC0 n s + 2 * XC0 n s + 2) with rfl | rfl
  · exact c0mFin5 n s (by simp [fin5C0])
  · exact c0mLit n s (by simp [litC0])

set_option hygiene false in
/-- one step of the C0 path in ZMod m, in the basis (XC0, YC0) -/
local macro "stpC0" : tactic => `(tactic| first
  | exact eOI _
  | exact eIO _
  | (apply eOO; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rQ, rR, rN]; ring1)
  | (apply eOOn; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rQ, rR, rN]; ring1)
  | (apply sIp hkD; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rQ, rR, rN]; ring1)
  | (apply sIm hkD; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Int.cast_natCast, ra, rL, rG, ru, rM, rP, rQ, rR, rN]; ring1))

open Classical in
/-- **Theorem 9.12 (C), b = 4n + 4, in Lean**: for b = 4n + 4, a = 2(s + 1)b + 1, m = a² + b² and
k = Λ = b + 2(s + 1)a (so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal (the #339 conclusion). -/
theorem ft_unifC0 {m : ℕ} [NeZero m] (hm : m = mC0 n s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (LC0 n s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (LC0 n s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  subst hm
  have em := c0_m n s; have eM := c0_M n s; have eP := c0_P n s; have eQ := c0_Q n s; have ea := c0_a n s
  have eL := c0_L n s; have eu := c0_u n s
  have h0 : ((mC0 n s : ℕ) : ZMod (mC0 n s)) = 0 := ZMod.natCast_self _
  have ra : ((aC0 n s : ℕ) : ZMod (mC0 n s)) = 2 * (XC0 n s : ZMod (mC0 n s)) + 3 := by rw [ea]; push_cast; ring
  have rL : ((LC0 n s : ℕ) : ZMod (mC0 n s)) =
      2 * (XC0 n s : ZMod (mC0 n s)) + 2 * (YC0 n s : ZMod (mC0 n s)) + 6 := by rw [eL]; push_cast; ring
  have rG : ((GC0 n s : ℕ) : ZMod (mC0 n s)) = (XC0 n s : ZMod (mC0 n s)) + (YC0 n s : ZMod (mC0 n s)) + 1 := by
    simp only [GC0]; push_cast; ring
  have ru : ((uC0 n s : ℕ) : ZMod (mC0 n s)) = 2 * (YC0 n s : ZMod (mC0 n s)) + 3 := by rw [eu]; push_cast; ring
  have rM : ((MC0 n s : ℕ) : ZMod (mC0 n s)) = -(2 * (XC0 n s : ZMod (mC0 n s)) + 3) := by
    have h : ((MC0 n s : ℕ) : ZMod (mC0 n s)) + ((aC0 n s : ℕ) : ZMod (mC0 n s)) = 0 := by
      rw [← Nat.cast_add, ← em]; exact h0
    rw [← ra]; linear_combination h
  have rP : ((PC0 n s : ℕ) : ZMod (mC0 n s)) = -(2 * (XC0 n s : ZMod (mC0 n s)) + 3) -
      (2 * (XC0 n s : ZMod (mC0 n s)) + 2 * (YC0 n s : ZMod (mC0 n s)) + 6) := by
    rw [← rM, ← rL, eM]; push_cast; ring
  have rQ : ((QC0 n s : ℕ) : ZMod (mC0 n s)) = -(2 * (XC0 n s : ZMod (mC0 n s)) + 3) -
      2 * (2 * (XC0 n s : ZMod (mC0 n s)) + 2 * (YC0 n s : ZMod (mC0 n s)) + 6) := by
    have : ((PC0 n s : ℕ) : ZMod (mC0 n s)) = QC0 n s + LC0 n s := by rw [eP]; push_cast; ring
    rw [rP, rL] at this; linear_combination -this
  have rR : ((RC0 n s : ℕ) : ZMod (mC0 n s)) = -(2 * (XC0 n s : ZMod (mC0 n s)) + 3) -
      3 * (2 * (XC0 n s : ZMod (mC0 n s)) + 2 * (YC0 n s : ZMod (mC0 n s)) + 6) := by
    have : ((QC0 n s : ℕ) : ZMod (mC0 n s)) = RC0 n s + LC0 n s := by rw [eQ]; push_cast; ring
    rw [rQ, rL] at this; linear_combination -this
  have rN : ((NC0 n s : ℕ) : ZMod (mC0 n s)) =
      -(2 * (XC0 n s : ZMod (mC0 n s)) + 2 * (YC0 n s : ZMod (mC0 n s)) + 6) := by
    simp only [NC0, Nat.cast_add, rP, ra]; ring
  have hkk : ((LC0 n s : ℤ) : ZMod (mC0 n s)) * ((LC0 n s : ℤ) : ZMod (mC0 n s)) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod (mC0 n s))) (c0_kk n s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, h0, mul_zero] at h
    push_cast; linear_combination h
  have hm3 : 3 ≤ mC0 n s := by
    have : 16 ≤ bC0 n * bC0 n := by simp only [bC0]; nlinarith
    simp only [mC0, sq]; omega
  have hkD : ((LC0 n s : ℕ) : ZMod (mC0 n s)) = ((LC0 n s : ℤ) : ZMod (mC0 n s)) ∨
      ((LC0 n s : ℕ) : ZMod (mC0 n s)) = -((LC0 n s : ℤ) : ZMod (mC0 n s)) := Or.inl (Int.cast_natCast _).symm
  have hkN : ((NC0 n s : ℕ) : ZMod (mC0 n s)) = ((LC0 n s : ℤ) : ZMod (mC0 n s)) ∨
      ((NC0 n s : ℕ) : ZMod (mC0 n s)) = -((LC0 n s : ℤ) : ZMod (mC0 n s)) := Or.inr (by
    rw [Int.cast_natCast, rN, rL])
  refine ft_of_ylist (k := (LC0 n s : ℤ)) hm3 hkk 1 1 (by ring) (YC0p n s) (length_YC0 n s)
    (cover_YC0 n s) ?_ ?_
  rotate_left
  · exact c0_spk n s _ (spokes_YC0 n s)
  -- the final piece, entered from any cell z ≡ R − 1
  have hF : ∀ z : ℕ, (z : ZMod (mC0 n s)) + 1 = ((RC0 n s : ℕ) : ZMod (mC0 n s)) →
      List.IsChain (fun a b => stepB (mC0 n s) (LC0 n s : ℤ) (emb 1 a) (emb 1 b) = true)
        ((z, false) :: C0T5 n s) := by
    intro z hz
    unfold C0T5
    obtain ⟨r4, hr4⟩ := zup_head (LC0 n s) (RC0 n s + 1) (GC0 n s) (fin2C0 n s ++ C0T6 n s)
    simp only [finC0, List.cons_append, List.nil_append, List.isChain_cons_cons]
    refine ⟨eOO (by rw [← hz]; ring), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try stpC0
    rw [hr4, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · apply eOO; rw [eQ]; push_cast; ring
    rw [← hr4]
    refine zup_chain _ _ _ _ hkD ?_
    have hX1 : 1 ≤ XC0 n s := by simp only [XC0]; omega
    obtain ⟨X', hX'⟩ : ∃ X', XC0 n s = X' + 1 := ⟨XC0 n s - 1, by omega⟩
    unfold C0T6
    rw [hX']
    obtain ⟨r5, hr5⟩ := colC_head (PC0 n s) (MC0 n s) (uC0 n s) 1 X' (fin5C0 n s)
    simp only [fin2C0, List.cons_append, List.nil_append, List.isChain_cons_cons]
    refine ⟨?_, ?_, ?_⟩
    · apply eOO; simp only [GC0, eQ, eL]; push_cast; ring
    · apply eOO; rw [eP, c0_L]; push_cast; ring
    rw [hr5, List.isChain_cons_cons]
    refine ⟨by apply eOO; push_cast; ring, ?_⟩
    rw [← hr5]
    refine colC_chain _ _ _ _ _ _ _ hkD (by rw [rM, rP, rL]; ring) (by rw [ru, rM, rL]; ring) ?_
    simp only [fin5C0, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply eOO; rw [hX']; push_cast; ring
    all_goals stpC0
  -- the band zig, then the run
  unfold YC0p
  refine zig_chain _ _ _ _ hkN ?_
  unfold C0T1
  obtain ⟨r1, hr1⟩ : ∃ r, blk (runC0 n s) 0 (aC0 n s + 1) (C0T2 n s) =
      (NC0 n s + 2 * YC0 n s + 2 + 0, false) :: r := ⟨blk (runC0 n s) 1 (aC0 n s) (C0T2 n s), rfl⟩
  rw [hr1, List.isChain_cons_cons]
  refine ⟨by stpC0, ?_⟩
  rw [← hr1]
  refine chain_blk' _ (runC0 n s) (fun t => (NC0 n s + 2 * YC0 n s + 2 + t, false)) (fun t => ⟨_, rfl⟩)
    (fun t => ?_) (aC0 n s + 1) 0 _ (by omega) (fun t' ht' => ?_)
  · simp only [runC0, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    stpC0
  obtain rfl : t' = aC0 n s := by omega
  -- the 9-cell piece
  unfold C0T2 C0T3
  simp only [runC0, litC0, List.cons_append, List.nil_append, List.isChain_cons_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try stpC0
  -- the blocks (none if n = 0), then the final piece
  cases n with
  | zero =>
    exact hF _ (by simp only [RC0]; push_cast; rw [rL]; ring)
  | succ n =>
    obtain ⟨r2, hr2⟩ := rep_head (blkC0 (n + 1) s) (fun ρ => ((4 * ρ + 1) * LC0 (n + 1) s, false))
      (fun ρ tl => GCt_head _ _ _ tl) 0 n (C0T5 (n + 1) s)
    rw [hr2, List.isChain_cons_cons]
    refine ⟨by stpC0, ?_⟩
    rw [← hr2]
    refine rep_chain _ _ (fun ρ => ((4 * ρ + 1) * LC0 (n + 1) s, false))
      (fun ρ => ((4 * ρ + 1) * LC0 (n + 1) s + 3 * LC0 (n + 1) s + 2 * GC0 (n + 1) s + 3, false))
      (fun ρ tl => GCt_head _ _ _ tl) (fun ρ tl h => GCt_chain _ _ _ (c0_G (n + 1) s) hkD tl h)
      (fun ρ => by stpC0) n 0 _ ?_
    refine hF _ ?_
    rw [show RC0 (n + 1) s = (4 * (0 + n) + 1) * LC0 (n + 1) s + 3 * LC0 (n + 1) s + 2 * GC0 (n + 1) s + 3 + 1 by
      simp only [RC0]; rw [c0_G]; ring]
    push_cast; ring

end C0

end FTGPU

#print axioms FTGPU.ft_unifC2
#print axioms FTGPU.ft_unifC0
