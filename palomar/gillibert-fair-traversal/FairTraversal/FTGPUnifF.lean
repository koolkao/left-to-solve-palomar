/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPUnifG

/-!
# Theorem 9.13 (F) in Lean: a ≡ b − 3 (mod 2b), 3 ∤ b, b ≥ 8 (new in v1.17.0)

Class (F): b even, b ≥ 8, 3 ∤ b, a = (2s + 1)b − 3, m = a² + b², with the row-only rule (D = ∅) and ends
(−2, 2), (−1, 1). Write Λ′ = 2sa + b, Λ = Λ′ + a (= (2s + 1)a + b, so bΛ = m + 3a) and

  e = (2β + 2)Λ + Λ′,

where b = 6β + 8 (case F2, b ≡ 2 (mod 6)) or b = 6β + 10 (case F4, b ≡ 4 (mod 6)). Then 3e = m + Λ (F2) or
3e = m − Λ (F4), so be ≡ a (F2) or be ≡ −a (F4) (mod m): the rule's k is −e (F2) or e (F4), and in both cases
e² + 1 = C·m with C = 16β²s² + 16β²s + 8β² + 48βs² + 40βs + 20β + 36s² + 24s + 13.

The path (read off the rule's σ/τ path, checked equal to it for every b ≤ 40, s ≤ 4 by
`code/gp/gen3/unif/protoF.py`) in rim coordinates (q = 1, R = [M, m), M = m − a), with X = βΛ and
g = m − e (g = 2e − Λ in F2, g = 2e + Λ in F4), is a sequence of descending zigzag bands of width Λ (one long
sweep down to 0, the inner partner alternating between +e and +g with period 3), the outer run R, two bands of
width Λ′, one column, a band of width Λ′, and a + 0 columns crossing R (`colC`). Every block is one of the bands of
`FTGPUnifB`/`FTGPUnifG`; everything is symbolic in (β, s), no `decide`.
-/

@[expose] public section


namespace FTGPU
open FTGP FTGPN FTGPC FTGPF

attribute [local irreducible] stepB emb

/-! ## Single columns and a junction lemma -/

section Col1

/-- one column entered at the lower cell: y → y + D -/
def c1L (y D : ℕ) : List (ℕ × Bool) := [(y, false), (y, true), (y + D, true), (y + D, false)]
/-- one column entered at the upper cell: y + D → y -/
def c1U (y D : ℕ) : List (ℕ × Bool) := [(y + D, false), (y + D, true), (y, true), (y, false)]

lemma c1L_head (y D : ℕ) (tl : List (ℕ × Bool)) : ∃ r, c1L y D ++ tl = (y, false) :: r := ⟨_, rfl⟩
lemma c1U_head (y D : ℕ) (tl : List (ℕ × Bool)) : ∃ r, c1U y D ++ tl = (y + D, false) :: r := ⟨_, rfl⟩
lemma zigD_head' (D y0 n : ℕ) (tl : List (ℕ × Bool)) :
    ∃ r, zigD D y0 n tl = (y0 + 2 * n + D, false) :: r := ⟨_, rfl⟩

lemma c1L_mem (y D : ℕ) (c : Bool) : (y, c) ∈ c1L y D ∧ (y + D, c) ∈ c1L y D := by
  cases c <;> simp [c1L]
lemma c1U_mem (y D : ℕ) (c : Bool) : (y, c) ∈ c1U y D ∧ (y + D, c) ∈ c1U y D := by
  cases c <;> simp [c1U]
lemma c1L_length (y D : ℕ) : (c1L y D).length = 4 := rfl
lemma c1U_length (y D : ℕ) : (c1U y D).length = 4 := rfl
lemma scN_c1L (y D : ℕ) (tl : List (ℕ × Bool)) : 2 + scN tl ≤ scN (c1L y D ++ tl) := by
  have := scN_append (c1L y D) tl
  have h : scN (c1L y D) = 2 := by simp [c1L, scN]
  omega
lemma scN_c1U (y D : ℕ) (tl : List (ℕ × Bool)) : 2 + scN tl ≤ scN (c1U y D ++ tl) := by
  have := scN_append (c1U y D) tl
  have h : scN (c1U y D) = 2 := by simp [c1U, scN]
  omega

lemma jn {α : Type} {R : α → α → Prop} {x h : α} {l : List α} (he : ∃ r, l = h :: r) (hs : R x h)
    (hl : List.IsChain R l) : List.IsChain R (x :: l) := by
  obtain ⟨r, rfl⟩ := he; exact List.isChain_cons_cons.2 ⟨hs, hl⟩

/-- `x = 2(ρL) + w` with ρ < β, w < 2L -/
lemma dsplit (x L β : ℕ) (hL : 0 < L) (hx : x < 2 * (β * L)) :
    ∃ ρ w, ρ < β ∧ w < 2 * L ∧ x = 2 * (ρ * L) + w := by
  refine ⟨x / (2 * L), x % (2 * L), (Nat.div_lt_iff_lt_mul (by omega)).2
    (by rw [show β * (2 * L) = 2 * (β * L) by ring]; exact hx), Nat.mod_lt _ (by omega), ?_⟩
  have := Nat.div_add_mod x (2 * L)
  calc x = 2 * L * (x / (2 * L)) + x % (2 * L) := this.symm
    _ = _ := by ring

variable {m : ℕ} [NeZero m] {k : ℤ}

lemma c1L_chain (y D : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y + D, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (c1L y D ++ tl) := by
  simp only [c1L, List.cons_append, List.nil_append, List.isChain_cons_cons]
  exact ⟨eOI _, sIp hD (by push_cast; ring), eIO _, htl⟩

lemma c1U_chain (y D : ℕ) (tl : List (ℕ × Bool)) (hD : (D : ZMod m) = k ∨ (D : ZMod m) = -k)
    (htl : List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) ((y, false) :: tl)) :
    List.IsChain (fun a b => stepB m k (emb 1 a) (emb 1 b) = true) (c1U y D ++ tl) := by
  simp only [c1U, List.cons_append, List.nil_append, List.isChain_cons_cons]
  exact ⟨eOI _, sIm hD (by push_cast; ring), eIO _, htl⟩

end Col1

/-- `gp m k` depends on k only through its residue modulo m -/
lemma gp_castF (m : ℕ) (k k' : ℤ) (h : ((k : ℤ) : ZMod m) = ((k' : ℤ) : ZMod m)) : gp m k = gp m k' := by
  unfold gp
  congr 1
  funext u v
  simp only [gpRel, h]

/-! ## F2: b = 6β + 8 -/

section F2
variable (β s : ℕ)

def bF2 : ℕ := 6 * β + 8
/-- a = (2s + 1)b − 3 -/
def aF2 : ℕ := 2 * s * bF2 β + 6 * β + 5
/-- a = 2nA + 3 -/
def nAF2 : ℕ := s * bF2 β + 3 * β + 1
/-- Λ′ = 2sa + b = 2nP + 2 -/
def LpF2 : ℕ := 2 * s * aF2 β s + bF2 β
def nPF2 : ℕ := s * aF2 β s + 3 * β + 3
/-- Λ = Λ′ + a = 2nL + 3 -/
def LF2 : ℕ := LpF2 β s + aF2 β s
def nLF2 : ℕ := nPF2 β s + nAF2 β s + 1
def XF2 : ℕ := β * LF2 β s
/-- e = (2β + 2)Λ + Λ′ ≡ −k -/
def eF2 : ℕ := 2 * XF2 β s + 2 * LF2 β s + LpF2 β s
/-- g = m − e = 2e − Λ ≡ k -/
def gF2 : ℕ := 4 * XF2 β s + 3 * LF2 β s + 2 * LpF2 β s
def mF2 : ℕ := aF2 β s ^ 2 + bF2 β ^ 2
/-- M = m − a -/
def MF2 : ℕ := 6 * XF2 β s + 4 * LF2 β s + 4 * LpF2 β s
def y1F2 : ℕ := 2 * XF2 β s + LpF2 β s
def b4F2 (t : ℕ) : ℕ := LpF2 β s + 2 * (t * LF2 β s)
def b2F2 (t : ℕ) : ℕ := b4F2 β s t + LF2 β s
def b3F2 (t : ℕ) : ℕ := eF2 β s + LpF2 β s + 2 * (t * LF2 β s)
def y2aF2 : ℕ := 4 * XF2 β s + 2 * LF2 β s + 2 * LpF2 β s
def sgF2 : ℕ := 2 * XF2 β s + 2 * (nLF2 β s + 1) + LpF2 β s
def y2bF2 : ℕ := 2 * XF2 β s + LF2 β s + LpF2 β s
def PF2 : ℕ := 2 * XF2 β s + LF2 β s + 2 * LpF2 β s
def uF2 : ℕ := 4 * XF2 β s + 2 * LF2 β s + 3 * LpF2 β s

lemma f2_a : aF2 β s = 2 * nAF2 β s + 3 := by simp only [aF2, nAF2]; ring
lemma f2_Lp : LpF2 β s = 2 * nPF2 β s + 2 := by simp only [LpF2, nPF2, bF2]; ring
lemma f2_L : LF2 β s = 2 * nLF2 β s + 3 := by
  have := f2_a β s; have := f2_Lp β s; simp only [LF2, nLF2]; omega
lemma f2_m : mF2 β s = eF2 β s + gF2 β s := by
  simp only [mF2, eF2, gF2, XF2, LF2, LpF2, aF2, bF2]; ring
lemma f2_kk : eF2 β s ^ 2 + 1 = (16 * β ^ 2 * s ^ 2 + 16 * β ^ 2 * s + 8 * β ^ 2 + 48 * β * s ^ 2 + 40 * β * s +
    20 * β + 36 * s ^ 2 + 24 * s + 13) * mF2 β s := by
  simp only [mF2, eF2, XF2, LF2, LpF2, aF2, bF2]; ring
lemma f2_be : bF2 β * eF2 β s = aF2 β s + (2 * β + 3) * mF2 β s := by
  simp only [mF2, eF2, XF2, LF2, LpF2, aF2, bF2]; ring

/-- one triple of bands: S2 (+e, entered low), S3 (+e, entered low), S4 (+g, entered high) -/
def tripF2 (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  c1L (b2F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s) ++ zevD (eF2 β s) (b2F2 β s t) (nLF2 β s + 1)
    (c1L (b3F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s) ++ zevD (eF2 β s) (b3F2 β s t) (nLF2 β s + 1)
      (zigD (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl))

def runF2 (t : ℕ) : List (ℕ × Bool) := [(MF2 β s + t, false)]
def finF2 : List (ℕ × Bool) :=
  [(PF2 β s + 2 * (nAF2 β s + 1), false), (PF2 β s + 2 * (nAF2 β s + 1), true),
   (MF2 β s + 2 * (nAF2 β s + 1), true), (uF2 β s + 2 * (nAF2 β s + 1), true),
   (uF2 β s + 2 * (nAF2 β s + 1), false)]

def F2T6 : List (ℕ × Bool) := blk (colC (PF2 β s) (MF2 β s) (uF2 β s) 0) 0 (nAF2 β s + 1) (finF2 β s)
def F2T5 : List (ℕ × Bool) := c1U (sgF2 β s) (gF2 β s) ++ zevA (eF2 β s) (y2bF2 β s) (nPF2 β s + 1) (F2T6 β s)
def F2T4 : List (ℕ × Bool) := zevD (eF2 β s) (y2aF2 β s) (nPF2 β s + 1) (F2T5 β s)
def F2T3 : List (ℕ × Bool) := blkD (runF2 β s) 0 (aF2 β s) (F2T4 β s)
def F2T2 : List (ℕ × Bool) := zerD (eF2 β s) 0 (nPF2 β s + 1) (F2T3 β s)
def F2T1 : List (ℕ × Bool) := repD (tripF2 β s) 0 β (F2T2 β s)
/-- **the Hamiltonian path of Theorem 9.13 (F), b = 6β + 8** -/
def YF2 : List (ℕ × Bool) := zerD (gF2 β s) (y1F2 β s) (nLF2 β s + 1) (F2T1 β s)

lemma tripF2_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ tripF2 β s t tl := by
  unfold tripF2
  exact List.mem_append_right _ (zevD_mem_tl _ _ _ _ (List.mem_append_right _ (zevD_mem_tl _ _ _ _
    (zigD_mem_tl _ _ _ _ h))))

lemma tripF2_S4 (t : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (c : Bool) (h1 : b4F2 β s t ≤ y)
    (h2 : y ≤ b4F2 β s t + 2 * (nLF2 β s + 1)) :
    (y, c) ∈ tripF2 β s t tl ∧ (y + gF2 β s, c) ∈ tripF2 β s t tl := by
  have h := zigD_mem (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl y c h1 h2
  unfold tripF2
  exact ⟨List.mem_append_right _ (zevD_mem_tl _ _ _ _ (List.mem_append_right _ (zevD_mem_tl _ _ _ _ h.1))),
    List.mem_append_right _ (zevD_mem_tl _ _ _ _ (List.mem_append_right _ (zevD_mem_tl _ _ _ _ h.2)))⟩

lemma tripF2_S3 (t : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (c : Bool) (h1 : b3F2 β s t ≤ y)
    (h2 : y ≤ b3F2 β s t + 2 * (nLF2 β s + 1)) :
    (y, c) ∈ tripF2 β s t tl ∧ (y + eF2 β s, c) ∈ tripF2 β s t tl := by
  unfold tripF2
  rcases Nat.lt_or_ge y (b3F2 β s t + 2 * (nLF2 β s + 1)) with h | h
  · have h' := zevD_mem (eF2 β s) (b3F2 β s t) (nLF2 β s + 1) (zigD (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl)
      y c h1 h
    exact ⟨List.mem_append_right _ (zevD_mem_tl _ _ _ _ (List.mem_append_right _ h'.1)),
      List.mem_append_right _ (zevD_mem_tl _ _ _ _ (List.mem_append_right _ h'.2))⟩
  · obtain rfl : y = b3F2 β s t + 2 * (nLF2 β s + 1) := by omega
    have h' := c1L_mem (b3F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s) c
    exact ⟨List.mem_append_right _ (zevD_mem_tl _ _ _ _ (List.mem_append_left _ h'.1)),
      List.mem_append_right _ (zevD_mem_tl _ _ _ _ (List.mem_append_left _ h'.2))⟩

lemma tripF2_S2 (t : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (c : Bool) (h1 : b2F2 β s t ≤ y)
    (h2 : y ≤ b2F2 β s t + 2 * (nLF2 β s + 1)) :
    (y, c) ∈ tripF2 β s t tl ∧ (y + eF2 β s, c) ∈ tripF2 β s t tl := by
  unfold tripF2
  rcases Nat.lt_or_ge y (b2F2 β s t + 2 * (nLF2 β s + 1)) with h | h
  · have h' := zevD_mem (eF2 β s) (b2F2 β s t) (nLF2 β s + 1) (c1L (b3F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s) ++
      zevD (eF2 β s) (b3F2 β s t) (nLF2 β s + 1) (zigD (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl)) y c h1 h
    exact ⟨List.mem_append_right _ h'.1, List.mem_append_right _ h'.2⟩
  · obtain rfl : y = b2F2 β s t + 2 * (nLF2 β s + 1) := by omega
    have h' := c1L_mem (b2F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s) c
    exact ⟨List.mem_append_left _ h'.1, List.mem_append_left _ h'.2⟩

lemma tripF2_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (tripF2 β s t tl).length = (24 * (nLF2 β s + 1) + 12) + tl.length := by
  simp only [tripF2, List.length_append, c1L_length, zevD_length, zigD_length]; ring

lemma tripF2_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (12 * (nLF2 β s + 1) + 6) + scN tl ≤ scN (tripF2 β s t tl) := by
  have h5 := zigD_scN (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl
  have h4 := zevD_scN (eF2 β s) (b3F2 β s t) (nLF2 β s + 1) (zigD (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl)
  have h3 := scN_c1L (b3F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s)
    (zevD (eF2 β s) (b3F2 β s t) (nLF2 β s + 1) (zigD (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl))
  have h2 := zevD_scN (eF2 β s) (b2F2 β s t) (nLF2 β s + 1) (c1L (b3F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s) ++
    zevD (eF2 β s) (b3F2 β s t) (nLF2 β s + 1) (zigD (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl))
  have h1 := scN_c1L (b2F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s) (zevD (eF2 β s) (b2F2 β s t) (nLF2 β s + 1)
    (c1L (b3F2 β s t + 2 * (nLF2 β s + 1)) (eF2 β s) ++
      zevD (eF2 β s) (b3F2 β s t) (nLF2 β s + 1) (zigD (gF2 β s) (b4F2 β s t) (nLF2 β s + 1) tl)))
  unfold tripF2; omega

lemma f2mT1 {x : ℕ × Bool} (hx : x ∈ F2T1 β s) : x ∈ YF2 β s := zerD_mem_tl _ _ _ _ hx
lemma f2mTrip {x : ℕ × Bool} (ρ : ℕ) (hρ : ρ < β) (hx : ∀ tl, x ∈ tripF2 β s ρ tl) : x ∈ YF2 β s :=
  f2mT1 β s (mem_repD (tripF2 β s) (tripF2_tl β s) 0 _ ρ (fun tl => by rw [zero_add]; exact hx tl) β hρ)
lemma f2mT2 {x : ℕ × Bool} (hx : x ∈ F2T2 β s) : x ∈ YF2 β s :=
  f2mT1 β s (mem_repD_tl _ (tripF2_tl β s) 0 _ hx β)
lemma f2mT3 {x : ℕ × Bool} (hx : x ∈ F2T3 β s) : x ∈ YF2 β s := f2mT2 β s (zerD_mem_tl _ _ _ _ hx)
lemma f2mRun (t : ℕ) (ht : t < aF2 β s) : (MF2 β s + t, false) ∈ YF2 β s :=
  f2mT3 β s (mem_blkD _ 0 _ t (by simp [runF2]) _ ht)
lemma f2mT4 {x : ℕ × Bool} (hx : x ∈ F2T4 β s) : x ∈ YF2 β s := f2mT3 β s (mem_blkD_tl _ _ _ hx _)
lemma f2mT5 {x : ℕ × Bool} (hx : x ∈ F2T5 β s) : x ∈ YF2 β s := f2mT4 β s (zevD_mem_tl _ _ _ _ hx)
lemma f2mT6 {x : ℕ × Bool} (hx : x ∈ F2T6 β s) : x ∈ YF2 β s :=
  f2mT5 β s (List.mem_append_right _ (zevA_mem_tl _ _ _ _ hx))
lemma f2mFin {x : ℕ × Bool} (hx : x ∈ finF2 β s) : x ∈ YF2 β s := f2mT6 β s (mem_blk_tl _ _ _ _ hx)

lemma length_YF2 : (YF2 β s).length = 2 * mF2 β s := by
  simp only [YF2, F2T1, F2T2, F2T3, F2T4, F2T5, F2T6, zerD_length,
    length_repD (tripF2 β s) _ (tripF2_length β s), zevD_length, zevA_length,
    length_blkD (runF2 β s) 1 (fun t => by simp [runF2]), colC_length, List.length_append, c1U_length,
    finF2, List.length_cons, List.length_nil]
  have := f2_m β s; have := f2_a β s; have := f2_Lp β s; have hL3 := f2_L β s
  have hL : LF2 β s = LpF2 β s + aF2 β s := rfl
  have e1 : β * (24 * (nLF2 β s + 1) + 12) = 12 * XF2 β s := by
    rw [show 24 * (nLF2 β s + 1) + 12 = 12 * LF2 β s by omega]; simp only [XF2]; ring
  have : eF2 β s = 2 * XF2 β s + 2 * LF2 β s + LpF2 β s := rfl
  have : gF2 β s = 4 * XF2 β s + 3 * LF2 β s + 2 * LpF2 β s := rfl
  omega

lemma spokes_YF2 : 2 * mF2 β s ≤ 3 * scN (YF2 β s) + 1 := by
  have h1 := zerD_scN (gF2 β s) (y1F2 β s) (nLF2 β s + 1) (F2T1 β s)
  have h2 := scN_repD (tripF2 β s) _ (tripF2_scN β s) 0 (F2T2 β s) β
  have h3 := zerD_scN (eF2 β s) 0 (nPF2 β s + 1) (F2T3 β s)
  have h4 := scN_blkD (runF2 β s) 0 (fun _ => Nat.zero_le _) 0 (F2T4 β s) (aF2 β s)
  have h5 := zevD_scN (eF2 β s) (y2aF2 β s) (nPF2 β s + 1) (F2T5 β s)
  have h6 := scN_c1U (sgF2 β s) (gF2 β s) (zevA (eF2 β s) (y2bF2 β s) (nPF2 β s + 1) (F2T6 β s))
  have h7 := zevA_scN (eF2 β s) (y2bF2 β s) (nPF2 β s + 1) (F2T6 β s)
  have h8 := colC_scN (PF2 β s) (MF2 β s) (uF2 β s) 0 (nAF2 β s + 1) (finF2 β s)
  have h9 : scN (finF2 β s) = 2 := by simp [finF2, scN]
  have := f2_m β s; have := f2_a β s; have := f2_Lp β s; have hL3 := f2_L β s
  have hL : LF2 β s = LpF2 β s + aF2 β s := rfl
  have e1 : β * (12 * (nLF2 β s + 1) + 6) = 6 * XF2 β s := by
    rw [show 12 * (nLF2 β s + 1) + 6 = 6 * LF2 β s by omega]; simp only [XF2]; ring
  have : eF2 β s = 2 * XF2 β s + 2 * LF2 β s + LpF2 β s := rfl
  have : gF2 β s = 4 * XF2 β s + 3 * LF2 β s + 2 * LpF2 β s := rfl
  simp only [YF2, F2T1, F2T2, F2T3, F2T4, F2T5, F2T6, mul_zero] at *
  omega

lemma cover_YF2 : ∀ y < mF2 β s, ∀ c, (y, c) ∈ YF2 β s := by
  intro y hy c
  have := f2_m β s; have := f2_a β s; have := f2_Lp β s; have := f2_L β s
  have hL : LF2 β s = LpF2 β s + aF2 β s := rfl
  have hnL : nLF2 β s = nPF2 β s + nAF2 β s + 1 := rfl
  have : eF2 β s = 2 * XF2 β s + 2 * LF2 β s + LpF2 β s := rfl
  have : gF2 β s = 4 * XF2 β s + 3 * LF2 β s + 2 * LpF2 β s := rfl
  have : MF2 β s = 6 * XF2 β s + 4 * LF2 β s + 4 * LpF2 β s := rfl
  have : y1F2 β s = 2 * XF2 β s + LpF2 β s := rfl
  have : y2aF2 β s = 4 * XF2 β s + 2 * LF2 β s + 2 * LpF2 β s := rfl
  have : sgF2 β s = 2 * XF2 β s + 2 * (nLF2 β s + 1) + LpF2 β s := rfl
  have : y2bF2 β s = 2 * XF2 β s + LF2 β s + LpF2 β s := rfl
  have : PF2 β s = 2 * XF2 β s + LF2 β s + 2 * LpF2 β s := rfl
  have : uF2 β s = 4 * XF2 β s + 2 * LF2 β s + 3 * LpF2 β s := rfl
  have hX : XF2 β s = β * LF2 β s := rfl
  -- [0, Λ′): the last band of the sweep (lower cells)
  rcases Nat.lt_or_ge y (LpF2 β s) with i1 | i1
  · exact f2mT2 β s (zerD_mem _ 0 _ _ y c (by omega) (by omega)).1
  -- [Λ′, Λ′ + 2X): the triples, S4 / S2 lower cells
  rcases Nat.lt_or_ge y (LpF2 β s + 2 * XF2 β s) with i2 | i2
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplit (y - LpF2 β s) (LF2 β s) β (by omega) (by omega)
    rcases Nat.lt_or_ge w (LF2 β s) with j | j
    · exact f2mTrip β s ρ hρ (fun tl => (tripF2_S4 β s ρ tl y c (by simp only [b4F2]; omega)
        (by simp only [b4F2]; omega)).1)
    · exact f2mTrip β s ρ hρ (fun tl => (tripF2_S2 β s ρ tl y c (by simp only [b2F2, b4F2]; omega)
        (by simp only [b2F2, b4F2]; omega)).1)
  -- S1, lower cells
  rcases Nat.lt_or_ge y (y1F2 β s + 2 * (nLF2 β s + 1)) with i3 | i3
  · exact (zerD_mem _ _ _ _ y c (by omega) i3).1
  -- the single column
  rcases Nat.lt_or_ge y (sgF2 β s + 1) with i4 | i4
  · obtain rfl : y = sgF2 β s := by omega
    exact f2mT5 β s (List.mem_append_left _ (c1U_mem _ _ c).1)
  -- band 2b, lower cells
  rcases Nat.lt_or_ge y (y2bF2 β s + 2 * (nPF2 β s + 1)) with i5 | i5
  · exact f2mT5 β s (List.mem_append_right _ (zevA_mem _ _ _ _ y c (by omega) i5).1)
  -- the R-crossing columns, P side
  rcases Nat.lt_or_ge y (PF2 β s + 2 * (nAF2 β s + 1)) with i6 | i6
  · obtain ⟨x, rfl⟩ : ∃ x, y = PF2 β s + 0 + x := ⟨y - PF2 β s, by omega⟩
    exact f2mT6 β s (colC_mem _ _ _ 0 _ _ x (by omega) c).1
  rcases Nat.lt_or_ge y (PF2 β s + 2 * (nAF2 β s + 1) + 1) with i7 | i7
  · obtain rfl : y = PF2 β s + 2 * (nAF2 β s + 1) := by omega
    exact f2mFin β s (by cases c <;> simp [finF2])
  -- [e, e + Λ′): the last band of the sweep (upper cells)
  rcases Nat.lt_or_ge y (eF2 β s + LpF2 β s) with i8 | i8
  · have h := (zerD_mem (eF2 β s) 0 (nPF2 β s + 1) (F2T3 β s) (y - eF2 β s) c (by omega) (by omega)).2
    rw [show y - eF2 β s + eF2 β s = y by omega] at h
    exact f2mT2 β s h
  -- the triples, S3 lower / S2 upper cells
  rcases Nat.lt_or_ge y (eF2 β s + LpF2 β s + 2 * XF2 β s) with i9 | i9
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplit (y - (eF2 β s + LpF2 β s)) (LF2 β s) β (by omega) (by omega)
    rcases Nat.lt_or_ge w (LF2 β s) with j | j
    · exact f2mTrip β s ρ hρ (fun tl => (tripF2_S3 β s ρ tl y c (by simp only [b3F2]; omega)
        (by simp only [b3F2]; omega)).1)
    · exact f2mTrip β s ρ hρ (fun tl => by
        have h := (tripF2_S2 β s ρ tl (y - eF2 β s) c (by simp only [b2F2, b4F2]; omega)
          (by simp only [b2F2, b4F2]; omega)).2
        rwa [show y - eF2 β s + eF2 β s = y by omega] at h)
  -- band 2a, lower cells
  rcases Nat.lt_or_ge y (y2aF2 β s + 2 * (nPF2 β s + 1)) with i10 | i10
  · exact f2mT4 β s (zevD_mem _ _ _ _ y c (by omega) i10).1
  -- the R-crossing columns, u side
  rcases Nat.lt_or_ge y (uF2 β s + 2 * (nAF2 β s + 1)) with i11 | i11
  · obtain ⟨x, rfl⟩ : ∃ x, y = uF2 β s + 0 + x := ⟨y - uF2 β s, by omega⟩
    exact f2mT6 β s (colC_mem _ _ _ 0 _ _ x (by omega) c).2.1
  rcases Nat.lt_or_ge y (uF2 β s + 2 * (nAF2 β s + 1) + 1) with i12 | i12
  · obtain rfl : y = uF2 β s + 2 * (nAF2 β s + 1) := by omega
    exact f2mFin β s (by cases c <;> simp [finF2])
  -- band 2b, upper cells
  rcases Nat.lt_or_ge y (gF2 β s + LpF2 β s) with i13 | i13
  · have h := (zevA_mem (eF2 β s) (y2bF2 β s) (nPF2 β s + 1) (F2T6 β s) (y - eF2 β s) c (by omega)
      (by omega)).2
    rw [show y - eF2 β s + eF2 β s = y by omega] at h
    exact f2mT5 β s (List.mem_append_right _ h)
  -- the triples, S4 upper / S3 upper cells
  rcases Nat.lt_or_ge y (gF2 β s + LpF2 β s + 2 * XF2 β s) with i14 | i14
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplit (y - (gF2 β s + LpF2 β s)) (LF2 β s) β (by omega) (by omega)
    rcases Nat.lt_or_ge w (LF2 β s) with j | j
    · exact f2mTrip β s ρ hρ (fun tl => by
        have h := (tripF2_S4 β s ρ tl (y - gF2 β s) c (by simp only [b4F2]; omega)
          (by simp only [b4F2]; omega)).2
        rwa [show y - gF2 β s + gF2 β s = y by omega] at h)
    · exact f2mTrip β s ρ hρ (fun tl => by
        have h := (tripF2_S3 β s ρ tl (y - eF2 β s) c (by simp only [b3F2]; omega)
          (by simp only [b3F2]; omega)).2
        rwa [show y - eF2 β s + eF2 β s = y by omega] at h)
  -- S1, upper cells
  rcases Nat.lt_or_ge y (gF2 β s + y1F2 β s + 2 * (nLF2 β s + 1)) with i15 | i15
  · have h := (zerD_mem (gF2 β s) (y1F2 β s) (nLF2 β s + 1) (F2T1 β s) (y - gF2 β s) c (by omega)
      (by omega)).2
    rwa [show y - gF2 β s + gF2 β s = y by omega] at h
  -- the single column, upper cell
  rcases Nat.lt_or_ge y (sgF2 β s + gF2 β s + 1) with i16 | i16
  · obtain rfl : y = sgF2 β s + gF2 β s := by omega
    exact f2mT5 β s (List.mem_append_left _ (c1U_mem _ _ c).2)
  -- band 2a, upper cells
  rcases Nat.lt_or_ge y (MF2 β s) with i17 | i17
  · have h := (zevD_mem (eF2 β s) (y2aF2 β s) (nPF2 β s + 1) (F2T5 β s) (y - eF2 β s) c (by omega)
      (by omega)).2
    rw [show y - eF2 β s + eF2 β s = y by omega] at h
    exact f2mT4 β s h
  -- R = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MF2 β s + t := ⟨y - MF2 β s, by omega⟩
    exact f2mRun β s t (by omega)
  rcases Nat.lt_or_ge y (MF2 β s + 2 * (nAF2 β s + 1)) with i18 | i18
  · obtain ⟨x, rfl⟩ : ∃ x, y = MF2 β s + 0 + x := ⟨y - MF2 β s, by omega⟩
    exact f2mT6 β s (colC_mem _ _ _ 0 _ _ x (by omega) true).2.2
  obtain rfl : y = MF2 β s + 2 * (nAF2 β s + 1) := by omega
  exact f2mFin β s (by simp [finF2])

set_option hygiene false in
/-- a polynomial identity mod m in (β, s, t) -/
local macro "zF2" : tactic => `(tactic| ((simp only [bF2, aF2, nAF2, LpF2, nPF2, LF2, nLF2, XF2, eF2, gF2, MF2,
    y1F2, b4F2, b2F2, b3F2, y2aF2, sgF2, y2bF2, PF2, uF2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, Nat.cast_pow]) <;>
  first | ring1 | linear_combination h0 | linear_combination -h0))

set_option hygiene false in
/-- one step of the (F2) path -/
local macro "sF2" : tactic => `(tactic| (try beta_reduce) <;> first
  | exact eOI _
  | exact eIO _
  | (apply eOO; zF2)
  | (apply eOOn; zF2)
  | (apply sIp hDe; zF2)
  | (apply sIm hDe; zF2)
  | (apply sIp hDg; zF2)
  | (apply sIm hDg; zF2))

open Classical in
/-- **Theorem 9.13 (F), b = 6β + 8, in Lean**: for b = 6β + 8, a = (2s + 1)b − 3, m = a² + b² and k = −e,
e = (2β + 2)Λ + Λ′ (so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal (the #339 conclusion). -/
theorem ft_unifF2 {m : ℕ} [NeZero m] (hm : m = mF2 β s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (-(eF2 β s : ℤ))).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (-(eF2 β s : ℤ))).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have hm0 : ((mF2 β s : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  have h0 := hm0
  simp only [mF2, bF2, aF2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] at h0
  have heg : ((eF2 β s : ℕ) : ZMod m) + ((gF2 β s : ℕ) : ZMod m) = 0 := by
    rw [← Nat.cast_add, ← f2_m]; exact hm0
  have hDe : ((eF2 β s : ℕ) : ZMod m) = ((-(eF2 β s : ℤ) : ℤ) : ZMod m) ∨
      ((eF2 β s : ℕ) : ZMod m) = -((-(eF2 β s : ℤ) : ℤ) : ZMod m) := Or.inr (by push_cast; ring)
  have hDg : ((gF2 β s : ℕ) : ZMod m) = ((-(eF2 β s : ℤ) : ℤ) : ZMod m) ∨
      ((gF2 β s : ℕ) : ZMod m) = -((-(eF2 β s : ℤ) : ℤ) : ZMod m) :=
    Or.inl (by push_cast; linear_combination heg)
  have hkk : ((-(eF2 β s : ℤ) : ℤ) : ZMod m) * ((-(eF2 β s : ℤ) : ℤ) : ZMod m) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) (f2_kk β s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, hm0, mul_zero] at h
    push_cast; linear_combination h
  have hm3 : 3 ≤ m := by
    have : 3 ≤ bF2 β ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ bF2 β by simp only [bF2]; omega) 2)
    rw [hm, mF2]; exact le_trans this (Nat.le_add_left _ _)
  refine ft_of_ylist (k := -(eF2 β s : ℤ)) hm3 hkk 1 1 (by ring) (YF2 β s) (by rw [hm]; exact length_YF2 β s)
    (by rw [hm]; exact cover_YF2 β s) ?_ (by rw [hm]; exact spokes_YF2 β s)
  -- the triple of bands
  have hc : ∀ t tl, List.IsChain (fun a b => stepB m (-(eF2 β s : ℤ)) (emb 1 a) (emb 1 b) = true)
      ((b4F2 β s t, false) :: tl) →
      List.IsChain (fun a b => stepB m (-(eF2 β s : ℤ)) (emb 1 a) (emb 1 b) = true) (tripF2 β s t tl) := by
    intro t tl h
    unfold tripF2
    refine c1L_chain _ _ _ hDe ?_
    refine jn (zevD_head _ _ _ _) (by sF2) (zevD_chain _ _ _ _ hDe ?_)
    refine jn (c1L_head _ _ _) (by sF2) (c1L_chain _ _ _ hDe ?_)
    refine jn (zevD_head _ _ _ _) (by sF2) (zevD_chain _ _ _ _ hDe ?_)
    exact jn (zigD_head' _ _ _ _) (by sF2) (zigD_chain _ _ _ _ hDg h)
  have hl : ∀ t, stepB m (-(eF2 β s : ℤ)) (emb 1 (b4F2 β s (t + 1), false))
      (emb 1 (b2F2 β s t + 2 * (nLF2 β s + 1), false)) = true := fun t => by sF2
  -- the rest of the path, from the last band of the sweep on
  have hT2 : List.IsChain (fun a b => stepB m (-(eF2 β s : ℤ)) (emb 1 a) (emb 1 b) = true) (F2T2 β s) := by
    unfold F2T2
    refine zerD_chain _ _ _ _ hDe ?_
    unfold F2T3
    rw [show aF2 β s = (2 * nAF2 β s + 2) + 1 by rw [f2_a]]
    refine jn (blkD_head (runF2 β s) (fun t => (MF2 β s + t, false)) (fun t => ⟨_, rfl⟩) 0 _ _) (by sF2) ?_
    refine chain_blkD _ (runF2 β s) (fun t => (MF2 β s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 _ ?_ _
    · simp only [runF2, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      sF2
    simp only [runF2, List.cons_append, List.nil_append]
    unfold F2T4
    refine jn (zevD_head _ _ _ _) (by sF2) (zevD_chain _ _ _ _ hDe ?_)
    unfold F2T5
    refine jn (c1U_head _ _ _) (by sF2) (c1U_chain _ _ _ hDg ?_)
    refine jn (zevA_head _ _ _ _) (by sF2) (zevA_chain _ _ _ _ hDe ?_)
    unfold F2T6
    refine jn (colC_head _ _ _ _ _ _) (by sF2) (colC_chain _ _ _ _ _ _ _ hDg (by zF2) (by zF2) ?_)
    simp only [finF2, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> sF2
  -- S1, then the triples
  unfold YF2
  refine zerD_chain _ _ _ _ hDg ?_
  unfold F2T1
  rcases Nat.eq_zero_or_pos β with hβ | hβ
  · subst hβ
    exact jn (zerD_head _ _ _ _) (by sF2) hT2
  · obtain ⟨β', rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by omega⟩
    refine jn (repD_head (tripF2 (β' + 1) s) (fun t => (b2F2 (β' + 1) s t + 2 * (nLF2 (β' + 1) s + 1), false))
      (fun t tl => c1L_head _ _ _) 0 β' _) (by sF2) ?_
    refine repD_chain (tripF2 (β' + 1) s)
      (fun a b => stepB m (-(eF2 (β' + 1) s : ℤ)) (emb 1 a) (emb 1 b) = true) (fun t => (b2F2 (β' + 1) s t + 2 * (nLF2 (β' + 1) s + 1), false))
      (fun t => (b4F2 (β' + 1) s t, false))
      (fun t tl => c1L_head _ _ _) hc hl 0 _ ?_ β'
    exact jn (zerD_head _ _ _ _) (by sF2) hT2

end F2

/-! ## F4: b = 6β + 10 -/

section F4
variable (β s : ℕ)

def bF4 : ℕ := 6 * β + 10
/-- a = (2s + 1)b − 3 -/
def aF4 : ℕ := 2 * s * bF4 β + 6 * β + 7
/-- a = 2nA + 3 -/
def nAF4 : ℕ := s * bF4 β + 3 * β + 2
/-- Λ′ = 2sa + b = 2nP + 2 -/
def LpF4 : ℕ := 2 * s * aF4 β s + bF4 β
def nPF4 : ℕ := s * aF4 β s + 3 * β + 4
/-- Λ = Λ′ + a = 2nL + 3 -/
def LF4 : ℕ := LpF4 β s + aF4 β s
def nLF4 : ℕ := nPF4 β s + nAF4 β s + 1
def XF4 : ℕ := β * LF4 β s
/-- e = (2β + 2)Λ + Λ′ ≡ k -/
def eF4 : ℕ := 2 * XF4 β s + 2 * LF4 β s + LpF4 β s
/-- g = m − e = 2e + Λ ≡ −k -/
def gF4 : ℕ := 4 * XF4 β s + 5 * LF4 β s + 2 * LpF4 β s
def mF4 : ℕ := aF4 β s ^ 2 + bF4 β ^ 2
/-- M = m − a -/
def MF4 : ℕ := 6 * XF4 β s + 6 * LF4 β s + 4 * LpF4 β s
def y1F4 : ℕ := 4 * XF4 β s + 3 * LF4 β s + 2 * LpF4 β s
def b1F4 (t : ℕ) : ℕ := 2 * LF4 β s + LpF4 β s + 2 * (t * LF4 β s)
def b2F4 (t : ℕ) : ℕ := LF4 β s + LpF4 β s + 2 * (t * LF4 β s)
def b3F4 (t : ℕ) : ℕ := 2 * XF4 β s + 3 * LF4 β s + 2 * LpF4 β s + 2 * (t * LF4 β s)
def y2aF4 : ℕ := 2 * XF4 β s + LF4 β s + LpF4 β s
def sgF4 : ℕ := 4 * XF4 β s + 3 * LF4 β s + 2 * LpF4 β s + 2 * (nLF4 β s + 1)
def PF4 : ℕ := 4 * XF4 β s + 4 * LF4 β s + 3 * LpF4 β s
def uF4 : ℕ := 2 * XF4 β s + LF4 β s + 2 * LpF4 β s

lemma f4_a : aF4 β s = 2 * nAF4 β s + 3 := by simp only [aF4, nAF4]; ring
lemma f4_Lp : LpF4 β s = 2 * nPF4 β s + 2 := by simp only [LpF4, nPF4, bF4]; ring
lemma f4_L : LF4 β s = 2 * nLF4 β s + 3 := by
  have := f4_a β s; have := f4_Lp β s; simp only [LF4, nLF4]; omega
lemma f4_m : mF4 β s = eF4 β s + gF4 β s := by
  simp only [mF4, eF4, gF4, XF4, LF4, LpF4, aF4, bF4]; ring
lemma f4_kk : eF4 β s ^ 2 + 1 = (16 * β ^ 2 * s ^ 2 + 16 * β ^ 2 * s + 8 * β ^ 2 + 48 * β * s ^ 2 + 40 * β * s +
    20 * β + 36 * s ^ 2 + 24 * s + 13) * mF4 β s := by
  simp only [mF4, eF4, XF4, LF4, LpF4, aF4, bF4]; ring
lemma f4_be : bF4 β * eF4 β s + aF4 β s = (2 * β + 3) * mF4 β s := by
  simp only [mF4, eF4, XF4, LF4, LpF4, aF4, bF4]; ring

/-- one triple of bands: T1 (+e, entered high), T2 (+g, entered low), T3 (+e, entered high) -/
def tripF4 (t : ℕ) (tl : List (ℕ × Bool)) : List (ℕ × Bool) :=
  zigD (eF4 β s) (b1F4 β s t) (nLF4 β s + 1)
    (c1L (b2F4 β s t + 2 * (nLF4 β s + 1)) (gF4 β s) ++ zevD (gF4 β s) (b2F4 β s t) (nLF4 β s + 1)
      (zigD (eF4 β s) (b3F4 β s t) (nLF4 β s + 1) tl))

def runF4 (t : ℕ) : List (ℕ × Bool) := [(MF4 β s + t, false)]
def finF4 : List (ℕ × Bool) :=
  [(PF4 β s + 2 * (nAF4 β s + 1), false), (PF4 β s + 2 * (nAF4 β s + 1), true),
   (MF4 β s + 2 * (nAF4 β s + 1), true), (uF4 β s + 2 * (nAF4 β s + 1), true),
   (uF4 β s + 2 * (nAF4 β s + 1), false)]

def F4T7 : List (ℕ × Bool) := blk (colC (PF4 β s) (MF4 β s) (uF4 β s) 0) 0 (nAF4 β s + 1) (finF4 β s)
def F4T6 : List (ℕ × Bool) := c1U (sgF4 β s) (eF4 β s) ++ zup (eF4 β s) (eF4 β s) (nPF4 β s + 1) (F4T7 β s)
def F4T5 : List (ℕ × Bool) := zevD (gF4 β s) (y2aF4 β s) (nPF4 β s + 1) (F4T6 β s)
def F4T4 : List (ℕ × Bool) := blkD (runF4 β s) 0 (aF4 β s) (F4T5 β s)
def F4T3 : List (ℕ × Bool) := zerD (gF4 β s) 0 (nPF4 β s + 1) (F4T4 β s)
def F4T2 : List (ℕ × Bool) := zigD (eF4 β s) (LpF4 β s) (nLF4 β s + 1) (F4T3 β s)
def F4T1 : List (ℕ × Bool) := repD (tripF4 β s) 0 β (F4T2 β s)
/-- **the Hamiltonian path of Theorem 9.13 (F), b = 6β + 10** -/
def YF4 : List (ℕ × Bool) := zerD (eF4 β s) (y1F4 β s) (nLF4 β s + 1) (F4T1 β s)

lemma tripF4_tl (t : ℕ) (tl : List (ℕ × Bool)) (x : ℕ × Bool) (h : x ∈ tl) : x ∈ tripF4 β s t tl := by
  unfold tripF4
  exact zigD_mem_tl _ _ _ _ (List.mem_append_right _ (zevD_mem_tl _ _ _ _ (zigD_mem_tl _ _ _ _ h)))

lemma tripF4_S1 (t : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (c : Bool) (h1 : b1F4 β s t ≤ y)
    (h2 : y ≤ b1F4 β s t + 2 * (nLF4 β s + 1)) :
    (y, c) ∈ tripF4 β s t tl ∧ (y + eF4 β s, c) ∈ tripF4 β s t tl := by
  unfold tripF4; exact zigD_mem _ _ _ _ y c h1 h2

lemma tripF4_S3 (t : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (c : Bool) (h1 : b3F4 β s t ≤ y)
    (h2 : y ≤ b3F4 β s t + 2 * (nLF4 β s + 1)) :
    (y, c) ∈ tripF4 β s t tl ∧ (y + eF4 β s, c) ∈ tripF4 β s t tl := by
  have h := zigD_mem (eF4 β s) (b3F4 β s t) (nLF4 β s + 1) tl y c h1 h2
  unfold tripF4
  exact ⟨zigD_mem_tl _ _ _ _ (List.mem_append_right _ (zevD_mem_tl _ _ _ _ h.1)),
    zigD_mem_tl _ _ _ _ (List.mem_append_right _ (zevD_mem_tl _ _ _ _ h.2))⟩

lemma tripF4_S2 (t : ℕ) (tl : List (ℕ × Bool)) (y : ℕ) (c : Bool) (h1 : b2F4 β s t ≤ y)
    (h2 : y ≤ b2F4 β s t + 2 * (nLF4 β s + 1)) :
    (y, c) ∈ tripF4 β s t tl ∧ (y + gF4 β s, c) ∈ tripF4 β s t tl := by
  unfold tripF4
  rcases Nat.lt_or_ge y (b2F4 β s t + 2 * (nLF4 β s + 1)) with h | h
  · have h' := zevD_mem (gF4 β s) (b2F4 β s t) (nLF4 β s + 1) (zigD (eF4 β s) (b3F4 β s t) (nLF4 β s + 1) tl)
      y c h1 h
    exact ⟨zigD_mem_tl _ _ _ _ (List.mem_append_right _ h'.1), zigD_mem_tl _ _ _ _ (List.mem_append_right _ h'.2)⟩
  · obtain rfl : y = b2F4 β s t + 2 * (nLF4 β s + 1) := by omega
    have h' := c1L_mem (b2F4 β s t + 2 * (nLF4 β s + 1)) (gF4 β s) c
    exact ⟨zigD_mem_tl _ _ _ _ (List.mem_append_left _ h'.1), zigD_mem_tl _ _ _ _ (List.mem_append_left _ h'.2)⟩

lemma tripF4_length (t : ℕ) (tl : List (ℕ × Bool)) :
    (tripF4 β s t tl).length = (24 * (nLF4 β s + 1) + 12) + tl.length := by
  simp only [tripF4, List.length_append, c1L_length, zevD_length, zigD_length]; ring

lemma tripF4_scN (t : ℕ) (tl : List (ℕ × Bool)) :
    (12 * (nLF4 β s + 1) + 6) + scN tl ≤ scN (tripF4 β s t tl) := by
  have h4 := zigD_scN (eF4 β s) (b3F4 β s t) (nLF4 β s + 1) tl
  have h3 := zevD_scN (gF4 β s) (b2F4 β s t) (nLF4 β s + 1) (zigD (eF4 β s) (b3F4 β s t) (nLF4 β s + 1) tl)
  have h2 := scN_c1L (b2F4 β s t + 2 * (nLF4 β s + 1)) (gF4 β s)
    (zevD (gF4 β s) (b2F4 β s t) (nLF4 β s + 1) (zigD (eF4 β s) (b3F4 β s t) (nLF4 β s + 1) tl))
  have h1 := zigD_scN (eF4 β s) (b1F4 β s t) (nLF4 β s + 1) (c1L (b2F4 β s t + 2 * (nLF4 β s + 1)) (gF4 β s) ++
    zevD (gF4 β s) (b2F4 β s t) (nLF4 β s + 1) (zigD (eF4 β s) (b3F4 β s t) (nLF4 β s + 1) tl))
  unfold tripF4; omega

lemma f4mT1 {x : ℕ × Bool} (hx : x ∈ F4T1 β s) : x ∈ YF4 β s := zerD_mem_tl _ _ _ _ hx
lemma f4mTrip {x : ℕ × Bool} (ρ : ℕ) (hρ : ρ < β) (hx : ∀ tl, x ∈ tripF4 β s ρ tl) : x ∈ YF4 β s :=
  f4mT1 β s (mem_repD (tripF4 β s) (tripF4_tl β s) 0 _ ρ (fun tl => by rw [zero_add]; exact hx tl) β hρ)
lemma f4mT2 {x : ℕ × Bool} (hx : x ∈ F4T2 β s) : x ∈ YF4 β s :=
  f4mT1 β s (mem_repD_tl _ (tripF4_tl β s) 0 _ hx β)
lemma f4mT3 {x : ℕ × Bool} (hx : x ∈ F4T3 β s) : x ∈ YF4 β s := f4mT2 β s (zigD_mem_tl _ _ _ _ hx)
lemma f4mT4 {x : ℕ × Bool} (hx : x ∈ F4T4 β s) : x ∈ YF4 β s := f4mT3 β s (zerD_mem_tl _ _ _ _ hx)
lemma f4mRun (t : ℕ) (ht : t < aF4 β s) : (MF4 β s + t, false) ∈ YF4 β s :=
  f4mT4 β s (mem_blkD _ 0 _ t (by simp [runF4]) _ ht)
lemma f4mT5 {x : ℕ × Bool} (hx : x ∈ F4T5 β s) : x ∈ YF4 β s := f4mT4 β s (mem_blkD_tl _ _ _ hx _)
lemma f4mT6 {x : ℕ × Bool} (hx : x ∈ F4T6 β s) : x ∈ YF4 β s := f4mT5 β s (zevD_mem_tl _ _ _ _ hx)
lemma f4mT7 {x : ℕ × Bool} (hx : x ∈ F4T7 β s) : x ∈ YF4 β s :=
  f4mT6 β s (List.mem_append_right _ (zup_mem_tl _ _ _ _ hx))
lemma f4mFin {x : ℕ × Bool} (hx : x ∈ finF4 β s) : x ∈ YF4 β s := f4mT7 β s (mem_blk_tl _ _ _ _ hx)

lemma length_YF4 : (YF4 β s).length = 2 * mF4 β s := by
  simp only [YF4, F4T1, F4T2, F4T3, F4T4, F4T5, F4T6, F4T7, zerD_length, zigD_length,
    length_repD (tripF4 β s) _ (tripF4_length β s), zevD_length, zup_length,
    length_blkD (runF4 β s) 1 (fun t => by simp [runF4]), colC_length, List.length_append, c1U_length,
    finF4, List.length_cons, List.length_nil]
  have := f4_m β s; have := f4_a β s; have := f4_Lp β s; have hL3 := f4_L β s
  have hL : LF4 β s = LpF4 β s + aF4 β s := rfl
  have e1 : β * (24 * (nLF4 β s + 1) + 12) = 12 * XF4 β s := by
    rw [show 24 * (nLF4 β s + 1) + 12 = 12 * LF4 β s by omega]; simp only [XF4]; ring
  have : eF4 β s = 2 * XF4 β s + 2 * LF4 β s + LpF4 β s := rfl
  have : gF4 β s = 4 * XF4 β s + 5 * LF4 β s + 2 * LpF4 β s := rfl
  omega

lemma spokes_YF4 : 2 * mF4 β s ≤ 3 * scN (YF4 β s) + 1 := by
  have h1 := zerD_scN (eF4 β s) (y1F4 β s) (nLF4 β s + 1) (F4T1 β s)
  have h2 := scN_repD (tripF4 β s) _ (tripF4_scN β s) 0 (F4T2 β s) β
  have h2' := zigD_scN (eF4 β s) (LpF4 β s) (nLF4 β s + 1) (F4T3 β s)
  have h3 := zerD_scN (gF4 β s) 0 (nPF4 β s + 1) (F4T4 β s)
  have h4 := scN_blkD (runF4 β s) 0 (fun _ => Nat.zero_le _) 0 (F4T5 β s) (aF4 β s)
  have h5 := zevD_scN (gF4 β s) (y2aF4 β s) (nPF4 β s + 1) (F4T6 β s)
  have h6 := scN_c1U (sgF4 β s) (eF4 β s) (zup (eF4 β s) (eF4 β s) (nPF4 β s + 1) (F4T7 β s))
  have h7 := zup_scN (eF4 β s) (eF4 β s) (nPF4 β s + 1) (F4T7 β s)
  have h8 := colC_scN (PF4 β s) (MF4 β s) (uF4 β s) 0 (nAF4 β s + 1) (finF4 β s)
  have h9 : scN (finF4 β s) = 2 := by simp [finF4, scN]
  have := f4_m β s; have := f4_a β s; have := f4_Lp β s; have hL3 := f4_L β s
  have hL : LF4 β s = LpF4 β s + aF4 β s := rfl
  have e1 : β * (12 * (nLF4 β s + 1) + 6) = 6 * XF4 β s := by
    rw [show 12 * (nLF4 β s + 1) + 6 = 6 * LF4 β s by omega]; simp only [XF4]; ring
  have : eF4 β s = 2 * XF4 β s + 2 * LF4 β s + LpF4 β s := rfl
  have : gF4 β s = 4 * XF4 β s + 5 * LF4 β s + 2 * LpF4 β s := rfl
  simp only [YF4, F4T1, F4T2, F4T3, F4T4, F4T5, F4T6, F4T7, mul_zero] at *
  omega

lemma cover_YF4 : ∀ y < mF4 β s, ∀ c, (y, c) ∈ YF4 β s := by
  intro y hy c
  have := f4_m β s; have := f4_a β s; have := f4_Lp β s; have := f4_L β s
  have hL : LF4 β s = LpF4 β s + aF4 β s := rfl
  have hnL : nLF4 β s = nPF4 β s + nAF4 β s + 1 := rfl
  have : eF4 β s = 2 * XF4 β s + 2 * LF4 β s + LpF4 β s := rfl
  have : gF4 β s = 4 * XF4 β s + 5 * LF4 β s + 2 * LpF4 β s := rfl
  have : MF4 β s = 6 * XF4 β s + 6 * LF4 β s + 4 * LpF4 β s := rfl
  have : y1F4 β s = 4 * XF4 β s + 3 * LF4 β s + 2 * LpF4 β s := rfl
  have : y2aF4 β s = 2 * XF4 β s + LF4 β s + LpF4 β s := rfl
  have : sgF4 β s = 4 * XF4 β s + 3 * LF4 β s + 2 * LpF4 β s + 2 * (nLF4 β s + 1) := rfl
  have : PF4 β s = 4 * XF4 β s + 4 * LF4 β s + 3 * LpF4 β s := rfl
  have : uF4 β s = 2 * XF4 β s + LF4 β s + 2 * LpF4 β s := rfl
  have hX : XF4 β s = β * LF4 β s := rfl
  -- [0, Λ′): the truncated band T2 (lower cells)
  rcases Nat.lt_or_ge y (LpF4 β s) with i1 | i1
  · exact f4mT3 β s (zerD_mem _ 0 _ _ y c (by omega) (by omega)).1
  -- [Λ′, Λ′ + Λ): the band T1 at the bottom (lower cells)
  rcases Nat.lt_or_ge y (LpF4 β s + LF4 β s) with i2 | i2
  · exact f4mT2 β s (zigD_mem _ _ _ _ y c (by omega) (by omega)).1
  -- the triples: T2 / T1 lower cells
  rcases Nat.lt_or_ge y (LpF4 β s + LF4 β s + 2 * XF4 β s) with i3 | i3
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplit (y - (LpF4 β s + LF4 β s)) (LF4 β s) β (by omega) (by omega)
    rcases Nat.lt_or_ge w (LF4 β s) with j | j
    · exact f4mTrip β s ρ hρ (fun tl => (tripF4_S2 β s ρ tl y c (by simp only [b2F4]; omega)
        (by simp only [b2F4]; omega)).1)
    · exact f4mTrip β s ρ hρ (fun tl => (tripF4_S1 β s ρ tl y c (by simp only [b1F4]; omega)
        (by simp only [b1F4]; omega)).1)
  -- band 2a, lower cells
  rcases Nat.lt_or_ge y (y2aF4 β s + 2 * (nPF4 β s + 1)) with i4 | i4
  · exact f4mT5 β s (zevD_mem _ _ _ _ y c (by omega) i4).1
  -- the R-crossing columns, u side
  rcases Nat.lt_or_ge y (uF4 β s + 2 * (nAF4 β s + 1)) with i5 | i5
  · obtain ⟨x, rfl⟩ : ∃ x, y = uF4 β s + 0 + x := ⟨y - uF4 β s, by omega⟩
    exact f4mT7 β s (colC_mem _ _ _ 0 _ _ x (by omega) c).2.1
  rcases Nat.lt_or_ge y (uF4 β s + 2 * (nAF4 β s + 1) + 1) with i6 | i6
  · obtain rfl : y = uF4 β s + 2 * (nAF4 β s + 1) := by omega
    exact f4mFin β s (by cases c <;> simp [finF4])
  -- band 2b, lower cells
  rcases Nat.lt_or_ge y (eF4 β s + 2 * (nPF4 β s + 1)) with i7 | i7
  · exact f4mT6 β s (List.mem_append_right _ (zup_mem _ _ _ _ y c (by omega) i7).1)
  -- the bottom T1, upper cells
  rcases Nat.lt_or_ge y (eF4 β s + LpF4 β s + LF4 β s) with i8 | i8
  · have h := (zigD_mem (eF4 β s) (LpF4 β s) (nLF4 β s + 1) (F4T3 β s) (y - eF4 β s) c (by omega)
      (by omega)).2
    rw [show y - eF4 β s + eF4 β s = y by omega] at h
    exact f4mT2 β s h
  -- the triples: T3 lower / T1 upper cells
  rcases Nat.lt_or_ge y (y1F4 β s) with i9 | i9
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplit (y - (eF4 β s + LpF4 β s + LF4 β s)) (LF4 β s) β (by omega)
      (by omega)
    rcases Nat.lt_or_ge w (LF4 β s) with j | j
    · exact f4mTrip β s ρ hρ (fun tl => (tripF4_S3 β s ρ tl y c (by simp only [b3F4]; omega)
        (by simp only [b3F4]; omega)).1)
    · exact f4mTrip β s ρ hρ (fun tl => by
        have h := (tripF4_S1 β s ρ tl (y - eF4 β s) c (by simp only [b1F4]; omega)
          (by simp only [b1F4]; omega)).2
        rwa [show y - eF4 β s + eF4 β s = y by omega] at h)
  -- S1, lower cells
  rcases Nat.lt_or_ge y (y1F4 β s + 2 * (nLF4 β s + 1)) with i10 | i10
  · exact (zerD_mem _ _ _ _ y c (by omega) i10).1
  -- the single column
  rcases Nat.lt_or_ge y (sgF4 β s + 1) with i11 | i11
  · obtain rfl : y = sgF4 β s := by omega
    exact f4mT6 β s (List.mem_append_left _ (c1U_mem _ _ c).1)
  -- band 2b, upper cells
  rcases Nat.lt_or_ge y (PF4 β s) with i12 | i12
  · have h := (zup_mem (eF4 β s) (eF4 β s) (nPF4 β s + 1) (F4T7 β s) (y - eF4 β s) c (by omega)
      (by omega)).2
    rw [show y - eF4 β s + eF4 β s = y by omega] at h
    exact f4mT6 β s (List.mem_append_right _ h)
  -- the R-crossing columns, P side
  rcases Nat.lt_or_ge y (PF4 β s + 2 * (nAF4 β s + 1)) with i13 | i13
  · obtain ⟨x, rfl⟩ : ∃ x, y = PF4 β s + 0 + x := ⟨y - PF4 β s, by omega⟩
    exact f4mT7 β s (colC_mem _ _ _ 0 _ _ x (by omega) c).1
  rcases Nat.lt_or_ge y (PF4 β s + 2 * (nAF4 β s + 1) + 1) with i14 | i14
  · obtain rfl : y = PF4 β s + 2 * (nAF4 β s + 1) := by omega
    exact f4mFin β s (by cases c <;> simp [finF4])
  -- [g, g + Λ′): the truncated band T2 (upper cells)
  rcases Nat.lt_or_ge y (gF4 β s + LpF4 β s) with i15 | i15
  · have h := (zerD_mem (gF4 β s) 0 (nPF4 β s + 1) (F4T4 β s) (y - gF4 β s) c (by omega) (by omega)).2
    rw [show y - gF4 β s + gF4 β s = y by omega] at h
    exact f4mT3 β s h
  -- the triples: T3 upper / T2 upper cells
  rcases Nat.lt_or_ge y (gF4 β s + LpF4 β s + 2 * XF4 β s) with i16 | i16
  · obtain ⟨ρ, w, hρ, hw, hyw⟩ := dsplit (y - (gF4 β s + LpF4 β s)) (LF4 β s) β (by omega) (by omega)
    rcases Nat.lt_or_ge w (LF4 β s) with j | j
    · exact f4mTrip β s ρ hρ (fun tl => by
        have h := (tripF4_S3 β s ρ tl (y - eF4 β s) c (by simp only [b3F4]; omega)
          (by simp only [b3F4]; omega)).2
        rwa [show y - eF4 β s + eF4 β s = y by omega] at h)
    · exact f4mTrip β s ρ hρ (fun tl => by
        have h := (tripF4_S2 β s ρ tl (y - gF4 β s) c (by simp only [b2F4]; omega)
          (by simp only [b2F4]; omega)).2
        rwa [show y - gF4 β s + gF4 β s = y by omega] at h)
  -- S1, upper cells
  rcases Nat.lt_or_ge y (y1F4 β s + eF4 β s + 2 * (nLF4 β s + 1)) with i17 | i17
  · have h := (zerD_mem (eF4 β s) (y1F4 β s) (nLF4 β s + 1) (F4T1 β s) (y - eF4 β s) c (by omega)
      (by omega)).2
    rwa [show y - eF4 β s + eF4 β s = y by omega] at h
  -- the single column, upper cell
  rcases Nat.lt_or_ge y (sgF4 β s + eF4 β s + 1) with i18 | i18
  · obtain rfl : y = sgF4 β s + eF4 β s := by omega
    exact f4mT6 β s (List.mem_append_left _ (c1U_mem _ _ c).2)
  -- band 2a, upper cells
  rcases Nat.lt_or_ge y (MF4 β s) with i19 | i19
  · have h := (zevD_mem (gF4 β s) (y2aF4 β s) (nPF4 β s + 1) (F4T6 β s) (y - gF4 β s) c (by omega)
      (by omega)).2
    rw [show y - gF4 β s + gF4 β s = y by omega] at h
    exact f4mT5 β s h
  -- R = [M, m)
  cases c
  · obtain ⟨t, rfl⟩ : ∃ t, y = MF4 β s + t := ⟨y - MF4 β s, by omega⟩
    exact f4mRun β s t (by omega)
  rcases Nat.lt_or_ge y (MF4 β s + 2 * (nAF4 β s + 1)) with i20 | i20
  · obtain ⟨x, rfl⟩ : ∃ x, y = MF4 β s + 0 + x := ⟨y - MF4 β s, by omega⟩
    exact f4mT7 β s (colC_mem _ _ _ 0 _ _ x (by omega) true).2.2
  obtain rfl : y = MF4 β s + 2 * (nAF4 β s + 1) := by omega
  exact f4mFin β s (by simp [finF4])

set_option hygiene false in
local macro "zF4" : tactic => `(tactic| ((simp only [bF4, aF4, nAF4, LpF4, nPF4, LF4, nLF4, XF4, eF4, gF4, MF4,
    y1F4, b1F4, b2F4, b3F4, y2aF4, sgF4, PF4, uF4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero, Nat.cast_pow]) <;>
  first | ring1 | linear_combination h0 | linear_combination -h0))

set_option hygiene false in
local macro "sF4" : tactic => `(tactic| (try beta_reduce) <;> first
  | exact eOI _
  | exact eIO _
  | (apply eOO; zF4)
  | (apply eOOn; zF4)
  | (apply sIp hDe; zF4)
  | (apply sIm hDe; zF4)
  | (apply sIp hDg; zF4)
  | (apply sIm hDg; zF4))

open Classical in
/-- **Theorem 9.13 (F), b = 6β + 10, in Lean**: for b = 6β + 10, a = (2s + 1)b − 3, m = a² + b² and k = e,
e = (2β + 2)Λ + Λ′ (so bk ≡ −a (mod m)), GP(m, k) has Fair Traversal (the #339 conclusion). -/
theorem ft_unifF4 {m : ℕ} [NeZero m] (hm : m = mF4 β s) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m (eF4 β s : ℤ)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m (eF4 β s : ℤ)).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have hm0 : ((mF4 β s : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  have h0 := hm0
  simp only [mF4, bF4, aF4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] at h0
  have heg : ((eF4 β s : ℕ) : ZMod m) + ((gF4 β s : ℕ) : ZMod m) = 0 := by
    rw [← Nat.cast_add, ← f4_m]; exact hm0
  have hDe : ((eF4 β s : ℕ) : ZMod m) = (((eF4 β s : ℤ) : ℤ) : ZMod m) ∨
      ((eF4 β s : ℕ) : ZMod m) = -(((eF4 β s : ℤ) : ℤ) : ZMod m) := Or.inl (by push_cast; ring)
  have hDg : ((gF4 β s : ℕ) : ZMod m) = (((eF4 β s : ℤ) : ℤ) : ZMod m) ∨
      ((gF4 β s : ℕ) : ZMod m) = -(((eF4 β s : ℤ) : ℤ) : ZMod m) :=
    Or.inr (by push_cast; linear_combination heg)
  have hkk : (((eF4 β s : ℤ) : ℤ) : ZMod m) * (((eF4 β s : ℤ) : ℤ) : ZMod m) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) (f4_kk β s)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, hm0, mul_zero] at h
    push_cast; linear_combination h
  have hm3 : 3 ≤ m := by
    have : 3 ≤ bF4 β ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ bF4 β by simp only [bF4]; omega) 2)
    rw [hm, mF4]; exact le_trans this (Nat.le_add_left _ _)
  refine ft_of_ylist (k := (eF4 β s : ℤ)) hm3 hkk 1 1 (by ring) (YF4 β s) (by rw [hm]; exact length_YF4 β s)
    (by rw [hm]; exact cover_YF4 β s) ?_ (by rw [hm]; exact spokes_YF4 β s)
  have hc : ∀ t tl, List.IsChain (fun a b => stepB m (eF4 β s : ℤ) (emb 1 a) (emb 1 b) = true)
      ((b3F4 β s t, false) :: tl) →
      List.IsChain (fun a b => stepB m (eF4 β s : ℤ) (emb 1 a) (emb 1 b) = true) (tripF4 β s t tl) := by
    intro t tl h
    unfold tripF4
    refine zigD_chain _ _ _ _ hDe ?_
    refine jn (c1L_head _ _ _) (by sF4) (c1L_chain _ _ _ hDg ?_)
    refine jn (zevD_head _ _ _ _) (by sF4) (zevD_chain _ _ _ _ hDg ?_)
    exact jn (zigD_head' _ _ _ _) (by sF4) (zigD_chain _ _ _ _ hDe h)
  have hl : ∀ t, stepB m (eF4 β s : ℤ) (emb 1 (b3F4 β s (t + 1), false))
      (emb 1 (b1F4 β s t + 2 * (nLF4 β s + 1) + eF4 β s, false)) = true := fun t => by sF4
  have hT2 : List.IsChain (fun a b => stepB m (eF4 β s : ℤ) (emb 1 a) (emb 1 b) = true) (F4T2 β s) := by
    unfold F4T2
    refine zigD_chain _ _ _ _ hDe ?_
    unfold F4T3
    refine jn (zerD_head _ _ _ _) (by sF4) (zerD_chain _ _ _ _ hDg ?_)
    unfold F4T4
    rw [show aF4 β s = (2 * nAF4 β s + 2) + 1 by rw [f4_a]]
    refine jn (blkD_head (runF4 β s) (fun t => (MF4 β s + t, false)) (fun t => ⟨_, rfl⟩) 0 _ _) (by sF4) ?_
    refine chain_blkD _ (runF4 β s) (fun t => (MF4 β s + t, false)) (fun t => ⟨_, rfl⟩) (fun t => ?_) 0 _ ?_ _
    · simp only [runF4, List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      sF4
    simp only [runF4, List.cons_append, List.nil_append]
    unfold F4T5
    refine jn (zevD_head _ _ _ _) (by sF4) (zevD_chain _ _ _ _ hDg ?_)
    unfold F4T6
    refine jn (c1U_head _ _ _) (by sF4) (c1U_chain _ _ _ hDe ?_)
    refine jn (zup_head _ _ _ _) (by sF4) (zup_chain _ _ _ _ hDe ?_)
    unfold F4T7
    refine jn (colC_head _ _ _ _ _ _) (by sF4) (colC_chain _ _ _ _ _ _ _ hDe (by zF4) (by zF4) ?_)
    simp only [finF4, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> sF4
  unfold YF4
  refine zerD_chain _ _ _ _ hDe ?_
  unfold F4T1
  rcases Nat.eq_zero_or_pos β with hβ | hβ
  · subst hβ
    exact jn (zigD_head' _ _ _ _) (by sF4) hT2
  · obtain ⟨β', rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by omega⟩
    refine jn (repD_head (tripF4 (β' + 1) s)
      (fun t => (b1F4 (β' + 1) s t + 2 * (nLF4 (β' + 1) s + 1) + eF4 (β' + 1) s, false))
      (fun t tl => zigD_head' _ _ _ _) 0 β' _) (by sF4) ?_
    refine repD_chain (tripF4 (β' + 1) s)
      (fun a b => stepB m (eF4 (β' + 1) s : ℤ) (emb 1 a) (emb 1 b) = true)
      (fun t => (b1F4 (β' + 1) s t + 2 * (nLF4 (β' + 1) s + 1) + eF4 (β' + 1) s, false))
      (fun t => (b3F4 (β' + 1) s t, false)) (fun t tl => zigD_head' _ _ _ _) hc hl 0 _ ?_ β'
    exact jn (zigD_head' _ _ _ _) (by sF4) hT2

end F4

/-! ## The class (F) for every admissible (a, b) and every k with bk ≡ −a (mod m) -/

lemma three_unitF (m a b : ℕ) (hb3 : b % 3 ≠ 0) (hm : m = a ^ 2 + b ^ 2) : IsUnit ((3 : ℕ) : ZMod m) := by
  rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h3
  have e : (a ^ 2 + b ^ 2) % 3 = ((a % 3) ^ 2 + (b % 3) ^ 2) % 3 := by simp [Nat.add_mod, Nat.pow_mod]
  have key : ((a % 3) ^ 2 + (b % 3) ^ 2) % 3 = 0 := by rw [← e, ← hm]; omega
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h1 | h1 | h1 <;>
    rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with h2 | h2 <;> simp [h1, h2] at key

open Classical in
/-- **Theorem 9.13 (F) in Lean**: for every even b ≥ 8 with 3 ∤ b, every a ≡ b − 3 (mod 2b), m = a² + b² and every
k with bk ≡ −a (mod m), GP(m, k) has Fair Traversal (via `ft_unifF2` for b ≡ 2, `ft_unifF4` for b ≡ 4 (mod 6)). -/
theorem ft_unifF_core {m : ℕ} [NeZero m] (a b : ℕ) (k : ℤ) (hb : 8 ≤ b) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (ha : a % (2 * b) = b - 3) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (u v : Fin r → ZMod m × Bool) (P : ∀ i, (gp m k).Walk (u i) (v i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m k).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have hu := three_unitF m a b hb3 hm
  have hdm := Nat.div_add_mod a (2 * b)
  generalize a / (2 * b) = s at hdm
  rw [ha] at hdm
  have hk' : (((b : ℤ) * k + (a : ℤ) : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  push_cast at hk'
  rcases (by omega : b % 6 = 2 ∨ b % 6 = 4) with h6 | h6
  · obtain ⟨β, rfl⟩ : ∃ β, b = 6 * β + 8 := ⟨(b - 8) / 6, by omega⟩
    obtain rfl : a = aF2 β s := by
      simp only [aF2, bF2]; rw [← hdm, show 6 * β + 8 - 3 = 6 * β + 5 by omega]; ring
    have hm' : m = mF2 β s := hm
    have h0 : ((mF2 β s : ℕ) : ZMod m) = 0 := by rw [← hm']; exact ZMod.natCast_self m
    have hbe := congrArg (fun x : ℕ => (x : ZMod m)) (f2_be β s)
    simp only [bF2, aF2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hbe hk'
    have h3 : ((3 : ℕ) : ZMod m) * ((k : ZMod m) + (eF2 β s : ZMod m)) = 0 := by
      push_cast
      linear_combination (2 * (s : ZMod m) + 1 - (eF2 β s : ZMod m)) * hk' +
        (2 * (s : ZMod m) + 1 + (k : ZMod m)) * hbe +
        (2 * (β : ZMod m) + 3) * (2 * (s : ZMod m) + 1 + (k : ZMod m)) * h0
    have hx := (IsUnit.mul_right_eq_zero hu).1 h3
    have hkm : ((k : ℤ) : ZMod m) = ((-(eF2 β s : ℤ) : ℤ) : ZMod m) := by
      push_cast; linear_combination hx
    rw [gp_castF m k _ hkm]
    exact ft_unifF2 β s hm'
  · obtain ⟨β, rfl⟩ : ∃ β, b = 6 * β + 10 := ⟨(b - 10) / 6, by omega⟩
    obtain rfl : a = aF4 β s := by
      simp only [aF4, bF4]; rw [← hdm, show 6 * β + 10 - 3 = 6 * β + 7 by omega]; ring
    have hm' : m = mF4 β s := hm
    have h0 : ((mF4 β s : ℕ) : ZMod m) = 0 := by rw [← hm']; exact ZMod.natCast_self m
    have hbe := congrArg (fun x : ℕ => (x : ZMod m)) (f4_be β s)
    simp only [bF4, aF4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hbe hk'
    have h3 : ((3 : ℕ) : ZMod m) * ((k : ZMod m) - (eF4 β s : ZMod m)) = 0 := by
      push_cast
      linear_combination (2 * (s : ZMod m) + 1 + (eF4 β s : ZMod m)) * hk' -
        (2 * (s : ZMod m) + 1 + (k : ZMod m)) * hbe -
        (2 * (β : ZMod m) + 3) * (2 * (s : ZMod m) + 1 + (k : ZMod m)) * h0
    have hx := (IsUnit.mul_right_eq_zero hu).1 h3
    have hkm : ((k : ℤ) : ZMod m) = (((eF4 β s : ℤ) : ℤ) : ZMod m) := by
      push_cast; linear_combination hx
    rw [gp_castF m k _ hkm]
    exact ft_unifF4 β s hm'

end FTGPU

#print axioms FTGPU.ft_unifF2
#print axioms FTGPU.ft_unifF4
#print axioms FTGPU.ft_unifF_core
