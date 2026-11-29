/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system: the open-case parts of that
repository's `Check.lean` (Propositions 9.4 and 9.6 as families; Theorems 9.9, 9.11, 9.12, 9.13, 9.14), copied
verbatim. Port: `gpGraph` and `gpGraph_eq` are those of `FairTraversal.Defs` / `FairTraversal.Main` (the same
definition and statement as `Check.lean`'s), and `FairFamily` is copied from `Check.lean`.
-/
module

public import FairTraversal.FTAbelian
public import FairTraversal.GDProduct
public import FairTraversal.FTProduct
public import FairTraversal.GDAbelian
public import FairTraversal.FTDihedral
public import FairTraversal.FTPower
public import FairTraversal.FTGP
public import FairTraversal.FTGPNeg
public import FairTraversal.FTGP102
public import FairTraversal.FTGPCert
public import FairTraversal.FTGPFam
public import FairTraversal.FTGPB4c1
public import FairTraversal.FTGPB4c3
public import FairTraversal.FTGPB4c5
public import FairTraversal.FTGPB4c7
public import FairTraversal.FTGPB6c1
public import FairTraversal.FTGPB6c5
public import FairTraversal.FTGPB6c7
public import FairTraversal.FTGPB6c11
public import FairTraversal.FTGPB8c1
public import FairTraversal.FTGPB8c3
public import FairTraversal.FTGPB8c5
public import FairTraversal.FTGPB8c7
public import FairTraversal.FTGPB8c9
public import FairTraversal.FTGPB8c11
public import FairTraversal.FTGPB8c13
public import FairTraversal.FTGPB8c15
public import FairTraversal.FTGPB10c1
public import FairTraversal.FTGPB10c3
public import FairTraversal.FTGPB10c7
public import FairTraversal.FTGPB10c9
public import FairTraversal.FTGPB10c11
public import FairTraversal.FTGPB10c13
public import FairTraversal.FTGPB10c17
public import FairTraversal.FTGPB10c19
public import FairTraversal.FTGPB12c1
public import FairTraversal.FTGPB12c5
public import FairTraversal.FTGPB12c7
public import FairTraversal.FTGPB12c11
public import FairTraversal.FTGPB12c13
public import FairTraversal.FTGPB12c17
public import FairTraversal.FTGPB12c19
public import FairTraversal.FTGPB12c23
public import FairTraversal.FTGPB14c1
public import FairTraversal.FTGPB14c3
public import FairTraversal.FTGPB14c5
public import FairTraversal.FTGPB14c9
public import FairTraversal.FTGPB14c11
public import FairTraversal.FTGPB14c13
public import FairTraversal.FTGPB14c15
public import FairTraversal.FTGPB14c17
public import FairTraversal.FTGPB14c19
public import FairTraversal.FTGPB14c23
public import FairTraversal.FTGPB14c25
public import FairTraversal.FTGPB14c27
public import FairTraversal.FTGPB16c1
public import FairTraversal.FTGPB16c3
public import FairTraversal.FTGPB16c5
public import FairTraversal.FTGPB16c7
public import FairTraversal.FTGPB16c9
public import FairTraversal.FTGPB16c11
public import FairTraversal.FTGPB16c13
public import FairTraversal.FTGPB16c15
public import FairTraversal.FTGPB16c17
public import FairTraversal.FTGPB16c19
public import FairTraversal.FTGPB16c21
public import FairTraversal.FTGPB16c23
public import FairTraversal.FTGPB16c25
public import FairTraversal.FTGPB16c27
public import FairTraversal.FTGPB16c29
public import FairTraversal.FTGPB16c31
public import FairTraversal.FTGPUnifA
public import FairTraversal.FTGPUnifB
public import FairTraversal.FTGPUnifC
public import FairTraversal.FTGPUnifD
public import FairTraversal.FTGPB18c1
public import FairTraversal.FTGPB18c5
public import FairTraversal.FTGPB18c7
public import FairTraversal.FTGPB18c11
public import FairTraversal.FTGPB18c13
public import FairTraversal.FTGPB18c17
public import FairTraversal.FTGPB18c19
public import FairTraversal.FTGPB18c23
public import FairTraversal.FTGPB18c25
public import FairTraversal.FTGPB18c29
public import FairTraversal.FTGPB18c31
public import FairTraversal.FTGPB18c35
public import FairTraversal.FTGPUnifE
public import FairTraversal.FTGPUnifF
public import FairTraversal.FTGPUnifT
public import FairTraversal.FTGPUnifJ8
public import FairTraversal.FTGPUnifJ10
public import FairTraversal.FTGPUnifJ14
public import FairTraversal.FTGPUnifJ16
public import FairTraversal.FTGPUnifK8
public import FairTraversal.FTGPUnifK10
public import FairTraversal.FTGPUnifK14
public import FairTraversal.FTGPUnifK16
public import FairTraversal.Main

/-!
# The open case k² ≡ −1 (mod m), m odd: families of generalized Petersen graphs with Fair Traversal

Copied from `Check.lean` of the source repository (v1.18.0). `FairFamily G` is #339's conclusion for `G`
(`FairTraversal.hasFairTraversal_iff`). The theorems are stated for `gpGraph m k` (GP(m, k) from scratch) and proved
from the generated and hand-written modules `FTGPB*`, `FTGPUnif*`.
-/

@[expose] public section

namespace FTCheck

open SimpleGraph
open FairTraversal (gpGraph gpGraph_eq)

/-- The conclusion of the Left to Solve statement (#339), verbatim, for a fixed graph `G`. -/
def FairFamily {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
    ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- **Proposition 9.4, Lean-checked for every k** (new in v1.10.0): GP(k² + 1, k), k even ≥ 4 (open case k² ≡ −1,
m odd; `FTGPF.ft_b1`). -/
theorem prop9_4 (m : ℕ) [NeZero m] (k : ℕ) (hk : 4 ≤ k) (he : Even k) (hm : m = k ^ 2 + 1) :
    FairFamily (gpGraph m k) := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 4 := ⟨r - 2, by omega⟩
  rw [gpGraph_eq, show (((2 * n + 4 : ℕ)) : ℤ) = 2 * (n : ℤ) + 4 by push_cast; ring]
  exact FTGPF.ft_b1 n (by rw [hm]; ring)

/-- **Proposition 9.6, Lean-checked for every a** (new in v1.10.0): GP(a² + 4, a·((a − 1)/2) + 2), a odd ≥ 5; here
k = a(a − 1)/2 + 2 ≡ −a/2 (mod m) (`FTGPF.ft_b2_A`, `FTGPF.ft_b2_B`). -/
theorem prop9_6 (m : ℕ) [NeZero m] (a : ℕ) (ha : 5 ≤ a) (hodd : Odd a) (hm : m = a ^ 2 + 4) :
    FairFamily (gpGraph m ((a * ((a - 1) / 2) + 2 : ℕ) : ℤ)) := by
  obtain ⟨r, hr⟩ := hodd
  rw [gpGraph_eq]
  rcases Nat.even_or_odd r with ⟨u, hu⟩ | ⟨u, hu⟩
  · -- a = 4u + 1, u ≥ 1: a = 4s + 5
    obtain ⟨s, rfl⟩ : ∃ s, a = 4 * s + 5 := ⟨u - 1, by omega⟩
    rw [show ((((4 * s + 5) * ((4 * s + 5 - 1) / 2) + 2 : ℕ)) : ℤ) = (4 * (s : ℤ) + 5) * (2 * (s : ℤ) + 2) + 2 by
      rw [show (4 * s + 5 - 1) / 2 = 2 * s + 2 by omega]; push_cast; ring]
    exact FTGPF.ft_b2_B s hm
  · -- a = 4u + 3, u ≥ 1: a = 4s + 7
    obtain ⟨s, rfl⟩ : ∃ s, a = 4 * s + 7 := ⟨u - 1, by omega⟩
    rw [show ((((4 * s + 7) * ((4 * s + 7 - 1) / 2) + 2 : ℕ)) : ℤ) = (4 * (s : ℤ) + 7) * (2 * (s : ℤ) + 3) + 2 by
      rw [show (4 * s + 7 - 1) / 2 = 2 * s + 3 by omega]; push_cast; ring]
    exact FTGPF.ft_b2_A s hm

/-- k = a(a − 1)/2 + 2 is −a/2 modulo m = a² + 4 (a odd): 2k + a = m. -/
example (a : ℕ) (hodd : Odd a) : 2 * (a * ((a - 1) / 2) + 2) + a = a ^ 2 + 4 := by
  obtain ⟨r, rfl⟩ := hodd
  rw [show (2 * r + 1 - 1) / 2 = r by omega]; ring

/-- non-vacuity: the smallest members, GP(17, 4) (Prop. 9.4) and GP(29, 12) (Prop. 9.6, a = 5). -/
example : FairFamily (gpGraph 17 4) := by simpa using prop9_4 17 4 le_rfl ⟨2, rfl⟩ rfl
example : FairFamily (gpGraph 29 12) := by simpa using prop9_6 29 5 le_rfl ⟨2, rfl⟩ rfl


/-- `gp m k` depends on k only through its residue modulo m. -/
lemma gp_cast (m : ℕ) (k k' : ℤ) (h : ((k : ℤ) : ZMod m) = ((k' : ℤ) : ZMod m)) : FTGP.gp m k = FTGP.gp m k' := by
  unfold FTGP.gp
  congr 1
  funext u v
  simp only [FTGP.gpRel, h]

/-- **Proposition 9.6 for every k ≡ −a/2 (mod m)** (new in v1.11.0; review round 16, G3). -/
theorem prop9_6' (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (ha : 5 ≤ a) (hodd : Odd a) (hm : m = a ^ 2 + 4)
    (hk : (m : ℤ) ∣ 2 * k + a) : FairFamily (gpGraph m k) := by
  obtain ⟨r, rfl⟩ := hodd
  have h0 : (((2 * r + 1) ^ 2 + 4 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
  have hk' : ((2 * k + ((2 * r + 1 : ℕ) : ℤ) : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have hkm : ((k : ℤ) : ZMod m) = (((((2 * r + 1) * ((2 * r + 1 - 1) / 2) + 2 : ℕ)) : ℤ) : ZMod m) := by
    rw [show (2 * r + 1 - 1) / 2 = r by omega]
    push_cast at hk' h0 ⊢
    linear_combination (2 * (r : ZMod m) ^ 2 + 2 * r + 3) * hk' + (-(k : ZMod m) - (r + 1)) * h0
  have h96 := prop9_6 m (2 * r + 1) ha ⟨r, rfl⟩ hm
  rw [gpGraph_eq] at h96 ⊢
  rw [gp_cast m k _ hkm]; exact h96

/-- non-vacuity for the a ≡ 3 (mod 4) branch: GP(53, 23) (a = 7). -/
example : FairFamily (gpGraph 53 23) := by simpa using prop9_6 53 7 (by norm_num) ⟨3, rfl⟩ rfl

/-! ### Theorem 9.9 in Lean: b = 4, 6, 8, 10 (new in v1.11.0)

For m = a² + b² with a odd and gcd(a, b) = 1 and k with b·k ≡ −a (mod m) (so k² ≡ −1), Fair Traversal for GP(m, k),
for every such a. Each residue class of a modulo 2b is one generated module `FTGPB{b}c{c}.lean` (`FTGPF.ft_b{b}c{c}`);
a = 1 is Proposition 9.4 (k ≡ b). With Proposition 9.6 (b = 2, `prop9_6'`) this is Theorem 9.9 of NOTE.md §9.4 for
the even member b ≤ 10, except b = 2 with a = 1, 3 (GP(5, 2), GP(13, 5): certificates) and the other cases a = b ± 1
and a = 1 of Theorem 9.9 that are outside b ≤ 10 (Proposition 9.5 is paper only; Proposition 9.4 is `prop9_4`). -/

/-- **b = 4 in Lean** (new in v1.11.0): for every odd a, m = a² + 16 and every k with
4k ≡ −a (mod m), GP(m, k) has Fair Traversal (classes of a mod 8: `FTGPF.ft_b4c*`). -/
theorem family_b4_core (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1)  (hm : m = a ^ 2 + 16)
    (hk : (m : ℤ) ∣ 4 * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((4 * k + a : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  by_cases h1 : a = 1
  · -- a = 1: m = 4² + 1 and k ≡ 4 (mod m): Proposition 9.4 with k = 4
    subst h1
    have h0 : (((1 : ℕ) ^ 2 + 16 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = (((4 : ℕ) : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (-4 : ZMod m) * hk' + (k : ZMod m) * h0
    have h94 := prop9_4 m 4 (by norm_num) (by decide) (by rw [hm]; norm_num)
    rw [gpGraph_eq] at h94
    rw [gp_cast m k _ hkm]; exact h94
  rcases (by omega : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7) with hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ : ∃ s, a = 9 + 8 * s := ⟨(a - 9) / 8, by omega⟩
    have h0 : (((9 + 8 * s) ^ 2 + 16 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((16*s^2+34*s+22 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (48*(s : ZMod m)^2 + 108*(s : ZMod m) + 73) * hk' + (-3 * (k : ZMod m) + (-6*(s : ZMod m) - 7)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b4c1 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 3 + 8 * s := ⟨(a - 3) / 8, by omega⟩
    have h0 : (((3 + 8 * s) ^ 2 + 16 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((48*s^2+34*s+18 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (48*(s : ZMod m)^2 + 36*(s : ZMod m) + 19) * hk' + (-3 * (k : ZMod m) + (-6*(s : ZMod m) - 3)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b4c3 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 5 + 8 * s := ⟨(a - 5) / 8, by omega⟩
    have h0 : (((5 + 8 * s) ^ 2 + 16 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((16*s^2+18*s+9 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (48*(s : ZMod m)^2 + 60*(s : ZMod m) + 31) * hk' + (-3 * (k : ZMod m) + (-6*(s : ZMod m) - 4)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b4c5 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 7 + 8 * s := ⟨(a - 7) / 8, by omega⟩
    have h0 : (((7 + 8 * s) ^ 2 + 16 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((48*s^2+82*s+47 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (48*(s : ZMod m)^2 + 84*(s : ZMod m) + 49) * hk' + (-3 * (k : ZMod m) + (-6*(s : ZMod m) - 6)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b4c7 s (by rw [hm]; ring)

/-- **b = 6 in Lean** (new in v1.11.0): for every odd a with 3 ∤ a, m = a² + 36 and every k with
6k ≡ −a (mod m), GP(m, k) has Fair Traversal (classes of a mod 12: `FTGPF.ft_b6c*`). -/
theorem family_b6_core (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 36)
    (hk : (m : ℤ) ∣ 6 * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((6 * k + a : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  by_cases h1 : a = 1
  · -- a = 1: m = 6² + 1 and k ≡ 6 (mod m): Proposition 9.4 with k = 6
    subst h1
    have h0 : (((1 : ℕ) ^ 2 + 36 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = (((6 : ℕ) : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (-6 : ZMod m) * hk' + (k : ZMod m) * h0
    have h94 := prop9_4 m 6 (by norm_num) (by decide) (by rw [hm]; norm_num)
    rw [gpGraph_eq] at h94
    rw [gp_cast m k _ hkm]; exact h94
  rcases (by omega : a % 12 = 1 ∨ a % 12 = 5 ∨ a % 12 = 7 ∨ a % 12 = 11) with hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ : ∃ s, a = 13 + 12 * s := ⟨(a - 13) / 12, by omega⟩
    have h0 : (((13 + 12 * s) ^ 2 + 36 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((24*s^2+50*s+32 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (120*(s : ZMod m)^2 + 260*(s : ZMod m) + 171) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 11)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b6c1 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 5 + 12 * s := ⟨(a - 5) / 12, by omega⟩
    have h0 : (((5 + 12 * s) ^ 2 + 36 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((120*s^2+98*s+50 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (120*(s : ZMod m)^2 + 100*(s : ZMod m) + 51) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 5)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b6c5 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 7 + 12 * s := ⟨(a - 7) / 12, by omega⟩
    have h0 : (((7 + 12 * s) ^ 2 + 36 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((24*s^2+26*s+13 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (120*(s : ZMod m)^2 + 140*(s : ZMod m) + 71) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 6)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b6c7 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 11 + 12 * s := ⟨(a - 11) / 12, by omega⟩
    have h0 : (((11 + 12 * s) ^ 2 + 36 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((120*s^2+218*s+129 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (120*(s : ZMod m)^2 + 220*(s : ZMod m) + 131) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 10)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b6c11 s (by rw [hm]; ring)

/-- **b = 8 in Lean** (new in v1.11.0): for every odd a, m = a² + 64 and every k with
8k ≡ −a (mod m), GP(m, k) has Fair Traversal (classes of a mod 16: `FTGPF.ft_b8c*`). -/
theorem family_b8_core (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1)  (hm : m = a ^ 2 + 64)
    (hk : (m : ℤ) ∣ 8 * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((8 * k + a : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  by_cases h1 : a = 1
  · -- a = 1: m = 8² + 1 and k ≡ 8 (mod m): Proposition 9.4 with k = 8
    subst h1
    have h0 : (((1 : ℕ) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = (((8 : ℕ) : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (-8 : ZMod m) * hk' + (k : ZMod m) * h0
    have h94 := prop9_4 m 8 (by norm_num) (by decide) (by rw [hm]; norm_num)
    rw [gpGraph_eq] at h94
    rw [gp_cast m k _ hkm]; exact h94
  rcases (by omega : a % 16 = 1 ∨ a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 7 ∨ a % 16 = 9 ∨ a % 16 = 11 ∨ a % 16 = 13 ∨ a % 16 = 15) with hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ : ∃ s, a = 17 + 16 * s := ⟨(a - 17) / 16, by omega⟩
    have h0 : (((17 + 16 * s) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((32*s^2+66*s+42 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (224*(s : ZMod m)^2 + 476*(s : ZMod m) + 309) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 15)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b8c1 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 3 + 16 * s := ⟨(a - 3) / 16, by omega⟩
    have h0 : (((3 + 16 * s) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((96*s^2+34*s+27 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (224*(s : ZMod m)^2 + 84*(s : ZMod m) + 64) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 3)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b8c3 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 5 + 16 * s := ⟨(a - 5) / 16, by omega⟩
    have h0 : (((5 + 16 * s) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((160*s^2+98*s+55 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (224*(s : ZMod m)^2 + 140*(s : ZMod m) + 78) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 5)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b8c5 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 7 + 16 * s := ⟨(a - 7) / 16, by omega⟩
    have h0 : (((7 + 16 * s) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((224*s^2+194*s+98 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (224*(s : ZMod m)^2 + 196*(s : ZMod m) + 99) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 7)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b8c7 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 9 + 16 * s := ⟨(a - 9) / 16, by omega⟩
    have h0 : (((9 + 16 * s) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((32*s^2+34*s+17 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (224*(s : ZMod m)^2 + 252*(s : ZMod m) + 127) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 8)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b8c9 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 11 + 16 * s := ⟨(a - 11) / 16, by omega⟩
    have h0 : (((11 + 16 * s) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((96*s^2+130*s+68 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (224*(s : ZMod m)^2 + 308*(s : ZMod m) + 162) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 10)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b8c11 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 13 + 16 * s := ⟨(a - 13) / 16, by omega⟩
    have h0 : (((13 + 16 * s) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((160*s^2+258*s+144 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (224*(s : ZMod m)^2 + 364*(s : ZMod m) + 204) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 12)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b8c13 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 15 + 16 * s := ⟨(a - 15) / 16, by omega⟩
    have h0 : (((15 + 16 * s) ^ 2 + 64 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((224*s^2+418*s+251 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (224*(s : ZMod m)^2 + 420*(s : ZMod m) + 253) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 14)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b8c15 s (by rw [hm]; ring)

/-- **b = 10 in Lean** (new in v1.11.0): for every odd a with 5 ∤ a, m = a² + 100 and every k with
10k ≡ −a (mod m), GP(m, k) has Fair Traversal (classes of a mod 20: `FTGPF.ft_b10c*`). -/
theorem family_b10_core (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h5 : a % 5 ≠ 0) (hm : m = a ^ 2 + 100)
    (hk : (m : ℤ) ∣ 10 * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((10 * k + a : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  by_cases h1 : a = 1
  · -- a = 1: m = 10² + 1 and k ≡ 10 (mod m): Proposition 9.4 with k = 10
    subst h1
    have h0 : (((1 : ℕ) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = (((10 : ℕ) : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (-10 : ZMod m) * hk' + (k : ZMod m) * h0
    have h94 := prop9_4 m 10 (by norm_num) (by decide) (by rw [hm]; norm_num)
    rw [gpGraph_eq] at h94
    rw [gp_cast m k _ hkm]; exact h94
  rcases (by omega : a % 20 = 1 ∨ a % 20 = 3 ∨ a % 20 = 7 ∨ a % 20 = 9 ∨ a % 20 = 11 ∨ a % 20 = 13 ∨ a % 20 = 17 ∨ a % 20 = 19) with hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ : ∃ s, a = 21 + 20 * s := ⟨(a - 21) / 20, by omega⟩
    have h0 : (((21 + 20 * s) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((40*s^2+82*s+52 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (360*(s : ZMod m)^2 + 756*(s : ZMod m) + 487) * hk' + (-9 * (k : ZMod m) + (-18*(s : ZMod m) - 19)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b10c1 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 3 + 20 * s := ⟨(a - 3) / 20, by omega⟩
    have h0 : (((3 + 20 * s) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((280*s^2+82*s+76 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (40*(s : ZMod m)^2 + 12*(s : ZMod m) + 11) * hk' + (-1 * (k : ZMod m) + (-2*(s : ZMod m) - 1)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b10c3 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 7 + 20 * s := ⟨(a - 7) / 20, by omega⟩
    have h0 : (((7 + 20 * s) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((120*s^2+82*s+44 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (40*(s : ZMod m)^2 + 28*(s : ZMod m) + 15) * hk' + (-1 * (k : ZMod m) + (-2*(s : ZMod m) - 1)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b10c7 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 9 + 20 * s := ⟨(a - 9) / 20, by omega⟩
    have h0 : (((9 + 20 * s) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((360*s^2+322*s+162 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (360*(s : ZMod m)^2 + 324*(s : ZMod m) + 163) * hk' + (-9 * (k : ZMod m) + (-18*(s : ZMod m) - 9)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b10c9 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 11 + 20 * s := ⟨(a - 11) / 20, by omega⟩
    have h0 : (((11 + 20 * s) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((40*s^2+42*s+21 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (360*(s : ZMod m)^2 + 396*(s : ZMod m) + 199) * hk' + (-9 * (k : ZMod m) + (-18*(s : ZMod m) - 10)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b10c11 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 13 + 20 * s := ⟨(a - 13) / 20, by omega⟩
    have h0 : (((13 + 20 * s) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((280*s^2+362*s+187 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (40*(s : ZMod m)^2 + 52*(s : ZMod m) + 27) * hk' + (-1 * (k : ZMod m) + (-2*(s : ZMod m) - 2)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b10c13 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 17 + 20 * s := ⟨(a - 17) / 20, by omega⟩
    have h0 : (((17 + 20 * s) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((120*s^2+202*s+115 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (40*(s : ZMod m)^2 + 68*(s : ZMod m) + 39) * hk' + (-1 * (k : ZMod m) + (-2*(s : ZMod m) - 2)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b10c17 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 19 + 20 * s := ⟨(a - 19) / 20, by omega⟩
    have h0 : (((19 + 20 * s) ^ 2 + 100 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((360*s^2+682*s+413 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (360*(s : ZMod m)^2 + 684*(s : ZMod m) + 415) * hk' + (-9 * (k : ZMod m) + (-18*(s : ZMod m) - 18)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b10c19 s (by rw [hm]; ring)

/-- **Proposition 9.6, both signs** (v1.11.1): 2k ≡ ±a (mod m). -/
theorem prop9_6'' (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (ha : 5 ≤ a) (hodd : Odd a) (hm : m = a ^ 2 + 4)
    (hk : (m : ℤ) ∣ 2 * k + a ∨ (m : ℤ) ∣ 2 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact prop9_6' m a k ha hodd hm hk
  · have h := prop9_6' m a (-k) ha hodd hm (by
      rw [show (2 : ℤ) * -k + a = -(2 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- **b = 4, both signs** (v1.11.1): Fair Traversal for GP(a² + 16, k) whenever 4k ≡ ±a (mod m). -/
theorem family_b4 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (hm : m = a ^ 2 + 16)
    (hk : (m : ℤ) ∣ 4 * k + a ∨ (m : ℤ) ∣ 4 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_b4_core m a k hodd hm hk
  · have h := family_b4_core m a (-k) hodd hm (by
      rw [show (4 : ℤ) * -k + a = -(4 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- **b = 6, both signs** (v1.11.1): Fair Traversal for GP(a² + 36, k) whenever 6k ≡ ±a (mod m). -/
theorem family_b6 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 36)
    (hk : (m : ℤ) ∣ 6 * k + a ∨ (m : ℤ) ∣ 6 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_b6_core m a k hodd h3 hm hk
  · have h := family_b6_core m a (-k) hodd h3 hm (by
      rw [show (6 : ℤ) * -k + a = -(6 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- **b = 8, both signs** (v1.11.1): Fair Traversal for GP(a² + 64, k) whenever 8k ≡ ±a (mod m). -/
theorem family_b8 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (hm : m = a ^ 2 + 64)
    (hk : (m : ℤ) ∣ 8 * k + a ∨ (m : ℤ) ∣ 8 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_b8_core m a k hodd hm hk
  · have h := family_b8_core m a (-k) hodd hm (by
      rw [show (8 : ℤ) * -k + a = -(8 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- **b = 10, both signs** (v1.11.1): Fair Traversal for GP(a² + 100, k) whenever 10k ≡ ±a (mod m). -/
theorem family_b10 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h5 : a % 5 ≠ 0) (hm : m = a ^ 2 + 100)
    (hk : (m : ℤ) ∣ 10 * k + a ∨ (m : ℤ) ∣ 10 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_b10_core m a k hodd h5 hm hk
  · have h := family_b10_core m a (-k) hodd h5 hm (by
      rw [show (10 : ℤ) * -k + a = -(10 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- **b = 12 in Lean** (new in v1.12.0): for every odd a with 3 ∤ a, m = a² + 144 and every k with
12k ≡ −a (mod m), GP(m, k) has Fair Traversal (classes of a mod 24: `FTGPF.ft_b12c*`). -/
theorem family_b12_core (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 144)
    (hk : (m : ℤ) ∣ 12 * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((12 * k + a : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  by_cases h1 : a = 1
  · -- a = 1: m = 12² + 1 and k ≡ 12 (mod m): Proposition 9.4 with k = 12
    subst h1
    have h0 : (((1 : ℕ) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = (((12 : ℕ) : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (-12 : ZMod m) * hk' + (k : ZMod m) * h0
    have h94 := prop9_4 m 12 (by norm_num) (by decide) (by rw [hm]; norm_num)
    rw [gpGraph_eq] at h94
    rw [gp_cast m k _ hkm]; exact h94
  rcases (by omega : a % 24 = 1 ∨ a % 24 = 5 ∨ a % 24 = 7 ∨ a % 24 = 11 ∨ a % 24 = 13 ∨ a % 24 = 17 ∨ a % 24 = 19 ∨ a % 24 = 23) with hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ : ∃ s, a = 25 + 24 * s := ⟨(a - 25) / 24, by omega⟩
    have h0 : (((25 + 24 * s) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((48*s^2+98*s+62 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (528*(s : ZMod m)^2 + 1100*(s : ZMod m) + 705) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 23)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b12c1 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 5 + 24 * s := ⟨(a - 5) / 24, by omega⟩
    have h0 : (((5 + 24 * s) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((240*s^2+98*s+70 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (528*(s : ZMod m)^2 + 220*(s : ZMod m) + 155) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 5)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b12c5 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 7 + 24 * s := ⟨(a - 7) / 24, by omega⟩
    have h0 : (((7 + 24 * s) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((336*s^2+194*s+112 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (528*(s : ZMod m)^2 + 308*(s : ZMod m) + 177) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 7)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b12c7 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 11 + 24 * s := ⟨(a - 11) / 24, by omega⟩
    have h0 : (((11 + 24 * s) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((528*s^2+482*s+242 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (528*(s : ZMod m)^2 + 484*(s : ZMod m) + 243) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 11)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b12c11 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 13 + 24 * s := ⟨(a - 13) / 24, by omega⟩
    have h0 : (((13 + 24 * s) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((48*s^2+50*s+25 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (528*(s : ZMod m)^2 + 572*(s : ZMod m) + 287) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 12)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b12c13 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 17 + 24 * s := ⟨(a - 17) / 24, by omega⟩
    have h0 : (((17 + 24 * s) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((240*s^2+338*s+179 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (528*(s : ZMod m)^2 + 748*(s : ZMod m) + 397) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 16)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b12c17 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 19 + 24 * s := ⟨(a - 19) / 24, by omega⟩
    have h0 : (((19 + 24 * s) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((336*s^2+530*s+293 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (528*(s : ZMod m)^2 + 836*(s : ZMod m) + 463) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 18)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b12c19 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 23 + 24 * s := ⟨(a - 23) / 24, by omega⟩
    have h0 : (((23 + 24 * s) ^ 2 + 144 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((528*s^2+1010*s+615 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (528*(s : ZMod m)^2 + 1012*(s : ZMod m) + 617) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 22)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b12c23 s (by rw [hm]; ring)

/-- **b = 12, both signs** (v1.12.0): Fair Traversal for GP(a² + 144, k) whenever 12k ≡ ±a (mod m). -/
theorem family_b12 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 144)
    (hk : (m : ℤ) ∣ 12 * k + a ∨ (m : ℤ) ∣ 12 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_b12_core m a k hodd h3 hm hk
  · have h := family_b12_core m a (-k) hodd h3 hm (by
      rw [show (12 : ℤ) * -k + a = -(12 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- **b = 14 in Lean** (new in v1.12.0): for every odd a with 7 ∤ a, a ∉ {15}, m = a² + 196 and every k with
14k ≡ −a (mod m), GP(m, k) has Fair Traversal (classes of a mod 28: `FTGPF.ft_b14c*`). -/
theorem family_b14_core (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h7 : a % 7 ≠ 0)  (hex : a ≠ 15) (hm : m = a ^ 2 + 196)
    (hk : (m : ℤ) ∣ 14 * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((14 * k + a : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  by_cases h1 : a = 1
  · -- a = 1: m = 14² + 1 and k ≡ 14 (mod m): Proposition 9.4 with k = 14
    subst h1
    have h0 : (((1 : ℕ) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = (((14 : ℕ) : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (-14 : ZMod m) * hk' + (k : ZMod m) * h0
    have h94 := prop9_4 m 14 (by norm_num) (by decide) (by rw [hm]; norm_num)
    rw [gpGraph_eq] at h94
    rw [gp_cast m k _ hkm]; exact h94
  rcases (by omega : a % 28 = 1 ∨ a % 28 = 3 ∨ a % 28 = 5 ∨ a % 28 = 9 ∨ a % 28 = 11 ∨ a % 28 = 13 ∨ a % 28 = 15 ∨ a % 28 = 17 ∨ a % 28 = 19 ∨ a % 28 = 23 ∨ a % 28 = 25 ∨ a % 28 = 27) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ : ∃ s, a = 29 + 28 * s := ⟨(a - 29) / 28, by omega⟩
    have h0 : (((29 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((56*s^2+114*s+72 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (728*(s : ZMod m)^2 + 1508*(s : ZMod m) + 963) * hk' + (-13 * (k : ZMod m) + (-26*(s : ZMod m) - 27)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c1 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 3 + 28 * s := ⟨(a - 3) / 28, by omega⟩
    have h0 : (((3 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((280*s^2+58*s+73 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (168*(s : ZMod m)^2 + 36*(s : ZMod m) + 44) * hk' + (-3 * (k : ZMod m) + (-6*(s : ZMod m) - 1)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c3 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 5 + 28 * s := ⟨(a - 5) / 28, by omega⟩
    have h0 : (((5 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((168*s^2+58*s+47 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (280*(s : ZMod m)^2 + 100*(s : ZMod m) + 79) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 2)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c5 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 9 + 28 * s := ⟨(a - 9) / 28, by omega⟩
    have h0 : (((9 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((616*s^2+394*s+217 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (280*(s : ZMod m)^2 + 180*(s : ZMod m) + 99) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 4)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c9 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 11 + 28 * s := ⟨(a - 11) / 28, by omega⟩
    have h0 : (((11 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((504*s^2+394*s+203 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (168*(s : ZMod m)^2 + 132*(s : ZMod m) + 68) * hk' + (-3 * (k : ZMod m) + (-6*(s : ZMod m) - 3)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c11 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 13 + 28 * s := ⟨(a - 13) / 28, by omega⟩
    have h0 : (((13 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((728*s^2+674*s+338 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (728*(s : ZMod m)^2 + 676*(s : ZMod m) + 339) * hk' + (-13 * (k : ZMod m) + (-26*(s : ZMod m) - 13)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c13 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 43 + 28 * s := ⟨(a - 43) / 28, by omega⟩
    have h0 : (((43 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((56*s^2+170*s+143 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (728*(s : ZMod m)^2 + 2236*(s : ZMod m) + 1899) * hk' + (-13 * (k : ZMod m) + (-26*(s : ZMod m) - 40)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c15 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 17 + 28 * s := ⟨(a - 17) / 28, by omega⟩
    have h0 : (((17 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((280*s^2+338*s+172 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (168*(s : ZMod m)^2 + 204*(s : ZMod m) + 104) * hk' + (-3 * (k : ZMod m) + (-6*(s : ZMod m) - 4)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c17 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 19 + 28 * s := ⟨(a - 19) / 28, by omega⟩
    have h0 : (((19 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((168*s^2+226*s+118 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (280*(s : ZMod m)^2 + 380*(s : ZMod m) + 199) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 7)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c19 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 23 + 28 * s := ⟨(a - 23) / 28, by omega⟩
    have h0 : (((23 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((616*s^2+1010*s+568 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (280*(s : ZMod m)^2 + 460*(s : ZMod m) + 259) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 9)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c23 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 25 + 28 * s := ⟨(a - 25) / 28, by omega⟩
    have h0 : (((25 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((504*s^2+898*s+526 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (168*(s : ZMod m)^2 + 300*(s : ZMod m) + 176) * hk' + (-3 * (k : ZMod m) + (-6*(s : ZMod m) - 6)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c25 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 27 + 28 * s := ⟨(a - 27) / 28, by omega⟩
    have h0 : (((27 + 28 * s) ^ 2 + 196 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((728*s^2+1402*s+857 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (728*(s : ZMod m)^2 + 1404*(s : ZMod m) + 859) * hk' + (-13 * (k : ZMod m) + (-26*(s : ZMod m) - 26)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b14c27 s (by rw [hm]; ring)

/-- **b = 14, both signs** (v1.12.0): Fair Traversal for GP(a² + 196, k) whenever 14k ≡ ±a (mod m), for every odd a
with 7 ∤ a and a ≠ 15 ((15, 14) was computer-checked, `code/gp/gen3/checkrules.py`; since v1.15.0 it is Lean-checked
by `family_unifA`, case (A) of Theorem 9.12, see the example GP(421, 29) below). -/
theorem family_b14 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h7 : a % 7 ≠ 0) (hex : a ≠ 15) (hm : m = a ^ 2 + 196)
    (hk : (m : ℤ) ∣ 14 * k + a ∨ (m : ℤ) ∣ 14 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_b14_core m a k hodd h7 hex hm hk
  · have h := family_b14_core m a (-k) hodd h7 hex hm (by
      rw [show (14 : ℤ) * -k + a = -(14 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h


/-- **b = 16 in Lean** (new in v1.13.0): for every odd a, m = a² + 256 and every k with
16k ≡ −a (mod m), GP(m, k) has Fair Traversal (classes of a mod 32: `FTGPF.ft_b16c*`). -/
theorem family_b16_core (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1)  (hm : m = a ^ 2 + 256)
    (hk : (m : ℤ) ∣ 16 * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((16 * k + a : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  by_cases h1 : a = 1
  · -- a = 1: m = 16² + 1 and k ≡ 16 (mod m): Proposition 9.4 with k = 16
    subst h1
    have h0 : (((1 : ℕ) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = (((16 : ℕ) : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (-16 : ZMod m) * hk' + (k : ZMod m) * h0
    have h94 := prop9_4 m 16 (by norm_num) (by decide) (by rw [hm]; norm_num)
    rw [gpGraph_eq] at h94
    rw [gp_cast m k _ hkm]; exact h94
  rcases (by omega : a % 32 = 1 ∨ a % 32 = 3 ∨ a % 32 = 5 ∨ a % 32 = 7 ∨ a % 32 = 9 ∨ a % 32 = 11 ∨ a % 32 = 13 ∨ a % 32 = 15 ∨ a % 32 = 17 ∨ a % 32 = 19 ∨ a % 32 = 21 ∨ a % 32 = 23 ∨ a % 32 = 25 ∨ a % 32 = 27 ∨ a % 32 = 29 ∨ a % 32 = 31) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ : ∃ s, a = 33 + 32 * s := ⟨(a - 33) / 32, by omega⟩
    have h0 : (((33 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((64*s^2+130*s+82 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (960*(s : ZMod m)^2 + 1980*(s : ZMod m) + 1261) * hk' + (-15 * (k : ZMod m) + (-30*(s : ZMod m) - 31)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c1 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 3 + 32 * s := ⟨(a - 3) / 32, by omega⟩
    have h0 : (((3 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((704*s^2+130*s+182 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (448*(s : ZMod m)^2 + 84*(s : ZMod m) + 116) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 2)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c3 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 5 + 32 * s := ⟨(a - 5) / 32, by omega⟩
    have h0 : (((5 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((832*s^2+258*s+228 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (448*(s : ZMod m)^2 + 140*(s : ZMod m) + 123) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 3)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c5 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 7 + 32 * s := ⟨(a - 7) / 32, by omega⟩
    have h0 : (((7 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((448*s^2+194*s+133 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (960*(s : ZMod m)^2 + 420*(s : ZMod m) + 286) * hk' + (-15 * (k : ZMod m) + (-30*(s : ZMod m) - 7)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c7 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 9 + 32 * s := ⟨(a - 9) / 32, by omega⟩
    have h0 : (((9 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((576*s^2+322*s+189 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (960*(s : ZMod m)^2 + 540*(s : ZMod m) + 316) * hk' + (-15 * (k : ZMod m) + (-30*(s : ZMod m) - 9)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c9 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 11 + 32 * s := ⟨(a - 11) / 32, by omega⟩
    have h0 : (((11 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((192*s^2+130*s+70 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (448*(s : ZMod m)^2 + 308*(s : ZMod m) + 165) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 5)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c11 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 13 + 32 * s := ⟨(a - 13) / 32, by omega⟩
    have h0 : (((13 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((320*s^2+258*s+132 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (448*(s : ZMod m)^2 + 364*(s : ZMod m) + 186) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 6)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c13 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 15 + 32 * s := ⟨(a - 15) / 32, by omega⟩
    have h0 : (((15 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((960*s^2+898*s+450 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (960*(s : ZMod m)^2 + 900*(s : ZMod m) + 451) * hk' + (-15 * (k : ZMod m) + (-30*(s : ZMod m) - 15)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c15 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 17 + 32 * s := ⟨(a - 17) / 32, by omega⟩
    have h0 : (((17 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((64*s^2+66*s+33 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (960*(s : ZMod m)^2 + 1020*(s : ZMod m) + 511) * hk' + (-15 * (k : ZMod m) + (-30*(s : ZMod m) - 16)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c17 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 19 + 32 * s := ⟨(a - 19) / 32, by omega⟩
    have h0 : (((19 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((704*s^2+834*s+423 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (448*(s : ZMod m)^2 + 532*(s : ZMod m) + 270) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 9)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c19 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 21 + 32 * s := ⟨(a - 21) / 32, by omega⟩
    have h0 : (((21 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((832*s^2+1090*s+565 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (448*(s : ZMod m)^2 + 588*(s : ZMod m) + 305) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 10)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c21 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 23 + 32 * s := ⟨(a - 23) / 32, by omega⟩
    have h0 : (((23 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((448*s^2+642*s+342 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (960*(s : ZMod m)^2 + 1380*(s : ZMod m) + 736) * hk' + (-15 * (k : ZMod m) + (-30*(s : ZMod m) - 22)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c23 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 25 + 32 * s := ⟨(a - 25) / 32, by omega⟩
    have h0 : (((25 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((576*s^2+898*s+494 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (960*(s : ZMod m)^2 + 1500*(s : ZMod m) + 826) * hk' + (-15 * (k : ZMod m) + (-30*(s : ZMod m) - 24)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c25 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 27 + 32 * s := ⟨(a - 27) / 32, by omega⟩
    have h0 : (((27 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((192*s^2+322*s+183 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (448*(s : ZMod m)^2 + 756*(s : ZMod m) + 431) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 12)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c27 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 29 + 32 * s := ⟨(a - 29) / 32, by omega⟩
    have h0 : (((29 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((320*s^2+578*s+341 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (448*(s : ZMod m)^2 + 812*(s : ZMod m) + 480) * hk' + (-7 * (k : ZMod m) + (-14*(s : ZMod m) - 13)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c29 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 31 + 32 * s := ⟨(a - 31) / 32, by omega⟩
    have h0 : (((31 + 32 * s) ^ 2 + 256 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((960*s^2+1858*s+1139 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (960*(s : ZMod m)^2 + 1860*(s : ZMod m) + 1141) * hk' + (-15 * (k : ZMod m) + (-30*(s : ZMod m) - 30)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b16c31 s (by rw [hm]; ring)

/-- **b = 16, both signs** (v1.13.0): for every odd a, Fair Traversal for GP(a² + 256, k) whenever 16k ≡ ±a (mod m). -/
theorem family_b16 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (hm : m = a ^ 2 + 256)
    (hk : (m : ℤ) ∣ 16 * k + a ∨ (m : ℤ) ∣ 16 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_b16_core m a k hodd hm hk
  · have h := family_b16_core m a (-k) hodd hm (by
      rw [show (16 : ℤ) * -k + a = -(16 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- non-vacuity of the b = 16 wrapper (v1.13.0), both signs: the first two with the canonical k < m/2, the third with
k = 182 = 265 − 83 (the other sign of the first). -/
example : FairFamily (gpGraph 265 83) := family_b16 265 3 83 (by norm_num) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 281 53) := family_b16 281 5 53 (by norm_num) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 265 182) := family_b16 265 3 182 (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- **b = 18 in Lean** (new in v1.17.0): for every odd a with 3 ∤ a, m = a² + 324 and every k with
18k ≡ −a (mod m), GP(m, k) has Fair Traversal (classes of a mod 36: `FTGPF.ft_b18c*`). -/
theorem family_b18_core (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 324)
    (hk : (m : ℤ) ∣ 18 * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((18 * k + a : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  by_cases h1 : a = 1
  · -- a = 1: m = 18² + 1 and k ≡ 18 (mod m): Proposition 9.4 with k = 18
    subst h1
    have h0 : (((1 : ℕ) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = (((18 : ℕ) : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (-18 : ZMod m) * hk' + (k : ZMod m) * h0
    have h94 := prop9_4 m 18 (by norm_num) (by decide) (by rw [hm]; norm_num)
    rw [gpGraph_eq] at h94
    rw [gp_cast m k _ hkm]; exact h94
  rcases (by omega : a % 36 = 1 ∨ a % 36 = 5 ∨ a % 36 = 7 ∨ a % 36 = 11 ∨ a % 36 = 13 ∨ a % 36 = 17 ∨ a % 36 = 19 ∨ a % 36 = 23 ∨ a % 36 = 25 ∨ a % 36 = 29 ∨ a % 36 = 31 ∨ a % 36 = 35) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨s, rfl⟩ : ∃ s, a = 37 + 36 * s := ⟨(a - 37) / 36, by omega⟩
    have h0 : (((37 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((72*s^2+146*s+92 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (1224*(s : ZMod m)^2 + 2516*(s : ZMod m) + 1599) * hk' + (-17 * (k : ZMod m) + (-34*(s : ZMod m) - 35)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c1 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 5 + 36 * s := ⟨(a - 5) / 36, by omega⟩
    have h0 : (((5 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((792*s^2+218*s+213 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (360*(s : ZMod m)^2 + 100*(s : ZMod m) + 97) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 2)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c5 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 7 + 36 * s := ⟨(a - 7) / 36, by omega⟩
    have h0 : (((7 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((936*s^2+362*s+269 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (792*(s : ZMod m)^2 + 308*(s : ZMod m) + 228) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 5)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c7 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 11 + 36 * s := ⟨(a - 11) / 36, by omega⟩
    have h0 : (((11 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((360*s^2+218*s+123 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (792*(s : ZMod m)^2 + 484*(s : ZMod m) + 272) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 7)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c11 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 13 + 36 * s := ⟨(a - 13) / 36, by omega⟩
    have h0 : (((13 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((504*s^2+362*s+191 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (360*(s : ZMod m)^2 + 260*(s : ZMod m) + 137) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 4)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c13 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 17 + 36 * s := ⟨(a - 17) / 36, by omega⟩
    have h0 : (((17 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((1224*s^2+1154*s+578 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (1224*(s : ZMod m)^2 + 1156*(s : ZMod m) + 579) * hk' + (-17 * (k : ZMod m) + (-34*(s : ZMod m) - 17)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c17 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 19 + 36 * s := ⟨(a - 19) / 36, by omega⟩
    have h0 : (((19 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((72*s^2+74*s+37 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (1224*(s : ZMod m)^2 + 1292*(s : ZMod m) + 647) * hk' + (-17 * (k : ZMod m) + (-34*(s : ZMod m) - 18)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c19 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 23 + 36 * s := ⟨(a - 23) / 36, by omega⟩
    have h0 : (((23 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((792*s^2+1010*s+520 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (360*(s : ZMod m)^2 + 460*(s : ZMod m) + 237) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 7)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c23 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 25 + 36 * s := ⟨(a - 25) / 36, by omega⟩
    have h0 : (((25 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((936*s^2+1298*s+684 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (792*(s : ZMod m)^2 + 1100*(s : ZMod m) + 580) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 16)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c25 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 29 + 36 * s := ⟨(a - 29) / 36, by omega⟩
    have h0 : (((29 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((360*s^2+578*s+322 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (792*(s : ZMod m)^2 + 1276*(s : ZMod m) + 712) * hk' + (-11 * (k : ZMod m) + (-22*(s : ZMod m) - 18)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c29 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 31 + 36 * s := ⟨(a - 31) / 36, by omega⟩
    have h0 : (((31 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((504*s^2+866*s+498 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (360*(s : ZMod m)^2 + 620*(s : ZMod m) + 357) * hk' + (-5 * (k : ZMod m) + (-10*(s : ZMod m) - 9)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c31 s (by rw [hm]; ring)
  · obtain ⟨s, rfl⟩ : ∃ s, a = 35 + 36 * s := ⟨(a - 35) / 36, by omega⟩
    have h0 : (((35 + 36 * s) ^ 2 + 324 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    have hkm : ((k : ℤ) : ZMod m) = ((1224*s^2+2378*s+1461 : ℤ) : ZMod m) := by
      push_cast at hk' h0 ⊢
      linear_combination (1224*(s : ZMod m)^2 + 2380*(s : ZMod m) + 1463) * hk' + (-17 * (k : ZMod m) + (-34*(s : ZMod m) - 34)) * h0
    rw [gp_cast m k _ hkm]
    exact FTGPF.ft_b18c35 s (by rw [hm]; ring)

/-- **b = 18, both signs** (v1.17.0): Fair Traversal for GP(a² + 324, k) whenever 18k ≡ ±a (mod m). -/
theorem family_b18 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 324)
    (hk : (m : ℤ) ∣ 18 * k + a ∨ (m : ℤ) ∣ 18 * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_b18_core m a k hodd h3 hm hk
  · have h := family_b18_core m a (-k) hodd h3 hm (by
      rw [show (18 : ℤ) * -k + a = -(18 * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

example : FairFamily (gpGraph 373 269) := family_b18 373 7 269 (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 949 684) := family_b18 949 25 684 (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 1285 498) := family_b18 1285 31 498 (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- **Theorem 9.12 (A) in Lean, every even b** (new in v1.15.0): for every even b ≥ 4, every a ≡ b + 1 (mod 2b),
m = a² + b² and every k with bk ≡ −a (mod m), GP(m, k) has Fair Traversal (`FTGPU.ft_unifA`, symbolic in
b = 2n + 4 and a = (2s + 1)b + 1; here k ≡ Λ = b + (2s + 1)a). -/
theorem family_unifA_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0)
    (ha : a % (2 * b) = b + 1) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  obtain ⟨n, rfl⟩ : ∃ n, b = 2 * n + 4 := ⟨(b - 4) / 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, a = (2 * s + 1) * (2 * n + 4) + 1 := by
    have h := Nat.div_add_mod a (2 * (2 * n + 4))
    rw [ha] at h
    exact ⟨a / (2 * (2 * n + 4)), by linarith⟩
  have hk' : (((2 * n + 4 : ℕ) * k + ((2 * s + 1) * (2 * n + 4) + 1 : ℕ) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : ((((2 * s + 1) * (2 * n + 4) + 1) ^ 2 + (2 * n + 4) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.LA n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.LA, FTGPU.aA, FTGPU.bA]
    push_cast at hk' h0 ⊢
    linear_combination (-((2 * (n : ZMod m) + 4) + (2 * (s : ZMod m) + 1) * ((2 * (s : ZMod m) + 1) *
      (2 * (n : ZMod m) + 4) + 1)) - (2 * (s : ZMod m) + 1)) * hk' + ((k : ZMod m) + (2 * (s : ZMod m) + 1)) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifA n s (by rw [hm]; simp only [FTGPU.mA, FTGPU.aA, FTGPU.bA])

/-- **Theorem 9.12 (A), both signs** (v1.15.0): Fair Traversal for GP(a² + b², k) whenever b ≥ 4 is even,
a ≡ b + 1 (mod 2b) and bk ≡ ±a (mod m). -/
theorem family_unifA (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0)
    (ha : a % (2 * b) = b + 1) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifA_core m a b k hb hbe ha hm hk
  · have h := family_unifA_core m a b (-k) hb hbe ha hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- **Theorem 9.12 (B) in Lean, every even b** (new in v1.15.0): for every even b ≥ 4, every a ≡ b − 1 (mod 2b),
m = a² + b² and every k with bk ≡ −a (mod m), GP(m, k) has Fair Traversal (`FTGPU.ft_unifB`, symbolic in
b = 2n + 4 and a = (2s + 1)b − 1; here k ≡ −Λ, Λ = b + (2s + 1)a). -/
theorem family_unifB_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0)
    (ha : a % (2 * b) = b - 1) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  obtain ⟨n, rfl⟩ : ∃ n, b = 2 * n + 4 := ⟨(b - 4) / 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, a = 2 * s * (2 * n + 4) + 2 * n + 3 := by
    have h := Nat.div_add_mod a (2 * (2 * n + 4))
    rw [ha] at h
    have e : 2 * (2 * n + 4) * (a / (2 * (2 * n + 4))) = 2 * (a / (2 * (2 * n + 4))) * (2 * n + 4) := by ring
    exact ⟨a / (2 * (2 * n + 4)), by omega⟩
  have hk' : (((2 * n + 4 : ℕ) * k + (2 * s * (2 * n + 4) + 2 * n + 3 : ℕ) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * s * (2 * n + 4) + 2 * n + 3) ^ 2 + (2 * n + 4) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = ((-((FTGPU.LB n s : ℕ) : ℤ) : ℤ) : ZMod m) := by
    simp only [FTGPU.LB, FTGPU.LpB, FTGPU.aB]
    push_cast at hk' h0 ⊢
    linear_combination ((2 * (s : ZMod m) + 1) - ((2 * (n : ZMod m) + 4 + 2 * (s : ZMod m) *
      (2 * (s : ZMod m) * (2 * (n : ZMod m) + 4) + 2 * (n : ZMod m) + 3)) +
      (2 * (s : ZMod m) * (2 * (n : ZMod m) + 4) + 2 * (n : ZMod m) + 3))) * hk' +
      ((k : ZMod m) + 2 * (s : ZMod m) + 1) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifB n s (by rw [hm]; simp only [FTGPU.mB, FTGPU.aB])

/-- **Theorem 9.12 (B), both signs** (v1.15.0): Fair Traversal for GP(a² + b², k) whenever b ≥ 4 is even,
a ≡ b − 1 (mod 2b) and bk ≡ ±a (mod m). -/
theorem family_unifB (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0)
    (ha : a % (2 * b) = b - 1) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifB_core m a b k hb hbe ha hm hk
  · have h := family_unifB_core m a b (-k) hb hbe ha hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- non-vacuity of the Theorem 9.12 (B) wrapper (v1.15.0): b = 4, a = 3 (GP(25, 7), 4·7 ≡ 3); b = 4, a = 11
(GP(137, 37)); b = 8, a = 23 (GP(593, 77)); b = 10, a = 49 with the other sign (GP(2501, 2246)). -/
example : FairFamily (gpGraph 25 7) := family_unifB 25 3 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (Or.inr (by norm_num))
example : FairFamily (gpGraph 137 37) := family_unifB 137 11 4 37 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 593 77) := family_unifB 593 23 8 77 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 2501 2246) := family_unifB 2501 49 10 2246 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inl (by norm_num))
/-- a = b − 1 (case (B) with s = 0): (a, b) = (13, 14), GP(365, 27). -/
example : FairFamily (gpGraph 365 27) := family_unifB 365 13 14 27 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inr (by norm_num))

/-- non-vacuity of the Theorem 9.12 (A) wrapper (v1.15.0): b = 4, a = 5 (GP(41, 9), 4·9 ≡ −5); b = 6, a = 19
(GP(397, 63)); b = 18, a = 19 (GP(685, 37)); b = 20, a = 61 with the other sign (GP(4121, 3918), 20·3918 ≡ 61). -/
example : FairFamily (gpGraph 41 9) := family_unifA 41 5 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (Or.inl (by norm_num))
example : FairFamily (gpGraph 397 63) := family_unifA 397 19 6 63 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 685 37) := family_unifA 685 19 18 37 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 4121 3918) := family_unifA 4121 61 20 3918 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inr (by norm_num))
/-- (a, b) = (15, 14), the one pair left to the computer in Theorem 9.11 (v1.12.0), is case (A) with s = 0. -/
example : FairFamily (gpGraph 421 29) := family_unifA 421 15 14 29 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inl (by norm_num))

/-- **Theorem 9.12 (C) in Lean, b ≡ 0 (mod 4)** (new in v1.16.0): b = 4n + 4, a = 2(s + 1)b + 1, bk ≡ −a (mod m)
(`FTGPU.ft_unifC0`; k ≡ Λ = b + 2(s + 1)a). -/
theorem family_unifC0_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ) (hm : m = (2 * (s + 1) * (4 * n + 4) + 1) ^ 2 +
    (4 * n + 4) ^ 2) (hk : (m : ℤ) ∣ (4 * n + 4 : ℕ) * k + (2 * (s + 1) * (4 * n + 4) + 1 : ℕ)) :
    FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((4 * n + 4 : ℕ) : ℤ) * k + ((2 * (s + 1) * (4 * n + 4) + 1 : ℕ) : ℤ) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * (s + 1) * (4 * n + 4) + 1) ^ 2 + (4 * n + 4) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.LC0 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.LC0, FTGPU.aC0, FTGPU.bC0]
    push_cast at hk' h0 ⊢
    linear_combination (-((4 * (n : ZMod m) + 4) + 2 * ((s : ZMod m) + 1) * (2 * ((s : ZMod m) + 1) *
      (4 * (n : ZMod m) + 4) + 1)) - 2 * ((s : ZMod m) + 1)) * hk' + ((k : ZMod m) + 2 * ((s : ZMod m) + 1)) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifC0 n s (by rw [hm]; simp only [FTGPU.mC0, FTGPU.aC0, FTGPU.bC0])

/-- **Theorem 9.12 (C) in Lean, b ≡ 2 (mod 4)** (new in v1.16.0): b = 4n + 6, a = 2(s + 1)b + 1, bk ≡ −a (mod m)
(`FTGPU.ft_unifC2`; k ≡ Λ = b + 2(s + 1)a). -/
theorem family_unifC2_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ) (hm : m = (2 * (s + 1) * (4 * n + 6) + 1) ^ 2 +
    (4 * n + 6) ^ 2) (hk : (m : ℤ) ∣ (4 * n + 6 : ℕ) * k + (2 * (s + 1) * (4 * n + 6) + 1 : ℕ)) :
    FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((4 * n + 6 : ℕ) : ℤ) * k + ((2 * (s + 1) * (4 * n + 6) + 1 : ℕ) : ℤ) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * (s + 1) * (4 * n + 6) + 1) ^ 2 + (4 * n + 6) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.LC2 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.LC2, FTGPU.aC2, FTGPU.bC2]
    push_cast at hk' h0 ⊢
    linear_combination (-((4 * (n : ZMod m) + 6) + 2 * ((s : ZMod m) + 1) * (2 * ((s : ZMod m) + 1) *
      (4 * (n : ZMod m) + 6) + 1)) - 2 * ((s : ZMod m) + 1)) * hk' + ((k : ZMod m) + 2 * ((s : ZMod m) + 1)) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifC2 n s (by rw [hm]; simp only [FTGPU.mC2, FTGPU.aC2, FTGPU.bC2])

/-- **Theorem 9.12 (D) in Lean, b ≡ 0 (mod 4)** (new in v1.16.0): b = 4n + 4, a = 2(s + 1)b − 1, bk ≡ −a (mod m)
(`FTGPU.ft_unifD0`; k ≡ −Λ, Λ = b + 2(s + 1)a). Here a is written 8(s + 1)n + 8s + 7. -/
theorem family_unifD0_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ) (hm : m = (8 * (s + 1) * n + 8 * s + 7) ^ 2 +
    (4 * n + 4) ^ 2) (hk : (m : ℤ) ∣ (4 * n + 4 : ℕ) * k + (8 * (s + 1) * n + 8 * s + 7 : ℕ)) :
    FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((4 * n + 4 : ℕ) : ℤ) * k + ((8 * (s + 1) * n + 8 * s + 7 : ℕ) : ℤ) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((8 * (s + 1) * n + 8 * s + 7) ^ 2 + (4 * n + 4) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = ((-((FTGPU.LD0 n s : ℕ) : ℤ) : ℤ) : ZMod m) := by
    simp only [FTGPU.LD0, FTGPU.aD0, FTGPU.XD0, FTGPU.bD0]
    push_cast at hk' h0 ⊢
    linear_combination (2 * ((s : ZMod m) + 1) - ((4 * (n : ZMod m) + 4) + 2 * ((s : ZMod m) + 1) *
      (8 * ((s : ZMod m) + 1) * (n : ZMod m) + 8 * (s : ZMod m) + 7))) * hk' +
      ((k : ZMod m) + 2 * ((s : ZMod m) + 1)) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifD0 n s (by rw [hm]; simp only [FTGPU.mD0, FTGPU.aD0, FTGPU.XD0, FTGPU.bD0]; ring)

/-- **Theorem 9.12 (D) in Lean, b ≡ 2 (mod 4)** (new in v1.16.0): b = 4n + 6, a = 2(s + 1)b − 1, bk ≡ −a (mod m)
(`FTGPU.ft_unifD2`; k ≡ −Λ). Here a is written 8(s + 1)n + 12s + 11. -/
theorem family_unifD2_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ) (hm : m = (8 * (s + 1) * n + 12 * s + 11) ^ 2 +
    (4 * n + 6) ^ 2) (hk : (m : ℤ) ∣ (4 * n + 6 : ℕ) * k + (8 * (s + 1) * n + 12 * s + 11 : ℕ)) :
    FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((4 * n + 6 : ℕ) : ℤ) * k + ((8 * (s + 1) * n + 12 * s + 11 : ℕ) : ℤ) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((8 * (s + 1) * n + 12 * s + 11) ^ 2 + (4 * n + 6) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = ((-((FTGPU.LD2 n s : ℕ) : ℤ) : ℤ) : ZMod m) := by
    simp only [FTGPU.LD2, FTGPU.aD2, FTGPU.XD2, FTGPU.bD2]
    push_cast at hk' h0 ⊢
    linear_combination (2 * ((s : ZMod m) + 1) - ((4 * (n : ZMod m) + 6) + 2 * ((s : ZMod m) + 1) *
      (8 * ((s : ZMod m) + 1) * (n : ZMod m) + 12 * (s : ZMod m) + 11))) * hk' +
      ((k : ZMod m) + 2 * ((s : ZMod m) + 1)) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifD2 n s (by rw [hm]; simp only [FTGPU.mD2, FTGPU.aD2, FTGPU.XD2, FTGPU.bD2]; ring)

/-- **Theorem 9.12 (C), (D) in Lean, one sign** (new in v1.16.0): for every even b ≥ 4, every a ≥ 3 with
a ≡ 1 or a ≡ 2b − 1 (mod 2b), m = a² + b² and every k with bk ≡ −a (mod m), GP(m, k) has Fair Traversal. -/
theorem family_unifCD_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0) (ha3 : 3 ≤ a)
    (ha : a % (2 * b) = 1 ∨ a % (2 * b) = 2 * b - 1) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) :
    FairFamily (gpGraph m k) := by
  have hdm := Nat.div_add_mod a (2 * b)
  generalize a / (2 * b) = q at hdm
  rcases (by omega : b % 4 = 0 ∨ b % 4 = 2) with h4 | h4
  · obtain ⟨n, rfl⟩ : ∃ n, b = 4 * n + 4 := ⟨(b - 4) / 4, by omega⟩
    rcases ha with ha | ha
    · have hq : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | h
        · omega
        · exact h
      obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
      obtain rfl : a = 2 * (s + 1) * (4 * n + 4) + 1 := by
        rw [ha] at hdm; rw [← hdm]; ring
      exact family_unifC0_core m n s k hm (by exact_mod_cast hk)
    · obtain rfl : a = 8 * (q + 1) * n + 8 * q + 7 := by
        rw [ha] at hdm
        have : 2 * (4 * n + 4) - 1 = 8 * n + 7 := by omega
        rw [this] at hdm; rw [← hdm]; ring
      exact family_unifD0_core m n q k hm (by exact_mod_cast hk)
  · obtain ⟨n, rfl⟩ : ∃ n, b = 4 * n + 6 := ⟨(b - 6) / 4, by omega⟩
    rcases ha with ha | ha
    · have hq : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | h
        · omega
        · exact h
      obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
      obtain rfl : a = 2 * (s + 1) * (4 * n + 6) + 1 := by
        rw [ha] at hdm; rw [← hdm]; ring
      exact family_unifC2_core m n s k hm (by exact_mod_cast hk)
    · obtain rfl : a = 8 * (q + 1) * n + 12 * q + 11 := by
        rw [ha] at hdm
        have : 2 * (4 * n + 6) - 1 = 8 * n + 11 := by omega
        rw [this] at hdm; rw [← hdm]; ring
      exact family_unifD2_core m n q k hm (by exact_mod_cast hk)

/-- **Theorem 9.12 (C), (D), both signs** (v1.16.0): Fair Traversal for GP(a² + b², k) whenever b ≥ 4 is even,
a ≥ 3, a ≡ 1 or 2b − 1 (mod 2b) and bk ≡ ±a (mod m). With `family_unifA`, `family_unifB` (combined in
`family_unif`) this is the Fair Traversal conclusion of Theorem 9.12 for all four classes. -/
theorem family_unifCD (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0) (ha3 : 3 ≤ a)
    (ha : a % (2 * b) = 1 ∨ a % (2 * b) = 2 * b - 1) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifCD_core m a b k hb hbe ha3 ha hm hk
  · have h := family_unifCD_core m a b (-k) hb hbe ha3 ha hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- non-vacuity of the Theorem 9.12 (C), (D) wrapper (v1.16.0). (C): b = 4, a = 9 (GP(97, 22), b ≡ 0 mod 4);
b = 6, a = 13 (GP(205, 32), b ≡ 2 mod 4); b = 8, a = 17 with the other sign (GP(353, 311)); b = 10, a = 41
(a = 2·2·10 + 1, GP(1781, 174)). (D): b = 4, a = 7 (GP(65, 47)); b = 6, a = 11 (GP(157, 129)); b = 8, a = 15 with the
other sign (GP(289, 38)); b = 4, a = 15 = 2·2·4 − 1 (GP(241, 177)). -/
example : FairFamily (gpGraph 97 22) := family_unifCD 97 9 4 22 (by norm_num) (by norm_num) (by norm_num)
  (Or.inl (by norm_num)) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 205 32) := family_unifCD 205 13 6 32 (by norm_num) (by norm_num) (by norm_num)
  (Or.inl (by norm_num)) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 353 311) := family_unifCD 353 17 8 311 (by norm_num) (by norm_num) (by norm_num)
  (Or.inl (by norm_num)) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 1781 174) := family_unifCD 1781 41 10 174 (by norm_num) (by norm_num) (by norm_num)
  (Or.inl (by norm_num)) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 65 47) := family_unifCD 65 7 4 47 (by norm_num) (by norm_num) (by norm_num)
  (Or.inr (by norm_num)) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 157 129) := family_unifCD 157 11 6 129 (by norm_num) (by norm_num) (by norm_num)
  (Or.inr (by norm_num)) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 289 38) := family_unifCD 289 15 8 38 (by norm_num) (by norm_num) (by norm_num)
  (Or.inr (by norm_num)) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 241 177) := family_unifCD 241 15 4 177 (by norm_num) (by norm_num) (by norm_num)
  (Or.inr (by norm_num)) (by norm_num) (Or.inl (by norm_num))

/-- **Theorem 9.12 in Lean, all four classes** (v1.16.0): Fair Traversal for GP(a² + b², k) whenever b ≥ 4 is
even, a ≥ 3, a ≡ ±1 (mod b) and bk ≡ ±a (mod m) (the classes a ≡ b + 1, b − 1, 1, 2b − 1 (mod 2b) are
`family_unifA`, `family_unifB`, `family_unifCD`). -/
theorem family_unif (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0) (ha3 : 3 ≤ a)
    (ha : a % b = 1 ∨ a % b = b - 1) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) : FairFamily (gpGraph m k) := by
  have h2 : a % (2 * b) % b = a % b := Nat.mod_mod_of_dvd a (dvd_mul_left b 2)
  have hdm := Nat.div_add_mod (a % (2 * b)) b
  have hq : a % (2 * b) / b < 2 :=
    Nat.div_lt_of_lt_mul (by have := Nat.mod_lt a (show 0 < 2 * b by omega); linarith)
  rw [h2] at hdm
  generalize a % (2 * b) / b = q at hdm hq
  have hr : a % (2 * b) = a % b ∨ a % (2 * b) = b + a % b := by
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · left; simp only [mul_zero, zero_add] at hdm; exact hdm.symm
    · right; simp only [mul_one] at hdm; exact hdm.symm
  rcases ha with ha | ha
  · rcases hr with h | h
    · exact family_unifCD m a b k hb hbe ha3 (Or.inl (by omega)) hm hk
    · exact family_unifA m a b k hb hbe (by omega) hm hk
  · rcases hr with h | h
    · exact family_unifB m a b k hb hbe (by omega) hm hk
    · exact family_unifCD m a b k hb hbe ha3 (Or.inr (by omega)) hm hk

/-- non-vacuity of `family_unif`, one example per class: (A) GP(41, 9), (B) GP(25, 7), (C) GP(97, 22),
(D) GP(65, 47). -/
example : FairFamily (gpGraph 41 9) := family_unif 41 5 4 9 (by norm_num) (by norm_num) (by norm_num)
  (Or.inl (by norm_num)) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 25 7) := family_unif 25 3 4 7 (by norm_num) (by norm_num) (by norm_num)
  (Or.inr (by norm_num)) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 97 22) := family_unif 97 9 4 22 (by norm_num) (by norm_num) (by norm_num)
  (Or.inl (by norm_num)) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 65 47) := family_unif 65 7 4 47 (by norm_num) (by norm_num) (by norm_num)
  (Or.inr (by norm_num)) (by norm_num) (Or.inl (by norm_num))

/-- non-vacuity of the b = 12, 14 wrappers (v1.12.0). -/
example : FairFamily (gpGraph 169 70) := family_b12 169 5 70 (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 205 73) := family_b14 205 3 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- non-vacuity of the wrappers (review round 17), with the canonical representatives 1 ≤ k < m/2 where possible. -/
example : FairFamily (gpGraph 25 7) := family_b4 25 3 7 (by norm_num) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 61 11) := family_b6 61 5 11 (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 73 27) := family_b8 73 3 27 (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 109 33) := family_b10 109 3 33 (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 53 23) := prop9_6'' 53 7 23 (by norm_num) ⟨3, rfl⟩ rfl (Or.inl (by norm_num))

/-!
# Family (E) against the #339 statement (Theorem 9.13, new in v1.17.0)

b even, 3 ∤ b, b ≥ 8, a ≡ b + 3 (mod 2b), m = a² + b², bk ≡ ±a (mod m): GP(m, k) has Fair Traversal
(`FTGPU.ft_unifE2` for b ≡ 2 (mod 6), `FTGPU.ft_unifE4` for b ≡ 4 (mod 6)).
-/


/-- **Family (E), b = 6n + 8**: a = (2s + 1)b + 3, bk ≡ −a (mod m) (`FTGPU.ft_unifE2`; k ≡ (2n + 3)L + a). -/
theorem family_unifE2_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = ((2 * s + 1) * (6 * n + 8) + 3) ^ 2 + (6 * n + 8) ^ 2)
    (hk : (m : ℤ) ∣ (6 * n + 8 : ℕ) * k + ((2 * s + 1) * (6 * n + 8) + 3 : ℕ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((6 * n + 8 : ℕ) : ℤ) * k + (((2 * s + 1) * (6 * n + 8) + 3 : ℕ) : ℤ) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : ((((2 * s + 1) * (6 * n + 8) + 3) ^ 2 + (6 * n + 8) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kE2 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kE2, FTGPU.LE2, FTGPU.aE2, FTGPU.bE2]
    push_cast at hk' h0 ⊢
    linear_combination (-((2 * (n : ZMod m) + 3) * (2 * (s : ZMod m) + 1) + 1) - (2 * (n : ZMod m) + 3) *
      ((2 * (n : ZMod m) + 3) * ((6 * (n : ZMod m) + 8) + (2 * (s : ZMod m) + 1) * ((2 * (s : ZMod m) + 1) *
        (6 * (n : ZMod m) + 8) + 3)) + ((2 * (s : ZMod m) + 1) * (6 * (n : ZMod m) + 8) + 3))) * hk' +
      ((2 * (n : ZMod m) + 3) * ((2 * (n : ZMod m) + 3) * (k : ZMod m) +
        (2 * (n : ZMod m) + 3) * (2 * (s : ZMod m) + 1) + 1)) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifE2 n s (by rw [hm]; simp only [FTGPU.mE2, FTGPU.aE2, FTGPU.bE2])

/-- **Family (E), b = 6n + 10**: a = (2s + 1)b + 3, bk ≡ −a (mod m) (`FTGPU.ft_unifE4`; k ≡ (4n + 7)L + 2a). -/
theorem family_unifE4_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = ((2 * s + 1) * (6 * n + 10) + 3) ^ 2 + (6 * n + 10) ^ 2)
    (hk : (m : ℤ) ∣ (6 * n + 10 : ℕ) * k + ((2 * s + 1) * (6 * n + 10) + 3 : ℕ)) :
    FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((6 * n + 10 : ℕ) : ℤ) * k + (((2 * s + 1) * (6 * n + 10) + 3 : ℕ) : ℤ) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : ((((2 * s + 1) * (6 * n + 10) + 3) ^ 2 + (6 * n + 10) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kE4 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kE4, FTGPU.LE4, FTGPU.aE4, FTGPU.bE4]
    push_cast at hk' h0 ⊢
    linear_combination (1 + (2 * (n : ZMod m) + 3) * (2 * (s : ZMod m) + 1) + (2 * (n : ZMod m) + 3) *
      ((4 * (n : ZMod m) + 7) * ((6 * (n : ZMod m) + 10) + (2 * (s : ZMod m) + 1) * ((2 * (s : ZMod m) + 1) *
        (6 * (n : ZMod m) + 10) + 3)) + 2 * ((2 * (s : ZMod m) + 1) * (6 * (n : ZMod m) + 10) + 3))) * hk' +
      (-(4 * (n : ZMod m) + 7) * ((2 * (n : ZMod m) + 3) * (k : ZMod m) + 1 +
        (2 * (n : ZMod m) + 3) * (2 * (s : ZMod m) + 1))) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifE4 n s (by rw [hm]; simp only [FTGPU.mE4, FTGPU.aE4, FTGPU.bE4])

/-- **Family (E) in Lean**: for every even b ≥ 8 with 3 ∤ b, every a ≡ b + 3 (mod 2b), m = a² + b² and every k
with bk ≡ −a (mod m), GP(m, k) has Fair Traversal. -/
theorem family_unifE_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = b + 3) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) :
    FairFamily (gpGraph m k) := by
  obtain ⟨s, hs⟩ : ∃ s, a = (2 * s + 1) * b + 3 := by
    have h := Nat.div_add_mod a (2 * b)
    rw [ha] at h
    exact ⟨a / (2 * b), by linarith⟩
  subst hs
  rcases (by omega : b % 6 = 2 ∨ b % 6 = 4) with h6 | h6
  · obtain ⟨n, rfl⟩ : ∃ n, b = 6 * n + 8 := ⟨(b - 8) / 6, by omega⟩
    exact family_unifE2_core m n s k hm hk
  · obtain ⟨n, rfl⟩ : ∃ n, b = 6 * n + 10 := ⟨(b - 10) / 6, by omega⟩
    exact family_unifE4_core m n s k hm hk

/-- **Family (E), both signs**: Fair Traversal for GP(a² + b², k) whenever b ≥ 8 is even, 3 ∤ b,
a ≡ b + 3 (mod 2b) and bk ≡ ±a (mod m). -/
theorem family_unifE (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = b + 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifE_core m a b k hb hbe hb3 hb8 ha hm hk
  · have h := family_unifE_core m a b (-k) hb hbe hb3 hb8 ha hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- non-vacuity: (a, b) = (11, 8) GP(185, 68); (13, 10) GP(269, 187); (17, 14) with the other sign GP(485, 313). -/
example : FairFamily (gpGraph 185 68) := family_unifE 185 11 8 68 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 269 187) := family_unifE 269 13 10 187 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 485 313) := family_unifE 485 17 14 313 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))



/-!
# Theorem 9.13 (F) in the `FairFamily (gpGraph m k)` form (new in v1.17.0)
-/


/-- **Theorem 9.13 (F) in Lean, one sign**: for every even b ≥ 8 with 3 ∤ b, every a ≡ b − 3 (mod 2b),
m = a² + b² and every k with bk ≡ −a (mod m), GP(m, k) has Fair Traversal (`FTGPU.ft_unifF_core`). -/
theorem family_unifF_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 8 ≤ b) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (ha : a % (2 * b) = b - 3) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  exact FTGPU.ft_unifF_core a b k hb hbe hb3 ha hm hk

/-- **Theorem 9.13 (F), both signs**: Fair Traversal for GP(a² + b², k) whenever b ≥ 8 is even, 3 ∤ b,
a ≡ b − 3 (mod 2b) and bk ≡ ±a (mod m). -/
theorem family_unifF (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 8 ≤ b) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (ha : a % (2 * b) = b - 3) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifF_core m a b k hb hbe hb3 ha hm hk
  · have h := family_unifF_core m a b (-k) hb hbe hb3 ha hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- non-vacuity: b = 8, a = 5 (GP(89, 55), 8·55 ≡ −5); b = 10, a = 7 (GP(149, 44)); b = 8, a = 21 with the
other sign (GP(505, 192)); b = 14, a = 39 (GP(1717, 1101)). -/
example : FairFamily (gpGraph 89 55) := family_unifF 89 5 8 55 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 149 44) := family_unifF 149 7 10 44 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 505 192) := family_unifF 505 21 8 192 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 1717 1101) := family_unifF 1717 39 14 1101 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))



/-!
# Families (T1), (T2) in the `FairFamily (gpGraph m k)` form (Theorem 9.13, new in v1.17.0)

* (T1) b ≥ 8, b ≡ 2 (mod 6), a ≡ (b + 1)/3 (mod 2b) (`FTGPU.ft_unifT1_core`);
* (T2) b ≥ 18, b ≡ 0 (mod 6), gcd((b − 3)/3, b) = 1, a ≡ (b − 3)/3 (mod 2b) (`FTGPU.ft_unifT2_core`);

m = a² + b², bk ≡ ±a (mod m): GP(m, k) has Fair Traversal.
-/


/-- **Family (T1) in Lean, one sign**: for every b ≥ 8 with b ≡ 2 (mod 6), every a ≡ (b + 1)/3 (mod 2b),
m = a² + b² and every k with bk ≡ −a (mod m), GP(m, k) has Fair Traversal (`FTGPU.ft_unifT1_core`). -/
theorem family_unifT1_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 8 ≤ b) (hb6 : b % 6 = 2)
    (ha : a % (2 * b) = (b + 1) / 3) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) :
    FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  exact FTGPU.ft_unifT1_core a b k hb hb6 ha hm hk

/-- **Family (T1), both signs**: Fair Traversal for GP(a² + b², k) whenever b ≥ 8, b ≡ 2 (mod 6),
a ≡ (b + 1)/3 (mod 2b) and bk ≡ ±a (mod m). -/
theorem family_unifT1 (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 8 ≤ b) (hb6 : b % 6 = 2)
    (ha : a % (2 * b) = (b + 1) / 3) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifT1_core m a b k hb hb6 ha hm hk
  · have h := family_unifT1_core m a b (-k) hb hb6 ha hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- **Family (T2) in Lean, one sign**: for every b ≥ 18 with b ≡ 0 (mod 6) and gcd((b − 3)/3, b) = 1, every
a ≡ (b − 3)/3 (mod 2b), m = a² + b² and every k with bk ≡ −a (mod m), GP(m, k) has Fair Traversal
(`FTGPU.ft_unifT2_core`). -/
theorem family_unifT2_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 18 ≤ b) (hb6 : b % 6 = 0)
    (hcop : Nat.gcd ((b - 3) / 3) b = 1) (ha : a % (2 * b) = (b - 3) / 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  exact FTGPU.ft_unifT2_core a b k hb hb6 hcop ha hm hk

/-- **Family (T2), both signs**: Fair Traversal for GP(a² + b², k) whenever b ≥ 18, b ≡ 0 (mod 6),
gcd((b − 3)/3, b) = 1, a ≡ (b − 3)/3 (mod 2b) and bk ≡ ±a (mod m). -/
theorem family_unifT2 (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 18 ≤ b) (hb6 : b % 6 = 0)
    (hcop : Nat.gcd ((b - 3) / 3) b = 1) (ha : a % (2 * b) = (b - 3) / 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifT2_core m a b k hb hb6 hcop ha hm hk
  · have h := family_unifT2_core m a b (-k) hb hb6 hcop ha hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- non-vacuity (T1): b = 8, a = 3 (GP(73, 27)); b = 14, a = 5 (GP(221, 47)); b = 8, a = 19 (GP(425, 157));
b = 14, a = 5 with the other sign (GP(221, 174)). -/
example : FairFamily (gpGraph 73 27) := family_unifT1 73 3 8 27 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 221 47) := family_unifT1 221 5 14 47 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 425 157) := family_unifT1 425 19 8 157 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 221 174) := family_unifT1 221 5 14 174 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (Or.inr (by norm_num))

/-- non-vacuity (T2): b = 18, a = 5 (GP(349, 213)); b = 24, a = 7 (GP(625, 182)); b = 18, a = 41 with the
other sign (GP(2005, 782)). -/
example : FairFamily (gpGraph 349 213) := family_unifT2 349 5 18 213 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 625 182) := family_unifT2 625 7 24 182 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 2005 782) := family_unifT2 2005 41 18 782 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))



/-!
# Family (J) against the #339 statement (new in v1.18.0)

b even, 3 ∤ b, b ≥ 8, a ≡ 2b − 3 (mod 2b), m = a² + b², bk ≡ ±a (mod m): GP(m, k) has Fair Traversal
(`FTGPU.ft_unifJ8`, `ft_unifJ10`, `ft_unifJ14`, `ft_unifJ16` for b ≡ 8, 10, 2, 4 (mod 12)).
-/


/-- **Family (J), b = 12n + 8**: a = (2s + 2)b − 3, bk ≡ −a (mod m) (`FTGPU.ft_unifJ8`). -/
theorem family_unifJ8_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = (2 * s * (12 * n + 8) + 24 * n + 13) ^ 2 + (12 * n + 8) ^ 2)
    (hk : (m : ℤ) ∣ (12 * n + 8 : ℕ) * k + ((2 * s * (12 * n + 8) + 24 * n + 13 : ℕ) : ℤ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((12 * n + 8 : ℕ) : ℤ) * k + (((2 * s * (12 * n + 8) + 24 * n + 13 : ℕ) : ℤ)) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * s * (12 * n + 8) + 24 * n + 13) ^ 2 + (12 * n + 8) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kJ8 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kJ8, FTGPU.KJ8, FTGPU.NJ8, FTGPU.hJ8, FTGPU.LJ8, FTGPU.aJ8, FTGPU.GpJ8, FTGPU.ApJ8]
    push_cast at hk' h0 ⊢
    linear_combination (-9216*(n : ZMod m)^3*(s : ZMod m)^3 - 26112*(n : ZMod m)^3*(s : ZMod m)^2 - 26880*(n : ZMod m)^3*(s : ZMod m) - 9600*(n : ZMod m)^3 - 18048*(n : ZMod m)^2*(s : ZMod m)^3 - 47552*(n : ZMod m)^2*(s : ZMod m)^2 - 45856*(n : ZMod m)^2*(s : ZMod m) - 15280*(n : ZMod m)^2 - 11776*(n : ZMod m)*(s : ZMod m)^3 - 28688*(n : ZMod m)*(s : ZMod m)^2 - 25952*(n : ZMod m)*(s : ZMod m) - 8100*(n : ZMod m) - 2560*(s : ZMod m)^3 - 5728*(s : ZMod m)^2 - 4878*(s : ZMod m) - 1427) * hk' + (192*(k : ZMod m)*(n : ZMod m)^2*(s : ZMod m) + 160*(k : ZMod m)*(n : ZMod m)^2 + 248*(k : ZMod m)*(n : ZMod m)*(s : ZMod m) + 180*(k : ZMod m)*(n : ZMod m) + 80*(k : ZMod m)*(s : ZMod m) + 49*(k : ZMod m) + 384*(n : ZMod m)^2*(s : ZMod m)^2 + 704*(n : ZMod m)^2*(s : ZMod m) + 320*(n : ZMod m)^2 + 496*(n : ZMod m)*(s : ZMod m)^2 + 808*(n : ZMod m)*(s : ZMod m) + 320*(n : ZMod m) + 160*(s : ZMod m)^2 + 228*(s : ZMod m) + 79) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifJ8 n s (by rw [hm]; simp only [FTGPU.mJ8, FTGPU.aJ8, FTGPU.ApJ8, FTGPU.bJ8]; ring)

/-- **Family (J), b = 12n + 10**: a = (2s + 2)b − 3, bk ≡ −a (mod m) (`FTGPU.ft_unifJ10`). -/
theorem family_unifJ10_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = (2 * s * (12 * n + 10) + 24 * n + 17) ^ 2 + (12 * n + 10) ^ 2)
    (hk : (m : ℤ) ∣ (12 * n + 10 : ℕ) * k + ((2 * s * (12 * n + 10) + 24 * n + 17 : ℕ) : ℤ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((12 * n + 10 : ℕ) : ℤ) * k + (((2 * s * (12 * n + 10) + 24 * n + 17 : ℕ) : ℤ)) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * s * (12 * n + 10) + 24 * n + 17) ^ 2 + (12 * n + 10) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kJ10 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kJ10, FTGPU.KJ10, FTGPU.NJ10, FTGPU.hJ10, FTGPU.LJ10, FTGPU.aJ10, FTGPU.GpJ10, FTGPU.ApJ10]
    push_cast at hk' h0 ⊢
    linear_combination (-9216*(n : ZMod m)^3*(s : ZMod m)^3 - 26112*(n : ZMod m)^3*(s : ZMod m)^2 - 26880*(n : ZMod m)^3*(s : ZMod m) - 9600*(n : ZMod m)^3 - 22272*(n : ZMod m)^2*(s : ZMod m)^3 - 59584*(n : ZMod m)^2*(s : ZMod m)^2 - 58304*(n : ZMod m)^2*(s : ZMod m) - 19760*(n : ZMod m)^2 - 17920*(n : ZMod m)*(s : ZMod m)^3 - 45104*(n : ZMod m)*(s : ZMod m)^2 - 41984*(n : ZMod m)*(s : ZMod m) - 13524*(n : ZMod m) - 4800*(s : ZMod m)^3 - 11320*(s : ZMod m)^2 - 10040*(s : ZMod m) - 3073) * hk' + (192*(k : ZMod m)*(n : ZMod m)^2*(s : ZMod m) + 160*(k : ZMod m)*(n : ZMod m)^2 + 304*(k : ZMod m)*(n : ZMod m)*(s : ZMod m) + 228*(k : ZMod m)*(n : ZMod m) + 120*(k : ZMod m)*(s : ZMod m) + 79*(k : ZMod m) + 384*(n : ZMod m)^2*(s : ZMod m)^2 + 704*(n : ZMod m)^2*(s : ZMod m) + 320*(n : ZMod m)^2 + 608*(n : ZMod m)*(s : ZMod m)^2 + 1016*(n : ZMod m)*(s : ZMod m) + 416*(n : ZMod m) + 240*(s : ZMod m)^2 + 362*(s : ZMod m) + 134) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifJ10 n s (by rw [hm]; simp only [FTGPU.mJ10, FTGPU.aJ10, FTGPU.ApJ10, FTGPU.bJ10]; ring)

/-- **Family (J), b = 12n + 14**: a = (2s + 2)b − 3, bk ≡ −a (mod m) (`FTGPU.ft_unifJ14`). -/
theorem family_unifJ14_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = (2 * s * (12 * n + 14) + 24 * n + 25) ^ 2 + (12 * n + 14) ^ 2)
    (hk : (m : ℤ) ∣ (12 * n + 14 : ℕ) * k + ((2 * s * (12 * n + 14) + 24 * n + 25 : ℕ) : ℤ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((12 * n + 14 : ℕ) : ℤ) * k + (((2 * s * (12 * n + 14) + 24 * n + 25 : ℕ) : ℤ)) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * s * (12 * n + 14) + 24 * n + 25) ^ 2 + (12 * n + 14) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kJ14 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kJ14, FTGPU.KJ14, FTGPU.NJ14, FTGPU.hJ14, FTGPU.LJ14, FTGPU.aJ14, FTGPU.GpJ14, FTGPU.ApJ14]
    push_cast at hk' h0 ⊢
    linear_combination (-9216*(n : ZMod m)^3*(s : ZMod m)^3 - 26112*(n : ZMod m)^3*(s : ZMod m)^2 - 26880*(n : ZMod m)^3*(s : ZMod m) - 9600*(n : ZMod m)^3 - 31872*(n : ZMod m)^2*(s : ZMod m)^3 - 86720*(n : ZMod m)^2*(s : ZMod m)^2 - 86176*(n : ZMod m)^2*(s : ZMod m) - 29680*(n : ZMod m)^2 - 36736*(n : ZMod m)*(s : ZMod m)^3 - 95824*(n : ZMod m)*(s : ZMod m)^2 - 91968*(n : ZMod m)*(s : ZMod m) - 30580*(n : ZMod m) - 14112*(s : ZMod m)^3 - 35224*(s : ZMod m)^2 - 32678*(s : ZMod m) - 10497) * hk' + (192*(k : ZMod m)*(n : ZMod m)^2*(s : ZMod m) + 160*(k : ZMod m)*(n : ZMod m)^2 + 440*(k : ZMod m)*(n : ZMod m)*(s : ZMod m) + 340*(k : ZMod m)*(n : ZMod m) + 252*(k : ZMod m)*(s : ZMod m) + 179*(k : ZMod m) + 384*(n : ZMod m)^2*(s : ZMod m)^2 + 704*(n : ZMod m)^2*(s : ZMod m) + 320*(n : ZMod m)^2 + 880*(n : ZMod m)*(s : ZMod m)^2 + 1512*(n : ZMod m)*(s : ZMod m) + 640*(n : ZMod m) + 504*(s : ZMod m)^2 + 808*(s : ZMod m) + 319) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifJ14 n s (by rw [hm]; simp only [FTGPU.mJ14, FTGPU.aJ14, FTGPU.ApJ14, FTGPU.bJ14]; ring)

/-- **Family (J), b = 12n + 16**: a = (2s + 2)b − 3, bk ≡ −a (mod m) (`FTGPU.ft_unifJ16`). -/
theorem family_unifJ16_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = (2 * s * (12 * n + 16) + 24 * n + 29) ^ 2 + (12 * n + 16) ^ 2)
    (hk : (m : ℤ) ∣ (12 * n + 16 : ℕ) * k + ((2 * s * (12 * n + 16) + 24 * n + 29 : ℕ) : ℤ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((12 * n + 16 : ℕ) : ℤ) * k + (((2 * s * (12 * n + 16) + 24 * n + 29 : ℕ) : ℤ)) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * s * (12 * n + 16) + 24 * n + 29) ^ 2 + (12 * n + 16) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kJ16 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kJ16, FTGPU.KJ16, FTGPU.NJ16, FTGPU.hJ16, FTGPU.LJ16, FTGPU.aJ16, FTGPU.GpJ16, FTGPU.ApJ16]
    push_cast at hk' h0 ⊢
    linear_combination (-9216*(n : ZMod m)^3*(s : ZMod m)^3 - 26112*(n : ZMod m)^3*(s : ZMod m)^2 - 26880*(n : ZMod m)^3*(s : ZMod m) - 9600*(n : ZMod m)^3 - 36096*(n : ZMod m)^2*(s : ZMod m)^3 - 98752*(n : ZMod m)^2*(s : ZMod m)^2 - 98624*(n : ZMod m)^2*(s : ZMod m) - 34160*(n : ZMod m)^2 - 47104*(n : ZMod m)*(s : ZMod m)^3 - 124272*(n : ZMod m)*(s : ZMod m)^2 - 120448*(n : ZMod m)*(s : ZMod m) - 40484*(n : ZMod m) - 20480*(s : ZMod m)^3 - 52032*(s : ZMod m)^2 - 48968*(s : ZMod m) - 15975) * hk' + (192*(k : ZMod m)*(n : ZMod m)^2*(s : ZMod m) + 160*(k : ZMod m)*(n : ZMod m)^2 + 496*(k : ZMod m)*(n : ZMod m)*(s : ZMod m) + 388*(k : ZMod m)*(n : ZMod m) + 320*(k : ZMod m)*(s : ZMod m) + 233*(k : ZMod m) + 384*(n : ZMod m)^2*(s : ZMod m)^2 + 704*(n : ZMod m)^2*(s : ZMod m) + 320*(n : ZMod m)^2 + 992*(n : ZMod m)*(s : ZMod m)^2 + 1720*(n : ZMod m)*(s : ZMod m) + 736*(n : ZMod m) + 640*(s : ZMod m)^2 + 1046*(s : ZMod m) + 422) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifJ16 n s (by rw [hm]; simp only [FTGPU.mJ16, FTGPU.aJ16, FTGPU.ApJ16, FTGPU.bJ16]; ring)

/-- **Family (J) in Lean**: for every even b ≥ 8 with 3 ∤ b, every a ≡ 2b − 3 (mod 2b), m = a² + b² and every k
with bk ≡ −a (mod m), GP(m, k) has Fair Traversal. -/
theorem family_unifJ_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = 2 * b - 3) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) :
    FairFamily (gpGraph m k) := by
  obtain ⟨s, hs⟩ : ∃ s, a = 2 * s * b + (2 * b - 3) := by
    have h := Nat.div_add_mod a (2 * b)
    rw [ha] at h
    exact ⟨a / (2 * b), by rw [show 2 * (a / (2 * b)) * b = 2 * b * (a / (2 * b)) by ring]; omega⟩
  subst hs
  rcases (by omega : b % 12 = 8 ∨ b % 12 = 10 ∨ b % 12 = 2 ∨ b % 12 = 4) with h | h | h | h
  · obtain ⟨n, rfl⟩ : ∃ n, b = 12 * n + 8 := ⟨(b - 8) / 12, by omega⟩
    exact family_unifJ8_core m n s k (by rw [hm]; congr 2; omega) (by convert hk using 2; push_cast; omega)
  · obtain ⟨n, rfl⟩ : ∃ n, b = 12 * n + 10 := ⟨(b - 10) / 12, by omega⟩
    exact family_unifJ10_core m n s k (by rw [hm]; congr 2; omega) (by convert hk using 2; push_cast; omega)
  · obtain ⟨n, rfl⟩ : ∃ n, b = 12 * n + 14 := ⟨(b - 14) / 12, by omega⟩
    exact family_unifJ14_core m n s k (by rw [hm]; congr 2; omega) (by convert hk using 2; push_cast; omega)
  · obtain ⟨n, rfl⟩ : ∃ n, b = 12 * n + 16 := ⟨(b - 16) / 12, by omega⟩
    exact family_unifJ16_core m n s k (by rw [hm]; congr 2; omega) (by convert hk using 2; push_cast; omega)

/-- **Family (J), both signs**: Fair Traversal for GP(a² + b², k) whenever b ≥ 8 is even, 3 ∤ b,
a ≡ 2b − 3 (mod 2b) and bk ≡ ±a (mod m). -/
theorem family_unifJ (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = 2 * b - 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifJ_core m a b k hbe hb3 hb8 ha hm hk
  · have h := family_unifJ_core m a b (-k) hbe hb3 hb8 ha hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- non-vacuity -/
example : FairFamily (gpGraph 233 144) := family_unifJ 233 13 8 144 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 389 274) := family_unifJ 389 17 10 274 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 821 526) := family_unifJ 821 25 14 526 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 1097 341) := family_unifJ 1097 29 16 341 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (Or.inl (by norm_num))



/-!
# Family (K) against the #339 statement (new in v1.18.0)

b even, 3 ∤ b, b ≥ 8, a ≡ 3 (mod 2b), a > 3, m = a² + b², bk ≡ ±a (mod m): GP(m, k) has Fair Traversal
(`FTGPU.ft_unifK8`, `ft_unifK10`, `ft_unifK14`, `ft_unifK16` for b ≡ 8, 10, 2, 4 (mod 12)). The case a = 3 is not
covered here: for b ≡ 8 (mod 12) the prescribed (K) ends fail at a = 3 (not a counterexample to Fair
Traversal: GP(73, 27), a = 3, b = 8, is `family_unifT1` above); for the other residues a = 3 is a paper proof.
-/


/-- **Family (K), b = 12n + 8**: a = 2(s + 1)b + 3, bk ≡ −a (mod m) (`FTGPU.ft_unifK8`). -/
theorem family_unifK8_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = (2 * (s + 1) * (12 * n + 8) + 3) ^ 2 + (12 * n + 8) ^ 2)
    (hk : (m : ℤ) ∣ (12 * n + 8 : ℕ) * k + ((2 * (s + 1) * (12 * n + 8) + 3 : ℕ) : ℤ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((12 * n + 8 : ℕ) : ℤ) * k + (((2 * (s + 1) * (12 * n + 8) + 3 : ℕ) : ℤ)) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * (s + 1) * (12 * n + 8) + 3) ^ 2 + (12 * n + 8) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kK8 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kK8, FTGPU.KK8, FTGPU.NK8, FTGPU.hK8, FTGPU.LK8, FTGPU.aK8, FTGPU.GpK8, FTGPU.ApK8]
    push_cast at hk' h0 ⊢
    linear_combination (-768*(n : ZMod m)^3*(s : ZMod m)^2 - 1536*(n : ZMod m)^3*(s : ZMod m) - 960*(n : ZMod m)^3 - 1664*(n : ZMod m)^2*(s : ZMod m)^2 - 3520*(n : ZMod m)^2*(s : ZMod m) - 2272*(n : ZMod m)^2 - 1200*(n : ZMod m)*(s : ZMod m)^2 - 2688*(n : ZMod m)*(s : ZMod m) - 1800*(n : ZMod m) - 288*(s : ZMod m)^2 - 684*(s : ZMod m) - 478) * hk' + (16*(k : ZMod m)*(n : ZMod m)^2 + 24*(k : ZMod m)*(n : ZMod m) + 9*(k : ZMod m) + 32*(n : ZMod m)^2*(s : ZMod m) + 32*(n : ZMod m)^2 + 48*(n : ZMod m)*(s : ZMod m) + 52*(n : ZMod m) + 18*(s : ZMod m) + 21) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifK8 n s (by rw [hm]; simp only [FTGPU.mK8, FTGPU.aK8, FTGPU.ApK8, FTGPU.bK8]; ring)

/-- **Family (K), b = 12n + 10**: a = 2(s + 1)b + 3, bk ≡ −a (mod m) (`FTGPU.ft_unifK10`). -/
theorem family_unifK10_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = (2 * (s + 1) * (12 * n + 10) + 3) ^ 2 + (12 * n + 10) ^ 2)
    (hk : (m : ℤ) ∣ (12 * n + 10 : ℕ) * k + ((2 * (s + 1) * (12 * n + 10) + 3 : ℕ) : ℤ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((12 * n + 10 : ℕ) : ℤ) * k + (((2 * (s + 1) * (12 * n + 10) + 3 : ℕ) : ℤ)) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * (s + 1) * (12 * n + 10) + 3) ^ 2 + (12 * n + 10) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kK10 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kK10, FTGPU.KK10, FTGPU.NK10, FTGPU.hK10, FTGPU.LK10, FTGPU.aK10, FTGPU.GpK10, FTGPU.ApK10]
    push_cast at hk' h0 ⊢
    linear_combination (1536*(n : ZMod m)^3*(s : ZMod m)^2 + 3072*(n : ZMod m)^3*(s : ZMod m) + 1920*(n : ZMod m)^3 + 3776*(n : ZMod m)^2*(s : ZMod m)^2 + 7936*(n : ZMod m)^2*(s : ZMod m) + 5104*(n : ZMod m)^2 + 3088*(n : ZMod m)*(s : ZMod m)^2 + 6800*(n : ZMod m)*(s : ZMod m) + 4508*(n : ZMod m) + 840*(s : ZMod m)^2 + 1932*(s : ZMod m) + 1321) * hk' + (-32*(k : ZMod m)*(n : ZMod m)^2 - 52*(k : ZMod m)*(n : ZMod m) - 21*(k : ZMod m) - 64*(n : ZMod m)^2*(s : ZMod m) - 64*(n : ZMod m)^2 - 104*(n : ZMod m)*(s : ZMod m) - 112*(n : ZMod m) - 42*(s : ZMod m) - 49) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifK10 n s (by rw [hm]; simp only [FTGPU.mK10, FTGPU.aK10, FTGPU.ApK10, FTGPU.bK10]; ring)

/-- **Family (K), b = 12n + 14**: a = 2(s + 1)b + 3, bk ≡ −a (mod m) (`FTGPU.ft_unifK14`). -/
theorem family_unifK14_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = (2 * (s + 1) * (12 * n + 14) + 3) ^ 2 + (12 * n + 14) ^ 2)
    (hk : (m : ℤ) ∣ (12 * n + 14 : ℕ) * k + ((2 * (s + 1) * (12 * n + 14) + 3 : ℕ) : ℤ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((12 * n + 14 : ℕ) : ℤ) * k + (((2 * (s + 1) * (12 * n + 14) + 3 : ℕ) : ℤ)) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * (s + 1) * (12 * n + 14) + 3) ^ 2 + (12 * n + 14) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kK14 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kK14, FTGPU.KK14, FTGPU.NK14, FTGPU.hK14, FTGPU.LK14, FTGPU.aK14, FTGPU.GpK14, FTGPU.ApK14]
    push_cast at hk' h0 ⊢
    linear_combination (-768*(n : ZMod m)^3*(s : ZMod m)^2 - 1536*(n : ZMod m)^3*(s : ZMod m) - 960*(n : ZMod m)^3 - 2816*(n : ZMod m)^2*(s : ZMod m)^2 - 5824*(n : ZMod m)^2*(s : ZMod m) - 3712*(n : ZMod m)^2 - 3440*(n : ZMod m)*(s : ZMod m)^2 - 7360*(n : ZMod m)*(s : ZMod m) - 4792*(n : ZMod m) - 1400*(s : ZMod m)^2 - 3100*(s : ZMod m) - 2066) * hk' + (16*(k : ZMod m)*(n : ZMod m)^2 + 40*(k : ZMod m)*(n : ZMod m) + 25*(k : ZMod m) + 32*(n : ZMod m)^2*(s : ZMod m) + 32*(n : ZMod m)^2 + 80*(n : ZMod m)*(s : ZMod m) + 84*(n : ZMod m) + 50*(s : ZMod m) + 55) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifK14 n s (by rw [hm]; simp only [FTGPU.mK14, FTGPU.aK14, FTGPU.ApK14, FTGPU.bK14]; ring)

/-- **Family (K), b = 12n + 16**: a = 2(s + 1)b + 3, bk ≡ −a (mod m) (`FTGPU.ft_unifK16`). -/
theorem family_unifK16_core (m : ℕ) [NeZero m] (n s : ℕ) (k : ℤ)
    (hm : m = (2 * (s + 1) * (12 * n + 16) + 3) ^ 2 + (12 * n + 16) ^ 2)
    (hk : (m : ℤ) ∣ (12 * n + 16 : ℕ) * k + ((2 * (s + 1) * (12 * n + 16) + 3 : ℕ) : ℤ)) : FairFamily (gpGraph m k) := by
  rw [gpGraph_eq]
  have hk' : ((((12 * n + 16 : ℕ) : ℤ) * k + (((2 * (s + 1) * (12 * n + 16) + 3 : ℕ) : ℤ)) : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk
  have h0 : (((2 * (s + 1) * (12 * n + 16) + 3) ^ 2 + (12 * n + 16) ^ 2 : ℕ) : ZMod m) = 0 := by
    rw [← hm]; exact ZMod.natCast_self m
  have hkm : ((k : ℤ) : ZMod m) = (((FTGPU.kK16 n s : ℕ) : ℤ) : ZMod m) := by
    simp only [FTGPU.kK16, FTGPU.KK16, FTGPU.NK16, FTGPU.hK16, FTGPU.LK16, FTGPU.aK16, FTGPU.GpK16, FTGPU.ApK16]
    push_cast at hk' h0 ⊢
    linear_combination (1536*(n : ZMod m)^3*(s : ZMod m)^2 + 3072*(n : ZMod m)^3*(s : ZMod m) + 1920*(n : ZMod m)^3 + 6080*(n : ZMod m)^2*(s : ZMod m)^2 + 12544*(n : ZMod m)^2*(s : ZMod m) + 7984*(n : ZMod m)^2 + 8016*(n : ZMod m)*(s : ZMod m)^2 + 17040*(n : ZMod m)*(s : ZMod m) + 11052*(n : ZMod m) + 3520*(s : ZMod m)^2 + 7700*(s : ZMod m) + 5091) * hk' + (-32*(k : ZMod m)*(n : ZMod m)^2 - 84*(k : ZMod m)*(n : ZMod m) - 55*(k : ZMod m) - 64*(n : ZMod m)^2*(s : ZMod m) - 64*(n : ZMod m)^2 - 168*(n : ZMod m)*(s : ZMod m) - 176*(n : ZMod m) - 110*(s : ZMod m) - 121) * h0
  rw [gp_cast m k _ hkm]
  exact FTGPU.ft_unifK16 n s (by rw [hm]; simp only [FTGPU.mK16, FTGPU.aK16, FTGPU.ApK16, FTGPU.bK16]; ring)

/-- **Family (K) in Lean**: for every even b ≥ 8 with 3 ∤ b, every a ≡ 3 (mod 2b) with a > 3, m = a² + b² and
every k with bk ≡ −a (mod m), GP(m, k) has Fair Traversal. -/
theorem family_unifK_core (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = 3) (ha3 : 3 < a) (hm : m = a ^ 2 + b ^ 2) (hk : (m : ℤ) ∣ b * k + a) :
    FairFamily (gpGraph m k) := by
  have hq : a / (2 * b) ≠ 0 := by
    intro h0; have := Nat.div_add_mod a (2 * b); rw [h0, ha] at this; omega
  obtain ⟨s, hs'⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  have h := Nat.div_add_mod a (2 * b)
  rw [ha, hs'] at h
  obtain rfl : a = 2 * (s + 1) * b + 3 := by rw [← h]; ring
  rcases (by omega : b % 12 = 8 ∨ b % 12 = 10 ∨ b % 12 = 2 ∨ b % 12 = 4) with h | h | h | h
  · obtain ⟨n, rfl⟩ : ∃ n, b = 12 * n + 8 := ⟨(b - 8) / 12, by omega⟩
    exact family_unifK8_core m n s k (by rw [hm] <;> ring) (by convert hk using 2 <;> push_cast <;> ring)
  · obtain ⟨n, rfl⟩ : ∃ n, b = 12 * n + 10 := ⟨(b - 10) / 12, by omega⟩
    exact family_unifK10_core m n s k (by rw [hm] <;> ring) (by convert hk using 2 <;> push_cast <;> ring)
  · obtain ⟨n, rfl⟩ : ∃ n, b = 12 * n + 14 := ⟨(b - 14) / 12, by omega⟩
    exact family_unifK14_core m n s k (by rw [hm] <;> ring) (by convert hk using 2 <;> push_cast <;> ring)
  · obtain ⟨n, rfl⟩ : ∃ n, b = 12 * n + 16 := ⟨(b - 16) / 12, by omega⟩
    exact family_unifK16_core m n s k (by rw [hm] <;> ring) (by convert hk using 2 <;> push_cast <;> ring)

/-- **Family (K), both signs**: Fair Traversal for GP(a² + b², k) whenever b ≥ 8 is even, 3 ∤ b,
a ≡ 3 (mod 2b), a > 3 and bk ≡ ±a (mod m). -/
theorem family_unifK (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = 3) (ha3 : 3 < a) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) : FairFamily (gpGraph m k) := by
  rcases hk with hk | hk
  · exact family_unifK_core m a b k hbe hb3 hb8 ha ha3 hm hk
  · have h := family_unifK_core m a b (-k) hbe hb3 hb8 ha ha3 hm (by
      rw [show (b : ℤ) * -k + a = -(b * k - a) by ring]; exact (dvd_neg).2 hk)
    rw [gpGraph_eq] at h ⊢
    rwa [FTGP102.gp_neg m k (-k) (by push_cast; ring)] at h

/-- non-vacuity -/
example : FairFamily (gpGraph 1289 479) := family_unifK 1289 35 8 479 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 1949 589) := family_unifK 1949 43 10 589 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))
example : FairFamily (gpGraph 3677 1309) := family_unifK 3677 59 14 1309 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
example : FairFamily (gpGraph 4745 3258) := family_unifK 4745 67 16 3258 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))

end FTCheck
