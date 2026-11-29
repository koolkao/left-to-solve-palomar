/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
Ported from github.com/koolkao/gillibert-fair-traversal-abelian (v1.18.0, commit
83cd7f03e4e65f6dc8d8a5129acd3402f8efe239) to Lean v4.36.0 and the module system.
-/
module

public import FairTraversal.FTGPNeg

/-!
# Fair Traversal certificates in the open case k² ≡ −1 (mod m), m odd (new in v1.8.0)

`ft_of_path`: for any m ≥ 3 with k² ≡ −1, one Hamiltonian path (given as a vertex list, adjacency checked by a Boolean
test) with `3 · sc ≥ 2m − 1` side changes (spokes) gives the #339 conclusion: it is mixed with the one-spoke low path
by `FTGPN.assemble2` (multiplicities 2(m − 2) and 3s + 1 − 2m). Explicit certificates (checked by `decide`) follow: every graph GP(m, k) with k² ≡ −1, m odd, m < 150 (24 graphs, one
k per graph up to k ↔ −k), with paths from `code/gp/certify.py` (Propositions 9.4, 9.5, the one-rim-run scheme, or
depth-first search).
-/

@[expose] public section


open Finset

namespace FTGPC
open FTGP FTGPN

section Generic
variable {m : ℕ} [NeZero m] {k : ℤ}

/-- a Boolean adjacency test for GP(m, k) -/
def stepB (m : ℕ) (k : ℤ) (u v : ZMod m × Bool) : Bool :=
  (!u.2 && !v.2 && (v.1 == u.1 + 1 || u.1 == v.1 + 1)) ||
    (u.2 && v.2 && (v.1 == u.1 + (k : ZMod m) || u.1 == v.1 + (k : ZMod m))) || (u.1 == v.1 && u.2 != v.2)

omit [NeZero m] in
lemma step_adj (hm : 3 ≤ m) (hk0 : (k : ZMod m) ≠ 0) (u v : ZMod m × Bool) (h : stepB m k u v = true) :
    (gp m k).Adj u v := by
  obtain ⟨x, s⟩ := u
  obtain ⟨y, t⟩ := v
  cases s <;> cases t <;> simp [stepB] at h
  · rcases h with rfl | rfl
    · exact adjOO hm hk0 x
    · exact (adjOO hm hk0 y).symm
  · subst h; exact adjOI x
  · subst h; exact (adjOI x).symm
  · rcases h with rfl | rfl
    · exact adjII hm hk0 x
    · exact (adjII hm hk0 y).symm

/-- number of side changes (spokes) along a vertex list -/
def sc : List (ZMod m × Bool) → ℕ
  | a :: b :: l => (if a.2 = b.2 then 0 else 1) + sc (b :: l)
  | _ => 0

omit [NeZero m] in
lemma eds_length : ∀ l : List (ZMod m × Bool), (eds l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [eds, eds_length (b :: l)]

omit [NeZero m] in
lemma adj_side (u v : ZMod m × Bool) (h : (gp m k).Adj u v) (hs : u.2 ≠ v.2) : u.1 = v.1 := by
  obtain ⟨x, s⟩ := u
  obtain ⟨y, t⟩ := v
  simp only [gp, SimpleGraph.fromRel_adj, gpRel] at h
  cases s <;> cases t <;> simp at hs h ⊢ <;> (try rcases h with ⟨-, h | h⟩) <;> simp_all

open Classical in
omit [NeZero m] in
lemma count_sc : ∀ l : List (ZMod m × Bool), List.IsChain (gp m k).Adj l →
    (eds l).countP (fun f => decide (spk m k f)) = sc l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := count_sc (b :: l) h.2
    simp only [eds, sc, List.countP_cons, ih]
    obtain ⟨x, s⟩ := a
    obtain ⟨y, t⟩ := b
    by_cases hst : s = t
    · subst hst
      have : ¬ spk m k s((x, s), (y, s)) := by
        cases s
        · exact spk_OO x y
        · exact spk_II x y
      simp [this] <;> omega
    · have hxy := adj_side (x, s) (y, t) h.1 hst
      simp only at hxy
      subst hxy
      have : spk m k s((x, s), (x, t)) := by
        cases s <;> cases t <;> simp at hst
        · exact spk_OI x
        · exact spk_IO x
      simp [this, hst] <;> omega

/-- the low path: a Hamiltonian path with 1 spoke and 2m − 2 rim edges (any m ≥ 3, k² ≡ −1) -/
lemma low_path (hm : 3 ≤ m) (hkk : (k : ZMod m) * k = -1) :
    ∃ (u : ZMod m × Bool) (l : List (ZMod m × Bool)) (h : List.IsChain (gp m k).Adj (u :: l)),
      (u :: l).Nodup ∧ (∀ x, x ∈ u :: l) ∧ sc (u :: l) = 1 ∧ (u :: l).length = 2 * m := by
  have hk0 := k_ne hkk hm
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hcnt : ∀ x : ℤ, iL m k m x = iL m k (m' + 1) x := fun x => by rw [← hm']
  have hiL : iL m k m ((m : ℤ) - 1) = (((m - 1 : ℤ) : ZMod m), true) :: iL m k m' ((m : ℤ) - 1 + k) := by
    rw [hcnt]; rfl
  have hco : ((((0 : ℤ) + (m' : ℕ) : ℤ)) : ZMod m) = (((m : ℤ) - 1 : ℤ) : ZMod m) := by
    congr 1; rw [hm']; push_cast; ring
  have hlow : List.IsChain (gp m k).Adj (oL m (m' + 1) 0 ++ iL m k m ((m : ℤ) - 1)) := by
    apply oL_chain hm hk0 m' 0
    rw [hiL, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · rw [hco]; exact adjOI _
    · rw [← hiL]; exact iL_chain hm hk0 m _
  have hlowL : oL m (m' + 1) 0 ++ iL m k m ((m : ℤ) - 1) =
      (((0 : ℤ) : ZMod m), false) :: (oL m m' (0 + 1) ++ iL m k m ((m : ℤ) - 1)) := rfl
  have hlnd : (oL m (m' + 1) 0 ++ iL m k m ((m : ℤ) - 1)).Nodup := by
    rw [List.nodup_append]
    refine ⟨oL_nodup (m' + 1) 0 (by omega), iL_nodup hkk m _ le_rfl, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, hi⟩ := mem_oL (m := m) _ _ _ hx
    obtain ⟨j, -, hj⟩ := mem_iL _ _ _ hy
    rw [← hxy, hi] at hj
    have := congrArg Prod.snd hj; simp at this
  have hllen : (oL m (m' + 1) 0 ++ iL m k m ((m : ℤ) - 1)).length = 2 * m := by
    rw [List.length_append, oL_length, iL_length]; omega
  have hs : sc (oL m (m' + 1) 0 ++ iL m k m ((m : ℤ) - 1)) = 1 := by
    classical
    rw [← count_sc _ hlow]
    obtain ⟨hs2, -⟩ := oL_counts (m := m) (k := k) m' 0 (iL m k m ((m : ℤ) - 1))
    obtain ⟨hs3, -⟩ := iL_counts (m := m) (k := k) m' ((m : ℤ) - 1)
    rw [← hcnt] at hs3
    rw [hs2, hiL, hco]
    rw [hiL] at hs3
    simp only [eds] at hs3 ⊢
    simp only [List.countP_cons, spk_OI, decide_true, if_true] at hs3 ⊢
    omega
  rw [hlowL] at hlow hlnd hllen hs
  refine ⟨_, _, hlow, hlnd, FTGP.all_of_nodup _ hlnd ?_, hs, hllen⟩
  rw [hllen]; simp [ZMod.card]; ring

omit [NeZero m] in
lemma countP_not_add {α : Type} (P : α → Prop) [DecidablePred P] : ∀ l : List α,
    l.countP (fun f => decide (¬ P f)) + l.countP (fun f => decide (P f)) = l.length
  | [] => rfl
  | a :: l => by
    have ih := countP_not_add P l
    simp only [List.countP_cons, List.length_cons]
    by_cases h : P a <;> simp [h] at ih ⊢ <;> omega

open Classical in
/-- **One Hamiltonian path with at least (2m − 1)/3 spokes gives Fair Traversal** (k² ≡ −1, any m ≥ 3). -/
theorem ft_of_path (hm : 3 ≤ m) (hkk : (k : ZMod m) * k = -1) (u : ZMod m × Bool) (l : List (ZMod m × Bool))
    (h : List.IsChain (fun a b => stepB m k a b = true) (u :: l)) (hnd : (u :: l).Nodup)
    (hall : ∀ x, x ∈ u :: l) (hs : 2 * m ≤ 3 * sc (u :: l) + 1) :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod m × Bool) (P : ∀ i, (gp m k).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp m k).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' := by
  have hk0 := k_ne hkk hm
  have hc : List.IsChain (gp m k).Adj (u :: l) := h.imp (fun a b hab => step_adj hm hk0 a b hab)
  have hlen : (u :: l).length = 2 * m := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : (u :: l).toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 (fun x => List.mem_toFinset.2 (hall x))
    rw [h2, Finset.card_univ] at h1; rw [← h1]; simp [ZMod.card]; ring
  obtain ⟨u2, l2, hc2, hnd2, hall2, hs2, hlen2⟩ := low_path hm hkk
  let P1 := wk (gp m k) u l hc
  let P2 := wk (gp m k) u2 l2 hc2
  have hP1 : P1.2.IsHamiltonian := wk_ham _ _ _ hc hnd hall
  have hP2 : P2.2.IsHamiltonian := wk_ham _ _ _ hc2 hnd2 hall2
  have e1 : P1.2.edges = eds (u :: l) := wk_edges _ _ _ hc
  have e2 : P2.2.edges = eds (u2 :: l2) := wk_edges _ _ _ hc2
  set s := sc (u :: l)
  have cs1 : P1.2.edges.countP (fun f => decide (spk m k f)) = s := by rw [e1]; exact count_sc _ hc
  have cs2 : P2.2.edges.countP (fun f => decide (spk m k f)) = 1 := by rw [e2, count_sc _ hc2, hs2]
  have cr1 : P1.2.edges.countP (fun f => decide (¬ spk m k f)) = 2 * m - 1 - s := by
    have := countP_not_add (spk m k) P1.2.edges
    rw [e1, eds_length, hlen] at this; rw [← cs1, e1]
    omega
  have cr2 : P2.2.edges.countP (fun f => decide (¬ spk m k f)) = 2 * m - 2 := by
    have := countP_not_add (spk m k) P2.2.edges
    rw [e2, eds_length, hlen2] at this; rw [e2] at cs2 ⊢
    omega
  refine assemble2 hkk hm P1.2 P2.2 hP1 hP2 (2 * (m - 2)) (3 * s + 1 - 2 * m) ?_ ?_
  · rw [cs1, cs2, cr1, cr2]
    have hs' : s ≤ 2 * m - 1 := by
      have h1 := countP_not_add (spk m k) (eds (u :: l))
      rw [eds_length, hlen] at h1
      have h2 := count_sc _ hc
      omega
    zify [show 2 ≤ m by omega, hs, show 1 ≤ 2 * m by omega, hs', show 2 ≤ 2 * m by omega,
      show 2 * m ≤ 3 * s + 1 from hs]
    ring
  · rw [cs1, cs2]
    have : 0 < 2 * (m - 2) * s := Nat.mul_pos (by omega) (by omega)
    omega

end Generic

section Certificates
/-- a Hamiltonian path of GP(5, 3) with 5 spokes (prop9.5) -/
def path_5_3 : List (ZMod 5 × Bool) :=
  [(0, false), (0, true), (3, true), (3, false), (4, false), (4, true), (2, true), (2, false), (1, false), (1, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(5, 3)** (prop9.5, 5 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_5_3 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 5 × Bool) (P : ∀ i, (gp 5 3).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 5 3).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 5) (k := 3) (by norm_num) (by decide) (0, false) path_5_3.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(13, 5) with 13 spokes (prop9.5) -/
def path_13_5 : List (ZMod 13 × Bool) :=
  [(0, false), (0, true), (5, true), (5, false), (6, false), (6, true), (11, true), (11, false), (12, false), (12, true), (4, true), (4, false), (3, false), (3, true), (8, true), (8, false), (7, false), (7, true), (2, true), (2, false), (1, false), (1, true), (9, true), (9, false), (10, false), (10, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(13, 5)** (prop9.5, 13 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_13_5 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 13 × Bool) (P : ∀ i, (gp 13 5).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 13 5).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 13) (k := 5) (by norm_num) (by decide) (0, false) path_13_5.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(17, 4) with 11 spokes (prop9.4) -/
def path_17_4 : List (ZMod 17 × Bool) :=
  [(15, true), (2, true), (6, true), (6, false), (7, false), (7, true), (11, true), (11, false), (12, false), (12, true), (16, true), (3, true), (3, false), (4, false), (5, false), (5, true), (9, true), (13, true), (13, false), (14, false), (15, false), (16, false), (0, false), (0, true), (4, true), (8, true), (8, false), (9, false), (10, false), (10, true), (14, true), (1, true), (1, false), (2, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(17, 4)** (prop9.4, 11 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_17_4 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 17 × Bool) (P : ∀ i, (gp 17 4).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 17 4).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 17) (k := 4) (by norm_num) (by decide) (15, true) path_17_4.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(25, 7) with 25 spokes (prop9.5) -/
def path_25_7 : List (ZMod 25 × Bool) :=
  [(0, false), (0, true), (7, true), (7, false), (8, false), (8, true), (15, true), (15, false), (16, false), (16, true), (23, true), (23, false), (24, false), (24, true), (6, true), (6, false), (5, false), (5, true), (12, true), (12, false), (11, false), (11, true), (18, true), (18, false), (17, false), (17, true), (10, true), (10, false), (9, false), (9, true), (2, true), (2, false), (1, false), (1, true), (19, true), (19, false), (20, false), (20, true), (13, true), (13, false), (14, false), (14, true), (21, true), (21, false), (22, false), (22, true), (4, true), (4, false), (3, false), (3, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(25, 7)** (prop9.5, 25 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_25_7 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 25 × Bool) (P : ∀ i, (gp 25 7).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 25 7).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 25) (k := 7) (by norm_num) (by decide) (0, false) path_25_7.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(29, 12) with 28 spokes (rimrun) -/
def path_29_12 : List (ZMod 29 × Bool) :=
  [(5, false), (5, true), (22, true), (22, false), (21, false), (21, true), (4, true), (4, false), (3, false), (3, true), (15, true), (15, false), (16, false), (16, true), (28, true), (11, true), (11, false), (12, false), (12, true), (24, true), (24, false), (23, false), (23, true), (6, true), (6, false), (7, false), (7, true), (19, true), (19, false), (20, false), (20, true), (8, true), (8, false), (9, false), (9, true), (26, true), (26, false), (25, false), (25, true), (13, true), (13, false), (14, false), (14, true), (2, true), (2, false), (1, false), (1, true), (18, true), (18, false), (17, false), (17, true), (0, true), (0, false), (28, false), (27, false), (27, true), (10, true), (10, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(29, 12)** (rimrun, 28 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_29_12 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 29 × Bool) (P : ∀ i, (gp 29 12).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 29 12).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 29) (k := 12) (by norm_num) (by decide) (5, false) path_29_12.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(37, 6) with 29 spokes (prop9.4) -/
def path_37_6 : List (ZMod 37 × Bool) :=
  [(35, true), (4, true), (10, true), (10, false), (11, false), (11, true), (17, true), (17, false), (18, false), (18, true), (24, true), (24, false), (25, false), (25, true), (31, true), (31, false), (32, false), (32, true), (1, true), (1, false), (2, false), (2, true), (8, true), (8, false), (9, false), (9, true), (15, true), (15, false), (16, false), (16, true), (22, true), (22, false), (23, false), (23, true), (29, true), (29, false), (30, false), (30, true), (36, true), (5, true), (5, false), (6, false), (7, false), (7, true), (13, true), (19, true), (19, false), (20, false), (21, false), (21, true), (27, true), (33, true), (33, false), (34, false), (35, false), (36, false), (0, false), (0, true), (6, true), (12, true), (12, false), (13, false), (14, false), (14, true), (20, true), (26, true), (26, false), (27, false), (28, false), (28, true), (34, true), (3, true), (3, false), (4, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(37, 6)** (prop9.4, 29 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_37_6 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 37 × Bool) (P : ∀ i, (gp 37 6).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 37 6).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 37) (k := 6) (by norm_num) (by decide) (35, true) path_37_6.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(41, 9) with 41 spokes (prop9.5) -/
def path_41_9 : List (ZMod 41 × Bool) :=
  [(0, false), (0, true), (9, true), (9, false), (10, false), (10, true), (19, true), (19, false), (20, false), (20, true), (29, true), (29, false), (30, false), (30, true), (39, true), (39, false), (40, false), (40, true), (8, true), (8, false), (7, false), (7, true), (16, true), (16, false), (15, false), (15, true), (24, true), (24, false), (23, false), (23, true), (32, true), (32, false), (31, false), (31, true), (22, true), (22, false), (21, false), (21, true), (12, true), (12, false), (11, false), (11, true), (2, true), (2, false), (1, false), (1, true), (33, true), (33, false), (34, false), (34, true), (25, true), (25, false), (26, false), (26, true), (17, true), (17, false), (18, false), (18, true), (27, true), (27, false), (28, false), (28, true), (37, true), (37, false), (38, false), (38, true), (6, true), (6, false), (5, false), (5, true), (14, true), (14, false), (13, false), (13, true), (4, true), (4, false), (3, false), (3, true), (35, true), (35, false), (36, false), (36, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(41, 9)** (prop9.5, 41 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_41_9 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 41 × Bool) (P : ∀ i, (gp 41 9).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 41 9).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 41) (k := 9) (by norm_num) (by decide) (0, false) path_41_9.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(53, 23) with 46 spokes (rimrun) -/
def path_53_23 : List (ZMod 53 × Bool) :=
  [(1, false), (1, true), (31, true), (31, false), (32, false), (32, true), (2, true), (2, false), (3, false), (3, true), (33, true), (33, false), (34, false), (34, true), (4, true), (4, false), (5, false), (5, true), (35, true), (35, false), (36, false), (36, true), (6, true), (6, false), (7, false), (7, true), (37, true), (37, false), (38, false), (38, true), (8, true), (8, false), (9, false), (9, true), (39, true), (39, false), (40, false), (40, true), (10, true), (10, false), (11, false), (11, true), (41, true), (41, false), (42, false), (42, true), (12, true), (12, false), (13, false), (13, true), (43, true), (43, false), (44, false), (44, true), (14, true), (14, false), (15, false), (15, true), (45, true), (45, false), (46, false), (47, false), (48, false), (49, false), (50, false), (51, false), (52, false), (0, false), (0, true), (30, true), (30, false), (29, false), (29, true), (52, true), (22, true), (22, false), (21, false), (21, true), (51, true), (28, true), (28, false), (27, false), (27, true), (50, true), (20, true), (20, false), (19, false), (19, true), (49, true), (26, true), (26, false), (25, false), (25, true), (48, true), (18, true), (18, false), (17, false), (17, true), (47, true), (24, true), (24, false), (23, false), (23, true), (46, true), (16, true), (16, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(53, 23)** (rimrun, 46 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_53_23 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 53 × Bool) (P : ∀ i, (gp 53 23).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 53 23).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 53) (k := 23) (by norm_num) (by decide) (1, false) path_53_23.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(61, 11) with 61 spokes (prop9.5) -/
def path_61_11 : List (ZMod 61 × Bool) :=
  [(0, false), (0, true), (11, true), (11, false), (12, false), (12, true), (23, true), (23, false), (24, false), (24, true), (35, true), (35, false), (36, false), (36, true), (47, true), (47, false), (48, false), (48, true), (59, true), (59, false), (60, false), (60, true), (10, true), (10, false), (9, false), (9, true), (20, true), (20, false), (19, false), (19, true), (30, true), (30, false), (29, false), (29, true), (40, true), (40, false), (39, false), (39, true), (50, true), (50, false), (49, false), (49, true), (38, true), (38, false), (37, false), (37, true), (26, true), (26, false), (25, false), (25, true), (14, true), (14, false), (13, false), (13, true), (2, true), (2, false), (1, false), (1, true), (51, true), (51, false), (52, false), (52, true), (41, true), (41, false), (42, false), (42, true), (31, true), (31, false), (32, false), (32, true), (21, true), (21, false), (22, false), (22, true), (33, true), (33, false), (34, false), (34, true), (45, true), (45, false), (46, false), (46, true), (57, true), (57, false), (58, false), (58, true), (8, true), (8, false), (7, false), (7, true), (18, true), (18, false), (17, false), (17, true), (28, true), (28, false), (27, false), (27, true), (16, true), (16, false), (15, false), (15, true), (4, true), (4, false), (3, false), (3, true), (53, true), (53, false), (54, false), (54, true), (43, true), (43, false), (44, false), (44, true), (55, true), (55, false), (56, false), (56, true), (6, true), (6, false), (5, false), (5, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(61, 11)** (prop9.5, 61 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_61_11 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 61 × Bool) (P : ∀ i, (gp 61 11).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 61 11).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 61) (k := 11) (by norm_num) (by decide) (0, false) path_61_11.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(65, 8) with 55 spokes (prop9.4) -/
def path_65_8 : List (ZMod 65 × Bool) :=
  [(63, true), (6, true), (14, true), (14, false), (15, false), (15, true), (23, true), (23, false), (24, false), (24, true), (32, true), (32, false), (33, false), (33, true), (41, true), (41, false), (42, false), (42, true), (50, true), (50, false), (51, false), (51, true), (59, true), (59, false), (60, false), (60, true), (3, true), (3, false), (4, false), (4, true), (12, true), (12, false), (13, false), (13, true), (21, true), (21, false), (22, false), (22, true), (30, true), (30, false), (31, false), (31, true), (39, true), (39, false), (40, false), (40, true), (48, true), (48, false), (49, false), (49, true), (57, true), (57, false), (58, false), (58, true), (1, true), (1, false), (2, false), (2, true), (10, true), (10, false), (11, false), (11, true), (19, true), (19, false), (20, false), (20, true), (28, true), (28, false), (29, false), (29, true), (37, true), (37, false), (38, false), (38, true), (46, true), (46, false), (47, false), (47, true), (55, true), (55, false), (56, false), (56, true), (64, true), (7, true), (7, false), (8, false), (9, false), (9, true), (17, true), (25, true), (25, false), (26, false), (27, false), (27, true), (35, true), (43, true), (43, false), (44, false), (45, false), (45, true), (53, true), (61, true), (61, false), (62, false), (63, false), (64, false), (0, false), (0, true), (8, true), (16, true), (16, false), (17, false), (18, false), (18, true), (26, true), (34, true), (34, false), (35, false), (36, false), (36, true), (44, true), (52, true), (52, false), (53, false), (54, false), (54, true), (62, true), (5, true), (5, false), (6, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(65, 8)** (prop9.4, 55 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_65_8 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 65 × Bool) (P : ∀ i, (gp 65 8).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 65 8).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 65) (k := 8) (by norm_num) (by decide) (63, true) path_65_8.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(65, 18) with 58 spokes (rimrun) -/
def path_65_18 : List (ZMod 65 × Bool) :=
  [(9, false), (9, true), (27, true), (27, false), (26, false), (26, true), (8, true), (8, false), (7, false), (7, true), (25, true), (25, false), (24, false), (24, true), (6, true), (6, false), (5, false), (5, true), (23, true), (23, false), (22, false), (22, true), (4, true), (4, false), (3, false), (3, true), (21, true), (21, false), (20, false), (20, true), (2, true), (2, false), (1, false), (1, true), (19, true), (19, false), (18, false), (18, true), (0, true), (0, false), (64, false), (63, false), (62, false), (61, false), (60, false), (59, false), (58, false), (57, false), (57, true), (39, true), (39, false), (38, false), (38, true), (56, true), (56, false), (55, false), (55, true), (37, true), (37, false), (36, false), (36, true), (54, true), (54, false), (53, false), (53, true), (35, true), (35, false), (34, false), (34, true), (52, true), (52, false), (51, false), (51, true), (33, true), (33, false), (32, false), (32, true), (50, true), (50, false), (49, false), (49, true), (31, true), (31, false), (30, false), (30, true), (48, true), (48, false), (47, false), (47, true), (29, true), (29, false), (28, false), (28, true), (10, true), (10, false), (11, false), (11, true), (58, true), (40, true), (40, false), (41, false), (41, true), (59, true), (12, true), (12, false), (13, false), (13, true), (60, true), (42, true), (42, false), (43, false), (43, true), (61, true), (14, true), (14, false), (15, false), (15, true), (62, true), (44, true), (44, false), (45, false), (45, true), (63, true), (16, true), (16, false), (17, false), (17, true), (64, true), (46, true), (46, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(65, 18)** (rimrun, 58 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_65_18 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 65 × Bool) (P : ∀ i, (gp 65 18).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 65 18).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 65) (k := 18) (by norm_num) (by decide) (9, false) path_65_18.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(73, 27) with 70 spokes (rimrun) -/
def path_73_27 : List (ZMod 73 × Bool) :=
  [(7, false), (7, true), (53, true), (53, false), (52, false), (52, true), (6, true), (6, false), (5, false), (5, true), (51, true), (51, false), (50, false), (50, true), (4, true), (4, false), (3, false), (3, true), (49, true), (49, false), (48, false), (48, true), (2, true), (2, false), (1, false), (1, true), (47, true), (47, false), (46, false), (46, true), (0, true), (0, false), (72, false), (71, false), (70, false), (69, false), (69, true), (23, true), (23, false), (22, false), (22, true), (68, true), (68, false), (67, false), (67, true), (21, true), (21, false), (20, false), (20, true), (66, true), (66, false), (65, false), (65, true), (19, true), (19, false), (18, false), (18, true), (64, true), (64, false), (63, false), (63, true), (17, true), (17, false), (16, false), (16, true), (62, true), (62, false), (61, false), (61, true), (34, true), (34, false), (35, false), (35, true), (8, true), (8, false), (9, false), (9, true), (36, true), (36, false), (37, false), (37, true), (10, true), (10, false), (11, false), (11, true), (38, true), (38, false), (39, false), (39, true), (12, true), (12, false), (13, false), (13, true), (40, true), (40, false), (41, false), (41, true), (14, true), (14, false), (15, false), (15, true), (42, true), (42, false), (43, false), (43, true), (70, true), (24, true), (24, false), (25, false), (25, true), (71, true), (44, true), (44, false), (45, false), (45, true), (72, true), (26, true), (26, false), (27, false), (27, true), (54, true), (54, false), (55, false), (55, true), (28, true), (28, false), (29, false), (29, true), (56, true), (56, false), (57, false), (57, true), (30, true), (30, false), (31, false), (31, true), (58, true), (58, false), (59, false), (59, true), (32, true), (32, false), (33, false), (33, true), (60, true), (60, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(73, 27)** (rimrun, 70 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_73_27 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 73 × Bool) (P : ∀ i, (gp 73 27).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 73 27).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 73) (k := 27) (by norm_num) (by decide) (7, false) path_73_27.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(85, 13) with 85 spokes (prop9.5) -/
def path_85_13 : List (ZMod 85 × Bool) :=
  [(0, false), (0, true), (13, true), (13, false), (14, false), (14, true), (27, true), (27, false), (28, false), (28, true), (41, true), (41, false), (42, false), (42, true), (55, true), (55, false), (56, false), (56, true), (69, true), (69, false), (70, false), (70, true), (83, true), (83, false), (84, false), (84, true), (12, true), (12, false), (11, false), (11, true), (24, true), (24, false), (23, false), (23, true), (36, true), (36, false), (35, false), (35, true), (48, true), (48, false), (47, false), (47, true), (60, true), (60, false), (59, false), (59, true), (72, true), (72, false), (71, false), (71, true), (58, true), (58, false), (57, false), (57, true), (44, true), (44, false), (43, false), (43, true), (30, true), (30, false), (29, false), (29, true), (16, true), (16, false), (15, false), (15, true), (2, true), (2, false), (1, false), (1, true), (73, true), (73, false), (74, false), (74, true), (61, true), (61, false), (62, false), (62, true), (49, true), (49, false), (50, false), (50, true), (37, true), (37, false), (38, false), (38, true), (25, true), (25, false), (26, false), (26, true), (39, true), (39, false), (40, false), (40, true), (53, true), (53, false), (54, false), (54, true), (67, true), (67, false), (68, false), (68, true), (81, true), (81, false), (82, false), (82, true), (10, true), (10, false), (9, false), (9, true), (22, true), (22, false), (21, false), (21, true), (34, true), (34, false), (33, false), (33, true), (46, true), (46, false), (45, false), (45, true), (32, true), (32, false), (31, false), (31, true), (18, true), (18, false), (17, false), (17, true), (4, true), (4, false), (3, false), (3, true), (75, true), (75, false), (76, false), (76, true), (63, true), (63, false), (64, false), (64, true), (51, true), (51, false), (52, false), (52, true), (65, true), (65, false), (66, false), (66, true), (79, true), (79, false), (80, false), (80, true), (8, true), (8, false), (7, false), (7, true), (20, true), (20, false), (19, false), (19, true), (6, true), (6, false), (5, false), (5, true), (77, true), (77, false), (78, false), (78, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(85, 13)** (prop9.5, 85 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_85_13 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 85 × Bool) (P : ∀ i, (gp 85 13).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 85 13).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 85) (k := 13) (by norm_num) (by decide) (0, false) path_85_13.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(85, 38) with 76 spokes (rimrun) -/
def path_85_38 : List (ZMod 85 × Bool) :=
  [(27, false), (27, true), (74, true), (74, false), (73, false), (73, true), (26, true), (26, false), (25, false), (25, true), (72, true), (72, false), (71, false), (71, true), (24, true), (24, false), (23, false), (23, true), (70, true), (70, false), (69, false), (69, true), (22, true), (22, false), (21, false), (21, true), (68, true), (68, false), (67, false), (67, true), (20, true), (20, false), (19, false), (19, true), (66, true), (66, false), (65, false), (65, true), (18, true), (18, false), (17, false), (17, true), (64, true), (64, false), (63, false), (63, true), (16, true), (16, false), (15, false), (15, true), (62, true), (62, false), (61, false), (61, true), (14, true), (14, false), (13, false), (13, true), (60, true), (60, false), (59, false), (59, true), (12, true), (12, false), (11, false), (11, true), (58, true), (58, false), (57, false), (57, true), (10, true), (10, false), (9, false), (9, true), (56, true), (56, false), (55, false), (55, true), (8, true), (8, false), (7, false), (7, true), (54, true), (54, false), (53, false), (53, true), (6, true), (6, false), (5, false), (5, true), (52, true), (52, false), (51, false), (51, true), (4, true), (4, false), (3, false), (3, true), (50, true), (50, false), (49, false), (49, true), (2, true), (2, false), (1, false), (1, true), (48, true), (48, false), (47, false), (47, true), (0, true), (0, false), (84, false), (83, false), (82, false), (81, false), (80, false), (79, false), (78, false), (77, false), (76, false), (75, false), (75, true), (28, true), (28, false), (29, false), (29, true), (76, true), (38, true), (38, false), (37, false), (37, true), (84, true), (46, true), (46, false), (45, false), (45, true), (83, true), (36, true), (36, false), (35, false), (35, true), (82, true), (44, true), (44, false), (43, false), (43, true), (81, true), (34, true), (34, false), (33, false), (33, true), (80, true), (42, true), (42, false), (41, false), (41, true), (79, true), (32, true), (32, false), (31, false), (31, true), (78, true), (40, true), (40, false), (39, false), (39, true), (77, true), (30, true), (30, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(85, 38)** (rimrun, 76 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_85_38 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 85 × Bool) (P : ∀ i, (gp 85 38).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 85 38).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 85) (k := 38) (by norm_num) (by decide) (27, false) path_85_38.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(89, 34) with 84 spokes (rimrun) -/
def path_89_34 : List (ZMod 89 × Bool) :=
  [(19, false), (19, true), (74, true), (74, false), (73, false), (73, true), (18, true), (18, false), (17, false), (17, true), (72, true), (72, false), (71, false), (71, true), (16, true), (16, false), (15, false), (15, true), (70, true), (70, false), (69, false), (69, true), (14, true), (14, false), (13, false), (13, true), (68, true), (68, false), (67, false), (67, true), (12, true), (12, false), (11, false), (11, true), (66, true), (66, false), (65, false), (65, true), (10, true), (10, false), (9, false), (9, true), (64, true), (64, false), (63, false), (63, true), (8, true), (8, false), (7, false), (7, true), (41, true), (41, false), (40, false), (40, true), (6, true), (6, false), (5, false), (5, true), (39, true), (39, false), (38, false), (38, true), (4, true), (4, false), (3, false), (3, true), (37, true), (37, false), (36, false), (36, true), (2, true), (2, false), (1, false), (1, true), (35, true), (35, false), (34, false), (34, true), (0, true), (0, false), (88, false), (87, false), (86, false), (85, false), (84, false), (83, false), (83, true), (49, true), (49, false), (48, false), (48, true), (82, true), (82, false), (81, false), (81, true), (47, true), (47, false), (46, false), (46, true), (80, true), (80, false), (79, false), (79, true), (45, true), (45, false), (44, false), (44, true), (78, true), (78, false), (77, false), (77, true), (43, true), (43, false), (42, false), (42, true), (76, true), (76, false), (75, false), (75, true), (20, true), (20, false), (21, false), (21, true), (55, true), (55, false), (56, false), (56, true), (22, true), (22, false), (23, false), (23, true), (57, true), (57, false), (58, false), (58, true), (24, true), (24, false), (25, false), (25, true), (59, true), (59, false), (60, false), (60, true), (26, true), (26, false), (27, false), (27, true), (61, true), (61, false), (62, false), (62, true), (28, true), (28, false), (29, false), (29, true), (84, true), (50, true), (50, false), (51, false), (51, true), (85, true), (30, true), (30, false), (31, false), (31, true), (86, true), (52, true), (52, false), (53, false), (53, true), (87, true), (32, true), (32, false), (33, false), (33, true), (88, true), (54, true), (54, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(89, 34)** (rimrun, 84 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_89_34 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 89 × Bool) (P : ∀ i, (gp 89 34).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 89 34).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 89) (k := 34) (by norm_num) (by decide) (19, false) path_89_34.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(97, 75) with 91 spokes (dfs-deep) -/
def path_97_75 : List (ZMod 97 × Bool) :=
  [(0, false), (0, true), (75, true), (75, false), (74, false), (74, true), (96, true), (96, false), (95, false), (95, true), (73, true), (73, false), (72, false), (72, true), (94, true), (94, false), (93, false), (93, true), (18, true), (18, false), (19, false), (19, true), (41, true), (41, false), (42, false), (42, true), (20, true), (20, false), (21, false), (21, true), (43, true), (43, false), (44, false), (44, true), (22, true), (22, false), (23, false), (23, true), (1, true), (1, false), (2, false), (2, true), (77, true), (77, false), (76, false), (76, true), (54, true), (54, false), (53, false), (53, true), (31, true), (31, false), (30, false), (30, true), (52, true), (52, false), (51, false), (51, true), (29, true), (29, false), (28, false), (28, true), (50, true), (50, false), (49, false), (49, true), (71, true), (71, false), (70, false), (70, true), (92, true), (92, false), (91, false), (91, true), (16, true), (16, false), (17, false), (17, true), (39, true), (39, false), (40, false), (40, true), (62, true), (62, false), (63, false), (63, true), (85, true), (85, false), (86, false), (86, true), (64, true), (64, false), (65, false), (65, true), (87, true), (87, false), (88, false), (88, true), (66, true), (66, false), (67, false), (67, true), (45, true), (45, false), (46, false), (46, true), (24, true), (24, false), (25, false), (25, true), (3, true), (3, false), (4, false), (4, true), (79, true), (79, false), (78, false), (78, true), (56, true), (56, false), (55, false), (55, true), (33, true), (33, false), (32, false), (32, true), (10, true), (10, false), (9, false), (9, true), (84, true), (84, false), (83, false), (82, false), (81, false), (80, false), (80, true), (58, true), (58, false), (57, false), (57, true), (35, true), (13, true), (13, false), (14, false), (15, false), (15, true), (37, true), (37, false), (38, false), (38, true), (60, true), (82, true), (7, true), (7, false), (8, false), (8, true), (83, true), (61, true), (61, false), (60, false), (59, false), (59, true), (81, true), (6, true), (6, false), (5, false), (5, true), (27, true), (27, false), (26, false), (26, true), (48, true), (48, false), (47, false), (47, true), (69, true), (69, false), (68, false), (68, true), (90, true), (90, false), (89, false), (89, true), (14, true), (36, true), (36, false), (35, false), (34, false), (34, true), (12, true), (12, false), (11, false), (11, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(97, 75)** (dfs-deep, 91 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_97_75 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 97 × Bool) (P : ∀ i, (gp 97 75).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 97 75).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 97) (k := 75) (by norm_num) (by decide) (0, false) path_97_75.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(101, 10) with 89 spokes (prop9.4) -/
def path_101_10 : List (ZMod 101 × Bool) :=
  [(99, true), (8, true), (18, true), (18, false), (19, false), (19, true), (29, true), (29, false), (30, false), (30, true), (40, true), (40, false), (41, false), (41, true), (51, true), (51, false), (52, false), (52, true), (62, true), (62, false), (63, false), (63, true), (73, true), (73, false), (74, false), (74, true), (84, true), (84, false), (85, false), (85, true), (95, true), (95, false), (96, false), (96, true), (5, true), (5, false), (6, false), (6, true), (16, true), (16, false), (17, false), (17, true), (27, true), (27, false), (28, false), (28, true), (38, true), (38, false), (39, false), (39, true), (49, true), (49, false), (50, false), (50, true), (60, true), (60, false), (61, false), (61, true), (71, true), (71, false), (72, false), (72, true), (82, true), (82, false), (83, false), (83, true), (93, true), (93, false), (94, false), (94, true), (3, true), (3, false), (4, false), (4, true), (14, true), (14, false), (15, false), (15, true), (25, true), (25, false), (26, false), (26, true), (36, true), (36, false), (37, false), (37, true), (47, true), (47, false), (48, false), (48, true), (58, true), (58, false), (59, false), (59, true), (69, true), (69, false), (70, false), (70, true), (80, true), (80, false), (81, false), (81, true), (91, true), (91, false), (92, false), (92, true), (1, true), (1, false), (2, false), (2, true), (12, true), (12, false), (13, false), (13, true), (23, true), (23, false), (24, false), (24, true), (34, true), (34, false), (35, false), (35, true), (45, true), (45, false), (46, false), (46, true), (56, true), (56, false), (57, false), (57, true), (67, true), (67, false), (68, false), (68, true), (78, true), (78, false), (79, false), (79, true), (89, true), (89, false), (90, false), (90, true), (100, true), (9, true), (9, false), (10, false), (11, false), (11, true), (21, true), (31, true), (31, false), (32, false), (33, false), (33, true), (43, true), (53, true), (53, false), (54, false), (55, false), (55, true), (65, true), (75, true), (75, false), (76, false), (77, false), (77, true), (87, true), (97, true), (97, false), (98, false), (99, false), (100, false), (0, false), (0, true), (10, true), (20, true), (20, false), (21, false), (22, false), (22, true), (32, true), (42, true), (42, false), (43, false), (44, false), (44, true), (54, true), (64, true), (64, false), (65, false), (66, false), (66, true), (76, true), (86, true), (86, false), (87, false), (88, false), (88, true), (98, true), (7, true), (7, false), (8, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(101, 10)** (prop9.4, 89 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_101_10 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 101 × Bool) (P : ∀ i, (gp 101 10).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 101 10).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 101) (k := 10) (by norm_num) (by decide) (99, true) path_101_10.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(109, 33) with 106 spokes (rimrun) -/
def path_109_33 : List (ZMod 109 × Bool) :=
  [(9, false), (9, true), (42, true), (42, false), (41, false), (41, true), (8, true), (8, false), (7, false), (7, true), (40, true), (40, false), (39, false), (39, true), (6, true), (6, false), (5, false), (5, true), (38, true), (38, false), (37, false), (37, true), (4, true), (4, false), (3, false), (3, true), (36, true), (36, false), (35, false), (35, true), (2, true), (2, false), (1, false), (1, true), (34, true), (34, false), (33, false), (33, true), (0, true), (0, false), (108, false), (107, false), (106, false), (105, false), (105, true), (72, true), (72, false), (71, false), (71, true), (104, true), (104, false), (103, false), (103, true), (70, true), (70, false), (69, false), (69, true), (102, true), (102, false), (101, false), (101, true), (68, true), (68, false), (67, false), (67, true), (100, true), (100, false), (99, false), (99, true), (66, true), (66, false), (65, false), (65, true), (98, true), (98, false), (97, false), (97, true), (64, true), (64, false), (63, false), (63, true), (96, true), (96, false), (95, false), (95, true), (19, true), (19, false), (20, false), (20, true), (53, true), (53, false), (54, false), (54, true), (21, true), (21, false), (22, false), (22, true), (55, true), (55, false), (56, false), (56, true), (23, true), (23, false), (24, false), (24, true), (57, true), (57, false), (58, false), (58, true), (25, true), (25, false), (26, false), (26, true), (59, true), (59, false), (60, false), (60, true), (27, true), (27, false), (28, false), (28, true), (61, true), (61, false), (62, false), (62, true), (29, true), (29, false), (30, false), (30, true), (106, true), (73, true), (73, false), (74, false), (74, true), (107, true), (31, true), (31, false), (32, false), (32, true), (108, true), (75, true), (75, false), (76, false), (76, true), (43, true), (43, false), (44, false), (44, true), (77, true), (77, false), (78, false), (78, true), (45, true), (45, false), (46, false), (46, true), (79, true), (79, false), (80, false), (80, true), (47, true), (47, false), (48, false), (48, true), (81, true), (81, false), (82, false), (82, true), (49, true), (49, false), (50, false), (50, true), (83, true), (83, false), (84, false), (84, true), (51, true), (51, false), (52, false), (52, true), (85, true), (85, false), (86, false), (86, true), (10, true), (10, false), (11, false), (11, true), (87, true), (87, false), (88, false), (88, true), (12, true), (12, false), (13, false), (13, true), (89, true), (89, false), (90, false), (90, true), (14, true), (14, false), (15, false), (15, true), (91, true), (91, false), (92, false), (92, true), (16, true), (16, false), (17, false), (17, true), (93, true), (93, false), (94, false), (94, true), (18, true), (18, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(109, 33)** (rimrun, 106 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_109_33 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 109 × Bool) (P : ∀ i, (gp 109 33).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 109 33).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 109) (k := 33) (by norm_num) (by decide) (9, false) path_109_33.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(113, 15) with 113 spokes (prop9.5) -/
def path_113_15 : List (ZMod 113 × Bool) :=
  [(0, false), (0, true), (15, true), (15, false), (16, false), (16, true), (31, true), (31, false), (32, false), (32, true), (47, true), (47, false), (48, false), (48, true), (63, true), (63, false), (64, false), (64, true), (79, true), (79, false), (80, false), (80, true), (95, true), (95, false), (96, false), (96, true), (111, true), (111, false), (112, false), (112, true), (14, true), (14, false), (13, false), (13, true), (28, true), (28, false), (27, false), (27, true), (42, true), (42, false), (41, false), (41, true), (56, true), (56, false), (55, false), (55, true), (70, true), (70, false), (69, false), (69, true), (84, true), (84, false), (83, false), (83, true), (98, true), (98, false), (97, false), (97, true), (82, true), (82, false), (81, false), (81, true), (66, true), (66, false), (65, false), (65, true), (50, true), (50, false), (49, false), (49, true), (34, true), (34, false), (33, false), (33, true), (18, true), (18, false), (17, false), (17, true), (2, true), (2, false), (1, false), (1, true), (99, true), (99, false), (100, false), (100, true), (85, true), (85, false), (86, false), (86, true), (71, true), (71, false), (72, false), (72, true), (57, true), (57, false), (58, false), (58, true), (43, true), (43, false), (44, false), (44, true), (29, true), (29, false), (30, false), (30, true), (45, true), (45, false), (46, false), (46, true), (61, true), (61, false), (62, false), (62, true), (77, true), (77, false), (78, false), (78, true), (93, true), (93, false), (94, false), (94, true), (109, true), (109, false), (110, false), (110, true), (12, true), (12, false), (11, false), (11, true), (26, true), (26, false), (25, false), (25, true), (40, true), (40, false), (39, false), (39, true), (54, true), (54, false), (53, false), (53, true), (68, true), (68, false), (67, false), (67, true), (52, true), (52, false), (51, false), (51, true), (36, true), (36, false), (35, false), (35, true), (20, true), (20, false), (19, false), (19, true), (4, true), (4, false), (3, false), (3, true), (101, true), (101, false), (102, false), (102, true), (87, true), (87, false), (88, false), (88, true), (73, true), (73, false), (74, false), (74, true), (59, true), (59, false), (60, false), (60, true), (75, true), (75, false), (76, false), (76, true), (91, true), (91, false), (92, false), (92, true), (107, true), (107, false), (108, false), (108, true), (10, true), (10, false), (9, false), (9, true), (24, true), (24, false), (23, false), (23, true), (38, true), (38, false), (37, false), (37, true), (22, true), (22, false), (21, false), (21, true), (6, true), (6, false), (5, false), (5, true), (103, true), (103, false), (104, false), (104, true), (89, true), (89, false), (90, false), (90, true), (105, true), (105, false), (106, false), (106, true), (8, true), (8, false), (7, false), (7, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(113, 15)** (prop9.5, 113 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_113_15 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 113 × Bool) (P : ∀ i, (gp 113 15).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 113 15).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 113) (k := 15) (by norm_num) (by decide) (0, false) path_113_15.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(125, 57) with 114 spokes (rimrun) -/
def path_125_57 : List (ZMod 125 × Bool) :=
  [(1, false), (1, true), (69, true), (69, false), (70, false), (70, true), (2, true), (2, false), (3, false), (3, true), (71, true), (71, false), (72, false), (72, true), (4, true), (4, false), (5, false), (5, true), (73, true), (73, false), (74, false), (74, true), (6, true), (6, false), (7, false), (7, true), (75, true), (75, false), (76, false), (76, true), (8, true), (8, false), (9, false), (9, true), (77, true), (77, false), (78, false), (78, true), (10, true), (10, false), (11, false), (11, true), (79, true), (79, false), (80, false), (80, true), (12, true), (12, false), (13, false), (13, true), (81, true), (81, false), (82, false), (82, true), (14, true), (14, false), (15, false), (15, true), (83, true), (83, false), (84, false), (84, true), (16, true), (16, false), (17, false), (17, true), (85, true), (85, false), (86, false), (86, true), (18, true), (18, false), (19, false), (19, true), (87, true), (87, false), (88, false), (88, true), (20, true), (20, false), (21, false), (21, true), (89, true), (89, false), (90, false), (90, true), (22, true), (22, false), (23, false), (23, true), (91, true), (91, false), (92, false), (92, true), (24, true), (24, false), (25, false), (25, true), (93, true), (93, false), (94, false), (94, true), (26, true), (26, false), (27, false), (27, true), (95, true), (95, false), (96, false), (96, true), (28, true), (28, false), (29, false), (29, true), (97, true), (97, false), (98, false), (98, true), (30, true), (30, false), (31, false), (31, true), (99, true), (99, false), (100, false), (100, true), (32, true), (32, false), (33, false), (33, true), (101, true), (101, false), (102, false), (102, true), (34, true), (34, false), (35, false), (35, true), (103, true), (103, false), (104, false), (104, true), (36, true), (36, false), (37, false), (37, true), (105, true), (105, false), (106, false), (106, true), (38, true), (38, false), (39, false), (39, true), (107, true), (107, false), (108, false), (108, true), (40, true), (40, false), (41, false), (41, true), (109, true), (109, false), (110, false), (110, true), (42, true), (42, false), (43, false), (43, true), (111, true), (111, false), (112, false), (112, true), (44, true), (44, false), (45, false), (45, true), (113, true), (113, false), (114, false), (115, false), (116, false), (117, false), (118, false), (119, false), (120, false), (121, false), (122, false), (123, false), (124, false), (0, false), (0, true), (68, true), (68, false), (67, false), (67, true), (124, true), (56, true), (56, false), (55, false), (55, true), (123, true), (66, true), (66, false), (65, false), (65, true), (122, true), (54, true), (54, false), (53, false), (53, true), (121, true), (64, true), (64, false), (63, false), (63, true), (120, true), (52, true), (52, false), (51, false), (51, true), (119, true), (62, true), (62, false), (61, false), (61, true), (118, true), (50, true), (50, false), (49, false), (49, true), (117, true), (60, true), (60, false), (59, false), (59, true), (116, true), (48, true), (48, false), (47, false), (47, true), (115, true), (58, true), (58, false), (57, false), (57, true), (114, true), (46, true), (46, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(125, 57)** (rimrun, 114 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_125_57 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 125 × Bool) (P : ∀ i, (gp 125 57).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 125 57).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 125) (k := 57) (by norm_num) (by decide) (1, false) path_125_57.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(137, 37) with 126 spokes (rimrun) -/
def path_137_37 : List (ZMod 137 × Bool) :=
  [(1, false), (1, true), (38, true), (38, false), (37, false), (37, true), (0, true), (0, false), (136, false), (135, false), (134, false), (133, false), (132, false), (131, false), (130, false), (129, false), (128, false), (127, false), (126, false), (125, false), (125, true), (88, true), (88, false), (87, false), (87, true), (124, true), (124, false), (123, false), (123, true), (86, true), (86, false), (85, false), (85, true), (122, true), (122, false), (121, false), (121, true), (84, true), (84, false), (83, false), (83, true), (120, true), (120, false), (119, false), (119, true), (82, true), (82, false), (81, false), (81, true), (118, true), (118, false), (117, false), (117, true), (80, true), (80, false), (79, false), (79, true), (116, true), (116, false), (115, false), (115, true), (78, true), (78, false), (77, false), (77, true), (114, true), (114, false), (113, false), (113, true), (76, true), (76, false), (75, false), (75, true), (112, true), (112, false), (111, false), (111, true), (74, true), (74, false), (73, false), (73, true), (110, true), (110, false), (109, false), (109, true), (72, true), (72, false), (71, false), (71, true), (108, true), (108, false), (107, false), (107, true), (70, true), (70, false), (69, false), (69, true), (106, true), (106, false), (105, false), (105, true), (68, true), (68, false), (67, false), (67, true), (104, true), (104, false), (103, false), (103, true), (66, true), (66, false), (65, false), (65, true), (102, true), (102, false), (101, false), (101, true), (64, true), (64, false), (63, false), (63, true), (100, true), (100, false), (99, false), (99, true), (136, true), (36, true), (36, false), (35, false), (35, true), (135, true), (98, true), (98, false), (97, false), (97, true), (134, true), (34, true), (34, false), (33, false), (33, true), (133, true), (96, true), (96, false), (95, false), (95, true), (132, true), (32, true), (32, false), (31, false), (31, true), (131, true), (94, true), (94, false), (93, false), (93, true), (130, true), (30, true), (30, false), (29, false), (29, true), (129, true), (92, true), (92, false), (91, false), (91, true), (128, true), (28, true), (28, false), (27, false), (27, true), (127, true), (90, true), (90, false), (89, false), (89, true), (126, true), (26, true), (26, false), (25, false), (25, true), (62, true), (62, false), (61, false), (61, true), (24, true), (24, false), (23, false), (23, true), (60, true), (60, false), (59, false), (59, true), (22, true), (22, false), (21, false), (21, true), (58, true), (58, false), (57, false), (57, true), (20, true), (20, false), (19, false), (19, true), (56, true), (56, false), (55, false), (55, true), (18, true), (18, false), (17, false), (17, true), (54, true), (54, false), (53, false), (53, true), (16, true), (16, false), (15, false), (15, true), (52, true), (52, false), (51, false), (51, true), (14, true), (14, false), (13, false), (13, true), (50, true), (50, false), (49, false), (49, true), (12, true), (12, false), (11, false), (11, true), (48, true), (48, false), (47, false), (47, true), (10, true), (10, false), (9, false), (9, true), (46, true), (46, false), (45, false), (45, true), (8, true), (8, false), (7, false), (7, true), (44, true), (44, false), (43, false), (43, true), (6, true), (6, false), (5, false), (5, true), (42, true), (42, false), (41, false), (41, true), (4, true), (4, false), (3, false), (3, true), (40, true), (40, false), (39, false), (39, true), (2, true), (2, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(137, 37)** (rimrun, 126 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_137_37 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 137 × Bool) (P : ∀ i, (gp 137 37).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 137 37).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 137) (k := 37) (by norm_num) (by decide) (1, false) path_137_37.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(145, 12) with 131 spokes (prop9.4) -/
def path_145_12 : List (ZMod 145 × Bool) :=
  [(143, true), (10, true), (22, true), (22, false), (23, false), (23, true), (35, true), (35, false), (36, false), (36, true), (48, true), (48, false), (49, false), (49, true), (61, true), (61, false), (62, false), (62, true), (74, true), (74, false), (75, false), (75, true), (87, true), (87, false), (88, false), (88, true), (100, true), (100, false), (101, false), (101, true), (113, true), (113, false), (114, false), (114, true), (126, true), (126, false), (127, false), (127, true), (139, true), (139, false), (140, false), (140, true), (7, true), (7, false), (8, false), (8, true), (20, true), (20, false), (21, false), (21, true), (33, true), (33, false), (34, false), (34, true), (46, true), (46, false), (47, false), (47, true), (59, true), (59, false), (60, false), (60, true), (72, true), (72, false), (73, false), (73, true), (85, true), (85, false), (86, false), (86, true), (98, true), (98, false), (99, false), (99, true), (111, true), (111, false), (112, false), (112, true), (124, true), (124, false), (125, false), (125, true), (137, true), (137, false), (138, false), (138, true), (5, true), (5, false), (6, false), (6, true), (18, true), (18, false), (19, false), (19, true), (31, true), (31, false), (32, false), (32, true), (44, true), (44, false), (45, false), (45, true), (57, true), (57, false), (58, false), (58, true), (70, true), (70, false), (71, false), (71, true), (83, true), (83, false), (84, false), (84, true), (96, true), (96, false), (97, false), (97, true), (109, true), (109, false), (110, false), (110, true), (122, true), (122, false), (123, false), (123, true), (135, true), (135, false), (136, false), (136, true), (3, true), (3, false), (4, false), (4, true), (16, true), (16, false), (17, false), (17, true), (29, true), (29, false), (30, false), (30, true), (42, true), (42, false), (43, false), (43, true), (55, true), (55, false), (56, false), (56, true), (68, true), (68, false), (69, false), (69, true), (81, true), (81, false), (82, false), (82, true), (94, true), (94, false), (95, false), (95, true), (107, true), (107, false), (108, false), (108, true), (120, true), (120, false), (121, false), (121, true), (133, true), (133, false), (134, false), (134, true), (1, true), (1, false), (2, false), (2, true), (14, true), (14, false), (15, false), (15, true), (27, true), (27, false), (28, false), (28, true), (40, true), (40, false), (41, false), (41, true), (53, true), (53, false), (54, false), (54, true), (66, true), (66, false), (67, false), (67, true), (79, true), (79, false), (80, false), (80, true), (92, true), (92, false), (93, false), (93, true), (105, true), (105, false), (106, false), (106, true), (118, true), (118, false), (119, false), (119, true), (131, true), (131, false), (132, false), (132, true), (144, true), (11, true), (11, false), (12, false), (13, false), (13, true), (25, true), (37, true), (37, false), (38, false), (39, false), (39, true), (51, true), (63, true), (63, false), (64, false), (65, false), (65, true), (77, true), (89, true), (89, false), (90, false), (91, false), (91, true), (103, true), (115, true), (115, false), (116, false), (117, false), (117, true), (129, true), (141, true), (141, false), (142, false), (143, false), (144, false), (0, false), (0, true), (12, true), (24, true), (24, false), (25, false), (26, false), (26, true), (38, true), (50, true), (50, false), (51, false), (52, false), (52, true), (64, true), (76, true), (76, false), (77, false), (78, false), (78, true), (90, true), (102, true), (102, false), (103, false), (104, false), (104, true), (116, true), (128, true), (128, false), (129, false), (130, false), (130, true), (142, true), (9, true), (9, false), (10, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(145, 12)** (prop9.4, 131 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_145_12 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 145 × Bool) (P : ∀ i, (gp 145 12).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 145 12).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 145) (k := 12) (by norm_num) (by decide) (143, true) path_145_12.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(145, 17) with 145 spokes (prop9.5) -/
def path_145_17 : List (ZMod 145 × Bool) :=
  [(0, false), (0, true), (17, true), (17, false), (18, false), (18, true), (35, true), (35, false), (36, false), (36, true), (53, true), (53, false), (54, false), (54, true), (71, true), (71, false), (72, false), (72, true), (89, true), (89, false), (90, false), (90, true), (107, true), (107, false), (108, false), (108, true), (125, true), (125, false), (126, false), (126, true), (143, true), (143, false), (144, false), (144, true), (16, true), (16, false), (15, false), (15, true), (32, true), (32, false), (31, false), (31, true), (48, true), (48, false), (47, false), (47, true), (64, true), (64, false), (63, false), (63, true), (80, true), (80, false), (79, false), (79, true), (96, true), (96, false), (95, false), (95, true), (112, true), (112, false), (111, false), (111, true), (128, true), (128, false), (127, false), (127, true), (110, true), (110, false), (109, false), (109, true), (92, true), (92, false), (91, false), (91, true), (74, true), (74, false), (73, false), (73, true), (56, true), (56, false), (55, false), (55, true), (38, true), (38, false), (37, false), (37, true), (20, true), (20, false), (19, false), (19, true), (2, true), (2, false), (1, false), (1, true), (129, true), (129, false), (130, false), (130, true), (113, true), (113, false), (114, false), (114, true), (97, true), (97, false), (98, false), (98, true), (81, true), (81, false), (82, false), (82, true), (65, true), (65, false), (66, false), (66, true), (49, true), (49, false), (50, false), (50, true), (33, true), (33, false), (34, false), (34, true), (51, true), (51, false), (52, false), (52, true), (69, true), (69, false), (70, false), (70, true), (87, true), (87, false), (88, false), (88, true), (105, true), (105, false), (106, false), (106, true), (123, true), (123, false), (124, false), (124, true), (141, true), (141, false), (142, false), (142, true), (14, true), (14, false), (13, false), (13, true), (30, true), (30, false), (29, false), (29, true), (46, true), (46, false), (45, false), (45, true), (62, true), (62, false), (61, false), (61, true), (78, true), (78, false), (77, false), (77, true), (94, true), (94, false), (93, false), (93, true), (76, true), (76, false), (75, false), (75, true), (58, true), (58, false), (57, false), (57, true), (40, true), (40, false), (39, false), (39, true), (22, true), (22, false), (21, false), (21, true), (4, true), (4, false), (3, false), (3, true), (131, true), (131, false), (132, false), (132, true), (115, true), (115, false), (116, false), (116, true), (99, true), (99, false), (100, false), (100, true), (83, true), (83, false), (84, false), (84, true), (67, true), (67, false), (68, false), (68, true), (85, true), (85, false), (86, false), (86, true), (103, true), (103, false), (104, false), (104, true), (121, true), (121, false), (122, false), (122, true), (139, true), (139, false), (140, false), (140, true), (12, true), (12, false), (11, false), (11, true), (28, true), (28, false), (27, false), (27, true), (44, true), (44, false), (43, false), (43, true), (60, true), (60, false), (59, false), (59, true), (42, true), (42, false), (41, false), (41, true), (24, true), (24, false), (23, false), (23, true), (6, true), (6, false), (5, false), (5, true), (133, true), (133, false), (134, false), (134, true), (117, true), (117, false), (118, false), (118, true), (101, true), (101, false), (102, false), (102, true), (119, true), (119, false), (120, false), (120, true), (137, true), (137, false), (138, false), (138, true), (10, true), (10, false), (9, false), (9, true), (26, true), (26, false), (25, false), (25, true), (8, true), (8, false), (7, false), (7, true), (135, true), (135, false), (136, false), (136, true)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(145, 17)** (prop9.5, 145 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_145_17 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 145 × Bool) (P : ∀ i, (gp 145 17).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 145 17).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 145) (k := 17) (by norm_num) (by decide) (0, false) path_145_17.tail (by decide) (by decide)
    (by decide) (by decide)
/-- a Hamiltonian path of GP(149, 44) with 142 spokes (rimrun) -/
def path_149_44 : List (ZMod 149 × Bool) :=
  [(43, false), (43, true), (148, true), (104, true), (104, false), (103, false), (103, true), (147, true), (42, true), (42, false), (41, false), (41, true), (146, true), (102, true), (102, false), (101, false), (101, true), (145, true), (40, true), (40, false), (39, false), (39, true), (144, true), (100, true), (100, false), (99, false), (99, true), (143, true), (38, true), (38, false), (37, false), (37, true), (142, true), (98, true), (98, false), (97, false), (97, true), (53, true), (53, false), (52, false), (52, true), (96, true), (96, false), (95, false), (95, true), (51, true), (51, false), (50, false), (50, true), (94, true), (94, false), (93, false), (93, true), (49, true), (49, false), (48, false), (48, true), (92, true), (92, false), (91, false), (91, true), (47, true), (47, false), (46, false), (46, true), (90, true), (90, false), (89, false), (89, true), (45, true), (45, false), (44, false), (44, true), (88, true), (88, false), (87, false), (87, true), (131, true), (131, false), (132, false), (132, true), (27, true), (27, false), (28, false), (28, true), (133, true), (133, false), (134, false), (134, true), (29, true), (29, false), (30, false), (30, true), (135, true), (135, false), (136, false), (136, true), (31, true), (31, false), (32, false), (32, true), (137, true), (137, false), (138, false), (138, true), (33, true), (33, false), (34, false), (34, true), (139, true), (139, false), (140, false), (140, true), (35, true), (35, false), (36, false), (36, true), (141, true), (141, false), (142, false), (143, false), (144, false), (145, false), (146, false), (147, false), (148, false), (0, false), (0, true), (105, true), (105, false), (106, false), (106, true), (1, true), (1, false), (2, false), (2, true), (107, true), (107, false), (108, false), (108, true), (3, true), (3, false), (4, false), (4, true), (109, true), (109, false), (110, false), (110, true), (5, true), (5, false), (6, false), (6, true), (111, true), (111, false), (112, false), (112, true), (7, true), (7, false), (8, false), (8, true), (113, true), (113, false), (114, false), (114, true), (9, true), (9, false), (10, false), (10, true), (54, true), (54, false), (55, false), (55, true), (11, true), (11, false), (12, false), (12, true), (56, true), (56, false), (57, false), (57, true), (13, true), (13, false), (14, false), (14, true), (58, true), (58, false), (59, false), (59, true), (15, true), (15, false), (16, false), (16, true), (60, true), (60, false), (61, false), (61, true), (17, true), (17, false), (18, false), (18, true), (62, true), (62, false), (63, false), (63, true), (19, true), (19, false), (20, false), (20, true), (64, true), (64, false), (65, false), (65, true), (21, true), (21, false), (22, false), (22, true), (66, true), (66, false), (67, false), (67, true), (23, true), (23, false), (24, false), (24, true), (68, true), (68, false), (69, false), (69, true), (25, true), (25, false), (26, false), (26, true), (70, true), (70, false), (71, false), (71, true), (115, true), (115, false), (116, false), (116, true), (72, true), (72, false), (73, false), (73, true), (117, true), (117, false), (118, false), (118, true), (74, true), (74, false), (75, false), (75, true), (119, true), (119, false), (120, false), (120, true), (76, true), (76, false), (77, false), (77, true), (121, true), (121, false), (122, false), (122, true), (78, true), (78, false), (79, false), (79, true), (123, true), (123, false), (124, false), (124, true), (80, true), (80, false), (81, false), (81, true), (125, true), (125, false), (126, false), (126, true), (82, true), (82, false), (83, false), (83, true), (127, true), (127, false), (128, false), (128, true), (84, true), (84, false), (85, false), (85, true), (129, true), (129, false), (130, false), (130, true), (86, true), (86, false)]
set_option maxRecDepth 200000 in
/-- **Fair Traversal for GP(149, 44)** (rimrun, 142 spokes ≥ (2m − 1)/3). -/
theorem ft_gp_149_44 :
    ∃ (r k' : ℕ), 0 < r ∧ 0 < k' ∧
      ∃ (a b : Fin r → ZMod 149 × Bool) (P : ∀ i, (gp 149 44).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (gp 149 44).edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k' :=
  ft_of_path (m := 149) (k := 44) (by norm_num) (by decide) (43, false) path_149_44.tail (by decide) (by decide)
    (by decide) (by decide)
end Certificates

end FTGPC

#print axioms FTGPC.ft_of_path
#print axioms FTGPC.ft_gp_5_3
#print axioms FTGPC.ft_gp_13_5
#print axioms FTGPC.ft_gp_17_4
#print axioms FTGPC.ft_gp_25_7
#print axioms FTGPC.ft_gp_29_12
#print axioms FTGPC.ft_gp_37_6
#print axioms FTGPC.ft_gp_41_9
#print axioms FTGPC.ft_gp_53_23
#print axioms FTGPC.ft_gp_61_11
#print axioms FTGPC.ft_gp_65_8
#print axioms FTGPC.ft_gp_65_18
#print axioms FTGPC.ft_gp_73_27
#print axioms FTGPC.ft_gp_85_13
#print axioms FTGPC.ft_gp_85_38
#print axioms FTGPC.ft_gp_89_34
#print axioms FTGPC.ft_gp_97_75
#print axioms FTGPC.ft_gp_101_10
#print axioms FTGPC.ft_gp_109_33
#print axioms FTGPC.ft_gp_113_15
#print axioms FTGPC.ft_gp_125_57
#print axioms FTGPC.ft_gp_137_37
#print axioms FTGPC.ft_gp_145_12
#print axioms FTGPC.ft_gp_145_17
#print axioms FTGPC.ft_gp_149_44
