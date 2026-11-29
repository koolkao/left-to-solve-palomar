/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import FairTraversal

/-!
# Solution

Proves the declarations stated in `Challenge.lean` from the ported proof development (`FairTraversal/*.lean`),
following `Check.lean` of the source repository.
-/

@[expose] public section

namespace FairTraversal

open SimpleGraph

/-- **Theorem 1 (Fair Traversal for abelian Cayley graphs), in the form of #339.** Every connected graph
on at least two vertices with an abelian labelling (every connected Cayley graph of a finite abelian
group) satisfies the conclusion of the Fair Traversal Conjecture. #339's vertex-transitivity hypothesis
is kept, although an abelian labelling already implies it. -/
theorem fair_traversal_of_abelian_labelling :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
      HasAbelianLabelling G → HasFairTraversal G := by
  exact fun G hc _ hn hlab => (hasFairTraversal_iff G).2 (FTAbelian.main_abelian_cayley G hc hlab hn)

/-- **Theorem 1 in the paper's form**: for a finite abelian group `A` with `|A| ≥ 2` and `S ⊆ A` with
`0 ∉ S`, `S = -S` and `⟨S⟩ = A`, the Cayley graph `Cay(A, S)` has a fair family of Hamiltonian paths. -/
theorem fair_traversal_cay (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A)
    (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S)
    (hgen : AddSubgroup.closure (S : Set A) = ⊤) (hn : 2 ≤ Fintype.card A) :
    HasFairTraversal (cay A S h0 hneg) := by
  exact (hasFairTraversal_iff _).2 (FTAbelian.fair_traversal_cayley S (cay A S h0 hneg) (fun _ _ => Iff.rfl) hgen hn)

/-- **Theorem 3 (Cartesian products)**: if `G` and `H` are finite vertex-transitive graphs with at least
two vertices that satisfy the conclusion of #339, then so does `G □ H`. -/
theorem fair_traversal_boxProd :
    ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      IsVertexTransitive G → IsVertexTransitive H → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W →
      HasFairTraversal G → HasFairTraversal H → HasFairTraversal (G □ H) := by
  exact fun G H hGv hHv hV hW hG hH => (hasFairTraversal_iff _).2
    (FTProduct.ft_boxProd G H hGv hHv hV hW ((hasFairTraversal_iff G).1 hG) ((hasFairTraversal_iff H).1 hH))

/-- **Theorem 7 for the dihedral groups** (Mathlib's `DihedralGroup n`, order `2n`), in the form of #339:
a labelling `u ~ v ↔ (e u)⁻¹ * e v ∈ S` by `DihedralGroup n` (any `S`) is added. -/
theorem fair_traversal_dihedralGroup (n : ℕ) [NeZero n] :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
      (∃ (e : V ≃ DihedralGroup n) (S : Finset (DihedralGroup n)),
        ∀ u v, G.Adj u v ↔ (e u)⁻¹ * e v ∈ S) → HasFairTraversal G := by
  exact fun G hc _ hn hlab => (hasFairTraversal_iff G).2 (FTDih.main_dihedralGroup_cayley n G hc hlab hn)

/-- **Theorem 7 for the dicyclic groups** (Mathlib's `QuaternionGroup n`, order `4n`), in the form of #339. -/
theorem fair_traversal_quaternionGroup (n : ℕ) [NeZero n] :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
      (∃ (e : V ≃ QuaternionGroup n) (S : Finset (QuaternionGroup n)),
        ∀ u v, G.Adj u v ↔ (e u)⁻¹ * e v ∈ S) → HasFairTraversal G := by
  exact fun G hc _ hn hlab => (hasFairTraversal_iff G).2 (FTDih.main_quaternionGroup_cayley n G hc hlab hn)

/-- **Theorem 8 (index-2 extensions by a power map)**, in the form of #339: a labelling `e : V ≃ A × Bool`
by the group `Γ(A, k, z)` (multiplication `pwMul k z`, inverse `pwInv k z`; `A` a finite abelian group,
`k • k • a = a`, `k • z = z`, and condition (O): `k` acts as a fixed sign `ε = ±1` on the elements of odd
order), `u ~ v ↔ (e u)⁻¹ (e v) ∈ S`, is added. -/
theorem fair_traversal_power_extension :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
      (∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (_ : DecidableEq A) (k : ℤ) (z : A),
        (∀ a : A, k • k • a = a) ∧ k • z = z ∧
        (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ a : A, Odd (addOrderOf a) → k • a = ε • a) ∧
        ∃ (e : V ≃ A × Bool) (S : Finset (A × Bool)),
          ∀ u v, G.Adj u v ↔ pwMul k z (pwInv k z (e u)) (e v) ∈ S) → HasFairTraversal G := by
  intro V _ _ G hc _ hn hlab
  obtain ⟨A, i1, i2, i3, k, z, hk, hz, hO, e, S, hG⟩ := hlab
  refine (hasFairTraversal_iff G).2 ?_
  exact FTDih.main_pow_cayley G hc ⟨A, i1, i2, i3, k, z, hk, hz, hO, e.trans (pwEquiv A k z),
    S.map (pwEquiv A k z).toEmbedding, fun u v => by rw [hG, pw_mem]⟩ hn

/-- **Theorem 7 for the generalized dihedral and generalized dicyclic groups** (the case `k = -1` of
Theorem 8): `Γ(A, -1, z)` with `z + z = 0` is `Dic(A, z) = ⟨A, τ⟩`, `τ² = z`, `τ a τ⁻¹ = -a`; for `z = 0`
it is the generalized dihedral group `Dih(A)`. -/
theorem fair_traversal_dicyclic :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
      (∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (_ : DecidableEq A) (z : A), z + z = 0 ∧
        ∃ (e : V ≃ A × Bool) (S : Finset (A × Bool)),
          ∀ u v, G.Adj u v ↔ pwMul (-1) z (pwInv (-1) z (e u)) (e v) ∈ S) → HasFairTraversal G := by
  intro V _ _ G hc hvt hn hlab
  obtain ⟨A, i1, i2, i3, z, hz, e, S, hG⟩ := hlab
  exact fair_traversal_power_extension G hc hvt hn ⟨A, i1, i2, i3, -1, z, fun a => by simp [neg_one_zsmul],
    by rw [neg_one_zsmul]; exact neg_eq_of_add_eq_zero_left hz, ⟨-1, Or.inr rfl, fun _ _ => rfl⟩, e, S, hG⟩

/-- **Theorem 9 (generalized Petersen graphs)**: `GP(m, k)` with `m ≥ 3` has a fair family of Hamiltonian
paths whenever `k² ≡ 1 (mod m)`, or `k² ≡ -1 (mod m)` with `m` even, or `m = 10` and `k ≡ ±2 (mod 10)`.
These are all the vertex-transitive generalized Petersen graphs except `k² ≡ -1 (mod m)` with `m` odd. -/
theorem fair_traversal_gpGraph (m : ℕ) [NeZero m] (k : ℤ) (hm : 3 ≤ m)
    (H : (m : ℤ) ∣ k * k - 1 ∨ (Even m ∧ (m : ℤ) ∣ k * k + 1) ∨
      (m = 10 ∧ (((k : ℤ) : ZMod m) = 2 ∨ ((k : ℤ) : ZMod m) = -2))) :
    HasFairTraversal (gpGraph m k) := by
  rw [gpGraph_eq]; exact (hasFairTraversal_iff _).2 (FTGP102.ft_gp_all m k hm H)

/-- **Proposition 9.4 (in Theorem 9.9, the case a = 1)**: `GP(k² + 1, k)` for every even `k ≥ 4`. -/
theorem fair_traversal_gp_sq_add_one (m : ℕ) [NeZero m] (k : ℕ) (hk : 4 ≤ k) (he : Even k) (hm : m = k ^ 2 + 1) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.prop9_4 m k hk he hm)

/-- **Proposition 9.6 (in Theorem 9.9, b = 2)**: `GP(a² + 4, k)` for every odd `a ≥ 5` and `2k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b2 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (ha : 5 ≤ a) (hodd : Odd a) (hm : m = a ^ 2 + 4)
    (hk : (m : ℤ) ∣ 2 * k + a ∨ (m : ℤ) ∣ 2 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.prop9_6'' m a k ha hodd hm hk)

/-- **Theorem 9.9, b = 4**: `GP(a² + 16, k)` for every odd `a` and `4k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b4 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (hm : m = a ^ 2 + 16)
    (hk : (m : ℤ) ∣ 4 * k + a ∨ (m : ℤ) ∣ 4 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_b4 m a k hodd hm hk)

/-- **Theorem 9.9, b = 6**: `GP(a² + 36, k)` for every odd `a`, `3 ∤ a` and `6k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b6 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 36)
    (hk : (m : ℤ) ∣ 6 * k + a ∨ (m : ℤ) ∣ 6 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_b6 m a k hodd h3 hm hk)

/-- **Theorem 9.9, b = 8**: `GP(a² + 64, k)` for every odd `a` and `8k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b8 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (hm : m = a ^ 2 + 64)
    (hk : (m : ℤ) ∣ 8 * k + a ∨ (m : ℤ) ∣ 8 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_b8 m a k hodd hm hk)

/-- **Theorem 9.9, b = 10**: `GP(a² + 100, k)` for every odd `a`, `5 ∤ a` and `10k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b10 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h5 : a % 5 ≠ 0) (hm : m = a ^ 2 + 100)
    (hk : (m : ℤ) ∣ 10 * k + a ∨ (m : ℤ) ∣ 10 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_b10 m a k hodd h5 hm hk)

/-- **Theorem 9.11, b = 12**: `GP(a² + 144, k)` for every odd `a`, `3 ∤ a` and `12k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b12 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 144)
    (hk : (m : ℤ) ∣ 12 * k + a ∨ (m : ℤ) ∣ 12 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_b12 m a k hodd h3 hm hk)

/-- **Theorem 9.11, b = 14**: `GP(a² + 196, k)` for every odd `a`, `7 ∤ a`, `a ≠ 15` (`(15, 14)` is in `fair_traversal_gp_unif`) and `14k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b14 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h7 : a % 7 ≠ 0) (hex : a ≠ 15) (hm : m = a ^ 2 + 196)
    (hk : (m : ℤ) ∣ 14 * k + a ∨ (m : ℤ) ∣ 14 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_b14 m a k hodd h7 hex hm hk)

/-- **Theorem 9.11, b = 16**: `GP(a² + 256, k)` for every odd `a` and `16k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b16 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (hm : m = a ^ 2 + 256)
    (hk : (m : ℤ) ∣ 16 * k + a ∨ (m : ℤ) ∣ 16 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_b16 m a k hodd hm hk)

/-- **Theorem 9.11, b = 18**: `GP(a² + 324, k)` for every odd `a`, `3 ∤ a` and `18k ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_b18 (m : ℕ) [NeZero m] (a : ℕ) (k : ℤ) (hodd : a % 2 = 1) (h3 : a % 3 ≠ 0) (hm : m = a ^ 2 + 324)
    (hk : (m : ℤ) ∣ 18 * k + a ∨ (m : ℤ) ∣ 18 * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_b18 m a k hodd h3 hm hk)

/-- **Theorem 9.12**: `GP(a² + b², k)` for every even `b ≥ 4`, every `a ≥ 3` with `a ≡ ±1 (mod b)` and `bk ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_unif (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0) (ha3 : 3 ≤ a)
    (ha : a % b = 1 ∨ a % b = b - 1) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_unif m a b k hb hbe ha3 ha hm hk)

/-- **Theorem 9.13 (E)**: `GP(a² + b², k)` for even `b ≥ 8` with `3 ∤ b`, `a ≡ b + 3 (mod 2b)` and `bk ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_unifE (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 4 ≤ b) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = b + 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_unifE m a b k hb hbe hb3 hb8 ha hm hk)

/-- **Theorem 9.13 (F)**: `GP(a² + b², k)` for even `b ≥ 8` with `3 ∤ b`, `a ≡ b − 3 (mod 2b)` and `bk ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_unifF (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 8 ≤ b) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (ha : a % (2 * b) = b - 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_unifF m a b k hb hbe hb3 ha hm hk)

/-- **Theorem 9.13 (T1)**: `GP(a² + b², k)` for `b ≥ 8` with `b ≡ 2 (mod 6)`, `a ≡ (b + 1)/3 (mod 2b)` and `bk ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_unifT1 (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 8 ≤ b) (hb6 : b % 6 = 2)
    (ha : a % (2 * b) = (b + 1) / 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_unifT1 m a b k hb hb6 ha hm hk)

/-- **Theorem 9.13 (T2)**: `GP(a² + b², k)` for `b ≥ 18` with `b ≡ 0 (mod 6)`, `gcd((b − 3)/3, b) = 1`, `a ≡ (b − 3)/3 (mod 2b)` and
`bk ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_unifT2 (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hb : 18 ≤ b) (hb6 : b % 6 = 0)
    (hcop : Nat.gcd ((b - 3) / 3) b = 1) (ha : a % (2 * b) = (b - 3) / 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_unifT2 m a b k hb hb6 hcop ha hm hk)

/-- **Theorem 9.14 (J)**: `GP(a² + b², k)` for even `b ≥ 8` with `3 ∤ b`, `a ≡ 2b − 3 (mod 2b)` and `bk ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_unifJ (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = 2 * b - 3) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_unifJ m a b k hbe hb3 hb8 ha hm hk)

/-- **Theorem 9.14 (K)**: `GP(a² + b², k)` for even `b ≥ 8` with `3 ∤ b`, `a ≡ 3 (mod 2b)`, `a > 3` and `bk ≡ ±a (mod m)`. -/
theorem fair_traversal_gp_unifK (m : ℕ) [NeZero m] (a b : ℕ) (k : ℤ) (hbe : b % 2 = 0) (hb3 : b % 3 ≠ 0)
    (hb8 : 8 ≤ b) (ha : a % (2 * b) = 3) (ha3 : 3 < a) (hm : m = a ^ 2 + b ^ 2)
    (hk : (m : ℤ) ∣ b * k + a ∨ (m : ℤ) ∣ b * k - a) :
    HasFairTraversal (gpGraph m k) :=
  (hasFairTraversal_iff _).2 (FTCheck.family_unifK m a b k hbe hb3 hb8 ha ha3 hm hk)


/-- **Theorem 2 (Geodesic Deletion and Cartesian products)**: if `G₁` and `G₂` are connected and `G₂`
satisfies the conclusion of #334, then so does `G₁ □ G₂`. -/
theorem geodesicDeletion_boxProd {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (hgd : HasGeodesicDeletion G₂) :
    HasGeodesicDeletion (G₁ □ G₂) := by
  exact (hasGeodesicDeletion_iff _).2 (GDProduct.gdPlus_boxProd h₁ h₂ ((hasGeodesicDeletion_iff G₂).1 hgd))

/-- **Theorem 5 (Geodesic Deletion for abelian Cayley graphs), in the form of #334**: all of #334's
hypotheses kept, an abelian labelling added. -/
theorem geodesicDeletion_of_abelian_labelling :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsVertexTransitive G → 3 ≤ Fintype.card V →
      HasAbelianLabelling G → HasGeodesicDeletion G := by
  intro V _ G hc hvt hn hlab
  obtain ⟨A, _, _, _, e, S, hG⟩ := hlab
  refine (hasGeodesicDeletion_iff G).2 ?_
  exact GDAbelian.main_abelian_cayley G hc hvt hn ⟨A, inferInstance, inferInstance, e, S, hG⟩

/-- **Theorem 5 in the paper's form**: every connected `Cay(A, S)` of a finite abelian group with
`|A| ≥ 3` satisfies the conclusion of #334. -/
theorem geodesicDeletion_cay (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A)
    (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hc : (cay A S h0 hneg).Connected)
    (hn : 3 ≤ Fintype.card A) :
    HasGeodesicDeletion (cay A S h0 hneg) := by
  exact (hasGeodesicDeletion_iff _).2 (GDAbelian.gd_abelian S (cay A S h0 hneg) (fun _ _ => Iff.rfl) hc hn)

/-- **Theorem 6 (degree at least 6)**: every connected `Cay(A, S)` of an abelian group (finite or not)
with `|S| ≥ 6` satisfies the conclusion of #334. -/
theorem geodesicDeletion_cay_of_six_le (A : Type) [AddCommGroup A] [DecidableEq A] (S : Finset A)
    (h0 : (0 : A) ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hc : (cay A S h0 hneg).Connected)
    (h6 : 6 ≤ S.card) :
    HasGeodesicDeletion (cay A S h0 hneg) := by
  exact (hasGeodesicDeletion_iff _).2
    (GDAbelian.gd_abelian_card_ge_six S (cay A S h0 hneg) (fun _ _ => Iff.rfl) hc h6)

end FairTraversal
