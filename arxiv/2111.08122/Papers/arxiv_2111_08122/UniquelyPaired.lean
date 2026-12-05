module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.SemidistributiveTrim
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.RelIso.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Uniquely Paired Lattices and Galois Graphs

This module formalizes Section 2 (Background) and Section 3 (Uniquely Paired Lattices and Galois
Graphs) of Colin Defant and Nathan Williams, *Semidistrim Lattices* (`arXiv:2111.08122v1`).

## Main declarations

- **Irreducibles and prime decompositions** (`JoinIrred`, `MeetIrred`,
  `le_iff_forall_supIrred`, `le_iff_forall_infIrred`, `isPrimePair_iff_partition`,
  `supPrime_iff_exists_primePair`, `infPrime_iff_exists_primePair`).
- **Maximal/minimal partner sets and pairings** (`pairedMeetSet`, `pairedJoinSet`,
  `isMeetSemidistributive_iff_existsUnique_pairedMeetSet`,
  `isJoinSemidistributive_iff_existsUnique_pairedJoinSet`,
  `supIrred_of_mem_pairedJoinSet`, `infIrred_of_mem_pairedMeetSet`,
  `IsLatticePairing`, `IsPairedLattice`, `IsUniquelyPairedLattice`, `uniquePairing`,
  `isLatticePairing_iff`, `IsLatticePairing.apply_eq_of_isPrimePair`).
- **Galois graphs** (`galoisGraph`, `galoisSimpleGraph`, `outNeighbors`, `inNeighbors`,
  `supPrime_iff_galoisGraph_trans`, `not_galoisGraph_symm_of_supPrime`).
- **Semidistributive, extremal, and trim pairings**
  (`isUniquelyPairedLattice_of_isSemidistributive`,
  `isUniquelyPairedLattice_of_isExtremalLattice`,
  `isUniquelyPairedLattice_of_isTrimLattice`, `ExtremalChainData`).

## Source correspondence

- Proposition 2.1: `supPrime_iff_exists_primePair`,
  `infPrime_iff_exists_primePair`, `isPrimePair_iff_partition`.
- Lemma 3.1: `supIrred_of_mem_pairedJoinSet`,
  `infIrred_of_mem_pairedMeetSet`.
- Definition 3.2: `IsLatticePairing`, `IsPairedLattice`,
  `IsUniquelyPairedLattice`, `uniquePairing`.
- Lemma 3.3: `isLatticePairing_iff`.
- Proposition 3.4: `IsLatticePairing.apply_eq_of_isPrimePair`.
- Definition 3.5: `galoisGraph`, `outNeighbors`, `inNeighbors`, `galoisSimpleGraph`.
- Proposition 3.6: `supPrime_iff_galoisGraph_trans`.
- Proposition 3.7: `not_galoisGraph_symm_of_supPrime`.
- Proposition 3.8:
  `isUniquelyPairedLattice_of_isSemidistributive`.
- Proposition 3.9: `isUniquelyPairedLattice_of_isExtremalLattice`.
- Corollary 3.10: `isUniquelyPairedLattice_of_isTrimLattice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_08122

/-! ### 1. Irreducible Elements, Duality, and Prime-Pair Partitions -/

section Irreducibles

/-- The type $\mathcal{J}_L$ of join-irreducible elements of a lattice `L`. -/
abbrev JoinIrred (L : Type*) [Lattice L] : Type _ := {j : L // SupIrred j}

/-- The type $\mathcal{M}_L$ of meet-irreducible elements of a lattice `L`. -/
abbrev MeetIrred (L : Type*) [Lattice L] : Type _ := {m : L // InfIrred m}

/-- Order-dual equivalence identifying $\mathcal{J}_{L^{\mathrm{op}}}$ with $\mathcal{M}_L$. -/
def joinIrredDualEquiv (L : Type*) [Lattice L] : JoinIrred Lᵒᵈ ≃ MeetIrred L where
  toFun j := ⟨OrderDual.ofDual j.1, j.2⟩
  invFun m := ⟨OrderDual.toDual m.1, m.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Order-dual equivalence identifying $\mathcal{M}_{L^{\mathrm{op}}}$ with $\mathcal{J}_L$. -/
def meetIrredDualEquiv (L : Type*) [Lattice L] : MeetIrred Lᵒᵈ ≃ JoinIrred L where
  toFun m := ⟨OrderDual.ofDual m.1, m.2⟩
  invFun j := ⟨OrderDual.toDual j.1, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_joinIrredDualEquiv {L : Type*} [Lattice L] (j : JoinIrred Lᵒᵈ) :
    ((joinIrredDualEquiv L j : MeetIrred L) : L) = OrderDual.ofDual (j : Lᵒᵈ) := by rfl

@[simp]
theorem coe_joinIrredDualEquiv_symm {L : Type*} [Lattice L] (m : MeetIrred L) :
    ((joinIrredDualEquiv L).symm m : Lᵒᵈ) = OrderDual.toDual (m : L) := by rfl

@[simp]
theorem coe_meetIrredDualEquiv {L : Type*} [Lattice L] (m : MeetIrred Lᵒᵈ) :
    ((meetIrredDualEquiv L m : JoinIrred L) : L) = OrderDual.ofDual (m : Lᵒᵈ) := by rfl

@[simp]
theorem coe_meetIrredDualEquiv_symm {L : Type*} [Lattice L] (j : JoinIrred L) :
    ((meetIrredDualEquiv L).symm j : Lᵒᵈ) = OrderDual.toDual (j : L) := by rfl

private lemma supIrred_map_orderIso {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    {j : L} (hj : SupIrred j) : SupIrred (e j) := by
  refine ⟨fun hmin ↦ hj.1 fun u hu ↦ e.le_iff_le.mp (hmin (e.monotone hu)), fun a b hab ↦ ?_⟩
  have hpre : e.symm a ⊔ e.symm b = j := by
    apply e.injective
    rw [e.map_sup, e.apply_symm_apply, e.apply_symm_apply, hab]
  rcases hj.2 hpre with h1 | h2
  · exact Or.inl (by rw [← h1, e.apply_symm_apply])
  · exact Or.inr (by rw [← h2, e.apply_symm_apply])

private lemma infIrred_map_orderIso {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    {m : L} (hm : InfIrred m) : InfIrred (e m) :=
  supIrred_map_orderIso e.dual hm

/-- Equivalence on join-irreducible elements induced by an order isomorphism `e : L ≃o M`. -/
def joinIrredOrderIsoEquiv {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M) :
    JoinIrred L ≃ JoinIrred M where
  toFun j := ⟨e j.1, supIrred_map_orderIso e j.2⟩
  invFun j := ⟨e.symm j.1, supIrred_map_orderIso e.symm j.2⟩
  left_inv j := Subtype.ext (e.symm_apply_apply j.1)
  right_inv j := Subtype.ext (e.apply_symm_apply j.1)

/-- Equivalence on meet-irreducible elements induced by an order isomorphism `e : L ≃o M`. -/
def meetIrredOrderIsoEquiv {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M) :
    MeetIrred L ≃ MeetIrred M where
  toFun m := ⟨e m.1, infIrred_map_orderIso e m.2⟩
  invFun m := ⟨e.symm m.1, infIrred_map_orderIso e.symm m.2⟩
  left_inv m := Subtype.ext (e.symm_apply_apply m.1)
  right_inv m := Subtype.ext (e.apply_symm_apply m.1)

@[simp]
theorem coe_joinIrredOrderIsoEquiv {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    (j : JoinIrred L) : (joinIrredOrderIsoEquiv e j : M) = e j.1 := by rfl

@[simp]
theorem coe_joinIrredOrderIsoEquiv_symm {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    (j : JoinIrred M) : ((joinIrredOrderIsoEquiv e).symm j : L) = e.symm j.1 := by rfl

@[simp]
theorem coe_meetIrredOrderIsoEquiv {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    (m : MeetIrred L) : (meetIrredOrderIsoEquiv e m : M) = e m.1 := by rfl

@[simp]
theorem coe_meetIrredOrderIsoEquiv_symm {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    (m : MeetIrred M) : ((meetIrredOrderIsoEquiv e).symm m : L) = e.symm m.1 := by rfl

/-- In a finite bounded lattice, `x ≤ y` iff every join-irreducible below `x` lies below `y`. -/
theorem le_iff_forall_supIrred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {x y : L} :
    x ≤ y ↔ ∀ j : L, SupIrred j → j ≤ x → j ≤ y := by
  refine ⟨fun hxy _ _ hjx ↦ hjx.trans hxy, fun h ↦ ?_⟩
  obtain ⟨s, hs_sup, hs_irred⟩ := exists_supIrred_decomposition x
  exact hs_sup ▸ Finset.sup_le fun j hj ↦ h j (hs_irred hj) (hs_sup ▸ Finset.le_sup (f := id) hj)

/-- In a finite bounded lattice, `x ≤ y` iff every meet-irreducible above `y` lies above `x`. -/
theorem le_iff_forall_infIrred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {x y : L} :
    x ≤ y ↔ ∀ m : L, InfIrred m → y ≤ m → x ≤ m := by
  simpa [supIrred_toDual] using
    (le_iff_forall_supIrred (L := Lᵒᵈ) (x := OrderDual.toDual y) (y := OrderDual.toDual x))

/-- Order isomorphisms preserve `Order.supIrredPred`. -/
theorem orderIso_supIrredPred {L M : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M) (j : L) :
    Order.supIrredPred (e j) = e (Order.supIrredPred j) := by
  by_cases hj : j = ⊥
  · subst hj; simp
  · refine le_antisymm ?_ ?_
    · rw [Order.supIrredPred_def]
      refine Finset.sup_le fun y hy ↦ ?_
      have hlt0 : y < e j := (Set.Finite.mem_toFinset _).mp hy
      have hlt : e.symm y < j := by simpa using e.symm.lt_iff_lt.mpr hlt0
      simpa using e.monotone (Order.le_supIrredPred_of_lt hlt)
    · rw [← e.le_symm_apply, Order.supIrredPred_def]
      refine Finset.sup_le fun x hx ↦ ?_
      have hlt : e x < e j := e.lt_iff_lt.mpr ((Set.Finite.mem_toFinset _).mp hx)
      exact e.le_symm_apply.mpr (Order.le_supIrredPred_of_lt hlt)

/-- Order isomorphisms preserve `Order.infIrredSucc`. -/
theorem orderIso_infIrredSucc {L M : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M) (m : L) :
    Order.infIrredSucc (e m) = e (Order.infIrredSucc m) := by
  have h := orderIso_supIrredPred e.dual (OrderDual.toDual m)
  exact OrderDual.toDual.injective (by simpa using h)

/-- Disjoint interval-partition characterization $L = [\hat{0}, m_0] \sqcup [j_0, \hat{1}]$ of a
prime pair `(j₀, m₀)` in a bounded lattice. -/
theorem isPrimePair_iff_partition {L : Type*} [Lattice L] [BoundedOrder L] {j₀ m₀ : L} :
    Order.IsPrimePair j₀ m₀ ↔
      Set.Icc (⊥ : L) m₀ ∪ Set.Icc j₀ ⊤ = Set.univ ∧
        Disjoint (Set.Icc (⊥ : L) m₀) (Set.Icc j₀ ⊤) := by
  rw [Order.isPrimePair_iff, Set.eq_univ_iff_forall, Set.disjoint_left]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
    · rcases h x with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨bot_le, h1⟩
      · exact Or.inr ⟨h2, le_top⟩
    · rcases h x with ⟨_, hnot⟩ | ⟨hnot, _⟩
      · exact hnot hx2.1
      · exact hnot hx1.2
  · rintro ⟨huniv, hdisj⟩ x
    rcases huniv x with hx1 | hx2
    · exact Or.inl ⟨hx1.2, fun hjx ↦ hdisj hx1 ⟨hjx, le_top⟩⟩
    · exact Or.inr ⟨fun hxm ↦ hdisj ⟨bot_le, hxm⟩ hx2, hx2.1⟩

/-- Markowsky's join-prime partition characterization (`prop:join_decomp`, first part): in a
finite bounded lattice, $j_0$ is join-prime iff $L = [\hat{0}, m_0] \sqcup [j_0, \hat{1}]$ for
some $m_0 \in L$. -/
theorem supPrime_iff_exists_primePair {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (j₀ : L) : SupPrime j₀ ↔ ∃ m₀ : L, Order.IsPrimePair j₀ m₀ :=
  Order.supPrime_iff_exists_isPrimePair j₀

/-- Markowsky's meet-prime partition characterization (`prop:join_decomp`, second part): in a
finite bounded lattice, $m_0$ is meet-prime iff $L = [\hat{0}, m_0] \sqcup [j_0, \hat{1}]$ for
some $j_0 \in L$. -/
theorem infPrime_iff_exists_primePair {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (m₀ : L) : InfPrime m₀ ↔ ∃ j₀ : L, Order.IsPrimePair j₀ m₀ :=
  Order.infPrime_iff_exists_isPrimePair m₀

end Irreducibles

/-! ### 2. Uniquely Paired Lattices (Section 3.1) -/

section UniquelyPaired

/-- For $j \in \mathcal{J}_L$, the set $\mathcal{M}_L(j) = \max\{z \in L : j_* = j \wedge z\}$. -/
def pairedMeetSet {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (j : JoinIrred L) : Set L :=
  {m : L | Maximal (fun z : L ↦ (j : L) ⊓ z = Order.supIrredPred (j : L)) m}

/-- For $m \in \mathcal{M}_L$, the set $\mathcal{J}_L(m) = \min\{z \in L : m^* = m \vee z\}$. -/
def pairedJoinSet {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (m : MeetIrred L) : Set L :=
  {j : L | Minimal (fun z : L ↦ (m : L) ⊔ z = Order.infIrredSucc (m : L)) j}

@[simp]
theorem mem_pairedMeetSet_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {j : JoinIrred L} {m : L} :
    m ∈ pairedMeetSet j ↔ Maximal (fun z : L ↦ (j : L) ⊓ z = Order.supIrredPred (j : L)) m :=
  Iff.rfl

@[simp]
theorem mem_pairedJoinSet_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {m : MeetIrred L} {j : L} :
    j ∈ pairedJoinSet m ↔ Minimal (fun z : L ↦ (m : L) ⊔ z = Order.infIrredSucc (m : L)) j :=
  Iff.rfl

/-- Order duality exchanges `pairedMeetSet` and `pairedJoinSet`. -/
theorem mem_pairedMeetSet_dual_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (j : JoinIrred Lᵒᵈ) (x : Lᵒᵈ) :
    x ∈ pairedMeetSet j ↔ OrderDual.ofDual x ∈ pairedJoinSet (joinIrredDualEquiv L j) := by
  have hpred : Order.supIrredPred (j : Lᵒᵈ) =
      OrderDual.toDual (Order.infIrredSucc (OrderDual.ofDual (j : Lᵒᵈ))) := by
    rw [← OrderDual.toDual_ofDual (j : Lᵒᵈ), Order.supIrredPred_toDual, OrderDual.ofDual_toDual]
  simp only [mem_pairedMeetSet_iff, mem_pairedJoinSet_iff, Maximal, Minimal, coe_joinIrredDualEquiv,
    hpred]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨congrArg OrderDual.ofDual h1, fun z hz hzx ↦ ?_⟩
    exact h2 (y := OrderDual.toDual z) (congrArg OrderDual.toDual hz) hzx
  · rintro ⟨h1, h2⟩
    refine ⟨congrArg OrderDual.toDual h1, fun z hz hxz ↦ ?_⟩
    exact h2 (y := OrderDual.ofDual z) (congrArg OrderDual.ofDual hz) hxz

/-- Order duality exchanges `pairedJoinSet` and `pairedMeetSet`. -/
theorem mem_pairedJoinSet_dual_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (m : MeetIrred Lᵒᵈ) (x : Lᵒᵈ) :
    x ∈ pairedJoinSet m ↔ OrderDual.ofDual x ∈ pairedMeetSet (meetIrredDualEquiv L m) := by
  have h := mem_pairedMeetSet_dual_iff (L := Lᵒᵈ) ((joinIrredDualEquiv Lᵒᵈ).symm m)
    (OrderDual.toDual (OrderDual.ofDual x))
  exact h.symm

/-- For every $j \in \mathcal{J}_L$, $\mathcal{M}_L(j)$ is nonempty. -/
theorem pairedMeetSet_nonempty {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (j : JoinIrred L) : (pairedMeetSet j).Nonempty := by
  have hmem : (j : L) ⊓ Order.supIrredPred (j : L) = Order.supIrredPred (j : L) :=
    inf_eq_right.mpr (Order.supIrredPred_le (j : L))
  obtain ⟨m, _, hm_eq, hm_max⟩ := Set.Finite.exists_le_maximal
    (Set.toFinite {z : L | (j : L) ⊓ z = Order.supIrredPred (j : L)}) hmem
  exact ⟨m, hm_eq, fun z hz hmz ↦ hm_max hz hmz⟩

/-- For every $m \in \mathcal{M}_L$, $\mathcal{J}_L(m)$ is nonempty. -/
theorem pairedJoinSet_nonempty {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (m : MeetIrred L) : (pairedJoinSet m).Nonempty := by
  obtain ⟨x, hx⟩ := pairedMeetSet_nonempty ((joinIrredDualEquiv L).symm m)
  exact ⟨OrderDual.ofDual x, by simpa using (mem_pairedMeetSet_dual_iff _ x).mp hx⟩

/-- Lemma 3.1 (`lem:contained_in_J`, first inclusion): for every $m \in \mathcal{M}_L$,
$\mathcal{J}_L(m) \subseteq \mathcal{J}_L$. -/
theorem supIrred_of_mem_pairedJoinSet {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {m : MeetIrred L} {y : L} (hy : y ∈ pairedJoinSet m) : SupIrred y := by
  rw [mem_pairedJoinSet_iff] at hy
  refine ⟨fun hmin ↦ ?_, fun a b hab ↦ ?_⟩
  · have hybot : y = ⊥ := isMin_iff_eq_bot.mp hmin
    have h1 := hy.1
    rw [hybot, sup_bot_eq] at h1
    exact (Order.lt_infIrredSucc m.2).ne h1
  · by_contra! hne
    have hlt_a : a < y := lt_of_le_of_ne (hab ▸ le_sup_left) hne.1
    have hlt_b : b < y := lt_of_le_of_ne (hab ▸ le_sup_right) hne.2
    have hle_m : ∀ u : L, u < y → u ≤ (m : L) := fun u huy ↦ by
      have hcov := Order.covBy_infIrredSucc m.2
      have hub : (m : L) ⊔ u ≤ Order.infIrredSucc (m : L) :=
        hy.1 ▸ sup_le_sup_left huy.le (m : L)
      rcases hcov.eq_or_eq le_sup_left hub with h_eq | h_eq
      · exact le_sup_right.trans h_eq.le
      · exact absurd (hy.2 h_eq huy.le) huy.not_ge
    have hy_le : y ≤ (m : L) := hab ▸ sup_le (hle_m a hlt_a) (hle_m b hlt_b)
    have h1 : (m : L) = Order.infIrredSucc (m : L) := (sup_eq_left.mpr hy_le).symm.trans hy.1
    exact (Order.lt_infIrredSucc m.2).ne h1

/-- Lemma 3.1 (`lem:contained_in_J`, second inclusion): for every $j \in \mathcal{J}_L$,
$\mathcal{M}_L(j) \subseteq \mathcal{M}_L$. -/
theorem infIrred_of_mem_pairedMeetSet {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {j : JoinIrred L} {m : L} (hm : m ∈ pairedMeetSet j) : InfIrred m := by
  have hd : OrderDual.toDual m ∈ pairedJoinSet (meetIrredDualEquiv L |>.symm j) := by
    rw [mem_pairedJoinSet_dual_iff]
    simpa using hm
  exact (supIrred_of_mem_pairedJoinSet hd).ofDual

/-- Freese–Ježek–Nation characterization: a finite bounded lattice is meet-semidistributive if and
only if $\mathcal{M}_L(j)$ is a singleton for every $j \in \mathcal{J}_L$. -/
theorem isMeetSemidistributive_iff_existsUnique_pairedMeetSet {L : Type*} [Lattice L]
    [BoundedOrder L] [Finite L] :
    Order.IsMeetSemidistributive L ↔ ∀ j : JoinIrred L, ∃! m : L, m ∈ pairedMeetSet j := by
  constructor
  · intro hMSD j
    exact (Order.isMeetSemidistributive_iff_existsUnique_maximal (L := L)).mp hMSD
      (Order.supIrredPred (j : L)) (j : L) (Order.supIrredPred_le (j : L))
  · intro hUniq
    rw [Order.isMeetSemidistributive_iff]
    intro x y z hxyz
    apply le_antisymm _ (le_inf inf_le_left (inf_le_right.trans le_sup_left))
    set a := x ⊓ y
    by_contra hnot
    let T : Set L := {u : L | u ≤ x ⊓ (y ⊔ z) ∧ ¬ u ≤ a}
    obtain ⟨j₀, ⟨hj₀_le, hj₀_not⟩, hj₀_min⟩ :=
      Set.Finite.exists_minimal (Set.toFinite T) ⟨x ⊓ (y ⊔ z), le_rfl, hnot⟩
    have hj₀ : SupIrred j₀ := by
      refine ⟨fun hmin ↦ hj₀_not ((isMin_iff_eq_bot.mp hmin).le.trans bot_le), fun u v huv ↦ ?_⟩
      by_contra! hne
      have hu_lt : u < j₀ := lt_of_le_of_ne (huv ▸ le_sup_left) hne.1
      have hv_lt : v < j₀ := lt_of_le_of_ne (huv ▸ le_sup_right) hne.2
      have hu_a : u ≤ a := by
        by_contra hua
        exact hu_lt.not_ge (hj₀_min ⟨hu_lt.le.trans hj₀_le, hua⟩ hu_lt.le)
      have hv_a : v ≤ a := by
        by_contra hva
        exact hv_lt.not_ge (hj₀_min ⟨hv_lt.le.trans hj₀_le, hva⟩ hv_lt.le)
      exact hj₀_not (huv ▸ sup_le hu_a hv_a)
    have hpred_le_a : Order.supIrredPred j₀ ≤ a := by
      by_contra hpa
      have hlt := Order.supIrredPred_lt hj₀
      exact hlt.not_ge (hj₀_min ⟨hlt.le.trans hj₀_le, hpa⟩ hlt.le)
    have hj₀_a : j₀ ⊓ a = Order.supIrredPred j₀ := by
      refine le_antisymm (Order.le_supIrredPred_of_lt ?_)
        (le_inf (Order.supIrredPred_le j₀) hpred_le_a)
      exact lt_of_le_of_ne inf_le_left fun heq ↦ hj₀_not (inf_eq_left.mp heq)
    have hj₀_x : j₀ ≤ x := hj₀_le.trans inf_le_left
    have hj₀_y : j₀ ⊓ y = Order.supIrredPred j₀ := by
      calc j₀ ⊓ y = (j₀ ⊓ x) ⊓ y := by rw [inf_eq_left.mpr hj₀_x]
        _ = j₀ ⊓ a := inf_assoc j₀ x y
        _ = Order.supIrredPred j₀ := hj₀_a
    have hj₀_z : j₀ ⊓ z = Order.supIrredPred j₀ := by
      calc j₀ ⊓ z = (j₀ ⊓ x) ⊓ z := by rw [inf_eq_left.mpr hj₀_x]
        _ = j₀ ⊓ (x ⊓ z) := inf_assoc j₀ x z
        _ = j₀ ⊓ a := by rw [← hxyz]
        _ = Order.supIrredPred j₀ := hj₀_a
    let S : Set L := {w : L | j₀ ⊓ w = Order.supIrredPred j₀}
    obtain ⟨m₁, hym₁, hm₁_eq, hm₁_max⟩ := Set.Finite.exists_le_maximal (Set.toFinite S) hj₀_y
    obtain ⟨m₂, hzm₂, hm₂_eq, hm₂_max⟩ := Set.Finite.exists_le_maximal (Set.toFinite S) hj₀_z
    obtain ⟨m, _, hm_uniq⟩ := hUniq ⟨j₀, hj₀⟩
    have hm₁ : m₁ = m := hm_uniq m₁ ⟨hm₁_eq, fun w hw hmw ↦ hm₁_max hw hmw⟩
    have hm₂ : m₂ = m := hm_uniq m₂ ⟨hm₂_eq, fun w hw hmw ↦ hm₂_max hw hmw⟩
    have hj₀_m : j₀ ≤ m₁ :=
      (hj₀_le.trans inf_le_right).trans (sup_le hym₁ (hm₁.symm ▸ hm₂ ▸ hzm₂))
    have hcontra : j₀ = Order.supIrredPred j₀ := (inf_eq_left.mpr hj₀_m).symm.trans hm₁_eq
    exact (Order.supIrredPred_lt hj₀).ne' hcontra

/-- Dual Freese–Ježek–Nation characterization: a finite bounded lattice is join-semidistributive if
and only if $\mathcal{J}_L(m)$ is a singleton for every $m \in \mathcal{M}_L$. -/
theorem isJoinSemidistributive_iff_existsUnique_pairedJoinSet {L : Type*} [Lattice L]
    [BoundedOrder L] [Finite L] :
    Order.IsJoinSemidistributive L ↔ ∀ m : MeetIrred L, ∃! j : L, j ∈ pairedJoinSet m := by
  rw [← Order.isMeetSemidistributive_orderDual_iff,
    isMeetSemidistributive_iff_existsUnique_pairedMeetSet]
  constructor
  · intro h m
    obtain ⟨x, hx, hx_uniq⟩ := h ((joinIrredDualEquiv L).symm m)
    refine ⟨OrderDual.ofDual x, ?_, fun y hy ↦ ?_⟩
    · simpa using (mem_pairedMeetSet_dual_iff _ x).mp hx
    · have hy' : OrderDual.toDual y ∈ pairedMeetSet ((joinIrredDualEquiv L).symm m) := by
        rw [mem_pairedMeetSet_dual_iff]
        simpa using hy
      exact congrArg OrderDual.ofDual (hx_uniq (OrderDual.toDual y) hy')
  · intro h j
    obtain ⟨y, hy, hy_uniq⟩ := h (joinIrredDualEquiv L j)
    refine ⟨OrderDual.toDual y, (mem_pairedMeetSet_dual_iff j _).mpr hy, fun x hx ↦ ?_⟩
    have hx' : OrderDual.ofDual x ∈ pairedJoinSet (joinIrredDualEquiv L j) :=
      (mem_pairedMeetSet_dual_iff j x).mp hx
    exact OrderDual.ofDual.injective (hy_uniq (OrderDual.ofDual x) hx')

/-- Definition 3.2 (`def:uniquely_paired`): a bijection
$\kappa : \mathcal{J}_L \simeq \mathcal{M}_L$ is a **pairing** on `L` if
$\kappa(j) \in \mathcal{M}_L(j)$ for all $j \in \mathcal{J}_L$ and
$\kappa^{-1}(m) \in \mathcal{J}_L(m)$ for all $m \in \mathcal{M}_L$. -/
def IsLatticePairing {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (κ : JoinIrred L ≃ MeetIrred L) : Prop :=
  (∀ j : JoinIrred L, (κ j : L) ∈ pairedMeetSet j) ∧
    (∀ m : MeetIrred L, (κ.symm m : L) ∈ pairedJoinSet m)

/-- Unfolding lemma for `IsLatticePairing`. -/
theorem isLatticePairing_def {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (κ : JoinIrred L ≃ MeetIrred L) :
    IsLatticePairing κ ↔
      (∀ j : JoinIrred L, (κ j : L) ∈ pairedMeetSet j) ∧
        (∀ m : MeetIrred L, (κ.symm m : L) ∈ pairedJoinSet m) :=
  Iff.rfl

/-- A finite bounded lattice `L` is **paired** if it admits at least one pairing. -/
def IsPairedLattice (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] : Prop :=
  ∃ κ : JoinIrred L ≃ MeetIrred L, IsLatticePairing κ

/-- Unfolding lemma for `IsPairedLattice`. -/
theorem isPairedLattice_def (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] :
    IsPairedLattice L ↔ ∃ κ : JoinIrred L ≃ MeetIrred L, IsLatticePairing κ := Iff.rfl

/-- Definition 3.2 (`def:uniquely_paired`): a finite bounded lattice `L` is **uniquely paired** if
it admits a unique pairing $\kappa_L : \mathcal{J}_L \simeq \mathcal{M}_L$. -/
def IsUniquelyPairedLattice (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] : Prop :=
  ∃! κ : JoinIrred L ≃ MeetIrred L, IsLatticePairing κ

/-- Unfolding lemma for `IsUniquelyPairedLattice`. -/
theorem isUniquelyPairedLattice_def (L : Type*) [Lattice L] [BoundedOrder L] [Finite L] :
    IsUniquelyPairedLattice L ↔ ∃! κ : JoinIrred L ≃ MeetIrred L, IsLatticePairing κ := Iff.rfl

/-- Every uniquely paired lattice is paired. -/
theorem IsUniquelyPairedLattice.isPairedLattice {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) : IsPairedLattice L :=
  let ⟨κ, hκ, _⟩ := hL; ⟨κ, hκ⟩

/-- The canonical unique pairing $\kappa_L : \mathcal{J}_L \simeq \mathcal{M}_L$ of a uniquely
paired lattice `L`. -/
noncomputable def uniquePairing {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) : JoinIrred L ≃ MeetIrred L :=
  hL.choose

/-- `uniquePairing hL` is a valid lattice pairing on `L`. -/
theorem uniquePairing_isLatticePairing {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) : IsLatticePairing (uniquePairing hL) :=
  hL.choose_spec.1

/-- Any pairing on a uniquely paired lattice `L` coincides with `uniquePairing hL`. -/
theorem eq_uniquePairing_of_isLatticePairing {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) {κ : JoinIrred L ≃ MeetIrred L} (hκ : IsLatticePairing κ) :
    κ = uniquePairing hL :=
  hL.choose_spec.2 κ hκ

/-- Lemma 3.3 (`lem:paired_check`): a bijection $\kappa : \mathcal{J}_L \simeq \mathcal{M}_L$ is a
pairing if and only if for every $j \in \mathcal{J}_L$ with $m = \kappa(j)$, we have
$j_* \le m$, $j \le m^*$, and $j \not\le m$. -/
theorem isLatticePairing_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (κ : JoinIrred L ≃ MeetIrred L) :
    IsLatticePairing κ ↔
      ∀ j : JoinIrred L,
        Order.supIrredPred (j : L) ≤ (κ j : L) ∧
        (j : L) ≤ Order.infIrredSucc (κ j : L) ∧
        ¬ (j : L) ≤ (κ j : L) := by
  constructor
  · rintro ⟨hM, _⟩ j
    have hm := (mem_pairedMeetSet_iff.mp (hM j))
    have hpred_le : Order.supIrredPred (j : L) ≤ (κ j : L) := hm.1 ▸ inf_le_right
    have hnot_le : ¬ (j : L) ≤ (κ j : L) := fun hle ↦
      (Order.supIrredPred_lt j.2).ne' ((inf_eq_left.mpr hle).symm.trans hm.1)
    have hsucc : (j : L) ≤ Order.infIrredSucc (κ j : L) := by
      have hle_inf : Order.supIrredPred (j : L) ≤ (j : L) ⊓ Order.infIrredSucc (κ j : L) :=
        hm.1 ▸ inf_le_inf_left (j : L) (Order.le_infIrredSucc (κ j : L))
      rcases (Order.supIrredPred_covBy j.2).eq_or_eq hle_inf inf_le_left with heq | heq
      · exact absurd (hm.2 heq (Order.le_infIrredSucc (κ j : L)))
          (Order.lt_infIrredSucc (κ j).2).not_ge
      · exact inf_eq_left.mp heq
    exact ⟨hpred_le, hsucc, hnot_le⟩
  · intro h
    refine ⟨fun j ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := h j
      rw [mem_pairedMeetSet_iff]
      have hinf : (j : L) ⊓ (κ j : L) = Order.supIrredPred (j : L) := by
        rcases (Order.supIrredPred_covBy j.2).eq_or_eq
          (le_inf (Order.supIrredPred_le (j : L)) h1) inf_le_left with heq | heq
        · exact heq
        · exact absurd (inf_eq_left.mp heq) h3
      refine ⟨hinf, fun x hx hmx ↦ ?_⟩
      by_contra hnot
      have hlt : (κ j : L) < x := lt_of_le_of_ne hmx fun heq ↦ hnot heq.symm.le
      have hsucc_le : Order.infIrredSucc (κ j : L) ≤ x := Order.infIrredSucc_le_of_lt hlt
      have hjx : (j : L) ≤ x := h2.trans hsucc_le
      exact (Order.supIrredPred_lt j.2).ne' ((inf_eq_left.mpr hjx).symm.trans hx)
    · set j := κ.symm m
      have hkj : κ j = m := κ.apply_symm_apply m
      obtain ⟨h1, h2, h3⟩ := h j
      rw [hkj] at h1 h2 h3
      rw [mem_pairedJoinSet_iff]
      have hsup : (m : L) ⊔ (j : L) = Order.infIrredSucc (m : L) := by
        rcases (Order.covBy_infIrredSucc m.2).eq_or_eq le_sup_left
          (sup_le (Order.le_infIrredSucc (m : L)) h2) with heq | heq
        · exact absurd (sup_eq_left.mp heq) h3
        · exact heq
      refine ⟨hsup, fun x hx hxj ↦ ?_⟩
      by_contra hnot
      have hlt : x < (j : L) := lt_of_le_of_ne hxj fun heq ↦ hnot heq.symm.le
      have hx_pred : x ≤ Order.supIrredPred (j : L) := Order.le_supIrredPred_of_lt hlt
      have hxm : x ≤ (m : L) := hx_pred.trans h1
      exact (Order.lt_infIrredSucc m.2).ne ((sup_eq_left.mpr hxm).symm.trans hx)

/-- If $\kappa$ is a pairing on `L`, then $j \wedge \kappa(j) = j_*$. -/
theorem IsLatticePairing.inf_eq_supIrredPred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {κ : JoinIrred L ≃ MeetIrred L} (hκ : IsLatticePairing κ) (j : JoinIrred L) :
    (j : L) ⊓ (κ j : L) = Order.supIrredPred (j : L) :=
  (mem_pairedMeetSet_iff.mp (hκ.1 j)).1

/-- If $\kappa$ is a pairing on `L`, then $\kappa(j) \vee j = \kappa(j)^*$. -/
theorem IsLatticePairing.sup_eq_infIrredSucc {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {κ : JoinIrred L ≃ MeetIrred L} (hκ : IsLatticePairing κ) (j : JoinIrred L) :
    (κ j : L) ⊔ (j : L) = Order.infIrredSucc (κ j : L) := by
  have hm := (mem_pairedJoinSet_iff.mp (hκ.2 (κ j))).1
  rwa [κ.symm_apply_apply] at hm

/-- If $\kappa$ is a pairing on `L`, then $j \not\le \kappa(j)$ for every $j \in \mathcal{J}_L$. -/
theorem IsLatticePairing.not_le {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {κ : JoinIrred L ≃ MeetIrred L} (hκ : IsLatticePairing κ) (j : JoinIrred L) :
    ¬ (j : L) ≤ (κ j : L) :=
  ((isLatticePairing_iff κ).mp hκ j).2.2

/-- If $\kappa$ is a pairing on `L`, then $j_* \le \kappa(j)$. -/
theorem IsLatticePairing.supIrredPred_le {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {κ : JoinIrred L ≃ MeetIrred L} (hκ : IsLatticePairing κ) (j : JoinIrred L) :
    Order.supIrredPred (j : L) ≤ (κ j : L) :=
  ((isLatticePairing_iff κ).mp hκ j).1

/-- If $\kappa$ is a pairing on `L`, then $j \le \kappa(j)^*$. -/
theorem IsLatticePairing.le_infIrredSucc {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {κ : JoinIrred L ≃ MeetIrred L} (hκ : IsLatticePairing κ) (j : JoinIrred L) :
    (j : L) ≤ Order.infIrredSucc (κ j : L) :=
  ((isLatticePairing_iff κ).mp hκ j).2.1

/-- Observation following Definition 3.2 (`main.tex` line 337): for a pairing $\kappa$ and
$j \in \mathcal{J}_L$, the elements $m = \kappa(j)$ and $j$ are comparable if and only if
$m = j_*$ and $j = m^*$. -/
theorem IsLatticePairing.comparable_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {κ : JoinIrred L ≃ MeetIrred L} (hκ : IsLatticePairing κ) (j : JoinIrred L) :
    ((κ j : L) ≤ (j : L) ∨ (j : L) ≤ (κ j : L)) ↔
      (κ j : L) = Order.supIrredPred (j : L) ∧ (j : L) = Order.infIrredSucc (κ j : L) := by
  constructor
  · rintro (hmj | hjm)
    · have hlt : (κ j : L) < (j : L) := lt_of_le_of_ne hmj fun h ↦ hκ.not_le j h.symm.le
      have hm_eq : (κ j : L) = Order.supIrredPred (j : L) :=
        le_antisymm (Order.le_supIrredPred_of_lt hlt) (hκ.supIrredPred_le j)
      have hj_eq : (j : L) = Order.infIrredSucc (κ j : L) :=
        le_antisymm (hκ.le_infIrredSucc j) (Order.infIrredSucc_le_of_lt hlt)
      exact ⟨hm_eq, hj_eq⟩
    · exact absurd hjm (hκ.not_le j)
  · rintro ⟨hm_eq, _⟩
    exact Or.inl (hm_eq.le.trans (Order.supIrredPred_le (j : L)))

/-- Dual bijection $\mathcal{J}_{L^{\mathrm{op}}} \simeq \mathcal{M}_{L^{\mathrm{op}}}$ associated
to $\kappa : \mathcal{J}_L \simeq \mathcal{M}_L$. -/
def dualPairingEquiv {L : Type*} [Lattice L] (κ : JoinIrred L ≃ MeetIrred L) :
    JoinIrred Lᵒᵈ ≃ MeetIrred Lᵒᵈ :=
  (joinIrredDualEquiv L).trans (κ.symm.trans (meetIrredDualEquiv L).symm)

@[simp]
theorem coe_dualPairingEquiv {L : Type*} [Lattice L] (κ : JoinIrred L ≃ MeetIrred L)
    (j : JoinIrred Lᵒᵈ) :
    ((dualPairingEquiv κ j : MeetIrred Lᵒᵈ) : Lᵒᵈ) =
      OrderDual.toDual (κ.symm (joinIrredDualEquiv L j) : L) := by rfl

@[simp]
theorem coe_dualPairingEquiv_symm {L : Type*} [Lattice L] (κ : JoinIrred L ≃ MeetIrred L)
    (m : MeetIrred Lᵒᵈ) :
    (((dualPairingEquiv κ).symm m : JoinIrred Lᵒᵈ) : Lᵒᵈ) =
      OrderDual.toDual (κ (meetIrredDualEquiv L m) : L) := by rfl

/-- `dualPairingEquiv κ` is a pairing on `Lᵒᵈ` iff `κ` is a pairing on `L`. -/
theorem isLatticePairing_dualPairingEquiv_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (κ : JoinIrred L ≃ MeetIrred L) :
    IsLatticePairing (dualPairingEquiv κ) ↔ IsLatticePairing κ := by
  rw [isLatticePairing_iff, isLatticePairing_iff]
  constructor
  · intro h j
    obtain ⟨h1, h2, h3⟩ := h ((joinIrredDualEquiv L).symm (κ j))
    simp only [coe_dualPairingEquiv, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      coe_joinIrredDualEquiv_symm, Order.supIrredPred_toDual, Order.infIrredSucc_toDual,
      OrderDual.toDual_le_toDual] at h1 h2 h3
    exact ⟨h2, h1, h3⟩
  · intro h j
    obtain ⟨h1, h2, h3⟩ := h (κ.symm (joinIrredDualEquiv L j))
    simp only [Equiv.apply_symm_apply] at h1 h2 h3
    have hpred : Order.supIrredPred (j : Lᵒᵈ) =
        OrderDual.toDual (Order.infIrredSucc (OrderDual.ofDual (j : Lᵒᵈ))) := by
      rw [← OrderDual.toDual_ofDual (j : Lᵒᵈ), Order.supIrredPred_toDual, OrderDual.ofDual_toDual]
    simp only [coe_dualPairingEquiv, hpred, Order.infIrredSucc_toDual, OrderDual.toDual_le_toDual]
    exact ⟨h2, h1, h3⟩

/-- Order duality preserves `IsPairedLattice`. -/
theorem isPairedLattice_orderDual_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] :
    IsPairedLattice Lᵒᵈ ↔ IsPairedLattice L := by
  refine ⟨?_, ?_⟩
  · rintro ⟨κ, hκ⟩
    exact ⟨dualPairingEquiv κ, (isLatticePairing_dualPairingEquiv_iff (L := Lᵒᵈ) κ).mpr hκ⟩
  · rintro ⟨κ, hκ⟩
    exact ⟨dualPairingEquiv κ, (isLatticePairing_dualPairingEquiv_iff κ).mpr hκ⟩

private lemma dualPairingEquiv_involutive {L : Type*} [Lattice L]
    (κ : JoinIrred L ≃ MeetIrred L) :
    dualPairingEquiv (dualPairingEquiv κ) = κ := by
  ext j
  rfl

/-- Order duality preserves `IsUniquelyPairedLattice`. -/
theorem isUniquelyPairedLattice_orderDual_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] :
    IsUniquelyPairedLattice Lᵒᵈ ↔ IsUniquelyPairedLattice L := by
  rw [isUniquelyPairedLattice_def, isUniquelyPairedLattice_def]
  refine ⟨fun ⟨κ, hκ, huniq⟩ ↦ ?_, fun ⟨κ, hκ, huniq⟩ ↦ ?_⟩
  · refine ⟨dualPairingEquiv κ, (isLatticePairing_dualPairingEquiv_iff (L := Lᵒᵈ) κ).mpr hκ,
      fun κ' hκ' ↦ ?_⟩
    have h1 := huniq (dualPairingEquiv κ') ((isLatticePairing_dualPairingEquiv_iff κ').mpr hκ')
    have h2 := congrArg dualPairingEquiv h1
    rwa [dualPairingEquiv_involutive] at h2
  · refine ⟨dualPairingEquiv κ, (isLatticePairing_dualPairingEquiv_iff κ).mpr hκ, fun κ' hκ' ↦ ?_⟩
    have h1 := huniq (dualPairingEquiv κ')
      ((isLatticePairing_dualPairingEquiv_iff (L := Lᵒᵈ) κ').mpr hκ')
    have h2 := congrArg dualPairingEquiv h1
    rwa [dualPairingEquiv_involutive (L := Lᵒᵈ)] at h2

/-- The unique pairing on `Lᵒᵈ` is `dualPairingEquiv (uniquePairing hL)`. -/
theorem uniquePairing_orderDual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) :
    uniquePairing (isUniquelyPairedLattice_orderDual_iff.mpr hL) =
      dualPairingEquiv (uniquePairing hL) :=
  (eq_uniquePairing_of_isLatticePairing _
    ((isLatticePairing_dualPairingEquiv_iff _).mpr (uniquePairing_isLatticePairing hL))).symm

/-- Transport of a pairing bijection along an order isomorphism `e : L ≃o M`. -/
def mapPairingEquiv {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    (κ : JoinIrred L ≃ MeetIrred L) : JoinIrred M ≃ MeetIrred M :=
  (joinIrredOrderIsoEquiv e).symm.trans (κ.trans (meetIrredOrderIsoEquiv e))

@[simp]
theorem coe_mapPairingEquiv {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M)
    (κ : JoinIrred L ≃ MeetIrred L) (j : JoinIrred M) :
    ((mapPairingEquiv e κ j : MeetIrred M) : M) =
      e (κ ((joinIrredOrderIsoEquiv e).symm j) : L) := by rfl

/-- Order isomorphisms preserve `IsLatticePairing`. -/
theorem isLatticePairing_mapPairingEquiv_iff {L M : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M) (κ : JoinIrred L ≃ MeetIrred L) :
    IsLatticePairing (mapPairingEquiv e κ) ↔ IsLatticePairing κ := by
  rw [isLatticePairing_iff, isLatticePairing_iff]
  constructor
  · intro h j
    obtain ⟨h1, h2, h3⟩ := h (joinIrredOrderIsoEquiv e j)
    simp only [coe_mapPairingEquiv, Equiv.symm_apply_apply, coe_joinIrredOrderIsoEquiv,
      orderIso_supIrredPred, orderIso_infIrredSucc, e.le_iff_le] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro h j
    set jL := (joinIrredOrderIsoEquiv e).symm j
    obtain ⟨h1, h2, h3⟩ := h jL
    have hj : (j : M) = e (jL : L) := (e.apply_symm_apply j.1).symm
    have hpred : Order.supIrredPred (j : M) = e (Order.supIrredPred (jL : L)) := by
      rw [hj, orderIso_supIrredPred]
    have hsucc : Order.infIrredSucc ((mapPairingEquiv e κ j : MeetIrred M) : M) =
        e (Order.infIrredSucc (κ jL : L)) := by
      rw [coe_mapPairingEquiv, orderIso_infIrredSucc]
    rw [hpred, hsucc, coe_mapPairingEquiv, hj, e.le_iff_le, e.le_iff_le, e.le_iff_le]
    exact ⟨h1, h2, h3⟩

/-- Order isomorphisms preserve `IsUniquelyPairedLattice`. -/
theorem isUniquelyPairedLattice_of_orderIso {L M : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M) (hL : IsUniquelyPairedLattice L) :
    IsUniquelyPairedLattice M := by
  refine ⟨mapPairingEquiv e (uniquePairing hL),
    (isLatticePairing_mapPairingEquiv_iff e _).mpr (uniquePairing_isLatticePairing hL),
    fun κ' hκ' ↦ ?_⟩
  have hpre : IsLatticePairing (mapPairingEquiv e.symm κ') :=
    (isLatticePairing_mapPairingEquiv_iff e.symm κ').mpr hκ'
  have heq := eq_uniquePairing_of_isLatticePairing hL hpre
  rw [← heq]
  ext j
  simp [mapPairingEquiv, joinIrredOrderIsoEquiv, meetIrredOrderIsoEquiv]

/-- Order isomorphisms commute with `uniquePairing`. -/
theorem uniquePairing_orderIso_apply {L M : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M) (hL : IsUniquelyPairedLattice L)
    (j : JoinIrred L) :
    ((uniquePairing (isUniquelyPairedLattice_of_orderIso e hL)
      (joinIrredOrderIsoEquiv e j) : MeetIrred M) : M) =
      e (uniquePairing hL j : L) := by
  have heq : mapPairingEquiv e (uniquePairing hL) =
      uniquePairing (isUniquelyPairedLattice_of_orderIso e hL) :=
    eq_uniquePairing_of_isLatticePairing (isUniquelyPairedLattice_of_orderIso e hL)
      ((isLatticePairing_mapPairingEquiv_iff e _).mpr (uniquePairing_isLatticePairing hL))
  rw [← heq]
  simp [coe_mapPairingEquiv]

/-- Every subsingleton (cardinality-1) lattice is uniquely paired, since $\mathcal{J}_L$ and
$\mathcal{M}_L$ are both empty. -/
theorem isUniquelyPairedLattice_of_subsingleton {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Subsingleton L] : IsUniquelyPairedLattice L := by
  have hJ : IsEmpty (JoinIrred L) := ⟨fun j ↦ j.2.ne_bot (Subsingleton.elim j.1 ⊥)⟩
  have hM : IsEmpty (MeetIrred L) := ⟨fun m ↦ m.2.ne_top (Subsingleton.elim m.1 ⊤)⟩
  refine ⟨Equiv.equivOfIsEmpty _ _, ⟨fun j ↦ hJ.elim j, fun m ↦ hM.elim m⟩, fun κ _ ↦ ?_⟩
  ext j
  exact hJ.elim j

/-- Proposition 3.4 (`prop:pairing`): if $\kappa$ is a pairing on `L` and $(j_0, m_0)$ is a prime
pair for `L`, then $\kappa(j_0) = m_0$. -/
theorem IsLatticePairing.apply_eq_of_isPrimePair {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {κ : JoinIrred L ≃ MeetIrred L} (hκ : IsLatticePairing κ) {j₀ m₀ : L}
    (hp : Order.IsPrimePair j₀ m₀) :
    (κ ⟨j₀, hp.supPrime.supIrred⟩ : L) = m₀ := by
  let j : JoinIrred L := ⟨j₀, hp.supPrime.supIrred⟩
  let m : MeetIrred L := ⟨m₀, hp.infPrime.infIrred⟩
  have hnot_succ : ¬ Order.infIrredSucc m₀ ≤ m₀ := (Order.lt_infIrredSucc m.2).not_ge
  have hj_le_succ : j₀ ≤ Order.infIrredSucc m₀ := (hp.le_or_le _).resolve_left hnot_succ
  have hlt_sup : m₀ < m₀ ⊔ j₀ :=
    lt_of_le_of_ne le_sup_left fun h ↦ hp.not_le (le_sup_right.trans h.symm.le)
  have hsup_eq : m₀ ⊔ j₀ = Order.infIrredSucc m₀ :=
    le_antisymm (sup_le (Order.le_infIrredSucc m₀) hj_le_succ) (Order.infIrredSucc_le_of_lt hlt_sup)
  have hj_min : j₀ ∈ pairedJoinSet m := by
    rw [mem_pairedJoinSet_iff]
    refine ⟨hsup_eq, fun z hz _ ↦ ?_⟩
    refine (hp.le_or_le z).resolve_left fun hzm ↦ ?_
    exact (Order.lt_infIrredSucc m.2).ne ((sup_eq_left.mpr hzm).symm.trans hz)
  have hsymm_mem : (κ.symm m : L) ∈ pairedJoinSet m := hκ.2 m
  have hge : j₀ ≤ (κ.symm m : L) := by
    refine (hp.le_or_le (κ.symm m : L)).resolve_left fun hle ↦ ?_
    exact (Order.lt_infIrredSucc m.2).ne ((sup_eq_left.mpr hle).symm.trans hsymm_mem.1)
  have hle : (κ.symm m : L) ≤ j₀ := hsymm_mem.2 hj_min.1 hge
  have hj_eq : κ.symm m = j := Subtype.ext (le_antisymm hle hge)
  exact congrArg Subtype.val (κ.eq_symm_apply.mp hj_eq.symm)

end UniquelyPaired

/-! ### 3. Galois Graphs (Section 3.2) -/

section GaloisGraph

/-- Definition 3.5: the **Galois graph** $G_L$ of a uniquely paired lattice `L` is the directed
graph on $\mathcal{J}_L$ with an edge $j \to j'$ iff $j \not\le \kappa_L(j')$ and $j \neq j'$. -/
noncomputable def galoisGraph {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) : Digraph (JoinIrred L) where
  Adj j j' := ¬ (j : L) ≤ (uniquePairing hL j' : L) ∧ j ≠ j'

/-- Edge characterization for `galoisGraph hL`. -/
@[simp, grind =]
theorem galoisGraph_adj {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j j' : JoinIrred L) :
    (galoisGraph hL).Adj j j' ↔ ¬ (j : L) ≤ (uniquePairing hL j' : L) ∧ j ≠ j' :=
  Iff.rfl

/-- `galoisGraph hL` has no self-loops. -/
theorem galoisGraph_irrefl {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j : JoinIrred L) :
    ¬ (galoisGraph hL).Adj j j :=
  fun h ↦ h.2 rfl

/-- Out-neighborhood $\mathrm{Out}(j) = \{j' \in \mathcal{J}_L : j \to j'\}$ in $G_L$. -/
def outNeighbors {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j : JoinIrred L) : Set (JoinIrred L) :=
  {j' : JoinIrred L | (galoisGraph hL).Adj j j'}

/-- In-neighborhood $\mathrm{In}(j) = \{j' \in \mathcal{J}_L : j' \to j\}$ in $G_L$. -/
def inNeighbors {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j : JoinIrred L) : Set (JoinIrred L) :=
  {j' : JoinIrred L | (galoisGraph hL).Adj j' j}

@[simp]
theorem mem_outNeighbors_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) {j j' : JoinIrred L} :
    j' ∈ outNeighbors hL j ↔ (galoisGraph hL).Adj j j' := Iff.rfl

@[simp]
theorem mem_inNeighbors_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) {j j' : JoinIrred L} :
    j' ∈ inNeighbors hL j ↔ (galoisGraph hL).Adj j' j := Iff.rfl

/-- The undirected Galois graph $\widetilde{G}_L$ (`main.tex` line 1306), obtained by forgetting
the edge orientations of $G_L$. -/
noncomputable def galoisSimpleGraph {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) : SimpleGraph (JoinIrred L) where
  Adj j j' := (galoisGraph hL).Adj j j' ∨ (galoisGraph hL).Adj j' j
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun j h ↦ h.elim (galoisGraph_irrefl hL j) (galoisGraph_irrefl hL j)⟩

@[simp]
theorem galoisSimpleGraph_adj {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j j' : JoinIrred L) :
    (galoisSimpleGraph hL).Adj j j' ↔
      (galoisGraph hL).Adj j j' ∨ (galoisGraph hL).Adj j' j :=
  Iff.rfl

/-- Under order duality $L \leftrightarrow L^{\mathrm{op}}$ and the bijection
$\kappa_L^{-1} \circ \mathrm{joinIrredDualEquiv} :
\mathcal{J}_{L^{\mathrm{op}}} \simeq \mathcal{J}_L$, edges in $G_{L^{\mathrm{op}}}$ are reversed
edges of $G_L$. -/
theorem galoisGraph_orderDual_adj {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j₁ j₂ : JoinIrred Lᵒᵈ) :
    (galoisGraph (isUniquelyPairedLattice_orderDual_iff.mpr hL)).Adj j₁ j₂ ↔
      (galoisGraph hL).Adj
        ((uniquePairing hL).symm (joinIrredDualEquiv L j₂))
        ((uniquePairing hL).symm (joinIrredDualEquiv L j₁)) := by
  simp only [galoisGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  rw [uniquePairing_orderDual hL, coe_dualPairingEquiv]
  have h1 : ((uniquePairing hL ((uniquePairing hL).symm (joinIrredDualEquiv L j₁)) :
      MeetIrred L) : L) = OrderDual.ofDual (j₁ : Lᵒᵈ) := by
    rw [Equiv.apply_symm_apply]; rfl
  rw [h1, eq_comm]
  exact Iff.rfl

/-- Proposition 3.7 (`prop:no_double_edges`): if $j \in \mathcal{J}_L$ is join-prime, then there is
no $j' \in \mathcal{J}_L$ with both $j \to j'$ and $j' \to j$ in $G_L$. -/
theorem not_galoisGraph_symm_of_supPrime {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) {j : JoinIrred L} (hj : SupPrime (j : L))
    (j' : JoinIrred L) :
    ¬ ((galoisGraph hL).Adj j j' ∧ (galoisGraph hL).Adj j' j) := by
  rintro ⟨⟨hj_not_m', hne⟩, ⟨hj'_not_m, _⟩⟩
  obtain ⟨m₀, hp⟩ := (Order.supPrime_iff_exists_isPrimePair (j : L)).mp hj
  have hκ := uniquePairing_isLatticePairing hL
  have hm_eq : (uniquePairing hL j : L) = m₀ := hκ.apply_eq_of_isPrimePair hp
  rw [← hm_eq] at hp
  set m := (uniquePairing hL j : L)
  set m' := (uniquePairing hL j' : L)
  have hm'_le_m : m' ≤ m := (hp.le_or_le m').resolve_right hj_not_m'
  have hm'_ne_m : m' ≠ m := fun heq ↦
    hne ((uniquePairing hL).injective (Subtype.ext heq)).symm
  have hm'_lt_m : m' < m := lt_of_le_of_ne hm'_le_m hm'_ne_m
  have hm'_max := mem_pairedMeetSet_iff.mp (hκ.1 j')
  have hne_pred : (j' : L) ⊓ m ≠ Order.supIrredPred (j' : L) := fun heq ↦
    hm'_lt_m.not_ge (hm'_max.2 heq hm'_lt_m.le)
  have hle_inf : Order.supIrredPred (j' : L) ≤ (j' : L) ⊓ m :=
    hm'_max.1 ▸ inf_le_inf_left (j' : L) hm'_lt_m.le
  rcases (Order.supIrredPred_covBy j'.2).eq_or_eq hle_inf inf_le_left with heq | heq
  · exact hne_pred heq
  · exact hj'_not_m (inf_eq_left.mp heq)

/-- Proposition 3.6 (`prop:no_prob`, Markowsky 1992 Remark 2): in a uniquely paired lattice `L`, a
join-irreducible element $j \in \mathcal{J}_L$ is join-prime if and only if $j' \to j''$ in $G_L$
whenever $j' \to j$ and $j \to j''$. -/
theorem supPrime_iff_galoisGraph_trans {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j : JoinIrred L) :
    SupPrime (j : L) ↔
      ∀ j' j'' : JoinIrred L,
        (galoisGraph hL).Adj j' j → (galoisGraph hL).Adj j j'' → (galoisGraph hL).Adj j' j'' := by
  have hκ := uniquePairing_isLatticePairing hL
  constructor
  · intro hj j' j'' hj'j hjj''
    obtain ⟨m₀, hp⟩ := (Order.supPrime_iff_exists_isPrimePair (j : L)).mp hj
    have hm_eq : (uniquePairing hL j : L) = m₀ := hκ.apply_eq_of_isPrimePair hp
    rw [← hm_eq] at hp
    have hj_le_j' : (j : L) ≤ (j' : L) := (hp.le_or_le (j' : L)).resolve_left hj'j.1
    refine ⟨fun hj'_le ↦ hjj''.1 (hj_le_j'.trans hj'_le), fun heq ↦ ?_⟩
    subst heq
    exact not_galoisGraph_symm_of_supPrime hL hj j' ⟨hjj'', hj'j⟩
  · intro htrans
    rw [Order.supPrime_iff_exists_isPrimePair]
    refine ⟨(uniquePairing hL j : L), fun x ↦ ?_⟩
    by_cases hjx : (j : L) ≤ x
    · exact Or.inr ⟨fun hxm ↦ hκ.not_le j (hjx.trans hxm), hjx⟩
    · refine Or.inl ⟨?_, hjx⟩
      have hex_m : ∃ m : MeetIrred L, x ≤ (m : L) ∧ ¬ (j : L) ≤ (m : L) := by
        by_contra! hall
        exact hjx (le_iff_forall_infIrred.mpr fun m hm hxm ↦ hall ⟨m, hm⟩ hxm)
      obtain ⟨m'', hxm'', hj_not_m''⟩ := hex_m
      set j'' := (uniquePairing hL).symm m''
      have hkj'' : uniquePairing hL j'' = m'' := (uniquePairing hL).apply_symm_apply m''
      by_cases hjj''_eq : j = j''
      · subst hjj''_eq
        rwa [hkj'']
      · have h_edge_out : (galoisGraph hL).Adj j j'' := ⟨hkj''.symm ▸ hj_not_m'', hjj''_eq⟩
        refine le_iff_forall_supIrred.mpr fun u hu hux ↦ ?_
        let j' : JoinIrred L := ⟨u, hu⟩
        have hj'ne : j' ≠ j := fun heq ↦ hjx (congrArg Subtype.val heq ▸ hux)
        by_contra hnot_le
        have h_edge_in : (galoisGraph hL).Adj j' j := ⟨hnot_le, hj'ne⟩
        have h_edge := htrans j' j'' h_edge_in h_edge_out
        exact h_edge.1 (hux.trans (hkj''.symm ▸ hxm''))

end GaloisGraph

/-! ### 4. Semidistributive, Extremal, and Trim Lattices are Uniquely Paired (Section 3.3) -/

section SemidistributiveAndExtremal

/-- Proposition 3.8 (`prop:semidistributive_uniquely_paired`): every finite semidistributive
bounded lattice is uniquely paired. -/
theorem isUniquelyPairedLattice_of_isSemidistributive {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Order.IsSemidistributive L] : IsUniquelyPairedLattice L := by
  have hM := (isMeetSemidistributive_iff_existsUnique_pairedMeetSet (L := L)).mp inferInstance
  have hJ := (isJoinSemidistributive_iff_existsUnique_pairedJoinSet (L := L)).mp inferInstance
  let toM : JoinIrred L → MeetIrred L := fun j ↦
    ⟨(hM j).choose, infIrred_of_mem_pairedMeetSet (hM j).choose_spec.1⟩
  let toJ : MeetIrred L → JoinIrred L := fun m ↦
    ⟨(hJ m).choose, supIrred_of_mem_pairedJoinSet (hJ m).choose_spec.1⟩
  have h_iff : ∀ (j : JoinIrred L) (m : MeetIrred L),
      (m : L) ∈ pairedMeetSet j ↔ (j : L) ∈ pairedJoinSet m := by
    intro j m
    constructor
    · intro hm
      have hpred : Order.supIrredPred (j : L) ≤ (m : L) := hm.1 ▸ inf_le_right
      have hnot : ¬ (j : L) ≤ (m : L) := fun hle ↦
        (Order.supIrredPred_lt j.2).ne' ((inf_eq_left.mpr hle).symm.trans hm.1)
      have hsucc : (j : L) ≤ Order.infIrredSucc (m : L) := by
        have hle_inf : Order.supIrredPred (j : L) ≤ (j : L) ⊓ Order.infIrredSucc (m : L) :=
          hm.1 ▸ inf_le_inf_left (j : L) (Order.le_infIrredSucc (m : L))
        rcases (Order.supIrredPred_covBy j.2).eq_or_eq hle_inf inf_le_left with heq | heq
        · exact absurd (hm.2 heq (Order.le_infIrredSucc (m : L)))
            (Order.lt_infIrredSucc m.2).not_ge
        · exact inf_eq_left.mp heq
      have hsup : (m : L) ⊔ (j : L) = Order.infIrredSucc (m : L) := by
        rcases (Order.covBy_infIrredSucc m.2).eq_or_eq le_sup_left
          (sup_le (Order.le_infIrredSucc (m : L)) hsucc) with heq | heq
        · exact absurd (sup_eq_left.mp heq) hnot
        · exact heq
      refine ⟨hsup, fun x hx hxj ↦ ?_⟩
      by_contra hlt_not
      have hlt : x < (j : L) := lt_of_le_of_ne hxj fun h ↦ hlt_not h.symm.le
      have hxm : x ≤ (m : L) := (Order.le_supIrredPred_of_lt hlt).trans hpred
      exact (Order.lt_infIrredSucc m.2).ne ((sup_eq_left.mpr hxm).symm.trans hx)
    · intro hj
      have hsucc : (j : L) ≤ Order.infIrredSucc (m : L) := hj.1 ▸ le_sup_right
      have hnot : ¬ (j : L) ≤ (m : L) := fun hle ↦
        (Order.lt_infIrredSucc m.2).ne ((sup_eq_left.mpr hle).symm.trans hj.1)
      have hpred : Order.supIrredPred (j : L) ≤ (m : L) := by
        have hsup_le : (m : L) ⊔ Order.supIrredPred (j : L) ≤ Order.infIrredSucc (m : L) :=
          hj.1 ▸ sup_le_sup_left (Order.supIrredPred_le (j : L)) (m : L)
        rcases (Order.covBy_infIrredSucc m.2).eq_or_eq le_sup_left hsup_le with heq | heq
        · exact le_sup_right.trans heq.le
        · exact absurd (hj.2 heq (Order.supIrredPred_le (j : L)))
            (Order.supIrredPred_lt j.2).not_ge
      have hinf : (j : L) ⊓ (m : L) = Order.supIrredPred (j : L) := by
        rcases (Order.supIrredPred_covBy j.2).eq_or_eq
          (le_inf (Order.supIrredPred_le (j : L)) hpred) inf_le_left with heq | heq
        · exact heq
        · exact absurd (inf_eq_left.mp heq) hnot
      refine ⟨hinf, fun x hx hmx ↦ ?_⟩
      by_contra hlt_not
      have hlt : (m : L) < x := lt_of_le_of_ne hmx fun h ↦ hlt_not h.symm.le
      have hjx : (j : L) ≤ x := hsucc.trans (Order.infIrredSucc_le_of_lt hlt)
      exact (Order.supIrredPred_lt j.2).ne' ((inf_eq_left.mpr hjx).symm.trans hx)
  let κ : JoinIrred L ≃ MeetIrred L :=
    { toFun := toM
      invFun := toJ
      left_inv := fun j ↦ Subtype.ext <|
        ((hJ (toM j)).choose_spec.2 (j : L) ((h_iff j (toM j)).mp (hM j).choose_spec.1)).symm
      right_inv := fun m ↦ Subtype.ext <|
        ((hM (toJ m)).choose_spec.2 (m : L) ((h_iff (toJ m) m).mpr (hJ m).choose_spec.1)).symm }
  have hκ : IsLatticePairing κ :=
    ⟨fun j ↦ (hM j).choose_spec.1, fun m ↦ (hJ m).choose_spec.1⟩
  refine ⟨κ, hκ, fun κ' hκ' ↦ ?_⟩
  ext j
  exact (hM j).choose_spec.2 (κ' j : L) (hκ'.1 j)

private lemma chain_monotone_of_covBy {L : Type*} [Preorder L] {n : ℕ} {c : ℕ → L}
    (hcov : ∀ i < n, c i ⋖ c (i + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : c a ≤ c b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact le_rfl
  | succ b ih =>
    rcases Nat.of_le_succ hab with hab' | rfl
    · exact (ih hab' (Nat.le_of_succ_le hb)).trans (hcov b (Nat.lt_of_succ_le hb)).le
    · exact le_rfl

private lemma chain_lt_of_covBy {L : Type*} [Preorder L] {n : ℕ} {c : ℕ → L}
    (hcov : ∀ i < n, c i ⋖ c (i + 1)) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : c a < c b :=
  lt_of_lt_of_le (hcov a (lt_of_lt_of_le hab hb)).lt
    (chain_monotone_of_covBy hcov (Nat.succ_le_of_lt hab) hb)

/-- Indexed join-irreducible/meet-irreducible data along a maximum-length saturated chain
$\bot = c_0 \lessdot c_1 \lessdot \cdots \lessdot c_n = \top$ of an extremal lattice. -/
structure ExtremalChainData (L : Type*) [Lattice L] [BoundedOrder L] (n : ℕ) (c : ℕ → L) where
  /-- Join-irreducible indexing along the chain steps `0, ..., n - 1`. -/
  joinOfIdx : Fin n ≃ JoinIrred L
  /-- Meet-irreducible indexing along the chain steps `0, ..., n - 1`. -/
  meetOfIdx : Fin n ≃ MeetIrred L
  /-- Step-join identity $j_i \vee c_i = c_{i+1}$. -/
  sup_eq : ∀ i : Fin n, (joinOfIdx i : L) ⊔ c i = c (i.1 + 1)
  /-- Step-meet identity $m_i \wedge c_{i+1} = c_i$. -/
  inf_eq : ∀ i : Fin n, (meetOfIdx i : L) ⊓ c (i.1 + 1) = c i

/-- Constructs `ExtremalChainData` from any saturated chain $c_0 \lessdot \cdots \lessdot c_n$ of
length $n = |\mathcal{J}_L| = |\mathcal{M}_L|$ in a finite bounded lattice. -/
noncomputable def extremalChainDataOfChain {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {n : ℕ} {c : ℕ → L} (hc0 : c 0 = ⊥) (hcn : c n = ⊤) (hcov : ∀ i < n, c i ⋖ c (i + 1))
    (hJ : Nat.card (JoinIrred L) = n) (hM : Nat.card (MeetIrred L) = n) :
    ExtremalChainData L n c := by
  classical
  let _ : Fintype (JoinIrred L) := Fintype.ofFinite _
  let _ : Fintype (MeetIrred L) := Fintype.ofFinite _
  have hexJ : ∀ j : JoinIrred L, ∃ i : Fin n, (j : L) ≤ c (i.1 + 1) ∧ ¬ (j : L) ≤ c i.1 := by
    intro j
    let P : ℕ → Prop := fun k ↦ k ≤ n ∧ (j : L) ≤ c k
    have hP : ∃ k, P k := ⟨n, le_rfl, hcn ▸ le_top⟩
    let k := Nat.find hP
    have hk_spec : k ≤ n ∧ (j : L) ≤ c k := Nat.find_spec hP
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
      j.2.ne_bot (le_bot_iff.mp (hc0 ▸ hk0 ▸ hk_spec.2))
    refine ⟨⟨k - 1, by omega⟩, by simpa [Nat.sub_add_cancel hk_pos] using hk_spec.2, fun hle ↦ ?_⟩
    exact Nat.find_min hP (Nat.sub_lt hk_pos Nat.one_pos) ⟨by omega, hle⟩
  let idxJ : JoinIrred L → Fin n := fun j ↦ (hexJ j).choose
  have hidxJ_surj : Function.Surjective idxJ := by
    intro i
    have hnot : ¬ c (i.1 + 1) ≤ c i.1 := (hcov i.1 i.2).lt.not_ge
    have hex_u : ∃ u : L, SupIrred u ∧ u ≤ c (i.1 + 1) ∧ ¬ u ≤ c i.1 := by
      by_contra! hall
      exact hnot (le_iff_forall_supIrred.mpr hall)
    obtain ⟨u, hu, hu_le, hu_not⟩ := hex_u
    let j : JoinIrred L := ⟨u, hu⟩
    refine ⟨j, ?_⟩
    have h1 := (hexJ j).choose_spec
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hu_not (h1.1.trans (chain_monotone_of_covBy hcov hlt (Nat.le_of_lt i.2)))
    · exact h1.2 (hu_le.trans (chain_monotone_of_covBy hcov hlt (Nat.le_of_lt (idxJ j).2)))
  have hcardJ : Fintype.card (JoinIrred L) = Fintype.card (Fin n) := by
    rw [← Nat.card_eq_fintype_card, hJ, Fintype.card_fin]
  have hbijJ : Function.Bijective idxJ :=
    (Fintype.bijective_iff_surjective_and_card idxJ).mpr ⟨hidxJ_surj, hcardJ⟩
  let eJ : Fin n ≃ JoinIrred L := (Equiv.ofBijective idxJ hbijJ).symm
  have hexM : ∀ m : MeetIrred L, ∃ i : Fin n, c i.1 ≤ (m : L) ∧ ¬ c (i.1 + 1) ≤ (m : L) := by
    intro m
    let Q : ℕ → Prop := fun k ↦ k ≤ n ∧ ¬ c k ≤ (m : L)
    have hQ : ∃ k, Q k := ⟨n, le_rfl, fun htop ↦ m.2.ne_top (top_le_iff.mp (hcn ▸ htop))⟩
    let k := Nat.find hQ
    have hk_spec : k ≤ n ∧ ¬ c k ≤ (m : L) := Nat.find_spec hQ
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
      hk_spec.2 (by rw [hk0, hc0]; exact bot_le)
    refine ⟨⟨k - 1, by omega⟩, ?_, by simpa [Nat.sub_add_cancel hk_pos] using hk_spec.2⟩
    by_contra hnot_le
    exact Nat.find_min hQ (Nat.sub_lt hk_pos Nat.one_pos) ⟨by omega, hnot_le⟩
  let idxM : MeetIrred L → Fin n := fun m ↦ (hexM m).choose
  have hidxM_surj : Function.Surjective idxM := by
    intro i
    have hnot : ¬ c (i.1 + 1) ≤ c i.1 := (hcov i.1 i.2).lt.not_ge
    have hex_v : ∃ v : L, InfIrred v ∧ c i.1 ≤ v ∧ ¬ c (i.1 + 1) ≤ v := by
      by_contra! hall
      exact hnot (le_iff_forall_infIrred.mpr hall)
    obtain ⟨v, hv, hv_ge, hv_not⟩ := hex_v
    let m : MeetIrred L := ⟨v, hv⟩
    refine ⟨m, ?_⟩
    have h1 := (hexM m).choose_spec
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact h1.2 ((chain_monotone_of_covBy hcov hlt (Nat.le_of_lt i.2)).trans hv_ge)
    · exact hv_not ((chain_monotone_of_covBy hcov hlt (Nat.le_of_lt (idxM m).2)).trans h1.1)
  have hcardM : Fintype.card (MeetIrred L) = Fintype.card (Fin n) := by
    rw [← Nat.card_eq_fintype_card, hM, Fintype.card_fin]
  have hbijM : Function.Bijective idxM :=
    (Fintype.bijective_iff_surjective_and_card idxM).mpr ⟨hidxM_surj, hcardM⟩
  let eM : Fin n ≃ MeetIrred L := (Equiv.ofBijective idxM hbijM).symm
  refine
    { joinOfIdx := eJ
      meetOfIdx := eM
      sup_eq := fun i ↦ by
        have h : (eJ i : L) ≤ c ((idxJ (eJ i)).1 + 1) ∧ ¬ (eJ i : L) ≤ c (idxJ (eJ i)).1 :=
          (hexJ (eJ i)).choose_spec
        have hi : idxJ (eJ i) = i := Equiv.ofBijective_apply_symm_apply idxJ hbijJ i
        rw [hi] at h
        rcases (hcov i.1 i.2).eq_or_eq le_sup_right (sup_le h.1 (hcov i.1 i.2).le) with heq | heq
        · exact absurd (le_sup_left.trans heq.le) h.2
        · exact heq
      inf_eq := fun i ↦ by
        have h : c (idxM (eM i)).1 ≤ (eM i : L) ∧ ¬ c ((idxM (eM i)).1 + 1) ≤ (eM i : L) :=
          (hexM (eM i)).choose_spec
        have hi : idxM (eM i) = i := Equiv.ofBijective_apply_symm_apply idxM hbijM i
        rw [hi] at h
        rcases (hcov i.1 i.2).eq_or_eq (le_inf h.1 (hcov i.1 i.2).le) inf_le_right with heq | heq
        · exact heq
        · exact absurd (heq.symm.le.trans inf_le_left) h.2 }

/-- Uniqueness of the step join-irreducible in `ExtremalChainData`: $j \vee c_i = c_{i+1}$ iff
$j = j_i$. -/
theorem ExtremalChainData.join_eq_iff {L : Type*} [Lattice L] [BoundedOrder L] {n : ℕ}
    {c : ℕ → L} (hcov : ∀ i < n, c i ⋖ c (i + 1)) (d : ExtremalChainData L n c)
    (j : JoinIrred L) (i : Fin n) :
    (j : L) ⊔ c i.1 = c (i.1 + 1) ↔ j = d.joinOfIdx i := by
  refine ⟨fun hsup ↦ ?_, fun h ↦ h ▸ d.sup_eq i⟩
  set k := d.joinOfIdx.symm j
  have hk : (j : L) ⊔ c k.1 = c (k.1 + 1) := by simpa [k] using d.sup_eq k
  suffices k = i by rw [← this]; exact (d.joinOfIdx.apply_symm_apply j).symm
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hj_le : (j : L) ≤ c i.1 :=
      (le_sup_left.trans hk.le).trans (chain_monotone_of_covBy hcov hlt (Nat.le_of_lt i.2))
    exact (hcov i.1 i.2).lt.ne ((sup_eq_right.mpr hj_le).symm.trans hsup)
  · have hj_le : (j : L) ≤ c k.1 :=
      (le_sup_left.trans hsup.le).trans (chain_monotone_of_covBy hcov hlt (Nat.le_of_lt k.2))
    exact (hcov k.1 k.2).lt.ne ((sup_eq_right.mpr hj_le).symm.trans hk)

/-- Uniqueness of the step meet-irreducible in `ExtremalChainData`: $m \wedge c_{i+1} = c_i$ iff
$m = m_i$. -/
theorem ExtremalChainData.meet_eq_iff {L : Type*} [Lattice L] [BoundedOrder L] {n : ℕ}
    {c : ℕ → L} (hcov : ∀ i < n, c i ⋖ c (i + 1)) (d : ExtremalChainData L n c)
    (m : MeetIrred L) (i : Fin n) :
    (m : L) ⊓ c (i.1 + 1) = c i.1 ↔ m = d.meetOfIdx i := by
  refine ⟨fun hinf ↦ ?_, fun h ↦ h ▸ d.inf_eq i⟩
  set k := d.meetOfIdx.symm m
  have hk : (m : L) ⊓ c (k.1 + 1) = c k.1 := by simpa [k] using d.inf_eq k
  suffices k = i by rw [← this]; exact (d.meetOfIdx.apply_symm_apply m).symm
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hc_le : c (k.1 + 1) ≤ (m : L) :=
      (chain_monotone_of_covBy hcov hlt (Nat.le_of_lt i.2)).trans (hinf.symm.le.trans inf_le_left)
    exact (hcov k.1 k.2).lt.ne' ((inf_eq_right.mpr hc_le).symm.trans hk)
  · have hc_le : c (i.1 + 1) ≤ (m : L) :=
      (chain_monotone_of_covBy hcov hlt (Nat.le_of_lt k.2)).trans (hk.symm.le.trans inf_le_left)
    exact (hcov i.1 i.2).lt.ne' ((inf_eq_right.mpr hc_le).symm.trans hinf)

/-- The pairing bijection $\kappa(j_i) = m_i$ induced by `ExtremalChainData` satisfies
`IsLatticePairing` and is the unique pairing on `L`. -/
theorem ExtremalChainData.isLatticePairing_and_unique {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] {n : ℕ} {c : ℕ → L} (hcov : ∀ i < n, c i ⋖ c (i + 1))
    (d : ExtremalChainData L n c) :
    IsLatticePairing (d.joinOfIdx.symm.trans d.meetOfIdx) ∧
      ∀ κ' : JoinIrred L ≃ MeetIrred L,
        IsLatticePairing κ' → κ' = d.joinOfIdx.symm.trans d.meetOfIdx := by
  set κ := d.joinOfIdx.symm.trans d.meetOfIdx
  have hκ : IsLatticePairing κ := by
    rw [isLatticePairing_iff]
    intro j
    set i := d.joinOfIdx.symm j
    have hj : d.joinOfIdx i = j := d.joinOfIdx.apply_symm_apply j
    have hki : κ j = d.meetOfIdx i := rfl
    have hsup_i : (j : L) ⊔ c i.1 = c (i.1 + 1) := hj ▸ d.sup_eq i
    have hinf_i : (κ j : L) ⊓ c (i.1 + 1) = c i.1 := hki ▸ d.inf_eq i
    have hpred_le_ci : Order.supIrredPred (j : L) ≤ c i.1 := by
      refine le_iff_forall_supIrred.mpr fun u hu hup ↦ ?_
      have hsup_u : u ⊔ c i.1 ≤ c (i.1 + 1) :=
        hsup_i ▸ sup_le_sup_right (hup.trans (Order.supIrredPred_le (j : L))) (c i.1)
      rcases (hcov i.1 i.2).eq_or_eq le_sup_right hsup_u with heq | heq
      · exact le_sup_left.trans heq.le
      · have hu_eq : (⟨u, hu⟩ : JoinIrred L) = d.joinOfIdx i :=
          (d.join_eq_iff hcov ⟨u, hu⟩ i).mp heq
        have hj_eq_u : u = (j : L) := congrArg Subtype.val (hu_eq.trans hj)
        exact absurd (hj_eq_u ▸ hup) (Order.supIrredPred_lt j.2).not_ge
    have hj_not_ci : ¬ (j : L) ≤ c i.1 := fun hle ↦
      (hcov i.1 i.2).lt.ne ((sup_eq_right.mpr hle).symm.trans hsup_i)
    have hpred_le_m : Order.supIrredPred (j : L) ≤ (κ j : L) :=
      hpred_le_ci.trans (hinf_i.symm.le.trans inf_le_left)
    have hj_not_m : ¬ (j : L) ≤ (κ j : L) := fun hle ↦
      hj_not_ci ((le_inf hle (le_sup_left.trans hsup_i.le)).trans hinf_i.le)
    have hci1_le_succ : c (i.1 + 1) ≤ Order.infIrredSucc (κ j : L) := by
      refine le_iff_forall_infIrred.mpr fun v hv hsucc_v ↦ ?_
      have hinf_v : c i.1 ≤ v ⊓ c (i.1 + 1) :=
        hinf_i ▸ inf_le_inf_right (c (i.1 + 1)) ((Order.le_infIrredSucc (κ j : L)).trans hsucc_v)
      rcases (hcov i.1 i.2).eq_or_eq hinf_v inf_le_right with heq | heq
      · have hv_eq : (⟨v, hv⟩ : MeetIrred L) = d.meetOfIdx i :=
          (d.meet_eq_iff hcov ⟨v, hv⟩ i).mp heq
        have hm_eq_v : v = (κ j : L) := congrArg Subtype.val (hv_eq.trans hki.symm)
        exact absurd (hm_eq_v ▸ hsucc_v) (Order.lt_infIrredSucc (κ j).2).not_ge
      · exact heq.symm.le.trans inf_le_left
    exact ⟨hpred_le_m, (le_sup_left.trans hsup_i.le).trans hci1_le_succ, hj_not_m⟩
  refine ⟨hκ, fun κ' hκ' ↦ ?_⟩
  by_contra hne
  let σ : Fin n ≃ Fin n := d.joinOfIdx.trans (κ'.trans d.meetOfIdx.symm)
  have hσ_ne : ∃ i : Fin n, σ i ≠ i := by
    by_contra! hall
    apply hne
    ext j
    have h1 := hall (d.joinOfIdx.symm j)
    have h2 : κ' j = d.meetOfIdx (d.joinOfIdx.symm j) := by
      simpa [σ] using congrArg d.meetOfIdx h1
    exact congrArg Subtype.val h2
  have hex_lt : ∃ i : Fin n, i.1 < (σ i).1 := by
    by_contra! hle
    have hsum : ∑ i : Fin n, (σ i).1 = ∑ i : Fin n, i.1 :=
      Fintype.sum_equiv σ (fun i ↦ (σ i).1) (fun i ↦ i.1) (fun _ ↦ rfl)
    obtain ⟨i₀, hi₀⟩ := hσ_ne
    have hlt₀ : (σ i₀).1 < i₀.1 := lt_of_le_of_ne (hle i₀) (Fin.val_ne_of_ne hi₀)
    have hsum_lt : ∑ i : Fin n, (σ i).1 < ∑ i : Fin n, i.1 :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt₀⟩
    exact hsum_lt.ne hsum
  obtain ⟨i, hlt⟩ := hex_lt
  set k := σ i
  have hki : κ' (d.joinOfIdx i) = d.meetOfIdx k := by simp [k, σ]
  have hj_le_ci1 : (d.joinOfIdx i : L) ≤ c (i.1 + 1) := le_sup_left.trans (d.sup_eq i).le
  have hci1_le_ck : c (i.1 + 1) ≤ c k.1 :=
    chain_monotone_of_covBy hcov (Nat.succ_le_of_lt hlt) (Nat.le_of_lt k.2)
  have hck_le_mk : c k.1 ≤ (d.meetOfIdx k : L) := (d.inf_eq k).symm.le.trans inf_le_left
  exact hκ'.not_le (d.joinOfIdx i) (hki ▸ (hj_le_ci1.trans (hci1_le_ck.trans hck_le_mk)))

/-- Proposition 3.9 (`prop:extremal_paired`): every finite extremal bounded lattice is uniquely
paired. -/
theorem isUniquelyPairedLattice_of_isExtremalLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Order.IsExtremalLattice L] : IsUniquelyPairedLattice L := by
  obtain ⟨n, c, hc0, hcn, hcov, _, hJ, hM⟩ := Order.IsExtremalLattice.exists_extremal_chain (L := L)
  let d := extremalChainDataOfChain hc0 hcn hcov hJ hM
  obtain ⟨hκ, huniq⟩ := d.isLatticePairing_and_unique hcov
  exact ⟨d.joinOfIdx.symm.trans d.meetOfIdx, hκ, huniq⟩

/-- Corollary 3.10: every finite trim lattice is uniquely paired. -/
theorem isUniquelyPairedLattice_of_isTrimLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Order.IsTrimLattice L] : IsUniquelyPairedLattice L :=
  isUniquelyPairedLattice_of_isExtremalLattice

/-- Exact order characterization of $m_i$ along an extremal chain: $z \le m_i$ iff
$c_{i+1} \not\le z \vee c_i$. -/
theorem ExtremalChainData.le_meet_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {n : ℕ} {c : ℕ → L} (hcov : ∀ i < n, c i ⋖ c (i + 1))
    (d : ExtremalChainData L n c) (i : Fin n) (z : L) :
    z ≤ (d.meetOfIdx i : L) ↔ ¬ c (i.1 + 1) ≤ z ⊔ c i.1 := by
  constructor
  · intro hzm hc
    have hci_le_m : c i.1 ≤ (d.meetOfIdx i : L) := (d.inf_eq i).symm.le.trans inf_le_left
    have hc1_le_m : c (i.1 + 1) ≤ (d.meetOfIdx i : L) := hc.trans (sup_le hzm hci_le_m)
    exact (hcov i.1 i.2).lt.ne' ((inf_eq_right.mpr hc1_le_m).symm.trans (d.inf_eq i))
  · intro hnot
    let S : Set L := {u : L | ¬ c (i.1 + 1) ≤ u ⊔ c i.1}
    obtain ⟨w, hzw, hw_mem, hw_max⟩ := Set.Finite.exists_le_maximal (Set.toFinite S) hnot
    have hw_sup_mem : w ⊔ c i.1 ∈ S := by simpa [S, sup_assoc] using hw_mem
    have hci_le_w : c i.1 ≤ w := le_sup_right.trans (hw_max hw_sup_mem le_sup_left)
    have hw_not_c1 : ¬ c (i.1 + 1) ≤ w := fun hc1 ↦ hw_mem (hc1.trans le_sup_left)
    have hw_inf : w ⊓ c (i.1 + 1) = c i.1 := by
      rcases (hcov i.1 i.2).eq_or_eq (le_inf hci_le_w (hcov i.1 i.2).le) inf_le_right with h | h
      · exact h
      · exact absurd (h.symm.le.trans inf_le_left) hw_not_c1
    have hw_irred : InfIrred w := by
      rw [Order.infIrred_iff_existsUnique_upperCovBy]
      have hw_ne_top : w ≠ ⊤ := fun htop ↦ hw_not_c1 (htop ▸ le_top)
      obtain ⟨v₀, hwv₀, hv₀_min⟩ := Set.Finite.exists_minimal
        (Set.toFinite {v : L | w < v}) ⟨⊤, lt_top_iff_ne_top.mpr hw_ne_top⟩
      have hcov₀ : w ⋖ v₀ := ⟨hwv₀, fun u hwu huv ↦ (hv₀_min hwu huv.le).not_gt huv⟩
      refine ⟨v₀, hcov₀, fun v hv_cov ↦ ?_⟩
      by_contra hne
      have hv₀_c1 : c (i.1 + 1) ≤ v₀ := by
        by_contra hnot₀
        have hv₀_mem : v₀ ∈ S := by
          simpa [S, sup_eq_left.mpr (hci_le_w.trans hcov₀.le)] using hnot₀
        exact hcov₀.lt.not_ge (hw_max hv₀_mem hcov₀.le)
      have hv_c1 : c (i.1 + 1) ≤ v := by
        by_contra hnot_v
        have hv_mem : v ∈ S := by
          simpa [S, sup_eq_left.mpr (hci_le_w.trans hv_cov.le)] using hnot_v
        exact hv_cov.lt.not_ge (hw_max hv_mem hv_cov.le)
      have hmeet_eq : v ⊓ v₀ = w := by
        rcases hv_cov.eq_or_eq (le_inf hv_cov.le hcov₀.le) inf_le_left with h | h
        · exact h
        · refine absurd (le_antisymm (inf_eq_left.mp h) ?_) hne
          rcases hcov₀.eq_or_eq (le_inf hv_cov.le hcov₀.le) inf_le_right with h' | h'
          · exact absurd (h'.symm.trans h) hv_cov.lt.ne
          · exact inf_eq_right.mp h'
      exact hw_not_c1 (hmeet_eq ▸ le_inf hv_c1 hv₀_c1)
    have hw_eq : (⟨w, hw_irred⟩ : MeetIrred L) = d.meetOfIdx i :=
      (d.meet_eq_iff hcov ⟨w, hw_irred⟩ i).mp hw_inf
    exact (congrArg Subtype.val hw_eq) ▸ hzw

/-- Dual order characterization of $j_i$ along an extremal chain: $j_i \le z$ iff
$z \wedge c_{i+1} \not\le c_i$. -/
theorem ExtremalChainData.join_le_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {n : ℕ} {c : ℕ → L} (hcov : ∀ i < n, c i ⋖ c (i + 1))
    (d : ExtremalChainData L n c) (i : Fin n) (z : L) :
    (d.joinOfIdx i : L) ≤ z ↔ ¬ z ⊓ c (i.1 + 1) ≤ c i.1 := by
  constructor
  · intro hjz hle
    have hj_le_c1 : (d.joinOfIdx i : L) ≤ c (i.1 + 1) := le_sup_left.trans (d.sup_eq i).le
    have hj_le_ci : (d.joinOfIdx i : L) ≤ c i.1 := (le_inf hjz hj_le_c1).trans hle
    exact (hcov i.1 i.2).lt.ne ((sup_eq_right.mpr hj_le_ci).symm.trans (d.sup_eq i))
  · intro hnot
    let S : Set L := {u : L | ¬ u ⊓ c (i.1 + 1) ≤ c i.1}
    obtain ⟨w, hwu, hw_mem, hw_min⟩ := Set.Finite.exists_le_minimal (Set.toFinite S) hnot
    have hw_inf_mem : w ⊓ c (i.1 + 1) ∈ S := by simpa [S, inf_assoc] using hw_mem
    have hw_le_c1 : w ≤ c (i.1 + 1) := (hw_min hw_inf_mem inf_le_left).trans inf_le_right
    have hw_not_ci : ¬ w ≤ c i.1 := fun hci ↦ hw_mem (inf_le_left.trans hci)
    have hw_sup : w ⊔ c i.1 = c (i.1 + 1) := by
      rcases (hcov i.1 i.2).eq_or_eq le_sup_right (sup_le hw_le_c1 (hcov i.1 i.2).le) with h | h
      · exact absurd (le_sup_left.trans h.le) hw_not_ci
      · exact h
    have hw_irred : SupIrred w := by
      rw [Order.supIrred_iff_existsUnique_lowerCovBy]
      have hw_ne_bot : w ≠ ⊥ := fun hbot ↦ hw_not_ci (hbot ▸ bot_le)
      obtain ⟨v₀, hv₀w, hv₀_max⟩ := Set.Finite.exists_maximal
        (Set.toFinite {v : L | v < w}) ⟨⊥, bot_lt_iff_ne_bot.mpr hw_ne_bot⟩
      have hcov₀ : v₀ ⋖ w := ⟨hv₀w, fun u huv huw ↦ (hv₀_max huw huv.le).not_gt huv⟩
      refine ⟨v₀, hcov₀, fun v hv_cov ↦ ?_⟩
      by_contra hne
      have hv₀_ci : v₀ ≤ c i.1 := by
        by_contra hnot₀
        have hv₀_mem : v₀ ∈ S := by
          simpa [S, inf_eq_left.mpr (hcov₀.le.trans hw_le_c1)] using hnot₀
        exact hcov₀.lt.not_ge (hw_min hv₀_mem hcov₀.le)
      have hv_ci : v ≤ c i.1 := by
        by_contra hnot_v
        have hv_mem : v ∈ S := by
          simpa [S, inf_eq_left.mpr (hv_cov.le.trans hw_le_c1)] using hnot_v
        exact hv_cov.lt.not_ge (hw_min hv_mem hv_cov.le)
      have hjoin_eq : v ⊔ v₀ = w := by
        rcases hv_cov.eq_or_eq le_sup_left (sup_le hv_cov.le hcov₀.le) with h | h
        · refine absurd (le_antisymm ?_ (sup_eq_left.mp h)) hne
          rcases hcov₀.eq_or_eq le_sup_right (sup_le hv_cov.le hcov₀.le) with h' | h'
          · exact sup_eq_right.mp h'
          · exact absurd (h.symm.trans h') hv_cov.lt.ne
        · exact h
      exact hw_not_ci (hjoin_eq ▸ sup_le hv_ci hv₀_ci)
    have hw_eq : (⟨w, hw_irred⟩ : JoinIrred L) = d.joinOfIdx i :=
      (d.join_eq_iff hcov ⟨w, hw_irred⟩ i).mp hw_sup
    exact (congrArg Subtype.val hw_eq) ▸ hwu

/-- Acyclicity of the Galois graph along an extremal chain
(`\cite[Theorem 2.4]{thomas2019rowmotion}`): every edge $j_a \to j_b$ in $G_L$ satisfies $b < a$. -/
theorem ExtremalChainData.galoisGraph_adj_lt {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {n : ℕ} {c : ℕ → L} (hcov : ∀ i < n, c i ⋖ c (i + 1)) (d : ExtremalChainData L n c)
    (hL : IsUniquelyPairedLattice L) {a b : Fin n}
    (hadj : (galoisGraph hL).Adj (d.joinOfIdx a) (d.joinOfIdx b)) : b < a := by
  have hκ_eq : uniquePairing hL = d.joinOfIdx.symm.trans d.meetOfIdx :=
    (eq_uniquePairing_of_isLatticePairing hL (d.isLatticePairing_and_unique hcov).1).symm
  by_contra hnot_lt
  rcases lt_or_eq_of_le (not_lt.mp hnot_lt) with hab | rfl
  · have hj_le_ca1 : (d.joinOfIdx a : L) ≤ c (a.1 + 1) := le_sup_left.trans (d.sup_eq a).le
    have hca1_le_cb : c (a.1 + 1) ≤ c b.1 :=
      chain_monotone_of_covBy hcov (Nat.succ_le_of_lt hab) (Nat.le_of_lt b.2)
    have hcb_le_mb : c b.1 ≤ (d.meetOfIdx b : L) := (d.inf_eq b).symm.le.trans inf_le_left
    have hkb : uniquePairing hL (d.joinOfIdx b) = d.meetOfIdx b := by simp [hκ_eq]
    exact hadj.1 (hkb ▸ (hj_le_ca1.trans (hca1_le_cb.trans hcb_le_mb)))
  · exact hadj.2 rfl

/-- Markowsky's sink-atom theorem (`\cite[Theorem 15]{markowsky92primes}`): for $n > 0$, the bottom
step $c_1$ of an extremal chain is a join-prime atom with empty out-neighborhood in $G_L$. -/
theorem ExtremalChainData.supPrime_atom_zero {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {n : ℕ} {c : ℕ → L} (hc0 : c 0 = ⊥) (hcov : ∀ i < n, c i ⋖ c (i + 1))
    (d : ExtremalChainData L n c) (hL : IsUniquelyPairedLattice L) (hn : 0 < n) :
    (d.joinOfIdx ⟨0, hn⟩ : L) = c 1 ∧
      ⊥ ⋖ c 1 ∧
      outNeighbors hL (d.joinOfIdx ⟨0, hn⟩) = ∅ ∧
      SupPrime (c 1) := by
  have hj0_eq : (d.joinOfIdx ⟨0, hn⟩ : L) = c 1 := by
    have hs := d.sup_eq ⟨0, hn⟩
    simpa [hc0] using hs
  have hcov0 : ⊥ ⋖ c 1 := hc0 ▸ hcov 0 hn
  have hout : outNeighbors hL (d.joinOfIdx ⟨0, hn⟩) = ∅ := by
    ext j'
    simp only [mem_outNeighbors_iff, Set.mem_empty_iff_false, iff_false]
    intro hadj
    obtain ⟨b, rfl⟩ := d.joinOfIdx.surjective j'
    exact Nat.not_lt_zero b.1 (d.galoisGraph_adj_lt hcov hL hadj)
  have hprime : SupPrime (c 1) := by
    rw [← hj0_eq, supPrime_iff_galoisGraph_trans hL]
    intro _ j'' _ hout_edge
    have hmem : j'' ∈ outNeighbors hL (d.joinOfIdx ⟨0, hn⟩) := hout_edge
    rw [hout] at hmem
    exact False.elim hmem
  exact ⟨hj0_eq, hcov0, hout, hprime⟩

end SemidistributiveAndExtremal

end Papers.arxiv_2111_08122
