module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.UniquelyPaired
public import Mathlib.Order.LatticeIntervals

import Mathlib.Data.Fintype.Card
import Mathlib.Order.Atoms.Finite

/-!
# Compatibly Dismantlable Lattices and Semidistributive Dismantling

This module formalizes Section 4.1 and the semidistributive part of Section 4.2 of Colin Defant
and Nathan Williams, *Semidistrim Lattices* (`arXiv:2111.08122v1`), including interval cover and
irreducible equivalences, Definition 4.1 (`IsCompatiblyDismantlable` and `IsDismantlingPair`),
order-isomorphism and order-duality invariance, the induced-subgraph structure of Galois graphs on
dismantling intervals (Proposition 4.2), and the proof that every finite semidistributive lattice is
compatibly dismantlable (Proposition 4.3). Trim dismantling (Proposition 4.4) is proved in
`Papers.arxiv_2111_08122.TrimDismantlable`.

## Main declarations

- **Interval irreducibles and order isomorphisms**: `iic_covBy_iff`, `ici_covBy_iff`,
  `icc_covBy_iff`, `iic_supIrred_iff`, `ici_infIrred_iff`, `iic_supIrredPred`, `ici_infIrredSucc`,
  `iicJoinIrredEquiv`, `iciMeetIrredEquiv`, `iicDualOrderIsoIci`, `iciDualOrderIsoIic`,
  `iccBotOrderIsoIic`, `iccTopOrderIsoIci`.
- **Compatibly dismantlable lattices and dismantling pairs**: `IsCompatiblyDismantlable`,
  `IsDismantlingPair`, `IsCompatiblyDismantlable.isUniquelyPairedLattice`,
  `isCompatiblyDismantlable_iff`, `isCompatiblyDismantlable_of_orderIso`,
  `isCompatiblyDismantlable_orderDual_iff`.
- **Galois graphs of dismantling intervals**: `dismantlingUpperAlphaEquiv`,
  `dismantlingLowerBetaEquiv`, `galoisGraph_dismantling_upper`, `galoisGraph_dismantling_lower`.
- **Semidistributive dismantling**: `isCompatiblyDismantlable_of_isSemidistributive`.

## Source correspondence

- Definition 4.1: `IsDismantlingPair`, `IsCompatiblyDismantlable`,
  `isCompatiblyDismantlable_iff`.
- Proposition 4.2: `galoisGraph_dismantling_upper`,
  `galoisGraph_dismantling_lower`.
- Proposition 4.3:
  `isCompatiblyDismantlable_of_isSemidistributive`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2111_08122

/-! ### 1. Interval Cover Relations, Irreducibles, and Semidistributivity -/

section IntervalPreliminaries

/-- Cover relation in a lower interval `Set.Iic v` agrees with the cover relation in `L`. -/
theorem iic_covBy_iff {L : Type*} [Preorder L] {v : L} {x y : Set.Iic v} :
    x ⋖ y ↔ (x : L) ⋖ (y : L) :=
  ⟨fun h ↦ ⟨h.lt, fun z hxz hzy ↦ h.2 (c := ⟨z, hzy.le.trans y.2⟩) hxz hzy⟩,
    fun h ↦ ⟨h.lt, fun _ hxz hzy ↦ h.2 hxz hzy⟩⟩

/-- Cover relation in an upper interval `Set.Ici u` agrees with the cover relation in `L`. -/
theorem ici_covBy_iff {L : Type*} [Preorder L] {u : L} {x y : Set.Ici u} :
    x ⋖ y ↔ (x : L) ⋖ (y : L) :=
  ⟨fun h ↦ ⟨h.lt, fun z hxz hzy ↦ h.2 (c := ⟨z, x.2.trans hxz.le⟩) hxz hzy⟩,
    fun h ↦ ⟨h.lt, fun _ hxz hzy ↦ h.2 hxz hzy⟩⟩

/-- Cover relation in a closed interval `Set.Icc u v` agrees with the cover relation in `L`. -/
theorem icc_covBy_iff {L : Type*} [Preorder L] {u v : L} {x y : Set.Icc u v} :
    x ⋖ y ↔ (x : L) ⋖ (y : L) :=
  ⟨fun h ↦ ⟨h.lt, fun z hxz hzy ↦ h.2 (c := ⟨z, x.2.1.trans hxz.le, hzy.le.trans y.2.2⟩) hxz hzy⟩,
    fun h ↦ ⟨h.lt, fun _ hxz hzy ↦ h.2 hxz hzy⟩⟩

/-- An element of a lower interval `Set.Iic v` is join-irreducible in `Set.Iic v` iff it is
join-irreducible in `L`. -/
theorem iic_supIrred_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {v : L}
    (x : Set.Iic v) : SupIrred x ↔ SupIrred (x : L) := by
  rw [Order.supIrred_iff_existsUnique_lowerCovBy, Order.supIrred_iff_existsUnique_lowerCovBy]
  constructor
  · rintro ⟨y, hy, huniq⟩
    refine ⟨y.1, iic_covBy_iff.mp hy, fun z hz ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨z, hz.le.trans x.2⟩ (iic_covBy_iff.mpr hz))
  · rintro ⟨z, hz, huniq⟩
    refine ⟨⟨z, hz.le.trans x.2⟩, iic_covBy_iff.mpr hz, fun y hy ↦ Subtype.ext ?_⟩
    exact huniq y.1 (iic_covBy_iff.mp hy)

/-- An element of an upper interval `Set.Ici u` is meet-irreducible in `Set.Ici u` iff it is
meet-irreducible in `L`. -/
theorem ici_infIrred_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {u : L}
    (x : Set.Ici u) : InfIrred x ↔ InfIrred (x : L) := by
  rw [Order.infIrred_iff_existsUnique_upperCovBy, Order.infIrred_iff_existsUnique_upperCovBy]
  constructor
  · rintro ⟨y, hy, huniq⟩
    refine ⟨y.1, ici_covBy_iff.mp hy, fun z hz ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨z, x.2.trans hz.le⟩ (ici_covBy_iff.mpr hz))
  · rintro ⟨z, hz, huniq⟩
    refine ⟨⟨z, x.2.trans hz.le⟩, ici_covBy_iff.mpr hz, fun y hy ↦ Subtype.ext ?_⟩
    exact huniq y.1 (ici_covBy_iff.mp hy)

/-- In a lower interval `Set.Iic v`, `Order.supIrredPred` agrees with `Order.supIrredPred` in
`L`. -/
theorem iic_supIrredPred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {v : L}
    (x : Set.Iic v) : ((Order.supIrredPred x : Set.Iic v) : L) = Order.supIrredPred (x : L) := by
  refine le_antisymm ?_ ?_
  · have hpred : Order.supIrredPred x = (Set.toFinite {y : Set.Iic v | y < x}).toFinset.sup id :=
      Order.supIrredPred_def x
    have hsup : ∀ s : Finset (Set.Iic v), ((s.sup id : Set.Iic v) : L) = s.sup Subtype.val := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s _ ih => simp [ih]
    rw [hpred, hsup]
    refine Finset.sup_le fun y hy ↦ ?_
    have hlt : (y : L) < (x : L) := (Set.Finite.mem_toFinset _).mp hy
    exact Order.le_supIrredPred_of_lt hlt
  · rw [Order.supIrredPred_def (x : L)]
    refine Finset.sup_le fun z hz ↦ ?_
    have hlt : z < (x : L) := (Set.Finite.mem_toFinset _).mp hz
    let z' : Set.Iic v := ⟨z, hlt.le.trans x.2⟩
    have hlt' : z' < x := hlt
    exact Subtype.mk_le_mk.mp (Order.le_supIrredPred_of_lt hlt')

/-- In an upper interval `Set.Ici u`, `Order.infIrredSucc` agrees with `Order.infIrredSucc` in
`L`. -/
theorem ici_infIrredSucc {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {u : L}
    (x : Set.Ici u) : ((Order.infIrredSucc x : Set.Ici u) : L) = Order.infIrredSucc (x : L) := by
  refine le_antisymm ?_ ?_
  · rw [Order.infIrredSucc_def (x : L)]
    refine Finset.le_inf fun z hz ↦ ?_
    have hlt : (x : L) < z := (Set.Finite.mem_toFinset _).mp hz
    let z' : Set.Ici u := ⟨z, x.2.trans hlt.le⟩
    have hlt' : x < z' := hlt
    exact Subtype.mk_le_mk.mp (Order.infIrredSucc_le_of_lt hlt')
  · have hsucc : Order.infIrredSucc x = (Set.toFinite {y : Set.Ici u | x < y}).toFinset.inf id :=
      Order.infIrredSucc_def x
    have hinf : ∀ s : Finset (Set.Ici u), ((s.inf id : Set.Ici u) : L) = s.inf Subtype.val := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s _ ih => simp [ih]
    rw [hsucc, hinf]
    refine Finset.le_inf fun y hy ↦ ?_
    have hlt : (x : L) < (y : L) := (Set.Finite.mem_toFinset _).mp hy
    exact Order.infIrredSucc_le_of_lt hlt

/-- Canonical equivalence $\mathcal{J}_{[\bot, v]} \simeq \{j \in \mathcal{J}_L : j \le v\}$. -/
def iicJoinIrredEquiv {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (v : L) :
    JoinIrred (Set.Iic v) ≃ {j : JoinIrred L // (j : L) ≤ v} where
  toFun j := ⟨⟨j.1.1, (iic_supIrred_iff j.1).mp j.2⟩, j.1.2⟩
  invFun j := ⟨⟨j.1.1, j.2⟩, (iic_supIrred_iff ⟨j.1.1, j.2⟩).mpr j.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_iicJoinIrredEquiv {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (v : L)
    (j : JoinIrred (Set.Iic v)) : ((iicJoinIrredEquiv v j).1 : L) = ((j : Set.Iic v) : L) := by
  rfl

@[simp]
theorem coe_iicJoinIrredEquiv_symm {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (v : L)
    (j : {j : JoinIrred L // (j : L) ≤ v}) :
    ((((iicJoinIrredEquiv v).symm j : JoinIrred (Set.Iic v)) : Set.Iic v) : L) = (j.1 : L) := by
  rfl

/-- Canonical equivalence $\mathcal{M}_{[u, \top]} \simeq \{m \in \mathcal{M}_L : u \le m\}$. -/
def iciMeetIrredEquiv {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (u : L) :
    MeetIrred (Set.Ici u) ≃ {m : MeetIrred L // u ≤ (m : L)} where
  toFun m := ⟨⟨m.1.1, (ici_infIrred_iff m.1).mp m.2⟩, m.1.2⟩
  invFun m := ⟨⟨m.1.1, m.2⟩, (ici_infIrred_iff ⟨m.1.1, m.2⟩).mpr m.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_iciMeetIrredEquiv {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (u : L)
    (m : MeetIrred (Set.Ici u)) : ((iciMeetIrredEquiv u m).1 : L) = ((m : Set.Ici u) : L) := by
  rfl

@[simp]
theorem coe_iciMeetIrredEquiv_symm {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (u : L)
    (m : {m : MeetIrred L // u ≤ (m : L)}) :
    ((((iciMeetIrredEquiv u).symm m : MeetIrred (Set.Ici u)) : Set.Ici u) : L) = (m.1 : L) := by
  rfl

/-- Canonical order isomorphism `(Set.Iic m)ᵒᵈ ≃o Set.Ici (toDual m)`. -/
def iicDualOrderIsoIci {L : Type*} [Preorder L] (m : L) :
    (Set.Iic m)ᵒᵈ ≃o Set.Ici (OrderDual.toDual m) where
  toFun x := ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
  invFun y := OrderDual.toDual ⟨OrderDual.ofDual y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem coe_iicDualOrderIsoIci {L : Type*} [Preorder L] (m : L) (x : (Set.Iic m)ᵒᵈ) :
    ((iicDualOrderIsoIci m x : Set.Ici (OrderDual.toDual m)) : Lᵒᵈ) =
      OrderDual.toDual ((OrderDual.ofDual x : Set.Iic m) : L) := by
  rfl

theorem coe_iicDualOrderIsoIci_symm {L : Type*} [Preorder L] (m : L)
    (y : Set.Ici (OrderDual.toDual m)) :
    ((OrderDual.ofDual ((iicDualOrderIsoIci m).symm y) : Set.Iic m) : L) =
      OrderDual.ofDual (y : Lᵒᵈ) := by
  rfl

/-- Canonical order isomorphism `(Set.Ici j)ᵒᵈ ≃o Set.Iic (toDual j)`. -/
def iciDualOrderIsoIic {L : Type*} [Preorder L] (j : L) :
    (Set.Ici j)ᵒᵈ ≃o Set.Iic (OrderDual.toDual j) where
  toFun x := ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
  invFun y := OrderDual.toDual ⟨OrderDual.ofDual y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem coe_iciDualOrderIsoIic {L : Type*} [Preorder L] (j : L) (x : (Set.Ici j)ᵒᵈ) :
    ((iciDualOrderIsoIic j x : Set.Iic (OrderDual.toDual j)) : Lᵒᵈ) =
      OrderDual.toDual ((OrderDual.ofDual x : Set.Ici j) : L) := by
  rfl

theorem coe_iciDualOrderIsoIic_symm {L : Type*} [Preorder L] (j : L)
    (y : Set.Iic (OrderDual.toDual j)) :
    ((OrderDual.ofDual ((iciDualOrderIsoIic j).symm y) : Set.Ici j) : L) =
      OrderDual.ofDual (y : Lᵒᵈ) := by
  rfl

/-- Canonical order isomorphism `Set.Icc (⊥ : L) v ≃o Set.Iic v`. -/
def iccBotOrderIsoIic {L : Type*} [Preorder L] [OrderBot L] (v : L) :
    Set.Icc (⊥ : L) v ≃o Set.Iic v where
  toFun x := ⟨x.1, x.2.2⟩
  invFun x := ⟨x.1, bot_le, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Canonical order isomorphism `Set.Icc u (⊤ : L) ≃o Set.Ici u`. -/
def iccTopOrderIsoIci {L : Type*} [Preorder L] [OrderTop L] (u : L) :
    Set.Icc u (⊤ : L) ≃o Set.Ici u where
  toFun x := ⟨x.1, x.2.1⟩
  invFun x := ⟨x.1, x.2, le_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

instance instIsJoinSemidistributiveIic {L : Type*} [Lattice L] [Order.IsJoinSemidistributive L]
    (v : L) : Order.IsJoinSemidistributive (Set.Iic v) where
  join_inf_eq x y z h :=
    Subtype.ext <| Order.IsJoinSemidistributive.join_inf_eq x.1 y.1 z.1 (congrArg Subtype.val h)

instance instIsMeetSemidistributiveIic {L : Type*} [Lattice L] [Order.IsMeetSemidistributive L]
    (v : L) : Order.IsMeetSemidistributive (Set.Iic v) where
  meet_sup_eq x y z h :=
    Subtype.ext <| Order.IsMeetSemidistributive.meet_sup_eq x.1 y.1 z.1 (congrArg Subtype.val h)

instance instIsSemidistributiveIic {L : Type*} [Lattice L] [Order.IsSemidistributive L] (v : L) :
    Order.IsSemidistributive (Set.Iic v) where

instance instIsJoinSemidistributiveIci {L : Type*} [Lattice L] [Order.IsJoinSemidistributive L]
    (u : L) : Order.IsJoinSemidistributive (Set.Ici u) where
  join_inf_eq x y z h :=
    Subtype.ext <| Order.IsJoinSemidistributive.join_inf_eq x.1 y.1 z.1 (congrArg Subtype.val h)

instance instIsMeetSemidistributiveIci {L : Type*} [Lattice L] [Order.IsMeetSemidistributive L]
    (u : L) : Order.IsMeetSemidistributive (Set.Ici u) where
  meet_sup_eq x y z h :=
    Subtype.ext <| Order.IsMeetSemidistributive.meet_sup_eq x.1 y.1 z.1 (congrArg Subtype.val h)

instance instIsSemidistributiveIci {L : Type*} [Lattice L] [Order.IsSemidistributive L] (u : L) :
    Order.IsSemidistributive (Set.Ici u) where

end IntervalPreliminaries

/-! ### 2. Compatibly Dismantlable Lattices and Dismantling Pairs (Section 4.1) -/

section CompatiblyDismantlable

/-- Definition 4.1 (`def:semidistrim`): a finite uniquely paired lattice `L` is **compatibly
dismantlable** if it has cardinality 1 (`Subsingleton L`) or admits a prime pair `(j₀, m₀)` whose
upper interval $L^0 = [j_0, \hat{1}]$ (`Set.Ici j₀`) and lower interval $L_0 = [\hat{0}, m_0]$
(`Set.Iic m₀`) are compatibly dismantlable with compatible irreducible bijections $\alpha$ and
$\beta$. -/
inductive IsCompatiblyDismantlable : ∀ (L : Type u) [Lattice L] [BoundedOrder L] [Finite L], Prop
  | subsingleton (L : Type u) [Lattice L] [BoundedOrder L] [Finite L] [Subsingleton L] :
      IsCompatiblyDismantlable L
  | dismantle {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
      (hL : IsUniquelyPairedLattice L) {j₀ m₀ : L} (hp : Order.IsPrimePair j₀ m₀)
      (hUpperUP : IsUniquelyPairedLattice (Set.Ici j₀))
      (hLowerUP : IsUniquelyPairedLattice (Set.Iic m₀))
      (hUpper : IsCompatiblyDismantlable (Set.Ici j₀))
      (hLower : IsCompatiblyDismantlable (Set.Iic m₀))
      (hα_irred : ∀ j : JoinIrred L, j₀ ≤ (uniquePairing hL j : L) →
        SupIrred (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀))
      (hα_bij : Function.Bijective
        (fun j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} ↦
          (⟨⟨j₀ ⊔ (j.1 : L), Set.mem_Ici.mpr le_sup_left⟩,
            hα_irred j.1 j.2⟩ : JoinIrred (Set.Ici j₀))))
      (hα_pair : ∀ (j : JoinIrred L) (hj : j₀ ≤ (uniquePairing hL j : L)),
        (((uniquePairing hUpperUP
          ⟨⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩ :
          MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) = (uniquePairing hL j : L))
      (hβ_irred : ∀ m : MeetIrred L, ((uniquePairing hL).symm m : L) ≤ m₀ →
        InfIrred (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀))
      (hβ_bij : Function.Bijective
        (fun m : {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} ↦
          (⟨⟨m₀ ⊓ (m.1 : L), Set.mem_Iic.mpr inf_le_left⟩,
            hβ_irred m.1 m.2⟩ : MeetIrred (Set.Iic m₀))))
      (hβ_pair : ∀ (m : MeetIrred L) (hm : ((uniquePairing hL).symm m : L) ≤ m₀),
        ((((uniquePairing hLowerUP).symm
          ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩ :
          JoinIrred (Set.Iic m₀)) : Set.Iic m₀) : L) = ((uniquePairing hL).symm m : L)) :
      IsCompatiblyDismantlable L

/-- Every compatibly dismantlable lattice is uniquely paired. -/
theorem IsCompatiblyDismantlable.isUniquelyPairedLattice {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (h : IsCompatiblyDismantlable L) : IsUniquelyPairedLattice L := by
  cases h with
  | subsingleton => exact isUniquelyPairedLattice_of_subsingleton
  | dismantle hL => exact hL

/-- Definition 4.1 (`def:semidistrim`): a prime pair `(j₀, m₀)` in a uniquely paired lattice `L`
is a **dismantling pair** if $L^0 = [j_0, \hat{1}]$ and $L_0 = [\hat{0}, m_0]$ are compatibly
dismantlable and satisfy the $\alpha$ and $\beta$ pairing-compatibility conditions. -/
structure IsDismantlingPair {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hL : IsUniquelyPairedLattice L) (j₀ m₀ : L) : Prop where
  /-- `(j₀, m₀)` is a prime pair for `L`. -/
  primePair : Order.IsPrimePair j₀ m₀
  /-- The upper interval $[j_0, \hat{1}]$ is compatibly dismantlable. -/
  upperDismantlable : IsCompatiblyDismantlable (Set.Ici j₀)
  /-- The lower interval $[\hat{0}, m_0]$ is compatibly dismantlable. -/
  lowerDismantlable : IsCompatiblyDismantlable (Set.Iic m₀)
  /-- Join-irreducibility of $\alpha(j) = j_0 \vee j$ in $[j_0, \hat{1}]$. -/
  alpha_supIrred : ∀ j : JoinIrred L, j₀ ≤ (uniquePairing hL j : L) →
    SupIrred (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀)
  /-- Bijectivity of $\alpha$ from $\{j \in \mathcal{J}_L : j_0 \le \kappa_L(j)\}$ onto
  $\mathcal{J}_{L^0}$. -/
  alpha_bijective : Function.Bijective
    (fun j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} ↦
      (⟨⟨j₀ ⊔ (j.1 : L), Set.mem_Ici.mpr le_sup_left⟩,
        alpha_supIrred j.1 j.2⟩ : JoinIrred (Set.Ici j₀)))
  /-- Pairing compatibility $\kappa_{L^0}(\alpha(j)) = \kappa_L(j)$. -/
  alpha_pairing : ∀ (j : JoinIrred L) (hj : j₀ ≤ (uniquePairing hL j : L)),
    (((uniquePairing upperDismantlable.isUniquelyPairedLattice
      ⟨⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, alpha_supIrred j hj⟩ :
      MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) = (uniquePairing hL j : L)
  /-- Meet-irreducibility of $\beta(m) = m_0 \wedge m$ in $[\hat{0}, m_0]$. -/
  beta_infIrred : ∀ m : MeetIrred L, ((uniquePairing hL).symm m : L) ≤ m₀ →
    InfIrred (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀)
  /-- Bijectivity of $\beta$ from $\{m \in \mathcal{M}_L : \kappa_L^{-1}(m) \le m_0\}$ onto
  $\mathcal{M}_{L_0}$. -/
  beta_bijective : Function.Bijective
    (fun m : {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} ↦
      (⟨⟨m₀ ⊓ (m.1 : L), Set.mem_Iic.mpr inf_le_left⟩,
        beta_infIrred m.1 m.2⟩ : MeetIrred (Set.Iic m₀)))
  /-- Pairing compatibility $\kappa_{L_0}^{-1}(\beta(m)) = \kappa_L^{-1}(m)$. -/
  beta_pairing : ∀ (m : MeetIrred L) (hm : ((uniquePairing hL).symm m : L) ≤ m₀),
    ((((uniquePairing lowerDismantlable.isUniquelyPairedLattice).symm
      ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, beta_infIrred m hm⟩ :
      JoinIrred (Set.Iic m₀)) : Set.Iic m₀) : L) = ((uniquePairing hL).symm m : L)

/-- Constructing `IsCompatiblyDismantlable L` from an `IsDismantlingPair`. -/
theorem IsDismantlingPair.isCompatiblyDismantlable {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀) :
    IsCompatiblyDismantlable L :=
  .dismantle hL hd.primePair hd.upperDismantlable.isUniquelyPairedLattice
    hd.lowerDismantlable.isUniquelyPairedLattice hd.upperDismantlable hd.lowerDismantlable
    hd.alpha_supIrred hd.alpha_bijective hd.alpha_pairing hd.beta_infIrred hd.beta_bijective
    hd.beta_pairing

/-- Characterization matching Definition 4.1 (`def:semidistrim`) verbatim: `L` is compatibly
dismantlable iff `Nat.card L = 1` or `L` is uniquely paired and admits a dismantling pair. -/
theorem isCompatiblyDismantlable_iff {L : Type u} [Lattice L] [BoundedOrder L] [Finite L] :
    IsCompatiblyDismantlable L ↔
      Nat.card L = 1 ∨
        ∃ (hL : IsUniquelyPairedLattice L) (j₀ m₀ : L), IsDismantlingPair hL j₀ m₀ := by
  constructor
  · intro h
    cases h with
    | subsingleton =>
      have : Unique L := ⟨⟨⊥⟩, fun x ↦ Subsingleton.elim x ⊥⟩
      exact Or.inl Nat.card_unique
    | dismantle hL hp _ _ hU hD hαi hαb hαp hβi hβb hβp =>
      exact Or.inr ⟨hL, _, _, ⟨hp, hU, hD, hαi, hαb, hαp, hβi, hβb, hβp⟩⟩
  · rintro (hcard | ⟨_, _, _, hd⟩)
    · let _ : Fintype L := Fintype.ofFinite L
      rw [Nat.card_eq_fintype_card] at hcard
      have : Subsingleton L := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      exact .subsingleton L
    · exact hd.isCompatiblyDismantlable

/-- A nontrivial compatibly dismantlable lattice admits a dismantling pair. -/
theorem IsCompatiblyDismantlable.exists_isDismantlingPair {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [Nontrivial L] (h : IsCompatiblyDismantlable L) :
    ∃ j₀ m₀ : L, IsDismantlingPair h.isUniquelyPairedLattice j₀ m₀ := by
  cases h with
  | subsingleton => exact False.elim (not_subsingleton L inferInstance)
  | dismantle hL hp _ _ hU hD hαi hαb hαp hβi hβb hβp =>
    exact ⟨_, _, ⟨hp, hU, hD, hαi, hαb, hαp, hβi, hβb, hβp⟩⟩

/-- Canonical bijection $\alpha : \{j \in \mathcal{J}_L : j_0 \le \kappa_L(j)\} \simeq
\mathcal{J}_{[j_0, \top]}$ associated to a dismantling pair. -/
noncomputable def dismantlingUpperAlphaEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀) :
    {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} ≃ JoinIrred (Set.Ici j₀) :=
  Equiv.ofBijective _ hd.alpha_bijective

@[simp]
theorem coe_dismantlingUpperAlphaEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀)
    (j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)}) :
    (((dismantlingUpperAlphaEquiv hd j : JoinIrred (Set.Ici j₀)) : Set.Ici j₀) : L) =
      j₀ ⊔ (j.1 : L) := by
  rfl

/-- Canonical bijection $\beta : \{m \in \mathcal{M}_L : \kappa_L^{-1}(m) \le m_0\} \simeq
\mathcal{M}_{[\bot, m_0]}$ associated to a dismantling pair. -/
noncomputable def dismantlingLowerBetaEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀) :
    {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} ≃ MeetIrred (Set.Iic m₀) :=
  Equiv.ofBijective _ hd.beta_bijective

@[simp]
theorem coe_dismantlingLowerBetaEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀)
    (m : {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀}) :
    (((dismantlingLowerBetaEquiv hd m : MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : L) =
      m₀ ⊓ (m.1 : L) := by
  rfl

/-- Pairing compatibility on the upper dismantling interval $L^0 = [j_0, \top]$ stated in terms of
`dismantlingUpperAlphaEquiv`. -/
@[simp]
theorem IsDismantlingPair.uniquePairing_upper_apply {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀)
    (j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)}) :
    (((uniquePairing hd.upperDismantlable.isUniquelyPairedLattice
      (dismantlingUpperAlphaEquiv hd j) : MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) =
      (uniquePairing hL j.1 : L) :=
  hd.alpha_pairing j.1 j.2

/-- Forward pairing formula on the lower dismantling interval $L_0 = [\bot, m_0]$: for every
$j \in \mathcal{J}_{L_0}$, $\kappa_{L_0}(j) = m_0 \wedge \kappa_L(j)$. -/
theorem IsDismantlingPair.uniquePairing_lower_apply {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀)
    (j : JoinIrred (Set.Iic m₀)) :
    (((uniquePairing hd.lowerDismantlable.isUniquelyPairedLattice j :
      MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : L) =
      m₀ ⊓ (uniquePairing hL (iicJoinIrredEquiv m₀ j).1 : L) := by
  let jL : JoinIrred L := ⟨(j.1 : L), (iic_supIrred_iff j.1).mp j.2⟩
  let m : MeetIrred L := uniquePairing hL jL
  have hm : ((uniquePairing hL).symm m : L) ≤ m₀ := by
    rw [Equiv.symm_apply_apply]
    exact j.1.2
  have hbp := hd.beta_pairing m hm
  rw [Equiv.symm_apply_apply] at hbp
  let m₀' : MeetIrred (Set.Iic m₀) :=
    ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hd.beta_infIrred m hm⟩
  have hsymm_eq : (uniquePairing hd.lowerDismantlable.isUniquelyPairedLattice).symm m₀' = j :=
    Subtype.ext (Subtype.ext hbp)
  have happ : uniquePairing hd.lowerDismantlable.isUniquelyPairedLattice j = m₀' :=
    (uniquePairing hd.lowerDismantlable.isUniquelyPairedLattice).eq_symm_apply.mp hsymm_eq.symm
  exact congrArg (fun x : MeetIrred (Set.Iic m₀) ↦ ((x : Set.Iic m₀) : L)) happ

/-- Order isomorphisms preserve `IsCompatiblyDismantlable`. -/
theorem isCompatiblyDismantlable_of_orderIso {L : Type u} {M : Type v} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M)
    (h : IsCompatiblyDismantlable L) : IsCompatiblyDismantlable M := by
  induction h generalizing M with
  | subsingleton L =>
    have : Subsingleton M := e.symm.injective.subsingleton
    exact .subsingleton M
  | @dismantle L _ _ _ hL j₀ m₀ hp hU_UP hD_UP _ _ hαi hαb hαp hβi hβb hβp ihU ihD =>
    let hM : IsUniquelyPairedLattice M := isUniquelyPairedLattice_of_orderIso e hL
    have hpM : Order.IsPrimePair (e j₀) (e m₀) := fun y ↦ by
      rcases hp (e.symm y) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simpa using e.monotone h1, fun hj ↦ h2 (e.le_symm_apply.mpr hj)⟩
      · exact Or.inr ⟨fun hy ↦ h1 (e.symm_apply_le.mpr hy), by simpa using e.monotone h2⟩
    let eU : Set.Ici j₀ ≃o Set.Ici (e j₀) :=
      { toFun := fun x ↦ ⟨e x.1, Set.mem_Ici.mpr (e.monotone x.2)⟩
        invFun := fun y ↦ ⟨e.symm y.1, Set.mem_Ici.mpr (e.le_symm_apply.mpr y.2)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := e.le_iff_le }
    let eD : Set.Iic m₀ ≃o Set.Iic (e m₀) :=
      { toFun := fun x ↦ ⟨e x.1, Set.mem_Iic.mpr (e.monotone x.2)⟩
        invFun := fun y ↦ ⟨e.symm y.1, Set.mem_Iic.mpr (e.symm_apply_le.mpr y.2)⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := e.le_iff_le }
    have heU_coe : ∀ x : Set.Ici j₀, ((eU x : Set.Ici (e j₀)) : M) = e (x : L) := fun _ ↦ rfl
    have heD_coe : ∀ x : Set.Iic m₀, ((eD x : Set.Iic (e m₀)) : M) = e (x : L) := fun _ ↦ rfl
    have hUM := ihU eU
    have hDM := ihD eD
    have h_pair_symm : ∀ jM : JoinIrred M,
        (uniquePairing hM jM : M) =
          e (uniquePairing hL ((joinIrredOrderIsoEquiv e).symm jM) : L) := by
      intro jM
      simpa using uniquePairing_orderIso_apply e hL ((joinIrredOrderIsoEquiv e).symm jM)
    have h_inv_symm : ∀ mM : MeetIrred M,
        ((uniquePairing hM).symm mM : M) =
          e ((uniquePairing hL).symm ((meetIrredOrderIsoEquiv e).symm mM) : L) := by
      intro mM
      set jL := (uniquePairing hL).symm ((meetIrredOrderIsoEquiv e).symm mM)
      have h1 := uniquePairing_orderIso_apply e hL jL
      have h2 : uniquePairing hM (joinIrredOrderIsoEquiv e jL) = mM := by
        apply Subtype.ext
        rw [h1]
        have hjL_app : uniquePairing hL jL = (meetIrredOrderIsoEquiv e).symm mM :=
          (uniquePairing hL).apply_symm_apply _
        rw [hjL_app, coe_meetIrredOrderIsoEquiv_symm, e.apply_symm_apply]
      rw [← h2, Equiv.symm_apply_apply, coe_joinIrredOrderIsoEquiv]
    have hαiM : ∀ jM : JoinIrred M, e j₀ ≤ (uniquePairing hM jM : M) →
        SupIrred (⟨e j₀ ⊔ (jM : M), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici (e j₀)) := by
      intro jM hjM
      set jL := (joinIrredOrderIsoEquiv e).symm jM
      have hjL : j₀ ≤ (uniquePairing hL jL : L) := by
        rw [h_pair_symm jM, e.le_iff_le] at hjM; exact hjM
      let uL : JoinIrred (Set.Ici j₀) := ⟨⟨j₀ ⊔ (jL : L), Set.mem_Ici.mpr le_sup_left⟩, hαi jL hjL⟩
      have hir := (joinIrredOrderIsoEquiv eU uL).2
      have heq : (joinIrredOrderIsoEquiv eU uL).1 =
          ⟨e j₀ ⊔ (jM : M), Set.mem_Ici.mpr le_sup_left⟩ := by
        apply Subtype.ext
        rw [coe_joinIrredOrderIsoEquiv, heU_coe]
        change e (j₀ ⊔ (jL : L)) = e j₀ ⊔ (jM : M)
        rw [e.map_sup, coe_joinIrredOrderIsoEquiv_symm, e.apply_symm_apply]
      exact heq ▸ hir
    let domEquivα : {jM : JoinIrred M // e j₀ ≤ (uniquePairing hM jM : M)} ≃
        {jL : JoinIrred L // j₀ ≤ (uniquePairing hL jL : L)} :=
      { toFun := fun jM ↦ ⟨(joinIrredOrderIsoEquiv e).symm jM.1, by
          have h1 := jM.2; rw [h_pair_symm jM.1, e.le_iff_le] at h1; exact h1⟩
        invFun := fun jL ↦ ⟨joinIrredOrderIsoEquiv e jL.1, by
          rw [uniquePairing_orderIso_apply e hL jL.1, e.le_iff_le]; exact jL.2⟩
        left_inv := fun jM ↦ Subtype.ext ((joinIrredOrderIsoEquiv e).apply_symm_apply jM.1)
        right_inv := fun jL ↦ Subtype.ext ((joinIrredOrderIsoEquiv e).symm_apply_apply jL.1) }
    have hαbM : Function.Bijective
        (fun jM : {jM : JoinIrred M // e j₀ ≤ (uniquePairing hM jM : M)} ↦
          (⟨⟨e j₀ ⊔ (jM.1 : M), Set.mem_Ici.mpr le_sup_left⟩,
            hαiM jM.1 jM.2⟩ : JoinIrred (Set.Ici (e j₀)))) := by
      have hcomp : (fun jM : {jM : JoinIrred M // e j₀ ≤ (uniquePairing hM jM : M)} ↦
          (⟨⟨e j₀ ⊔ (jM.1 : M), Set.mem_Ici.mpr le_sup_left⟩,
            hαiM jM.1 jM.2⟩ : JoinIrred (Set.Ici (e j₀)))) =
          (joinIrredOrderIsoEquiv eU) ∘
            (fun jL : {jL : JoinIrred L // j₀ ≤ (uniquePairing hL jL : L)} ↦
              (⟨⟨j₀ ⊔ (jL.1 : L), Set.mem_Ici.mpr le_sup_left⟩,
                hαi jL.1 jL.2⟩ : JoinIrred (Set.Ici j₀))) ∘
            domEquivα := by
        funext jM
        apply Subtype.ext; apply Subtype.ext
        simp only [Function.comp_apply, coe_joinIrredOrderIsoEquiv, heU_coe]
        rw [e.map_sup]
        change e j₀ ⊔ (jM.1 : M) = e j₀ ⊔ e (((joinIrredOrderIsoEquiv e).symm jM.1 : L))
        rw [coe_joinIrredOrderIsoEquiv_symm, e.apply_symm_apply]
      rw [hcomp]
      exact (joinIrredOrderIsoEquiv eU).bijective.comp (hαb.comp domEquivα.bijective)
    have hαpM : ∀ (jM : JoinIrred M) (hjM : e j₀ ≤ (uniquePairing hM jM : M)),
        (((uniquePairing hUM.isUniquelyPairedLattice
          ⟨⟨e j₀ ⊔ (jM : M), Set.mem_Ici.mpr le_sup_left⟩, hαiM jM hjM⟩ :
          MeetIrred (Set.Ici (e j₀))) : Set.Ici (e j₀)) : M) =
          (uniquePairing hM jM : M) := by
      intro jM hjM
      set jL := (joinIrredOrderIsoEquiv e).symm jM
      have hjL : j₀ ≤ (uniquePairing hL jL : L) := by
        rw [h_pair_symm jM, e.le_iff_le] at hjM; exact hjM
      let uL : JoinIrred (Set.Ici j₀) :=
        ⟨⟨j₀ ⊔ (jL : L), Set.mem_Ici.mpr le_sup_left⟩, hαi jL hjL⟩
      have h1 := uniquePairing_orderIso_apply eU hU_UP uL
      have heqJ : joinIrredOrderIsoEquiv eU uL =
          ⟨⟨e j₀ ⊔ (jM : M), Set.mem_Ici.mpr le_sup_left⟩, hαiM jM hjM⟩ := by
        apply Subtype.ext; apply Subtype.ext
        rw [coe_joinIrredOrderIsoEquiv, heU_coe]
        change e (j₀ ⊔ (jL : L)) = e j₀ ⊔ (jM : M)
        rw [e.map_sup, coe_joinIrredOrderIsoEquiv_symm, e.apply_symm_apply]
      have hsub : hUM.isUniquelyPairedLattice = isUniquelyPairedLattice_of_orderIso eU hU_UP :=
        Subsingleton.elim _ _
      rw [hsub, ← heqJ]
      have h1' := congrArg (fun x : Set.Ici (e j₀) ↦ (x : M)) h1
      rw [h1', heU_coe, hαp jL hjL, h_pair_symm jM]
    have hβiM : ∀ mM : MeetIrred M, ((uniquePairing hM).symm mM : M) ≤ e m₀ →
        InfIrred (⟨e m₀ ⊓ (mM : M), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic (e m₀)) := by
      intro mM hmM
      set mL := (meetIrredOrderIsoEquiv e).symm mM
      have hmL : ((uniquePairing hL).symm mL : L) ≤ m₀ := by
        rw [h_inv_symm mM, e.le_iff_le] at hmM; exact hmM
      let vL : MeetIrred (Set.Iic m₀) :=
        ⟨⟨m₀ ⊓ (mL : L), Set.mem_Iic.mpr inf_le_left⟩, hβi mL hmL⟩
      have hir := (meetIrredOrderIsoEquiv eD vL).2
      have heq : (meetIrredOrderIsoEquiv eD vL).1 =
          ⟨e m₀ ⊓ (mM : M), Set.mem_Iic.mpr inf_le_left⟩ := by
        apply Subtype.ext
        rw [coe_meetIrredOrderIsoEquiv, heD_coe]
        change e (m₀ ⊓ (mL : L)) = e m₀ ⊓ (mM : M)
        rw [e.map_inf, coe_meetIrredOrderIsoEquiv_symm, e.apply_symm_apply]
      exact heq ▸ hir
    let domEquivβ : {mM : MeetIrred M // ((uniquePairing hM).symm mM : M) ≤ e m₀} ≃
        {mL : MeetIrred L // ((uniquePairing hL).symm mL : L) ≤ m₀} :=
      { toFun := fun mM ↦ ⟨(meetIrredOrderIsoEquiv e).symm mM.1, by
          have h1 := mM.2; rw [h_inv_symm mM.1, e.le_iff_le] at h1; exact h1⟩
        invFun := fun mL ↦ ⟨meetIrredOrderIsoEquiv e mL.1, by
          rw [h_inv_symm, Equiv.symm_apply_apply, e.le_iff_le]; exact mL.2⟩
        left_inv := fun mM ↦ Subtype.ext ((meetIrredOrderIsoEquiv e).apply_symm_apply mM.1)
        right_inv := fun mL ↦ Subtype.ext ((meetIrredOrderIsoEquiv e).symm_apply_apply mL.1) }
    have hβbM : Function.Bijective
        (fun mM : {mM : MeetIrred M // ((uniquePairing hM).symm mM : M) ≤ e m₀} ↦
          (⟨⟨e m₀ ⊓ (mM.1 : M), Set.mem_Iic.mpr inf_le_left⟩,
            hβiM mM.1 mM.2⟩ : MeetIrred (Set.Iic (e m₀)))) := by
      have hcomp : (fun mM : {mM : MeetIrred M // ((uniquePairing hM).symm mM : M) ≤ e m₀} ↦
          (⟨⟨e m₀ ⊓ (mM.1 : M), Set.mem_Iic.mpr inf_le_left⟩,
            hβiM mM.1 mM.2⟩ : MeetIrred (Set.Iic (e m₀)))) =
          (meetIrredOrderIsoEquiv eD) ∘
            (fun mL : {mL : MeetIrred L // ((uniquePairing hL).symm mL : L) ≤ m₀} ↦
              (⟨⟨m₀ ⊓ (mL.1 : L), Set.mem_Iic.mpr inf_le_left⟩,
                hβi mL.1 mL.2⟩ : MeetIrred (Set.Iic m₀))) ∘
            domEquivβ := by
        funext mM
        apply Subtype.ext; apply Subtype.ext
        simp only [Function.comp_apply, coe_meetIrredOrderIsoEquiv, heD_coe]
        rw [e.map_inf]
        change e m₀ ⊓ (mM.1 : M) = e m₀ ⊓ e (((meetIrredOrderIsoEquiv e).symm mM.1 : L))
        rw [coe_meetIrredOrderIsoEquiv_symm, e.apply_symm_apply]
      rw [hcomp]
      exact (meetIrredOrderIsoEquiv eD).bijective.comp (hβb.comp domEquivβ.bijective)
    have hβpM : ∀ (mM : MeetIrred M) (hmM : ((uniquePairing hM).symm mM : M) ≤ e m₀),
        ((((uniquePairing hDM.isUniquelyPairedLattice).symm
          ⟨⟨e m₀ ⊓ (mM : M), Set.mem_Iic.mpr inf_le_left⟩, hβiM mM hmM⟩ :
          JoinIrred (Set.Iic (e m₀))) : Set.Iic (e m₀)) : M) =
          ((uniquePairing hM).symm mM : M) := by
      intro mM hmM
      set mL := (meetIrredOrderIsoEquiv e).symm mM
      have hmL : ((uniquePairing hL).symm mL : L) ≤ m₀ := by
        rw [h_inv_symm mM, e.le_iff_le] at hmM; exact hmM
      set jD := (uniquePairing hD_UP).symm
        ⟨⟨m₀ ⊓ (mL : L), Set.mem_Iic.mpr inf_le_left⟩, hβi mL hmL⟩
      have h1 := uniquePairing_orderIso_apply eD hD_UP jD
      have hsub : hDM.isUniquelyPairedLattice = isUniquelyPairedLattice_of_orderIso eD hD_UP :=
        Subsingleton.elim _ _
      have h2 : uniquePairing hDM.isUniquelyPairedLattice (joinIrredOrderIsoEquiv eD jD) =
          ⟨⟨e m₀ ⊓ (mM : M), Set.mem_Iic.mpr inf_le_left⟩, hβiM mM hmM⟩ := by
        apply Subtype.ext; apply Subtype.ext
        rw [hsub]
        have h1' := congrArg (fun x : Set.Iic (e m₀) ↦ (x : M)) h1
        rw [h1', heD_coe]
        have hjD : uniquePairing hD_UP jD =
            ⟨⟨m₀ ⊓ (mL : L), Set.mem_Iic.mpr inf_le_left⟩, hβi mL hmL⟩ :=
          (uniquePairing hD_UP).apply_symm_apply _
        rw [hjD]
        change e (m₀ ⊓ (mL : L)) = e m₀ ⊓ (mM : M)
        rw [e.map_inf, coe_meetIrredOrderIsoEquiv_symm, e.apply_symm_apply]
      rw [← h2, Equiv.symm_apply_apply, coe_joinIrredOrderIsoEquiv, heD_coe, hβp mL hmL,
        h_inv_symm mM]
    exact .dismantle hM hpM hUM.isUniquelyPairedLattice hDM.isUniquelyPairedLattice hUM hDM
      hαiM hαbM hαpM hβiM hβbM hβpM

/-- Order duality preserves `IsCompatiblyDismantlable`. -/
theorem isCompatiblyDismantlable_orderDual {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (h : IsCompatiblyDismantlable L) : IsCompatiblyDismantlable Lᵒᵈ := by
  induction h with
  | subsingleton L =>
    have : Subsingleton Lᵒᵈ := OrderDual.ofDual.injective.subsingleton
    exact .subsingleton Lᵒᵈ
  | @dismantle L _ _ _ hL j₀ m₀ hp hU_UP hD_UP _ _ hαi hαb hαp hβi hβb hβp ihU ihD =>
    let hLd := isUniquelyPairedLattice_orderDual_iff.mpr hL
    have hpd : Order.IsPrimePair (OrderDual.toDual m₀) (OrderDual.toDual j₀) := hp.dual
    have hUd : IsCompatiblyDismantlable (Set.Ici (OrderDual.toDual m₀)) :=
      isCompatiblyDismantlable_of_orderIso (iicDualOrderIsoIci m₀) ihD
    have hDd : IsCompatiblyDismantlable (Set.Iic (OrderDual.toDual j₀)) :=
      isCompatiblyDismantlable_of_orderIso (iciDualOrderIsoIic j₀) ihU
    have h_pair_d : ∀ jd : JoinIrred Lᵒᵈ,
        ((uniquePairing hLd jd : MeetIrred Lᵒᵈ) : Lᵒᵈ) =
          OrderDual.toDual ((uniquePairing hL).symm (joinIrredDualEquiv L jd) : L) := by
      intro jd
      rw [uniquePairing_orderDual hL, coe_dualPairingEquiv]
    have h_symm_d : ∀ md : MeetIrred Lᵒᵈ,
        (((uniquePairing hLd).symm md : JoinIrred Lᵒᵈ) : Lᵒᵈ) =
          OrderDual.toDual (uniquePairing hL (meetIrredDualEquiv L md) : L) := by
      intro md
      rw [uniquePairing_orderDual hL, coe_dualPairingEquiv_symm]
    have hαid : ∀ jd : JoinIrred Lᵒᵈ, OrderDual.toDual m₀ ≤ (uniquePairing hLd jd : Lᵒᵈ) →
        SupIrred (⟨OrderDual.toDual m₀ ⊔ (jd : Lᵒᵈ),
          Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici (OrderDual.toDual m₀)) := by
      intro jd hjd
      have hm : ((uniquePairing hL).symm (joinIrredDualEquiv L jd) : L) ≤ m₀ := by
        have h1 := hjd; rw [h_pair_d jd] at h1; exact h1
      let vD : MeetIrred (Set.Iic m₀) :=
        ⟨⟨m₀ ⊓ (joinIrredDualEquiv L jd : L), Set.mem_Iic.mpr inf_le_left⟩,
          hβi (joinIrredDualEquiv L jd) hm⟩
      let jDd : JoinIrred (Set.Iic m₀)ᵒᵈ := (joinIrredDualEquiv (Set.Iic m₀)).symm vD
      have hir := (joinIrredOrderIsoEquiv (iicDualOrderIsoIci m₀) jDd).2
      have heq : (joinIrredOrderIsoEquiv (iicDualOrderIsoIci m₀) jDd).1 =
          ⟨OrderDual.toDual m₀ ⊔ (jd : Lᵒᵈ), Set.mem_Ici.mpr le_sup_left⟩ := by
        apply Subtype.ext
        rw [coe_joinIrredOrderIsoEquiv, coe_iicDualOrderIsoIci, coe_joinIrredDualEquiv_symm,
          OrderDual.ofDual_toDual]
        change OrderDual.toDual (m₀ ⊓ (joinIrredDualEquiv L jd : L)) =
          OrderDual.toDual m₀ ⊔ (jd : Lᵒᵈ)
        rw [coe_joinIrredDualEquiv]
        rfl
      exact heq ▸ hir
    let domαd : {jd : JoinIrred Lᵒᵈ // OrderDual.toDual m₀ ≤ (uniquePairing hLd jd : Lᵒᵈ)} ≃
        {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} :=
      { toFun := fun jd ↦ ⟨joinIrredDualEquiv L jd.1, by
          have h1 := jd.2; rw [h_pair_d jd.1] at h1; exact h1⟩
        invFun := fun m ↦ ⟨(joinIrredDualEquiv L).symm m.1, by
          rw [h_pair_d, Equiv.apply_symm_apply]; exact m.2⟩
        left_inv := fun jd ↦ Subtype.ext (Equiv.symm_apply_apply _ jd.1)
        right_inv := fun m ↦ Subtype.ext (Equiv.apply_symm_apply _ m.1) }
    have hαbd : Function.Bijective
        (fun jd : {jd : JoinIrred Lᵒᵈ // OrderDual.toDual m₀ ≤ (uniquePairing hLd jd : Lᵒᵈ)} ↦
          (⟨⟨OrderDual.toDual m₀ ⊔ (jd.1 : Lᵒᵈ), Set.mem_Ici.mpr le_sup_left⟩,
            hαid jd.1 jd.2⟩ : JoinIrred (Set.Ici (OrderDual.toDual m₀)))) := by
      have hcomp : (fun jd : {jd : JoinIrred Lᵒᵈ //
            OrderDual.toDual m₀ ≤ (uniquePairing hLd jd : Lᵒᵈ)} ↦
          (⟨⟨OrderDual.toDual m₀ ⊔ (jd.1 : Lᵒᵈ), Set.mem_Ici.mpr le_sup_left⟩,
            hαid jd.1 jd.2⟩ : JoinIrred (Set.Ici (OrderDual.toDual m₀)))) =
          (joinIrredOrderIsoEquiv (iicDualOrderIsoIci m₀)) ∘
            (joinIrredDualEquiv (Set.Iic m₀)).symm ∘
            (fun m : {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} ↦
              (⟨⟨m₀ ⊓ (m.1 : L), Set.mem_Iic.mpr inf_le_left⟩,
                hβi m.1 m.2⟩ : MeetIrred (Set.Iic m₀))) ∘
            domαd := by
        funext jd
        apply Subtype.ext; apply Subtype.ext
        simp only [Function.comp_apply, coe_joinIrredOrderIsoEquiv, coe_iicDualOrderIsoIci,
          coe_joinIrredDualEquiv_symm, OrderDual.ofDual_toDual]
        change OrderDual.toDual m₀ ⊔ (jd.1 : Lᵒᵈ) =
          OrderDual.toDual (m₀ ⊓ (joinIrredDualEquiv L jd.1 : L))
        rw [coe_joinIrredDualEquiv]
        rfl
      rw [hcomp]
      exact (joinIrredOrderIsoEquiv (iicDualOrderIsoIci m₀)).bijective.comp
        ((joinIrredDualEquiv (Set.Iic m₀)).symm.bijective.comp (hβb.comp domαd.bijective))
    have hαpd : ∀ (jd : JoinIrred Lᵒᵈ) (hjd : OrderDual.toDual m₀ ≤ (uniquePairing hLd jd : Lᵒᵈ)),
        (((uniquePairing hUd.isUniquelyPairedLattice
          ⟨⟨OrderDual.toDual m₀ ⊔ (jd : Lᵒᵈ), Set.mem_Ici.mpr le_sup_left⟩, hαid jd hjd⟩ :
            MeetIrred (Set.Ici (OrderDual.toDual m₀))) : Set.Ici (OrderDual.toDual m₀)) : Lᵒᵈ) =
          (uniquePairing hLd jd : Lᵒᵈ) := by
      intro jd hjd
      have hm : ((uniquePairing hL).symm (joinIrredDualEquiv L jd) : L) ≤ m₀ := by
        have h1 := hjd; rw [h_pair_d jd] at h1; exact h1
      let mD : MeetIrred (Set.Iic m₀) :=
        ⟨⟨m₀ ⊓ (joinIrredDualEquiv L jd : L), Set.mem_Iic.mpr inf_le_left⟩,
          hβi (joinIrredDualEquiv L jd) hm⟩
      let jDd : JoinIrred (Set.Iic m₀)ᵒᵈ := (joinIrredDualEquiv (Set.Iic m₀)).symm mD
      have hD_dual_UP := isUniquelyPairedLattice_orderDual_iff.mpr hD_UP
      have h1 := uniquePairing_orderIso_apply (iicDualOrderIsoIci m₀) hD_dual_UP jDd
      have hsub : hUd.isUniquelyPairedLattice =
          isUniquelyPairedLattice_of_orderIso (iicDualOrderIsoIci m₀) hD_dual_UP :=
        Subsingleton.elim _ _
      have heqJ : joinIrredOrderIsoEquiv (iicDualOrderIsoIci m₀) jDd =
          ⟨⟨OrderDual.toDual m₀ ⊔ (jd : Lᵒᵈ), Set.mem_Ici.mpr le_sup_left⟩, hαid jd hjd⟩ := by
        apply Subtype.ext; apply Subtype.ext
        rw [coe_joinIrredOrderIsoEquiv, coe_iicDualOrderIsoIci, coe_joinIrredDualEquiv_symm,
          OrderDual.ofDual_toDual]
        change OrderDual.toDual (m₀ ⊓ (joinIrredDualEquiv L jd : L)) =
          OrderDual.toDual m₀ ⊔ (jd : Lᵒᵈ)
        rw [coe_joinIrredDualEquiv]
        rfl
      rw [hsub, ← heqJ]
      have h1' := congrArg (fun x : Set.Ici (OrderDual.toDual m₀) ↦ (x : Lᵒᵈ)) h1
      rw [h1', coe_iicDualOrderIsoIci, uniquePairing_orderDual hD_UP, coe_dualPairingEquiv,
        Equiv.apply_symm_apply, OrderDual.ofDual_toDual, hβp (joinIrredDualEquiv L jd) hm,
        h_pair_d jd]
    have hβid : ∀ md : MeetIrred Lᵒᵈ,
        ((uniquePairing hLd).symm md : Lᵒᵈ) ≤ OrderDual.toDual j₀ →
        InfIrred (⟨OrderDual.toDual j₀ ⊓ (md : Lᵒᵈ),
          Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic (OrderDual.toDual j₀)) := by
      intro md hmd
      have hj : j₀ ≤ (uniquePairing hL (meetIrredDualEquiv L md) : L) := by
        have h1 := hmd; rw [h_symm_d md] at h1; exact h1
      let uU : JoinIrred (Set.Ici j₀) :=
        ⟨⟨j₀ ⊔ (meetIrredDualEquiv L md : L), Set.mem_Ici.mpr le_sup_left⟩,
          hαi (meetIrredDualEquiv L md) hj⟩
      let mUd : MeetIrred (Set.Ici j₀)ᵒᵈ := (meetIrredDualEquiv (Set.Ici j₀)).symm uU
      have hir := (meetIrredOrderIsoEquiv (iciDualOrderIsoIic j₀) mUd).2
      have heq : (meetIrredOrderIsoEquiv (iciDualOrderIsoIic j₀) mUd).1 =
          ⟨OrderDual.toDual j₀ ⊓ (md : Lᵒᵈ), Set.mem_Iic.mpr inf_le_left⟩ := by
        apply Subtype.ext
        rw [coe_meetIrredOrderIsoEquiv, coe_iciDualOrderIsoIic, coe_meetIrredDualEquiv_symm,
          OrderDual.ofDual_toDual]
        change OrderDual.toDual (j₀ ⊔ (meetIrredDualEquiv L md : L)) =
          OrderDual.toDual j₀ ⊓ (md : Lᵒᵈ)
        rw [coe_meetIrredDualEquiv]
        rfl
      exact heq ▸ hir
    let domβd : {md : MeetIrred Lᵒᵈ //
          ((uniquePairing hLd).symm md : Lᵒᵈ) ≤ OrderDual.toDual j₀} ≃
        {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} :=
      { toFun := fun md ↦ ⟨meetIrredDualEquiv L md.1, by
          have h1 := md.2; rw [h_symm_d md.1] at h1; exact h1⟩
        invFun := fun j ↦ ⟨(meetIrredDualEquiv L).symm j.1, by
          rw [h_symm_d, Equiv.apply_symm_apply]; exact j.2⟩
        left_inv := fun md ↦ Subtype.ext (Equiv.symm_apply_apply _ md.1)
        right_inv := fun j ↦ Subtype.ext (Equiv.apply_symm_apply _ j.1) }
    have hβbd : Function.Bijective
        (fun md : {md : MeetIrred Lᵒᵈ //
            ((uniquePairing hLd).symm md : Lᵒᵈ) ≤ OrderDual.toDual j₀} ↦
          (⟨⟨OrderDual.toDual j₀ ⊓ (md.1 : Lᵒᵈ), Set.mem_Iic.mpr inf_le_left⟩,
            hβid md.1 md.2⟩ : MeetIrred (Set.Iic (OrderDual.toDual j₀)))) := by
      have hcomp : (fun md : {md : MeetIrred Lᵒᵈ //
            ((uniquePairing hLd).symm md : Lᵒᵈ) ≤ OrderDual.toDual j₀} ↦
          (⟨⟨OrderDual.toDual j₀ ⊓ (md.1 : Lᵒᵈ), Set.mem_Iic.mpr inf_le_left⟩,
            hβid md.1 md.2⟩ : MeetIrred (Set.Iic (OrderDual.toDual j₀)))) =
          (meetIrredOrderIsoEquiv (iciDualOrderIsoIic j₀)) ∘
            (meetIrredDualEquiv (Set.Ici j₀)).symm ∘
            (fun j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} ↦
              (⟨⟨j₀ ⊔ (j.1 : L), Set.mem_Ici.mpr le_sup_left⟩,
                hαi j.1 j.2⟩ : JoinIrred (Set.Ici j₀))) ∘
            domβd := by
        funext md
        apply Subtype.ext; apply Subtype.ext
        simp only [Function.comp_apply, coe_meetIrredOrderIsoEquiv, coe_iciDualOrderIsoIic,
          coe_meetIrredDualEquiv_symm, OrderDual.ofDual_toDual]
        change OrderDual.toDual j₀ ⊓ (md.1 : Lᵒᵈ) =
          OrderDual.toDual (j₀ ⊔ (meetIrredDualEquiv L md.1 : L))
        rw [coe_meetIrredDualEquiv]
        rfl
      rw [hcomp]
      exact (meetIrredOrderIsoEquiv (iciDualOrderIsoIic j₀)).bijective.comp
        ((meetIrredDualEquiv (Set.Ici j₀)).symm.bijective.comp (hαb.comp domβd.bijective))
    have hβpd : ∀ (md : MeetIrred Lᵒᵈ)
        (hmd : ((uniquePairing hLd).symm md : Lᵒᵈ) ≤ OrderDual.toDual j₀),
        ((((uniquePairing hDd.isUniquelyPairedLattice).symm
          ⟨⟨OrderDual.toDual j₀ ⊓ (md : Lᵒᵈ), Set.mem_Iic.mpr inf_le_left⟩, hβid md hmd⟩ :
            JoinIrred (Set.Iic (OrderDual.toDual j₀))) : Set.Iic (OrderDual.toDual j₀)) : Lᵒᵈ) =
          ((uniquePairing hLd).symm md : Lᵒᵈ) := by
      intro md hmd
      have hj : j₀ ≤ (uniquePairing hL (meetIrredDualEquiv L md) : L) := by
        have h1 := hmd; rw [h_symm_d md] at h1; exact h1
      let jU : JoinIrred (Set.Ici j₀) :=
        ⟨⟨j₀ ⊔ (meetIrredDualEquiv L md : L), Set.mem_Ici.mpr le_sup_left⟩,
          hαi (meetIrredDualEquiv L md) hj⟩
      let mUd : MeetIrred (Set.Ici j₀)ᵒᵈ := (meetIrredDualEquiv (Set.Ici j₀)).symm jU
      have hU_dual_UP := isUniquelyPairedLattice_orderDual_iff.mpr hU_UP
      set jDd := (uniquePairing hU_dual_UP).symm mUd
      have h1 := uniquePairing_orderIso_apply (iciDualOrderIsoIic j₀) hU_dual_UP jDd
      have hsub : hDd.isUniquelyPairedLattice =
          isUniquelyPairedLattice_of_orderIso (iciDualOrderIsoIic j₀) hU_dual_UP :=
        Subsingleton.elim _ _
      have h2 : uniquePairing hDd.isUniquelyPairedLattice
          (joinIrredOrderIsoEquiv (iciDualOrderIsoIic j₀) jDd) =
          ⟨⟨OrderDual.toDual j₀ ⊓ (md : Lᵒᵈ), Set.mem_Iic.mpr inf_le_left⟩, hβid md hmd⟩ := by
        apply Subtype.ext; apply Subtype.ext
        rw [hsub]
        have h1' := congrArg (fun x : Set.Iic (OrderDual.toDual j₀) ↦ (x : Lᵒᵈ)) h1
        rw [h1', coe_iciDualOrderIsoIic]
        have hjDd : uniquePairing hU_dual_UP jDd = mUd :=
          (uniquePairing hU_dual_UP).apply_symm_apply mUd
        rw [hjDd, coe_meetIrredDualEquiv_symm, OrderDual.ofDual_toDual]
        change OrderDual.toDual (j₀ ⊔ (meetIrredDualEquiv L md : L)) =
          OrderDual.toDual j₀ ⊓ (md : Lᵒᵈ)
        rw [coe_meetIrredDualEquiv]
        rfl
      rw [← h2, Equiv.symm_apply_apply, coe_joinIrredOrderIsoEquiv, coe_iciDualOrderIsoIic]
      have hjDd_val : ((jDd : JoinIrred (Set.Ici j₀)ᵒᵈ) : (Set.Ici j₀)ᵒᵈ) =
          OrderDual.toDual (uniquePairing hU_UP jU : Set.Ici j₀) := by
        change (((uniquePairing hU_dual_UP).symm mUd : JoinIrred (Set.Ici j₀)ᵒᵈ) :
          (Set.Ici j₀)ᵒᵈ) = _
        rw [uniquePairing_orderDual hU_UP, coe_dualPairingEquiv_symm, Equiv.apply_symm_apply]
      rw [hjDd_val, OrderDual.ofDual_toDual, hαp (meetIrredDualEquiv L md) hj, h_symm_d md]
    exact .dismantle hLd hpd hUd.isUniquelyPairedLattice hDd.isUniquelyPairedLattice hUd hDd
      hαid hαbd hαpd hβid hβbd hβpd

/-- Equivalence form of order-duality invariance for `IsCompatiblyDismantlable`. -/
theorem isCompatiblyDismantlable_orderDual_iff {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] : IsCompatiblyDismantlable Lᵒᵈ ↔ IsCompatiblyDismantlable L :=
  ⟨fun h ↦ isCompatiblyDismantlable_orderDual (L := Lᵒᵈ) h, isCompatiblyDismantlable_orderDual⟩

end CompatiblyDismantlable

/-! ### 3. Galois Graphs of Dismantling Intervals (Proposition 4.2) -/

section GaloisDismantling

/-- Proposition 4.2 (`prop:galois`, first bullet): for a dismantling pair `(j₀, m₀)`, the domain
$\{j \in \mathcal{J}_L : j_0 \le \kappa_L(j)\}$ equals
$\mathcal{J}_L \setminus (\{j_0\} \cup \mathrm{Out}(j_0))$, and $\alpha$ induces an isomorphism from
the induced subgraph of $G_L$ on this vertex set to $G_{[j_0, \top]}$. -/
theorem galoisGraph_dismantling_upper {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀) :
    let j₀' : JoinIrred L := ⟨j₀, hd.primePair.supPrime.supIrred⟩
    ({j : JoinIrred L | j₀ ≤ (uniquePairing hL j : L)} =
        Set.univ \ ({j₀'} ∪ outNeighbors hL j₀')) ∧
      ∀ a b : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)},
        (galoisGraph hd.upperDismantlable.isUniquelyPairedLattice).Adj
          (dismantlingUpperAlphaEquiv hd a) (dismantlingUpperAlphaEquiv hd b) ↔
          (galoisGraph hL).Adj a.1 b.1 := by
  intro j₀'
  have hκ := uniquePairing_isLatticePairing hL
  refine ⟨?_, fun a b ↦ ?_⟩
  · ext j
    simp only [Set.mem_ofPred, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
      Set.mem_singleton_iff, mem_outNeighbors_iff, galoisGraph_adj]
    constructor
    · intro hj
      rintro (rfl | ⟨hnot, _⟩)
      · exact hκ.not_le j₀' hj
      · exact hnot hj
    · intro h
      by_contra hnot
      have hne : j₀' ≠ j := fun heq ↦ h (Or.inl heq.symm)
      exact h (Or.inr ⟨hnot, hne⟩)
  · simp only [galoisGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    have hpb := hd.alpha_pairing b.1 b.2
    have hle_iff : ((dismantlingUpperAlphaEquiv hd a : JoinIrred (Set.Ici j₀)) : Set.Ici j₀) ≤
        (uniquePairing hd.upperDismantlable.isUniquelyPairedLattice
          (dismantlingUpperAlphaEquiv hd b) : Set.Ici j₀) ↔
        (a.1 : L) ≤ (uniquePairing hL b.1 : L) := by
      rw [← Subtype.coe_le_coe, coe_dismantlingUpperAlphaEquiv]
      have hb_app : dismantlingUpperAlphaEquiv hd b =
          ⟨⟨j₀ ⊔ (b.1 : L), Set.mem_Ici.mpr le_sup_left⟩, hd.alpha_supIrred b.1 b.2⟩ := rfl
      rw [hb_app]
      change j₀ ⊔ (a.1 : L) ≤
          (((uniquePairing hd.upperDismantlable.isUniquelyPairedLattice
            ⟨⟨j₀ ⊔ (b.1 : L), Set.mem_Ici.mpr le_sup_left⟩, hd.alpha_supIrred b.1 b.2⟩ :
            MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) ↔ _
      rw [hpb]
      exact ⟨fun h ↦ le_sup_right.trans h, fun h ↦ sup_le b.2 h⟩
    rw [hle_iff]
    exact and_congr_right fun _ ↦ Subtype.ext_iff.not

/-- Proposition 4.2 (`prop:galois`, second bullet): for a dismantling pair `(j₀, m₀)`, the vertex
set $\mathcal{J}_{[\bot, m_0]}$ identifies with
$\mathcal{J}_L \setminus (\{j_0\} \cup \mathrm{In}(j_0))$, and $G_{[\bot, m_0]}$ is the induced
subgraph of $G_L$ on this vertex set. -/
theorem galoisGraph_dismantling_lower {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    {hL : IsUniquelyPairedLattice L} {j₀ m₀ : L} (hd : IsDismantlingPair hL j₀ m₀) :
    let j₀' : JoinIrred L := ⟨j₀, hd.primePair.supPrime.supIrred⟩
    ({j : JoinIrred L | (j : L) ≤ m₀} = Set.univ \ ({j₀'} ∪ inNeighbors hL j₀')) ∧
      ∀ a b : JoinIrred (Set.Iic m₀),
        (galoisGraph hd.lowerDismantlable.isUniquelyPairedLattice).Adj a b ↔
          (galoisGraph hL).Adj (iicJoinIrredEquiv m₀ a).1 (iicJoinIrredEquiv m₀ b).1 := by
  intro j₀'
  have hκ := uniquePairing_isLatticePairing hL
  have hm₀ : (uniquePairing hL j₀' : L) = m₀ := hκ.apply_eq_of_isPrimePair hd.primePair
  refine ⟨?_, fun a b ↦ ?_⟩
  · ext j
    simp only [Set.mem_ofPred, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
      Set.mem_singleton_iff, mem_inNeighbors_iff, galoisGraph_adj, hm₀]
    constructor
    · intro hj
      rintro (rfl | ⟨hnot, _⟩)
      · exact hd.primePair.not_le hj
      · exact hnot hj
    · intro h
      by_contra hnot
      have hne : j ≠ j₀' := fun heq ↦ h (Or.inl heq)
      exact h (Or.inr ⟨hnot, hne⟩)
  · simp only [galoisGraph_adj, ne_eq]
    have hpb := hd.uniquePairing_lower_apply b
    have hle_iff : ((a : Set.Iic m₀) : Set.Iic m₀) ≤
        (uniquePairing hd.lowerDismantlable.isUniquelyPairedLattice b : Set.Iic m₀) ↔
        ((iicJoinIrredEquiv m₀ a).1 : L) ≤
          (uniquePairing hL (iicJoinIrredEquiv m₀ b).1 : L) := by
      rw [← Subtype.coe_le_coe, coe_iicJoinIrredEquiv, hpb]
      exact ⟨fun h ↦ h.trans inf_le_right, fun h ↦ le_inf a.1.2 h⟩
    rw [hle_iff]
    refine and_congr_right fun _ ↦ ?_
    simp [iicJoinIrredEquiv, Subtype.ext_iff]

end GaloisDismantling

/-! ### 4. Semidistributive Lattices are Compatibly Dismantlable (Proposition 4.3) -/

section SemidistributiveDismantling

private lemma semidistributive_upper_alpha {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsSemidistributive L] (j₀ : L) :
    let hL := isUniquelyPairedLattice_of_isSemidistributive (L := L)
    let hU := isUniquelyPairedLattice_of_isSemidistributive (L := Set.Ici j₀)
    ∃ (hα_irred : ∀ j : JoinIrred L, j₀ ≤ (uniquePairing hL j : L) →
        SupIrred (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀)),
      Function.Bijective
        (fun j : {j : JoinIrred L // j₀ ≤ (uniquePairing hL j : L)} ↦
          (⟨⟨j₀ ⊔ (j.1 : L), Set.mem_Ici.mpr le_sup_left⟩,
            hα_irred j.1 j.2⟩ : JoinIrred (Set.Ici j₀))) ∧
      ∀ (j : JoinIrred L) (hj : j₀ ≤ (uniquePairing hL j : L)),
        (((uniquePairing hU ⟨⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩ :
          MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) = (uniquePairing hL j : L) := by
  intro hL hU
  have hκ := uniquePairing_isLatticePairing hL
  have hκU := uniquePairing_isLatticePairing hU
  have hJ_uniq := (isJoinSemidistributive_iff_existsUnique_pairedJoinSet (L := L)).mp inferInstance
  have hJU_uniq :=
    (isJoinSemidistributive_iff_existsUnique_pairedJoinSet (L := Set.Ici j₀)).mp inferInstance
  have hmin_le : ∀ (m : MeetIrred L) (w : L),
      (m : L) ⊔ w = Order.infIrredSucc (m : L) → ((uniquePairing hL).symm m : L) ≤ w := by
    intro m w hw
    obtain ⟨u, hu_w, hu_eq, hu_min⟩ := Set.Finite.exists_le_minimal
      (Set.toFinite {z : L | (m : L) ⊔ z = Order.infIrredSucc (m : L)}) hw
    have hu_mem : u ∈ pairedJoinSet m :=
      mem_pairedJoinSet_iff.mpr ⟨hu_eq, fun z hz hzu ↦ hu_min hz hzu⟩
    have hsymm_mem : ((uniquePairing hL).symm m : L) ∈ pairedJoinSet m :=
      ((isLatticePairing_def (uniquePairing hL)).mp hκ).2 m
    obtain ⟨z₀, _, hz₀_uniq⟩ := hJ_uniq m
    have heq : ((uniquePairing hL).symm m : L) = u :=
      (hz₀_uniq _ hsymm_mem).trans (hz₀_uniq _ hu_mem).symm
    exact heq.le.trans hu_w
  have hα_mem : ∀ (j : JoinIrred L) (hj : j₀ ≤ (uniquePairing hL j : L)),
      (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) ∈
        pairedJoinSet (⟨⟨(uniquePairing hL j : L), hj⟩,
          (ici_infIrred_iff ⟨(uniquePairing hL j : L), hj⟩).mpr (uniquePairing hL j).2⟩ :
          MeetIrred (Set.Ici j₀)) := by
    intro j hj
    set m := uniquePairing hL j
    let mU : MeetIrred (Set.Ici j₀) := ⟨⟨(m : L), hj⟩, (ici_infIrred_iff _).mpr m.2⟩
    rw [mem_pairedJoinSet_iff]
    have hsup_eq :
        (mU : Set.Ici j₀) ⊔ ⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ =
          Order.infIrredSucc (mU : Set.Ici j₀) := by
      apply Subtype.ext
      rw [ici_infIrredSucc]
      change (m : L) ⊔ (j₀ ⊔ (j : L)) = Order.infIrredSucc (m : L)
      calc (m : L) ⊔ (j₀ ⊔ (j : L)) = ((m : L) ⊔ j₀) ⊔ (j : L) := (sup_assoc _ _ _).symm
        _ = (m : L) ⊔ (j : L) := by rw [sup_eq_left.mpr hj]
        _ = Order.infIrredSucc (m : L) := hκ.sup_eq_infIrredSucc j
    refine ⟨hsup_eq, fun x hx hxj ↦ ?_⟩
    by_contra hlt_not
    have hlt : (x : L) < j₀ ⊔ (j : L) :=
      lt_of_le_of_ne hxj fun h ↦ hlt_not (Subtype.ext h.symm).le
    have hx_sup : (m : L) ⊔ (x : L) = Order.infIrredSucc (m : L) := by
      have hx' := congrArg (fun u : Set.Ici j₀ ↦ (u : L)) hx
      rwa [ici_infIrredSucc] at hx'
    have hmj_sup : (m : L) ⊔ (j : L) = Order.infIrredSucc (m : L) := hκ.sup_eq_infIrredSucc j
    have hjsd : (m : L) ⊔ ((x : L) ⊓ (j : L)) = Order.infIrredSucc (m : L) := by
      rw [Order.IsJoinSemidistributive.join_inf_eq (m : L) (x : L) (j : L)
        (hx_sup.trans hmj_sup.symm), hx_sup]
    have hj_le_inf : (j : L) ≤ (x : L) ⊓ (j : L) := by
      have h := hmin_le m ((x : L) ⊓ (j : L)) hjsd
      simpa [m] using h
    have hj_le_x : (j : L) ≤ (x : L) := hj_le_inf.trans inf_le_left
    exact hlt.not_ge (sup_le x.2 hj_le_x)
  have hα_irred : ∀ j : JoinIrred L, j₀ ≤ (uniquePairing hL j : L) →
      SupIrred (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) :=
    fun j hj ↦ supIrred_of_mem_pairedJoinSet (hα_mem j hj)
  refine ⟨hα_irred, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
    have hsup_eq : j₀ ⊔ (j₁ : L) = j₀ ⊔ (j₂ : L) :=
      congrArg (fun x : JoinIrred (Set.Ici j₀) ↦ x.1.1) heq
    have h12 : (j₁ : L) ≤ (j₂ : L) := by
      set m₁ := uniquePairing hL j₁
      have hm₁ : (m₁ : L) ⊔ (j₂ : L) = Order.infIrredSucc (m₁ : L) := by
        calc (m₁ : L) ⊔ (j₂ : L) = ((m₁ : L) ⊔ j₀) ⊔ (j₂ : L) := by rw [sup_eq_left.mpr hj₁]
          _ = (m₁ : L) ⊔ (j₀ ⊔ (j₂ : L)) := sup_assoc _ _ _
          _ = (m₁ : L) ⊔ (j₀ ⊔ (j₁ : L)) := by rw [← hsup_eq]
          _ = ((m₁ : L) ⊔ j₀) ⊔ (j₁ : L) := (sup_assoc _ _ _).symm
          _ = (m₁ : L) ⊔ (j₁ : L) := by rw [sup_eq_left.mpr hj₁]
          _ = Order.infIrredSucc (m₁ : L) := hκ.sup_eq_infIrredSucc j₁
      simpa [m₁] using hmin_le m₁ (j₂ : L) hm₁
    have h21 : (j₂ : L) ≤ (j₁ : L) := by
      set m₂ := uniquePairing hL j₂
      have hm₂ : (m₂ : L) ⊔ (j₁ : L) = Order.infIrredSucc (m₂ : L) := by
        calc (m₂ : L) ⊔ (j₁ : L) = ((m₂ : L) ⊔ j₀) ⊔ (j₁ : L) := by rw [sup_eq_left.mpr hj₂]
          _ = (m₂ : L) ⊔ (j₀ ⊔ (j₁ : L)) := sup_assoc _ _ _
          _ = (m₂ : L) ⊔ (j₀ ⊔ (j₂ : L)) := by rw [hsup_eq]
          _ = ((m₂ : L) ⊔ j₀) ⊔ (j₂ : L) := (sup_assoc _ _ _).symm
          _ = (m₂ : L) ⊔ (j₂ : L) := by rw [sup_eq_left.mpr hj₂]
          _ = Order.infIrredSucc (m₂ : L) := hκ.sup_eq_infIrredSucc j₂
      simpa [m₂] using hmin_le m₂ (j₁ : L) hm₂
    exact Subtype.ext (Subtype.ext (le_antisymm h12 h21))
  · intro j'
    set m' := uniquePairing hU j'
    let mL : MeetIrred L := (iciMeetIrredEquiv j₀ m').1
    have hj₀_m : j₀ ≤ (mL : L) := (iciMeetIrredEquiv j₀ m').2
    set j := (uniquePairing hL).symm mL
    have hkj : uniquePairing hL j = mL := (uniquePairing hL).apply_symm_apply mL
    have hj : j₀ ≤ (uniquePairing hL j : L) := hkj.symm ▸ hj₀_m
    refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
    have hmem1 : (j' : Set.Ici j₀) ∈ pairedJoinSet m' := by
      have h := ((isLatticePairing_def (uniquePairing hU)).mp hκU).2 m'
      rwa [Equiv.symm_apply_apply] at h
    have hmem2 : (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) ∈ pairedJoinSet m' := by
      have h := hα_mem j hj
      have hm_eq : (⟨⟨(uniquePairing hL j : L), hj⟩,
          (ici_infIrred_iff ⟨(uniquePairing hL j : L), hj⟩).mpr (uniquePairing hL j).2⟩ :
          MeetIrred (Set.Ici j₀)) = m' := by
        apply Subtype.ext; apply Subtype.ext
        change (uniquePairing hL j : L) = ((m' : Set.Ici j₀) : L)
        rw [hkj, coe_iciMeetIrredEquiv]
      rwa [hm_eq] at h
    obtain ⟨u₀, _, hu₀_uniq⟩ := hJU_uniq m'
    exact (hu₀_uniq _ hmem2).trans (hu₀_uniq _ hmem1).symm
  · intro j hj
    set jU : JoinIrred (Set.Ici j₀) := ⟨⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩
    let mU : MeetIrred (Set.Ici j₀) :=
      ⟨⟨(uniquePairing hL j : L), hj⟩, (ici_infIrred_iff _).mpr (uniquePairing hL j).2⟩
    have hmem1 : (jU : Set.Ici j₀) ∈ pairedJoinSet mU := hα_mem j hj
    have hmem2 : ((uniquePairing hU).symm mU : Set.Ici j₀) ∈ pairedJoinSet mU :=
      ((isLatticePairing_def (uniquePairing hU)).mp hκU).2 mU
    obtain ⟨u₀, _, hu₀_uniq⟩ := hJU_uniq mU
    have hsymm_eq : (uniquePairing hU).symm mU = jU :=
      Subtype.ext ((hu₀_uniq _ hmem2).trans (hu₀_uniq _ hmem1).symm)
    have happ : uniquePairing hU jU = mU :=
      (uniquePairing hU).eq_symm_apply.mp hsymm_eq.symm
    exact congrArg (fun x : MeetIrred (Set.Ici j₀) ↦ ((x : Set.Ici j₀) : L)) happ

private lemma semidistributive_lower_beta {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsSemidistributive L] (m₀ : L) :
    let hL := isUniquelyPairedLattice_of_isSemidistributive (L := L)
    let hD := isUniquelyPairedLattice_of_isSemidistributive (L := Set.Iic m₀)
    ∃ (hβ_irred : ∀ m : MeetIrred L, ((uniquePairing hL).symm m : L) ≤ m₀ →
        InfIrred (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀)),
      Function.Bijective
        (fun m : {m : MeetIrred L // ((uniquePairing hL).symm m : L) ≤ m₀} ↦
          (⟨⟨m₀ ⊓ (m.1 : L), Set.mem_Iic.mpr inf_le_left⟩,
            hβ_irred m.1 m.2⟩ : MeetIrred (Set.Iic m₀))) ∧
      ∀ (m : MeetIrred L) (hm : ((uniquePairing hL).symm m : L) ≤ m₀),
        ((((uniquePairing hD).symm ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩ :
          JoinIrred (Set.Iic m₀)) : Set.Iic m₀) : L) = ((uniquePairing hL).symm m : L) := by
  intro hL hD
  have hκ := uniquePairing_isLatticePairing hL
  have hκD := uniquePairing_isLatticePairing hD
  have hM_uniq := (isMeetSemidistributive_iff_existsUnique_pairedMeetSet (L := L)).mp inferInstance
  have hMD_uniq :=
    (isMeetSemidistributive_iff_existsUnique_pairedMeetSet (L := Set.Iic m₀)).mp inferInstance
  have hle_max : ∀ (j : JoinIrred L) (w : L),
      (j : L) ⊓ w = Order.supIrredPred (j : L) → w ≤ (uniquePairing hL j : L) := by
    intro j w hw
    obtain ⟨u, hw_u, hu_eq, hu_max⟩ := Set.Finite.exists_le_maximal
      (Set.toFinite {z : L | (j : L) ⊓ z = Order.supIrredPred (j : L)}) hw
    have hu_mem : u ∈ pairedMeetSet j :=
      mem_pairedMeetSet_iff.mpr ⟨hu_eq, fun z hz huz ↦ hu_max hz huz⟩
    have happ_mem : (uniquePairing hL j : L) ∈ pairedMeetSet j :=
      ((isLatticePairing_def (uniquePairing hL)).mp hκ).1 j
    obtain ⟨z₀, _, hz₀_uniq⟩ := hM_uniq j
    have heq : u = (uniquePairing hL j : L) :=
      (hz₀_uniq _ hu_mem).trans (hz₀_uniq _ happ_mem).symm
    exact hw_u.trans heq.le
  have hβ_mem : ∀ (m : MeetIrred L) (hm : ((uniquePairing hL).symm m : L) ≤ m₀),
      (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) ∈
        pairedMeetSet (⟨⟨((uniquePairing hL).symm m : L), hm⟩,
          (iic_supIrred_iff ⟨((uniquePairing hL).symm m : L), hm⟩).mpr
            ((uniquePairing hL).symm m).2⟩ : JoinIrred (Set.Iic m₀)) := by
    intro m hm
    set j := (uniquePairing hL).symm m
    have hkj : uniquePairing hL j = m := (uniquePairing hL).apply_symm_apply m
    let jD : JoinIrred (Set.Iic m₀) := ⟨⟨(j : L), hm⟩, (iic_supIrred_iff _).mpr j.2⟩
    rw [mem_pairedMeetSet_iff]
    have hinf_eq :
        (jD : Set.Iic m₀) ⊓ ⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ =
          Order.supIrredPred (jD : Set.Iic m₀) := by
      apply Subtype.ext
      rw [iic_supIrredPred]
      change (j : L) ⊓ (m₀ ⊓ (m : L)) = Order.supIrredPred (j : L)
      calc (j : L) ⊓ (m₀ ⊓ (m : L)) = ((j : L) ⊓ m₀) ⊓ (m : L) := (inf_assoc _ _ _).symm
        _ = (j : L) ⊓ (m : L) := by rw [inf_eq_left.mpr hm]
        _ = (j : L) ⊓ (uniquePairing hL j : L) := by rw [hkj]
        _ = Order.supIrredPred (j : L) := hκ.inf_eq_supIrredPred j
    refine ⟨hinf_eq, fun x hx hmx ↦ ?_⟩
    by_contra hlt_not
    have hlt : m₀ ⊓ (m : L) < (x : L) :=
      lt_of_le_of_ne hmx fun h ↦ hlt_not (Subtype.ext h.symm).le
    have hx_inf : (j : L) ⊓ (x : L) = Order.supIrredPred (j : L) := by
      have hx' := congrArg (fun u : Set.Iic m₀ ↦ (u : L)) hx
      rwa [iic_supIrredPred] at hx'
    have hjm_inf : (j : L) ⊓ (m : L) = Order.supIrredPred (j : L) := by
      rw [← hkj]; exact hκ.inf_eq_supIrredPred j
    have hmsd : (j : L) ⊓ ((x : L) ⊔ (m : L)) = Order.supIrredPred (j : L) := by
      rw [Order.IsMeetSemidistributive.meet_sup_eq (j : L) (x : L) (m : L)
        (hx_inf.trans hjm_inf.symm), hx_inf]
    have hsup_le_m : (x : L) ⊔ (m : L) ≤ (m : L) := by
      have h := hle_max j ((x : L) ⊔ (m : L)) hmsd
      rwa [hkj] at h
    have hx_le_m : (x : L) ≤ (m : L) := le_sup_left.trans hsup_le_m
    exact hlt.not_ge (le_inf x.2 hx_le_m)
  have hβ_irred : ∀ m : MeetIrred L, ((uniquePairing hL).symm m : L) ≤ m₀ →
      InfIrred (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) :=
    fun m hm ↦ infIrred_of_mem_pairedMeetSet (hβ_mem m hm)
  refine ⟨hβ_irred, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
    have hinf_eq : m₀ ⊓ (m₁ : L) = m₀ ⊓ (m₂ : L) :=
      congrArg (fun x : MeetIrred (Set.Iic m₀) ↦ x.1.1) heq
    have h21 : (m₂ : L) ≤ (m₁ : L) := by
      set j₁ := (uniquePairing hL).symm m₁
      have hkj₁ : uniquePairing hL j₁ = m₁ := (uniquePairing hL).apply_symm_apply m₁
      have hj₁ : (j₁ : L) ⊓ (m₂ : L) = Order.supIrredPred (j₁ : L) := by
        calc (j₁ : L) ⊓ (m₂ : L) = ((j₁ : L) ⊓ m₀) ⊓ (m₂ : L) := by rw [inf_eq_left.mpr hm₁]
          _ = (j₁ : L) ⊓ (m₀ ⊓ (m₂ : L)) := inf_assoc _ _ _
          _ = (j₁ : L) ⊓ (m₀ ⊓ (m₁ : L)) := by rw [← hinf_eq]
          _ = ((j₁ : L) ⊓ m₀) ⊓ (m₁ : L) := (inf_assoc _ _ _).symm
          _ = (j₁ : L) ⊓ (m₁ : L) := by rw [inf_eq_left.mpr hm₁]
          _ = (j₁ : L) ⊓ (uniquePairing hL j₁ : L) := by rw [hkj₁]
          _ = Order.supIrredPred (j₁ : L) := hκ.inf_eq_supIrredPred j₁
      have h := hle_max j₁ (m₂ : L) hj₁
      rwa [hkj₁] at h
    have h12 : (m₁ : L) ≤ (m₂ : L) := by
      set j₂ := (uniquePairing hL).symm m₂
      have hkj₂ : uniquePairing hL j₂ = m₂ := (uniquePairing hL).apply_symm_apply m₂
      have hj₂ : (j₂ : L) ⊓ (m₁ : L) = Order.supIrredPred (j₂ : L) := by
        calc (j₂ : L) ⊓ (m₁ : L) = ((j₂ : L) ⊓ m₀) ⊓ (m₁ : L) := by rw [inf_eq_left.mpr hm₂]
          _ = (j₂ : L) ⊓ (m₀ ⊓ (m₁ : L)) := inf_assoc _ _ _
          _ = (j₂ : L) ⊓ (m₀ ⊓ (m₂ : L)) := by rw [hinf_eq]
          _ = ((j₂ : L) ⊓ m₀) ⊓ (m₂ : L) := (inf_assoc _ _ _).symm
          _ = (j₂ : L) ⊓ (m₂ : L) := by rw [inf_eq_left.mpr hm₂]
          _ = (j₂ : L) ⊓ (uniquePairing hL j₂ : L) := by rw [hkj₂]
          _ = Order.supIrredPred (j₂ : L) := hκ.inf_eq_supIrredPred j₂
      have h := hle_max j₂ (m₁ : L) hj₂
      rwa [hkj₂] at h
    exact Subtype.ext (Subtype.ext (le_antisymm h12 h21))
  · intro m'
    set j' := (uniquePairing hD).symm m'
    let jL : JoinIrred L := (iicJoinIrredEquiv m₀ j').1
    have hjL_m₀ : (jL : L) ≤ m₀ := (iicJoinIrredEquiv m₀ j').2
    set m := uniquePairing hL jL
    have hsymm_m : (uniquePairing hL).symm m = jL := (uniquePairing hL).symm_apply_apply jL
    have hm : ((uniquePairing hL).symm m : L) ≤ m₀ := hsymm_m.symm ▸ hjL_m₀
    refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
    have hmem1 : (m' : Set.Iic m₀) ∈ pairedMeetSet j' := by
      have h := ((isLatticePairing_def (uniquePairing hD)).mp hκD).1 j'
      rwa [Equiv.apply_symm_apply] at h
    have hmem2 : (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) ∈ pairedMeetSet j' := by
      have h := hβ_mem m hm
      have hj_eq : (⟨⟨((uniquePairing hL).symm m : L), hm⟩,
          (iic_supIrred_iff ⟨((uniquePairing hL).symm m : L), hm⟩).mpr
            ((uniquePairing hL).symm m).2⟩ : JoinIrred (Set.Iic m₀)) = j' := by
        apply Subtype.ext; apply Subtype.ext
        change ((uniquePairing hL).symm m : L) = ((j' : Set.Iic m₀) : L)
        rw [hsymm_m, coe_iicJoinIrredEquiv]
      rwa [hj_eq] at h
    obtain ⟨u₀, _, hu₀_uniq⟩ := hMD_uniq j'
    exact (hu₀_uniq _ hmem2).trans (hu₀_uniq _ hmem1).symm
  · intro m hm
    set mD : MeetIrred (Set.Iic m₀) :=
      ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩
    let jD : JoinIrred (Set.Iic m₀) :=
      ⟨⟨((uniquePairing hL).symm m : L), hm⟩,
        (iic_supIrred_iff _).mpr ((uniquePairing hL).symm m).2⟩
    have hmem1 : (mD : Set.Iic m₀) ∈ pairedMeetSet jD := hβ_mem m hm
    have hmem2 : (uniquePairing hD jD : Set.Iic m₀) ∈ pairedMeetSet jD :=
      ((isLatticePairing_def (uniquePairing hD)).mp hκD).1 jD
    obtain ⟨u₀, _, hu₀_uniq⟩ := hMD_uniq jD
    have happ_eq : uniquePairing hD jD = mD :=
      Subtype.ext ((hu₀_uniq _ hmem2).trans (hu₀_uniq _ hmem1).symm)
    have hsymm_eq : (uniquePairing hD).symm mD = jD :=
      ((uniquePairing hD).eq_symm_apply.mpr happ_eq).symm
    exact congrArg (fun x : JoinIrred (Set.Iic m₀) ↦ ((x : Set.Iic m₀) : L)) hsymm_eq

/-- Proposition 4.3 (`thm:semidistributive_semidistrim`): every finite semidistributive bounded
lattice is compatibly dismantlable. -/
theorem isCompatiblyDismantlable_of_isSemidistributive {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] [Order.IsSemidistributive L] : IsCompatiblyDismantlable L := by
  suffices ∀ n : ℕ, ∀ (M : Type u) [Lattice M] [BoundedOrder M] [Finite M]
      [Order.IsSemidistributive M], Nat.card M ≤ n → IsCompatiblyDismantlable M from
    this (Nat.card L) L le_rfl
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ hcard
    let _ : Fintype M := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card] at hcard
    have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (hcard.trans (Nat.zero_le 1))
    exact .subsingleton M
  | succ n ih =>
    intro M _ _ _ _ hcard
    by_cases hsub : Subsingleton M
    · exact .subsingleton M
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      have htop_ne : (⊤ : M) ≠ ⊥ := top_ne_bot
      obtain ⟨j₀, hj₀_atom, _⟩ :=
        (IsAtomic.eq_bot_or_exists_atom_le (⊤ : M)).resolve_left htop_ne
      have hj₀_cov : (⊥ : M) ⋖ j₀ := hj₀_atom.bot_covBy
      have hj₀_prime : SupPrime j₀ := Order.IsMeetSemidistributive.supPrime_of_covBy_bot hj₀_cov
      obtain ⟨m₀, hp⟩ := (Order.supPrime_iff_exists_isPrimePair j₀).mp hj₀_prime
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype (Set.Ici j₀) := Fintype.ofFinite _
      let _ : Fintype (Set.Iic m₀) := Fintype.ofFinite _
      have hcardU : Nat.card (Set.Ici j₀) ≤ n := by
        have hlt : Fintype.card (Set.Ici j₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨x, hx⟩, hx_eq⟩ := hsurj ⊥
          exact hj₀_cov.lt.not_ge (hx_eq ▸ hx)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      have hcardD : Nat.card (Set.Iic m₀) ≤ n := by
        have hlt : Fintype.card (Set.Iic m₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨x, hx⟩, hx_eq⟩ := hsurj j₀
          exact hp.not_le (hx_eq ▸ hx)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      have hU_CD : IsCompatiblyDismantlable (Set.Ici j₀) := ih (Set.Ici j₀) hcardU
      have hD_CD : IsCompatiblyDismantlable (Set.Iic m₀) := ih (Set.Iic m₀) hcardD
      obtain ⟨hα_irred, hα_bij, hα_pair⟩ := semidistributive_upper_alpha (L := M) j₀
      obtain ⟨hβ_irred, hβ_bij, hβ_pair⟩ := semidistributive_lower_beta (L := M) m₀
      exact .dismantle (isUniquelyPairedLattice_of_isSemidistributive (L := M)) hp
        (isUniquelyPairedLattice_of_isSemidistributive (L := Set.Ici j₀))
        (isUniquelyPairedLattice_of_isSemidistributive (L := Set.Iic m₀))
        hU_CD hD_CD hα_irred hα_bij hα_pair hβ_irred hβ_bij hβ_pair

end SemidistributiveDismantling

end Papers.arxiv_2111_08122
