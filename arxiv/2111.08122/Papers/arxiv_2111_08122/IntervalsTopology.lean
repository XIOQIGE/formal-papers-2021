module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.Semidistrim
public import PaperLib.Order.Lattice.CrosscutComplex

/-!
# Intervals and Poset Topology of Semidistrim Lattices (Sections 7.2 and 8)

This module formalizes Subsection 7.2 (*Intervals*) and Section 8 (*Poset Topology*) of
Colin Defant and Nathan Williams, *"Semidistrim Lattices"* (`arXiv:2111.08122v1`):

- **Lemma 7.4 (`lem:same_num`)**: `iicInfIrred_inf`, `iicLatticePairing`,
  `iicLatticePairing_isLatticePairing`.
- **Lemma 7.5 (`lem:paired`)**: `IsSemidistrimLattice.isUniquelyPairedLattice_iic`,
  `IsSemidistrimLattice.uniquePairing_iic_apply`.
- **Lemma 7.6 (`lem:intervalsrowmotable`)**: `IsSemidistrimLattice.isCompatiblyDismantlable_iic`.
- **Lemma 7.7 (`lem:galois_restriction`)**: `IsSemidistrimLattice.galoisGraph_iic_adj_iff`.
- **Theorem 7.8 (`thm:intervals`)**: `IsSemidistrimLattice.iic`, `IsSemidistrimLattice.ici`,
  `IsSemidistrimLattice.icc`.
- **Corollary 7.9 (`cor:intervals_compatible`)**: `alphaIccEquiv`, `betaIccEquiv`,
  `uniquePairing_icc_alphaIccEquiv`, `IsSemidistrimLattice.isDismantlingPair_of_isPrimePair`.
- **Corollary 7.10 (`cor:galois_label_intervals`)**: `galoisGraph_icc_adj_iff`,
  `coverLabel_icc_eq`.
- **Theorem 8.1**: `IsSemidistrimLattice.isCrosscutSimplicial`.
- **Corollary 8.2**:
  `IsSemidistrimLattice.orderComplex_contractible_or_homotopyEquiv_sphere`,
  `IsSemidistrimLattice.orderComplex_Ioo_contractible_or_homotopyEquiv_sphere`.

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace Papers.arxiv_2111_08122

/-! ### 1. Pairings and Uniqueness on Lower Intervals (Lemmas 7.4 and 7.5) -/

section LowerIntervalPairing

private lemma infIrredSucc_eq_of_unique_covBy {M : Type*} [Lattice M] [BoundedOrder M] [Finite M]
    {m y : M} (hcov : m ⋖ y) (huniq : ∀ z : M, m ⋖ z → z = y) :
    InfIrred m ∧ Order.infIrredSucc m = y := by
  have hm : InfIrred m := (Order.infIrred_iff_existsUnique_upperCovBy m).mpr ⟨y, hcov, huniq⟩
  refine ⟨hm, le_antisymm (Order.infIrredSucc_le_of_lt hcov.lt) ?_⟩
  have hlt : m < Order.infIrredSucc m := Order.lt_infIrredSucc hm
  obtain ⟨z, hmz, hz_le⟩ := exists_covBy_le_of_lt hlt
  exact (huniq z hmz) ▸ hz_le

/-- Lemma 7.4 (`lem:same_num`, meet-irreducibility and unique upper cover): in a semidistrim
lattice `L`, for every $v \in L$ and $j \in \mathcal{J}_{L_v}$, the element
$\kappa^{\wedge v}(j) = \kappa_L(j) \wedge v$ is meet-irreducible in $L_v = [\bot, v]$ and its
unique upper cover in $L_v$ is $(\kappa_L(j) \wedge v) \vee j$. -/
theorem iicInfIrred_inf {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (v : L) (j : JoinIrred (Set.Iic v)) :
    let jL := (iicJoinIrredEquiv v j).1
    let w : L := (uniquePairing hSD.isUniquelyPairedLattice jL : L) ⊓ v
    InfIrred (⟨w, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic v) ∧
      ((Order.infIrredSucc (⟨w, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic v) : Set.Iic v) : L) =
        w ⊔ (jL : L) := by
  intro jL w
  have hjv : (jL : L) ≤ v := (iicJoinIrredEquiv v j).2
  have hw_eq : w = v ⊓ (uniquePairing hSD.isUniquelyPairedLattice jL : L) := inf_comm _ _
  have hmem : jL ∈ upLabels hSD.isOverlappingLattice w := by
    rw [hw_eq]
    exact mem_upLabels_inf_uniquePairing hSD.isCompatiblyDismantlable hjv
  rw [mem_upLabels_iff] at hmem
  obtain ⟨y, hwy, hwm, hjLy⟩ := hmem
  have hlbl : coverLabel hSD.isOverlappingLattice hwy = jL :=
    (coverLabel_eq_iff hSD.isOverlappingLattice hwy jL).mpr ⟨hwm, hjLy⟩
  have hy_eq : y = w ⊔ (jL : L) := (sup_coverLabel_eq hSD.isOverlappingLattice hwy).symm.trans
    (congrArg (w ⊔ ·) (congrArg Subtype.val hlbl))
  have hyv : y ≤ v := hy_eq ▸ sup_le inf_le_right hjv
  let w_v : Set.Iic v := ⟨w, Set.mem_Iic.mpr inf_le_right⟩
  let y_v : Set.Iic v := ⟨y, Set.mem_Iic.mpr hyv⟩
  have hcov_v : w_v ⋖ y_v := iic_covBy_iff.mpr hwy
  have huniq : ∀ z : Set.Iic v, w_v ⋖ z → z = y_v := by
    intro z hwz
    by_contra hne
    have hneL : (z : L) ≠ y := fun h ↦ hne (Subtype.ext h)
    have hcovz : w ⋖ (z : L) := iic_covBy_iff.mp hwz
    let j' := coverLabel hSD.isOverlappingLattice hcovz
    have hj'_mem : j' ∈ upLabels hSD.isOverlappingLattice w :=
      coverLabel_mem_upLabels hSD.isOverlappingLattice hcovz
    have hjL_mem : jL ∈ upLabels hSD.isOverlappingLattice w := by
      rw [← hlbl]
      exact coverLabel_mem_upLabels hSD.isOverlappingLattice hwy
    have hz_eq : (z : L) = w ⊔ (j' : L) :=
      (sup_coverLabel_eq hSD.isOverlappingLattice hcovz).symm
    have hj'_ne : j' ≠ jL := fun h_eq ↦ hneL (hz_eq.trans (h_eq ▸ hy_eq.symm))
    have hj'_not_w : ¬ (j' : L) ≤ w := fun hle ↦
      hcovz.ne (hz_eq.trans (sup_eq_left.mpr hle)).symm
    have hj'_le_v : (j' : L) ≤ v :=
      (coverLabel_spec hSD.isOverlappingLattice hcovz).2.trans z.2
    have hj'_not_m : ¬ (j' : L) ≤ (uniquePairing hSD.isUniquelyPairedLattice jL : L) :=
      fun hle ↦ hj'_not_w (le_inf hle hj'_le_v)
    have hadj : (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj j' jL :=
      (galoisSimpleGraph_adj hSD.isUniquelyPairedLattice j' jL).mpr
        (Or.inl ((galoisGraph_adj hSD.isUniquelyPairedLattice j' jL).mpr ⟨hj'_not_m, hj'_ne⟩))
    exact hSD.upLabels_isIndepSet w hj'_mem hjL_mem hj'_ne hadj
  obtain ⟨hm, hsucc⟩ := infIrredSucc_eq_of_unique_covBy hcov_v huniq
  exact ⟨hm, (congrArg Subtype.val hsucc).trans hy_eq⟩

/-- Lemma 7.4 (`lem:same_num`, bijection): the map
$\kappa^{\wedge v} : \mathcal{J}_{L_v} \simeq \mathcal{M}_{L_v}$ defined by
$\kappa^{\wedge v}(j) = \kappa_L(j) \wedge v$ on a lower interval $L_v = [\bot, v]$ of a
semidistrim lattice. -/
noncomputable def iicLatticePairing {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (v : L) :
    JoinIrred (Set.Iic v) ≃ MeetIrred (Set.Iic v) :=
  Equiv.ofBijective
    (fun j ↦
      ⟨⟨(uniquePairing hSD.isUniquelyPairedLattice (iicJoinIrredEquiv v j).1 : L) ⊓ v,
        Set.mem_Iic.mpr inf_le_right⟩, (iicInfIrred_inf hSD v j).1⟩)
    ⟨by
      intro j₁ j₂ h_eq
      have hw_eq : (⟨(uniquePairing hSD.isUniquelyPairedLattice
            (iicJoinIrredEquiv v j₁).1 : L) ⊓ v, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic v) =
          ⟨(uniquePairing hSD.isUniquelyPairedLattice
            (iicJoinIrredEquiv v j₂).1 : L) ⊓ v, Set.mem_Iic.mpr inf_le_right⟩ :=
        congrArg Subtype.val h_eq
      have hsucc₁ := (iicInfIrred_inf hSD v j₁).2
      have hsucc₂ := (iicInfIrred_inf hSD v j₂).2
      have hcov₁ := iic_covBy_iff.mp (Order.covBy_infIrredSucc (iicInfIrred_inf hSD v j₁).1)
      have hlbl₁ : coverLabel hSD.isOverlappingLattice hcov₁ = (iicJoinIrredEquiv v j₁).1 :=
        (coverLabel_eq_iff hSD.isOverlappingLattice hcov₁ (iicJoinIrredEquiv v j₁).1).mpr
          ⟨inf_le_left, hsucc₁ ▸ le_sup_right⟩
      have hcov_eq : ((Order.infIrredSucc (⟨(uniquePairing hSD.isUniquelyPairedLattice
            (iicJoinIrredEquiv v j₁).1 : L) ⊓ v, Set.mem_Iic.mpr inf_le_right⟩ :
            Set.Iic v) : Set.Iic v) : L) =
          ((Order.infIrredSucc (⟨(uniquePairing hSD.isUniquelyPairedLattice
            (iicJoinIrredEquiv v j₂).1 : L) ⊓ v, Set.mem_Iic.mpr inf_le_right⟩ :
            Set.Iic v) : Set.Iic v) : L) :=
        congrArg (fun x : Set.Iic v ↦ ((Order.infIrredSucc x : Set.Iic v) : L)) hw_eq
      have hwL_eq : (uniquePairing hSD.isUniquelyPairedLattice
            (iicJoinIrredEquiv v j₁).1 : L) ⊓ v =
          (uniquePairing hSD.isUniquelyPairedLattice
            (iicJoinIrredEquiv v j₂).1 : L) ⊓ v :=
        congrArg Subtype.val hw_eq
      have hjL_eq : (iicJoinIrredEquiv v j₁).1 = (iicJoinIrredEquiv v j₂).1 := by
        rw [← hlbl₁]
        refine (coverLabel_eq_iff hSD.isOverlappingLattice hcov₁
          (iicJoinIrredEquiv v j₂).1).mpr ⟨?_, ?_⟩
        · change (uniquePairing hSD.isUniquelyPairedLattice (iicJoinIrredEquiv v j₁).1 : L) ⊓ v ≤ _
          rw [hwL_eq]
          exact inf_le_left
        · rw [hcov_eq, hsucc₂]
          exact le_sup_right
      exact (iicJoinIrredEquiv v).injective (Subtype.ext hjL_eq),
    by
      intro m
      have hcov_v : m.1 ⋖ Order.infIrredSucc m.1 := Order.covBy_infIrredSucc m.2
      have hcovL : (m.1 : L) ⋖ ((Order.infIrredSucc m.1 : Set.Iic v) : L) :=
        iic_covBy_iff.mp hcov_v
      let jL := coverLabel hSD.isOverlappingLattice hcovL
      obtain ⟨hm_le, hjL_le⟩ := coverLabel_spec hSD.isOverlappingLattice hcovL
      have hjL_v : (jL : L) ≤ v := hjL_le.trans (Order.infIrredSucc m.1).2
      let j : JoinIrred (Set.Iic v) := (iicJoinIrredEquiv v).symm ⟨jL, hjL_v⟩
      have hj_eq : (iicJoinIrredEquiv v j).1 = jL := by simp [j]
      refine ⟨j, Subtype.ext (Subtype.ext ?_)⟩
      change (uniquePairing hSD.isUniquelyPairedLattice (iicJoinIrredEquiv v j).1 : L) ⊓ v = m.1.1
      rw [hj_eq]
      refine le_antisymm ?_ (le_inf hm_le m.1.2)
      by_contra hnot
      have hlt : m.1 < (⟨(uniquePairing hSD.isUniquelyPairedLattice jL : L) ⊓ v,
          Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic v) :=
        lt_of_le_not_ge (le_inf hm_le m.1.2) hnot
      have hsucc_le : ((Order.infIrredSucc m.1 : Set.Iic v) : L) ≤
          (uniquePairing hSD.isUniquelyPairedLattice jL : L) ⊓ v :=
        Order.infIrredSucc_le_of_lt hlt
      exact (uniquePairing_isLatticePairing hSD.isUniquelyPairedLattice).not_le jL
        (hjL_le.trans (hsucc_le.trans inf_le_left))⟩

@[simp]
theorem coe_iicLatticePairing {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (v : L) (j : JoinIrred (Set.Iic v)) :
    (((iicLatticePairing hSD v j : MeetIrred (Set.Iic v)) : Set.Iic v) : L) =
      (uniquePairing hSD.isUniquelyPairedLattice (iicJoinIrredEquiv v j).1 : L) ⊓ v := by
  rfl

/-- Lemma 7.4 (`lem:same_num`): $\kappa^{\wedge v}$ is a lattice pairing on $L_v = [\bot, v]$. -/
theorem iicLatticePairing_isLatticePairing {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (v : L) :
    IsLatticePairing (iicLatticePairing hSD v) := by
  rw [isLatticePairing_iff]
  intro j
  let jL := (iicJoinIrredEquiv v j).1
  have hjL_coe : ((j : Set.Iic v) : L) = (jL : L) := (coe_iicJoinIrredEquiv v j).symm
  have hjv : (jL : L) ≤ v := (iicJoinIrredEquiv v j).2
  have hκ := uniquePairing_isLatticePairing hSD.isUniquelyPairedLattice
  refine ⟨?_, ?_, ?_⟩
  · rw [← Subtype.coe_le_coe, iic_supIrredPred j.1, hjL_coe, coe_iicLatticePairing]
    exact le_inf (hκ.supIrredPred_le jL)
      ((Order.supIrredPred_lt jL.2).le.trans hjv)
  · rw [← Subtype.coe_le_coe, hjL_coe]
    have hsucc := (iicInfIrred_inf hSD v j).2
    change (jL : L) ≤ ((Order.infIrredSucc (iicLatticePairing hSD v j).1 : Set.Iic v) : L)
    have hm_eq : (iicLatticePairing hSD v j).1 =
        ⟨(uniquePairing hSD.isUniquelyPairedLattice jL : L) ⊓ v, Set.mem_Iic.mpr inf_le_right⟩ :=
      rfl
    rw [hm_eq, hsucc]
    exact le_sup_right
  · rw [← Subtype.coe_le_coe, hjL_coe, coe_iicLatticePairing]
    exact fun hle ↦ hκ.not_le jL (hle.trans inf_le_left)

/-- Lemma 7.5 (`lem:paired`): for any semidistrim lattice `L` and $v \in L$, the lower interval
$L_v = [\bot, v]$ is uniquely paired. -/
theorem IsSemidistrimLattice.isUniquelyPairedLattice_iic {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (v : L) :
    IsUniquelyPairedLattice (Set.Iic v) := by
  classical
  let κ_v := iicLatticePairing hSD v
  have hκ_v := iicLatticePairing_isLatticePairing hSD v
  rw [isUniquelyPairedLattice_def]
  refine ⟨κ_v, hκ_v, fun lam hlam ↦ ?_⟩
  dsimp only at hlam
  let σ : JoinIrred (Set.Iic v) ≃ JoinIrred (Set.Iic v) := lam.trans κ_v.symm
  let eJ := iicJoinIrredEquiv v
  let σ_L : JoinIrred L ≃ JoinIrred L :=
    { toFun := fun j ↦ if h : (j : L) ≤ v then (eJ (σ (eJ.symm ⟨j, h⟩))).1 else j
      invFun := fun j ↦ if h : (j : L) ≤ v then (eJ (σ.symm (eJ.symm ⟨j, h⟩))).1 else j
      left_inv := fun j ↦ by
        dsimp only
        by_cases h : (j : L) ≤ v
        · simp only [h, ↓reduceDIte]
          have h2 : ((eJ (σ (eJ.symm ⟨j, h⟩))).1 : L) ≤ v := (eJ (σ (eJ.symm ⟨j, h⟩))).2
          simp only [h2, ↓reduceDIte, Subtype.eta, eJ.symm_apply_apply, σ.symm_apply_apply,
            eJ.apply_symm_apply]
        · simp only [h, ↓reduceDIte]
      right_inv := fun j ↦ by
        dsimp only
        by_cases h : (j : L) ≤ v
        · simp only [h, ↓reduceDIte]
          have h2 : ((eJ (σ.symm (eJ.symm ⟨j, h⟩))).1 : L) ≤ v :=
            (eJ (σ.symm (eJ.symm ⟨j, h⟩))).2
          simp only [h2, ↓reduceDIte, Subtype.eta, eJ.symm_apply_apply, σ.apply_symm_apply,
            eJ.apply_symm_apply]
        · simp only [h, ↓reduceDIte] }
  let κ_tilde : JoinIrred L ≃ MeetIrred L := σ_L.trans (uniquePairing hSD.isUniquelyPairedLattice)
  have hκ_L := uniquePairing_isLatticePairing hSD.isUniquelyPairedLattice
  have hκ_tilde : IsLatticePairing κ_tilde := by
    rw [isLatticePairing_iff]
    intro j
    by_cases hjv : (j : L) ≤ v
    · let j_v : JoinIrred (Set.Iic v) := eJ.symm ⟨j, hjv⟩
      have hjv_coe : ((j_v : Set.Iic v) : L) = (j : L) := coe_iicJoinIrredEquiv_symm v ⟨j, hjv⟩
      have hσ_eq : σ_L j = (eJ (σ j_v)).1 := by
        change (if h : (j : L) ≤ v then (eJ (σ (eJ.symm ⟨j, h⟩))).1 else j) = _
        simp only [hjv, ↓reduceDIte]
        rfl
      have hlam_eq : κ_v (σ j_v) = lam j_v := κ_v.apply_symm_apply (lam j_v)
      have hm_inf : (κ_tilde j : L) ⊓ v = ((lam j_v : MeetIrred (Set.Iic v)) : L) := by
        change (uniquePairing hSD.isUniquelyPairedLattice (σ_L j) : L) ⊓ v = _
        rw [hσ_eq, ← coe_iicLatticePairing hSD v (σ j_v), hlam_eq]
      have hinf_j : (κ_tilde j : L) ⊓ (j : L) = Order.supIrredPred (j : L) := by
        calc (κ_tilde j : L) ⊓ (j : L)
            = (κ_tilde j : L) ⊓ (v ⊓ (j : L)) := by rw [inf_eq_right.mpr hjv]
          _ = ((κ_tilde j : L) ⊓ v) ⊓ (j : L) := (inf_assoc _ _ _).symm
          _ = (((lam j_v : MeetIrred (Set.Iic v)) : Set.Iic v) : L) ⊓
                ((j_v : Set.Iic v) : L) := by rw [hm_inf, hjv_coe]
          _ = (((j_v : Set.Iic v) ⊓ (lam j_v : Set.Iic v) : Set.Iic v) : L) := by
              rw [inf_comm]; rfl
          _ = ((Order.supIrredPred (j_v : Set.Iic v) : Set.Iic v) : L) :=
              congrArg Subtype.val (hlam.inf_eq_supIrredPred j_v)
          _ = Order.supIrredPred (j : L) := (iic_supIrredPred j_v.1).trans
              (congrArg Order.supIrredPred hjv_coe)
      refine ⟨?_, ?_, ?_⟩
      · rw [← hinf_j]; exact inf_le_left
      · have hsucc_v : ((Order.infIrredSucc (lam j_v).1 : Set.Iic v) : L) =
            ((lam j_v : MeetIrred (Set.Iic v)) : L) ⊔ ((σ j_v : Set.Iic v) : L) := by
          rw [← hlam_eq]
          have hs := (iicInfIrred_inf hSD v (σ j_v)).2
          have hc : ((eJ (σ j_v)).1 : L) = ((σ j_v : Set.Iic v) : L) :=
            coe_iicJoinIrredEquiv v (σ j_v)
          exact hs.trans (congrArg _ hc)
        have h1 : ((lam j_v : MeetIrred (Set.Iic v)) : L) ≤
            Order.infIrredSucc (κ_tilde j : L) := by
          rw [← hm_inf]
          exact inf_le_left.trans (Order.le_infIrredSucc (κ_tilde j : L))
        have h2 : ((σ j_v : Set.Iic v) : L) ≤ Order.infIrredSucc (κ_tilde j : L) := by
          have hc : ((σ j_v : Set.Iic v) : L) = (σ_L j : L) := by
            rw [hσ_eq]; exact (coe_iicJoinIrredEquiv v (σ j_v)).symm
          rw [hc]
          exact hκ_L.le_infIrredSucc (σ_L j)
        have hj_le_succ : (j : L) ≤ ((Order.infIrredSucc (lam j_v).1 : Set.Iic v) : L) := by
          rw [← hjv_coe]
          exact Subtype.coe_le_coe.mpr (hlam.le_infIrredSucc j_v)
        exact hj_le_succ.trans (hsucc_v ▸ sup_le h1 h2)
      · intro hle
        have heq : (κ_tilde j : L) ⊓ (j : L) = (j : L) := inf_eq_right.mpr hle
        exact (Order.supIrredPred_lt j.2).ne (hinf_j.symm.trans heq)
    · have hσ_eq : σ_L j = j := by
        change (if h : (j : L) ≤ v then (eJ (σ (eJ.symm ⟨j, h⟩))).1 else j) = j
        simp only [hjv, ↓reduceDIte]
      change (Order.supIrredPred (j : L) ≤ (uniquePairing hSD.isUniquelyPairedLattice (σ_L j) : L))
        ∧ ((j : L) ≤ Order.infIrredSucc (uniquePairing hSD.isUniquelyPairedLattice (σ_L j) : L))
        ∧ ¬ ((j : L) ≤ (uniquePairing hSD.isUniquelyPairedLattice (σ_L j) : L))
      rw [hσ_eq]
      exact ⟨hκ_L.supIrredPred_le j, hκ_L.le_infIrredSucc j, hκ_L.not_le j⟩
  have h_eq := eq_uniquePairing_of_isLatticePairing hSD.isUniquelyPairedLattice hκ_tilde
  ext j_v
  have hjv : ((eJ j_v).1 : L) ≤ v := (eJ j_v).2
  have happ : κ_tilde (eJ j_v).1 = uniquePairing hSD.isUniquelyPairedLattice (eJ j_v).1 :=
    congrFun (congrArg DFunLike.coe h_eq) (eJ j_v).1
  have hσ_id : σ_L (eJ j_v).1 = (eJ j_v).1 :=
    (uniquePairing hSD.isUniquelyPairedLattice).injective happ
  have hσ_def : σ_L (eJ j_v).1 = (eJ (σ j_v)).1 := by
    change (if h : ((eJ j_v).1 : L) ≤ v then (eJ (σ (eJ.symm ⟨(eJ j_v).1, h⟩))).1 else _) = _
    simp only [hjv, ↓reduceDIte, Subtype.eta, eJ.symm_apply_apply]
  have hσ_jv : σ j_v = j_v := eJ.injective (Subtype.ext (hσ_def.symm.trans hσ_id))
  have hlam_eq : κ_v.symm (lam j_v) = j_v := hσ_jv
  exact congrArg Subtype.val (congrArg Subtype.val (κ_v.symm_apply_eq.mp hlam_eq))

/-- Lemma 7.5 (`lem:paired`, explicit formula): for any semidistrim lattice `L`, $v \in L$, and
$j \in \mathcal{J}_{L_v}$, the unique pairing on $L_v = [\bot, v]$ satisfies
$\kappa_{L_v}(j) = \kappa_L(j) \wedge v$. -/
theorem IsSemidistrimLattice.uniquePairing_iic_apply {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (v : L) (j : JoinIrred (Set.Iic v)) :
    (((uniquePairing (hSD.isUniquelyPairedLattice_iic v) j :
      MeetIrred (Set.Iic v)) : Set.Iic v) : L) =
      (uniquePairing hSD.isUniquelyPairedLattice (iicJoinIrredEquiv v j).1 : L) ⊓ v := by
  have heq := eq_uniquePairing_of_isLatticePairing (hSD.isUniquelyPairedLattice_iic v)
    (iicLatticePairing_isLatticePairing hSD v)
  rw [← heq, coe_iicLatticePairing]

/-- Lemma 7.7 (`lem:galois_restriction`): for any semidistrim lattice `L` and $v \in L$, the Galois
graph $G_{L_v}$ of $L_v = [\bot, v]$ is the induced subgraph of $G_L$ on $\mathcal{J}_{L_v}$. -/
theorem IsSemidistrimLattice.galoisGraph_iic_adj_iff {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (v : L) (j₁ j₂ : JoinIrred (Set.Iic v)) :
    (galoisGraph (hSD.isUniquelyPairedLattice_iic v)).Adj j₁ j₂ ↔
      (galoisGraph hSD.isUniquelyPairedLattice).Adj
        (iicJoinIrredEquiv v j₁).1 (iicJoinIrredEquiv v j₂).1 := by
  rw [galoisGraph_adj, galoisGraph_adj]
  have hne : j₁ ≠ j₂ ↔ (iicJoinIrredEquiv v j₁).1 ≠ (iicJoinIrredEquiv v j₂).1 :=
    ⟨fun h heq ↦ h ((iicJoinIrredEquiv v).injective (Subtype.ext heq)),
      fun h heq ↦ h (congrArg (fun x ↦ (iicJoinIrredEquiv v x).1) heq)⟩
  have hj₁_coe : ((j₁ : Set.Iic v) : L) = ((iicJoinIrredEquiv v j₁).1 : L) :=
    (coe_iicJoinIrredEquiv v j₁).symm
  rw [hne, ← Subtype.coe_le_coe, hj₁_coe, hSD.uniquePairing_iic_apply v j₂]
  have hj₁_v : ((iicJoinIrredEquiv v j₁).1 : L) ≤ v := (iicJoinIrredEquiv v j₁).2
  exact and_congr_left' (not_congr
    ⟨fun hle ↦ hle.trans inf_le_left, fun hle ↦ le_inf hle hj₁_v⟩)

end LowerIntervalPairing

/-! ### 2. Dismantlability and Semidistrim Closure of Intervals (Lemma 7.6, Theorem 7.8) -/

section IntervalClosure

private def iicIicOrderIso {L : Type u} [Preorder L] {m₀ v : L} (hv : v ≤ m₀) :
    Set.Iic (⟨v, hv⟩ : Set.Iic m₀) ≃o Set.Iic v where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, x.2.trans hv⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def iciInIicOrderIso {L : Type u} [Preorder L] {j₀ v : L} (hjv : j₀ ≤ v) :
    Set.Iic (⟨v, hjv⟩ : Set.Ici j₀) ≃o Set.Ici (⟨j₀, hjv⟩ : Set.Iic v) where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def iccOrderIsoIicIci {L : Type u} [Preorder L] (u v : L) [Fact (u ≤ v)] :
    Set.Iic (⟨v, Set.mem_Ici.mpr (Fact.out : u ≤ v)⟩ : Set.Ici u) ≃o Set.Icc u v where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Lemma 7.6 (`lem:intervalsrowmotable`): if `L` is semidistrim and $v \in L$, then the lower
interval $L_v = [\bot, v]$ is compatibly dismantlable. -/
theorem IsSemidistrimLattice.isCompatiblyDismantlable_iic {L : Type u} [Lattice L]
    [BoundedOrder L] [Finite L] (hSD : IsSemidistrimLattice L) (v : L) :
    IsCompatiblyDismantlable (Set.Iic v) := by
  suffices hmain : ∀ (n : ℕ) (M : Type u) [Lattice M] [BoundedOrder M] [Finite M]
      (hM : IsSemidistrimLattice M), Nat.card M ≤ n → ∀ v : M,
      IsCompatiblyDismantlable (Set.Iic v) from
    hmain (Nat.card L) L hSD le_rfl v
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ hcard _
    have hpos : 0 < Nat.card M := Nat.card_pos
    omega
  | succ n ih =>
    intro M _ _ _ hM hcard v
    by_cases hsub : Subsingleton (Set.Iic v)
    · exact .subsingleton (Set.Iic v)
    · have hNontriv_v : Nontrivial (Set.Iic v) := not_subsingleton_iff_nontrivial.mp hsub
      have hNontriv_M : Nontrivial M := by
        obtain ⟨x, y, hxy⟩ := hNontriv_v
        exact ⟨⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h)⟩⟩
      obtain ⟨j₀, m₀, hd⟩ := hM.isCompatiblyDismantlable.exists_isDismantlingPair
      obtain ⟨hSD_U, hSD_D⟩ := hM.dismantling_intervals hd
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype (Set.Ici j₀) := Fintype.ofFinite _
      let _ : Fintype (Set.Iic m₀) := Fintype.ofFinite _
      have hcardU : Nat.card (Set.Ici j₀) ≤ n := by
        have hlt : Fintype.card (Set.Ici j₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨y, hy⟩, hy_eq⟩ := hsurj m₀
          exact hd.primePair.not_le (hy.trans hy_eq.le)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      have hcardD : Nat.card (Set.Iic m₀) ≤ n := by
        have hlt : Fintype.card (Set.Iic m₀) < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨y, hy⟩, hy_eq⟩ := hsurj j₀
          exact hd.primePair.not_le (hy_eq ▸ hy)
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      rcases hd.primePair v with ⟨hv_m0, _⟩ | ⟨_, hj0_v⟩
      · -- Case `v ∈ L₀ = [⊥, m₀]`
        exact isCompatiblyDismantlable_of_orderIso (iicIicOrderIso hv_m0)
          (ih (Set.Iic m₀) hSD_D hcardD ⟨v, hv_m0⟩)
      · -- Case `v ∈ L⁰ = [j₀, ⊤]`
        let hUP_v := hM.isUniquelyPairedLattice_iic v
        let j₀_v : Set.Iic v := ⟨j₀, hj0_v⟩
        let m₀_v : Set.Iic v := ⟨m₀ ⊓ v, Set.mem_Iic.mpr inf_le_right⟩
        have hp_v : Order.IsPrimePair j₀_v m₀_v := fun y ↦ by
          rcases hd.primePair y.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨le_inf h1 y.2, h2⟩
          · exact Or.inr ⟨fun hle ↦ h1 ((Subtype.coe_le_coe.mpr hle).trans inf_le_left), h2⟩
        let eU := iciInIicOrderIso hj0_v
        have hCD_U : IsCompatiblyDismantlable (Set.Ici j₀_v) :=
          isCompatiblyDismantlable_of_orderIso eU
            (ih (Set.Ici j₀) hSD_U hcardU ⟨v, hj0_v⟩)
        let eD : Set.Iic (⟨m₀ ⊓ v, Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) ≃o Set.Iic m₀_v :=
          { toFun := fun x ↦ ⟨⟨x.1.1, x.2.trans inf_le_right⟩, x.2⟩
            invFun := fun x ↦ ⟨⟨x.1.1, x.2.trans inf_le_left⟩, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        have hCD_D : IsCompatiblyDismantlable (Set.Iic m₀_v) :=
          isCompatiblyDismantlable_of_orderIso eD
            (ih (Set.Iic m₀) hSD_D hcardD ⟨m₀ ⊓ v, Set.mem_Iic.mpr inf_le_left⟩)
        have hUP_U_eq : hCD_U.isUniquelyPairedLattice =
            isUniquelyPairedLattice_of_orderIso eU
              (hSD_U.isUniquelyPairedLattice_iic ⟨v, hj0_v⟩) :=
          Subsingleton.elim _ _
        -- Verify `alpha_supIrred`
        have hα_irred : ∀ j : JoinIrred (Set.Iic v), j₀_v ≤ (uniquePairing hUP_v j : Set.Iic v) →
            SupIrred (⟨j₀_v ⊔ (j : Set.Iic v), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀_v) := by
          intro j hj_le
          have hj_le_L : j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice
              (iicJoinIrredEquiv v j).1 : M) := by
            have h1 : j₀ ≤ ((uniquePairing hUP_v j : Set.Iic v) : M) := hj_le
            rw [hM.uniquePairing_iic_apply v j] at h1
            exact h1.trans inf_le_left
          have hirr_U : SupIrred (⟨j₀ ⊔ ((iicJoinIrredEquiv v j).1 : M),
              Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) :=
            hd.alpha_supIrred (iicJoinIrredEquiv v j).1 hj_le_L
          have hjv : ((iicJoinIrredEquiv v j).1 : M) ≤ v := (iicJoinIrredEquiv v j).2
          let x_Uv : Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀) :=
            ⟨⟨j₀ ⊔ ((iicJoinIrredEquiv v j).1 : M), Set.mem_Ici.mpr le_sup_left⟩,
              sup_le hj0_v hjv⟩
          have hirr_Uv : SupIrred x_Uv := (iic_supIrred_iff x_Uv).mpr hirr_U
          have hx_eq : ((joinIrredOrderIsoEquiv eU ⟨x_Uv, hirr_Uv⟩ : JoinIrred (Set.Ici j₀_v)) :
              Set.Ici j₀_v) = ⟨j₀_v ⊔ (j : Set.Iic v), Set.mem_Ici.mpr le_sup_left⟩ := by
            rw [coe_joinIrredOrderIsoEquiv]
            apply Subtype.ext; apply Subtype.ext
            change j₀ ⊔ ((iicJoinIrredEquiv v j).1 : M) = j₀ ⊔ ((j : Set.Iic v) : M)
            rw [coe_iicJoinIrredEquiv]
          exact hx_eq ▸ (joinIrredOrderIsoEquiv eU ⟨x_Uv, hirr_Uv⟩).2
        -- Verify `alpha_bijective`
        have hα_bij : Function.Bijective
            (fun j : {j : JoinIrred (Set.Iic v) // j₀_v ≤ (uniquePairing hUP_v j : Set.Iic v)} ↦
              (⟨⟨j₀_v ⊔ (j.1 : Set.Iic v), Set.mem_Ici.mpr le_sup_left⟩,
                hα_irred j.1 j.2⟩ : JoinIrred (Set.Ici j₀_v))) := by
          refine ⟨?_, ?_⟩
          · intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h_eq
            have hval0 : j₀ ⊔ ((j₁ : Set.Iic v) : M) = j₀ ⊔ ((j₂ : Set.Iic v) : M) :=
              congrArg (fun x : JoinIrred (Set.Ici j₀_v) ↦ ((x : Set.Ici j₀_v) : M)) h_eq
            have hval : j₀ ⊔ ((iicJoinIrredEquiv v j₁).1 : M) =
                j₀ ⊔ ((iicJoinIrredEquiv v j₂).1 : M) := by
              rw [coe_iicJoinIrredEquiv, coe_iicJoinIrredEquiv]
              exact hval0
            have hj₁_L : j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice
                (iicJoinIrredEquiv v j₁).1 : M) := by
              have h1 : j₀ ≤ ((uniquePairing hUP_v j₁ : Set.Iic v) : M) := hj₁
              rw [hM.uniquePairing_iic_apply v j₁] at h1
              exact h1.trans inf_le_left
            have hj₂_L : j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice
                (iicJoinIrredEquiv v j₂).1 : M) := by
              have h1 : j₀ ≤ ((uniquePairing hUP_v j₂ : Set.Iic v) : M) := hj₂
              rw [hM.uniquePairing_iic_apply v j₂] at h1
              exact h1.trans inf_le_left
            have hα_eq : dismantlingUpperAlphaEquiv hd ⟨(iicJoinIrredEquiv v j₁).1, hj₁_L⟩ =
                dismantlingUpperAlphaEquiv hd ⟨(iicJoinIrredEquiv v j₂).1, hj₂_L⟩ := by
              apply Subtype.ext; apply Subtype.ext
              rw [coe_dismantlingUpperAlphaEquiv, coe_dismantlingUpperAlphaEquiv]
              exact hval
            have hjL_eq : (iicJoinIrredEquiv v j₁).1 = (iicJoinIrredEquiv v j₂).1 :=
              congrArg (fun z : {j : JoinIrred M //
                j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice j : M)} ↦ z.1)
                ((dismantlingUpperAlphaEquiv hd).injective hα_eq)
            exact Subtype.ext ((iicJoinIrredEquiv v).injective (Subtype.ext hjL_eq))
          · intro j'
            let j'_Uv : JoinIrred (Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀)) :=
              (joinIrredOrderIsoEquiv eU).symm j'
            let j'_U : JoinIrred (Set.Ici j₀) := (iicJoinIrredEquiv ⟨v, hj0_v⟩ j'_Uv).1
            obtain ⟨j_dom, hαL⟩ := (dismantlingUpperAlphaEquiv hd).surjective j'_U
            let jL := j_dom.1
            have hj0_m : j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice jL : M) := j_dom.2
            have h1 : j₀ ⊔ (jL : M) = (((j' : Set.Ici j₀_v) : Set.Iic v) : M) := by
              have hα_val := congrArg
                (fun x : JoinIrred (Set.Ici j₀) ↦ ((x : Set.Ici j₀) : M)) hαL
              rw [coe_dismantlingUpperAlphaEquiv] at hα_val
              have hju_val : ((j'_U : Set.Ici j₀) : M) =
                  (((j'_Uv : Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀)) : Set.Ici j₀) : M) :=
                congrArg (fun x : Set.Ici j₀ ↦ (x : M))
                  (coe_iicJoinIrredEquiv (⟨v, hj0_v⟩ : Set.Ici j₀) j'_Uv)
              have hjuv_val : (((j'_Uv : Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀)) : Set.Ici j₀) : M) =
                  (((j' : Set.Ici j₀_v) : Set.Iic v) : M) := by
                have hc := coe_joinIrredOrderIsoEquiv_symm eU j'
                exact congrArg (fun x : Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀) ↦ (x.1 : M)) hc
              exact hα_val.trans (hju_val.trans hjuv_val)
            have hjL_v : (jL : M) ≤ v := le_sup_right.trans (h1.le.trans j'.1.1.2)
            let j_v : JoinIrred (Set.Iic v) := (iicJoinIrredEquiv v).symm ⟨jL, hjL_v⟩
            have hj_v_le : j₀_v ≤ (uniquePairing hUP_v j_v : Set.Iic v) := by
              rw [← Subtype.coe_le_coe, hM.uniquePairing_iic_apply v j_v]
              have hc : (iicJoinIrredEquiv v j_v).1 = jL := by simp [j_v]
              rw [hc]
              exact le_inf hj0_m hj0_v
            refine ⟨(⟨j_v, hj_v_le⟩ :
              {j : JoinIrred (Set.Iic v) // j₀_v ≤ (uniquePairing hUP_v j : Set.Iic v)}),
              Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
            dsimp only
            change j₀ ⊔ ((j_v : Set.Iic v) : M) = (((j' : Set.Ici j₀_v) : Set.Iic v) : M)
            rw [coe_iicJoinIrredEquiv_symm]
            exact h1
        -- Verify `alpha_pairing`
        have hα_pair : ∀ (j : JoinIrred (Set.Iic v))
            (hj : j₀_v ≤ (uniquePairing hUP_v j : Set.Iic v)),
            (((uniquePairing hCD_U.isUniquelyPairedLattice
              ⟨⟨j₀_v ⊔ (j : Set.Iic v), Set.mem_Ici.mpr le_sup_left⟩,
                hα_irred j hj⟩ : MeetIrred (Set.Ici j₀_v)) : Set.Ici j₀_v) : Set.Iic v) =
              (uniquePairing hUP_v j : Set.Iic v) := by
          intro j hj
          apply Subtype.ext
          have hj_L : j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice
              (iicJoinIrredEquiv v j).1 : M) := by
            have h1 : j₀ ≤ ((uniquePairing hUP_v j : Set.Iic v) : M) := hj
            rw [hM.uniquePairing_iic_apply v j] at h1
            exact h1.trans inf_le_left
          have hα_le_v : (dismantlingUpperAlphaEquiv hd ⟨(iicJoinIrredEquiv v j).1, hj_L⟩ :
              Set.Ici j₀) ≤ ⟨v, hj0_v⟩ := by
            rw [← Subtype.coe_le_coe, coe_dismantlingUpperAlphaEquiv]
            exact sup_le hj0_v (iicJoinIrredEquiv v j).2
          let j'_Uv : JoinIrred (Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀)) :=
            (iicJoinIrredEquiv ⟨v, hj0_v⟩).symm
              ⟨dismantlingUpperAlphaEquiv hd ⟨(iicJoinIrredEquiv v j).1, hj_L⟩, hα_le_v⟩
          have hj'_eq : joinIrredOrderIsoEquiv eU j'_Uv =
              ⟨⟨j₀_v ⊔ (j : Set.Iic v), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩ := by
            apply Subtype.ext
            rw [coe_joinIrredOrderIsoEquiv]
            apply Subtype.ext; apply Subtype.ext
            have hc := congrArg (fun x : Set.Ici j₀ ↦ (x : M))
              (coe_iicJoinIrredEquiv_symm ⟨v, hj0_v⟩
                ⟨dismantlingUpperAlphaEquiv hd ⟨(iicJoinIrredEquiv v j).1, hj_L⟩, hα_le_v⟩)
            change (((j'_Uv : Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀)) : Set.Ici j₀) : M) =
              j₀ ⊔ ((j : Set.Iic v) : M)
            rw [hc, coe_dismantlingUpperAlphaEquiv, coe_iicJoinIrredEquiv]
          rw [hUP_U_eq, ← hj'_eq,
            uniquePairing_orderIso_apply eU (hSD_U.isUniquelyPairedLattice_iic ⟨v, hj0_v⟩) j'_Uv]
          change (((uniquePairing (hSD_U.isUniquelyPairedLattice_iic ⟨v, hj0_v⟩) j'_Uv :
              MeetIrred (Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀))) :
              Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀)) : M) =
            ((uniquePairing hUP_v j : Set.Iic v) : M)
          have h1 := hSD_U.uniquePairing_iic_apply ⟨v, hj0_v⟩ j'_Uv
          have h1L : (((uniquePairing (hSD_U.isUniquelyPairedLattice_iic ⟨v, hj0_v⟩) j'_Uv :
              MeetIrred (Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀))) :
              Set.Iic (⟨v, hj0_v⟩ : Set.Ici j₀)) : M) =
            (((uniquePairing hSD_U.isUniquelyPairedLattice
              (iicJoinIrredEquiv ⟨v, hj0_v⟩ j'_Uv).1 : MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : M)
              ⊓ v :=
            congrArg (fun x : Set.Ici j₀ ↦ (x : M)) h1
          rw [h1L]
          have h2 : (iicJoinIrredEquiv ⟨v, hj0_v⟩ j'_Uv).1 =
              dismantlingUpperAlphaEquiv hd ⟨(iicJoinIrredEquiv v j).1, hj_L⟩ := by
            simp [j'_Uv]
          have hUP_U0 : hSD_U.isUniquelyPairedLattice =
              hd.upperDismantlable.isUniquelyPairedLattice := Subsingleton.elim _ _
          rw [h2, hUP_U0, hd.uniquePairing_upper_apply ⟨(iicJoinIrredEquiv v j).1, hj_L⟩,
            hM.uniquePairing_iic_apply v j]
        -- Helper formula for `uniquePairing` on `(L_v)_0 = Set.Iic m₀_v` via `eD` and Lemma 7.5
        have hUP_D_apply : ∀ jD : JoinIrred (Set.Iic m₀_v),
            ((((uniquePairing hCD_D.isUniquelyPairedLattice jD :
              MeetIrred (Set.Iic m₀_v)) : Set.Iic m₀_v) : Set.Iic v) : M) =
              (m₀ ⊓ v) ⊓ (uniquePairing hM.isUniquelyPairedLattice
                ⟨(((jD : Set.Iic m₀_v) : Set.Iic v) : M),
                  (iic_supIrred_iff jD.1.1).mp ((iic_supIrred_iff jD.1).mp jD.2)⟩ : M) := by
          intro jD
          have hUP_eq2 : hCD_D.isUniquelyPairedLattice =
              isUniquelyPairedLattice_of_orderIso eD
                (hSD_D.isUniquelyPairedLattice_iic ⟨m₀ ⊓ v, Set.mem_Iic.mpr inf_le_left⟩) :=
            Subsingleton.elim _ _
          let jD' := (joinIrredOrderIsoEquiv eD).symm jD
          have hjD_eq : joinIrredOrderIsoEquiv eD jD' = jD :=
            (joinIrredOrderIsoEquiv eD).apply_symm_apply jD
          rw [hUP_eq2, ← hjD_eq, uniquePairing_orderIso_apply eD
            (hSD_D.isUniquelyPairedLattice_iic ⟨m₀ ⊓ v, Set.mem_Iic.mpr inf_le_left⟩) jD']
          let bM : Set.Iic m₀ := ⟨m₀ ⊓ v, Set.mem_Iic.mpr inf_le_left⟩
          have h1 := hSD_D.uniquePairing_iic_apply bM jD'
          have h1L : ((((uniquePairing
              (hSD_D.isUniquelyPairedLattice_iic bM) jD' :
              MeetIrred (Set.Iic bM)) : Set.Iic bM) : Set.Iic m₀) : M) =
            (((uniquePairing hSD_D.isUniquelyPairedLattice
              (iicJoinIrredEquiv bM jD').1 :
              MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : M) ⊓ (m₀ ⊓ v) := by
            let aM : Set.Iic m₀ := (uniquePairing hSD_D.isUniquelyPairedLattice
              (iicJoinIrredEquiv bM jD').1 : Set.Iic m₀)
            have hc := congrArg (fun x : Set.Iic m₀ ↦ (x : M)) h1
            exact hc.trans (le_antisymm
              (le_inf (Subtype.coe_le_coe.mpr (inf_le_left (a := aM) (b := bM)))
                (Subtype.coe_le_coe.mpr (inf_le_right (a := aM) (b := bM))))
              (Subtype.coe_le_coe.mpr (le_inf (a := aM) (b := bM) inf_le_left inf_le_right)))
          change ((((uniquePairing
              (hSD_D.isUniquelyPairedLattice_iic bM) jD' :
              MeetIrred (Set.Iic bM)) : Set.Iic bM) : Set.Iic m₀) : M) = _
          rw [h1L]
          have hUP_D0 : hSD_D.isUniquelyPairedLattice =
              hd.lowerDismantlable.isUniquelyPairedLattice := Subsingleton.elim _ _
          rw [hUP_D0, hd.uniquePairing_lower_apply]
          have hjL_eq : (iicJoinIrredEquiv m₀
              (iicJoinIrredEquiv ⟨m₀ ⊓ v, Set.mem_Iic.mpr inf_le_left⟩ jD').1).1 =
              ⟨(((joinIrredOrderIsoEquiv eD jD' : Set.Iic m₀_v) : Set.Iic v) : M),
                (iic_supIrred_iff _).mp ((iic_supIrred_iff _).mp
                  (joinIrredOrderIsoEquiv eD jD').2)⟩ := by
            apply Subtype.ext
            rw [coe_iicJoinIrredEquiv]
            have hc1 := congrArg (fun x : Set.Iic m₀ ↦ (x : M))
              (coe_iicJoinIrredEquiv ⟨m₀ ⊓ v, Set.mem_Iic.mpr inf_le_left⟩ jD')
            have hc2 := congrArg (fun x : Set.Iic m₀_v ↦ (x.1 : M))
              (coe_joinIrredOrderIsoEquiv eD jD')
            exact hc1.trans hc2.symm
          rw [hjL_eq]
          set uM := (uniquePairing hM.isUniquelyPairedLattice _ : M)
          calc (m₀ ⊓ uM) ⊓ (m₀ ⊓ v) = (m₀ ⊓ m₀) ⊓ (v ⊓ uM) := by ac_rfl
            _ = m₀ ⊓ (v ⊓ uM) := by rw [inf_idem]
            _ = (m₀ ⊓ v) ⊓ uM := (inf_assoc _ _ _).symm
        -- Verify `beta_infIrred` via `hUP_D_apply` (Eq. (2) of `main.tex`)
        have hβ_eq : ∀ (m : MeetIrred (Set.Iic v))
            (hm : ((uniquePairing hUP_v).symm m : Set.Iic v) ≤ m₀_v),
            let jD : JoinIrred (Set.Iic m₀_v) :=
              (iicJoinIrredEquiv m₀_v).symm ⟨(uniquePairing hUP_v).symm m, hm⟩
            ((m₀_v ⊓ (m : Set.Iic v) : Set.Iic v) : M) =
              ((((uniquePairing hCD_D.isUniquelyPairedLattice jD :
                MeetIrred (Set.Iic m₀_v)) : Set.Iic m₀_v) : Set.Iic v) : M) := by
          intro m hm jD
          rw [hUP_D_apply jD]
          set j_v := (uniquePairing hUP_v).symm m
          have hm_app : m = uniquePairing hUP_v j_v :=
            ((uniquePairing hUP_v).apply_symm_apply m).symm
          change (m₀ ⊓ v) ⊓ ((m : Set.Iic v) : M) = _
          rw [hm_app, hM.uniquePairing_iic_apply v j_v]
          have hj_eq : (⟨(((jD : Set.Iic m₀_v) : Set.Iic v) : M),
              (iic_supIrred_iff jD.1.1).mp ((iic_supIrred_iff jD.1).mp jD.2)⟩ : JoinIrred M) =
              (iicJoinIrredEquiv v j_v).1 := by
            apply Subtype.ext
            have hc1 := congrArg (fun x : Set.Iic v ↦ (x : M))
              (coe_iicJoinIrredEquiv_symm m₀_v ⟨j_v, hm⟩)
            exact hc1.trans (coe_iicJoinIrredEquiv v j_v).symm
          rw [hj_eq]
          set uM := (uniquePairing hM.isUniquelyPairedLattice (iicJoinIrredEquiv v j_v).1 : M)
          calc (m₀ ⊓ v) ⊓ (uM ⊓ v) = (m₀ ⊓ (v ⊓ v)) ⊓ uM := by ac_rfl
            _ = (m₀ ⊓ v) ⊓ uM := by rw [inf_idem]
        have hβ_irred : ∀ m : MeetIrred (Set.Iic v),
            ((uniquePairing hUP_v).symm m : Set.Iic v) ≤ m₀_v →
            InfIrred (⟨m₀_v ⊓ (m : Set.Iic v), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀_v) := by
          intro m hm
          let jD : JoinIrred (Set.Iic m₀_v) :=
            (iicJoinIrredEquiv m₀_v).symm ⟨(uniquePairing hUP_v).symm m, hm⟩
          have heq : (⟨m₀_v ⊓ (m : Set.Iic v), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀_v) =
              (uniquePairing hCD_D.isUniquelyPairedLattice jD).1 :=
            Subtype.ext (Subtype.ext (hβ_eq m hm))
          rw [heq]
          exact (uniquePairing hCD_D.isUniquelyPairedLattice jD).2
        have hβ_pair : ∀ (m : MeetIrred (Set.Iic v))
            (hm : ((uniquePairing hUP_v).symm m : Set.Iic v) ≤ m₀_v),
            ((((uniquePairing hCD_D.isUniquelyPairedLattice).symm
              ⟨⟨m₀_v ⊓ (m : Set.Iic v), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩ :
              JoinIrred (Set.Iic m₀_v)) : Set.Iic m₀_v) : Set.Iic v) =
              ((uniquePairing hUP_v).symm m : Set.Iic v) := by
          intro m hm
          let jD : JoinIrred (Set.Iic m₀_v) :=
            (iicJoinIrredEquiv m₀_v).symm ⟨(uniquePairing hUP_v).symm m, hm⟩
          have heq : (⟨⟨m₀_v ⊓ (m : Set.Iic v), Set.mem_Iic.mpr inf_le_left⟩,
              hβ_irred m hm⟩ : MeetIrred (Set.Iic m₀_v)) =
              uniquePairing hCD_D.isUniquelyPairedLattice jD :=
            Subtype.ext (Subtype.ext (Subtype.ext (hβ_eq m hm)))
          rw [heq, Equiv.symm_apply_apply]
          exact coe_iicJoinIrredEquiv_symm m₀_v ⟨(uniquePairing hUP_v).symm m, hm⟩
        have hβ_bij : Function.Bijective
            (fun m : {m : MeetIrred (Set.Iic v) //
                ((uniquePairing hUP_v).symm m : Set.Iic v) ≤ m₀_v} ↦
              (⟨⟨m₀_v ⊓ (m.1 : Set.Iic v), Set.mem_Iic.mpr inf_le_left⟩,
                hβ_irred m.1 m.2⟩ : MeetIrred (Set.Iic m₀_v))) := by
          refine ⟨?_, ?_⟩
          · intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h_eq
            dsimp only at h_eq
            have hp₁ := hβ_pair m₁ hm₁
            have hp₂ := hβ_pair m₂ hm₂
            have hsymm_eq : (uniquePairing hUP_v).symm m₁ = (uniquePairing hUP_v).symm m₂ := by
              apply Subtype.ext
              rw [← hp₁, ← hp₂, h_eq]
            exact Subtype.ext ((uniquePairing hUP_v).symm.injective hsymm_eq)
          · intro m'
            let jD := (uniquePairing hCD_D.isUniquelyPairedLattice).symm m'
            let j_v : JoinIrred (Set.Iic v) := (iicJoinIrredEquiv m₀_v jD).1
            let m : MeetIrred (Set.Iic v) := uniquePairing hUP_v j_v
            have hm : ((uniquePairing hUP_v).symm m : Set.Iic v) ≤ m₀_v := by
              rw [Equiv.symm_apply_apply]
              exact (iicJoinIrredEquiv m₀_v jD).2
            refine ⟨⟨m, hm⟩, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
            dsimp only
            rw [hβ_eq m hm]
            have hjD_eq :
                (iicJoinIrredEquiv m₀_v).symm ⟨(uniquePairing hUP_v).symm m, hm⟩ = jD := by
              apply (iicJoinIrredEquiv m₀_v).injective
              rw [Equiv.apply_symm_apply]
              apply Subtype.ext
              exact Equiv.symm_apply_apply (uniquePairing hUP_v) j_v
            change ((((uniquePairing hCD_D.isUniquelyPairedLattice
                ((iicJoinIrredEquiv m₀_v).symm ⟨(uniquePairing hUP_v).symm m, hm⟩) :
                MeetIrred (Set.Iic m₀_v)) : Set.Iic m₀_v) : Set.Iic v) : M) = _
            rw [hjD_eq]
            have happ : uniquePairing hCD_D.isUniquelyPairedLattice jD = m' :=
              (uniquePairing hCD_D.isUniquelyPairedLattice).apply_symm_apply m'
            rw [happ]
        exact IsDismantlingPair.isCompatiblyDismantlable
          ⟨hp_v, hCD_U, hCD_D, hα_irred, hα_bij, hα_pair, hβ_irred, hβ_bij, hβ_pair⟩

private lemma mem_downLabels_iic_aux {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (v : L) (y : Set.Iic v) (j : JoinIrred (Set.Iic v)) :
    j ∈ downLabels (hSD.isCompatiblyDismantlable_iic v).isOverlappingLattice y ↔
      (iicJoinIrredEquiv v j).1 ∈ downLabels hSD.isOverlappingLattice y.1 := by
  have hUP_eq : (hSD.isCompatiblyDismantlable_iic v).isUniquelyPairedLattice =
      hSD.isUniquelyPairedLattice_iic v := Subsingleton.elim _ _
  rw [mem_downLabels_iff, mem_downLabels_iff]
  refine ⟨fun ⟨x, hcov, hxm, hjy⟩ ↦ ⟨x.1, iic_covBy_iff.mp hcov, ?_, ?_⟩,
    fun ⟨x, hcov, hxm, hjy⟩ ↦ ?_⟩
  · have hxmL : (x : L) ≤ (((uniquePairing _ j : MeetIrred (Set.Iic v)) : Set.Iic v) : L) := hxm
    rw [hUP_eq, hSD.uniquePairing_iic_apply v j] at hxmL
    exact hxmL.trans inf_le_left
  · rw [coe_iicJoinIrredEquiv]; exact hjy
  · have hxv : x ≤ v := hcov.le.trans y.2
    refine ⟨⟨x, hxv⟩, iic_covBy_iff.mpr hcov, ?_, ?_⟩
    · rw [← Subtype.coe_le_coe, hUP_eq, hSD.uniquePairing_iic_apply v j]; exact le_inf hxm hxv
    · change ((j : Set.Iic v) : L) ≤ y.1; rwa [← coe_iicJoinIrredEquiv]

private lemma mem_upLabels_iic_aux {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (v : L) (y : Set.Iic v) (j : JoinIrred (Set.Iic v)) :
    j ∈ upLabels (hSD.isCompatiblyDismantlable_iic v).isOverlappingLattice y ↔
      (iicJoinIrredEquiv v j).1 ∈ upLabels hSD.isOverlappingLattice y.1 := by
  have hUP_eq : (hSD.isCompatiblyDismantlable_iic v).isUniquelyPairedLattice =
      hSD.isUniquelyPairedLattice_iic v := Subsingleton.elim _ _
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [mem_upLabels_iff] at hj ⊢
    obtain ⟨z, hcov, hym, hjz⟩ := hj
    refine ⟨z.1, iic_covBy_iff.mp hcov, ?_, ?_⟩
    · have hymL : (y : L) ≤ (((uniquePairing _ j : MeetIrred (Set.Iic v)) : Set.Iic v) : L) := hym
      rw [hUP_eq, hSD.uniquePairing_iic_apply v j] at hymL
      exact hymL.trans inf_le_left
    · rw [coe_iicJoinIrredEquiv]; exact hjz
  · rw [mem_upLabels_iff] at hj
    obtain ⟨z, hcov, hym, hjz⟩ := hj
    have hlbl := (coverLabel_eq_iff hSD.isOverlappingLattice hcov
      (iicJoinIrredEquiv v j).1).mpr ⟨hym, hjz⟩
    have hz_eq : z = y.1 ⊔ ((iicJoinIrredEquiv v j).1 : L) :=
      (sup_coverLabel_eq hSD.isOverlappingLattice hcov).symm.trans
        (congrArg (y.1 ⊔ ·) (congrArg Subtype.val hlbl))
    have hzv : z ≤ v := hz_eq ▸ sup_le y.2 (iicJoinIrredEquiv v j).2
    rw [mem_upLabels_iff]
    refine ⟨⟨z, Set.mem_Iic.mpr hzv⟩, iic_covBy_iff.mpr hcov, ?_, ?_⟩
    · rw [← Subtype.coe_le_coe, hUP_eq, hSD.uniquePairing_iic_apply v j]; exact le_inf hym y.2
    · change ((j : Set.Iic v) : L) ≤ z; rw [← coe_iicJoinIrredEquiv, hz_eq]; exact le_sup_right

/-- Theorem 7.8 (`thm:intervals`, lower intervals): for any semidistrim lattice `L` and $v \in L$,
the lower interval $L_v = [\bot, v]$ is semidistrim. -/
theorem IsSemidistrimLattice.iic {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (v : L) :
    IsSemidistrimLattice (Set.Iic v) := by
  let hCD_v := hSD.isCompatiblyDismantlable_iic v
  have hUP_eq : hCD_v.isUniquelyPairedLattice = hSD.isUniquelyPairedLattice_iic v :=
    Subsingleton.elim _ _
  have hadj_map : ∀ j₁ j₂ : JoinIrred (Set.Iic v),
      (galoisSimpleGraph hCD_v.isUniquelyPairedLattice).Adj j₁ j₂ →
      (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj
        (iicJoinIrredEquiv v j₁).1 (iicJoinIrredEquiv v j₂).1 := fun j₁ j₂ hadj ↦ by
    rw [galoisSimpleGraph_adj, ← hSD.galoisGraph_iic_adj_iff v j₁ j₂,
      ← hSD.galoisGraph_iic_adj_iff v j₂ j₁, ← galoisSimpleGraph_adj]
    exact hUP_eq ▸ hadj
  rw [isSemidistrimLattice_def]
  refine ⟨hCD_v, fun y ↦ ⟨fun j₁ hj₁ j₂ hj₂ hne hadj ↦
    hSD.downLabels_isIndepSet y.1 ((mem_downLabels_iic_aux hSD v y j₁).mp hj₁)
      ((mem_downLabels_iic_aux hSD v y j₂).mp hj₂)
      (fun heq ↦ hne ((iicJoinIrredEquiv v).injective (Subtype.ext heq))) (hadj_map j₁ j₂ hadj),
    fun j₁ hj₁ j₂ hj₂ hne hadj ↦
    hSD.upLabels_isIndepSet y.1 ((mem_upLabels_iic_aux hSD v y j₁).mp hj₁)
      ((mem_upLabels_iic_aux hSD v y j₂).mp hj₂)
      (fun heq ↦ hne ((iicJoinIrredEquiv v).injective (Subtype.ext heq))) (hadj_map j₁ j₂ hadj)⟩⟩

/-- Exact characterization of downward labels in $L_v = [\bot, v]$. -/
theorem IsSemidistrimLattice.mem_downLabels_iic_iff {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (v : L) (y : Set.Iic v)
    (j : JoinIrred (Set.Iic v)) :
    j ∈ downLabels (hSD.iic v).isOverlappingLattice y ↔
      (iicJoinIrredEquiv v j).1 ∈ downLabels hSD.isOverlappingLattice y.1 := by
  have heq : (hSD.iic v).isOverlappingLattice =
      (hSD.isCompatiblyDismantlable_iic v).isOverlappingLattice :=
    Subsingleton.elim _ _
  exact heq ▸ mem_downLabels_iic_aux hSD v y j

/-- Exact characterization of upward labels in $L_v = [\bot, v]$. -/
theorem IsSemidistrimLattice.mem_upLabels_iic_iff {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (v : L) (y : Set.Iic v)
    (j : JoinIrred (Set.Iic v)) :
    j ∈ upLabels (hSD.iic v).isOverlappingLattice y ↔
      (iicJoinIrredEquiv v j).1 ∈ upLabels hSD.isOverlappingLattice y.1 := by
  have heq : (hSD.iic v).isOverlappingLattice =
      (hSD.isCompatiblyDismantlable_iic v).isOverlappingLattice :=
    Subsingleton.elim _ _
  exact heq ▸ mem_upLabels_iic_aux hSD v y j

/-- Theorem 7.8 (`thm:intervals`, upper intervals): for any semidistrim lattice `L` and $u \in L$,
the upper interval $[u, \top]$ is semidistrim. -/
theorem IsSemidistrimLattice.ici {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u : L) :
    IsSemidistrimLattice (Set.Ici u) := by
  let hSDd := isSemidistrimLattice_orderDual hSD
  let hSD_iic := hSDd.iic (OrderDual.toDual u)
  let hSD_ici_dual := isSemidistrimLattice_of_orderIso (iciDualOrderIsoIic u).symm hSD_iic
  exact isSemidistrimLattice_orderDual hSD_ici_dual

/-- Theorem 7.8 (`thm:intervals`, closed intervals): every closed interval $[u, v]$ ($u \le v$) in
a semidistrim lattice `L` is semidistrim. -/
theorem IsSemidistrimLattice.icc {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u v : L) [Fact (u ≤ v)] :
    IsSemidistrimLattice (Set.Icc u v) :=
  isSemidistrimLattice_of_orderIso (iccOrderIsoIicIci u v)
    ((hSD.ici u).iic ⟨v, Set.mem_Ici.mpr (Fact.out : u ≤ v)⟩)

end IntervalClosure

/-! ### 3. Interval Pairing Compatibility and Galois Subgraphs (Corollaries 7.9 and 7.10) -/

section IntervalCompatibility

/-- Dual of Lemma 7.5 on upper intervals $[u, \top]$: for every $m \in \mathcal{M}_{[u, \top]}$,
$\kappa_{[u, \top]}^{-1}(m) = u \vee \kappa_L^{-1}(m)$. -/
theorem IsSemidistrimLattice.uniquePairing_ici_symm_apply {L : Type u} [Lattice L]
    [BoundedOrder L] [Finite L] (hSD : IsSemidistrimLattice L) (u : L)
    (m : MeetIrred (Set.Ici u)) :
    ((((uniquePairing (hSD.ici u).isUniquelyPairedLattice).symm m :
      JoinIrred (Set.Ici u)) : Set.Ici u) : L) =
      u ⊔ (((uniquePairing hSD.isUniquelyPairedLattice).symm
        (iciMeetIrredEquiv u m).1 : JoinIrred L) : L) := by
  let hSDd := isSemidistrimLattice_orderDual hSD
  let e := iciDualOrderIsoIic u
  let jd_u : JoinIrred (Set.Ici u)ᵒᵈ := (joinIrredDualEquiv (Set.Ici u)).symm m
  let jd_iic : JoinIrred (Set.Iic (OrderDual.toDual u)) := joinIrredOrderIsoEquiv e jd_u
  have hUP_ici_dual : isUniquelyPairedLattice_orderDual_iff.mpr
      (hSD.ici u).isUniquelyPairedLattice =
      isUniquelyPairedLattice_of_orderIso e.symm
        (hSDd.isUniquelyPairedLattice_iic (OrderDual.toDual u)) :=
    Subsingleton.elim _ _
  have hUP_L_dual : hSDd.isUniquelyPairedLattice =
      isUniquelyPairedLattice_orderDual_iff.mpr hSD.isUniquelyPairedLattice :=
    Subsingleton.elim _ _
  have h1 : (((uniquePairing (isUniquelyPairedLattice_orderDual_iff.mpr
      (hSD.ici u).isUniquelyPairedLattice) jd_u : MeetIrred (Set.Ici u)ᵒᵈ) :
      (Set.Ici u)ᵒᵈ)) =
      OrderDual.toDual (((uniquePairing (hSD.ici u).isUniquelyPairedLattice).symm m :
        JoinIrred (Set.Ici u)) : Set.Ici u) := by
    rw [uniquePairing_orderDual (hSD.ici u).isUniquelyPairedLattice, coe_dualPairingEquiv]
    simp only [jd_u, Equiv.apply_symm_apply]
  have hjd_eq : joinIrredOrderIsoEquiv e.symm jd_iic = jd_u := by
    apply Subtype.ext
    rw [coe_joinIrredOrderIsoEquiv, coe_joinIrredOrderIsoEquiv]
    exact e.symm_apply_apply jd_u.1
  have h2 : (((uniquePairing (isUniquelyPairedLattice_of_orderIso e.symm
      (hSDd.isUniquelyPairedLattice_iic (OrderDual.toDual u))) jd_u :
      MeetIrred (Set.Ici u)ᵒᵈ) : (Set.Ici u)ᵒᵈ)) =
      e.symm ((uniquePairing (hSDd.isUniquelyPairedLattice_iic (OrderDual.toDual u)) jd_iic :
        MeetIrred (Set.Iic (OrderDual.toDual u))) : Set.Iic (OrderDual.toDual u)) := by
    rw [← hjd_eq]
    exact uniquePairing_orderIso_apply e.symm
      (hSDd.isUniquelyPairedLattice_iic (OrderDual.toDual u)) jd_iic
  have h_eq0 : ((uniquePairing (isUniquelyPairedLattice_orderDual_iff.mpr
      (hSD.ici u).isUniquelyPairedLattice) jd_u : MeetIrred (Set.Ici u)ᵒᵈ) : (Set.Ici u)ᵒᵈ) =
      ((uniquePairing (isUniquelyPairedLattice_of_orderIso e.symm
        (hSDd.isUniquelyPairedLattice_iic (OrderDual.toDual u))) jd_u :
        MeetIrred (Set.Ici u)ᵒᵈ) : (Set.Ici u)ᵒᵈ) :=
    congrArg (fun h ↦ ((uniquePairing h jd_u : MeetIrred (Set.Ici u)ᵒᵈ) : (Set.Ici u)ᵒᵈ))
      hUP_ici_dual
  have h_eq1 := h1.symm.trans (h_eq0.trans h2)
  have h12 : ((((uniquePairing (hSD.ici u).isUniquelyPairedLattice).symm m :
      JoinIrred (Set.Ici u)) : Set.Ici u) : L) =
      OrderDual.ofDual (((uniquePairing (hSDd.isUniquelyPairedLattice_iic (OrderDual.toDual u))
        jd_iic : MeetIrred (Set.Iic (OrderDual.toDual u))) :
        Set.Iic (OrderDual.toDual u)) : Lᵒᵈ) := by
    have h_of := congrArg (fun x : Set.Ici u ↦ (x : L)) (congrArg OrderDual.ofDual h_eq1)
    exact h_of.trans (coe_iciDualOrderIsoIic_symm u _)
  rw [hSDd.uniquePairing_iic_apply (OrderDual.toDual u) jd_iic, hUP_L_dual] at h12
  have hjd_L : (iicJoinIrredEquiv (OrderDual.toDual u) jd_iic).1 =
      (joinIrredDualEquiv L).symm (iciMeetIrredEquiv u m).1 := by
    apply Subtype.ext
    rw [coe_iicJoinIrredEquiv, coe_joinIrredOrderIsoEquiv, coe_iciDualOrderIsoIic,
      coe_joinIrredDualEquiv_symm, OrderDual.ofDual_toDual, ← coe_iciMeetIrredEquiv u m,
      ← coe_joinIrredDualEquiv_symm]
  rw [hjd_L, uniquePairing_orderDual hSD.isUniquelyPairedLattice, coe_dualPairingEquiv,
    Equiv.apply_symm_apply] at h12
  exact h12.trans (sup_comm _ _)

/-- Canonical bijection $\alpha_u : M_L(u) \simeq \mathcal{J}_{[u, \top]}$ given by
$j \mapsto u \vee j$ in a semidistrim lattice. -/
noncomputable def alphaIciEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u : L) :
    {j : JoinIrred L // j ∈ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u} ≃
      JoinIrred (Set.Ici u) :=
  let e₀ : {j : JoinIrred L // j ∈ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u} ≃
      {m : MeetIrred L // u ≤ (m : L)} :=
    { toFun := fun j ↦
        ⟨uniquePairing hSD.isUniquelyPairedLattice j.1, mem_upperPairedJoinIrreds_iff.mp j.2⟩
      invFun := fun m ↦
        ⟨(uniquePairing hSD.isUniquelyPairedLattice).symm m.1,
          mem_upperPairedJoinIrreds_iff.mpr (by rw [Equiv.apply_symm_apply]; exact m.2)⟩
      left_inv := fun j ↦
        Subtype.ext ((uniquePairing hSD.isUniquelyPairedLattice).symm_apply_apply j.1)
      right_inv := fun m ↦
        Subtype.ext ((uniquePairing hSD.isUniquelyPairedLattice).apply_symm_apply m.1) }
  e₀.trans ((iciMeetIrredEquiv u).symm.trans
    (uniquePairing (hSD.ici u).isUniquelyPairedLattice).symm)

@[simp]
theorem coe_alphaIciEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u : L)
    (j : {j : JoinIrred L // j ∈ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u}) :
    (((alphaIciEquiv hSD u j : JoinIrred (Set.Ici u)) : Set.Ici u) : L) = u ⊔ (j.1 : L) := by
  dsimp only [alphaIciEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [hSD.uniquePairing_ici_symm_apply]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

@[simp]
theorem uniquePairing_ici_alphaIciEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u : L)
    (j : {j : JoinIrred L // j ∈ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u}) :
    (((uniquePairing (hSD.ici u).isUniquelyPairedLattice
      (alphaIciEquiv hSD u j) : MeetIrred (Set.Ici u)) : Set.Ici u) : L) =
      (uniquePairing hSD.isUniquelyPairedLattice j.1 : L) := by
  dsimp only [alphaIciEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]
  exact coe_iciMeetIrredEquiv_symm u
    ⟨uniquePairing hSD.isUniquelyPairedLattice j.1, mem_upperPairedJoinIrreds_iff.mp j.2⟩

/-- Corollary 7.9 (`cor:intervals_compatible`, $\alpha_{u,v}$ bijection): for any closed interval
$[u, v]$ ($u \le v$) in a semidistrim lattice `L`, the map $j \mapsto u \vee j$ defines a bijection
$J_L(v) \cap M_L(u) \simeq \mathcal{J}_{[u, v]}$. -/
noncomputable def alphaIccEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u v : L) [Fact (u ≤ v)] :
    {j : JoinIrred L //
      j ∈ lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u} ≃
      JoinIrred (Set.Icc u v) :=
  let huv : u ≤ v := Fact.out
  let v_u : Set.Ici u := ⟨v, Set.mem_Ici.mpr huv⟩
  let e₁ : {j : JoinIrred L //
      j ∈ lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u} ≃
      {ju : JoinIrred (Set.Ici u) // (ju : Set.Ici u) ≤ v_u} :=
    { toFun := fun j ↦
        ⟨alphaIciEquiv hSD u ⟨j.1, j.2.2⟩, by
          rw [← Subtype.coe_le_coe, coe_alphaIciEquiv]
          exact sup_le huv (mem_lowerJoinIrreds_iff.mp j.2.1)⟩
      invFun := fun ju ↦
        let j := (alphaIciEquiv hSD u).symm ju.1
        ⟨j.1, ⟨mem_lowerJoinIrreds_iff.mpr (by
          have h1 : u ⊔ (j.1 : L) ≤ v := by
            rw [← coe_alphaIciEquiv hSD u j, (alphaIciEquiv hSD u).apply_symm_apply]
            exact ju.2
          exact le_sup_right.trans h1), j.2⟩⟩
      left_inv := fun j ↦ by
        dsimp only
        apply Subtype.ext
        exact congrArg (fun z :
          {j : JoinIrred L // j ∈ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u} ↦ z.1)
          ((alphaIciEquiv hSD u).symm_apply_apply ⟨j.1, j.2.2⟩)
      right_inv := fun ju ↦ by
        apply Subtype.ext
        exact (alphaIciEquiv hSD u).apply_symm_apply ju.1 }
  e₁.trans ((iicJoinIrredEquiv v_u).symm.trans
    (joinIrredOrderIsoEquiv (iccOrderIsoIicIci u v)))

@[simp]
theorem coe_alphaIccEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u v : L) [Fact (u ≤ v)]
    (j : {j : JoinIrred L //
      j ∈ lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u}) :
    (((alphaIccEquiv hSD u v j : JoinIrred (Set.Icc u v)) : Set.Icc u v) : L) =
      u ⊔ (j.1 : L) := by
  let huv : u ≤ v := Fact.out
  let v_u : Set.Ici u := ⟨v, Set.mem_Ici.mpr huv⟩
  let ju : {ju : JoinIrred (Set.Ici u) // (ju : Set.Ici u) ≤ v_u} :=
    ⟨alphaIciEquiv hSD u ⟨j.1, j.2.2⟩, by
      rw [← Subtype.coe_le_coe, coe_alphaIciEquiv]
      exact sup_le huv (mem_lowerJoinIrreds_iff.mp j.2.1)⟩
  let j_iic : JoinIrred (Set.Iic v_u) := (iicJoinIrredEquiv v_u).symm ju
  have hdef : alphaIccEquiv hSD u v j =
      joinIrredOrderIsoEquiv (iccOrderIsoIicIci u v) j_iic := rfl
  rw [hdef]
  have hc1 : (((joinIrredOrderIsoEquiv (iccOrderIsoIicIci u v) j_iic :
      JoinIrred (Set.Icc u v)) : Set.Icc u v) : L) =
      ((iccOrderIsoIicIci u v (j_iic : Set.Iic v_u) : Set.Icc u v) : L) :=
    congrArg (fun x : Set.Icc u v ↦ (x : L))
      (coe_joinIrredOrderIsoEquiv (iccOrderIsoIicIci u v) j_iic)
  rw [hc1]
  have hc2 : ((iccOrderIsoIicIci u v (j_iic : Set.Iic v_u) : Set.Icc u v) : L) =
      (((alphaIciEquiv hSD u ⟨j.1, j.2.2⟩ : JoinIrred (Set.Ici u)) : Set.Ici u) : L) :=
    congrArg (fun x : Set.Ici u ↦ (x : L)) (coe_iicJoinIrredEquiv_symm v_u ju)
  rw [hc2, coe_alphaIciEquiv]

/-- Corollary 7.9 (`cor:intervals_compatible`, $\beta_{u,v}$ bijection): for any closed interval
$[u, v]$ ($u \le v$) in a semidistrim lattice `L`, the map $m \mapsto v \wedge m$ defines a
bijection $\kappa_L(J_L(v) \cap M_L(u)) \simeq \mathcal{M}_{[u, v]}$. -/
noncomputable def betaIccEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u v : L) [Fact (u ≤ v)] :
    {m : MeetIrred L //
      m ∈ (uniquePairing hSD.isUniquelyPairedLattice) ''
        (lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u)} ≃
      MeetIrred (Set.Icc u v) :=
  let e₀ : {m : MeetIrred L //
      m ∈ (uniquePairing hSD.isUniquelyPairedLattice) ''
        (lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u)} ≃
      {j : JoinIrred L //
        j ∈ lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u} :=
    { toFun := fun m ↦
        ⟨(uniquePairing hSD.isUniquelyPairedLattice).symm m.1, by
          obtain ⟨j, hj, hjm⟩ := m.2
          have hjeq : (uniquePairing hSD.isUniquelyPairedLattice).symm m.1 = j :=
            (uniquePairing hSD.isUniquelyPairedLattice).symm_apply_eq.mpr hjm.symm
          exact hjeq ▸ hj⟩
      invFun := fun j ↦ ⟨uniquePairing hSD.isUniquelyPairedLattice j.1, ⟨j.1, j.2, rfl⟩⟩
      left_inv := fun m ↦
        Subtype.ext ((uniquePairing hSD.isUniquelyPairedLattice).apply_symm_apply m.1)
      right_inv := fun j ↦
        Subtype.ext ((uniquePairing hSD.isUniquelyPairedLattice).symm_apply_apply j.1) }
  e₀.trans ((alphaIccEquiv hSD u v).trans (uniquePairing (hSD.icc u v).isUniquelyPairedLattice))

/-- Corollary 7.9 (`cor:intervals_compatible`, pairing compatibility): for every
$j \in J_L(v) \cap M_L(u)$, $\kappa_{[u, v]}(\alpha_{u, v}(j)) = \beta_{u, v}(\kappa_L(j)) =
v \wedge \kappa_L(j)$. -/
theorem uniquePairing_icc_alphaIccEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u v : L) [Fact (u ≤ v)]
    (j : {j : JoinIrred L //
      j ∈ lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u}) :
    uniquePairing (hSD.icc u v).isUniquelyPairedLattice (alphaIccEquiv hSD u v j) =
      betaIccEquiv hSD u v ⟨uniquePairing hSD.isUniquelyPairedLattice j.1, ⟨j.1, j.2, rfl⟩⟩ ∧
    (((betaIccEquiv hSD u v
      ⟨uniquePairing hSD.isUniquelyPairedLattice j.1, ⟨j.1, j.2, rfl⟩⟩ :
      MeetIrred (Set.Icc u v)) : Set.Icc u v) : L) =
      v ⊓ (uniquePairing hSD.isUniquelyPairedLattice j.1 : L) := by
  have h1 : uniquePairing (hSD.icc u v).isUniquelyPairedLattice (alphaIccEquiv hSD u v j) =
      betaIccEquiv hSD u v ⟨uniquePairing hSD.isUniquelyPairedLattice j.1, ⟨j.1, j.2, rfl⟩⟩ := by
    dsimp only [betaIccEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    congr 2
    apply Subtype.ext
    exact ((uniquePairing hSD.isUniquelyPairedLattice).symm_apply_apply j.1).symm
  refine ⟨h1, ?_⟩
  rw [← h1]
  let v_u : Set.Ici u := ⟨v, Set.mem_Ici.mpr (Fact.out : u ≤ v)⟩
  have hUP_eq : (hSD.icc u v).isUniquelyPairedLattice =
      isUniquelyPairedLattice_of_orderIso (iccOrderIsoIicIci u v)
        ((hSD.ici u).isUniquelyPairedLattice_iic v_u) :=
    Subsingleton.elim _ _
  let j_iic : JoinIrred (Set.Iic v_u) :=
    (iicJoinIrredEquiv v_u).symm
      ⟨alphaIciEquiv hSD u ⟨j.1, j.2.2⟩, by
        rw [← Subtype.coe_le_coe, coe_alphaIciEquiv]
        exact sup_le (Fact.out : u ≤ v) (mem_lowerJoinIrreds_iff.mp j.2.1)⟩
  have hα_def : alphaIccEquiv hSD u v j =
      joinIrredOrderIsoEquiv (iccOrderIsoIicIci u v) j_iic := rfl
  rw [hUP_eq, hα_def, uniquePairing_orderIso_apply (iccOrderIsoIicIci u v)
    ((hSD.ici u).isUniquelyPairedLattice_iic v_u) j_iic]
  have h2 := (hSD.ici u).uniquePairing_iic_apply v_u j_iic
  have h2L : (((uniquePairing ((hSD.ici u).isUniquelyPairedLattice_iic v_u) j_iic :
      MeetIrred (Set.Iic v_u)) : Set.Iic v_u) : L) =
      (((uniquePairing (hSD.ici u).isUniquelyPairedLattice
        (iicJoinIrredEquiv v_u j_iic).1 :
        MeetIrred (Set.Ici u)) : Set.Ici u) : L) ⊓ v :=
    congrArg (fun x : Set.Ici u ↦ (x : L)) h2
  change (((uniquePairing ((hSD.ici u).isUniquelyPairedLattice_iic v_u) j_iic :
      MeetIrred (Set.Iic v_u)) : Set.Iic v_u) : L) = _
  rw [h2L]
  have hj_u : (iicJoinIrredEquiv v_u j_iic).1 =
      alphaIciEquiv hSD u ⟨j.1, j.2.2⟩ := by simp [j_iic]
  rw [hj_u, uniquePairing_ici_alphaIciEquiv, inf_comm]

@[simp]
theorem coe_betaIccEquiv {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u v : L) [Fact (u ≤ v)]
    (m : {m : MeetIrred L //
      m ∈ (uniquePairing hSD.isUniquelyPairedLattice) ''
        (lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u)}) :
    (((betaIccEquiv hSD u v m : MeetIrred (Set.Icc u v)) : Set.Icc u v) : L) =
      v ⊓ (m.1 : L) := by
  obtain ⟨j, hj, hjm⟩ := m.2
  have hm_eq : m = ⟨uniquePairing hSD.isUniquelyPairedLattice j, ⟨j, hj, rfl⟩⟩ :=
    Subtype.ext hjm.symm
  rw [hm_eq, (uniquePairing_icc_alphaIccEquiv hSD u v ⟨j, hj⟩).2]

/-- Remark following Corollary 7.9 (`main.tex` line 1072): every prime pair in a semidistrim
lattice is a dismantling pair. -/
theorem IsSemidistrimLattice.isDismantlingPair_of_isPrimePair {L : Type u} [Lattice L]
    [BoundedOrder L] [Finite L] (hSD : IsSemidistrimLattice L) {j₀ m₀ : L}
    (hp : Order.IsPrimePair j₀ m₀) :
    IsDismantlingPair hSD.isUniquelyPairedLattice j₀ m₀ := by
  let hCD_U := (hSD.ici j₀).isCompatiblyDismantlable
  let hCD_D := (hSD.iic m₀).isCompatiblyDismantlable
  have hUP_U : hCD_U.isUniquelyPairedLattice = (hSD.ici j₀).isUniquelyPairedLattice :=
    Subsingleton.elim _ _
  have hUP_D : hCD_D.isUniquelyPairedLattice = hSD.isUniquelyPairedLattice_iic m₀ :=
    Subsingleton.elim _ _
  have hα_irred : ∀ j : JoinIrred L, j₀ ≤ (uniquePairing hSD.isUniquelyPairedLattice j : L) →
      SupIrred (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) := by
    intro j hj
    let ju := alphaIciEquiv hSD j₀ ⟨j, mem_upperPairedJoinIrreds_iff.mpr hj⟩
    have heq : (⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici j₀) = ju.1 :=
      Subtype.ext (coe_alphaIciEquiv hSD j₀ ⟨j, mem_upperPairedJoinIrreds_iff.mpr hj⟩).symm
    exact heq ▸ ju.2
  have hα_bij : Function.Bijective
      (fun j : {j : JoinIrred L // j₀ ≤ (uniquePairing hSD.isUniquelyPairedLattice j : L)} ↦
        (⟨⟨j₀ ⊔ (j.1 : L), Set.mem_Ici.mpr le_sup_left⟩,
          hα_irred j.1 j.2⟩ : JoinIrred (Set.Ici j₀))) := by
    have heq_fn : (fun j : {j : JoinIrred L //
          j₀ ≤ (uniquePairing hSD.isUniquelyPairedLattice j : L)} ↦
        (⟨⟨j₀ ⊔ (j.1 : L), Set.mem_Ici.mpr le_sup_left⟩,
          hα_irred j.1 j.2⟩ : JoinIrred (Set.Ici j₀))) =
        fun j ↦ alphaIciEquiv hSD j₀ ⟨j.1, mem_upperPairedJoinIrreds_iff.mpr j.2⟩ := by
      funext j
      apply Subtype.ext; apply Subtype.ext
      exact (coe_alphaIciEquiv hSD j₀ ⟨j.1, mem_upperPairedJoinIrreds_iff.mpr j.2⟩).symm
    rw [heq_fn]
    refine ⟨fun j₁ j₂ h ↦ Subtype.ext ?_, fun ju ↦ ?_⟩
    · exact congrArg (fun z :
        {j : JoinIrred L // j ∈ upperPairedJoinIrreds hSD.isUniquelyPairedLattice j₀} ↦ z.1)
        ((alphaIciEquiv hSD j₀).injective h)
    · obtain ⟨⟨j, hj⟩, rfl⟩ := (alphaIciEquiv hSD j₀).surjective ju
      exact ⟨⟨j, mem_upperPairedJoinIrreds_iff.mp hj⟩, rfl⟩
  have hα_pair : ∀ (j : JoinIrred L) (hj : j₀ ≤ (uniquePairing hSD.isUniquelyPairedLattice j : L)),
      (((uniquePairing hCD_U.isUniquelyPairedLattice
        ⟨⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩ :
        MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : L) =
        (uniquePairing hSD.isUniquelyPairedLattice j : L) := by
    intro j hj
    rw [hUP_U]
    have h_eq : (⟨⟨j₀ ⊔ (j : L), Set.mem_Ici.mpr le_sup_left⟩, hα_irred j hj⟩ :
        JoinIrred (Set.Ici j₀)) =
        alphaIciEquiv hSD j₀ ⟨j, mem_upperPairedJoinIrreds_iff.mpr hj⟩ := by
      apply Subtype.ext; apply Subtype.ext
      exact (coe_alphaIciEquiv hSD j₀ ⟨j, mem_upperPairedJoinIrreds_iff.mpr hj⟩).symm
    rw [h_eq, uniquePairing_ici_alphaIciEquiv]
  have hβ_irred : ∀ m : MeetIrred L,
      ((uniquePairing hSD.isUniquelyPairedLattice).symm m : L) ≤ m₀ →
      InfIrred (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) := by
    intro m hm
    let jD : JoinIrred (Set.Iic m₀) :=
      (iicJoinIrredEquiv m₀).symm ⟨(uniquePairing hSD.isUniquelyPairedLattice).symm m, hm⟩
    have hm_eq : (⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic m₀) =
        (iicLatticePairing hSD m₀ jD).1 := by
      apply Subtype.ext
      change m₀ ⊓ (m : L) = (((iicLatticePairing hSD m₀ jD : MeetIrred (Set.Iic m₀)) :
        Set.Iic m₀) : L)
      rw [coe_iicLatticePairing]
      have hj_eq : (iicJoinIrredEquiv m₀ jD).1 =
          (uniquePairing hSD.isUniquelyPairedLattice).symm m := by simp [jD]
      rw [hj_eq, Equiv.apply_symm_apply, inf_comm]
    exact hm_eq ▸ (iicLatticePairing hSD m₀ jD).2
  have hβ_pair : ∀ (m : MeetIrred L)
      (hm : ((uniquePairing hSD.isUniquelyPairedLattice).symm m : L) ≤ m₀),
      ((((uniquePairing hCD_D.isUniquelyPairedLattice).symm
        ⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩ :
        JoinIrred (Set.Iic m₀)) : Set.Iic m₀) : L) =
        ((uniquePairing hSD.isUniquelyPairedLattice).symm m : L) := by
    intro m hm
    rw [hUP_D]
    let jD : JoinIrred (Set.Iic m₀) :=
      (iicJoinIrredEquiv m₀).symm ⟨(uniquePairing hSD.isUniquelyPairedLattice).symm m, hm⟩
    have hm_eq : (⟨⟨m₀ ⊓ (m : L), Set.mem_Iic.mpr inf_le_left⟩, hβ_irred m hm⟩ :
        MeetIrred (Set.Iic m₀)) =
        uniquePairing (hSD.isUniquelyPairedLattice_iic m₀) jD := by
      apply Subtype.ext; apply Subtype.ext
      change m₀ ⊓ (m : L) = (((uniquePairing (hSD.isUniquelyPairedLattice_iic m₀) jD :
        MeetIrred (Set.Iic m₀)) : Set.Iic m₀) : L)
      rw [hSD.uniquePairing_iic_apply]
      have hj_eq : (iicJoinIrredEquiv m₀ jD).1 =
          (uniquePairing hSD.isUniquelyPairedLattice).symm m := by simp [jD]
      rw [hj_eq, Equiv.apply_symm_apply, inf_comm]
    rw [hm_eq, Equiv.symm_apply_apply]
    exact coe_iicJoinIrredEquiv_symm m₀ ⟨(uniquePairing hSD.isUniquelyPairedLattice).symm m, hm⟩
  have hβ_bij : Function.Bijective
      (fun m : {m : MeetIrred L //
          ((uniquePairing hSD.isUniquelyPairedLattice).symm m : L) ≤ m₀} ↦
        (⟨⟨m₀ ⊓ (m.1 : L), Set.mem_Iic.mpr inf_le_left⟩,
          hβ_irred m.1 m.2⟩ : MeetIrred (Set.Iic m₀))) := by
    refine ⟨?_, ?_⟩
    · intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h_eq
      dsimp only at h_eq
      have hp₁ := hβ_pair m₁ hm₁
      have hp₂ := hβ_pair m₂ hm₂
      have hsymm : (uniquePairing hSD.isUniquelyPairedLattice).symm m₁ =
          (uniquePairing hSD.isUniquelyPairedLattice).symm m₂ := by
        apply Subtype.ext
        rw [← hp₁, ← hp₂, h_eq]
      exact Subtype.ext ((uniquePairing hSD.isUniquelyPairedLattice).symm.injective hsymm)
    · intro m'
      let jD := (uniquePairing hCD_D.isUniquelyPairedLattice).symm m'
      let m := uniquePairing hSD.isUniquelyPairedLattice (iicJoinIrredEquiv m₀ jD).1
      have hm : ((uniquePairing hSD.isUniquelyPairedLattice).symm m : L) ≤ m₀ := by
        rw [Equiv.symm_apply_apply]
        exact (iicJoinIrredEquiv m₀ jD).2
      refine ⟨⟨m, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
      change m₀ ⊓ (m : L) = ((m' : Set.Iic m₀) : L)
      have hm'_eq : m' = uniquePairing hCD_D.isUniquelyPairedLattice jD :=
        ((uniquePairing hCD_D.isUniquelyPairedLattice).apply_symm_apply m').symm
      rw [hm'_eq, hUP_D, hSD.uniquePairing_iic_apply, inf_comm]
  exact ⟨hp, hCD_U, hCD_D, hα_irred, hα_bij, hα_pair, hβ_irred, hβ_bij, hβ_pair⟩

/-- Corollary 7.10 (`cor:galois_label_intervals`, Galois graph isomorphism): for any closed
interval $[u, v]$ ($u \le v$) in a semidistrim lattice `L`, $\alpha_{u, v}$ is a directed graph
isomorphism from the induced subgraph of $G_L$ on $J_L(v) \cap M_L(u)$ to $G_{[u, v]}$. -/
theorem galoisGraph_icc_adj_iff {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u v : L) [Fact (u ≤ v)]
    (j₁ j₂ : {j : JoinIrred L //
      j ∈ lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u}) :
    (galoisGraph (hSD.icc u v).isUniquelyPairedLattice).Adj
      (alphaIccEquiv hSD u v j₁) (alphaIccEquiv hSD u v j₂) ↔
      (galoisGraph hSD.isUniquelyPairedLattice).Adj j₁.1 j₂.1 := by
  rw [galoisGraph_adj, galoisGraph_adj]
  have hne : alphaIccEquiv hSD u v j₁ ≠ alphaIccEquiv hSD u v j₂ ↔ j₁.1 ≠ j₂.1 :=
    ⟨fun h heq ↦ h (congrArg (alphaIccEquiv hSD u v) (Subtype.ext heq)),
      fun h heq ↦ h (congrArg Subtype.val ((alphaIccEquiv hSD u v).injective heq))⟩
  rw [hne, ← Subtype.coe_le_coe, coe_alphaIccEquiv,
    (uniquePairing_icc_alphaIccEquiv hSD u v j₂).1, coe_betaIccEquiv]
  have hj₁_v : (j₁.1 : L) ≤ v := mem_lowerJoinIrreds_iff.mp j₁.2.1
  have hu_m₂ : u ≤ (uniquePairing hSD.isUniquelyPairedLattice j₂.1 : L) :=
    mem_upperPairedJoinIrreds_iff.mp j₂.2.2
  have huv : u ≤ v := Fact.out
  exact and_congr_left' (not_congr
    ⟨fun hle ↦ le_sup_right.trans (hle.trans inf_le_right),
      fun hle ↦ le_inf (sup_le huv hj₁_v) (sup_le hu_m₂ hle)⟩)

/-- Corollary 7.10 (`cor:galois_label_intervals`, cover label compatibility): if
$u \le x \lessdot y \le v$ in a semidistrim lattice `L` and $j_{xy}$ labels $x \lessdot y$ in `L`,
then $j_{xy} \in J_L(v) \cap M_L(u)$ and $\alpha_{u, v}(j_{xy})$ labels $x \lessdot y$ in
$[u, v]$. -/
theorem coverLabel_icc_eq {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (u v : L) [Fact (u ≤ v)] {x y : Set.Icc u v}
    (hcov : x ⋖ y) :
    let jL := coverLabel hSD.isOverlappingLattice (icc_covBy_iff.mp hcov)
    ∃ hj : jL ∈ lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u,
      coverLabel (hSD.icc u v).isOverlappingLattice hcov = alphaIccEquiv hSD u v ⟨jL, hj⟩ := by
  intro jL
  obtain ⟨hxm, hjy⟩ := coverLabel_spec hSD.isOverlappingLattice (icc_covBy_iff.mp hcov)
  have hj : jL ∈ lowerJoinIrreds L v ∩ upperPairedJoinIrreds hSD.isUniquelyPairedLattice u :=
    ⟨mem_lowerJoinIrreds_iff.mpr (hjy.trans y.2.2),
      mem_upperPairedJoinIrreds_iff.mpr (x.2.1.trans hxm)⟩
  refine ⟨hj, (coverLabel_eq_iff (hSD.icc u v).isOverlappingLattice hcov
    (alphaIccEquiv hSD u v ⟨jL, hj⟩)).mpr ⟨?_, ?_⟩⟩
  · rw [← Subtype.coe_le_coe, (uniquePairing_icc_alphaIccEquiv hSD u v ⟨jL, hj⟩).1,
      coe_betaIccEquiv]
    exact le_inf x.2.2 hxm
  · rw [← Subtype.coe_le_coe, coe_alphaIccEquiv]
    exact sup_le y.2.1 hjy

end IntervalCompatibility

/-! ### 4. Poset Topology: Crosscut Simpliciality and Order Complex (Section 8) -/

section PosetTopology

private lemma atoms_proper_subset_sup_ne_top {M : Type u} [Lattice M] [BoundedOrder M] [Finite M]
    (hM : IsSemidistrimLattice M) (s : Finset {a : M // ⊥ ⋖ a})
    (hs_univ : s ≠ @Finset.univ _ (Fintype.ofFinite _)) :
    s.sup (fun a ↦ (a : M)) ≠ ⊤ := by
  classical
  let A : Set (JoinIrred M) := {j | ∃ a ∈ s, (j : M) = (a : M)}
  have hA_sub : A ⊆ upLabels hM.isOverlappingLattice ⊥ := by
    rintro j ⟨a, _, hja⟩
    have hcov : (⊥ : M) ⋖ (a : M) := a.2
    let j_a := coverLabel hM.isOverlappingLattice hcov
    have hja_eq : (j_a : M) = (a : M) := by
      have hsup := sup_coverLabel_eq hM.isOverlappingLattice hcov
      rwa [bot_sup_eq] at hsup
    have hj_eq : j = j_a := Subtype.ext (hja.trans hja_eq.symm)
    rw [hj_eq]
    exact coverLabel_mem_upLabels hM.isOverlappingLattice hcov
  rw [ne_eq, @Finset.eq_univ_iff_forall _ (Fintype.ofFinite _), not_forall] at hs_univ
  obtain ⟨a₀, ha₀_not⟩ := hs_univ
  let j₀ := coverLabel hM.isOverlappingLattice a₀.2
  have hj₀_val : (j₀ : M) = (a₀ : M) := by
    have hsup := sup_coverLabel_eq hM.isOverlappingLattice a₀.2
    rwa [bot_sup_eq] at hsup
  have hj₀_U : j₀ ∈ upLabels hM.isOverlappingLattice ⊥ :=
    coverLabel_mem_upLabels hM.isOverlappingLattice a₀.2
  have hj₀_not_A : j₀ ∉ A := by
    rintro ⟨a, ha_s, ha_eq⟩
    have ha_a0 : a = a₀ := Subtype.ext (ha_eq.symm.trans hj₀_val)
    exact ha₀_not (ha_a0 ▸ ha_s)
  have hA_ne : A ≠ upLabels hM.isOverlappingLattice ⊥ :=
    fun h_eq ↦ hj₀_not_A (h_eq.symm ▸ hj₀_U)
  have hA_ind : (galoisSimpleGraph hM.isUniquelyPairedLattice).IsIndepSet A :=
    (hM.upLabels_isIndepSet ⊥).mono hA_sub
  obtain ⟨x, hx⟩ := hM.downLabels_bijective.2 ⟨upLabels hM.isOverlappingLattice ⊥,
    hM.upLabels_isIndepSet ⊥⟩
  obtain ⟨x', hx'⟩ := hM.downLabels_bijective.2 ⟨A, hA_ind⟩
  have hx_D : downLabels hM.isOverlappingLattice x = upLabels hM.isOverlappingLattice ⊥ :=
    congrArg Subtype.val hx
  have hx'_D : downLabels hM.isOverlappingLattice x' = A :=
    congrArg Subtype.val hx'
  have hx'_ne_x : x' ≠ x := fun h_eq ↦ hA_ne (hx'_D.symm.trans (h_eq ▸ hx_D))
  have hx'_le_x : x' ≤ x := by
    rw [← sup_downLabels_eq hM.isOverlappingLattice x',
      ← sup_downLabels_eq hM.isOverlappingLattice x, hx'_D, hx_D]
    exact joinOfIrredSet_le_iff.mpr fun j hj ↦ le_joinOfIrredSet (hA_sub hj)
  have hx'_lt_top : x' < ⊤ := (lt_of_le_of_ne hx'_le_x hx'_ne_x).trans_le le_top
  have hsup_le : s.sup (fun a ↦ (a : M)) ≤ x' := by
    rw [← sup_downLabels_eq hM.isOverlappingLattice x', hx'_D]
    refine Finset.sup_le fun a ha_s ↦ ?_
    let j_a := coverLabel hM.isOverlappingLattice a.2
    have hja_eq : (j_a : M) = (a : M) := by
      have hsup := sup_coverLabel_eq hM.isOverlappingLattice a.2
      rwa [bot_sup_eq] at hsup
    rw [← hja_eq]
    exact le_joinOfIrredSet ⟨a, ha_s, hja_eq⟩
  exact (hsup_le.trans_lt hx'_lt_top).ne

/-- Theorem 8.1 (`sec:crosscut`): every semidistrim lattice is crosscut simplicial. -/
theorem IsSemidistrimLattice.isCrosscutSimplicial {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) :
    Order.IsCrosscutSimplicial L := by
  rw [Order.isCrosscutSimplicial_iff_atoms]
  intro u v _ s _ hs_univ
  exact atoms_proper_subset_sup_ne_top (hSD.icc u v) s hs_univ

/-- Corollary 8.2 (`sec:crosscut`): the geometric realization of the proper order complex
$\Delta(\hat{0}, \hat{1})$ of a semidistrim lattice is either contractible or homotopy equivalent
to a sphere. -/
theorem IsSemidistrimLattice.orderComplex_contractible_or_homotopyEquiv_sphere {L : Type u}
    [Lattice L] [BoundedOrder L] [Finite L] (hSD : IsSemidistrimLattice L) :
    ContractibleSpace (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤))) ∨
      ∃ d : ℕ, Nonempty (Realization (orderComplex (Set.Ioo (⊥ : L) ⊤)) ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  hSD.isCrosscutSimplicial.orderComplex_contractible_or_homotopyEquiv_sphere

/-- Corollary 8.2 (interval form): for every $u \le v$ in a semidistrim lattice `L`, the geometric
realization of $\Delta(u, v) = \Delta(\mathrm{Ioo}\; u\; v)$ is either contractible or homotopy
equivalent to a sphere. -/
theorem IsSemidistrimLattice.orderComplex_Ioo_contractible_or_homotopyEquiv_sphere {L : Type u}
    [Lattice L] [BoundedOrder L] [Finite L] (hSD : IsSemidistrimLattice L) {u v : L}
    (huv : u ≤ v) :
    ContractibleSpace (Realization (orderComplex (Set.Ioo u v))) ∨
      ∃ d : ℕ, Nonempty (Realization (orderComplex (Set.Ioo u v)) ≃ₕ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  hSD.isCrosscutSimplicial.orderComplex_Ioo_contractible_or_homotopyEquiv_sphere huv

end PosetTopology

end Papers.arxiv_2111_08122
