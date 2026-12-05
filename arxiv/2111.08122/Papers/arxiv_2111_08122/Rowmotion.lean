module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.IntervalsTopology
public import PaperLib.Combinatorics.Domination.Basic

/-!
# Pop-Stack Sorting and Rowmotion on Semidistrim Lattices (Section 9)

This module formalizes Section 9 (*Pop-Stack Sorting and Rowmotion*) of Colin Defant and
Nathan Williams, *"Semidistrim Lattices"* (`arXiv:2111.08122v1`):

- **Pop-stack sorting operators (`popDown`, `popUp`) and `rowmotion`** (Section 9.1):
  $\mathsf{Pop}_L^\downarrow(x) = x \wedge \bigwedge \{y \in L : y \lessdot x\}$,
  $\mathsf{Pop}_L^\uparrow(x) = x \vee \bigvee \{y \in L : x \lessdot y\}$, and
  $\mathsf{row}_L : L \simeq L$ defined by $\mathcal{U}_L(\mathsf{row}_L(x)) = \mathcal{D}_L(x)$.
- **Theorem 9.1 (`thm:pop_and_row`)**: `rowmotion_eq_meetOfPairedIrredSet_downLabels`,
  `rowmotion_symm_eq_joinOfIrredSet_upLabels`, `popDown_eq_inf_meetOfPairedIrredSet`,
  `popUp_eq_sup_joinOfIrredSet`, `popDown_eq_inf_rowmotion`, `popUp_eq_sup_rowmotion_symm`.
- **Lemma 9.2 (`prop:row_lower_interval`)**: `rowmotion_iic_apply`.
- **Theorem 9.3 (`thm:row_max`)**: `rowmotion_maximal`, `rowmotion_symm_minimal`.
- **Meet-semidistributive rowmotion & Proposition 9.4 (`prop:bijective_meet_semi`)**:
  `meetSemidistribRowmotion`, `meetSemidistribRowmotion_eq_rowmotion`,
  `bijective_meetSemidistribRowmotion_iff`, `isSemidistributive_iff_meetSemidistribRowmotion`,
  `isSemidistributive_iff_isMeetSemidistributive_and_isSemidistrim`.
- **Proposition 9.5 (`prop:pop_label_containment`)**: `downLabels_subset_upLabels_popDown`,
  `upLabels_subset_downLabels_popUp`.
- **Popping pairs & Enumeration (Section 9.2)**:
  - **Definition 9.6 (`popping_pair`)**: `IsPoppingPair`.
  - **Lemma 9.7 (`lem:easy_popping_pairs`)**: `isPoppingPair_iff_upLabels_eq_downLabels`,
    `isPoppingPair_iff_rowmotion`.
  - **Proposition 9.8 (`prop:popping_pairs_images`)**:
    `mem_range_popDown_iff_exists_isPoppingPair`, `mem_range_popUp_iff_exists_isPoppingPair`.
  - **Remark 9.9 (`rem:stabilize`)**: `popDown_popUp_popDown`, `popUp_popDown_popUp`.
  - **Corollary 9.10 (`cor:equalities`)**: `card_rowmotion_le_eq_card_range_popDown`.
  - **Lemma 9.12 (`lem:below_row`)**: `le_rowmotion_of_mem_upLabels_popDown_sdiff_downLabels`.
  - **Theorem 9.13 (`thm:ind_dom`)**: `IsIndepDominatingSet`,
    `rowmotion_le_iff_isIndepDominatingSet`, `card_rowmotion_le_eq_card_indepDominating`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2111_08122

/-! ### 1. Pop-Stack Sorting Operators and Rowmotion (Section 9.1, Theorem 9.1, Lemma 9.2) -/

section PopAndRowmotion

/-- The **pop-stack sorting operator**
$\mathsf{Pop}_L^\downarrow(x) = x \wedge \bigwedge \{y \in L : y \lessdot x\}$ on a finite bounded
lattice. -/
noncomputable def popDown {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x : L) : L :=
  x ⊓ (Set.toFinite {y : L | y ⋖ x}).toFinset.inf id

/-- The **dual pop-stack sorting operator**
$\mathsf{Pop}_L^\uparrow(x) = x \vee \bigvee \{y \in L : x \lessdot y\}$ on a finite bounded
lattice. -/
noncomputable def popUp {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x : L) : L :=
  x ⊔ (Set.toFinite {y : L | x ⋖ y}).toFinset.sup id

theorem popDown_def {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x : L) :
    popDown x = x ⊓ (Set.toFinite {y : L | y ⋖ x}).toFinset.inf id := by rfl

theorem popUp_def {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x : L) :
    popUp x = x ⊔ (Set.toFinite {y : L | x ⋖ y}).toFinset.sup id := by rfl

theorem popDown_le {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x : L) :
    popDown x ≤ x := inf_le_left

theorem le_popUp {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x : L) :
    x ≤ popUp x := le_sup_left

theorem popDown_le_of_covBy {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {y x : L}
    (hyx : y ⋖ x) : popDown x ≤ y :=
  inf_le_right.trans (Finset.inf_le ((Set.Finite.mem_toFinset _).mpr hyx))

theorem le_popUp_of_covBy {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {x y : L}
    (hxy : x ⋖ y) : y ≤ popUp x :=
  (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr hxy)).trans le_sup_right

@[simp]
theorem le_popDown_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {z x : L} :
    z ≤ popDown x ↔ z ≤ x ∧ ∀ y : L, y ⋖ x → z ≤ y := by
  rw [popDown_def, le_inf_iff, Finset.le_inf_iff]
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred, id_eq]

@[simp]
theorem popUp_le_iff {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {x z : L} :
    popUp x ≤ z ↔ x ≤ z ∧ ∀ y : L, x ⋖ y → y ≤ z := by
  rw [popUp_def, sup_le_iff, Finset.sup_le_iff]
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred, id_eq]

@[simp]
theorem popDown_bot {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] :
    popDown (⊥ : L) = ⊥ := le_antisymm (popDown_le ⊥) bot_le

@[simp]
theorem popUp_top {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] :
    popUp (⊤ : L) = ⊤ := le_antisymm le_top (le_popUp ⊤)

/-- For a join-irreducible element $j \in \mathcal{J}_L$, $\mathsf{Pop}_L^\downarrow(j) = j_*$. -/
theorem popDown_supIrred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {j : L}
    (hj : SupIrred j) : popDown j = Order.supIrredPred j := by
  refine le_antisymm (popDown_le_of_covBy (Order.supIrredPred_covBy hj)) ?_
  rw [le_popDown_iff]
  exact ⟨Order.supIrredPred_le j, fun y hyj ↦ (Order.eq_supIrredPred_of_covBy hj hyj).symm.le⟩

/-- For a meet-irreducible element $m \in \mathcal{M}_L$, $\mathsf{Pop}_L^\uparrow(m) = m^*$. -/
theorem popUp_infIrred {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {m : L}
    (hm : InfIrred m) : popUp m = Order.infIrredSucc m := by
  refine le_antisymm ?_ (le_popUp_of_covBy (Order.covBy_infIrredSucc hm))
  rw [popUp_le_iff]
  exact ⟨Order.le_infIrredSucc m, fun y hmy ↦ (Order.eq_infIrredSucc_of_covBy hm hmy).le⟩

@[simp]
theorem popDown_toDual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x : L) :
    popDown (OrderDual.toDual x) = OrderDual.toDual (popUp x) := by
  apply OrderDual.ofDual.injective
  rw [OrderDual.ofDual_toDual]
  refine le_antisymm ?_ ?_
  · change OrderDual.toDual (popUp x) ≤ popDown (OrderDual.toDual x)
    rw [le_popDown_iff]
    refine ⟨le_popUp x, fun y hyx ↦ ?_⟩
    obtain ⟨y', rfl⟩ := OrderDual.toDual.surjective y
    exact le_popUp_of_covBy (toDual_covBy_toDual_iff.mp hyx)
  · rw [popUp_le_iff]
    refine ⟨popDown_le (OrderDual.toDual x), fun y hxy ↦ ?_⟩
    exact popDown_le_of_covBy (toDual_covBy_toDual_iff.mpr hxy)

@[simp]
theorem popUp_toDual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x : L) :
    popUp (OrderDual.toDual x) = OrderDual.toDual (popDown x) := by
  have h := popDown_toDual (L := Lᵒᵈ) (OrderDual.toDual x)
  exact OrderDual.ofDual.injective (congrArg OrderDual.ofDual h).symm

/-- Order isomorphisms commute with `popDown`. -/
theorem popDown_orderIso {L : Type u} {M : Type v} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M) (x : L) :
    popDown (e x) = e (popDown x) := by
  refine le_antisymm ?_ ?_
  · rw [← e.symm_apply_le, le_popDown_iff]
    refine ⟨e.symm_apply_le.mpr (popDown_le (e x)), fun y hyx ↦ e.symm_apply_le.mpr ?_⟩
    have hyx' : e y ⋖ e x := ⟨e.lt_iff_lt.mpr hyx.lt, fun z h1 h2 ↦
      hyx.2 (e.lt_symm_apply.mpr h1) (e.symm_apply_lt.mpr h2)⟩
    exact popDown_le_of_covBy hyx'
  · rw [le_popDown_iff]
    refine ⟨e.monotone (popDown_le x), fun y hyx ↦ ?_⟩
    have hyx' : e.symm y ⋖ x := ⟨e.symm_apply_lt.mpr hyx.lt, fun z h1 h2 ↦
      hyx.2 (e.symm_apply_lt.mp h1) (e.lt_iff_lt.mpr h2)⟩
    exact e.le_symm_apply.mp (popDown_le_of_covBy hyx')

/-- Order isomorphisms commute with `popUp`. -/
theorem popUp_orderIso {L : Type u} {M : Type v} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice M] [BoundedOrder M] [Finite M] (e : L ≃o M) (x : L) :
    popUp (e x) = e (popUp x) := by
  have h := popDown_orderIso e.dual (OrderDual.toDual x)
  exact OrderDual.toDual.injective ((popDown_toDual (e x)).symm.trans (h.trans (by simp)))

/-- **Rowmotion** $\mathsf{row}_L : L \simeq L$ on a semidistrim lattice `L` (Section 9.1), defined
by $\mathcal{U}_L(\mathsf{row}_L(x)) = \mathcal{D}_L(x)$. -/
noncomputable def rowmotion {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) : L ≃ L :=
  (downLabelsIndepEquiv hSD).trans (upLabelsIndepEquiv hSD).symm

@[simp]
theorem upLabels_rowmotion {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    upLabels hSD.isOverlappingLattice (rowmotion hSD x) =
      downLabels hSD.isOverlappingLattice x := by
  rw [← coe_downLabelsIndepEquiv hSD x, ← coe_upLabelsIndepEquiv hSD (rowmotion hSD x)]
  exact congrArg Subtype.val ((upLabelsIndepEquiv hSD).apply_symm_apply
    (downLabelsIndepEquiv hSD x))

@[simp]
theorem downLabels_rowmotion_symm {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    downLabels hSD.isOverlappingLattice ((rowmotion hSD).symm x) =
      upLabels hSD.isOverlappingLattice x := by
  rw [← coe_upLabelsIndepEquiv hSD x, ← coe_downLabelsIndepEquiv hSD ((rowmotion hSD).symm x)]
  exact congrArg Subtype.val ((downLabelsIndepEquiv hSD).apply_symm_apply
    (upLabelsIndepEquiv hSD x))

theorem rowmotion_eq_iff {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) {x y : L} :
    rowmotion hSD x = y ↔
      upLabels hSD.isOverlappingLattice y = downLabels hSD.isOverlappingLattice x :=
  ⟨fun h ↦ h ▸ upLabels_rowmotion hSD x, fun h ↦
    upLabels_injective hSD.isOverlappingLattice ((upLabels_rowmotion hSD x).trans h.symm)⟩

/-- Under order duality, $\mathsf{row}_{L^{\mathrm{op}}}(x) = \mathsf{row}_L^{-1}(x)$. -/
theorem rowmotion_orderDual {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    rowmotion (isSemidistrimLattice_orderDual hSD) (OrderDual.toDual x) =
      OrderDual.toDual ((rowmotion hSD).symm x) := by
  rw [rowmotion_eq_iff]
  ext jd
  set j := (dualJoinIrredEquiv hSD.isUniquelyPairedLattice).symm jd
  have hjd : dualJoinIrredEquiv hSD.isUniquelyPairedLattice j = jd :=
    (dualJoinIrredEquiv hSD.isUniquelyPairedLattice).apply_symm_apply jd
  rw [← hjd, mem_upLabels_orderDual_iff hSD.isOverlappingLattice ((rowmotion hSD).symm x) j,
    mem_downLabels_orderDual_iff hSD.isOverlappingLattice x j, downLabels_rowmotion_symm]

/-- Under order duality, $\mathsf{row}_{L^{\mathrm{op}}}^{-1}(x) = \mathsf{row}_L(x)$. -/
theorem rowmotion_symm_orderDual {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    (rowmotion (isSemidistrimLattice_orderDual hSD)).symm (OrderDual.toDual x) =
      OrderDual.toDual (rowmotion hSD x) := by
  apply (rowmotion (isSemidistrimLattice_orderDual hSD)).injective
  rw [Equiv.apply_symm_apply, rowmotion_orderDual hSD (rowmotion hSD x), Equiv.symm_apply_apply]

/-- Theorem 9.1 (`thm:pop_and_row`, first identity):
$\mathsf{row}_L(x) = \bigwedge \kappa_L(\mathcal{D}_L(x))$. -/
theorem rowmotion_eq_meetOfPairedIrredSet_downLabels {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (x : L) :
    rowmotion hSD x = meetOfPairedIrredSet hSD.isUniquelyPairedLattice
      (downLabels hSD.isOverlappingLattice x) := by
  have h := upLabelsIndepEquiv_symm_apply hSD (downLabelsIndepEquiv hSD x)
  rwa [coe_downLabelsIndepEquiv] at h

/-- Theorem 9.1 (`thm:pop_and_row`, second identity):
$\mathsf{row}_L^{-1}(x) = \bigvee \mathcal{U}_L(x)$. -/
theorem rowmotion_symm_eq_joinOfIrredSet_upLabels {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (x : L) :
    (rowmotion hSD).symm x = joinOfIrredSet (upLabels hSD.isOverlappingLattice x) := by
  have h := downLabelsIndepEquiv_symm_apply hSD (upLabelsIndepEquiv hSD x)
  rwa [coe_upLabelsIndepEquiv] at h

/-- Theorem 9.1 (`thm:pop_and_row`, third identity):
$\mathsf{Pop}_L^\downarrow(x) = x \wedge \bigwedge \kappa_L(\mathcal{D}_L(x))$. -/
theorem popDown_eq_inf_meetOfPairedIrredSet {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    popDown x = x ⊓ meetOfPairedIrredSet hSD.isUniquelyPairedLattice
      (downLabels hSD.isOverlappingLattice x) := by
  refine le_antisymm (le_inf (popDown_le x) ?_) ?_
  · rw [le_meetOfPairedIrredSet_iff]
    intro j hj
    obtain ⟨y, hyx, hym, _⟩ := mem_downLabels_iff.mp hj
    exact (popDown_le_of_covBy hyx).trans hym
  · rw [le_popDown_iff]
    refine ⟨inf_le_left, fun y hyx ↦ ?_⟩
    let j := coverLabel hSD.isOverlappingLattice hyx
    have hj_mem : j ∈ downLabels hSD.isOverlappingLattice x :=
      coverLabel_mem_downLabels hSD.isOverlappingLattice hyx
    rw [← inf_uniquePairing_coverLabel_eq hSD.isOverlappingLattice hyx]
    exact inf_le_inf_left x (meetOfPairedIrredSet_le hj_mem)

/-- Theorem 9.1 (`thm:pop_and_row`, fourth identity):
$\mathsf{Pop}_L^\uparrow(x) = x \vee \bigvee \mathcal{U}_L(x)$. -/
theorem popUp_eq_sup_joinOfIrredSet {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    popUp x = x ⊔ joinOfIrredSet (upLabels hSD.isOverlappingLattice x) := by
  refine le_antisymm ?_ (sup_le (le_popUp x) ?_)
  · rw [popUp_le_iff]
    refine ⟨le_sup_left, fun y hxy ↦ ?_⟩
    let j := coverLabel hSD.isOverlappingLattice hxy
    have hj_mem : j ∈ upLabels hSD.isOverlappingLattice x :=
      coverLabel_mem_upLabels hSD.isOverlappingLattice hxy
    rw [← sup_coverLabel_eq hSD.isOverlappingLattice hxy]
    exact sup_le_sup_left (le_joinOfIrredSet hj_mem) x
  · rw [joinOfIrredSet_le_iff]
    intro j hj
    obtain ⟨y, hxy, _, hjy⟩ := mem_upLabels_iff.mp hj
    exact hjy.trans (le_popUp_of_covBy hxy)

/-- Theorem 9.1 (`thm:pop_and_row`, fifth identity):
$\mathsf{Pop}_L^\downarrow(x) = x \wedge \mathsf{row}_L(x)$. -/
theorem popDown_eq_inf_rowmotion {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    popDown x = x ⊓ rowmotion hSD x := by
  rw [rowmotion_eq_meetOfPairedIrredSet_downLabels]
  exact popDown_eq_inf_meetOfPairedIrredSet hSD x

/-- Theorem 9.1 (`thm:pop_and_row`, sixth identity):
$\mathsf{Pop}_L^\uparrow(x) = x \vee \mathsf{row}_L^{-1}(x)$. -/
theorem popUp_eq_sup_rowmotion_symm {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    popUp x = x ⊔ (rowmotion hSD).symm x := by
  rw [rowmotion_symm_eq_joinOfIrredSet_upLabels]
  exact popUp_eq_sup_joinOfIrredSet hSD x

/-- Lemma 9.2 (`prop:row_lower_interval`): for any semidistrim lattice `L`, $v \in L$, and
$x \in L_v = [\bot, v]$, $\mathsf{row}_{L_v}(x) = v \wedge \mathsf{row}_L(x)$. -/
theorem rowmotion_iic_apply {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (v : L) (x : Set.Iic v) :
    ((rowmotion (hSD.iic v) x : Set.Iic v) : L) = v ⊓ rowmotion hSD x.1 := by
  have hUP_eq : (hSD.iic v).isUniquelyPairedLattice = hSD.isUniquelyPairedLattice_iic v :=
    Subsingleton.elim _ _
  refine le_antisymm (le_inf (rowmotion (hSD.iic v) x).2 ?_) ?_
  · rw [rowmotion_eq_meetOfPairedIrredSet_downLabels hSD x.1, le_meetOfPairedIrredSet_iff]
    intro jL hjL
    have hjL_v : (jL : L) ≤ v :=
      (mem_lowerJoinIrreds_iff.mp
        (downLabels_subset_lowerJoinIrreds hSD.isOverlappingLattice x.1 hjL)).trans x.2
    let j_v : JoinIrred (Set.Iic v) := (iicJoinIrredEquiv v).symm ⟨jL, hjL_v⟩
    have hj_eq : (iicJoinIrredEquiv v j_v).1 = jL := by simp [j_v]
    have hj_mem : j_v ∈ downLabels (hSD.iic v).isOverlappingLattice x :=
      (hSD.mem_downLabels_iic_iff v x j_v).mpr (hj_eq ▸ hjL)
    have hle : rowmotion (hSD.iic v) x ≤
        uniquePairing (hSD.iic v).isUniquelyPairedLattice j_v := by
      rw [rowmotion_eq_meetOfPairedIrredSet_downLabels (hSD.iic v) x]
      exact meetOfPairedIrredSet_le hj_mem
    have hleL : ((rowmotion (hSD.iic v) x : Set.Iic v) : L) ≤
        (((uniquePairing (hSD.iic v).isUniquelyPairedLattice j_v :
          MeetIrred (Set.Iic v)) : Set.Iic v) : L) := hle
    rw [hUP_eq, hSD.uniquePairing_iic_apply v j_v, hj_eq] at hleL
    exact hleL.trans inf_le_left
  · change (⟨v ⊓ rowmotion hSD x.1, Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic v) ≤
      rowmotion (hSD.iic v) x
    rw [rowmotion_eq_meetOfPairedIrredSet_downLabels (hSD.iic v) x, le_meetOfPairedIrredSet_iff]
    intro j_v hj_v
    have hjL_mem : (iicJoinIrredEquiv v j_v).1 ∈ downLabels hSD.isOverlappingLattice x.1 :=
      (hSD.mem_downLabels_iic_iff v x j_v).mp hj_v
    have hle : rowmotion hSD x.1 ≤
        (uniquePairing hSD.isUniquelyPairedLattice (iicJoinIrredEquiv v j_v).1 : L) := by
      rw [rowmotion_eq_meetOfPairedIrredSet_downLabels hSD x.1]
      exact meetOfPairedIrredSet_le hjL_mem
    rw [← Subtype.coe_le_coe, hUP_eq, hSD.uniquePairing_iic_apply v j_v]
    exact le_inf (inf_le_right.trans hle) inf_le_left

end PopAndRowmotion

/-! ### 2. Maximality, Meet-Semidistributive Rowmotion, and Label Containment (9.3–9.5) -/

section MaximalityAndContainment

private lemma popDown_iic_eq {M : Type u} [Lattice M] [BoundedOrder M] [Finite M]
    {m₀ x : M} (hx : x ≤ m₀) :
    ((popDown (⟨x, hx⟩ : Set.Iic m₀) : Set.Iic m₀) : M) = popDown x := by
  let xD : Set.Iic m₀ := ⟨x, hx⟩
  refine le_antisymm ?_ ?_
  · rw [le_popDown_iff]
    refine ⟨Subtype.coe_le_coe.mpr (popDown_le xD), fun y hyx ↦ ?_⟩
    exact Subtype.coe_le_coe.mpr
      (popDown_le_of_covBy (x := xD) (y := ⟨y, hyx.le.trans hx⟩) (iic_covBy_iff.mpr hyx))
  · change (⟨popDown x, (popDown_le x).trans hx⟩ : Set.Iic m₀) ≤ popDown xD
    rw [le_popDown_iff]
    exact ⟨popDown_le x, fun y hyx ↦ popDown_le_of_covBy (iic_covBy_iff.mp hyx)⟩

private lemma popDown_ici_eq {M : Type u} [Lattice M] [BoundedOrder M] [Finite M]
    {j₀ x : M} (hx : j₀ ≤ x) (hp : j₀ ≤ popDown x) :
    ((popDown (⟨x, hx⟩ : Set.Ici j₀) : Set.Ici j₀) : M) = popDown x := by
  let xU : Set.Ici j₀ := ⟨x, hx⟩
  refine le_antisymm ?_ ?_
  · rw [le_popDown_iff]
    refine ⟨Subtype.coe_le_coe.mpr (popDown_le xU), fun y hyx ↦ ?_⟩
    have hjy : j₀ ≤ y := hp.trans (popDown_le_of_covBy hyx)
    exact Subtype.coe_le_coe.mpr
      (popDown_le_of_covBy (x := xU) (y := ⟨y, hjy⟩) (ici_covBy_iff.mpr hyx))
  · change (⟨popDown x, hp⟩ : Set.Ici j₀) ≤ popDown xU
    rw [le_popDown_iff]
    exact ⟨popDown_le x, fun y hyx ↦ popDown_le_of_covBy (ici_covBy_iff.mp hyx)⟩

/-- Theorem 9.3 (`thm:row_max`, first assertion): in a semidistrim lattice `L`, for every
$x \in L$, $\mathsf{row}_L(x)$ is a maximal element of $\{z \in L : \mathsf{Pop}_L^\downarrow(x) =
x \wedge z\}$. -/
theorem rowmotion_maximal {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    Maximal (fun z : L ↦ popDown x = x ⊓ z) (rowmotion hSD x) := by
  suffices hmain : ∀ (n : ℕ) (M : Type u) [Lattice M] [BoundedOrder M] [Finite M]
      (hM : IsSemidistrimLattice M), Nat.card M ≤ n → ∀ x : M,
      Maximal (fun z : M ↦ popDown x = x ⊓ z) (rowmotion hM x) from
    hmain (Nat.card L) L hSD le_rfl x
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ hcard _
    have hpos : 0 < Nat.card M := Nat.card_pos
    omega
  | succ n ih =>
    intro M _ _ _ hM hcard x
    by_cases hsub : Subsingleton M
    · exact ⟨popDown_eq_inf_rowmotion hM x, fun z _ _ ↦ (Subsingleton.elim z _).le⟩
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨j₀, m₀, hd⟩ := hM.isCompatiblyDismantlable.exists_isDismantlingPair
      obtain ⟨hSD_U, hSD_D⟩ := hM.dismantling_intervals hd
      have hSD_U_eq : hSD_U = hM.ici j₀ := Subsingleton.elim _ _
      have hSD_D_eq : hSD_D = hM.iic m₀ := Subsingleton.elim _ _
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
      -- Helper for Case 1 (`x ≤ m₀`), reused in Case 3
      have hcase1 : ∀ x₀ : M, x₀ ≤ m₀ →
          Maximal (fun z : M ↦ popDown x₀ = x₀ ⊓ z) (rowmotion hM x₀) := by
        intro x₀ hx₀
        refine ⟨popDown_eq_inf_rowmotion hM x₀, fun w hw hrw ↦ ?_⟩
        dsimp only at hw
        by_contra hnot
        obtain ⟨y, hcov, hyw⟩ := exists_covBy_le_of_lt (lt_of_le_not_ge hrw hnot)
        have hxy : popDown x₀ = x₀ ⊓ y :=
          le_antisymm ((popDown_eq_inf_rowmotion hM x₀).trans_le (inf_le_inf_left x₀ hcov.le))
            ((inf_le_inf_left x₀ hyw).trans hw.symm.le)
        let xD : Set.Iic m₀ := ⟨x₀, hx₀⟩
        let yD : Set.Iic m₀ := ⟨m₀ ⊓ y, Set.mem_Iic.mpr inf_le_left⟩
        have hmaxD := ih (Set.Iic m₀) hSD_D hcardD xD
        have hyD_mem : popDown xD = xD ⊓ yD := by
          apply Subtype.ext
          rw [popDown_iic_eq hx₀]
          have hc : ((xD ⊓ yD : Set.Iic m₀) : M) = x₀ ⊓ (m₀ ⊓ y) :=
            le_antisymm
              (le_inf (Subtype.coe_le_coe.mpr (inf_le_left (a := xD) (b := yD)))
                (Subtype.coe_le_coe.mpr (inf_le_right (a := xD) (b := yD))))
              (Subtype.coe_le_coe.mpr (le_inf (a := xD) (b := yD) inf_le_left inf_le_right))
          rw [hc]
          calc popDown x₀ = x₀ ⊓ y := hxy
            _ = (x₀ ⊓ m₀) ⊓ y := by rw [inf_eq_left.mpr hx₀]
            _ = x₀ ⊓ (m₀ ⊓ y) := inf_assoc _ _ _
        have hrD_val : ((rowmotion hSD_D xD : Set.Iic m₀) : M) = m₀ ⊓ rowmotion hM x₀ := by
          rw [hSD_D_eq]
          exact rowmotion_iic_apply hM m₀ xD
        have hrD_le : rowmotion hSD_D xD ≤ yD := by
          rw [← Subtype.coe_le_coe, hrD_val]
          exact inf_le_inf_left m₀ hcov.le
        have hyD_eq : m₀ ⊓ y = m₀ ⊓ rowmotion hM x₀ := by
          have heq := le_antisymm (hmaxD.2 hyD_mem hrD_le) hrD_le
          exact (congrArg Subtype.val heq).trans hrD_val
        let j := coverLabel hM.isOverlappingLattice hcov
        have hj_y : (j : M) ≤ y := (coverLabel_spec hM.isOverlappingLattice hcov).2
        have hj_not_r : ¬ (j : M) ≤ rowmotion hM x₀ := fun hle ↦
          hcov.ne ((sup_eq_left.mpr hle).symm.trans
            (sup_coverLabel_eq hM.isOverlappingLattice hcov))
        have hj_D : j ∈ downLabels hM.isOverlappingLattice x₀ := by
          rw [← upLabels_rowmotion hM x₀]
          exact coverLabel_mem_upLabels hM.isOverlappingLattice hcov
        have hj_m0 : (j : M) ≤ m₀ :=
          (mem_lowerJoinIrreds_iff.mp
            (downLabels_subset_lowerJoinIrreds hM.isOverlappingLattice x₀ hj_D)).trans hx₀
        have hj_inf : (j : M) ≤ m₀ ⊓ rowmotion hM x₀ := hyD_eq ▸ le_inf hj_m0 hj_y
        exact hj_not_r (hj_inf.trans inf_le_right)
      rcases hd.primePair x with ⟨hx_m0, _⟩ | ⟨_, hj0_x⟩
      · exact hcase1 x hx_m0
      · rcases hd.primePair (rowmotion hM x) with ⟨hr_m0, _⟩ | ⟨_, hj0_r⟩
        · -- Case 3: `j₀ ≤ x` and `rowmotion hM x ≤ m₀`
          refine ⟨popDown_eq_inf_rowmotion hM x, fun w hw hrw ↦ ?_⟩
          dsimp only at hw
          by_contra hnot
          obtain ⟨y, hcov, hyw⟩ := exists_covBy_le_of_lt (lt_of_le_not_ge hrw hnot)
          have hxy : popDown x = x ⊓ y :=
            le_antisymm ((popDown_eq_inf_rowmotion hM x).trans_le (inf_le_inf_left x hcov.le))
              ((inf_le_inf_left x hyw).trans hw.symm.le)
          have hp_m0 : popDown x ≤ m₀ := by
            rw [popDown_eq_inf_rowmotion hM x]
            exact inf_le_right.trans hr_m0
          have hy_m0 : y ≤ m₀ := by
            rcases hd.primePair y with ⟨hym, _⟩ | ⟨_, hj0_y⟩
            · exact hym
            · exfalso
              have hj0_pop : j₀ ≤ popDown x := hxy.symm ▸ le_inf hj0_x hj0_y
              exact hd.primePair.not_le (hj0_pop.trans hp_m0)
          let j₀' : JoinIrred M := ⟨j₀, hd.primePair.supPrime.supIrred⟩
          have hm₀ : (uniquePairing hM.isUniquelyPairedLattice j₀' : M) = m₀ :=
            (uniquePairing_isLatticePairing hM.isUniquelyPairedLattice).apply_eq_of_isPrimePair
              hd.primePair
          have hj0_in_D : j₀' ∈ downLabels hM.isOverlappingLattice x := by
            have hnot_all : ¬ ∀ u : M, u ⋖ x → j₀ ≤ u := fun hall ↦
              hd.primePair.not_le ((le_popDown_iff.mpr ⟨hj0_x, hall⟩).trans hp_m0)
            push Not at hnot_all
            obtain ⟨u, hux, hnot_ju⟩ := hnot_all
            have hu_m0 : u ≤ m₀ := by
              rcases hd.primePair u with ⟨hum, _⟩ | ⟨_, hju⟩
              · exact hum
              · exact False.elim (hnot_ju hju)
            have hlbl : coverLabel hM.isOverlappingLattice hux = j₀' :=
              coverLabel_eq_of_dismantling_cross hM.isOverlappingLattice
                hd.primePair hux hu_m0 hj0_x
            rw [← hlbl]
            exact coverLabel_mem_downLabels hM.isOverlappingLattice hux
          let I' : Set (JoinIrred M) := downLabels hM.isOverlappingLattice x \ {j₀'}
          have hI'_ind : (galoisSimpleGraph hM.isUniquelyPairedLattice).IsIndepSet I' :=
            (hM.downLabels_isIndepSet x).mono Set.sdiff_subset
          obtain ⟨x', hx'_eq⟩ := hM.downLabels_bijective.2 ⟨I', hI'_ind⟩
          have hx'_D : downLabels hM.isOverlappingLattice x' = I' := congrArg Subtype.val hx'_eq
          have hx_sup : x' ⊔ j₀ = x := by
            rw [← sup_downLabels_eq hM.isOverlappingLattice x',
              ← sup_downLabels_eq hM.isOverlappingLattice x, hx'_D]
            refine le_antisymm
              (sup_le (joinOfIrredSet_le_iff.mpr fun j hj ↦ le_joinOfIrredSet hj.1)
                (le_joinOfIrredSet hj0_in_D)) ?_
            rw [joinOfIrredSet_le_iff]
            intro j hj
            by_cases h_eq : j = j₀'
            · subst h_eq; exact le_sup_right
            · have hj_I' : j ∈ I' := ⟨hj, h_eq⟩
              exact (le_joinOfIrredSet hj_I').trans le_sup_left
          have hx'_ne : x' ≠ x := fun h_eq ↦ by
            have hmem : j₀' ∈ I' := hx'_D ▸ h_eq ▸ hj0_in_D
            exact hmem.2 rfl
          have hx'_m0 : x' ≤ m₀ := by
            rcases hd.primePair x' with ⟨hm, _⟩ | ⟨_, hj0_x'⟩
            · exact hm
            · exact False.elim (hx'_ne ((sup_eq_left.mpr hj0_x').symm.trans hx_sup))
          have hr_eq : m₀ ⊓ rowmotion hM x' = rowmotion hM x := by
            rw [rowmotion_eq_meetOfPairedIrredSet_downLabels hM x',
              rowmotion_eq_meetOfPairedIrredSet_downLabels hM x, hx'_D]
            refine le_antisymm ?_ ?_
            · rw [le_meetOfPairedIrredSet_iff]
              intro j hj
              by_cases h_eq : j = j₀'
              · subst h_eq; rw [hm₀]; exact inf_le_left
              · exact inf_le_right.trans (meetOfPairedIrredSet_le ⟨hj, h_eq⟩)
            · exact le_inf (hm₀ ▸ meetOfPairedIrredSet_le hj0_in_D)
                (le_meetOfPairedIrredSet_iff.mpr fun j hj ↦ meetOfPairedIrredSet_le hj.1)
          have hx'_le_x : x' ≤ x := hx_sup ▸ le_sup_left
          have hx'_pop : popDown x' = x' ⊓ y := by
            calc popDown x'
                = x' ⊓ rowmotion hM x' := popDown_eq_inf_rowmotion hM x'
              _ = (x' ⊓ m₀) ⊓ rowmotion hM x' := by rw [inf_eq_left.mpr hx'_m0]
              _ = x' ⊓ (m₀ ⊓ rowmotion hM x') := inf_assoc _ _ _
              _ = x' ⊓ rowmotion hM x := by rw [hr_eq]
              _ = (x' ⊓ x) ⊓ rowmotion hM x := by rw [inf_eq_left.mpr hx'_le_x]
              _ = x' ⊓ (x ⊓ rowmotion hM x) := inf_assoc _ _ _
              _ = x' ⊓ popDown x := by rw [← popDown_eq_inf_rowmotion hM x]
              _ = x' ⊓ (x ⊓ y) := by rw [hxy]
              _ = (x' ⊓ x) ⊓ y := (inf_assoc _ _ _).symm
              _ = x' ⊓ y := by rw [inf_eq_left.mpr hx'_le_x]
          let x'D : Set.Iic m₀ := ⟨x', hx'_m0⟩
          let yD : Set.Iic m₀ := ⟨y, hy_m0⟩
          have hmaxD := ih (Set.Iic m₀) hSD_D hcardD x'D
          have hyD_mem : popDown x'D = x'D ⊓ yD := by
            apply Subtype.ext
            rw [popDown_iic_eq hx'_m0, hx'_pop]
            exact le_antisymm
              (Subtype.coe_le_coe.mpr (le_inf (a := x'D) (b := yD) inf_le_left inf_le_right))
              (le_inf (Subtype.coe_le_coe.mpr (inf_le_left (a := x'D) (b := yD)))
                (Subtype.coe_le_coe.mpr (inf_le_right (a := x'D) (b := yD))))
          have hrD_val : ((rowmotion hSD_D x'D : Set.Iic m₀) : M) = rowmotion hM x := by
            rw [hSD_D_eq, rowmotion_iic_apply hM m₀ x'D]
            exact hr_eq
          have hrD_le : rowmotion hSD_D x'D ≤ yD := by
            rw [← Subtype.coe_le_coe, hrD_val]
            exact hcov.le
          have hy_le : y ≤ rowmotion hM x := by
            have h := hmaxD.2 hyD_mem hrD_le
            rw [← Subtype.coe_le_coe, hrD_val] at h
            exact h
          exact hcov.lt.not_ge hy_le
        · -- Case 2: `j₀ ≤ x` and `j₀ ≤ rowmotion hM x`
          let xU : Set.Ici j₀ := ⟨x, hj0_x⟩
          let j₀' : JoinIrred M := ⟨j₀, hd.primePair.supPrime.supIrred⟩
          have hj0_not_D : j₀' ∉ downLabels hM.isOverlappingLattice x := by
            intro hmem
            rw [← upLabels_rowmotion hM x] at hmem
            have hle := mem_upperPairedJoinIrreds_iff.mp
              (upLabels_subset_upperPairedJoinIrreds hM.isOverlappingLattice
                (rowmotion hM x) hmem)
            exact (uniquePairing_isLatticePairing hM.isUniquelyPairedLattice).not_le j₀'
              (hj0_r.trans hle)
          obtain ⟨hdom, hD_rel⟩ := downLabels_dismantling_upper hd hj0_x
          have hOV_eq : hSD_U.isOverlappingLattice =
              hd.upperDismantlable.isOverlappingLattice := Subsingleton.elim _ _
          have hUP_U0 : hSD_U.isUniquelyPairedLattice =
              hd.upperDismantlable.isUniquelyPairedLattice := Subsingleton.elim _ _
          have hrU_eq : ((rowmotion hSD_U xU : Set.Ici j₀) : M) = rowmotion hM x := by
            refine le_antisymm ?_ ?_
            · rw [rowmotion_eq_meetOfPairedIrredSet_downLabels hM x, le_meetOfPairedIrredSet_iff]
              intro j hj
              have hj_ne : j ≠ j₀' := fun heq ↦ hj0_not_D (heq ▸ hj)
              have hj_m : j₀ ≤ (uniquePairing hM.isUniquelyPairedLattice j : M) :=
                hdom j ⟨hj, hj_ne⟩
              let jU := dismantlingUpperAlphaEquiv hd ⟨j, hj_m⟩
              have hjU_mem : jU ∈ downLabels hSD_U.isOverlappingLattice xU := by
                rw [hOV_eq, ← hD_rel]
                exact ⟨⟨j, hj_m⟩, ⟨hj, hj_ne⟩, rfl⟩
              have hle : rowmotion hSD_U xU ≤
                  uniquePairing hSD_U.isUniquelyPairedLattice jU := by
                rw [rowmotion_eq_meetOfPairedIrredSet_downLabels hSD_U xU]
                exact meetOfPairedIrredSet_le hjU_mem
              have hleM : ((rowmotion hSD_U xU : Set.Ici j₀) : M) ≤
                  (((uniquePairing hSD_U.isUniquelyPairedLattice jU :
                    MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : M) := hle
              rwa [hUP_U0, hd.uniquePairing_upper_apply ⟨j, hj_m⟩] at hleM
            · change (⟨rowmotion hM x, hj0_r⟩ : Set.Ici j₀) ≤ rowmotion hSD_U xU
              rw [rowmotion_eq_meetOfPairedIrredSet_downLabels hSD_U xU,
                le_meetOfPairedIrredSet_iff]
              intro jU hjU
              rw [hOV_eq, ← hD_rel] at hjU
              obtain ⟨⟨j, hj_m⟩, ⟨hj_D, _⟩, rfl⟩ := hjU
              change rowmotion hM x ≤
                (((uniquePairing hSD_U.isUniquelyPairedLattice
                  (dismantlingUpperAlphaEquiv hd ⟨j, hj_m⟩) :
                    MeetIrred (Set.Ici j₀)) : Set.Ici j₀) : M)
              rw [hUP_U0, hd.uniquePairing_upper_apply ⟨j, hj_m⟩,
                rowmotion_eq_meetOfPairedIrredSet_downLabels hM x]
              exact meetOfPairedIrredSet_le hj_D
          have hj0_pop : j₀ ≤ popDown x := by
            rw [popDown_eq_inf_rowmotion hM x]
            exact le_inf hj0_x hj0_r
          have hmaxU := ih (Set.Ici j₀) hSD_U hcardU xU
          refine ⟨popDown_eq_inf_rowmotion hM x, fun w hw hrw ↦ ?_⟩
          dsimp only at hw
          let wU : Set.Ici j₀ := ⟨w, hj0_r.trans hrw⟩
          have hwU_mem : popDown xU = xU ⊓ wU := by
            apply Subtype.ext
            rw [popDown_ici_eq hj0_x hj0_pop, hw]
            exact le_antisymm
              (Subtype.coe_le_coe.mpr (le_inf (a := xU) (b := wU) inf_le_left inf_le_right))
              (le_inf (Subtype.coe_le_coe.mpr (inf_le_left (a := xU) (b := wU)))
                (Subtype.coe_le_coe.mpr (inf_le_right (a := xU) (b := wU))))
          have hrwU : rowmotion hSD_U xU ≤ wU := by
            rw [← Subtype.coe_le_coe, hrU_eq]
            exact hrw
          have hwU_le := hmaxU.2 hwU_mem hrwU
          rw [← Subtype.coe_le_coe, hrU_eq] at hwU_le
          exact hwU_le

/-- Theorem 9.3 (`thm:row_max`, second assertion): in a semidistrim lattice `L`, for every
$x \in L$, $\mathsf{row}_L^{-1}(x)$ is a minimal element of
$\{z \in L : \mathsf{Pop}_L^\uparrow(x) = x \vee z\}$. -/
theorem rowmotion_symm_minimal {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    Minimal (fun z : L ↦ popUp x = x ⊔ z) ((rowmotion hSD).symm x) := by
  have hmax := rowmotion_maximal (isSemidistrimLattice_orderDual hSD) (OrderDual.toDual x)
  refine ⟨popUp_eq_sup_rowmotion_symm hSD x, fun z hz hzx ↦ ?_⟩
  dsimp only at hz
  have hzd : popDown (OrderDual.toDual x) = OrderDual.toDual x ⊓ OrderDual.toDual z := by
    rw [popDown_toDual, hz]
    rfl
  have hrd : rowmotion (isSemidistrimLattice_orderDual hSD) (OrderDual.toDual x) ≤
      OrderDual.toDual z := by
    rw [rowmotion_orderDual]
    exact hzx
  have hle := hmax.2 hzd hrd
  rwa [rowmotion_orderDual] at hle

/-- In a finite meet-semidistributive bounded lattice `L`, **rowmotion** is defined by assigning to
each $x \in L$ the unique maximal element of $\{z \in L : \mathsf{Pop}_L^\downarrow(x) =
x \wedge z\}$ (Section 9.1, preceding Proposition 9.4). -/
noncomputable def meetSemidistribRowmotion {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsMeetSemidistributive L] (x : L) : L :=
  ((Order.isMeetSemidistributive_iff_existsUnique_maximal (L := L)).mp inferInstance
    (popDown x) x (popDown_le x)).choose

theorem meetSemidistribRowmotion_spec {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsMeetSemidistributive L] (x : L) :
    Maximal (fun z : L ↦ x ⊓ z = popDown x) (meetSemidistribRowmotion x) :=
  ((Order.isMeetSemidistributive_iff_existsUnique_maximal (L := L)).mp inferInstance
    (popDown x) x (popDown_le x)).choose_spec.1

theorem eq_meetSemidistribRowmotion_of_maximal {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsMeetSemidistributive L] {x z : L}
    (hz : Maximal (fun w : L ↦ x ⊓ w = popDown x) z) :
    z = meetSemidistribRowmotion x :=
  ((Order.isMeetSemidistributive_iff_existsUnique_maximal (L := L)).mp inferInstance
    (popDown x) x (popDown_le x)).choose_spec.2 z hz

/-- When `L` is both meet-semidistributive and semidistrim, `meetSemidistribRowmotion` coincides
with `rowmotion`. -/
theorem meetSemidistribRowmotion_eq_rowmotion {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsMeetSemidistributive L] (hSD : IsSemidistrimLattice L) (x : L) :
    meetSemidistribRowmotion x = rowmotion hSD x := by
  symm
  apply eq_meetSemidistribRowmotion_of_maximal
  obtain ⟨h1, h2⟩ := rowmotion_maximal hSD x
  exact ⟨h1.symm, fun w hw hrw ↦ h2 hw.symm hrw⟩

/-- Proposition 9.4 (`prop:bijective_meet_semi`, on a meet-semidistributive lattice):
`meetSemidistribRowmotion` is bijective if and only if `L` is join-semidistributive. -/
theorem bijective_meetSemidistribRowmotion_iff {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    [Order.IsMeetSemidistributive L] :
    Function.Bijective (meetSemidistribRowmotion (L := L)) ↔ Order.IsJoinSemidistributive L := by
  constructor
  · intro hbij
    rw [isJoinSemidistributive_iff_existsUnique_pairedJoinSet]
    intro m
    obtain ⟨j₀, hj₀⟩ := pairedJoinSet_nonempty m
    have hmap_eq : ∀ j : L, j ∈ pairedJoinSet m → meetSemidistribRowmotion j = (m : L) := by
      intro j hj
      have hj_irr : SupIrred j := supIrred_of_mem_pairedJoinSet hj
      rw [mem_pairedJoinSet_iff] at hj
      have hnot_jm : ¬ j ≤ (m : L) := fun hle ↦
        (Order.lt_infIrredSucc m.2).ne ((sup_eq_left.mpr hle).symm.trans hj.1)
      have hpred_m : Order.supIrredPred j ≤ (m : L) := by
        have hlt := Order.supIrredPred_lt hj_irr
        have hcov := Order.covBy_infIrredSucc m.2
        have hle_succ : (m : L) ⊔ Order.supIrredPred j ≤ Order.infIrredSucc (m : L) :=
          hj.1 ▸ sup_le_sup_left hlt.le (m : L)
        rcases hcov.eq_or_eq le_sup_left hle_succ with heq | heq
        · exact le_sup_right.trans heq.le
        · exact False.elim (hlt.not_ge (hj.2 heq hlt.le))
      have hinf_eq : j ⊓ (m : L) = popDown j := by
        rw [popDown_supIrred hj_irr]
        refine le_antisymm ?_ (le_inf (Order.supIrredPred_le j) hpred_m)
        exact Order.le_supIrredPred_of_lt
          (lt_of_le_of_ne inf_le_left fun heq ↦ hnot_jm (inf_eq_left.mp heq))
      symm
      apply eq_meetSemidistribRowmotion_of_maximal
      refine ⟨hinf_eq, fun z hz hmz ↦ ?_⟩
      dsimp only at hz
      by_contra hnot
      have hlt_z : (m : L) < z := lt_of_le_not_ge hmz hnot
      have hsucc_z : Order.infIrredSucc (m : L) ≤ z := Order.infIrredSucc_le_of_lt hlt_z
      have hj_z : j ≤ z := le_sup_right.trans (hj.1.le.trans hsucc_z)
      have hcontra : j = Order.supIrredPred j :=
        (inf_eq_left.mpr hj_z).symm.trans (hz.trans (popDown_supIrred hj_irr))
      exact (Order.supIrredPred_lt hj_irr).ne' hcontra
    exact ⟨j₀, hj₀, fun j hj ↦ hbij.1 ((hmap_eq j hj).trans (hmap_eq j₀ hj₀).symm)⟩
  · intro hJSD
    let _ : Order.IsSemidistributive L := ⟨⟩
    have hSD : IsSemidistrimLattice L := isSemidistrimLattice_of_isSemidistributive
    have heq : meetSemidistribRowmotion (L := L) = rowmotion hSD :=
      funext (meetSemidistribRowmotion_eq_rowmotion hSD)
    rw [heq]
    exact (rowmotion hSD).bijective

/-- Proposition 9.4 (`prop:bijective_meet_semi`): a finite bounded lattice `L` is semidistributive
if and only if it is meet-semidistributive and `meetSemidistribRowmotion` is bijective. -/
theorem isSemidistributive_iff_meetSemidistribRowmotion {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] :
    Order.IsSemidistributive L ↔
      ∃ (_ : Order.IsMeetSemidistributive L),
        Function.Bijective (meetSemidistribRowmotion (L := L)) := by
  rw [Order.isSemidistributive_iff]
  exact ⟨fun ⟨hJ, hM⟩ ↦ ⟨hM, (@bijective_meetSemidistribRowmotion_iff L _ _ _ hM).mpr hJ⟩,
    fun ⟨hM, hbij⟩ ↦ ⟨(@bijective_meetSemidistribRowmotion_iff L _ _ _ hM).mp hbij, hM⟩⟩

/-- Consequence of Proposition 9.4 (`main.tex` line 1174): a finite bounded lattice is
semidistributive if and only if it is meet-semidistributive and semidistrim. -/
theorem isSemidistributive_iff_isMeetSemidistributive_and_isSemidistrim {L : Type u} [Lattice L]
    [BoundedOrder L] [Finite L] :
    Order.IsSemidistributive L ↔ Order.IsMeetSemidistributive L ∧ IsSemidistrimLattice L := by
  rw [isSemidistributive_iff_meetSemidistribRowmotion]
  constructor
  · rintro ⟨hM, hbij⟩
    let _ : Order.IsMeetSemidistributive L := hM
    let _ : Order.IsJoinSemidistributive L := bijective_meetSemidistribRowmotion_iff.mp hbij
    let _ : Order.IsSemidistributive L := ⟨⟩
    exact ⟨hM, isSemidistrimLattice_of_isSemidistributive⟩
  · rintro ⟨hM, hSD⟩
    let _ : Order.IsMeetSemidistributive L := hM
    refine ⟨hM, ?_⟩
    have heq : meetSemidistribRowmotion (L := L) = rowmotion hSD :=
      funext (meetSemidistribRowmotion_eq_rowmotion hSD)
    rw [heq]
    exact (rowmotion hSD).bijective

/-- Proposition 9.5 (`prop:pop_label_containment`, first inclusion): for any semidistrim lattice
`L` and $x \in L$, $\mathcal{D}_L(x) \subseteq \mathcal{U}_L(\mathsf{Pop}_L^\downarrow(x))$. -/
theorem downLabels_subset_upLabels_popDown {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    downLabels hSD.isOverlappingLattice x ⊆ upLabels hSD.isOverlappingLattice (popDown x) := by
  suffices hmain : ∀ (n : ℕ) (M : Type u) [Lattice M] [BoundedOrder M] [Finite M]
      (hM : IsSemidistrimLattice M), Nat.card M ≤ n → ∀ x : M,
      downLabels hM.isOverlappingLattice x ⊆ upLabels hM.isOverlappingLattice (popDown x) from
    hmain (Nat.card L) L hSD le_rfl x
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ hcard _
    have hpos : 0 < Nat.card M := Nat.card_pos
    omega
  | succ n ih =>
    intro M _ _ _ hM hcard x
    set u := popDown x
    by_cases hfull : u = ⊥ ∧ x = ⊤
    · obtain ⟨_, rfl⟩ := hfull
      have hr : rowmotion hM ⊤ = popDown (⊤ : M) := by
        rw [popDown_eq_inf_rowmotion hM ⊤, top_inf_eq]
      change downLabels hM.isOverlappingLattice ⊤ ⊆ upLabels hM.isOverlappingLattice (popDown ⊤)
      rw [← hr, upLabels_rowmotion]
    · let _ : Fact (u ≤ x) := ⟨popDown_le x⟩
      let I := Set.Icc u x
      let _ : Fintype M := Fintype.ofFinite M
      let _ : Fintype I := Fintype.ofFinite _
      have hcardI : Nat.card I ≤ n := by
        have hlt : Fintype.card I < Fintype.card M := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          by_cases hu : u = ⊥
          · have hx_ne : x ≠ ⊤ := fun htop ↦ hfull ⟨hu, htop⟩
            obtain ⟨⟨y, _, hyx⟩, hy_top⟩ := hsurj ⊤
            exact hx_ne (top_le_iff.mp (hy_top ▸ hyx))
          · obtain ⟨⟨y, huy, _⟩, hy_bot⟩ := hsurj ⊥
            exact hu (le_bot_iff.mp (hy_bot ▸ huy))
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        omega
      let hSD_I := hM.icc u x
      have htop_I : ((⊤ : I) : M) = x := rfl
      have hbot_I : ((⊥ : I) : M) = u := rfl
      have hpop_top_I : popDown (⊤ : I) = (⊥ : I) := by
        apply Subtype.ext
        rw [hbot_I]
        refine le_antisymm ?_ ?_
        · rw [le_popDown_iff]
          refine ⟨Subtype.coe_le_coe.mpr (popDown_le (⊤ : I)), fun y hyx ↦ ?_⟩
          let y_I : I := ⟨y, ⟨popDown_le_of_covBy hyx, hyx.le⟩⟩
          have hcov_I : y_I ⋖ (⊤ : I) := icc_covBy_iff.mpr hyx
          exact Subtype.coe_le_coe.mpr (popDown_le_of_covBy hcov_I)
        · exact (popDown (⊤ : I)).2.1
      have hsub_I := ih I hSD_I hcardI (⊤ : I)
      rw [hpop_top_I] at hsub_I
      intro j hj
      obtain ⟨y, hyx, hym, hjx⟩ := mem_downLabels_iff.mp hj
      have hj_lbl : coverLabel hM.isOverlappingLattice hyx = j :=
        (coverLabel_eq_iff hM.isOverlappingLattice hyx j).mpr ⟨hym, hjx⟩
      let y_I : I := ⟨y, ⟨popDown_le_of_covBy hyx, hyx.le⟩⟩
      have hcov_I : y_I ⋖ (⊤ : I) := icc_covBy_iff.mpr hyx
      obtain ⟨hj_mem_int, hlbl_I⟩ := coverLabel_icc_eq hM u x hcov_I
      have hα_in_D : alphaIccEquiv hM u x
          ⟨coverLabel hM.isOverlappingLattice hyx, hj_mem_int⟩ ∈
          downLabels hSD_I.isOverlappingLattice (⊤ : I) :=
        hlbl_I ▸ coverLabel_mem_downLabels hSD_I.isOverlappingLattice hcov_I
      have hα_in_U := hsub_I hα_in_D
      obtain ⟨z_I, hbz_I, hbm_I, hjz_I⟩ := mem_upLabels_iff.mp hα_in_U
      have hlbl_zI : coverLabel hSD_I.isOverlappingLattice hbz_I =
          alphaIccEquiv hM u x ⟨coverLabel hM.isOverlappingLattice hyx, hj_mem_int⟩ :=
        (coverLabel_eq_iff hSD_I.isOverlappingLattice hbz_I _).mpr ⟨hbm_I, hjz_I⟩
      obtain ⟨hj'_mem, hlbl_zI'⟩ := coverLabel_icc_eq hM u x hbz_I
      have hα_eq := hlbl_zI'.symm.trans hlbl_zI
      have hj'_eq : coverLabel hM.isOverlappingLattice (icc_covBy_iff.mp hbz_I) = j :=
        (congrArg Subtype.val ((alphaIccEquiv hM u x).injective hα_eq)).trans hj_lbl
      exact hj'_eq ▸ coverLabel_mem_upLabels hM.isOverlappingLattice (icc_covBy_iff.mp hbz_I)

/-- Proposition 9.5 (`prop:pop_label_containment`, second inclusion): for any semidistrim lattice
`L` and $x \in L$, $\mathcal{U}_L(x) \subseteq \mathcal{D}_L(\mathsf{Pop}_L^\uparrow(x))$. -/
theorem upLabels_subset_downLabels_popUp {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    upLabels hSD.isOverlappingLattice x ⊆ downLabels hSD.isOverlappingLattice (popUp x) := by
  intro j hj
  let hSDd := isSemidistrimLattice_orderDual hSD
  let jd := dualJoinIrredEquiv hSD.isUniquelyPairedLattice j
  have hjd_D : jd ∈ downLabels hSDd.isOverlappingLattice (OrderDual.toDual x) :=
    (mem_downLabels_orderDual_iff hSD.isOverlappingLattice x j).mpr hj
  have hjd_U := downLabels_subset_upLabels_popDown hSDd (OrderDual.toDual x) hjd_D
  rw [popDown_toDual] at hjd_U
  exact (mem_upLabels_orderDual_iff hSD.isOverlappingLattice (popUp x) j).mp hjd_U

end MaximalityAndContainment

/-! ### 3. Popping Pairs and Independent Dominating Sets (Section 9.2) -/

section PoppingPairsAndDomination

/-- Definition 9.6 (`popping_pair`): a pair $(x, y) \in L \times L$ is a **popping pair** if
$\mathsf{Pop}_L^\uparrow(x) = y$ and $\mathsf{Pop}_L^\downarrow(y) = x$. -/
def IsPoppingPair {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x y : L) : Prop :=
  popUp x = y ∧ popDown y = x

theorem isPoppingPair_def {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] (x y : L) :
    IsPoppingPair x y ↔ popUp x = y ∧ popDown y = x := Iff.rfl

/-- Lemma 9.7 (`lem:easy_popping_pairs`, first equivalence): in a semidistrim lattice `L`,
$(x, y)$ is a popping pair if and only if $x \le y$ and $\mathcal{U}_L(x) = \mathcal{D}_L(y)$. -/
theorem isPoppingPair_iff_upLabels_eq_downLabels {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) {x y : L} :
    IsPoppingPair x y ↔
      x ≤ y ∧ upLabels hSD.isOverlappingLattice x = downLabels hSD.isOverlappingLattice y := by
  constructor
  · rintro ⟨rfl, hx⟩
    refine ⟨le_popUp x, le_antisymm (upLabels_subset_downLabels_popUp hSD x) ?_⟩
    have hsub := downLabels_subset_upLabels_popDown hSD (popUp x)
    rwa [hx] at hsub
  · rintro ⟨hxy, hUD⟩
    refine ⟨?_, ?_⟩
    · rw [popUp_eq_sup_joinOfIrredSet hSD x, hUD, sup_downLabels_eq, sup_eq_right.mpr hxy]
    · rw [popDown_eq_inf_meetOfPairedIrredSet hSD y, ← hUD, inf_uniquePairing_upLabels_eq,
        inf_eq_right.mpr hxy]

/-- Lemma 9.7 (`lem:easy_popping_pairs`, second equivalence): in a semidistrim lattice `L`,
$(x, y)$ is a popping pair if and only if $x \le y$ and $\mathsf{row}_L(y) = x$. -/
theorem isPoppingPair_iff_rowmotion {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) {x y : L} :
    IsPoppingPair x y ↔ x ≤ y ∧ rowmotion hSD y = x := by
  rw [isPoppingPair_iff_upLabels_eq_downLabels hSD, rowmotion_eq_iff]

/-- Proposition 9.8 (`prop:popping_pairs_images`, first characterization): in a semidistrim lattice
`L`, $z \in \mathsf{Pop}_L^\downarrow(L)$ if and only if there exists $y \in L$ such that $(z, y)$
is a popping pair. -/
theorem mem_range_popDown_iff_exists_isPoppingPair {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (z : L) :
    z ∈ Set.range (popDown (L := L)) ↔ ∃ y : L, IsPoppingPair z y := by
  constructor
  · rintro ⟨x, rfl⟩
    let y := (rowmotion hSD).symm (popDown x)
    refine ⟨y, (isPoppingPair_iff_rowmotion hSD).mpr ⟨?_, Equiv.apply_symm_apply _ _⟩⟩
    have hxy : x ≤ y := by
      rw [← sup_downLabels_eq hSD.isOverlappingLattice x]
      change _ ≤ (rowmotion hSD).symm (popDown x)
      rw [rowmotion_symm_eq_joinOfIrredSet_upLabels]
      exact joinOfIrredSet_le_iff.mpr fun j hj ↦
        le_joinOfIrredSet (downLabels_subset_upLabels_popDown hSD x hj)
    exact (popDown_le x).trans hxy
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

/-- Proposition 9.8 (`prop:popping_pairs_images`, second characterization): in a semidistrim
lattice `L`, $z \in \mathsf{Pop}_L^\uparrow(L)$ if and only if there exists $x \in L$ such that
$(x, z)$ is a popping pair. -/
theorem mem_range_popUp_iff_exists_isPoppingPair {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (z : L) :
    z ∈ Set.range (popUp (L := L)) ↔ ∃ x : L, IsPoppingPair x z := by
  constructor
  · rintro ⟨x, rfl⟩
    have hmem : OrderDual.toDual (popUp x) ∈ Set.range (popDown (L := Lᵒᵈ)) :=
      ⟨OrderDual.toDual x, popDown_toDual x⟩
    obtain ⟨yd, hpp⟩ :=
      (mem_range_popDown_iff_exists_isPoppingPair (isSemidistrimLattice_orderDual hSD) _).mp hmem
    obtain ⟨y, rfl⟩ := OrderDual.toDual.surjective yd
    refine ⟨y, ?_, ?_⟩
    · have h2 := hpp.2
      rw [popDown_toDual] at h2
      exact OrderDual.toDual.injective h2
    · have h1 := hpp.1
      rw [popUp_toDual] at h1
      exact OrderDual.toDual.injective h1
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx⟩

/-- Remark 9.9 (`rem:stabilize`, downward stabilization): for every $z \in L$ in a semidistrim
lattice, $\mathsf{Pop}_L^\downarrow(\mathsf{Pop}_L^\uparrow(\mathsf{Pop}_L^\downarrow(z))) =
\mathsf{Pop}_L^\downarrow(z)$ (`x_2 = x_1`). -/
theorem popDown_popUp_popDown {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (z : L) :
    popDown (popUp (popDown z)) = popDown z := by
  obtain ⟨y, hy1, hy2⟩ :=
    (mem_range_popDown_iff_exists_isPoppingPair hSD (popDown z)).mp ⟨z, rfl⟩
  rwa [hy1]

/-- Remark 9.9 (`rem:stabilize`, upward stabilization): for every $z \in L$ in a semidistrim
lattice, $\mathsf{Pop}_L^\uparrow(\mathsf{Pop}_L^\downarrow(\mathsf{Pop}_L^\uparrow(z))) =
\mathsf{Pop}_L^\uparrow(z)$ (hence `y_2 = y_1` in the alternating chain). -/
theorem popUp_popDown_popUp {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (z : L) :
    popUp (popDown (popUp z)) = popUp z := by
  obtain ⟨x, hx1, hx2⟩ :=
    (mem_range_popUp_iff_exists_isPoppingPair hSD (popUp z)).mp ⟨z, rfl⟩
  rwa [hx2]

/-- Canonical bijection between popping pairs of `L` and
$\{x \in L : \mathsf{row}_L(x) \le x\}$. -/
noncomputable def poppingPairsEquivRowmotionLe {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    {p : L × L // IsPoppingPair p.1 p.2} ≃ {x : L // rowmotion hSD x ≤ x} where
  toFun p := ⟨p.1.2, by
    obtain ⟨hxy, hr⟩ := (isPoppingPair_iff_rowmotion hSD).mp p.2
    exact hr.le.trans hxy⟩
  invFun x := ⟨(rowmotion hSD x.1, x.1), (isPoppingPair_iff_rowmotion hSD).mpr ⟨x.2, rfl⟩⟩
  left_inv p := by
    obtain ⟨_, hr⟩ := (isPoppingPair_iff_rowmotion hSD).mp p.2
    exact Subtype.ext (Prod.ext hr rfl)
  right_inv _ := rfl

@[simp]
theorem coe_poppingPairsEquivRowmotionLe_apply {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (p : {p : L × L // IsPoppingPair p.1 p.2}) :
    ((poppingPairsEquivRowmotionLe hSD) p).1 = p.1.2 := by rfl

/-- Canonical bijection between popping pairs of `L` and $\mathsf{Pop}_L^\downarrow(L)$. -/
noncomputable def poppingPairsEquivRangePopDown {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) :
    {p : L × L // IsPoppingPair p.1 p.2} ≃ Set.range (popDown (L := L)) where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2.2⟩⟩
  invFun z := ⟨(z.1, popUp z.1), ⟨rfl, by
    obtain ⟨w, hw⟩ := z.2
    dsimp only
    rw [← hw]
    exact popDown_popUp_popDown hSD w⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.1)
  right_inv _ := rfl

@[simp]
theorem coe_poppingPairsEquivRangePopDown_symm {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (z : Set.range (popDown (L := L))) :
    ((poppingPairsEquivRangePopDown hSD).symm z).1 = (z.1, popUp z.1) := by rfl

/-- Canonical bijection between popping pairs of `L` and $\mathsf{Pop}_L^\uparrow(L)$. -/
noncomputable def poppingPairsEquivRangePopUp {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) :
    {p : L × L // IsPoppingPair p.1 p.2} ≃ Set.range (popUp (L := L)) where
  toFun p := ⟨p.1.2, ⟨p.1.1, p.2.1⟩⟩
  invFun z := ⟨(popDown z.1, z.1), ⟨by
    obtain ⟨w, hw⟩ := z.2
    dsimp only
    rw [← hw]
    exact popUp_popDown_popUp hSD w, rfl⟩⟩
  left_inv p := Subtype.ext (Prod.ext p.2.2 rfl)
  right_inv _ := rfl

@[simp]
theorem coe_poppingPairsEquivRangePopUp_apply {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (p : {p : L × L // IsPoppingPair p.1 p.2}) :
    ((poppingPairsEquivRangePopUp hSD) p).1 = p.1.2 := by rfl

@[simp]
theorem coe_poppingPairsEquivRangePopUp_symm {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (z : Set.range (popUp (L := L))) :
    ((poppingPairsEquivRangePopUp hSD).symm z).1 = (popDown z.1, z.1) := by rfl

/-- Corollary 9.10 (`cor:equalities`): in any semidistrim lattice `L`,
$|\{x \in L : \mathsf{row}_L(x) \le x\}| = |\mathsf{Pop}_L^\downarrow(L)| =
|\mathsf{Pop}_L^\uparrow(L)|$. -/
theorem card_rowmotion_le_eq_card_range_popDown {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) :
    Nat.card {x : L // rowmotion hSD x ≤ x} = Nat.card (Set.range (popDown (L := L))) ∧
      Nat.card (Set.range (popDown (L := L))) = Nat.card (Set.range (popUp (L := L))) :=
  ⟨Nat.card_congr ((poppingPairsEquivRowmotionLe hSD).symm.trans
      (poppingPairsEquivRangePopDown hSD)),
    Nat.card_congr ((poppingPairsEquivRangePopDown hSD).symm.trans
      (poppingPairsEquivRangePopUp hSD))⟩

/-- Lemma 9.12 (`lem:below_row`): in a semidistrim lattice `L`, if
$j \in \mathcal{U}_L(\mathsf{Pop}_L^\downarrow(x)) \setminus \mathcal{D}_L(x)$, then
$j \le \mathsf{row}_L(x)$. -/
theorem le_rowmotion_of_mem_upLabels_popDown_sdiff_downLabels {L : Type u} [Lattice L]
    [BoundedOrder L] [Finite L] (hSD : IsSemidistrimLattice L) {x : L} {j : JoinIrred L}
    (hj : j ∈ upLabels hSD.isOverlappingLattice (popDown x) \
      downLabels hSD.isOverlappingLattice x) :
    (j : L) ≤ rowmotion hSD x := by
  obtain ⟨hj_U, hj_not_D⟩ := hj
  rw [rowmotion_eq_meetOfPairedIrredSet_downLabels, le_meetOfPairedIrredSet_iff]
  intro j' hj'_D
  have hj'_U : j' ∈ upLabels hSD.isOverlappingLattice (popDown x) :=
    downLabels_subset_upLabels_popDown hSD x hj'_D
  have hne : j ≠ j' := fun h_eq ↦ hj_not_D (h_eq ▸ hj'_D)
  by_contra hnot
  have hadj : (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj j j' :=
    (galoisSimpleGraph_adj hSD.isUniquelyPairedLattice j j').mpr
      (Or.inl ((galoisGraph_adj hSD.isUniquelyPairedLattice j j').mpr ⟨hnot, hne⟩))
  exact hSD.upLabels_isIndepSet (popDown x) hj_U hj'_U hne hadj

/-- An **independent dominating set** of an undirected simple graph `G` is a subset $I$ of vertices
that is both independent (`G.IsIndepSet I`) and dominating (`G.IsDominatingSet I`)
(Section 9.2, preceding Lemma 9.12). -/
def IsIndepDominatingSet {V : Type*} (G : SimpleGraph V) (I : Set V) : Prop :=
  G.IsIndepSet I ∧ G.IsDominatingSet I

theorem isIndepDominatingSet_def {V : Type*} (G : SimpleGraph V) (I : Set V) :
    IsIndepDominatingSet G I ↔ G.IsIndepSet I ∧ G.IsDominatingSet I := Iff.rfl

/-- Theorem 9.13 (`thm:ind_dom`, elementwise characterization): in a semidistrim lattice `L`, for
every $x \in L$, $\mathsf{row}_L(x) \le x$ if and only if $\mathcal{D}_L(x)$ is an independent
dominating set of the undirected Galois graph $\widetilde{G}_L$. -/
theorem rowmotion_le_iff_isIndepDominatingSet {L : Type u} [Lattice L] [BoundedOrder L] [Finite L]
    (hSD : IsSemidistrimLattice L) (x : L) :
    rowmotion hSD x ≤ x ↔
      IsIndepDominatingSet (galoisSimpleGraph hSD.isUniquelyPairedLattice)
        (downLabels hSD.isOverlappingLattice x) := by
  let hL := hSD.isUniquelyPairedLattice
  let hOver := hSD.isOverlappingLattice
  let D := downLabels hOver x
  rw [isIndepDominatingSet_def, and_iff_right (hSD.downLabels_isIndepSet x),
    SimpleGraph.isDominatingSet_iff]
  have hno_nbr_iff : ∀ j : JoinIrred L, j ∉ D →
      ((∀ j' ∈ D, ¬ (galoisSimpleGraph hL).Adj j j') ↔
        (j : L) ≤ rowmotion hSD x ∧ x ≤ (uniquePairing hL j : L)) := by
    intro j hj_not
    have hx_iff : x ≤ (uniquePairing hL j : L) ↔
        ∀ j' ∈ D, (j' : L) ≤ (uniquePairing hL j : L) := by
      conv_lhs => rw [← sup_downLabels_eq hOver x]
      exact joinOfIrredSet_le_iff
    rw [rowmotion_eq_meetOfPairedIrredSet_downLabels hSD x, le_meetOfPairedIrredSet_iff, hx_iff]
    constructor
    · intro hno
      refine ⟨fun j' hj' ↦ ?_, fun j' hj' ↦ ?_⟩
      · by_contra hnot
        have hne : j ≠ j' := fun heq ↦ hj_not (heq ▸ hj')
        exact hno j' hj' ((galoisSimpleGraph_adj hL j j').mpr
          (Or.inl ((galoisGraph_adj hL j j').mpr ⟨hnot, hne⟩)))
      · by_contra hnot
        have hne : j' ≠ j := fun heq ↦ hj_not (heq.symm ▸ hj')
        exact hno j' hj' ((galoisSimpleGraph_adj hL j j').mpr
          (Or.inr ((galoisGraph_adj hL j' j).mpr ⟨hnot, hne⟩)))
    · rintro ⟨h1, h2⟩ j' hj' hadj
      rw [galoisSimpleGraph_adj, galoisGraph_adj, galoisGraph_adj] at hadj
      rcases hadj with ⟨hn, _⟩ | ⟨hn, _⟩
      · exact hn (h1 j' hj')
      · exact hn (h2 j' hj')
  constructor
  · intro hrx j hj_not
    by_contra! hno
    obtain ⟨hj_r, hx_m⟩ := (hno_nbr_iff j hj_not).mp hno
    exact (uniquePairing_isLatticePairing hL).not_le j (hj_r.trans (hrx.trans hx_m))
  · intro hdom
    by_contra hnot_rx
    let v := popUp (popDown x)
    have hpp : IsPoppingPair (popDown x) v := ⟨rfl, popDown_popUp_popDown hSD x⟩
    obtain ⟨_, hUD⟩ := (isPoppingPair_iff_upLabels_eq_downLabels hSD).mp hpp
    obtain ⟨_, hrv⟩ := (isPoppingPair_iff_rowmotion hSD).mp hpp
    have hD_sub_Dv : D ⊆ downLabels hOver v :=
      (downLabels_subset_upLabels_popDown hSD x).trans
        (upLabels_subset_downLabels_popUp hSD (popDown x))
    have hxv : x ≤ v := by
      rw [← sup_downLabels_eq hOver x, ← sup_downLabels_eq hOver v]
      exact joinOfIrredSet_le_iff.mpr fun j hj ↦ le_joinOfIrredSet (hD_sub_Dv hj)
    have hx_ne_v : x ≠ v := fun h_eq ↦ by
      rw [← h_eq] at hrv
      exact hnot_rx (hrv.le.trans (popDown_le x))
    obtain ⟨y, hxy, hyv⟩ := exists_le_covBy_of_lt (lt_of_le_of_ne hxv hx_ne_v)
    let j := coverLabel hOver hyv
    have hj_U : j ∈ upLabels hOver (popDown x) :=
      hUD.symm ▸ coverLabel_mem_downLabels hOver hyv
    have hx_m : x ≤ (uniquePairing hL j : L) :=
      hxy.trans (coverLabel_spec hOver hyv).1
    have hj_not_D : j ∉ D := fun hj_D ↦
      (uniquePairing_isLatticePairing hL).not_le j
        ((mem_lowerJoinIrreds_iff.mp (downLabels_subset_lowerJoinIrreds hOver x hj_D)).trans hx_m)
    have hj_r : (j : L) ≤ rowmotion hSD x :=
      le_rowmotion_of_mem_upLabels_popDown_sdiff_downLabels hSD ⟨hj_U, hj_not_D⟩
    obtain ⟨j', hj'_D, hadj⟩ := hdom j hj_not_D
    exact (hno_nbr_iff j hj_not_D).mpr ⟨hj_r, hx_m⟩ j' hj'_D hadj

/-- Canonical bijection between $\{x \in L : \mathsf{row}_L(x) \le x\}$ and
$\mathrm{Ind}^{\mathrm{dom}}(\widetilde{G}_L)$ via $\mathcal{D}_L$. -/
noncomputable def rowmotionLeEquivIndepDominating {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) :
    {x : L // rowmotion hSD x ≤ x} ≃
      {I : Set (JoinIrred L) //
        IsIndepDominatingSet (galoisSimpleGraph hSD.isUniquelyPairedLattice) I} where
  toFun x := ⟨(downLabelsIndepEquiv hSD x.1).1, by
    rw [coe_downLabelsIndepEquiv]
    exact (rowmotion_le_iff_isIndepDominatingSet hSD x.1).mp x.2⟩
  invFun I :=
    let x := (downLabelsIndepEquiv hSD).symm ⟨I.1, I.2.1⟩
    ⟨x, (rowmotion_le_iff_isIndepDominatingSet hSD x).mpr (by
      have heq : downLabels hSD.isOverlappingLattice x = I.1 :=
        (coe_downLabelsIndepEquiv hSD x).symm.trans
          (congrArg Subtype.val ((downLabelsIndepEquiv hSD).apply_symm_apply ⟨I.1, I.2.1⟩))
      exact heq ▸ I.2)⟩
  left_inv x := Subtype.ext ((downLabelsIndepEquiv hSD).symm_apply_apply x.1)
  right_inv I := Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val ((downLabelsIndepEquiv hSD).apply_symm_apply ⟨I.1, I.2.1⟩))

@[simp]
theorem coe_rowmotionLeEquivIndepDominating_apply {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) (x : {x : L // rowmotion hSD x ≤ x}) :
    ((rowmotionLeEquivIndepDominating hSD) x).1 = downLabels hSD.isOverlappingLattice x.1 :=
  coe_downLabelsIndepEquiv hSD x.1

/-- Theorem 9.13 (`thm:ind_dom`, four-way cardinality identity): in any semidistrim lattice `L`,
$|\{x \in L : \mathsf{row}_L(x) \le x\}| = |\mathsf{Pop}_L^\downarrow(L)| =
|\mathsf{Pop}_L^\uparrow(L)| = |\mathrm{Ind}^{\mathrm{dom}}(\widetilde{G}_L)|$. -/
theorem card_rowmotion_le_eq_card_indepDominating {L : Type u} [Lattice L] [BoundedOrder L]
    [Finite L] (hSD : IsSemidistrimLattice L) :
    Nat.card {x : L // rowmotion hSD x ≤ x} = Nat.card (Set.range (popDown (L := L))) ∧
      Nat.card (Set.range (popDown (L := L))) = Nat.card (Set.range (popUp (L := L))) ∧
      Nat.card (Set.range (popUp (L := L))) =
        Nat.card {I : Set (JoinIrred L) //
          IsIndepDominatingSet (galoisSimpleGraph hSD.isUniquelyPairedLattice) I} := by
  obtain ⟨h1, h2⟩ := card_rowmotion_le_eq_card_range_popDown hSD
  refine ⟨h1, h2, ?_⟩
  rw [← h2, ← h1]
  exact Nat.card_congr (rowmotionLeEquivIndepDominating hSD)

end PoppingPairsAndDomination

end Papers.arxiv_2111_08122
