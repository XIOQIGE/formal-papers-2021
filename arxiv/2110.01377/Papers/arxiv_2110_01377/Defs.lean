module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Linearly ordered coarse
   spaces", arXiv:2110.01377 (v1), https://arxiv.org/abs/2110.01377. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Coarse.Hyperballean
public import Mathlib.Topology.Order.Bornology

import Mathlib.Topology.Bornology.Real
import Mathlib.Topology.Instances.Int

/-!
# Linearly Ordered Coarse Spaces: Order Compatibility, Local Convexity, and Interval Bases

This module formalizes, under standard Lean axioms, the foundational definitions, Theorem 1, the
two-element minimum selector, boundedness of closed intervals, the closed-interval base of the
order bornology, and Example 1 from Sections 1 and 2 of Igor Protasov, *Linearly ordered coarse
spaces* (`arXiv:2110.01377v1`).

Given a coarse space `X` equipped with a linear order, we define discrete coarse spaces
(`Papers.arxiv_2110_01377.IsDiscrete`) and prove their identification with bornological coarse
spaces `CoarseSpace.ofBornology`, formalize the unordered-interval convexity characterization
together with real-line counterexamples to the unguarded literal wording, define the three
order-compatibility conditions (`IsOrderCompatibleLeft`, `IsOrderCompatibleRight`,
`IsOrderCompatibleBoth`), prove their equivalence (`isOrderCompatible_tfae`), and package linearly
ordered coarse spaces via `IsOrderCompatible`. We then define local convexity (`IsLocallyConvex`)
and interval bases (`HasIntervalBase` and `HasGeneralIntervalBase`), prove Theorem 1
(`isOrderCompatible_iff_isLocallyConvex`), establish that `min` on two-element subsets is a
2-selector (`isSelector_twoSelectorMin`) and that closed intervals are bounded in connected
linearly ordered coarse spaces (`isBounded_Icc_of_isOrderCompatible`), verify that closed intervals
form a bornology base for `@orderBornology X _ _` (`isBase_Icc_orderBornology`), and construct
Example 1 (`minLocallyConvexCoarse`), the discrete coarse structure `↓ℰ_≤` associated with
`@orderBornology X _ _`.

## Main declarations

- `Papers.arxiv_2110_01377.IsDiscrete`, `Papers.arxiv_2110_01377.isDiscrete_iff_eq_ofBornology`.
- `Papers.arxiv_2110_01377.ordConnected_iff_exists_uIcc_subset`,
  `Papers.arxiv_2110_01377.ordConnected_singleton_not_forall_univ_real`,
  `Papers.arxiv_2110_01377.not_ordConnected_pair_exists_Icc_subset_real`.
- `Papers.arxiv_2110_01377.IsOrderCompatibleLeft`,
  `Papers.arxiv_2110_01377.IsOrderCompatibleRight`,
  `Papers.arxiv_2110_01377.IsOrderCompatibleBoth`,
  `Papers.arxiv_2110_01377.isOrderCompatible_tfae`,
  `Papers.arxiv_2110_01377.IsOrderCompatible`.
- `Papers.arxiv_2110_01377.IsLocallyConvex`, `Papers.arxiv_2110_01377.IsOrderInterval`,
  `Papers.arxiv_2110_01377.HasIntervalBase`, `Papers.arxiv_2110_01377.HasGeneralIntervalBase`,
  `Papers.arxiv_2110_01377.isOrderCompatible_iff_isLocallyConvex`.
- `Papers.arxiv_2110_01377.twoSelectorMin`,
  `Papers.arxiv_2110_01377.isSelector_twoSelectorMin`,
  `Papers.arxiv_2110_01377.isBounded_Icc_of_isOrderCompatible`.
- `Papers.arxiv_2110_01377.isBase_Icc_orderBornology`,
  `Papers.arxiv_2110_01377.minLocallyConvexCoarse`,
  `Papers.arxiv_2110_01377.isDiscrete_minLocallyConvexCoarse`,
  `Papers.arxiv_2110_01377.hasIntervalBase_minLocallyConvexCoarse`,
  `Papers.arxiv_2110_01377.minLocallyConvexCoarse_le_of_isCompatibleBornology`.

## Source correspondence

- Section 1, discrete coarse spaces (`main.tex`, lines 177–182): `IsDiscrete`,
  `isDiscrete_iff_forall_subset_singleton`, `isDiscrete_iff_eq_ofBornology`,
  `isDiscrete_ofBornology`.
- Section 2, order compatibility and three equivalent formulations (`main.tex`, lines 189–224):
  `IsOrderCompatibleLeft`, `IsOrderCompatibleRight`, `IsOrderCompatibleBoth`,
  `isOrderCompatible_tfae`, `IsOrderCompatible`.
- Section 2, 2-selector `min` and boundedness of closed intervals (`main.tex`, lines 225–228):
  `twoSelectorMin`, `isSelector_twoSelectorMin`, `isBounded_Icc_of_isOrderCompatible`.
- Section 2, convexity, local convexity, Theorem 1, and interval bases (`main.tex`, lines
  231–264, 299–304): `ordConnected_iff_exists_uIcc_subset`,
  `ordConnected_singleton_not_forall_univ_real`, `not_ordConnected_pair_exists_Icc_subset_real`,
  `IsLocallyConvex`, `IsOrderInterval`, `HasIntervalBase`, `HasGeneralIntervalBase`,
  `hasIntervalBase_implies_hasGeneralIntervalBase`,
  `hasGeneralIntervalBase_implies_isLocallyConvex`,
  `hasIntervalBase_implies_isLocallyConvex`, `hasIntervalBase_ofPseudoMetricSpace_real`,
  `IsOrderCompatible.exists_symm_refl_ordConnected`, `isOrderCompatible_iff_isLocallyConvex`.
- Section 2, interval bornology and Example 1 (`main.tex`, lines 266–282):
  `isBase_Icc_orderBornology`, `minLocallyConvexCoarse`, `isConnected_minLocallyConvexCoarse`,
  `isCompatibleBornology_minLocallyConvexCoarse`, `isDiscrete_minLocallyConvexCoarse`,
  `hasIntervalBase_minLocallyConvexCoarse`, `isLocallyConvex_minLocallyConvexCoarse`,
  `isOrderCompatible_minLocallyConvexCoarse`, `minLocallyConvexCoarse_le_of_isCompatibleBornology`,
  `minLocallyConvexCoarse_lt_ofPseudoMetricSpace_real`.

## Formalization Notes

- Section 2 (`main.tex`, line 231, `arXiv:2110.01377v1`) writes that a subset `Y ⊆ X` is convex
  iff there exists `x ∈ Y` with `[x, y] ⊆ Y` for each `y ∈ X`. Quantifying over `y ∈ X` fails for
  `Y = {0} ⊆ ℝ` (`ordConnected_singleton_not_forall_univ_real`), and using the directed interval
  `Set.Icc x y` in place of `Set.uIcc x y` fails for `Y = {0, 2} ⊆ ℝ`
  (`not_ordConnected_pair_exists_Icc_subset_real`); repaired for nonempty `Y` via `y ∈ Y` and
  `Set.uIcc x y` in `ordConnected_iff_exists_uIcc_subset`.
-/

public section

namespace Papers.arxiv_2110_01377

open CoarseSpace Set
open scoped SetRel

/-! ### 1. Discrete Coarse Spaces (`X_ℬ`) -/

section DiscreteCoarseSpaces

/-- A connected coarse space `X` is **discrete** if for every reflexive controlled entourage `E`,
there exists a coarsely bounded subset `B` such that `E.image {x} = {x}` for all `x ∉ B`. -/
def IsDiscrete (X : Type*) [CoarseSpace X] : Prop :=
  IsConnected X ∧ ∀ ⦃E : SetRel X X⦄, IsControlled E → E.IsRefl →
    ∃ B : Set X, IsBounded B ∧ ∀ x ∉ B, E.image {x} = {x}

/-- Definitional unfolding of `IsDiscrete`. -/
theorem isDiscrete_def (X : Type*) [CoarseSpace X] :
    IsDiscrete X ↔
      IsConnected X ∧ ∀ ⦃E : SetRel X X⦄, IsControlled E → E.IsRefl →
        ∃ B : Set X, IsBounded B ∧ ∀ x ∉ B, E.image {x} = {x} :=
  .rfl

private lemma mem_image_singleton_iff {X : Type*} {E : SetRel X X} {x y : X} :
    y ∈ E.image {x} ↔ (x, y) ∈ E := by
  simp [SetRel.mem_image]

/-- Characterization of `IsDiscrete X` without assuming reflexivity on `E`: for every controlled
`E`, there exists a bounded `B` outside which `E.image {x} ⊆ {x}`. -/
theorem isDiscrete_iff_forall_subset_singleton {X : Type*} [CoarseSpace X] :
    IsDiscrete X ↔
      IsConnected X ∧ ∀ ⦃E : SetRel X X⦄, IsControlled E →
        ∃ B : Set X, IsBounded B ∧ ∀ x ∉ B, E.image {x} ⊆ {x} := by
  refine ⟨fun ⟨hconn, hdisc⟩ ↦ ⟨hconn, fun E hE ↦ ?_⟩,
    fun ⟨hconn, hsub⟩ ↦ ⟨hconn, fun E hE hr ↦ ?_⟩⟩
  · obtain ⟨B, hB, hBx⟩ := hdisc (hE.union isControlled_id)
      ⟨fun _ ↦ Or.inr rfl⟩
    refine ⟨B, hB, fun x hx y hy ↦ ?_⟩
    have hy' : y ∈ (E ∪ SetRel.id).image {x} :=
      mem_image_singleton_iff.mpr (Or.inl (mem_image_singleton_iff.mp hy))
    rw [hBx x hx] at hy'
    exact hy'
  · obtain ⟨B, hB, hBx⟩ := hsub hE
    refine ⟨B, hB, fun x hx ↦ Subset.antisymm (hBx x hx) ?_⟩
    intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact mem_image_singleton_iff.mpr (hr.refl y)

/-- A coarse space `X` is discrete if and only if it is connected and coincides with
`@CoarseSpace.ofBornology X (CoarseSpace.toBornology X)`. -/
theorem isDiscrete_iff_eq_ofBornology (X : Type*) [c : CoarseSpace X] :
    IsDiscrete X ↔ c = @ofBornology X (toBornology X) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hconn, hdisc⟩ := isDiscrete_iff_forall_subset_singleton.mp h
    refine CoarseSpace.ext fun E ↦ ⟨fun hE ↦ ?_, fun hE ↦ ?_⟩
    · obtain ⟨B, hB, hBx⟩ := hdisc (hE.symm_refl_superset)
      have hB_born : @Bornology.IsBounded X (toBornology X) B :=
        isBounded_toBornology_iff.mpr hB
      refine (@isControlled_ofBornology_iff X (toBornology X) E).mpr ⟨B, hB_born, ?_⟩
      rintro ⟨x, y⟩ hxy
      by_cases hx : x ∈ B
      · by_cases hy : y ∈ B
        · exact Or.inr ⟨hx, hy⟩
        · have hxy_inv : x ∈ (SetRel.id ∪ E ∪ E.inv).image {y} :=
            mem_image_singleton_iff.mpr (Or.inr hxy)
          have hxeqy : x = y := hBx y hy hxy_inv
          exact Or.inl hxeqy
      · have hxy' : y ∈ (SetRel.id ∪ E ∪ E.inv).image {x} :=
          mem_image_singleton_iff.mpr (Or.inl (Or.inr hxy))
        have hyeqx : y = x := hBx x hx hxy'
        exact Or.inl hyeqx.symm
    · obtain ⟨B, hB, hsub⟩ := (@isControlled_ofBornology_iff X (toBornology X) E).mp hE
      have hB_coarse : IsBounded B := isBounded_toBornology_iff.mp hB
      have hB_small : IsSmall B := (@isBounded_iff_isSmall X c hconn B).mp hB_coarse
      exact (isControlled_id.union hB_small).mono hsub
  · refine isDiscrete_iff_forall_subset_singleton.mpr ⟨?_, fun E hE ↦ ?_⟩
    · rw [h]
      exact @isConnected_ofBornology X (toBornology X)
    · rw [h, @isControlled_ofBornology_iff X (toBornology X) E] at hE
      obtain ⟨B, hB, hsub⟩ := hE
      refine ⟨B, isBounded_toBornology_iff.mp hB, fun x hx y hy ↦ ?_⟩
      rw [mem_image_singleton_iff] at hy
      rcases hsub hy with h_id | h_prod
      · exact (SetRel.mem_id.mp h_id).symm
      · exact False.elim (hx h_prod.1)

/-- Every bornological coarse space `CoarseSpace.ofBornology X` is discrete. -/
theorem isDiscrete_ofBornology (X : Type*) [Bornology X] :
    @IsDiscrete X (ofBornology X) := by
  let _ : CoarseSpace X := ofBornology X
  refine (isDiscrete_iff_eq_ofBornology X).mpr ?_
  rw [toBornology_ofBornology_eq]

end DiscreteCoarseSpaces

/-! ### 2. Convexity and Order Compatibility of Coarse Structures -/

section OrderCompatibility

/-- Characterization of order-convexity (`Set.OrdConnected`) for nonempty subsets of a linear
order via unordered closed intervals `Set.uIcc x y`. -/
theorem ordConnected_iff_exists_uIcc_subset {X : Type*} [LinearOrder X] {Y : Set X}
    (hY : Y.Nonempty) :
    Y.OrdConnected ↔ ∃ x ∈ Y, ∀ y ∈ Y, Set.uIcc x y ⊆ Y := by
  refine ⟨fun hconv ↦ ?_, fun ⟨x, hx, hsub⟩ ↦ ⟨fun a ha b hb z hz ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hY
    exact ⟨x, hx, fun y hy ↦ hconv.uIcc_subset hx hy⟩
  · have ha_sub : Set.uIcc x a ⊆ Y := hsub a ha
    have hb_sub : Set.uIcc x b ⊆ Y := hsub b hb
    rcases le_total z x with hzx | hxz
    · exact ha_sub ⟨min_le_of_right_le hz.1, le_max_of_le_left hzx⟩
    · exact hb_sub ⟨min_le_of_left_le hxz, le_max_of_le_right hz.2⟩

/-- Counterexample on `ℝ` showing that quantifying over all `y : ℝ` instead of `y ∈ Y` breaks the
convexity equivalence: `({0} : Set ℝ)` is order-connected yet admits no `x ∈ {0}` with
`Set.Icc x y ⊆ {0}` for all `y : ℝ`. -/
theorem ordConnected_singleton_not_forall_univ_real :
    (({(0 : ℝ)} : Set ℝ)).OrdConnected ∧
      ¬ ∃ x ∈ ({(0 : ℝ)} : Set ℝ), ∀ y : ℝ, Set.Icc x y ⊆ {(0 : ℝ)} := by
  refine ⟨Set.ordConnected_singleton, ?_⟩
  rintro ⟨x, hx, hsub⟩
  rw [mem_singleton_iff] at hx
  subst hx
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := hsub 1 ⟨zero_le_one, le_rfl⟩
  norm_num at h1

/-- Counterexample on `ℝ` showing that replacing `Set.uIcc x y` with the directed interval
`Set.Icc x y` breaks the convexity equivalence: `({0, 2} : Set ℝ)` satisfies
`∃ x ∈ Y, ∀ y ∈ Y, Set.Icc x y ⊆ Y` (witnessed by `x = 2`) yet is not order-connected. -/
theorem not_ordConnected_pair_exists_Icc_subset_real :
    (∃ x ∈ ({(0 : ℝ), 2} : Set ℝ), ∀ y ∈ ({(0 : ℝ), 2} : Set ℝ),
      Set.Icc x y ⊆ {(0 : ℝ), 2}) ∧
      ¬ (({(0 : ℝ), 2} : Set ℝ)).OrdConnected := by
  refine ⟨⟨2, Or.inr (mem_singleton 2), fun y hy z hz ↦ ?_⟩, fun hconv ↦ ?_⟩
  · rcases hy with rfl | hy2
    · linarith [hz.1, hz.2]
    · rw [mem_singleton_iff] at hy2
      subst hy2
      exact Or.inr (mem_singleton_iff.mpr (le_antisymm hz.2 hz.1))
  · have h1 : (1 : ℝ) ∈ ({(0 : ℝ), 2} : Set ℝ) :=
      hconv.out (Or.inl rfl) (Or.inr (mem_singleton 2)) ⟨by norm_num, by norm_num⟩
    norm_num at h1

/-- Left-ball order-compatibility condition on a coarse space `X` equipped with a linear order:
for every controlled entourage `E`, there exists a controlled entourage `F` such that whenever
`x < y` and `y ∉ F.image {x}`, every `x' ∈ E.image {x}` satisfies `x' < y`. -/
def IsOrderCompatibleLeft (X : Type*) [CoarseSpace X] [LinearOrder X] : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ F : SetRel X X, IsControlled F ∧
    ∀ ⦃x y : X⦄, x < y → y ∉ F.image {x} → ∀ ⦃x' : X⦄, x' ∈ E.image {x} → x' < y

/-- Definitional unfolding of `IsOrderCompatibleLeft`. -/
theorem isOrderCompatibleLeft_def (X : Type*) [CoarseSpace X] [LinearOrder X] :
    IsOrderCompatibleLeft X ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ F : SetRel X X, IsControlled F ∧
        ∀ ⦃x y : X⦄, x < y → y ∉ F.image {x} → ∀ ⦃x' : X⦄, x' ∈ E.image {x} → x' < y :=
  .rfl

/-- Right-ball order-compatibility condition on a coarse space `X` equipped with a linear order:
for every controlled entourage `E`, there exists a controlled entourage `H` such that whenever
`y < x` and `y ∉ H.image {x}`, every `x' ∈ E.image {x}` satisfies `y < x'`. -/
def IsOrderCompatibleRight (X : Type*) [CoarseSpace X] [LinearOrder X] : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ H : SetRel X X, IsControlled H ∧
    ∀ ⦃x y : X⦄, y < x → y ∉ H.image {x} → ∀ ⦃x' : X⦄, x' ∈ E.image {x} → y < x'

/-- Definitional unfolding of `IsOrderCompatibleRight`. -/
theorem isOrderCompatibleRight_def (X : Type*) [CoarseSpace X] [LinearOrder X] :
    IsOrderCompatibleRight X ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ H : SetRel X X, IsControlled H ∧
        ∀ ⦃x y : X⦄, y < x → y ∉ H.image {x} → ∀ ⦃x' : X⦄, x' ∈ E.image {x} → y < x' :=
  .rfl

/-- Two-ball order-compatibility condition on a coarse space `X` equipped with a linear order:
for every controlled entourage `E`, there exists a controlled entourage `K` such that whenever
`x < y` and `y ∉ K.image {x}`, all `x' ∈ E.image {x}` and `y' ∈ E.image {y}` satisfy `x' < y'`. -/
def IsOrderCompatibleBoth (X : Type*) [CoarseSpace X] [LinearOrder X] : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ K : SetRel X X, IsControlled K ∧
    ∀ ⦃x y : X⦄, x < y → y ∉ K.image {x} →
      ∀ ⦃x' : X⦄, x' ∈ E.image {x} → ∀ ⦃y' : X⦄, y' ∈ E.image {y} → x' < y'

/-- Definitional unfolding of `IsOrderCompatibleBoth`. -/
theorem isOrderCompatibleBoth_def (X : Type*) [CoarseSpace X] [LinearOrder X] :
    IsOrderCompatibleBoth X ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ K : SetRel X X, IsControlled K ∧
        ∀ ⦃x y : X⦄, x < y → y ∉ K.image {x} →
          ∀ ⦃x' : X⦄, x' ∈ E.image {x} → ∀ ⦃y' : X⦄, y' ∈ E.image {y} → x' < y' :=
  .rfl

private lemma isOrderCompatibleRight_of_left {X : Type*} [CoarseSpace X] [LinearOrder X]
    (hL : IsOrderCompatibleLeft X) : IsOrderCompatibleRight X := by
  intro E hE
  obtain ⟨F, hF, hFL⟩ := hL hE.inv
  refine ⟨E ∪ (E ○ F), hE.union (hE.comp hF), fun x y hyx hyH x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyH hx'
  rcases lt_trichotomy y x' with hyx' | rfl | hx'y
  · exact hyx'
  · exact False.elim (hyH (Or.inl hx'))
  · have hyF : y ∉ F.image {x'} := fun h ↦ by
      have hx'yF : (x', y) ∈ F := mem_image_singleton_iff.mp h
      exact hyH (Or.inr ⟨x', hx', hx'yF⟩)
    exact False.elim ((hyx.trans (hFL hx'y hyF (mem_image_singleton_iff.mpr hx'))).false)

private lemma isOrderCompatibleLeft_of_right {X : Type*} [CoarseSpace X] [LinearOrder X]
    (hR : IsOrderCompatibleRight X) : IsOrderCompatibleLeft X := by
  intro E hE
  obtain ⟨F, hF, hFR⟩ := hR hE.inv
  refine ⟨E ∪ (E ○ F), hE.union (hE.comp hF), fun x y hxy hyH x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyH hx'
  rcases lt_trichotomy x' y with hx'y | rfl | hyx'
  · exact hx'y
  · exact False.elim (hyH (Or.inl hx'))
  · have hyF : y ∉ F.image {x'} := fun h ↦ by
      have hx'yF : (x', y) ∈ F := mem_image_singleton_iff.mp h
      exact hyH (Or.inr ⟨x', hx', hx'yF⟩)
    exact False.elim ((hxy.trans (hFR hyx' hyF (mem_image_singleton_iff.mpr hx'))).false)

private lemma isOrderCompatibleBoth_of_left_right {X : Type*} [CoarseSpace X] [LinearOrder X]
    (hL : IsOrderCompatibleLeft X) (hR : IsOrderCompatibleRight X) : IsOrderCompatibleBoth X := by
  intro E hE
  obtain ⟨H, hH, hHR⟩ := hR hE
  obtain ⟨F, hF, hFL⟩ := hL (hE.union (hE.comp hH.inv))
  refine ⟨F, hF, fun x y hxy hyF x' hx' y' hy' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hx' hy'
  have hx'y : x' < y := hFL hxy hyF (mem_image_singleton_iff.mpr (Or.inl hx'))
  have hx'H : x' ∉ H.image {y} := fun hx'Hy ↦ by
    have hyx'H : (y, x') ∈ H := mem_image_singleton_iff.mp hx'Hy
    exact (hFL hxy hyF (mem_image_singleton_iff.mpr (Or.inr ⟨x', hx', hyx'H⟩))).false
  exact hHR hx'y hx'H (mem_image_singleton_iff.mpr hy')

private lemma isOrderCompatibleLeft_of_both {X : Type*} [CoarseSpace X] [LinearOrder X]
    (hB : IsOrderCompatibleBoth X) : IsOrderCompatibleLeft X := by
  intro E hE
  obtain ⟨K, hK, hKB⟩ := hB (isControlled_id.union hE)
  exact ⟨K, hK, fun x y hxy hyK x' hx' ↦
    hKB hxy hyK (mem_image_singleton_iff.mpr (Or.inr (mem_image_singleton_iff.mp hx')))
      (mem_image_singleton_iff.mpr (Or.inl rfl))⟩

/-- Equivalence of the three order-compatibility conditions (`IsOrderCompatibleLeft`,
`IsOrderCompatibleRight`, and `IsOrderCompatibleBoth`) on a coarse space `X` equipped with a
linear order. -/
theorem isOrderCompatible_tfae (X : Type*) [CoarseSpace X] [LinearOrder X] :
    List.TFAE [IsOrderCompatibleLeft X, IsOrderCompatibleRight X, IsOrderCompatibleBoth X] := by
  tfae_have 1 → 2 := isOrderCompatibleRight_of_left
  tfae_have 2 → 1 := isOrderCompatibleLeft_of_right
  tfae_have 1 → 3 := fun hL ↦ isOrderCompatibleBoth_of_left_right hL
    (isOrderCompatibleRight_of_left hL)
  tfae_have 3 → 1 := isOrderCompatibleLeft_of_both
  tfae_finish

/-- A coarse space `X` equipped with a linear order is **order-compatible** (a *linearly ordered
coarse space*) if the linear order satisfies the equivalent compatibility conditions
`IsOrderCompatibleLeft`, `IsOrderCompatibleRight`, and `IsOrderCompatibleBoth`. -/
class IsOrderCompatible (X : Type*) [CoarseSpace X] [LinearOrder X] : Prop where
  /-- Left-ball order-compatibility witness. -/
  out : IsOrderCompatibleLeft X

/-- `IsOrderCompatible X` holds if and only if `IsOrderCompatibleLeft X` holds. -/
theorem isOrderCompatible_iff_left (X : Type*) [CoarseSpace X] [LinearOrder X] :
    IsOrderCompatible X ↔ IsOrderCompatibleLeft X :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- `IsOrderCompatible X` holds if and only if `IsOrderCompatibleRight X` holds. -/
theorem isOrderCompatible_iff_right (X : Type*) [CoarseSpace X] [LinearOrder X] :
    IsOrderCompatible X ↔ IsOrderCompatibleRight X :=
  (isOrderCompatible_iff_left X).trans ((isOrderCompatible_tfae X).out 1 2)

/-- `IsOrderCompatible X` holds if and only if `IsOrderCompatibleBoth X` holds. -/
theorem isOrderCompatible_iff_both (X : Type*) [CoarseSpace X] [LinearOrder X] :
    IsOrderCompatible X ↔ IsOrderCompatibleBoth X :=
  (isOrderCompatible_iff_left X).trans ((isOrderCompatible_tfae X).out 1 3)

/-- Every subsingleton coarse space equipped with a linear order is order-compatible. -/
instance instIsOrderCompatibleOfSubsingleton {X : Type*} [CoarseSpace X] [LinearOrder X]
    [Subsingleton X] : IsOrderCompatible X where
  out _ _ := ⟨SetRel.id, isControlled_id, fun x y hxy _ _ _ ↦
    False.elim (hxy.ne (Subsingleton.elim x y))⟩

/-- Every subset `S : Set ℝ` equipped with `ofPseudoMetricSpace S` and the induced linear order
is order-compatible. -/
theorem isOrderCompatible_ofPseudoMetricSpace_subtype_real (S : Set ℝ) :
    @IsOrderCompatible S (ofPseudoMetricSpace S) _ := by
  refine @IsOrderCompatible.mk S (ofPseudoMetricSpace S) _ fun E hE ↦ ?_
  obtain ⟨R, hR₀, hR⟩ := isControlled_ofPseudoMetricSpace_iff.mp hE
  refine ⟨{p : S × S | dist p.1 p.2 ≤ R},
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hp ↦ hp⟩,
    fun x y hxy hyF x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyF hx'
  have hxyR : R < (y : ℝ) - (x : ℝ) := by
    have hgt : R < dist (x : ℝ) (y : ℝ) := not_le.mp hyF
    have hlt : (x : ℝ) < (y : ℝ) := hxy
    rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hgt
  have hxx'R : (x' : ℝ) - (x : ℝ) ≤ R := by
    have hle : dist (x : ℝ) (x' : ℝ) ≤ R := hR (x, x') hx'
    rw [Real.dist_eq, abs_sub_comm] at hle
    exact (le_abs_self ((x' : ℝ) - (x : ℝ))).trans hle
  exact Subtype.coe_lt_coe.mp (by linarith)

/-- The bounded metric coarse structure `ofPseudoMetricSpace ℝ` on `ℝ` is compatible with the
standard linear order on `ℝ`. -/
theorem isOrderCompatible_ofPseudoMetricSpace_real :
    @IsOrderCompatible ℝ (ofPseudoMetricSpace ℝ) _ := by
  refine @IsOrderCompatible.mk ℝ (ofPseudoMetricSpace ℝ) _ fun E hE ↦ ?_
  obtain ⟨R, hR₀, hR⟩ := isControlled_ofPseudoMetricSpace_iff.mp hE
  refine ⟨{p : ℝ × ℝ | dist p.1 p.2 ≤ R},
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hp ↦ hp⟩,
    fun x y hxy hyF x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyF hx'
  have hxyR : R < y - x := by
    have hgt : R < dist x y := not_le.mp hyF
    rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)] at hgt
  have hxx'R : x' - x ≤ R := by
    have hle : dist x x' ≤ R := hR (x, x') hx'
    rw [Real.dist_eq, abs_sub_comm] at hle
    exact (le_abs_self (x' - x)).trans hle
  linarith

/-- The bounded metric coarse structure `ofPseudoMetricSpace ℤ` on `ℤ` is compatible with the
standard linear order on `ℤ`. -/
theorem isOrderCompatible_ofPseudoMetricSpace_int :
    @IsOrderCompatible ℤ (ofPseudoMetricSpace ℤ) _ := by
  refine @IsOrderCompatible.mk ℤ (ofPseudoMetricSpace ℤ) _ fun E hE ↦ ?_
  obtain ⟨R, hR₀, hR⟩ := isControlled_ofPseudoMetricSpace_iff.mp hE
  refine ⟨{p : ℤ × ℤ | dist p.1 p.2 ≤ R},
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hp ↦ hp⟩,
    fun x y hxy hyF x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyF hx'
  have hxyR : R < (y : ℝ) - (x : ℝ) := by
    have hgt : R < dist (x : ℝ) (y : ℝ) := not_le.mp hyF
    have hlt : (x : ℝ) < (y : ℝ) := Int.cast_lt.mpr hxy
    rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hgt
  have hxx'R : (x' : ℝ) - (x : ℝ) ≤ R := by
    have hle : dist (x : ℝ) (x' : ℝ) ≤ R := hR (x, x') hx'
    rw [Real.dist_eq, abs_sub_comm] at hle
    exact (le_abs_self ((x' : ℝ) - (x : ℝ))).trans hle
  have hlt_real : (x' : ℝ) < (y : ℝ) := by linarith
  exact Int.cast_lt.mp hlt_real

end OrderCompatibility

/-! ### 3. Local Convexity, Interval Bases, and Theorem 1 -/

section LocalConvexity

/-- A coarse space `X` equipped with a preorder is **locally convex** if it admits a coarse base
`ℬ` such that every ball `E.image {x}` (`E ∈ ℬ`, `x : X`) is order-connected
(`Set.OrdConnected`). -/
def IsLocallyConvex (X : Type*) [CoarseSpace X] [Preorder X] : Prop :=
  ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, ∀ x : X, (E.image {x}).OrdConnected

/-- Definitional unfolding of `IsLocallyConvex`. -/
theorem isLocallyConvex_def (X : Type*) [CoarseSpace X] [Preorder X] :
    IsLocallyConvex X ↔
      ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, ∀ x : X, (E.image {x}).OrdConnected :=
  .rfl

/-- A subset `s : Set X` of a linear order is an **order interval** (closed, open, half-open,
ray, `Set.univ`, or `∅`) with endpoints in `X ∪ {-∞, +∞}`. -/
def IsOrderInterval (X : Type*) [LinearOrder X] (s : Set X) : Prop :=
  (∃ a b : X, s = Set.Icc a b) ∨
  (∃ a b : X, s = Set.Ico a b) ∨
  (∃ a b : X, s = Set.Ioc a b) ∨
  (∃ a b : X, s = Set.Ioo a b) ∨
  (∃ a : X, s = Set.Ici a) ∨
  (∃ a : X, s = Set.Ioi a) ∨
  (∃ b : X, s = Set.Iic b) ∨
  (∃ b : X, s = Set.Iio b) ∨
  s = Set.univ ∨ s = ∅

/-- Definitional unfolding of `IsOrderInterval`. -/
theorem isOrderInterval_def (X : Type*) [LinearOrder X] (s : Set X) :
    IsOrderInterval X s ↔
      (∃ a b : X, s = Set.Icc a b) ∨ (∃ a b : X, s = Set.Ico a b) ∨
      (∃ a b : X, s = Set.Ioc a b) ∨ (∃ a b : X, s = Set.Ioo a b) ∨
      (∃ a : X, s = Set.Ici a) ∨ (∃ a : X, s = Set.Ioi a) ∨
      (∃ b : X, s = Set.Iic b) ∨ (∃ b : X, s = Set.Iio b) ∨
      s = Set.univ ∨ s = ∅ :=
  .rfl

/-- Every order interval in a linear order `X` is order-connected (`Set.OrdConnected`). -/
theorem IsOrderInterval.ordConnected {X : Type*} [LinearOrder X] {s : Set X}
    (h : IsOrderInterval X s) : s.OrdConnected := by
  rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ |
    ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl | rfl
  · exact Set.ordConnected_Icc
  · exact Set.ordConnected_Ico
  · exact Set.ordConnected_Ioc
  · exact Set.ordConnected_Ioo
  · exact Set.ordConnected_Ici
  · exact Set.ordConnected_Ioi
  · exact Set.ordConnected_Iic
  · exact Set.ordConnected_Iio
  · exact Set.ordConnected_univ
  · exact Set.ordConnected_empty

/-- A coarse space `X` equipped with a linear order has a **closed-interval base** if it admits a
coarse base `ℬ` in which every ball `E.image {x}` is a closed interval `Set.Icc a b`. -/
def HasIntervalBase (X : Type*) [CoarseSpace X] [LinearOrder X] : Prop :=
  ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, ∀ x : X, ∃ a b : X, E.image {x} = Set.Icc a b

/-- Definitional unfolding of `HasIntervalBase`. -/
theorem hasIntervalBase_def (X : Type*) [CoarseSpace X] [LinearOrder X] :
    HasIntervalBase X ↔
      ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, ∀ x : X, ∃ a b : X, E.image {x} = Set.Icc a b :=
  .rfl

/-- A coarse space `X` equipped with a linear order has a **general interval base** if it admits a
coarse base `ℬ` in which every ball `E.image {x}` is an order interval (`IsOrderInterval`). -/
def HasGeneralIntervalBase (X : Type*) [CoarseSpace X] [LinearOrder X] : Prop :=
  ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, ∀ x : X, IsOrderInterval X (E.image {x})

/-- Definitional unfolding of `HasGeneralIntervalBase`. -/
theorem hasGeneralIntervalBase_def (X : Type*) [CoarseSpace X] [LinearOrder X] :
    HasGeneralIntervalBase X ↔
      ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, ∀ x : X, IsOrderInterval X (E.image {x}) :=
  .rfl

/-- Every closed-interval base is in particular a general interval base. -/
theorem hasIntervalBase_implies_hasGeneralIntervalBase {X : Type*} [CoarseSpace X] [LinearOrder X]
    (h : HasIntervalBase X) : HasGeneralIntervalBase X := by
  obtain ⟨ℬ, hℬ, hint⟩ := h
  exact ⟨ℬ, hℬ, fun E hE x ↦ Or.inl (hint E hE x)⟩

/-- Every coarse structure admitting a general interval base is locally convex. -/
theorem hasGeneralIntervalBase_implies_isLocallyConvex {X : Type*} [CoarseSpace X] [LinearOrder X]
    (h : HasGeneralIntervalBase X) : IsLocallyConvex X := by
  obtain ⟨ℬ, hℬ, hint⟩ := h
  exact ⟨ℬ, hℬ, fun E hE x ↦ (hint E hE x).ordConnected⟩

/-- Every coarse structure admitting an interval base is locally convex. -/
theorem hasIntervalBase_implies_isLocallyConvex {X : Type*} [CoarseSpace X] [LinearOrder X]
    (h : HasIntervalBase X) : IsLocallyConvex X :=
  hasGeneralIntervalBase_implies_isLocallyConvex
    (hasIntervalBase_implies_hasGeneralIntervalBase h)

/-- Positive witness on `ℝ`: the standard metric coarse structure `ofPseudoMetricSpace ℝ` admits an
interval base `{p | dist p.1 p.2 ≤ n}` (`n : ℕ`), whose balls are `[x - n, x + n]`. -/
theorem hasIntervalBase_ofPseudoMetricSpace_real :
    @HasIntervalBase ℝ (ofPseudoMetricSpace ℝ) _ := by
  refine ⟨Set.range fun n : ℕ ↦ {p : ℝ × ℝ | dist p.1 p.2 ≤ (n : ℝ)}, isBase_range_dist_nat, ?_⟩
  rintro _ ⟨n, rfl⟩ x
  refine ⟨x - (n : ℝ), x + (n : ℝ), ?_⟩
  ext y
  rw [mem_image_singleton_iff, ← Real.closedBall_eq_Icc, Metric.mem_closedBall, dist_comm]
  rfl

/-- In any linearly ordered coarse space `X`, every controlled entourage `E` is contained in a
reflexive, symmetric controlled entourage `E'` whose balls `E'.image {x}` are order-connected for
all `x : X`. -/
theorem IsOrderCompatible.exists_symm_refl_ordConnected {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] {E : SetRel X X} (hE : IsControlled E) :
    ∃ E' : SetRel X X, IsControlled E' ∧ E ⊆ E' ∧ E'.IsRefl ∧ E'.IsSymm ∧
      ∀ x : X, (E'.image {x}).OrdConnected := by
  let E₀ : SetRel X X := SetRel.id ∪ E ∪ E.inv
  have hE₀ : IsControlled E₀ := hE.symm_refl_superset
  have hE₀_refl : E₀.IsRefl := isRefl_id_union_inv E
  have hE₀_symm : E₀.IsSymm := isSymm_id_union_inv E
  obtain ⟨F, hF, hFL⟩ := (isOrderCompatible_iff_left X).mp ‹_› hE₀
  obtain ⟨H, hH, hHR⟩ := (isOrderCompatible_iff_right X).mp ‹_› hF.inv
  let E' : SetRel X X :=
    {p : X × X | ∃ q ∈ E₀, min q.1 q.2 ≤ min p.1 p.2 ∧ max p.1 p.2 ≤ max q.1 q.2}
  have hE₀_sub : E₀ ⊆ E' := fun p hp ↦ ⟨p, hp, le_rfl, le_rfl⟩
  have hE'_symm : E'.IsSymm := ⟨fun x y ⟨q, hq, hmin, hmax⟩ ↦
    ⟨q, hq, by simpa only [min_comm y x] using hmin, by simpa only [max_comm y x] using hmax⟩⟩
  have hE'_refl : E'.IsRefl := ⟨fun x ↦ hE₀_sub (hE₀_refl.refl x)⟩
  have hlt_case : ∀ {u v : X}, u < v → (u, v) ∈ E' → (u, v) ∈ F ∪ H.inv := by
    intro u v huv ⟨⟨a, b⟩, hab, hmin, hmax⟩
    have hab_ord : (min a b, max a b) ∈ E₀ := by
      rcases le_total a b with hle | hle
      · simpa only [min_eq_left hle, max_eq_right hle] using hab
      · simpa only [min_eq_right hle, max_eq_left hle] using hE₀_symm.symm _ _ hab
    have hmin_le : min a b ≤ u := by simpa only [min_eq_left huv.le] using hmin
    have hv_le : v ≤ max a b := by simpa only [max_eq_right huv.le] using hmax
    rcases eq_or_lt_of_le hmin_le with heq | hlt
    · rw [heq] at hab_ord
      by_cases hvF : v ∈ F.image {u}
      · exact Or.inl (mem_image_singleton_iff.mp hvF)
      · exact False.elim ((hFL huv hvF (mem_image_singleton_iff.mpr hab_ord)).not_ge hv_le)
    · by_cases huH : u ∈ H.image {v}
      · have hvuH : (v, u) ∈ H := mem_image_singleton_iff.mp huH
        exact Or.inr hvuH
      · have hvF : v ∉ F.image {min a b} := fun hv_mem ↦ by
          have hmin_vF : (min a b, v) ∈ F := mem_image_singleton_iff.mp hv_mem
          have hu_lt_min : u < min a b := hHR huv huH (mem_image_singleton_iff.mpr hmin_vF)
          exact (hlt.trans hu_lt_min).false
        have hmax_lt : max a b < v :=
          hFL (hlt.trans huv) hvF (mem_image_singleton_iff.mpr hab_ord)
        exact False.elim (hmax_lt.not_ge hv_le)
  have hE'_sub : E' ⊆ SetRel.id ∪ (F ∪ H.inv) ∪ (F ∪ H.inv).inv := by
    rintro ⟨x, y⟩ hxy'
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact Or.inl (Or.inr (hlt_case hxy hxy'))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (hlt_case hyx (hE'_symm.symm x y hxy'))
  have hFH : IsControlled (F ∪ H.inv) := hF.union hH.inv
  have hE'_ctrl : IsControlled E' := ((isControlled_id.union hFH).union hFH.inv).mono hE'_sub
  refine ⟨E', hE'_ctrl, fun p hp ↦ hE₀_sub (Or.inl (Or.inr hp)), hE'_refl, hE'_symm, fun x ↦ ?_⟩
  refine ⟨fun u hu v hv z hz ↦ ?_⟩
  rw [mem_image_singleton_iff] at hu hv ⊢
  rcases le_total z x with hzx | hxz
  · obtain ⟨q, hq, hmin_q, hmax_q⟩ := hu
    refine ⟨q, hq, hmin_q.trans (min_le_min_left x hz.1), ?_⟩
    simpa only [max_eq_left hzx, max_eq_left (hz.1.trans hzx)] using hmax_q
  · obtain ⟨q, hq, hmin_q, hmax_q⟩ := hv
    refine ⟨q, hq, ?_, (max_le_max_left x hz.2).trans hmax_q⟩
    simpa only [min_eq_left hxz, min_eq_left (hxz.trans hz.2)] using hmin_q

/-- A coarse space `X` equipped with a linear order is order-compatible (linearly ordered) if and
only if it is locally convex. -/
theorem isOrderCompatible_iff_isLocallyConvex (X : Type*) [CoarseSpace X] [LinearOrder X] :
    IsOrderCompatible X ↔ IsLocallyConvex X := by
  refine ⟨fun _ ↦ ?_, fun ⟨ℬ, hℬ, hconv⟩ ↦ ⟨fun E hE ↦ ?_⟩⟩
  · refine ⟨{E' : SetRel X X | IsControlled E' ∧ ∀ x : X, (E'.image {x}).OrdConnected},
      ⟨fun _ hE' ↦ hE'.1, fun E hE ↦ ?_⟩, fun _ hE' ↦ hE'.2⟩
    obtain ⟨E', hE'_ctrl, hEE', _, _, hord⟩ := IsOrderCompatible.exists_symm_refl_ordConnected hE
    exact ⟨E', ⟨hE'_ctrl, hord⟩, hEE'⟩
  · obtain ⟨E', hE'ℬ, hEE'⟩ := hℬ.exists_subset (isControlled_id.union hE)
    refine ⟨E', hℬ.isControlled hE'ℬ, fun x y hxy hyE' x' hx' ↦ ?_⟩
    have hx_mem : x ∈ E'.image {x} := mem_image_singleton_iff.mpr (hEE' (Or.inl rfl))
    have hx'_mem : x' ∈ E'.image {x} :=
      mem_image_singleton_iff.mpr (hEE' (Or.inr (mem_image_singleton_iff.mp hx')))
    by_contra! hyx'
    exact hyE' ((hconv E' hE'ℬ x).out hx_mem hx'_mem ⟨hxy.le, hyx'⟩)

end LocalConvexity

/-! ### 4. The 2-Selector `min` and Boundedness of Closed Intervals -/

section TwoSelectorAndIntervals

/-- Canonical minimum selector on the family `pairFamily X` of two-element subsets of a linearly
ordered type `X`, assigning to each `A : pairFamily X` the minimum element of `A`. -/
noncomputable def twoSelectorMin (X : Type*) [LinearOrder X] (A : pairFamily X) : X :=
  (Set.finite_of_encard_eq_coe (k := 2) A.2).toFinset.min'
    ((Set.Finite.toFinset_nonempty _).mpr A.1.nonempty)

/-- `twoSelectorMin X A` belongs to `A`. -/
@[simp] theorem twoSelectorMin_mem {X : Type*} [LinearOrder X] (A : pairFamily X) :
    twoSelectorMin X A ∈ A.1 := by
  have hmem := Finset.min'_mem (Set.finite_of_encard_eq_coe (k := 2) A.2).toFinset
    ((Set.Finite.toFinset_nonempty _).mpr A.1.nonempty)
  exact (Set.Finite.mem_toFinset _).mp hmem

/-- `twoSelectorMin X A` is less than or equal to every element of `A`. -/
theorem twoSelectorMin_le {X : Type*} [LinearOrder X] {A : pairFamily X} {x : X}
    (hx : x ∈ (A.1 : Set X)) : twoSelectorMin X A ≤ x :=
  Finset.min'_le _ x ((Set.Finite.mem_toFinset _).mpr hx)

/-- On a two-element subset `A` with underlying set `{x, y}`, `twoSelectorMin X A` equals
`min x y`. -/
theorem twoSelectorMin_pair {X : Type*} [LinearOrder X] {A : pairFamily X} {x y : X}
    (hA : (A.1 : Set X) = {x, y}) : twoSelectorMin X A = min x y := by
  refine le_antisymm ?_ ?_
  · exact le_min (twoSelectorMin_le (hA ▸ mem_insert x {y}))
      (twoSelectorMin_le (hA ▸ mem_insert_of_mem x (mem_singleton y)))
  · have hmem : twoSelectorMin X A ∈ ({x, y} : Set X) := hA ▸ twoSelectorMin_mem A
    rcases hmem with h | h
    · rw [h]; exact min_le_left x y
    · rw [mem_singleton_iff] at h; rw [h]; exact min_le_right x y

/-- In any linearly ordered coarse space `X`, `twoSelectorMin X` is a coarse 2-selector (a coarse
selector on `pairFamily X`). -/
theorem isSelector_twoSelectorMin {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] : IsSelector (pairFamily X) (twoSelectorMin X) := by
  rw [isSelector_iff_forall_controlled]
  refine ⟨fun E hE ↦ ?_, twoSelectorMin_mem⟩
  obtain ⟨E', hE'_ctrl, hEE', hE'_refl, hE'_symm, hord⟩ :=
    IsOrderCompatible.exists_symm_refl_ordConnected hE
  refine hE'_ctrl.mono ?_
  rintro _ ⟨⟨A, B⟩, hAB, rfl⟩
  obtain ⟨hAB₁, hBA₁⟩ := mem_expRel_iff.mp hAB
  dsimp only [Prod.map_apply]
  have step : ∀ (U V : pairFamily X),
      (U.1 : Set X) ⊆ E.image (V.1 : Set X) →
      twoSelectorMin X U ≤ twoSelectorMin X V →
      (twoSelectorMin X U, twoSelectorMin X V) ∈ E' := by
    intro U V hUV hle
    obtain ⟨v, hvV, hvu⟩ := hUV (twoSelectorMin_mem U)
    have huv' : v ∈ E'.image {twoSelectorMin X U} :=
      mem_image_singleton_iff.mpr (hE'_symm.symm _ _ (hEE' hvu))
    have hu_self : twoSelectorMin X U ∈ E'.image {twoSelectorMin X U} :=
      mem_image_singleton_iff.mpr (hE'_refl.refl _)
    exact mem_image_singleton_iff.mp
      ((hord (twoSelectorMin X U)).out hu_self huv' ⟨hle, twoSelectorMin_le hvV⟩)
  rcases le_total (twoSelectorMin X A) (twoSelectorMin X B) with hle | hle
  · exact step A B hAB₁ hle
  · exact hE'_symm.symm _ _ (step B A hBA₁ hle)

/-- Every linearly ordered coarse space admits a coarse 2-selector on `pairFamily X`. -/
theorem hasSelector_pairFamily_of_isOrderCompatible {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] : HasSelector (pairFamily X) :=
  ⟨twoSelectorMin X, isSelector_twoSelectorMin⟩

/-- In any coarsely connected linearly ordered coarse space `X`, every closed interval
`Set.Icc a b` is coarsely bounded (`IsBounded`). -/
theorem isBounded_Icc_of_isOrderCompatible {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsConnected X] [IsOrderCompatible X] (a b : X) : IsBounded (Set.Icc a b) := by
  have hpair : IsControlled {(a, a), (a, b)} :=
    ((finite_singleton (a, b)).insert (a, a)).isControlled
  obtain ⟨E', hE'_ctrl, hsub, _, _, hord⟩ :=
    IsOrderCompatible.exists_symm_refl_ordConnected hpair
  have ha : a ∈ E'.image {a} := mem_image_singleton_iff.mpr (hsub (mem_insert _ _))
  have hb : b ∈ E'.image {a} :=
    mem_image_singleton_iff.mpr (hsub (mem_insert_of_mem _ (mem_singleton _)))
  exact ((isBounded_singleton a).image_isControlled hE'_ctrl).mono ((hord a).out ha hb)

end TwoSelectorAndIntervals

/-! ### 5. Example 1: Minimal Locally Convex Coarse Structure (`↓ℰ_≤`) -/

section MinLocallyConvexCoarse

/-- On any nonempty linearly ordered type `X`, the closed intervals `{Set.Icc a b | a, b : X}` form
a bornology base (`Bornology.IsBase`) for `@orderBornology X _ _`. -/
theorem isBase_Icc_orderBornology (X : Type*) [LinearOrder X] [Nonempty X] :
    @Bornology.IsBase X (@orderBornology X _ _) {s : Set X | ∃ a b : X, s = Set.Icc a b} := by
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    rw [orderBornology_isBounded]
    exact ⟨bddBelow_Icc, bddAbove_Icc⟩
  · rw [orderBornology_isBounded] at hB
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hB
    exact ⟨Set.Icc a b, ⟨a, b, rfl⟩, fun x hx ↦ ⟨ha hx, hb hx⟩⟩

/-- The discrete coarse structure `↓ℰ_≤ := ofBornology (@orderBornology X _ _)` defined by the
interval (order) bornology on a nonempty linearly ordered set `X`. -/
@[expose, instance_reducible] def minLocallyConvexCoarse (X : Type*) [LinearOrder X] [Nonempty X] :
    CoarseSpace X :=
  @ofBornology X (@orderBornology X _ _)

/-- Definitional unfolding of `minLocallyConvexCoarse`. -/
theorem minLocallyConvexCoarse_def (X : Type*) [LinearOrder X] [Nonempty X] :
    minLocallyConvexCoarse X = @ofBornology X (@orderBornology X _ _) :=
  rfl

/-- Characterization of controlled entourages in `minLocallyConvexCoarse X`. -/
@[grind norm] theorem isControlled_minLocallyConvexCoarse_iff {X : Type*} [LinearOrder X]
    [Nonempty X] {E : SetRel X X} :
    @IsControlled X (minLocallyConvexCoarse X) E ↔
      ∃ B : Set X, BddBelow B ∧ BddAbove B ∧ E ⊆ SetRel.id ∪ B ×ˢ B := by
  rw [minLocallyConvexCoarse_def, @isControlled_ofBornology_iff X (@orderBornology X _ _)]
  simp only [orderBornology_isBounded, and_assoc]

/-- Characterization of coarsely bounded subsets in `minLocallyConvexCoarse X`. -/
@[grind norm] theorem isBounded_minLocallyConvexCoarse_iff {X : Type*} [LinearOrder X] [Nonempty X]
    {A : Set X} :
    @IsBounded X (minLocallyConvexCoarse X) A ↔ BddBelow A ∧ BddAbove A := by
  rw [minLocallyConvexCoarse_def, @isBounded_ofBornology_iff X (@orderBornology X _ _),
    orderBornology_isBounded]

/-- `minLocallyConvexCoarse X` is coarsely connected. -/
theorem isConnected_minLocallyConvexCoarse (X : Type*) [LinearOrder X] [Nonempty X] :
    @IsConnected X (minLocallyConvexCoarse X) := by
  rw [minLocallyConvexCoarse_def]
  exact @isConnected_ofBornology X (@orderBornology X _ _)

/-- `minLocallyConvexCoarse X` is compatible with `@orderBornology X _ _`. -/
theorem isCompatibleBornology_minLocallyConvexCoarse (X : Type*) [LinearOrder X] [Nonempty X] :
    @IsCompatibleBornology X (minLocallyConvexCoarse X) (@orderBornology X _ _) := by
  rw [minLocallyConvexCoarse_def]
  exact @isCompatibleBornology_ofBornology X (@orderBornology X _ _)

/-- `minLocallyConvexCoarse X` is a discrete coarse space. -/
theorem isDiscrete_minLocallyConvexCoarse (X : Type*) [LinearOrder X] [Nonempty X] :
    @IsDiscrete X (minLocallyConvexCoarse X) := by
  rw [minLocallyConvexCoarse_def]
  exact @isDiscrete_ofBornology X (@orderBornology X _ _)

/-- `minLocallyConvexCoarse X` admits a closed-interval coarse base: the entourages
`SetRel.id ∪ Set.Icc a b ×ˢ Set.Icc a b` form a coarse base whose balls are either `Set.Icc a b` or
`Set.Icc x x = {x}`. -/
theorem hasIntervalBase_minLocallyConvexCoarse (X : Type*) [LinearOrder X] [Nonempty X] :
    @HasIntervalBase X (minLocallyConvexCoarse X) _ := by
  let _ : CoarseSpace X := minLocallyConvexCoarse X
  let ℬ : Set (SetRel X X) :=
    {F : SetRel X X | ∃ a b : X, F = SetRel.id ∪ Set.Icc a b ×ˢ Set.Icc a b}
  refine ⟨ℬ, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    exact isControlled_minLocallyConvexCoarse_iff.mpr ⟨Set.Icc a b, bddBelow_Icc, bddAbove_Icc,
      Subset.rfl⟩
  · intro E hE
    obtain ⟨B, ⟨a, ha⟩, ⟨b, hb⟩, hsub⟩ := isControlled_minLocallyConvexCoarse_iff.mp hE
    have hB_sub : B ⊆ Set.Icc a b := fun x hx ↦ ⟨ha hx, hb hx⟩
    exact ⟨SetRel.id ∪ Set.Icc a b ×ˢ Set.Icc a b, ⟨a, b, rfl⟩,
      hsub.trans (union_subset_union_right SetRel.id (prod_mono hB_sub hB_sub))⟩
  · rintro _ ⟨a, b, rfl⟩ x
    by_cases hx : x ∈ Set.Icc a b
    · refine ⟨a, b, ?_⟩
      ext y
      rw [mem_image_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun hxy ↦ SetRel.mem_id.mp hxy ▸ hx) And.right,
        fun hy ↦ Or.inr ⟨hx, hy⟩⟩
    · refine ⟨x, x, ?_⟩
      ext y
      rw [mem_image_singleton_iff, Set.Icc_self, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun hxy ↦ (SetRel.mem_id.mp hxy).symm)
        (fun hxy ↦ False.elim (hx hxy.1)), fun h ↦ Or.inl h.symm⟩

/-- `minLocallyConvexCoarse X` is locally convex. -/
theorem isLocallyConvex_minLocallyConvexCoarse (X : Type*) [LinearOrder X] [Nonempty X] :
    @IsLocallyConvex X (minLocallyConvexCoarse X) _ :=
  @hasIntervalBase_implies_isLocallyConvex X (minLocallyConvexCoarse X) _
    (hasIntervalBase_minLocallyConvexCoarse X)

/-- `minLocallyConvexCoarse X` is order-compatible with the linear order on `X`. -/
theorem isOrderCompatible_minLocallyConvexCoarse (X : Type*) [LinearOrder X] [Nonempty X] :
    @IsOrderCompatible X (minLocallyConvexCoarse X) _ :=
  (@isOrderCompatible_iff_isLocallyConvex X (minLocallyConvexCoarse X) _).mpr
    (isLocallyConvex_minLocallyConvexCoarse X)

/-- On a coarsely connected space `(X, c)`, `minLocallyConvexCoarse X` is finer than `c` whenever
`c` is compatible with `@orderBornology X _ _`; in particular, `minLocallyConvexCoarse X` is the
smallest coarsely connected (and smallest connected locally convex) coarse structure on `X`
compatible with `@orderBornology X _ _`. -/
theorem minLocallyConvexCoarse_le_of_isCompatibleBornology {X : Type*} [LinearOrder X] [Nonempty X]
    {c : CoarseSpace X} [hc_conn : @IsConnected X c]
    (hc : @IsCompatibleBornology X c (@orderBornology X _ _)) :
    minLocallyConvexCoarse X ≤ c := by
  intro E hE
  obtain ⟨B, hB₁, hB₂, hsub⟩ := isControlled_minLocallyConvexCoarse_iff.mp hE
  have hB_bdd : @IsBounded X c B := by
    rw [(@isCompatibleBornology_iff_isBounded X c (@orderBornology X _ _)).mp hc,
      orderBornology_isBounded]
    exact ⟨hB₁, hB₂⟩
  have hB_small : @IsSmall X c B := (@isBounded_iff_isSmall X c hc_conn B).mp hB_bdd
  exact (@IsControlled.union X c _ _ (@isControlled_id X c) hB_small).mono hsub

/-- On `ℝ`, `minLocallyConvexCoarse ℝ` coincides with `ofBornology ℝ` because the metric bornology
on `ℝ` equals `@orderBornology ℝ _ _`. -/
theorem minLocallyConvexCoarse_real_eq_ofBornology :
    minLocallyConvexCoarse ℝ = ofBornology ℝ := by
  rw [minLocallyConvexCoarse_def, ← isOrderBornology_iff_eq_orderBornology.mp
    (inferInstance : IsOrderBornology ℝ)]

/-- Concrete strict separation witness on `ℝ`: `minLocallyConvexCoarse ℝ` is strictly finer than
the standard Euclidean metric coarse structure `ofPseudoMetricSpace ℝ`. -/
theorem minLocallyConvexCoarse_lt_ofPseudoMetricSpace_real :
    minLocallyConvexCoarse ℝ < ofPseudoMetricSpace ℝ :=
  minLocallyConvexCoarse_real_eq_ofBornology ▸ ofBornology_lt_ofPseudoMetricSpace_real

end MinLocallyConvexCoarse

end Papers.arxiv_2110_01377
