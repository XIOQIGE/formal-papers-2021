module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter, "Poset
   Ramsey numbers: large Boolean lattice versus a fixed poset", arXiv:2110.07648,
   https://arxiv.org/abs/2110.07648. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07648.FactorialShrub
public import Papers.arxiv_2110_07648.StructureAndShift

/-!
# The Duality Theorem for Good Boolean Cubes and Factorial Shrubs

This module formalizes Section 3 of Maria Axenovich and Christian Winter,
*Poset Ramsey numbers: large Boolean lattice versus a fixed poset* (`arXiv:2110.07648`),
establishing the duality between red $X$-good Boolean cube copies and blue $Y$-shrubs in
$\Lambda$-free two-colorings of $\mathcal{Q}(X \cup Y)$:

1. **Embeddable vertices**: `Papers.arxiv_2110_07648.IsEmbeddableWitness`,
   `Papers.arxiv_2110_07648.IsEmbeddable`, `Papers.arxiv_2110_07648.isEmbeddable_empty_iff`,
   `Papers.arxiv_2110_07648.not_isEmbeddable_empty_iff`, and
   `Papers.arxiv_2110_07648.not_isEmbeddable_top_of_blue`.
2. **Recursive characterization and blue extensions**: `Papers.arxiv_2110_07648.isEmbeddable_iff`,
   `Papers.arxiv_2110_07648.exists_blue_not_isEmbeddable_of_not_isEmbeddable_subset`, and
   `Papers.arxiv_2110_07648.exists_blue_not_isEmbeddable_of_not_isEmbeddable`.
3. **Weak shrubs, the Duality Theorem, and uniform $k$-subset shrubs**:
   `Papers.arxiv_2110_07648.hasMonoWeakShrub_of_not_isEmbeddable_empty`,
   `Papers.arxiv_2110_07648.not_hasMonoGoodCubeCopy_and_hasMonoShrub`,
   `Papers.arxiv_2110_07648.duality_xor`,
   `Papers.arxiv_2110_07648.hasMonoGoodCubeCopy_iff_not_hasMonoShrub`,
   `Papers.arxiv_2110_07648.not_hasMonoGoodCubeCopy_iff_hasMonoShrub`, and
   `Papers.arxiv_2110_07648.not_hasMonoPosetCopy_finset_iff_forall_hasMonoShrubOn`, plus
   nontrivial benchmark witnesses (`Papers.arxiv_2110_07648.exists_duality_goodCubeCopy_witness`,
   `Papers.arxiv_2110_07648.exists_duality_shrub_witness`).

## Main declarations

- `Papers.arxiv_2110_07648.IsEmbeddableWitness`, `Papers.arxiv_2110_07648.IsEmbeddable`,
  `Papers.arxiv_2110_07648.isEmbeddable_empty_iff`,
  `Papers.arxiv_2110_07648.not_isEmbeddable_empty_iff`,
  `Papers.arxiv_2110_07648.not_isEmbeddable_top_of_blue`,
  `Papers.arxiv_2110_07648.isEmbeddable_iff`,
  `Papers.arxiv_2110_07648.exists_blue_not_isEmbeddable_of_not_isEmbeddable_subset`,
  `Papers.arxiv_2110_07648.exists_blue_not_isEmbeddable_of_not_isEmbeddable`.
- `Papers.arxiv_2110_07648.hasMonoWeakShrub_of_not_isEmbeddable_empty`,
  `Papers.arxiv_2110_07648.not_hasMonoGoodCubeCopy_and_hasMonoShrub`,
  `Papers.arxiv_2110_07648.duality_xor`,
  `Papers.arxiv_2110_07648.hasMonoGoodCubeCopy_iff_not_hasMonoShrub`,
  `Papers.arxiv_2110_07648.not_hasMonoGoodCubeCopy_iff_hasMonoShrub`,
  `Papers.arxiv_2110_07648.not_hasMonoPosetCopy_finset_iff_forall_hasMonoShrubOn`,
  `Papers.arxiv_2110_07648.exists_duality_goodCubeCopy_witness`,
  `Papers.arxiv_2110_07648.exists_duality_shrub_witness`.

## Source correspondence

Corresponds to `Ramsey_Qn_V-preprint.tex`
(Section 3, `\label{sec_duality}`, lines 645–898):
- Embeddable vertices (lines 713–715) & `\label{lem2}` (lines 720–722):
  `Papers.arxiv_2110_07648.IsEmbeddableWitness`, `Papers.arxiv_2110_07648.IsEmbeddable`,
  `Papers.arxiv_2110_07648.isEmbeddable_empty_iff`,
  `Papers.arxiv_2110_07648.not_isEmbeddable_empty_iff`.
- `\label{lem3}`, line 734 remark, & `\label{cor3}` (lines 726–817):
  `Papers.arxiv_2110_07648.isEmbeddable_iff`,
  `Papers.arxiv_2110_07648.not_isEmbeddable_top_of_blue`,
  `Papers.arxiv_2110_07648.exists_blue_not_isEmbeddable_of_not_isEmbeddable_subset`,
  `Papers.arxiv_2110_07648.exists_blue_not_isEmbeddable_of_not_isEmbeddable`.
- `\label{lem4}`, `\label{thm_duality}`, & `\label{cor_duality}` (lines 655–698 & 824–897):
  `Papers.arxiv_2110_07648.hasMonoWeakShrub_of_not_isEmbeddable_empty`,
  `Papers.arxiv_2110_07648.not_hasMonoGoodCubeCopy_and_hasMonoShrub`,
  `Papers.arxiv_2110_07648.duality_xor`,
  `Papers.arxiv_2110_07648.hasMonoGoodCubeCopy_iff_not_hasMonoShrub`,
  `Papers.arxiv_2110_07648.not_hasMonoGoodCubeCopy_iff_hasMonoShrub`,
  `Papers.arxiv_2110_07648.not_hasMonoPosetCopy_finset_iff_forall_hasMonoShrubOn`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07648

open Order

/-! ### 1. Embeddable Vertices and the $(\emptyset, \emptyset)$ Characterization -/

section EmbeddableDefs

/-- An order embedding `φ : {U' : ↥X.powerset // U ⊆ U'.1} ↪o ↥(X ∪ Y).powerset` witnesses that
`(U, V)` (`U ⊆ X`, `V ⊆ Y`) is embeddable under `χ : ↥(X ∪ Y).powerset → Bool` if `φ` has
monochromatic red (`true`) image, satisfies `(φ u).1 ∩ X = u.1.1` for all `u`, and maps the
minimum `U` to a superset of `U ∪ V`. -/
def IsEmbeddableWitness {α : Type*} [DecidableEq α] (X Y : Finset α)
    (χ : ↥(X ∪ Y).powerset → Bool) (U V : Finset α)
    (φ : {U' : ↥X.powerset // U ⊆ U'.1} ↪o ↥(X ∪ Y).powerset) : Prop :=
  ∃ hU : U ⊆ X, V ⊆ Y ∧ (∀ u, χ (φ u) = true) ∧ (∀ u, (φ u).1 ∩ X = u.1.1) ∧
    U ∪ V ⊆ (φ ⟨⟨U, Finset.mem_powerset.mpr hU⟩, Finset.Subset.refl U⟩).1

lemma isEmbeddableWitness_def {α : Type*} [DecidableEq α] (X Y : Finset α)
    (χ : ↥(X ∪ Y).powerset → Bool) (U V : Finset α)
    (φ : {U' : ↥X.powerset // U ⊆ U'.1} ↪o ↥(X ∪ Y).powerset) :
    IsEmbeddableWitness X Y χ U V φ =
      (∃ hU : U ⊆ X, V ⊆ Y ∧ (∀ u, χ (φ u) = true) ∧ (∀ u, (φ u).1 ∩ X = u.1.1) ∧
        U ∪ V ⊆ (φ ⟨⟨U, Finset.mem_powerset.mpr hU⟩, Finset.Subset.refl U⟩).1) := rfl

@[scoped simp, scoped grind =]
lemma isEmbeddableWitness_iff {α : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → Bool} {U V : Finset α}
    {φ : {U' : ↥X.powerset // U ⊆ U'.1} ↪o ↥(X ∪ Y).powerset} :
    IsEmbeddableWitness X Y χ U V φ ↔
      ∃ hU : U ⊆ X, V ⊆ Y ∧ (∀ u, χ (φ u) = true) ∧ (∀ u, (φ u).1 ∩ X = u.1.1) ∧
        U ∪ V ⊆ (φ ⟨⟨U, Finset.mem_powerset.mpr hU⟩, Finset.Subset.refl U⟩).1 := Iff.rfl

/-- A pair `(U, V)` (`U ⊆ X`, `V ⊆ Y`) is embeddable in `↥(X ∪ Y).powerset` under `χ` if there
exists an order embedding witnessing `Papers.arxiv_2110_07648.IsEmbeddableWitness X Y χ U V`. -/
def IsEmbeddable {α : Type*} [DecidableEq α] (X Y : Finset α)
    (χ : ↥(X ∪ Y).powerset → Bool) (U V : Finset α) : Prop :=
  ∃ φ, IsEmbeddableWitness X Y χ U V φ

lemma isEmbeddable_def {α : Type*} [DecidableEq α] (X Y : Finset α)
    (χ : ↥(X ∪ Y).powerset → Bool) (U V : Finset α) :
    IsEmbeddable X Y χ U V = ∃ φ, IsEmbeddableWitness X Y χ U V φ := rfl

/-- Characterization of `Papers.arxiv_2110_07648.IsEmbeddable` via existence of an
`Papers.arxiv_2110_07648.IsEmbeddableWitness`. -/
@[scoped grind =]
lemma isEmbeddable_iff_exists_witness {α : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → Bool} {U V : Finset α} :
    IsEmbeddable X Y χ U V ↔ ∃ φ, IsEmbeddableWitness X Y χ U V φ := Iff.rfl

private def emptyUpperConeIso {α : Type*} (X : Finset α) :
    ↥X.powerset ≃o {U' : ↥X.powerset // (∅ : Finset α) ⊆ U'.1} :=
  { toFun := fun U' ↦ ⟨U', Finset.empty_subset U'.1⟩, invFun := Subtype.val
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- The pair `(∅, ∅)` is embeddable in `↥(X ∪ Y).powerset` under `χ` if and only if `χ` contains
a monochromatic red (`true`) `X`-good copy of `↥X.powerset`. -/
@[scoped simp]
theorem isEmbeddable_empty_iff {α : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → Bool} :
    IsEmbeddable X Y χ ∅ ∅ ↔ HasMonoGoodCubeCopy X (X ∪ Y) χ true := by
  rw [isEmbeddable_iff_exists_witness, hasMonoGoodCubeCopy_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, -, -, hred, hinter, -⟩
    exact ⟨(emptyUpperConeIso X).toOrderEmbedding.trans φ,
      isGoodCubeEmbedding_iff.mpr fun U' ↦ hinter ⟨U', Finset.empty_subset U'.1⟩,
      fun U' ↦ hred ⟨U', Finset.empty_subset U'.1⟩⟩
  · rintro ⟨ψ, hgood, hred⟩
    rw [isGoodCubeEmbedding_iff] at hgood
    exact ⟨(emptyUpperConeIso X).symm.toOrderEmbedding.trans ψ, Finset.empty_subset X,
      Finset.empty_subset Y, fun u ↦ hred u.1, fun u ↦ hgood u.1, Finset.empty_subset _⟩

/-- The pair `(∅, ∅)` is not embeddable in `↥(X ∪ Y).powerset` under `χ` if and only if `χ`
contains no monochromatic red (`true`) `X`-good copy of `↥X.powerset`. -/
theorem not_isEmbeddable_empty_iff {α : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → Bool} :
    ¬ IsEmbeddable X Y χ ∅ ∅ ↔ ¬ HasMonoGoodCubeCopy X (X ∪ Y) χ true :=
  not_congr isEmbeddable_empty_iff

/-- If `U ⊆ X` and `(U, Y)` is colored blue (`false`), then `(U, Y)` is not embeddable. -/
theorem not_isEmbeddable_top_of_blue {α : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → Bool} {U : Finset α} (hU : U ⊆ X)
    (hblue : χ ⟨U ∪ Y, Finset.mem_powerset.mpr
      (Finset.union_subset_union hU (Finset.Subset.refl Y))⟩ = false) :
    ¬ IsEmbeddable X Y χ U Y := by
  rintro ⟨φ, _, _, hred, hinter, hbot⟩
  let u₀ : {U' : ↥X.powerset // U ⊆ U'.1} := ⟨⟨U, Finset.mem_powerset.mpr hU⟩, Finset.Subset.refl U⟩
  have hu₀ : (φ u₀).1 ∩ X = U := hinter u₀
  have hsub : (φ u₀).1 ⊆ U ∪ Y := fun z hz ↦ by
    rcases Finset.mem_union.mp (Finset.mem_powerset.mp (φ u₀).2 hz) with hzX | hzY
    · exact Finset.mem_union_left Y (hu₀ ▸ Finset.mem_inter.mpr ⟨hz, hzX⟩)
    · exact Finset.mem_union_right U hzY
  have heq : φ u₀ = ⟨U ∪ Y, Finset.mem_powerset.mpr
      (Finset.union_subset_union hU (Finset.Subset.refl Y))⟩ :=
    Subtype.ext (Finset.Subset.antisymm hsub hbot)
  exact Bool.false_ne_true (hblue.symm.trans (heq ▸ hred u₀))

end EmbeddableDefs

/-! ### 2. Recursive Characterization of Embeddability and Blue Extensions -/

section EmbeddableCharacterization

private lemma inter_left_of_disjoint {α : Type*} [DecidableEq α] {X Y U V : Finset α}
    (hdisj : Disjoint X Y) (hU : U ⊆ X) (hV : V ⊆ Y) : (U ∪ V) ∩ X = U := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU,
    Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hV), Finset.union_empty]

private lemma inter_right_of_disjoint {α : Type*} [DecidableEq α] {X Y U V : Finset α}
    (hdisj : Disjoint X Y) (hU : U ⊆ X) (hV : V ⊆ Y) : (U ∪ V) ∩ Y = V := by
  rw [Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hU), Finset.empty_union,
    Finset.inter_eq_left.mpr hV]

private lemma eq_union_inter_right {α : Type*} [DecidableEq α] {X Y U : Finset α}
    (w : ↥(X ∪ Y).powerset) (hw : w.1 ∩ X = U) : w.1 = U ∪ (w.1 ∩ Y) := by
  calc w.1 = w.1 ∩ (X ∪ Y) := (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp w.2)).symm
    _ = (w.1 ∩ X) ∪ (w.1 ∩ Y) := Finset.inter_union_distrib_left w.1 X Y
    _ = U ∪ (w.1 ∩ Y) := by rw [hw]

private lemma isEmbeddable_imp_or {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    {U V : Finset α} (hU : U ⊆ X) (hV : V ⊆ Y) (hemb : IsEmbeddable X Y χ U V) :
    (χ ⟨U ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU hV)⟩ = false ∧
      ∃ V' ⊆ Y, V ⊂ V' ∧ IsEmbeddable X Y χ U V') ∨
    (χ ⟨U ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU hV)⟩ = true ∧
      ∀ U' ⊆ X, U ⊂ U' → IsEmbeddable X Y χ U' V) := by
  obtain ⟨φ, _, _, hred, hinter, hbot⟩ := hemb
  let u₀ : {U' : ↥X.powerset // U ⊆ U'.1} := ⟨⟨U, Finset.mem_powerset.mpr hU⟩, Finset.Subset.refl U⟩
  cases hcol : χ ⟨U ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU hV)⟩
  · left
    refine ⟨rfl, (φ u₀).1 ∩ Y, Finset.inter_subset_right, ?_, φ, hU, Finset.inter_subset_right,
      hred, hinter, (eq_union_inter_right (φ u₀) (hinter u₀)).symm.subset⟩
    have hVV' : V ⊆ (φ u₀).1 ∩ Y := by
      rw [← inter_right_of_disjoint hdisj hU hV]; exact Finset.inter_subset_inter_right hbot
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hVV', fun hEq ↦ ?_⟩
    have hφ_eq : φ u₀ = ⟨U ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU hV)⟩ :=
      Subtype.ext ((eq_union_inter_right (φ u₀) (hinter u₀)).trans (by rw [← hEq]))
    exact Bool.false_ne_true (hcol.symm.trans (hφ_eq ▸ hred u₀))
  · right
    refine ⟨rfl, fun U' hU' hUU' ↦ ?_⟩
    let ι : {W : ↥X.powerset // U' ⊆ W.1} ↪o {W : ↥X.powerset // U ⊆ W.1} :=
      OrderEmbedding.ofMapLEIff (fun w ↦ ⟨w.1, hUU'.subset.trans w.2⟩) (fun _ _ ↦ Iff.rfl)
    refine ⟨ι.trans φ, hU', hV, fun w ↦ hred (ι w), fun w ↦ hinter (ι w), ?_⟩
    let w₀ : {W : ↥X.powerset // U' ⊆ W.1} :=
      ⟨⟨U', Finset.mem_powerset.mpr hU'⟩, Finset.Subset.refl U'⟩
    have hw₀ : (φ (ι w₀)).1 ∩ X = U' := hinter (ι w₀)
    have hV_sub : V ⊆ (φ (ι w₀)).1 :=
      Finset.subset_union_right.trans (hbot.trans (φ.monotone (show u₀ ≤ ι w₀ from hUU'.subset)))
    exact Finset.union_subset (hw₀.symm.subset.trans Finset.inter_subset_left) hV_sub

private lemma exists_min_card_mem {α : Type*} (S : Finset (Finset α)) (hne : S.Nonempty) :
    ∃ W ∈ S, ∀ W' ∈ S, W' ⊆ W → W = W' := by
  obtain ⟨W, hW, hmin⟩ := S.exists_min_image Finset.card hne
  exact ⟨W, hW, fun W' hW' hsub ↦ (Finset.eq_of_subset_of_card_le hsub (hmin W' hW')).symm⟩

private lemma false_of_two_incomparable_blue_below_top {α : Type*} [DecidableEq α]
    {X Y U' V W₁ W₂ : Finset α} (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false)
    (hU'X : U' ⊆ X) (hV : V ⊆ Y) (hW₁X : W₁ ⊆ X) (hW₂X : W₂ ⊆ X)
    (hW₁U' : W₁ ⊆ U') (hW₂U' : W₂ ⊆ U') (hn12 : ¬ W₁ ⊆ W₂) (hn21 : ¬ W₂ ⊆ W₁)
    (hW₁blue : χ ⟨W₁ ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hW₁X hV)⟩ = false)
    (hW₂blue : χ ⟨W₂ ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hW₂X hV)⟩ = false)
    (htop_blue : χ ⟨U' ∪ Y, Finset.mem_powerset.mpr
      (Finset.union_subset_union hU'X (Finset.Subset.refl Y))⟩ = false) : False := by
  let Qblue := {q : ↥(X ∪ Y).powerset // χ q = false}
  let qTop : Qblue := ⟨⟨U' ∪ Y, Finset.mem_powerset.mpr
    (Finset.union_subset_union hU'X (Finset.Subset.refl Y))⟩, htop_blue⟩
  let q₁ : Qblue := ⟨⟨W₁ ∪ V, Finset.mem_powerset.mpr
    (Finset.union_subset_union hW₁X hV)⟩, hW₁blue⟩
  let q₂ : Qblue := ⟨⟨W₂ ∪ V, Finset.mem_powerset.mpr
    (Finset.union_subset_union hW₂X hV)⟩, hW₂blue⟩
  have hnot_12 : ¬ q₁ ≤ q₂ := fun hle ↦ hn12 <| by
    rw [← inter_left_of_disjoint hdisj hW₁X hV, ← inter_left_of_disjoint hdisj hW₂X hV]
    exact Finset.inter_subset_inter_right hle
  have hnot_21 : ¬ q₂ ≤ q₁ := fun hle ↦ hn21 <| by
    rw [← inter_left_of_disjoint hdisj hW₂X hV, ← inter_left_of_disjoint hdisj hW₁X hV]
    exact Finset.inter_subset_inter_right hle
  have hq₁_lt : q₁ < qTop := lt_of_le_of_ne (Finset.union_subset_union hW₁U' hV) fun heq ↦ by
    have hval : W₁ ∪ V = U' ∪ Y := congrArg (fun z : Qblue ↦ z.1.1) heq
    have hEqX : W₁ = U' := by
      rw [← inter_left_of_disjoint hdisj hW₁X hV, hval,
        inter_left_of_disjoint hdisj hU'X (Finset.Subset.refl Y)]
    exact hn21 (hEqX ▸ hW₂U')
  have hq₂_lt : q₂ < qTop := lt_of_le_of_ne (Finset.union_subset_union hW₂U' hV) fun heq ↦ by
    have hval : W₂ ∪ V = U' ∪ Y := congrArg (fun z : Qblue ↦ z.1.1) heq
    have hEqX : W₂ = U' := by
      rw [← inter_left_of_disjoint hdisj hW₂X hV, hval,
        inter_left_of_disjoint hdisj hU'X (Finset.Subset.refl Y)]
    exact hn12 (hEqX ▸ hW₁U')
  apply hfree; rw [hasMonoPosetCopy_iff_hasPosetPattern, FanPoset.hasPosetPattern_iff]
  refine ⟨qTop, {q₁, q₂}, Finset.card_pair fun h ↦ hnot_12 h.le, fun a ha b hb hne hle ↦ ?_,
    fun a ha ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne rfl
    · exact hnot_12 hle
    · exact hnot_21 hle
    · exact hne rfl
  · rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hq₁_lt
    · rw [Finset.mem_singleton.mp ha']; exact hq₂_lt

private lemma isEmbeddable_of_red_forall_ssubset {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false)
    {U V : Finset α} (hU : U ⊆ X) (hV : V ⊆ Y)
    (hred_UV : χ ⟨U ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU hV)⟩ = true)
    (hex : ∀ U' ⊆ X, U ⊂ U' → IsEmbeddable X Y χ U' V) :
    IsEmbeddable X Y χ U V := by
  classical
  let B : Finset α → Finset (Finset α) := fun U' ↦
    X.powerset.filter fun W ↦ U ⊆ W ∧ W ⊆ U' ∧
      ∃ hWX : W ⊆ X,
        χ ⟨W ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hWX hV)⟩ = false
  let minB : Finset α → Finset (Finset α) := fun U' ↦
    (B U').filter fun W ↦ ∀ W' ∈ B U', W' ⊆ W → W = W'
  have hB_ssub : ∀ {U' W : Finset α}, W ∈ B U' → W ⊆ X ∧ U ⊂ W ∧ W ⊆ U' := by
    intro U' W hW
    obtain ⟨hWX_mem, hUW, hWU', _, hblue⟩ := Finset.mem_filter.mp hW
    refine ⟨Finset.mem_powerset.mp hWX_mem, Finset.ssubset_iff_subset_ne.mpr ⟨hUW, ?_⟩, hWU'⟩
    rintro rfl; exact Bool.false_ne_true (hblue.symm.trans hred_UV)
  have hminB_sub_B : ∀ U' : Finset α, minB U' ⊆ B U' := fun _ ↦ Finset.filter_subset _ _
  have hminB_mono : ∀ {U₁ U₂ : Finset α}, U₁ ⊆ U₂ → minB U₁ ⊆ minB U₂ := by
    intro U₁ U₂ h12 W hW
    obtain ⟨hWB₁, hWmin⟩ := Finset.mem_filter.mp hW
    obtain ⟨hWX_mem, hUW, hWU₁, hblue⟩ := Finset.mem_filter.mp hWB₁
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hWX_mem, hUW, hWU₁.trans h12, hblue⟩, ?_⟩
    intro W' hW'B₂ hW'W
    obtain ⟨hW'X_mem, hUW', -, hblue'⟩ := Finset.mem_filter.mp hW'B₂
    exact hWmin W' (Finset.mem_filter.mpr ⟨hW'X_mem, hUW', hW'W.trans hWU₁, hblue'⟩) hW'W
  have hbiUnion_mem : ∀ {U' : Finset α}, (minB U').card = 1 →
      (minB U').biUnion id ∈ minB U' := fun h1 ↦ by
    obtain ⟨W, hW⟩ := Finset.card_eq_one.mp h1
    rw [hW, Finset.singleton_biUnion, id_eq]; exact Finset.mem_singleton_self W
  let witnessOf : ∀ (W : Finset α), W ⊆ X → U ⊂ W →
      {U' : ↥X.powerset // W ⊆ U'.1} ↪o ↥(X ∪ Y).powerset :=
    fun W hWX hUW ↦ (hex W hWX hUW).choose
  have hwitness_spec : ∀ (W : Finset α) (hWX : W ⊆ X) (hUW : U ⊂ W),
      IsEmbeddableWitness X Y χ W V (witnessOf W hWX hUW) :=
    fun W hWX hUW ↦ (hex W hWX hUW).choose_spec
  let witnessStep : Finset α → ↥X.powerset → ↥(X ∪ Y).powerset := fun W u ↦
    if h : W ⊆ X ∧ U ⊂ W ∧ W ⊆ u.1 then witnessOf W h.1 h.2.1 ⟨u, h.2.2⟩
    else ⟨u.1 ∪ Y, Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp u.2) (Finset.Subset.refl Y))⟩
  let φVal : {U' : ↥X.powerset // U ⊆ U'.1} → ↥(X ∪ Y).powerset := fun u ↦
    if (minB u.1.1).card = 0 then ⟨u.1.1 ∪ V, Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp u.1.2) hV)⟩
    else if (minB u.1.1).card = 1 then witnessStep ((minB u.1.1).biUnion id) u.1
    else ⟨u.1.1 ∪ Y, Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp u.1.2) (Finset.Subset.refl Y))⟩
  have hφ_inter_X : ∀ u, (φVal u).1 ∩ X = u.1.1 := fun u ↦ by
    dsimp only [φVal]; split_ifs with h0 h1
    · exact inter_left_of_disjoint hdisj (Finset.mem_powerset.mp u.1.2) hV
    · have hp := hB_ssub (hminB_sub_B u.1.1 (hbiUnion_mem h1))
      simp only [witnessStep, hp, and_self, ↓reduceDIte]
      exact (hwitness_spec _ hp.1 hp.2.1).2.2.2.1 ⟨u.1, hp.2.2⟩
    · exact inter_left_of_disjoint hdisj (Finset.mem_powerset.mp u.1.2) (Finset.Subset.refl Y)
  have hV_sub_φ : ∀ u, V ⊆ (φVal u).1 := fun u ↦ by
    dsimp only [φVal]; split_ifs with h0 h1
    · exact Finset.subset_union_right
    · have hp := hB_ssub (hminB_sub_B u.1.1 (hbiUnion_mem h1))
      simp only [witnessStep, hp, and_self, ↓reduceDIte]
      obtain ⟨hWX, _, _, _, hbot⟩ := hwitness_spec _ hp.1 hp.2.1
      let w₀ : {U' : ↥X.powerset // (minB u.1.1).biUnion id ⊆ U'.1} :=
        ⟨⟨(minB u.1.1).biUnion id, Finset.mem_powerset.mpr hWX⟩, Finset.Subset.refl _⟩
      exact Finset.subset_union_right.trans
        (hbot.trans ((witnessOf _ hp.1 hp.2.1).monotone (show w₀ ≤ ⟨u.1, hp.2.2⟩ from hp.2.2)))
    · exact hV.trans Finset.subset_union_right
  have hφ_red : ∀ u, χ (φVal u) = true := fun u ↦ by
    dsimp only [φVal]; split_ifs with h0 h1
    · by_contra hnot
      have hblue : χ ⟨u.1.1 ∪ V, Finset.mem_powerset.mpr
          (Finset.union_subset_union (Finset.mem_powerset.mp u.1.2) hV)⟩ = false :=
        Bool.eq_false_iff.mpr hnot
      have hmemB : u.1.1 ∈ B u.1.1 := Finset.mem_filter.mpr
        ⟨u.1.2, u.2, Finset.Subset.refl _, Finset.mem_powerset.mp u.1.2, hblue⟩
      obtain ⟨W, hWB, hWmin⟩ := exists_min_card_mem (B u.1.1) ⟨u.1.1, hmemB⟩
      exact Finset.notMem_empty W
        (Finset.card_eq_zero.mp h0 ▸ Finset.mem_filter.mpr ⟨hWB, hWmin⟩)
    · have hp := hB_ssub (hminB_sub_B u.1.1 (hbiUnion_mem h1))
      simp only [witnessStep, hp, and_self, ↓reduceDIte]
      exact (hwitness_spec _ hp.1 hp.2.1).2.2.1 ⟨u.1, hp.2.2⟩
    · by_contra hnot
      obtain ⟨W₁, hW₁, W₂, hW₂, hW_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (minB u.1.1).card)
      obtain ⟨hW₁B, hW₁min⟩ := Finset.mem_filter.mp hW₁
      obtain ⟨hW₂B, hW₂min⟩ := Finset.mem_filter.mp hW₂
      obtain ⟨hW₁X, -, hW₁u, _, hW₁blue⟩ := Finset.mem_filter.mp hW₁B
      obtain ⟨hW₂X, -, hW₂u, _, hW₂blue⟩ := Finset.mem_filter.mp hW₂B
      exact false_of_two_incomparable_blue_below_top hdisj hfree
        (Finset.mem_powerset.mp u.1.2) hV
        (Finset.mem_powerset.mp hW₁X) (Finset.mem_powerset.mp hW₂X) hW₁u hW₂u
        (fun hsub ↦ hW_ne (hW₂min W₁ hW₁B hsub).symm)
        (fun hsub ↦ hW_ne (hW₁min W₂ hW₂B hsub))
        hW₁blue hW₂blue (Bool.eq_false_iff.mpr hnot)
  have hφ_map_le : ∀ u₁ u₂, φVal u₁ ≤ φVal u₂ ↔ u₁ ≤ u₂ := fun u₁ u₂ ↦ by
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · change u₁.1.1 ⊆ u₂.1.1
      rw [← hφ_inter_X u₁, ← hφ_inter_X u₂]; exact Finset.inter_subset_inter_right hle
    · have hsub_minB : minB u₁.1.1 ⊆ minB u₂.1.1 := hminB_mono hle
      have hcard_le : (minB u₁.1.1).card ≤ (minB u₂.1.1).card := Finset.card_le_card hsub_minB
      by_cases h0 : (minB u₁.1.1).card = 0
      · have hφ₁ : (φVal u₁).1 = u₁.1.1 ∪ V := by simp only [φVal, h0, ↓reduceIte]
        change (φVal u₁).1 ⊆ (φVal u₂).1; rw [hφ₁]
        have hu₂_sub : u₂.1.1 ⊆ (φVal u₂).1 := by
          rw [← hφ_inter_X u₂]; exact Finset.inter_subset_left
        exact Finset.union_subset ((show u₁.1.1 ⊆ u₂.1.1 from hle).trans hu₂_sub) (hV_sub_φ u₂)
      · by_cases h2 : 2 ≤ (minB u₂.1.1).card
        · have hnot0 : ¬ (minB u₂.1.1).card = 0 := by omega
          have hnot1 : ¬ (minB u₂.1.1).card = 1 := by omega
          have hφ₂ : (φVal u₂).1 = u₂.1.1 ∪ Y := by simp only [φVal, hnot0, hnot1, ↓reduceIte]
          change (φVal u₁).1 ⊆ (φVal u₂).1
          rw [hφ₂, eq_union_inter_right (φVal u₁) (hφ_inter_X u₁)]
          exact Finset.union_subset_union hle Finset.inter_subset_right
        · have h1₁ : (minB u₁.1.1).card = 1 := by omega
          have hminB_eq : minB u₁.1.1 = minB u₂.1.1 :=
            Finset.eq_of_subset_of_card_le hsub_minB (by omega)
          have hp₁ := hB_ssub (hminB_sub_B u₁.1.1 (hbiUnion_mem h1₁))
          have hp₂ : (minB u₁.1.1).biUnion id ⊆ X ∧ U ⊂ (minB u₁.1.1).biUnion id ∧
              (minB u₁.1.1).biUnion id ⊆ u₂.1.1 := ⟨hp₁.1, hp₁.2.1, hp₁.2.2.trans hle⟩
          have hφ₁ : φVal u₁ = witnessOf _ hp₁.1 hp₁.2.1 ⟨u₁.1, hp₁.2.2⟩ := by
            simp only [φVal, h1₁, Nat.one_ne_zero, ↓reduceIte, witnessStep, hp₁, and_self,
              ↓reduceDIte]
          have hφ₂ : φVal u₂ = witnessOf _ hp₁.1 hp₁.2.1 ⟨u₂.1, hp₂.2.2⟩ := by
            dsimp only [φVal]; rw [← hminB_eq]
            simp only [h1₁, Nat.one_ne_zero, ↓reduceIte, witnessStep, hp₂, and_self, ↓reduceDIte]
          rw [hφ₁, hφ₂]; exact (witnessOf _ hp₁.1 hp₁.2.1).monotone hle
  refine ⟨OrderEmbedding.ofMapLEIff φVal hφ_map_le, hU, hV, hφ_red, hφ_inter_X, ?_⟩
  let u₀ : {U' : ↥X.powerset // U ⊆ U'.1} := ⟨⟨U, Finset.mem_powerset.mpr hU⟩, Finset.Subset.refl U⟩
  have hminB_u₀ : (minB u₀.1.1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro W hW
    have hp := hB_ssub (hminB_sub_B U hW)
    exact hp.2.1.ne (Finset.Subset.antisymm hp.2.1.subset hp.2.2)
  change U ∪ V ⊆ (φVal u₀).1
  simp only [φVal, hminB_u₀, ↓reduceIte]; exact Finset.Subset.rfl

/-- Recursive characterization of embeddable vertices in a blue `FanPoset 2`-free coloring of
`↥(X ∪ Y).powerset` (`Disjoint X Y`, `U ⊆ X`, `V ⊆ Y`): `(U, V)` is embeddable if and only if
either `(U, V)` is blue (`false`) and `(U, V')` is embeddable for some strict `Y`-superset
`V ⊂ V' ⊆ Y`, or `(U, V)` is red (`true`) and `(U', V)` is embeddable for every strict
`X`-superset `U ⊂ U' ⊆ X`. -/
theorem isEmbeddable_iff {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false)
    {U V : Finset α} (hU : U ⊆ X) (hV : V ⊆ Y) :
    IsEmbeddable X Y χ U V ↔
      (χ ⟨U ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU hV)⟩ = false ∧
        ∃ V' ⊆ Y, V ⊂ V' ∧ IsEmbeddable X Y χ U V') ∨
      (χ ⟨U ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU hV)⟩ = true ∧
        ∀ U' ⊆ X, U ⊂ U' → IsEmbeddable X Y χ U' V) := by
  refine ⟨isEmbeddable_imp_or hdisj hU hV, ?_⟩
  rintro (⟨-, V', -, hVV', φ, _, _, hred, hinter, hbot⟩ | ⟨hred_UV, hex⟩)
  · exact ⟨φ, hU, hV, hred, hinter, (Finset.union_subset_union_right hVV'.subset).trans hbot⟩
  · exact isEmbeddable_of_red_forall_ssubset hdisj hfree hU hV hred_UV hex

/-- For disjoint `X` and `Y`, a blue `FanPoset 2`-free coloring `χ` of `↥(X ∪ Y).powerset`, and
`U ⊆ X`, `V ⊆ Y` such that `(U, V)` is not embeddable, there exists `U' ⊆ X` with `U ⊆ U'` such
that `(U', V)` is blue (`false`) and not embeddable. -/
theorem exists_blue_not_isEmbeddable_of_not_isEmbeddable_subset {α : Type*} [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false)
    {U V : Finset α} (hU : U ⊆ X) (hV : V ⊆ Y) (hnot : ¬ IsEmbeddable X Y χ U V) :
    ∃ (U' : Finset α) (hU' : U' ⊆ X), U ⊆ U' ∧
      χ ⟨U' ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU' hV)⟩ = false ∧
      ¬ IsEmbeddable X Y χ U' V := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, X.card - U.card = m := ⟨_, rfl⟩
  induction m using Nat.strongRecOn generalizing U with
  | ind m ih =>
    cases hcol : χ ⟨U ∪ V, Finset.mem_powerset.mpr (Finset.union_subset_union hU hV)⟩
    · exact ⟨U, hU, Finset.Subset.refl U, hcol, hnot⟩
    · have hnot_all : ¬ ∀ U₁ ⊆ X, U ⊂ U₁ → IsEmbeddable X Y χ U₁ V := fun hall ↦
        hnot ((isEmbeddable_iff hdisj hfree hU hV).mpr (Or.inr ⟨hcol, hall⟩))
      push Not at hnot_all
      obtain ⟨U₁, hU₁, hUU₁, hnot₁⟩ := hnot_all
      have hlt : U.card < U₁.card := Finset.card_lt_card hUU₁
      have hle : U₁.card ≤ X.card := Finset.card_le_card hU₁
      obtain ⟨U', hU', hU₁U', hblue, hnot'⟩ := ih (X.card - U₁.card) (by omega) hU₁ hnot₁ rfl
      exact ⟨U', hU', hUU₁.subset.trans hU₁U', hblue, hnot'⟩

/-- For disjoint `X` and `Y`, a blue `FanPoset 2`-free coloring `χ` of `↥(X ∪ Y).powerset`,
`U ⊆ X`, and `S : FactorialTree ↥Y` such that `(U, S.support)` is not embeddable, there exists
`U' ⊆ X` with `U ⊆ U'` such that `(U', S.support)` is blue (`false`) and not embeddable. -/
theorem exists_blue_not_isEmbeddable_of_not_isEmbeddable {α : Type*} [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false)
    {U : Finset α} (hU : U ⊆ X) (S : FactorialTree ↥Y)
    (hnot : ¬ IsEmbeddable X Y χ U S.support) :
    ∃ (U' : Finset α) (hU' : U' ⊆ X), U ⊆ U' ∧
      χ ⟨U' ∪ S.support,
        Finset.mem_powerset.mpr (Finset.union_subset_union hU' S.support_subset)⟩ = false ∧
      ¬ IsEmbeddable X Y χ U' S.support :=
  exists_blue_not_isEmbeddable_of_not_isEmbeddable_subset hdisj hfree hU S.support_subset hnot

end EmbeddableCharacterization

/-! ### 3. Weak $\mathcal{Y}$-Shrub Construction and the Duality Theorem -/

section DualityTheorem

private noncomputable def weakShrubXSeq {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false) :
    ℕ → FactorialTree ↥Y → Finset α
  | 0, s => by
    classical
    exact if h : ¬ IsEmbeddable X Y χ ∅ s.support then
      (exists_blue_not_isEmbeddable_of_not_isEmbeddable hdisj hfree
        (Finset.empty_subset X) s h).choose else ∅
  | n + 1, s => by
    classical
    let prev := weakShrubXSeq hdisj hfree n s.dropLast
    exact if h : ∃ hU : prev ⊆ X, ¬ IsEmbeddable X Y χ prev s.support then
      (exists_blue_not_isEmbeddable_of_not_isEmbeddable hdisj hfree h.1 s h.2).choose else ∅

/-- If `X` and `Y` are disjoint, `χ : ↥(X ∪ Y).powerset → Bool` contains no monochromatic blue
(`false`) copy of `FanPoset 2`, and `(∅, ∅)` is not embeddable, then `χ` contains a monochromatic
blue (`false`) weak `Y`-shrub. -/
theorem hasMonoWeakShrub_of_not_isEmbeddable_empty {α : Type*} [DecidableEq α]
    {X Y : Finset α} (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false)
    (hnot : ¬ IsEmbeddable X Y χ ∅ ∅) :
    HasMonoWeakShrub X Y χ false := by
  let seq := weakShrubXSeq hdisj hfree
  have hseq_spec : ∀ (n : ℕ) (s : FactorialTree ↥Y), s.size = n →
      ∃ hU : seq n s ⊆ X,
        χ ⟨seq n s ∪ s.support,
          Finset.mem_powerset.mpr (Finset.union_subset_union hU s.support_subset)⟩ = false ∧
        ¬ IsEmbeddable X Y χ (seq n s) s.support ∧
        (s ≠ ⊥ → seq (n - 1) s.dropLast ⊆ seq n s) := by
    intro n; induction n with
    | zero =>
      intro s hs
      have hs_bot : s = ⊥ := FactorialTree.size_eq_zero_iff.mp hs
      have hnot_s : ¬ IsEmbeddable X Y χ ∅ s.support := by
        rw [hs_bot, FactorialTree.support_bot]; exact hnot
      have hdef : seq 0 s = (exists_blue_not_isEmbeddable_of_not_isEmbeddable hdisj hfree
          (Finset.empty_subset X) s hnot_s).choose := by
        simp only [seq, weakShrubXSeq, hnot_s, not_false_eq_true, ↓reduceDIte]
      obtain ⟨hU, -, hblue, hnot'⟩ := (exists_blue_not_isEmbeddable_of_not_isEmbeddable hdisj hfree
        (Finset.empty_subset X) s hnot_s).choose_spec
      exact ⟨hdef ▸ hU, by simpa only [hdef] using hblue, hdef ▸ hnot',
        fun hne ↦ (hne hs_bot).elim⟩
    | succ n ih =>
      intro s hs
      have hs_ne : s ≠ ⊥ := FactorialTree.size_pos_iff.mp (by omega)
      have hp_size : s.dropLast.size = n := by
        have := FactorialTree.size_dropLast_add_one hs_ne; omega
      obtain ⟨hUp, hblue_p, hnot_p, -⟩ := ih s.dropLast hp_size
      have hssub : s.dropLast.support ⊂ s.support :=
        FactorialTree.support_strictMono (FactorialTree.dropLast_lt hs_ne)
      have hnot_s : ¬ IsEmbeddable X Y χ (seq n s.dropLast) s.support := fun hemb ↦
        hnot_p ((isEmbeddable_iff hdisj hfree hUp s.dropLast.support_subset).mpr
          (Or.inl ⟨hblue_p, s.support, s.support_subset, hssub, hemb⟩))
      have hex : ∃ hU : seq n s.dropLast ⊆ X, ¬ IsEmbeddable X Y χ (seq n s.dropLast) s.support :=
        ⟨hUp, hnot_s⟩
      have hdef : seq (n + 1) s = (exists_blue_not_isEmbeddable_of_not_isEmbeddable hdisj hfree
          hex.1 s hex.2).choose := by simp only [seq, weakShrubXSeq, hex, ↓reduceDIte]
      obtain ⟨hU, hsub, hblue, hnot'⟩ :=
        (exists_blue_not_isEmbeddable_of_not_isEmbeddable hdisj hfree hex.1 s hex.2).choose_spec
      exact ⟨hdef ▸ hU, by simpa only [hdef] using hblue, hdef ▸ hnot', fun _ ↦ hdef ▸ hsub⟩
  let U_of : FactorialTree ↥Y → Finset α := fun s ↦ seq s.size s
  have hU_sub : ∀ s, U_of s ⊆ X := fun s ↦ (hseq_spec s.size s rfl).1
  have hU_blue : ∀ s, χ ⟨U_of s ∪ s.support,
      Finset.mem_powerset.mpr (Finset.union_subset_union (hU_sub s) s.support_subset)⟩ = false :=
    fun s ↦ (hseq_spec s.size s rfl).2.1
  have hU_dropLast : ∀ s : FactorialTree ↥Y, s ≠ ⊥ → U_of s.dropLast ⊆ U_of s := fun s hs_ne ↦ by
    have hstep := (hseq_spec s.size s rfl).2.2.2 hs_ne
    rwa [← FactorialTree.size_dropLast s] at hstep
  have hU_mono : ∀ {t s : FactorialTree ↥Y}, t ≤ s → U_of t ⊆ U_of s := by
    intro t s hts
    obtain ⟨m, hm⟩ : ∃ m : ℕ, s.size - t.size = m := ⟨_, rfl⟩
    induction m generalizing s with
    | zero => rw [(FactorialTree.le_iff_eq_of_size_le (by omega)).mp hts]
    | succ m ih =>
      have hs_ne : s ≠ ⊥ := FactorialTree.size_pos_iff.mp (by omega)
      have hlt : t < s := FactorialTree.lt_iff_le_and_size_lt.mpr ⟨hts, by omega⟩
      have htle : t ≤ s.dropLast := (FactorialTree.lt_iff_le_dropLast hs_ne t).mp hlt
      have hsize_p : s.dropLast.size - t.size = m := by
        have := FactorialTree.size_dropLast_add_one hs_ne; omega
      exact (ih htle hsize_p).trans (hU_dropLast s hs_ne)
  let τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset := fun s ↦
    ⟨U_of s ∪ s.support,
      Finset.mem_powerset.mpr (Finset.union_subset_union (hU_sub s) s.support_subset)⟩
  rw [hasMonoWeakShrub_iff_exists_weakShrubMap]
  refine ⟨τ, isWeakShrubMap_iff.mpr ⟨fun s ↦ ?_, fun t s hts ↦ ?_⟩, hU_blue⟩
  · exact inter_right_of_disjoint hdisj (hU_sub s) s.support_subset
  · refine lt_of_le_of_ne (Finset.union_subset_union (hU_mono hts.le)
      (FactorialTree.support_mono hts.le)) fun heq ↦ ?_
    have hval : U_of t ∪ t.support = U_of s ∪ s.support := congrArg Subtype.val heq
    have hsupp_eq : t.support = s.support := by
      rw [← inter_right_of_disjoint hdisj (hU_sub t) t.support_subset,
        ← inter_right_of_disjoint hdisj (hU_sub s) s.support_subset, hval]
    exact (FactorialTree.support_strictMono hts).ne hsupp_eq

/-- No `Bool`-coloring `χ` of `↥(X ∪ Y).powerset` simultaneously contains a red (`true`) `X`-good
copy of `↥X.powerset` and a blue (`false`) `Y`-shrub. -/
theorem not_hasMonoGoodCubeCopy_and_hasMonoShrub {α : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → Bool} :
    ¬ (HasMonoGoodCubeCopy X (X ∪ Y) χ true ∧ HasMonoShrub X Y χ false) := by
  rintro ⟨hcube, hshrub⟩
  rw [hasMonoGoodCubeCopy_iff] at hcube
  rw [hasMonoShrub_iff_exists_goodTreeEmbedding] at hshrub
  obtain ⟨φ, hφ_good, hφ_red⟩ := hcube
  obtain ⟨τ, hτ_good, hτ_blue⟩ := hshrub
  rw [isGoodCubeEmbedding_iff] at hφ_good
  rw [isGoodTreeEmbedding_iff] at hτ_good
  let xPart : FactorialTree ↥Y → ↥X.powerset :=
    fun s ↦ ⟨(τ s).1 ∩ X, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  have hτ_decomp : ∀ s : FactorialTree ↥Y, (τ s).1 = (xPart s).1 ∪ s.support := fun s ↦ by
    rw [eq_union_inter_right (τ s) rfl, hτ_good s]
  have hstep : ∀ m : ℕ, ∃ s : FactorialTree ↥Y,
      s.support ⊂ (φ (xPart s)).1 ∩ Y ∧ m + 1 ≤ ((φ (xPart s)).1 ∩ Y).card := by
    intro m; induction m with
    | zero =>
      have hne : (∅ : Finset α) ≠ (φ (xPart ⊥)).1 ∩ Y := fun hEq ↦ by
        have hφ_eq : φ (xPart ⊥) = τ ⊥ := Subtype.ext <| by
          rw [eq_union_inter_right (φ (xPart ⊥)) (hφ_good (xPart ⊥)), ← hEq,
            hτ_decomp ⊥, FactorialTree.support_bot]
        exact Bool.false_ne_true ((hτ_blue ⊥).symm.trans (hφ_eq ▸ hφ_red (xPart ⊥)))
      exact ⟨⊥, (FactorialTree.support_bot (Y := Y)).symm ▸
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, hne⟩,
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne.symm)⟩
    | succ m ih =>
      obtain ⟨s, hssub, hcard⟩ := ih
      obtain ⟨s', hss', hsupp'⟩ :=
        FactorialTree.exists_gt_with_support_eq hssub Finset.inter_subset_right
      have hx_le : xPart s ≤ xPart s' := Finset.inter_subset_inter_right (τ.monotone hss'.le)
      have hV_sub : s'.support ⊆ (φ (xPart s')).1 ∩ Y := by
        rw [hsupp']; exact Finset.inter_subset_inter_right (φ.monotone hx_le)
      have hV_ne : s'.support ≠ (φ (xPart s')).1 ∩ Y := fun hV_eq ↦ by
        have hφ_eq : φ (xPart s') = τ s' := Subtype.ext <| by
          rw [eq_union_inter_right (φ (xPart s')) (hφ_good (xPart s')), ← hV_eq, hτ_decomp s']
        exact Bool.false_ne_true ((hτ_blue s').symm.trans (hφ_eq ▸ hφ_red (xPart s')))
      have hV_ssub : s'.support ⊂ (φ (xPart s')).1 ∩ Y :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hV_sub, hV_ne⟩
      have hcard_lt : s'.support.card < ((φ (xPart s')).1 ∩ Y).card := Finset.card_lt_card hV_ssub
      rw [hsupp'] at hcard_lt
      exact ⟨s', hV_ssub, by omega⟩
  obtain ⟨s, -, hcard⟩ := hstep Y.card
  have hle : ((φ (xPart s)).1 ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- Duality Theorem: for disjoint `X` and `Y` and any `Bool`-coloring `χ` of `↥(X ∪ Y).powerset`
with no monochromatic blue (`false`) copy of `FanPoset 2`, `χ` contains either a monochromatic red
(`true`) `X`-good copy of `↥X.powerset` or a monochromatic blue (`false`) `Y`-shrub, and never
both. -/
theorem duality_xor {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false) :
    Xor (HasMonoGoodCubeCopy X (X ∪ Y) χ true) (HasMonoShrub X Y χ false) := by
  by_cases hcube : HasMonoGoodCubeCopy X (X ∪ Y) χ true
  · exact Or.inl ⟨hcube, fun hshrub ↦ not_hasMonoGoodCubeCopy_and_hasMonoShrub ⟨hcube, hshrub⟩⟩
  · have hweak : HasMonoWeakShrub X Y χ false :=
      hasMonoWeakShrub_of_not_isEmbeddable_empty hdisj hfree (not_isEmbeddable_empty_iff.mpr hcube)
    exact Or.inr ⟨hasMonoShrub_of_hasMonoWeakShrub hweak hfree, hcube⟩

/-- Under `Disjoint X Y` and blue `FanPoset 2`-freeness, `χ` contains a red (`true`) `X`-good copy
of `↥X.powerset` if and only if `χ` contains no blue (`false`) `Y`-shrub. -/
theorem hasMonoGoodCubeCopy_iff_not_hasMonoShrub {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false) :
    HasMonoGoodCubeCopy X (X ∪ Y) χ true ↔ ¬ HasMonoShrub X Y χ false := by
  rcases duality_xor hdisj hfree with ⟨hcube, hnshrub⟩ | ⟨hshrub, hncube⟩
  · exact ⟨fun _ ↦ hnshrub, fun _ ↦ hcube⟩
  · exact ⟨fun h ↦ (hncube h).elim, fun h ↦ (h hshrub).elim⟩

/-- Under `Disjoint X Y` and blue `FanPoset 2`-freeness, `χ` contains no red (`true`) `X`-good copy
of `↥X.powerset` if and only if `χ` contains a blue (`false`) `Y`-shrub. -/
theorem not_hasMonoGoodCubeCopy_iff_hasMonoShrub {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hdisj : Disjoint X Y) {χ : ↥(X ∪ Y).powerset → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false) :
    ¬ HasMonoGoodCubeCopy X (X ∪ Y) χ true ↔ HasMonoShrub X Y χ false :=
  ⟨fun h ↦ by_contra fun hn ↦ h ((hasMonoGoodCubeCopy_iff_not_hasMonoShrub hdisj hfree).mpr hn),
   fun hs hc ↦ (hasMonoGoodCubeCopy_iff_not_hasMonoShrub hdisj hfree).mp hc hs⟩

end DualityTheorem

/-! ### 4. Uniform $k$-Subset Shrub Criterion on $\mathcal{Q}([n + k])$ -/

section DualityCorollary

private def powersetEqUnivOrderIso {α : Type*} [Fintype α] {Z : Finset α}
    (hZ : Z = Finset.univ) : ↥Z.powerset ≃o Finset α :=
  { toFun := Subtype.val
    invFun := fun s ↦ ⟨s, Finset.mem_powerset.mpr (hZ ▸ Finset.subset_univ s)⟩
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- For `n, k : ℕ` and any `Bool`-coloring `χ` of `Finset (Fin (n + k))` containing no
monochromatic blue (`false`) copy of `FanPoset 2`, `χ` contains no monochromatic red (`true`) copy
of `Finset (Fin n)` if and only if every `k`-element subset `Y` of `Fin (n + k)` admits a
monochromatic blue (`false`) `Y`-shrub (`HasMonoShrubOn Y χ false`). -/
theorem not_hasMonoPosetCopy_finset_iff_forall_hasMonoShrubOn {n k : ℕ}
    {χ : Finset (Fin (n + k)) → Bool}
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false) :
    ¬ HasMonoPosetCopy (Finset (Fin n)) χ true ↔
      ∀ Y ∈ (Finset.univ : Finset (Fin (n + k))).powersetCard k, HasMonoShrubOn Y χ false := by
  constructor
  · intro hnot_red Y hYmem
    obtain ⟨hYuniv, hYcard⟩ := Finset.mem_powersetCard.mp hYmem
    let X : Finset (Fin (n + k)) := Finset.univ \ Y
    have hdisj : Disjoint X Y :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hx).2 hy
    have hunion : X ∪ Y = Finset.univ := Finset.sdiff_union_of_subset hYuniv
    have hXcard : X.card = n := by
      have hcard_u : (X ∪ Y).card = n + k := by rw [hunion, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj, hYcard] at hcard_u; omega
    let χ' : ↥(X ∪ Y).powerset → Bool := fun w ↦ χ w.1
    have hfree' : ¬ HasMonoPosetCopy (FanPoset 2) χ' false := fun ⟨f, hf⟩ ↦
      hfree (hasMonoPosetCopy_iff.mpr
        ⟨f.trans (powersetEqUnivOrderIso hunion).toOrderEmbedding, hf⟩)
    have hnot_good : ¬ HasMonoGoodCubeCopy X (X ∪ Y) χ' true := fun hgood ↦ by
      obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp (hgood.hasMonoPosetCopy hXcard)
      exact hnot_red (hasMonoPosetCopy_iff.mpr
        ⟨f.trans (powersetEqUnivOrderIso hunion).toOrderEmbedding, hf⟩)
    exact (hasMonoShrub_compl_iff_hasMonoShrubOn Y χ false).mp
      ((not_hasMonoGoodCubeCopy_iff_hasMonoShrub hdisj hfree').mp hnot_good)
  · intro hall hred
    obtain ⟨f₀, hf₀⟩ := hasMonoPosetCopy_iff.mp hred
    let eU := powersetEqUnivOrderIso (rfl : (Finset.univ : Finset (Fin (n + k))) = Finset.univ)
    have hred' : HasMonoPosetCopy (Finset (Fin n))
        (fun w : ↥(Finset.univ : Finset (Fin (n + k))).powerset ↦ χ w.1) true :=
      hasMonoPosetCopy_iff.mpr ⟨f₀.trans eU.symm.toOrderEmbedding, hf₀⟩
    obtain ⟨X, hXuniv, hXcard, hgood_u⟩ := hasMonoPosetCopy_finset_fin_powerset_iff.mp hred'
    let Y : Finset (Fin (n + k)) := Finset.univ \ X
    have hYcard : Y.card = k := by
      rw [Finset.card_sdiff_of_subset hXuniv, Finset.card_univ, Fintype.card_fin, hXcard]; omega
    have hYmem : Y ∈ (Finset.univ : Finset (Fin (n + k))).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hYcard⟩
    have hX_compl : Finset.univ \ Y = X := by
      ext z; simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    have hshrub : HasMonoShrub X Y (fun u ↦ χ u.1) false :=
      hX_compl ▸ (hasMonoShrub_compl_iff_hasMonoShrubOn Y χ false).mpr (hall Y hYmem)
    have hunion : X ∪ Y = Finset.univ :=
      hX_compl ▸ Finset.sdiff_union_of_subset (Finset.subset_univ Y)
    obtain ⟨φ, hφ_good, hφ_red⟩ := hasMonoGoodCubeCopy_iff.mp hgood_u
    let eZ : ↥(Finset.univ : Finset (Fin (n + k))).powerset ≃o ↥(X ∪ Y).powerset :=
      { toFun := fun u ↦ ⟨u.1, hunion.symm ▸ u.2⟩, invFun := fun v ↦ ⟨v.1, hunion ▸ v.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    exact not_hasMonoGoodCubeCopy_and_hasMonoShrub
      ⟨hasMonoGoodCubeCopy_iff.mpr ⟨φ.trans eZ.toOrderEmbedding,
        isGoodCubeEmbedding_iff.mpr (isGoodCubeEmbedding_iff.mp hφ_good), hφ_red⟩, hshrub⟩

end DualityCorollary

/-! ### 5. Intended-Domain Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Nontrivial intended-domain witness realizing the red `X`-good cube branch of
`Order.duality_xor`: disjoint ground sets `X, Y : Finset (Fin 4)` with `|X| ≥ 2` and `|Y| ≥ 2`
and a non-constant blue `FanPoset 2`-free coloring `χ` admitting a red `X`-good copy of
`↥X.powerset` (and no blue `Y`-shrub). -/
theorem exists_duality_goodCubeCopy_witness :
    ∃ (X Y : Finset (Fin 4)) (χ : ↥(X ∪ Y).powerset → Bool),
      2 ≤ X.card ∧ 2 ≤ Y.card ∧ Disjoint X Y ∧ (∃ u, χ u = false) ∧ (∃ v, χ v = true) ∧
      ¬ HasMonoPosetCopy (FanPoset 2) χ false ∧ HasMonoGoodCubeCopy X (X ∪ Y) χ true ∧
      ¬ HasMonoShrub X Y χ false := by
  let X : Finset (Fin 4) := {0, 1}
  let Y : Finset (Fin 4) := {2, 3}
  have hdisj : Disjoint X Y := by decide
  let χ : ↥(X ∪ Y).powerset → Bool := fun w ↦ decide (w.1 ≠ ∅ ∧ w.1 ≠ {2})
  have hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false := by
    rw [hasMonoPosetCopy_iff]; rintro ⟨f, hf⟩
    have hmem : ∀ z, (f z).1 = ∅ ∨ (f z).1 = {2} := fun z ↦ by
      simpa only [χ, decide_eq_false_iff_not, not_and_or, not_not] using hf z
    have hcmp : f (.leaf 0) ≤ f (.leaf 1) ∨ f (.leaf 1) ≤ f (.leaf 0) := by
      rcases hmem (.leaf 0) with h0 | h0
      · exact Or.inl (show (f (.leaf 0)).1 ⊆ _ by simp [h0])
      · rcases hmem (.leaf 1) with h1 | h1
        · exact Or.inr (show (f (.leaf 1)).1 ⊆ _ by simp [h1])
        · exact Or.inl (show (f (.leaf 0)).1 ⊆ (f (.leaf 1)).1 by rw [h0, h1])
    rcases hcmp with h | h <;> exact absurd (f.map_rel_iff.mp h) (by decide)
  have h3Y : ({3} : Finset (Fin 4)) ⊆ Y := by decide
  let φ : ↥X.powerset ↪o ↥(X ∪ Y).powerset := OrderEmbedding.ofMapLEIff
    (fun u ↦ ⟨u.1 ∪ {3}, Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp u.2) h3Y)⟩)
    fun u₁ u₂ ↦ ⟨fun h ↦ by
      change u₁.1 ⊆ u₂.1
      rw [← inter_left_of_disjoint hdisj (Finset.mem_powerset.mp u₁.2) h3Y,
        ← inter_left_of_disjoint hdisj (Finset.mem_powerset.mp u₂.2) h3Y]
      exact Finset.inter_subset_inter_right h, Finset.union_subset_union_left⟩
  have hcube : HasMonoGoodCubeCopy X (X ∪ Y) χ true := hasMonoGoodCubeCopy_iff.mpr ⟨φ,
    isGoodCubeEmbedding_iff.mpr fun u ↦
      inter_left_of_disjoint hdisj (Finset.mem_powerset.mp u.2) h3Y,
    fun u ↦ decide_eq_true ⟨Finset.nonempty_iff_ne_empty.mp
      ⟨3, Finset.mem_union_right _ (by decide)⟩, fun heq ↦
      absurd (heq ▸ Finset.mem_union_right _ (by decide) : (3 : Fin 4) ∈ ({2} : Finset (Fin 4)))
        (by decide)⟩⟩
  exact ⟨X, Y, χ, by decide, by decide, hdisj, ⟨⟨∅, Finset.empty_mem_powerset _⟩, by decide⟩,
    ⟨⟨{3}, by decide⟩, by decide⟩, hfree, hcube,
    (hasMonoGoodCubeCopy_iff_not_hasMonoShrub hdisj hfree).mp hcube⟩

/-- Nontrivial intended-domain witness realizing the blue `Y`-shrub branch of
`Order.duality_xor`: disjoint ground sets `X, Y : Finset (Fin 6)` with `|X| ≥ 2` and `|Y| ≥ 2`
and a non-constant blue `FanPoset 2`-free coloring `χ` admitting a blue `Y`-shrub (and no red
`X`-good copy of `↥X.powerset`). -/
theorem exists_duality_shrub_witness :
    ∃ (X Y : Finset (Fin 6)) (χ : ↥(X ∪ Y).powerset → Bool),
      2 ≤ X.card ∧ 2 ≤ Y.card ∧ Disjoint X Y ∧ (∃ u, χ u = false) ∧ (∃ v, χ v = true) ∧
      ¬ HasMonoPosetCopy (FanPoset 2) χ false ∧ HasMonoShrub X Y χ false ∧
      ¬ HasMonoGoodCubeCopy X (X ∪ Y) χ true := by
  have hcX : 2 ≤ ({0, 1, 2, 3} : Finset (Fin 6)).card := by decide
  have hcY : 2 ≤ ({4, 5} : Finset (Fin 6)).card := by decide
  have hdisj : Disjoint ({0, 1, 2, 3} : Finset (Fin 6)) {4, 5} := by decide
  obtain ⟨P, hP⟩ := exists_isShrub_of_card_ge_mul_choose
    (by decide : ({4, 5} : Finset (Fin 6)).card = 2) hdisj
    (by decide : 2 ≤ (2 : ℕ).choose (2 / 2)) (by decide : 2 * 2 ≤ ({0, 1, 2, 3} : Finset _).card)
  classical
  let χ : ↥(({0, 1, 2, 3} : Finset (Fin 6)) ∪ {4, 5}).powerset → Bool := fun w ↦ decide (w ∉ P)
  have hshrub : HasMonoShrub {0, 1, 2, 3} {4, 5} χ false :=
    hasMonoShrub_iff.mpr ⟨P, hP, fun _ hu ↦ decide_eq_false (not_not.mpr hu)⟩
  have hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ false := by
    rw [hasMonoPosetCopy_iff]; rintro ⟨f, hf⟩
    have hmemP : ∀ z : FanPoset 2, f z ∈ P := fun z ↦
      by_contra fun hnot ↦ Bool.false_ne_true ((hf z).symm.trans (decide_eq_true hnot))
    let fP : FanPoset 2 ↪o ↥P :=
      OrderEmbedding.ofMapLEIff (fun z ↦ ⟨f z, hmemP z⟩) (fun _ _ ↦ f.map_rel_iff)
    rcases (fP.isForestPoset hP.isForestPoset) (FanPoset.le_top_ctor (.leaf 0))
      (FanPoset.le_top_ctor (.leaf 1)) with hle | hle <;> exact absurd hle (by decide)
  obtain ⟨τ, -, hPrange⟩ := isShrub_iff.mp hP
  have hred_ex : ∃ v, χ v = true :=
    ⟨⟨{0, 1, 2, 3} ∪ {4, 5}, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩, decide_eq_true <| by
      rw [← hPrange]; rintro ⟨s, hs⟩
      have h₄ : ⟨[⟨4, by decide⟩], List.nodup_singleton _⟩ ≤ s :=
        τ.map_rel_iff.mp (hs.symm ▸ Finset.mem_powerset.mp (τ _).2)
      have h₅ : ⟨[⟨5, by decide⟩], List.nodup_singleton _⟩ ≤ s :=
        τ.map_rel_iff.mp (hs.symm ▸ Finset.mem_powerset.mp (τ _).2)
      rcases isForestPoset_factorialTree _ h₄ h₅ with ⟨_, hcons⟩ | ⟨_, hcons⟩ <;>
        { injection hcons with hy; exact absurd (congrArg Subtype.val hy) (by decide) }⟩
  exact ⟨{0, 1, 2, 3}, {4, 5}, χ, hcX, hcY, hdisj,
    ⟨τ ⊥, decide_eq_false (not_not.mpr (hPrange ▸ ⟨⊥, rfl⟩))⟩, hred_ex, hfree, hshrub,
    (not_hasMonoGoodCubeCopy_iff_hasMonoShrub hdisj hfree).mpr hshrub⟩

end BenchmarkWitnesses

end Papers.arxiv_2110_07648
