module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Osmond, "On coslices and commas of
   locally finitely presentable categories", arXiv:2104.06537 (v1),
   https://arxiv.org/abs/2104.06537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Bicategory.CommaObject
public import Papers.arxiv_2104_06537.CommaGenerator
public import Papers.arxiv_2104_06537.CoslicePresentable

import Mathlib.CategoryTheory.Comma.LocallySmall
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Presentable.CardinalFilteredPresentation
import Mathlib.CategoryTheory.Presentable.ColimitPresentation
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# Local Finite Presentability of Comma Categories and Comma Objects in `LFPCat`

This module formalizes Section 3 Part B (lines 1728–2240) of Axel Osmond, *On coslices and commas
of locally finitely presentable categories* (`arXiv:2104.06537v1`), under standard Lean axioms on
canonical Mathlib and PaperLib carriers (`CategoryTheory.IsLocallyFinitelyPresentable`,
`CategoryTheory.IsFinitelyAccessibleCategory`, `CategoryTheory.Comma`,
`CategoryTheory.Bicategory.CommaCone`, and `CategoryTheory.Bicategory.IsCommaObject`).

## Mathematical overview

1. **Dense filtered generation of `Comma F.dirImage (𝟭 B)`**: Identifying
   `Comma.commaGeneratorProp F x` with finite presentability of `x.left` together with
   `Under.cosliceGeneratorProp (F.dirImage.obj x.left) (Under.mk x.hom)`, every comma object `f`
   decomposes via `ColimitPresentation.bind` as a double filtered colimit over finitely
   presentable objects over `f.left` and fiber coslice generators, yielding
   `IsFinitelyAccessibleCategory (Comma F.dirImage (𝟭 B))` and density of
   `(Comma.commaGeneratorProp F).ι`.
2. **Retract closure, local finite presentability, and colimit non-preservation**: Pushing a
   comma retraction forward along `F.dirImage.map hret.r.left` reduces retract stability of
   `Comma.commaGeneratorProp F` to `Under.cosliceGeneratorProp_of_retract`, proving
   `IsLocallyFinitelyPresentable (Comma F.dirImage (𝟭 B))`,
   `(Comma F.dirImage (𝟭 B))_ω ≌ Comma.CommaGenerator F`, arbitrary `{w, w}`-cocompleteness, and
   failure of `Comma.toArrow` to preserve binary coproducts.
3. **Restricted `(-)_ω` factorization and bicategorical comma objects**: Direct generator
   membership for `Comma.codLeftAdjoint`, the restricted inverse-image isomorphism
   `(Comma.codLFPMorphism F).invImageOmega ⋙ (Comma.idSectionLFPMorphism F).invImageOmega ≅
   F.invImageOmega`, universe-polymorphic comma-cone lifts, `IsCommaObject (LFPCat.commaCone F)` in
   `LFPCat`, strict preservation under `LFPCat.forgetToCat`, and a concrete non-equivalence witness
   `colim ⊣ Functor.const WalkingParallelPair` between `Type 0` and `WalkingParallelPair ⥤ Type 0`.

## Main declarations

- **Dense filtered generation**:
  `Papers.arxiv_2104_06537.Comma.commaGeneratorProp_iff_cosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.exists_filtered_colimitOfShape_commaGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.isCardinalFilteredGenerator_commaGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.isFinitelyAccessibleCategory`,
  `Papers.arxiv_2104_06537.Comma.isFiltered_costructuredArrow_commaGenerator`,
  `Papers.arxiv_2104_06537.Comma.isDense_commaGenerator_ι`.
- **Retract closure and local finite presentability**:
  `Papers.arxiv_2104_06537.Comma.commaGeneratorProp_of_retract`,
  `Papers.arxiv_2104_06537.Comma.instIsStableUnderRetractsCommaGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.isLocallyFinitelyPresentable`,
  `Papers.arxiv_2104_06537.Comma.isFinitelyPresentable_eq_commaGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.isFinitelyPresentable_comma_iff`,
  `Papers.arxiv_2104_06537.Comma.isFinitelyPresentableCommaEquiv`,
  `Papers.arxiv_2104_06537.Comma.hasColimitsOfSize_of_isLocallyFinitelyPresentable`,
  `Papers.arxiv_2104_06537.Comma.not_preservesBinaryCoproducts_toArrow_constTerminalType`.
- **`(-)_ω` triangle and comma object in `LFPCat`**:
  `Papers.arxiv_2104_06537.Comma.commaGeneratorProp_codLeftAdjoint`,
  `Papers.arxiv_2104_06537.Comma.codCompIdSectionInvImageOmegaIso`,
  `Papers.arxiv_2104_06537.Comma.codCompIdSectionInvImageOmegaIso_app_hom_hom`,
  `Papers.arxiv_2104_06537.Comma.liftDirImage`,
  `Papers.arxiv_2104_06537.Comma.liftLFPMorphism`,
  `Papers.arxiv_2104_06537.Comma.liftCompPi1Iso`,
  `Papers.arxiv_2104_06537.Comma.liftCompCodIso`,
  `Papers.arxiv_2104_06537.Comma.liftHom₂Equiv`,
  `Papers.arxiv_2104_06537.LFPCat.commaCone`,
  `Papers.arxiv_2104_06537.LFPCat.commaConeEquiv`,
  `Papers.arxiv_2104_06537.LFPCat.instIsCommaObjectCommaCone`,
  `Papers.arxiv_2104_06537.LFPCat.forgetToCat_commaCone_eq`,
  `Papers.arxiv_2104_06537.colimConstLFPMorphism`,
  `Papers.arxiv_2104_06537.Comma.exists_fp_and_not_fp_colimConst_comma`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 3 (`CosliceLFP.tex`, lines 1728–2240):
  - Lemma 3.3 (lines 1728–1870): `Comma.commaGeneratorProp_iff_cosliceGeneratorProp`,
    `Comma.exists_filtered_colimitOfShape_commaGeneratorProp`,
    `Comma.isCardinalFilteredGenerator_commaGeneratorProp`, `Comma.isFinitelyAccessibleCategory`,
    `Comma.isFiltered_costructuredArrow_commaGenerator`, `Comma.isDense_commaGenerator_ι`.
  - Lemma 3.4 (lines 1908–1958): `Comma.commaGeneratorProp_of_retract`,
    `Comma.instIsStableUnderRetractsCommaGeneratorProp`.
  - Theorem 3.5 (lines 1962–1969): `Comma.isLocallyFinitelyPresentable`,
    `Comma.isFinitelyPresentable_eq_commaGeneratorProp`, `Comma.isFinitelyPresentable_comma_iff`,
    `Comma.isFinitelyPresentableCommaEquiv`.
  - Remark (lines 1971–1973): `Comma.hasColimitsOfSize_of_isLocallyFinitelyPresentable`,
    `Comma.not_preservesBinaryCoproducts_toArrow_constTerminalType`.
  - Propositions 3.6–3.7 `(-)_ω` triangle & initial-object formula (lines 2100, 2132–2185):
    `Comma.commaGeneratorProp_codLeftAdjoint`, `Comma.codCompIdSectionInvImageOmegaIso`,
    `Comma.codCompIdSectionInvImageOmegaIso_app_hom_hom`.
  - Theorem 3.8 (lines 2199–2240): `Comma.liftDirImage`, `Comma.liftLFPMorphism`,
    `Comma.liftCompPi1Iso`, `Comma.liftCompCodIso`, `Comma.liftHom₂Equiv`, `LFPCat.commaCone`,
    `LFPCat.commaConeEquiv`, `LFPCat.instIsCommaObjectCommaCone`, `LFPCat.forgetToCat_commaCone_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory

namespace Comma

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-! ### 1. Coslice generator bridge and dense filtered generation -/

section DenseGenerator

universe w v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- An object `x : Comma F.dirImage (𝟭 B)` belongs to `Comma.commaGeneratorProp F` if and only if
its left component `x.left` is `w`-finitely presentable in `A` and its underlying morphism `x.hom`
belongs to `Under.cosliceGeneratorProp (F.dirImage.obj x.left)` in the fiber coslice. -/
theorem commaGeneratorProp_iff_cosliceGeneratorProp (F : LFPMorphism.{w} A B)
    (x : CategoryTheory.Comma F.dirImage (𝟭 B)) :
    Comma.commaGeneratorProp.{w} F x ↔
      IsFinitelyPresentable.{w} x.left ∧
        Under.cosliceGeneratorProp.{w} (F.dirImage.obj x.left) (CategoryTheory.Under.mk x.hom) := by
  rw [Comma.commaGeneratorProp_iff, Under.cosliceGeneratorProp_iff]
  rfl

private noncomputable def baseColimitPresentation [IsLocallyFinitelyPresentable.{w} A]
    (F : LFPMorphism.{w} A B) (f : CategoryTheory.Comma F.dirImage (𝟭 B))
    [hESA : EssentiallySmall.{w}
      (CostructuredArrow (ObjectProperty.isFinitelyPresentable.{w} A).ι f.left)] :
    ColimitPresentation
      (SmallModel.{w} (CostructuredArrow (ObjectProperty.isFinitelyPresentable.{w} A).ι f.left))
      f := by
  let ιA := (ObjectProperty.isFinitelyPresentable.{w} A).ι
  let eA : SmallModel.{w} (CostructuredArrow ιA f.left) ⥤ CostructuredArrow ιA f.left :=
    (equivSmallModel.{w} (CostructuredArrow ιA f.left)).inverse
  have _ : IsFiltered (SmallModel.{w} (CostructuredArrow ιA f.left)) :=
    IsFiltered.of_equivalence (equivSmallModel.{w} (CostructuredArrow ιA f.left))
  have _ : IsConnected (SmallModel.{w} (CostructuredArrow ιA f.left)) :=
    IsFiltered.isConnected _
  have hcA : IsColimit ((Functor.LeftExtension.mk (𝟭 A) ιA.rightUnitor.inv).coconeAt f.left) :=
    ιA.denseAt f.left
  have hcReindex : IsColimit (Cocone.whisker eA
      ((Functor.LeftExtension.mk (𝟭 A) ιA.rightUnitor.inv).coconeAt f.left)) :=
    (Functor.Final.isColimitWhiskerEquiv eA _).symm hcA
  let diag : SmallModel.{w} (CostructuredArrow ιA f.left) ⥤
      CategoryTheory.Comma F.dirImage (𝟭 B) :=
    { obj j :=
        { left := (eA.obj j).left.obj
          right := f.right
          hom := F.dirImage.map (eA.obj j).hom ≫ f.hom }
      map {j₁ j₂} φ :=
        { left := (eA.map φ).left.hom
          right := 𝟙 f.right
          w := by
            dsimp
            have hw : (eA.map φ).left.hom ≫ (eA.obj j₂).hom = (eA.obj j₁).hom :=
              CostructuredArrow.w (eA.map φ)
            rw [← F.dirImage.map_comp_assoc, hw, Category.comp_id] }
      map_id j := CommaMorphism.ext (by dsimp; simp) rfl
      map_comp φ ψ := CommaMorphism.ext (by dsimp; simp) (Category.id_comp _).symm }
  let ι : diag ⟶
      (Functor.const (SmallModel.{w} (CostructuredArrow ιA f.left))).obj f :=
    { app j :=
        { left := (eA.obj j).hom
          right := 𝟙 f.right
          w := by dsimp [diag]; simp }
      naturality {j₁ j₂} φ := CommaMorphism.ext
        (by
          dsimp [diag]
          have hw : (eA.map φ).left.hom ≫ (eA.obj j₂).hom = (eA.obj j₁).hom :=
            CostructuredArrow.w (eA.map φ)
          exact hw.trans (Category.comp_id _).symm)
        (by dsimp [diag]) }
  have hLeft : IsColimit
      ((CategoryTheory.Comma.fst F.dirImage (𝟭 B)).mapCocone (Cocone.mk f ι)) :=
    IsColimit.ofIsoColimit hcReindex
      (Cocone.ext (Iso.refl f.left) (fun j ↦ by dsimp [diag, ι]; simp))
  have hRight : IsColimit
      ((CategoryTheory.Comma.snd F.dirImage (𝟭 B)).mapCocone (Cocone.mk f ι)) :=
    IsColimit.ofIsoColimit
      (isColimitConstCocone (SmallModel.{w} (CostructuredArrow ιA f.left)) f.right)
      (Cocone.ext (Iso.refl f.right) (fun j ↦ by dsimp [diag, ι]; simp))
  exact
    { diag := diag
      ι := ι
      isColimit := CategoryTheory.Comma.fstSndJointlyReflectColimit hLeft hRight }

/-- Every object `f : Comma F.dirImage (𝟭 B)` admits a filtered colimit presentation over a
`w`-small filtered category with diagram objects in `Comma.commaGeneratorProp F`, constructed via
the double filtered colimit `ColimitPresentation.bind` over finitely presentable objects over
`f.left` and fiber coslice generators. -/
theorem exists_filtered_colimitOfShape_commaGeneratorProp
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) (f : CategoryTheory.Comma F.dirImage (𝟭 B)) :
    ∃ (J : Type w) (_ : SmallCategory J) (_ : IsFiltered J),
      Nonempty ((Comma.commaGeneratorProp.{w} F).ColimitOfShape J f) := by
  have _ : IsLocallyFinitelyPresentable.{w} (CategoryTheory.Arrow B) :=
    isLocallyFinitelyPresentable_arrow
  let ιA := (ObjectProperty.isFinitelyPresentable.{w} A).ι
  have _ : EssentiallySmall.{w} (CostructuredArrow ιA f.left) :=
    Under.essentiallySmall_costructuredArrow.{w} ιA f.left
  let eA : SmallModel.{w} (CostructuredArrow ιA f.left) ⥤ CostructuredArrow ιA f.left :=
    (equivSmallModel.{w} (CostructuredArrow ιA f.left)).inverse
  have _ : IsFiltered (SmallModel.{w} (CostructuredArrow ιA f.left)) :=
    IsFiltered.of_equivalence (equivSmallModel.{w} (CostructuredArrow ιA f.left))
  let P : ColimitPresentation (SmallModel.{w} (CostructuredArrow ιA f.left)) f :=
    baseColimitPresentation.{w} F f
  let ιArr := (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B)).ι
  let u (j : SmallModel.{w} (CostructuredArrow ιA f.left)) :
      CategoryTheory.Under (F.dirImage.obj (eA.obj j).left.obj) :=
    CategoryTheory.Under.mk (F.dirImage.map (eA.obj j).hom ≫ f.hom)
  let KU (j : SmallModel.{w} (CostructuredArrow ιA f.left)) :=
    CostructuredArrow ιArr (CategoryTheory.Arrow.mk (u j).hom)
  have hESU (j : SmallModel.{w} (CostructuredArrow ιA f.left)) : EssentiallySmall.{w} (KU j) :=
    Under.essentiallySmall_costructuredArrow.{w} ιArr (CategoryTheory.Arrow.mk (u j).hom)
  let eU (j : SmallModel.{w} (CostructuredArrow ιA f.left)) :
      @SmallModel.{w} (KU j) _ (hESU j) ⥤ KU j :=
    (@equivSmallModel.{w} (KU j) _ (hESU j)).inverse
  have _ (j : SmallModel.{w} (CostructuredArrow ιA f.left)) :
      IsFiltered (@SmallModel.{w} (KU j) _ (hESU j)) :=
    IsFiltered.of_equivalence (@equivSmallModel.{w} (KU j) _ (hESU j))
  let R (j : SmallModel.{w} (CostructuredArrow ιA f.left)) :
      (Under.cosliceGeneratorProp.{w} (F.dirImage.obj (eA.obj j).left.obj)).ColimitOfShape
        (@SmallModel.{w} (KU j) _ (hESU j)) (u j) :=
    (Under.arrowColimitOfShape.{w} (u j)).reindex (eU j)
  let Q (j : SmallModel.{w} (CostructuredArrow ιA f.left)) :
      ColimitPresentation (@SmallModel.{w} (KU j) _ (hESU j)) (P.diag.obj j) :=
    (R j).toColimitPresentation.map (Comma.fromUnder F.dirImage (eA.obj j).left.obj)
  have hQGen (j : SmallModel.{w} (CostructuredArrow ιA f.left))
      (i : @SmallModel.{w} (KU j) _ (hESU j)) :
      Comma.commaGeneratorProp.{w} F ((Q j).diag.obj i) := by
    have hM : IsFinitelyPresentable.{w} (eA.obj j).left.obj := (eA.obj j).left.property
    obtain ⟨K, K', hK, hK', k, s, s', hpo⟩ := (R j).prop_diag_obj i
    exact Comma.commaGeneratorProp_fromUnder F hpo
  have _ (j : SmallModel.{w} (CostructuredArrow ιA f.left))
      (i : @SmallModel.{w} (KU j) _ (hESU j)) :
      IsFinitelyPresentable.{w} ((Q j).diag.obj i) :=
    Comma.isFinitelyPresentable_of_commaGeneratorProp F (hQGen j i)
  let Bnd : ColimitPresentation (ColimitPresentation.Total Q) f := ColimitPresentation.bind P Q
  have _ : LocallySmall.{w} (ColimitPresentation.Total Q) := inferInstance
  have _ : Small.{w} (ColimitPresentation.Total Q) := small_self _
  let eTot : ShrinkHoms (ColimitPresentation.Total Q) ⥤ ColimitPresentation.Total Q :=
    (ShrinkHoms.equivalence _).inverse
  have _ : IsFiltered (ShrinkHoms (ColimitPresentation.Total Q)) :=
    IsFiltered.of_equivalence (ShrinkHoms.equivalence _)
  refine ⟨ShrinkHoms (ColimitPresentation.Total Q), inferInstance, inferInstance, ⟨{
    toColimitPresentation := Bnd.reindex eTot
    prop_diag_obj := fun k ↦ hQGen (eTot.obj k).1 (eTot.obj k).2 }⟩⟩

/-- `Comma.commaGeneratorProp F` is a cardinal-filtered generator of `Comma F.dirImage (𝟭 B)` for
`ℵ₀`. -/
theorem isCardinalFilteredGenerator_commaGeneratorProp
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    (Comma.commaGeneratorProp.{w} F).IsCardinalFilteredGenerator Cardinal.aleph0.{w} := by
  refine ObjectProperty.IsCardinalFilteredGenerator.mk'
    (by
      rw [← ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
      exact Comma.commaGeneratorProp_le_isFinitelyPresentable.{w} F) fun f ↦ ?_
  obtain ⟨J, _, _, ⟨p⟩⟩ := Comma.exists_filtered_colimitOfShape_commaGeneratorProp.{w} F f
  have _ : EssentiallySmall.{w} J := essentiallySmall_of_small_of_locallySmall J
  have _ : IsCardinalFiltered J Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff J).2 ‹_›
  exact ⟨J, inferInstance, inferInstance, inferInstance, p.colimitsOfShape⟩

/-- For any morphism `F : LFPMorphism.{w} A B` between locally finitely presentable categories,
`Comma F.dirImage (𝟭 B)` is finitely accessible relative to `w`. -/
scoped instance isFinitelyAccessibleCategory
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    IsFinitelyAccessibleCategory.{w} (CategoryTheory.Comma F.dirImage (𝟭 B)) := by
  have _ : HasCardinalFilteredGenerator (CategoryTheory.Comma F.dirImage (𝟭 B))
      Cardinal.aleph0.{w} :=
    (Comma.isCardinalFilteredGenerator_commaGeneratorProp.{w} F).hasCardinalFilteredGenerator
  exact ⟨⟩

private lemma final_toCostructuredArrow_commaGenerator
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    {F : LFPMorphism.{w} A B} {J : Type w} [SmallCategory J] [IsFiltered J]
    {f : CategoryTheory.Comma F.dirImage (𝟭 B)}
    (p : (Comma.commaGeneratorProp.{w} F).ColimitOfShape J f) :
    p.toCostructuredArrow.Final := by
  rw [Functor.final_iff_of_isFiltered]
  refine ⟨fun u ↦ ?_, fun {u j} g₁ g₂ ↦ ?_⟩
  · have _ : IsFinitelyPresentable.{w} ((Comma.commaGeneratorProp.{w} F).ι.obj u.left) :=
      Comma.isFinitelyPresentable_of_commaGeneratorProp F u.left.property
    obtain ⟨j, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit p.isColimit u.hom
    exact ⟨j, ⟨CostructuredArrow.homMk (ObjectProperty.homMk g) hg⟩⟩
  · have _ : IsFinitelyPresentable.{w} u.left.obj :=
      Comma.isFinitelyPresentable_of_commaGeneratorProp F u.left.property
    have _ : IsCardinalFiltered J Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff J).2 ‹_›
    obtain ⟨k, a, h⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w}
      p.isColimit g₁.left.hom g₂.left.hom
      ((CostructuredArrow.w g₁).trans (CostructuredArrow.w g₂).symm)
    exact ⟨k, a, CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext h)⟩

/-- For every `f : Comma F.dirImage (𝟭 B)`, the comma category
`CostructuredArrow (Comma.commaGeneratorProp F).ι f` is filtered. -/
instance isFiltered_costructuredArrow_commaGenerator
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    {F : LFPMorphism.{w} A B} (f : CategoryTheory.Comma F.dirImage (𝟭 B)) :
    IsFiltered (CostructuredArrow (Comma.commaGeneratorProp.{w} F).ι f) := by
  obtain ⟨J, _, _, ⟨p⟩⟩ := Comma.exists_filtered_colimitOfShape_commaGeneratorProp.{w} F f
  have _ : p.toCostructuredArrow.Final := final_toCostructuredArrow_commaGenerator p
  have _ : IsCardinalFiltered J Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff J).2 ‹_›
  exact (isCardinalFiltered_aleph0_iff _).1
    (IsCardinalFiltered.of_final p.toCostructuredArrow Cardinal.aleph0.{w})

/-- The inclusion `(Comma.commaGeneratorProp F).ι : Comma.CommaGenerator F ⥤ Comma F.dirImage (𝟭 B)`
is a dense functor. -/
instance isDense_commaGenerator_ι
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    (Comma.commaGeneratorProp.{w} F).ι.IsDense where
  isDenseAt f := by
    obtain ⟨J, _, _, ⟨p⟩⟩ := Comma.exists_filtered_colimitOfShape_commaGeneratorProp.{w} F f
    have _ : p.toCostructuredArrow.Final := final_toCostructuredArrow_commaGenerator p
    exact ⟨(Functor.Final.isColimitWhiskerEquiv (F := p.toCostructuredArrow) _).1
      (IsColimit.ofIsoColimit p.isColimit (Cocone.ext (Iso.refl _)))⟩

end DenseGenerator

/-! ### 2. Closure under retracts, local finite presentability, and colimit remark -/

section PresentableAndColimits

universe w v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- **Closure of `Comma.commaGeneratorProp` under retracts**: for `F : LFPMorphism.{w} A B` into a
locally finitely presentable category `B`, any retract `f` in `Comma F.dirImage (𝟭 B)` of an object
`g` satisfying `Comma.commaGeneratorProp F g` also satisfies `Comma.commaGeneratorProp F f`. -/
theorem commaGeneratorProp_of_retract [IsLocallyFinitelyPresentable.{w} B]
    {F : LFPMorphism.{w} A B} {f g : CategoryTheory.Comma F.dirImage (𝟭 B)}
    (hret : Retract f g) (hg : Comma.commaGeneratorProp.{w} F g) :
    Comma.commaGeneratorProp.{w} F f := by
  rw [Comma.commaGeneratorProp_iff_cosliceGeneratorProp] at hg ⊢
  obtain ⟨hgL, hgU⟩ := hg
  have _ : IsFinitelyPresentable.{w} g.left := hgL
  have hir_left : hret.i.left ≫ hret.r.left = 𝟙 f.left := congrArg CommaMorphism.left hret.retract
  have hir_right : hret.i.right ≫ hret.r.right = 𝟙 f.right :=
    congrArg CommaMorphism.right hret.retract
  let hretL : Retract f.left g.left :=
    { i := hret.i.left, r := hret.r.left, retract := hir_left }
  have hfL : IsFinitelyPresentable.{w} f.left :=
    Retract.isCardinalPresentable hretL Cardinal.aleph0.{w}
  have _ : HasPushouts B := hasPushouts_of_isLocallyFinitelyPresentable.{w} B
  let rMap : F.dirImage.obj g.left ⟶ F.dirImage.obj f.left := F.dirImage.map hret.r.left
  let uPush : CategoryTheory.Under (F.dirImage.obj f.left) :=
    (CategoryTheory.Under.pushout rMap).obj (CategoryTheory.Under.mk g.hom)
  have huPush : Under.cosliceGeneratorProp.{w} (F.dirImage.obj f.left) uPush :=
    Under.cosliceGeneratorProp_pushout rMap hgU
  have hi_w : F.dirImage.map hret.i.left ≫ g.hom = f.hom ≫ hret.i.right := by
    simp
  have hr_w : rMap ≫ f.hom = g.hom ≫ hret.r.right := by
    simp [rMap]
  let iU : CategoryTheory.Under.mk f.hom ⟶ uPush :=
    CategoryTheory.Under.homMk (hret.i.right ≫ pushout.inl g.hom rMap) (by
      change f.hom ≫ hret.i.right ≫ pushout.inl g.hom rMap = pushout.inr g.hom rMap
      rw [← Category.assoc, ← hi_w, Category.assoc, pushout.condition, ← Category.assoc,
        ← F.dirImage.map_comp, hir_left, F.dirImage.map_id, Category.id_comp])
  let rU : uPush ⟶ CategoryTheory.Under.mk f.hom :=
    CategoryTheory.Under.homMk (pushout.desc hret.r.right f.hom hr_w.symm)
      (pushout.inr_desc hret.r.right f.hom hr_w.symm)
  have hretU : Retract (CategoryTheory.Under.mk f.hom) uPush :=
    { i := iU
      r := rU
      retract := CategoryTheory.Under.UnderMorphism.ext (by
        change (hret.i.right ≫ pushout.inl g.hom rMap) ≫
          pushout.desc hret.r.right f.hom hr_w.symm = 𝟙 f.right
        rw [Category.assoc, pushout.inl_desc, hir_right]) }
  exact ⟨hfL, Under.cosliceGeneratorProp_of_retract hretU huPush⟩

/-- `Comma.commaGeneratorProp F` is stable under retracts in `Comma F.dirImage (𝟭 B)`. -/
instance instIsStableUnderRetractsCommaGeneratorProp [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    (Comma.commaGeneratorProp.{w} F).IsStableUnderRetracts where
  of_retract h hg := Comma.commaGeneratorProp_of_retract h hg

/-- For any morphism `F : LFPMorphism.{w} A B` between locally finitely presentable categories,
the comma category `Comma F.dirImage (𝟭 B)` is locally finitely presentable relative to `w`. -/
scoped instance isLocallyFinitelyPresentable
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    IsLocallyFinitelyPresentable.{w} (CategoryTheory.Comma F.dirImage (𝟭 B)) := by
  have _ : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w} A
  have _ : HasLimitsOfSize.{w, w} B := hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w} B
  exact isLocallyFinitelyPresentable_of_hasLimitsOfSize.{w} (CategoryTheory.Comma F.dirImage (𝟭 B))

/-- In `Comma F.dirImage (𝟭 B)` for `F : LFPMorphism.{w} A B` between locally finitely presentable
categories, the object property of `w`-finitely presentable objects coincides with
`Comma.commaGeneratorProp F`. -/
theorem isFinitelyPresentable_eq_commaGeneratorProp
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Comma F.dirImage (𝟭 B)) =
      Comma.commaGeneratorProp.{w} F := by
  rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable,
    (Comma.isCardinalFilteredGenerator_commaGeneratorProp.{w} F).isPresentable_eq_retractClosure,
    ObjectProperty.retractClosure_eq_self]

/-- Characterization of `w`-finitely presentable objects of `Comma F.dirImage (𝟭 B)` via
`Comma.commaGeneratorProp F`. -/
theorem isFinitelyPresentable_comma_iff
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    {F : LFPMorphism.{w} A B} (x : CategoryTheory.Comma F.dirImage (𝟭 B)) :
    IsFinitelyPresentable.{w} x ↔ Comma.commaGeneratorProp.{w} F x := by
  change ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Comma F.dirImage (𝟭 B)) x ↔ _
  rw [Comma.isFinitelyPresentable_eq_commaGeneratorProp.{w} F]

/-- Canonical equivalence `(Comma F.dirImage (𝟭 B))_ω ≌ Comma.CommaGenerator F` between the full
subcategory of `w`-finitely presentable objects of `Comma F.dirImage (𝟭 B)` and the comma generator
subcategory. -/
@[simps!]
noncomputable def isFinitelyPresentableCommaEquiv
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    (ObjectProperty.isFinitelyPresentable.{w}
      (CategoryTheory.Comma F.dirImage (𝟭 B))).FullSubcategory ≌
      Comma.CommaGenerator.{w} F where
  functor :=
    { obj x := ⟨x.obj, (Comma.isFinitelyPresentable_comma_iff.{w} x.obj).1 x.property⟩
      map φ := ObjectProperty.homMk φ.hom }
  inverse :=
    { obj x := ⟨x.obj, (Comma.isFinitelyPresentable_comma_iff.{w} x.obj).2 x.property⟩
      map φ := ObjectProperty.homMk φ.hom }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)

/-- Definitional expansion of `Comma.isFinitelyPresentableCommaEquiv` on objects. -/
theorem isFinitelyPresentableCommaEquiv_def
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B)
    (x : (ObjectProperty.isFinitelyPresentable.{w}
      (CategoryTheory.Comma F.dirImage (𝟭 B))).FullSubcategory) :
    ((Comma.isFinitelyPresentableCommaEquiv.{w} F).functor.obj x).obj = x.obj := rfl

/-- As a locally finitely presentable category relative to `w`, `Comma F.dirImage (𝟭 B)` admits all
colimits of size `{w, w}`. -/
theorem hasColimitsOfSize_of_isLocallyFinitelyPresentable
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    HasColimitsOfSize.{w, w} (CategoryTheory.Comma F.dirImage (𝟭 B)) :=
  inferInstance

/-- General colimits in `Comma F.dirImage (𝟭 B)` are not preserved by `Comma.toArrow`: for the
constant-terminal morphism `LFPMorphism.constTerminalType` on `Type 0`, `Comma.toArrow` sends every
object to an arrow with singleton domain `PUnit`, hence fails to preserve binary coproducts. -/
theorem not_preservesBinaryCoproducts_toArrow_constTerminalType :
    ¬ PreservesColimitsOfShape (Discrete WalkingPair)
      (Comma.toArrow LFPMorphism.constTerminalType.dirImage) := by
  intro hPres
  let G := LFPMorphism.constTerminalType.dirImage
  have hG : ∀ X : Type 0, G.obj X = PUnit.{1} :=
    fun X ↦ congrArg (fun H : Type 0 ⥤ Type 0 ↦ H.obj X) LFPMorphism.constTerminalType_def
  have _ : HasColimitsOfSize.{0, 0} (CategoryTheory.Comma G (𝟭 (Type 0))) :=
    Comma.hasColimitsOfSize_of_isLocallyFinitelyPresentable LFPMorphism.constTerminalType
  let x : CategoryTheory.Comma G (𝟭 (Type 0)) :=
    { left := PUnit.{1}, right := PUnit.{1}, hom := eqToHom (hG PUnit.{1}) }
  let L : CategoryTheory.Comma G (𝟭 (Type 0)) ⥤ Type 0 :=
    Comma.toArrow G ⋙ CategoryTheory.Arrow.leftFunc
  have _ : PreservesColimitsOfShape (Discrete WalkingPair) L := inferInstance
  let D : Discrete WalkingPair ⥤ CategoryTheory.Comma G (𝟭 (Type 0)) := pair x x
  have hc : IsColimit (L.mapCocone (colimit.cocone D)) :=
    isColimitOfPreserves L (colimit.isColimit D)
  let s : Cocone (D ⋙ L) :=
    { pt := Bool
      ι := Discrete.natTrans fun
        | ⟨.left⟩ => TypeCat.ofHom fun _ ↦ true
        | ⟨.right⟩ => TypeCat.ofHom fun _ ↦ false }
  let m : L.obj (colimit D) ⟶ Bool := hc.desc s
  let x₀ : L.obj x := cast (hG PUnit.{1}).symm PUnit.unit
  have hSub : Subsingleton (L.obj (colimit D)) := by
    change Subsingleton (G.obj (colimit D).left)
    rw [hG]
    infer_instance
  have hLeft : m ((L.mapCocone (colimit.cocone D)).ι.app ⟨.left⟩ x₀) = true :=
    congrArg (fun k : (D ⋙ L).obj ⟨.left⟩ ⟶ Bool ↦ k x₀) (hc.fac s ⟨.left⟩)
  have hRight : m ((L.mapCocone (colimit.cocone D)).ι.app ⟨.right⟩ x₀) = false :=
    congrArg (fun k : (D ⋙ L).obj ⟨.right⟩ ⟶ Bool ↦ k x₀) (hc.fac s ⟨.right⟩)
  have hEq : (L.mapCocone (colimit.cocone D)).ι.app ⟨.left⟩ x₀ =
      (L.mapCocone (colimit.cocone D)).ι.app ⟨.right⟩ x₀ :=
    @Subsingleton.elim _ hSub _ _
  exact Bool.noConfusion (hLeft.symm.trans (congrArg m hEq |>.trans hRight))

end PresentableAndColimits

/-! ### 3. Restricted `(-)_ω` factorization triangle and universal comma-cone lift -/

section OmegaTriangleAndUnbundledUniversalProperty

universe w₁ w₂ w v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C]

/-- Direct generator membership for `Comma.codLeftAdjoint`: when `K : B` is `w`-finitely
presentable, `(Comma.codLeftAdjoint F.dirImage).obj K` belongs to `Comma.commaGeneratorProp F`
because `⊥_ A` is finitely presentable in `A` and `coprod.inl : F.dirImage.obj (⊥_ A) ⟶
F.dirImage.obj (⊥_ A) ⨿ K` lies in `Under.cosliceGeneratorProp (F.dirImage.obj (⊥_ A))`. -/
theorem commaGeneratorProp_codLeftAdjoint
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) [HasInitial A] [HasBinaryCoproducts B]
    (K : B) [IsFinitelyPresentable.{w} K] :
    Comma.commaGeneratorProp.{w} F ((Comma.codLeftAdjoint F.dirImage).obj K) := by
  rw [Comma.commaGeneratorProp_iff_cosliceGeneratorProp]
  exact ⟨isFinitelyPresentable_initial.{w},
    Under.cosliceGeneratorProp_coprodLeftAdjoint.{w} (F.dirImage.obj (⊥_ A)) K⟩

/-- Version of `Comma.commaGeneratorProp_codLeftAdjoint` formulated directly on
`(Comma.codLFPMorphism F).invImage.obj K`. -/
theorem commaGeneratorProp_codLFPMorphism_invImage
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) (K : B) [IsFinitelyPresentable.{w} K] :
    Comma.commaGeneratorProp.{w} F ((Comma.codLFPMorphism F).invImage.obj K) := by
  let _ : HasInitial A := hasInitial_of_isLocallyFinitelyPresentable.{w} A
  let _ : HasBinaryCoproducts B := hasBinaryCoproducts_of_isLocallyFinitelyPresentable.{w} B
  exact Comma.commaGeneratorProp_codLeftAdjoint.{w} F K

/-- Restricted `(-)_ω` factorization isomorphism `(Comma.codLFPMorphism F).invImageOmega ⋙
(Comma.idSectionLFPMorphism F).invImageOmega ≅ F.invImageOmega` on full subcategories of
`w`-finitely presentable objects, induced by `Comma.codLeftAdjointCompLeftAdjointIso`. -/
noncomputable def codCompIdSectionInvImageOmegaIso
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) :
    (Comma.codLFPMorphism F).invImageOmega ⋙ (Comma.idSectionLFPMorphism F).invImageOmega ≅
      F.invImageOmega :=
  let hInit : HasInitial A := hasInitial_of_isLocallyFinitelyPresentable.{w} A
  let hCoprod : HasBinaryCoproducts B := hasBinaryCoproducts_of_isLocallyFinitelyPresentable.{w} B
  let e := @Comma.codLeftAdjointCompLeftAdjointIso _ _ _ _ _ _ F.adj hInit hCoprod
    (Comma.idSectionLFPMorphism F).invImage (Comma.idSectionLFPMorphism F).adj
  NatIso.ofComponents
    (fun K ↦ (ObjectProperty.isFinitelyPresentable.{w} A).isoMk (e.app K.obj))
    (fun f ↦ InducedCategory.hom_ext (e.hom.naturality f.hom))

/-- Definitional expansion of `Comma.codCompIdSectionInvImageOmegaIso` on underlying `A`-morphisms
in terms of `Comma.codLeftAdjointCompLeftAdjointIso`. -/
theorem codCompIdSectionInvImageOmegaIso_def
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) [HasInitial A] [HasBinaryCoproducts B]
    (K : (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory) :
    (((Comma.codCompIdSectionInvImageOmegaIso F).app K).hom).hom =
      ((Comma.codLeftAdjointCompLeftAdjointIso F.adj
        (Comma.idSectionLFPMorphism F).adj).app K.obj).hom := by
  dsimp [codCompIdSectionInvImageOmegaIso]
  rw [Subsingleton.elim (hasInitial_of_isLocallyFinitelyPresentable.{w} A) ‹HasInitial A›,
    Subsingleton.elim (hasBinaryCoproducts_of_isLocallyFinitelyPresentable.{w} B)
      ‹HasBinaryCoproducts B›]
  rfl

/-- Pointwise explicit formula for `Comma.codCompIdSectionInvImageOmegaIso` at a finitely
presentable `K`: its underlying `A`-morphism coincides with the canonical morphism between the unit
initial object for `Comma.idSectionLFPMorphism F` and the explicit initial object
`Comma.codToIdSectionInitial F.adj K.obj` in
`StructuredArrow ((Comma.codLeftAdjoint F.dirImage).obj K.obj) (Comma.idSection F.dirImage)`. -/
theorem codCompIdSectionInvImageOmegaIso_app_hom_hom
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B) [HasInitial A] [HasBinaryCoproducts B]
    (K : (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory) :
    (((Comma.codCompIdSectionInvImageOmegaIso F).app K).hom).hom =
      ((Comma.isInitialStructuredArrowMkUnit (Comma.idSectionLFPMorphism F).adj
        ((Comma.codLeftAdjoint F.dirImage).obj K.obj)).to
        (Comma.codToIdSectionInitial F.adj K.obj)).right :=
  (Comma.codCompIdSectionInvImageOmegaIso_def F K).trans
    (Comma.codLeftAdjointCompLeftAdjointIso_app_hom F.adj
      (Comma.idSectionLFPMorphism F).adj K.obj)

/-- Direct-image functor `C ⥤ Comma F.dirImage (𝟭 B)` induced by a comma 2-cell
`lam : G.comp F ⟶ H.comp (LFPMorphism.id B)`, sending `X : C` to `lam.app.app X :
F.dirImage.obj (G.dirImage.obj X) ⟶ H.dirImage.obj X`. -/
@[simps, implicit_reducible]
def liftDirImage (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    C ⥤ CategoryTheory.Comma F.dirImage (𝟭 B) where
  obj X :=
    { left := G.dirImage.obj X
      right := H.dirImage.obj X
      hom := lam.app.app X }
  map f :=
    { left := G.dirImage.map f
      right := H.dirImage.map f
      w := lam.app.naturality f }

/-- Definitional expansion of `Comma.liftDirImage` on objects. -/
theorem liftDirImage_def (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A)
    (H : LFPMorphism.{w} C B) (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) (X : C) :
    (Comma.liftDirImage F G H lam).obj X =
      { left := G.dirImage.obj X, right := H.dirImage.obj X, hom := lam.app.app X } := rfl

@[simp, grind =]
theorem liftDirImage_comp_fst (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A)
    (H : LFPMorphism.{w} C B) (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    Comma.liftDirImage F G H lam ⋙ CategoryTheory.Comma.fst F.dirImage (𝟭 B) = G.dirImage := rfl

@[simp, grind =]
theorem liftDirImage_comp_snd (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A)
    (H : LFPMorphism.{w} C B) (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    Comma.liftDirImage F G H lam ⋙ CategoryTheory.Comma.snd F.dirImage (𝟭 B) = H.dirImage := rfl

/-- `Comma.liftDirImage F G H lam` preserves limits of any size because `G.dirImage` and
`H.dirImage` are right adjoints and `Comma.fst`/`Comma.snd` jointly reflect limits. -/
noncomputable instance preservesLimitsOfSize_liftDirImage
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    PreservesLimitsOfSize.{w₁, w₂} (Comma.liftDirImage F G H lam) where
  preservesLimitsOfShape :=
    { preservesLimit :=
        { preserves {c} hc := ⟨CategoryTheory.Comma.fstSndJointlyReflectLimit
            (IsLimit.ofIsoLimit (isLimitOfPreserves G.dirImage hc)
              (Cone.ext (Iso.refl _) (fun _ ↦ by dsimp; simp)))
            (IsLimit.ofIsoLimit (isLimitOfPreserves H.dirImage hc)
              (Cone.ext (Iso.refl _) (fun _ ↦ by dsimp; simp)))⟩ } }

/-- `Comma.liftDirImage F G H lam` is finitely accessible relative to `w` because `F.dirImage`,
`G.dirImage`, and `H.dirImage` are finitely accessible and `Comma.fst`/`Comma.snd` jointly reflect
filtered colimits. -/
instance isFinitelyAccessible_liftDirImage (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A)
    (H : LFPMorphism.{w} C B) (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    (Comma.liftDirImage F G H lam).IsFinitelyAccessible.{w} := by
  refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{w}
  exact ⟨CategoryTheory.Comma.fstSndJointlyReflectColimit
    (IsColimit.ofIsoColimit (isColimitOfPreserves G.dirImage hc)
      (Cocone.ext (Iso.refl _) (fun _ ↦ by dsimp; simp)))
    (IsColimit.ofIsoColimit (isColimitOfPreserves H.dirImage hc)
      (Cocone.ext (Iso.refl _) (fun _ ↦ by dsimp; simp)))⟩

/-- Universal morphism `LFPMorphism.{w} C (Comma F.dirImage (𝟭 B))` induced by a 2-cell
`lam : G.comp F ⟶ H.comp (LFPMorphism.id B)` via the adjoint functor theorem for locally finitely
presentable categories (`LFPMorphism.ofDirImage`). -/
noncomputable def liftLFPMorphism
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [IsLocallyFinitelyPresentable.{w} C]
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    LFPMorphism.{w} C (CategoryTheory.Comma F.dirImage (𝟭 B)) :=
  LFPMorphism.ofDirImage.{w} (Comma.liftDirImage F G H lam)

/-- Definitional formula for `(Comma.liftLFPMorphism F G H lam).dirImage`. -/
theorem liftLFPMorphism_def
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [IsLocallyFinitelyPresentable.{w} C]
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    (Comma.liftLFPMorphism F G H lam).dirImage = Comma.liftDirImage F G H lam := rfl

@[simp, grind =]
theorem liftLFPMorphism_dirImage
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [IsLocallyFinitelyPresentable.{w} C]
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    (Comma.liftLFPMorphism F G H lam).dirImage = Comma.liftDirImage F G H lam := rfl

@[simp, grind =]
theorem liftLFPMorphism_dirImage_comp_pi1
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [IsLocallyFinitelyPresentable.{w} C]
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    (Comma.liftLFPMorphism F G H lam).dirImage ⋙ (Comma.pi1LFPMorphism F).dirImage =
      G.dirImage := rfl

@[simp, grind =]
theorem liftLFPMorphism_dirImage_comp_cod
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [IsLocallyFinitelyPresentable.{w} C]
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    (Comma.liftLFPMorphism F G H lam).dirImage ⋙ (Comma.codLFPMorphism F).dirImage =
      H.dirImage := rfl

/-- Canonical 2-isomorphism `(Comma.liftLFPMorphism F G H lam).comp (Comma.pi1LFPMorphism F) ≅ G`
witnessing the first projection of the comma universal property. -/
noncomputable def liftCompPi1Iso
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [IsLocallyFinitelyPresentable.{w} C]
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    (Comma.liftLFPMorphism F G H lam).comp (Comma.pi1LFPMorphism F) ≅ G :=
  LFPMorphism.isoMk (NatIso.ofComponents (fun X ↦ Iso.refl (G.dirImage.obj X))
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Canonical 2-isomorphism `(Comma.liftLFPMorphism F G H lam).comp (Comma.codLFPMorphism F) ≅ H`
witnessing the second projection of the comma universal property. -/
noncomputable def liftCompCodIso
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [IsLocallyFinitelyPresentable.{w} C]
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    (Comma.liftLFPMorphism F G H lam).comp (Comma.codLFPMorphism F) ≅ H :=
  LFPMorphism.isoMk (NatIso.ofComponents (fun X ↦ Iso.refl (H.dirImage.obj X))
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Whiskering `Comma.natTrans F.dirImage (𝟭 B)` on the left by `Comma.liftDirImage F G H lam`
recovers `lam.app`. -/
@[simp, grind =]
theorem liftDirImage_whiskerLeft_natTrans
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    Functor.whiskerLeft (Comma.liftDirImage F G H lam)
      (CategoryTheory.Comma.natTrans F.dirImage (𝟭 B)) = lam.app := by
  ext X
  rfl

/-- Whiskering `Comma.commaHom₂ F` on the left by `(Comma.liftLFPMorphism F G H lam).dirImage`
recovers the original 2-cell `lam.app` on direct images. -/
theorem liftLFPMorphism_whiskerLeft_commaHom₂
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [IsLocallyFinitelyPresentable.{w} C]
    (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} C A) (H : LFPMorphism.{w} C B)
    (lam : G.comp F ⟶ H.comp (LFPMorphism.id B)) :
    Functor.whiskerLeft (Comma.liftLFPMorphism F G H lam).dirImage (Comma.commaHom₂ F).app =
      lam.app := by
  ext X
  rfl

/-- Equivalence between 2-morphisms `S₁ ⟶ S₂` in
`LFPMorphism.{w} C (Comma F.dirImage (𝟭 B))` and coherent pairs of projected 2-morphisms on
`Comma.pi1LFPMorphism F` and `Comma.codLFPMorphism F`. -/
noncomputable def liftHom₂Equiv
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (F : LFPMorphism.{w} A B)
    (S₁ S₂ : LFPMorphism.{w} C (CategoryTheory.Comma F.dirImage (𝟭 B))) :
    (S₁ ⟶ S₂) ≃
      { p : (S₁.comp (Comma.pi1LFPMorphism F) ⟶ S₂.comp (Comma.pi1LFPMorphism F)) ×
            (S₁.comp (Comma.codLFPMorphism F) ⟶ S₂.comp (Comma.codLFPMorphism F)) //
          Functor.whiskerRight p.1.app F.dirImage ≫
            Functor.whiskerLeft S₂.dirImage (Comma.commaHom₂ F).app =
          Functor.whiskerLeft S₁.dirImage (Comma.commaHom₂ F).app ≫
            Functor.whiskerRight p.2.app (𝟭 B) } where
  toFun θ :=
    ⟨(⟨Functor.whiskerRight θ.app (Comma.pi1LFPMorphism F).dirImage⟩,
      ⟨Functor.whiskerRight θ.app (Comma.codLFPMorphism F).dirImage⟩),
      by ext X; exact (θ.app.app X).w⟩
  invFun p :=
    ⟨{ app X :=
         { left := p.1.1.app.app X
           right := p.1.2.app.app X
           w := congrArg (fun η ↦ η.app X) p.2 }
       naturality _ _ φ :=
         CommaMorphism.ext (p.1.1.app.naturality φ) (p.1.2.app.naturality φ) }⟩
  left_inv θ := LFPMorphism.hom_ext (NatTrans.ext (funext fun X ↦ CommaMorphism.ext rfl rfl))
  right_inv p := Subtype.ext (Prod.ext (LFPMorphism.hom_ext rfl) (LFPMorphism.hom_ext rfl))

end OmegaTriangleAndUnbundledUniversalProperty

end Comma

/-! ### 4. Bundled bicategorical comma objects in `LFPCat` -/

namespace LFPCat

open scoped Comma

section CommaObject

universe w v u

/-- Canonical comma cone over `F : A ⟶ B` and `𝟙 B : B ⟶ B` in `LFPCat.{w, v, max v u}`, with apex
`LFPCat.of (Comma F.dirImage (𝟭 B))`, first projection `Comma.pi1LFPMorphism F`, second projection
`Comma.codLFPMorphism F`, and structural 2-cell `Comma.commaHom₂ F`. -/
@[simps, implicit_reducible]
noncomputable def commaCone {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B) :
    CategoryTheory.Bicategory.CommaCone F (𝟙 B) where
  pt := LFPCat.of.{w} (CategoryTheory.Comma F.dirImage (𝟭 B))
  fst := Comma.pi1LFPMorphism F
  snd := Comma.codLFPMorphism F
  cell := Comma.commaHom₂ F

/-- Definitional expansion of `LFPCat.commaCone`. -/
theorem commaCone_def {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B) :
    LFPCat.commaCone F =
      { pt := LFPCat.of.{w} (CategoryTheory.Comma F.dirImage (𝟭 B))
        fst := Comma.pi1LFPMorphism F
        snd := Comma.codLFPMorphism F
        cell := Comma.commaHom₂ F } := rfl

/-- Explicit inverse functor `CommaConeAt C F (𝟙 B) ⥤ (C ⟶ (LFPCat.commaCone F).pt)` assembling a
comma cone in `LFPCat` into `Comma.liftLFPMorphism`. -/
@[simps!, implicit_reducible]
noncomputable def commaConeInverse {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B)
    (C : LFPCat.{w, v, max v u}) :
    CategoryTheory.Bicategory.CommaConeAt C F (𝟙 B) ⥤ (C ⟶ (LFPCat.commaCone F).pt) where
  obj s := Comma.liftLFPMorphism F s.fst s.snd s.cell
  map α :=
    ⟨{ app X :=
         { left := α.fst₂.app.app X
           right := α.snd₂.app.app X
           w := congrArg (fun θ : LFPMorphism.Hom₂ _ _ ↦ θ.app.app X) α.w }
       naturality _ _ φ :=
         CommaMorphism.ext (α.fst₂.app.naturality φ) (α.snd₂.app.naturality φ) }⟩
  map_id _ := LFPMorphism.hom_ext (NatTrans.ext (funext fun _ ↦ CommaMorphism.ext rfl rfl))
  map_comp _ _ := LFPMorphism.hom_ext (NatTrans.ext (funext fun _ ↦ CommaMorphism.ext rfl rfl))

/-- Definitional expansion of `LFPCat.commaConeInverse` on objects. -/
theorem commaConeInverse_def {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B)
    (C : LFPCat.{w, v, max v u}) (s : CategoryTheory.Bicategory.CommaConeAt C F (𝟙 B)) :
    (LFPCat.commaConeInverse F C).obj s = Comma.liftLFPMorphism F s.fst s.snd s.cell := rfl

/-- Universal equivalence `(C ⟶ (LFPCat.commaCone F).pt) ≌ CommaConeAt C F (𝟙 B)` exhibiting
`LFPCat.of (Comma F.dirImage (𝟭 B))` as the comma object `F ↓ B` in `LFPCat`. -/
@[simps!]
noncomputable def commaConeEquiv {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B)
    (C : LFPCat.{w, v, max v u}) :
    (C ⟶ (LFPCat.commaCone F).pt) ≌ CategoryTheory.Bicategory.CommaConeAt C F (𝟙 B) where
  functor := (LFPCat.commaCone F).whiskerLeftFunctor C
  inverse := LFPCat.commaConeInverse F C
  unitIso :=
    NatIso.ofComponents
      (fun u ↦ LFPMorphism.isoMk (NatIso.ofComponents
        (fun X ↦
          let y : CategoryTheory.Comma F.dirImage (𝟭 B) := u.dirImage.obj X
          CategoryTheory.Comma.isoMk (Iso.refl y.left) (Iso.refl y.right)
            (by
              change F.dirImage.map (𝟙 y.left) ≫ (𝟙 _ ≫ y.hom ≫ 𝟙 _) = y.hom ≫ 𝟙 y.right
              simp))
        (fun φ ↦
          let f : (u.dirImage.obj _) ⟶ (u.dirImage.obj _) := u.dirImage.map φ
          CommaMorphism.ext
            ((Category.comp_id f.left).trans (Category.id_comp f.left).symm)
            ((Category.comp_id f.right).trans (Category.id_comp f.right).symm))))
      (fun θ ↦ LFPMorphism.hom_ext (NatTrans.ext (funext fun X ↦
        let f : (_ : CategoryTheory.Comma F.dirImage (𝟭 B)) ⟶ _ := θ.app.app X
        CommaMorphism.ext
          ((Category.comp_id f.left).trans (Category.id_comp f.left).symm)
          ((Category.comp_id f.right).trans (Category.id_comp f.right).symm))))
  counitIso :=
    NatIso.ofComponents
      (fun s ↦ CategoryTheory.Bicategory.CommaConeAt.isoMk
        (Comma.liftCompPi1Iso F s.fst s.snd s.cell)
        (Comma.liftCompCodIso F s.fst s.snd s.cell)
        (LFPMorphism.hom_ext (NatTrans.ext (funext fun X ↦ by
          change F.dirImage.map (𝟙 (s.fst.dirImage.obj X)) ≫ s.cell.app.app X =
            (𝟙 _ ≫ s.cell.app.app X ≫ 𝟙 _) ≫ 𝟙 (s.snd.dirImage.obj X)
          simp))))
      (fun α ↦ CategoryTheory.Bicategory.CommaConeAt.hom_ext
        (LFPMorphism.hom_ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (α.fst₂.app.app X)).trans (Category.id_comp _).symm)))
        (LFPMorphism.hom_ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (α.snd₂.app.app X)).trans (Category.id_comp _).symm))))
  functor_unitIso_comp u :=
    CategoryTheory.Bicategory.CommaConeAt.hom_ext
      (LFPMorphism.hom_ext (NatTrans.ext (funext fun X ↦
        Category.id_comp (𝟙 (u.dirImage.obj X).left))))
      (LFPMorphism.hom_ext (NatTrans.ext (funext fun X ↦
        Category.id_comp (𝟙 (u.dirImage.obj X).right))))

/-- For every 1-morphism `F : A ⟶ B` in `LFPCat.{w, v, max v u}`, `LFPCat.commaCone F` is a
universal comma object in the bicategory `LFPCat`. -/
instance instIsCommaObjectCommaCone {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B) :
    CategoryTheory.Bicategory.IsCommaObject (LFPCat.commaCone F) :=
  ⟨fun C ↦ (LFPCat.commaConeEquiv F C).isEquivalence_functor⟩

/-- The forgetful pseudofunctor `LFPCat.forgetToCat` strictly preserves the apex of
`LFPCat.commaCone F`, identifying it with the apex of `Cat.commaCone` in `Cat`. -/
theorem forgetToCat_obj_commaCone_pt {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B) :
    LFPCat.forgetToCat.obj (LFPCat.commaCone F).pt =
      (CategoryTheory.Cat.commaCone (LFPCat.forgetToCat.map F)
        (𝟙 (LFPCat.forgetToCat.obj B))).pt := rfl

/-- `LFPCat.forgetToCat` strictly preserves the first projection of `LFPCat.commaCone F`. -/
theorem forgetToCat_map_commaCone_fst {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B) :
    LFPCat.forgetToCat.map (LFPCat.commaCone F).fst =
      (CategoryTheory.Cat.commaCone (LFPCat.forgetToCat.map F)
        (𝟙 (LFPCat.forgetToCat.obj B))).fst := rfl

/-- `LFPCat.forgetToCat` strictly preserves the second projection of `LFPCat.commaCone F`. -/
theorem forgetToCat_map_commaCone_snd {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B) :
    LFPCat.forgetToCat.map (LFPCat.commaCone F).snd =
      (CategoryTheory.Cat.commaCone (LFPCat.forgetToCat.map F)
        (𝟙 (LFPCat.forgetToCat.obj B))).snd := rfl

/-- `LFPCat.forgetToCat` strictly preserves the structural 2-cell of `LFPCat.commaCone F`. -/
theorem forgetToCat_map₂_commaCone_cell {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B) :
    LFPCat.forgetToCat.map₂ (LFPCat.commaCone F).cell =
      (CategoryTheory.Cat.commaCone (LFPCat.forgetToCat.map F)
        (𝟙 (LFPCat.forgetToCat.obj B))).cell := rfl

/-- Bundled strict equality of `Cat.commaCone` with the `LFPCat.forgetToCat` image of
`LFPCat.commaCone F`. -/
theorem forgetToCat_commaCone_eq {A B : LFPCat.{w, v, max v u}} (F : A ⟶ B) :
    CategoryTheory.Cat.commaCone (LFPCat.forgetToCat.map F) (𝟙 (LFPCat.forgetToCat.obj B)) =
      { pt := LFPCat.forgetToCat.obj (LFPCat.commaCone F).pt
        fst := LFPCat.forgetToCat.map (LFPCat.commaCone F).fst
        snd := LFPCat.forgetToCat.map (LFPCat.commaCone F).snd
        cell := LFPCat.forgetToCat.map₂ (LFPCat.commaCone F).cell } := rfl

end CommaObject

end LFPCat

/-! ### 5. Joint non-degenerate intended-domain witness (`colim ⊣ Functor.const`) -/

section ConcreteWitness

universe w

open scoped Comma

private instance instPreservesColimitsOfShapeFunctorConst
    {J : Type*} [Category* J] {K : Type*} [Category* K] {C : Type*} [Category* C] :
    PreservesColimitsOfShape J (Functor.const K : C ⥤ K ⥤ C) :=
  Limits.preservesColimitsOfShape_of_evaluation (Functor.const K) J fun k ↦
    preservesColimitsOfShape_of_natIso (Functor.constCompEvaluationObj C k).symm

private instance instIsFinitelyAccessibleFunctorConst
    {K : Type*} [Category* K] {C : Type*} [Category* C] :
    (Functor.const K : C ⥤ K ⥤ C).IsFinitelyAccessible.{w} := by
  have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨fun _ _ _ ↦ inferInstance⟩

/-- Genuine non-identity, non-equivalence morphism of locally finitely presentable categories
`LFPMorphism.{0} (Type 0) (WalkingParallelPair ⥤ Type 0)` given by the colimit/diagonal adjunction
`colim ⊣ Functor.const WalkingParallelPair` between sets and directed multigraphs. -/
noncomputable def colimConstLFPMorphism :
    LFPMorphism.{0} (Type 0) (WalkingParallelPair ⥤ Type 0) where
  invImage := colim
  dirImage := Functor.const WalkingParallelPair
  adj := Limits.colimConstAdj

/-- Definitional expansion of `colimConstLFPMorphism`. -/
theorem colimConstLFPMorphism_def :
    colimConstLFPMorphism.invImage = (colim : (WalkingParallelPair ⥤ Type 0) ⥤ Type 0) ∧
      colimConstLFPMorphism.dirImage = Functor.const WalkingParallelPair ∧
      colimConstLFPMorphism.adj = Limits.colimConstAdj := ⟨rfl, rfl, rfl⟩

@[simp, grind =]
theorem colimConstLFPMorphism_invImage :
    colimConstLFPMorphism.invImage = (colim : (WalkingParallelPair ⥤ Type 0) ⥤ Type 0) := rfl

@[simp, grind =]
theorem colimConstLFPMorphism_dirImage :
    colimConstLFPMorphism.dirImage = Functor.const WalkingParallelPair := rfl

@[simp, grind =]
theorem colimConstLFPMorphism_adj :
    colimConstLFPMorphism.adj = Limits.colimConstAdj := rfl

/-- `colimConstLFPMorphism.dirImage` is not an equivalence of categories because a graph with no
vertices (`Empty`) and one edge (`PUnit`) is not isomorphic to any constant diagram. -/
theorem not_isEquivalence_colimConstLFPMorphism_dirImage :
    ¬ colimConstLFPMorphism.dirImage.IsEquivalence := by
  intro hEqv
  let G : WalkingParallelPair ⥤ Type 0 :=
    parallelPair (TypeCat.ofHom (Empty.elim : Empty → PUnit.{1})) (TypeCat.ofHom Empty.elim)
  have hEss : (Functor.const WalkingParallelPair : Type 0 ⥤ _).EssSurj := hEqv.essSurj
  let e : (Functor.const WalkingParallelPair).obj (hEss.mem_essImage G).witness ≅ G :=
    Functor.essImage.getIso (hEss.mem_essImage G)
  exact Empty.elim (e.hom.app .zero (e.inv.app .one PUnit.unit))

/-- `colimConstLFPMorphism` bundled as a 1-morphism in `LFPCat.{0, 0, 1}` between the distinct
objects `LFPCat.of (Type 0)` and `LFPCat.of (WalkingParallelPair ⥤ Type 0)`. -/
noncomputable def LFPCat.colimConstHom :
    LFPCat.of.{0} (Type 0) ⟶ LFPCat.of.{0} (WalkingParallelPair ⥤ Type 0) :=
  colimConstLFPMorphism

/-- Definitional expansion of `LFPCat.colimConstHom`. -/
theorem LFPCat.colimConstHom_def : LFPCat.colimConstHom = colimConstLFPMorphism := rfl

/-- Concrete instantiation of `IsCommaObject` on `LFPCat.commaCone LFPCat.colimConstHom` between
the distinct objects `LFPCat.of (Type 0)` and `LFPCat.of (WalkingParallelPair ⥤ Type 0)`. -/
theorem LFPCat.isCommaObject_commaCone_colimConstHom :
    LFPCat.of.{0} (Type 0) ≠ LFPCat.of.{0} (WalkingParallelPair ⥤ Type 0) ∧
      ¬ LFPCat.colimConstHom.dirImage.IsEquivalence ∧
      CategoryTheory.Bicategory.IsCommaObject (LFPCat.commaCone LFPCat.colimConstHom) :=
  ⟨LFPCat.typeObj_ne_parallelPairFunctorTypeObj,
    not_isEquivalence_colimConstLFPMorphism_dirImage, inferInstance⟩

/-- Finitely presentable witness in
`Comma (Functor.const WalkingParallelPair) (𝟭 (WalkingParallelPair ⥤ Type 0))` given by the
identity section on `Bool`. -/
def Comma.colimConstBoolSection :
    CategoryTheory.Comma (Functor.const WalkingParallelPair) (𝟭 (WalkingParallelPair ⥤ Type 0)) :=
  (Comma.idSection (Functor.const WalkingParallelPair)).obj Bool

/-- Definitional expansion of `Comma.colimConstBoolSection`. -/
theorem Comma.colimConstBoolSection_def :
    Comma.colimConstBoolSection =
      (Comma.idSection (Functor.const WalkingParallelPair)).obj Bool := rfl

/-- Non-finitely-presentable witness in
`Comma (Functor.const WalkingParallelPair) (𝟭 (WalkingParallelPair ⥤ Type 0))` given by the
identity section on `ℕ`. -/
def Comma.colimConstNatSection :
    CategoryTheory.Comma (Functor.const WalkingParallelPair) (𝟭 (WalkingParallelPair ⥤ Type 0)) :=
  (Comma.idSection (Functor.const WalkingParallelPair)).obj ℕ

/-- Definitional expansion of `Comma.colimConstNatSection`. -/
theorem Comma.colimConstNatSection_def :
    Comma.colimConstNatSection =
      (Comma.idSection (Functor.const WalkingParallelPair)).obj ℕ := rfl

/-- `Comma.colimConstBoolSection` is finitely presentable in
`Comma (Functor.const WalkingParallelPair) (𝟭 (WalkingParallelPair ⥤ Type 0))`. -/
theorem Comma.isFinitelyPresentable_colimConstBoolSection :
    IsFinitelyPresentable.{0} Comma.colimConstBoolSection := by
  have _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : IsFinitelyPresentable.{0} Bool :=
    ((CategoryTheory.Arrow.isFinitelyPresentable_iff
      (CategoryTheory.Arrow.mk (↾Bool.not : Bool ⟶ Bool))).mp
        CategoryTheory.isFinitelyPresentable_arrow_bool_not).1
  change IsFinitelyPresentable.{0}
    ((Comma.pi1LFPMorphism colimConstLFPMorphism).invImage.obj Bool)
  infer_instance

/-- `Comma.colimConstNatSection` is not finitely presentable in
`Comma (Functor.const WalkingParallelPair) (𝟭 (WalkingParallelPair ⥤ Type 0))`. -/
theorem Comma.not_isFinitelyPresentable_colimConstNatSection :
    ¬ IsFinitelyPresentable.{0} Comma.colimConstNatSection := by
  have _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  change ¬ IsFinitelyPresentable.{0}
    ((Comma.idSection colimConstLFPMorphism.dirImage).obj ℕ)
  rw [Comma.isFinitelyPresentable_comma_iff.{0}]
  intro hx
  have hNat : IsFinitelyPresentable.{0} ℕ := hx.1
  exact CategoryTheory.not_isFinitelyPresentable_arrow_nat_succ
    ((CategoryTheory.Arrow.isFinitelyPresentable_iff
      (CategoryTheory.Arrow.mk (↾Nat.succ : ℕ ⟶ ℕ))).mpr ⟨hNat, hNat⟩)

/-- Joint non-vacuity and separation witness for `colimConstLFPMorphism`: its comma category is
locally finitely presentable, forms the comma object in `LFPCat.{0, 0, 1}`, and contains both
finitely presentable and non-finitely-presentable objects. -/
theorem Comma.exists_fp_and_not_fp_colimConst_comma :
    IsLocallyFinitelyPresentable.{0}
        (CategoryTheory.Comma colimConstLFPMorphism.dirImage
          (𝟭 (WalkingParallelPair ⥤ Type 0))) ∧
      (∃ x : CategoryTheory.Comma colimConstLFPMorphism.dirImage
          (𝟭 (WalkingParallelPair ⥤ Type 0)), IsFinitelyPresentable.{0} x) ∧
      (∃ y : CategoryTheory.Comma colimConstLFPMorphism.dirImage
          (𝟭 (WalkingParallelPair ⥤ Type 0)), ¬ IsFinitelyPresentable.{0} y) :=
  ⟨inferInstance,
    ⟨Comma.colimConstBoolSection, Comma.isFinitelyPresentable_colimConstBoolSection⟩,
    ⟨Comma.colimConstNatSection, Comma.not_isFinitelyPresentable_colimConstNatSection⟩⟩

end ConcreteWitness

end Papers.arxiv_2104_06537
