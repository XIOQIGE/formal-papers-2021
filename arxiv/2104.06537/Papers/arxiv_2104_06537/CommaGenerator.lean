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

public import Mathlib.CategoryTheory.Limits.Comma
public import Papers.arxiv_2104_06537.CommaAdjunctions

import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Pointwise Comma Limits, Coslice Fiber Functors, and the Comma Generator

This module formalizes the pointwise limit and filtered-colimit formulas in `Comma G (𝟭 B)`, the
coslice fiber functor `Comma.fromUnder G M : Under (G.obj M) ⥤ Comma G (𝟭 B)`, and the generator
of finitely presentable objects in `Comma F.dirImage (𝟭 B)` from Section 3 Part A (lines 1553–1726
and 1859–1868) of Axel Osmond, *On coslices and commas of locally finitely presentable categories*
(`arXiv:2104.06537v1`), under standard Lean axioms on canonical Mathlib categorical carriers
(`CategoryTheory.Comma`, `CategoryTheory.Arrow`, `CategoryTheory.Under`,
`CategoryTheory.ObjectProperty`, and `CategoryTheory.IsFinitelyPresentable`).

## Mathematical overview

1. **Pointwise limits and filtered colimits in `Comma G (𝟭 B)`**: Limits of arbitrary diagram
   shape and `w`-filtered colimits in `Comma G (𝟭 B)` are computed componentwise in `A`, `B`, and
   `Arrow B` when `G : A ⥤ B` preserves the corresponding limits or is `w`-finitely accessible.
2. **Coslice fiber functor `Comma.fromUnder`**: Fixing `M : A`, the embedding
   `Comma.fromUnder G M : Under (G.obj M) ⥤ Comma G (𝟭 B)` identifies `Under (G.obj M)` with the
   fiber over `M` and preserves connected colimits (when `G` does) and `w`-filtered colimits (when
   `G` is `w`-finitely accessible).
3. **Generator of the comma and finite presentability**: For `F : LFPMorphism.{w} A B`,
   `Comma.commaGeneratorProp.{w} F` consists of objects `x : Comma F.dirImage (𝟭 B)` such that
   `x.left` is `w`-finitely presentable in `A` and `x.hom` fits into a pushout square along a
   morphism `k : K ⟶ K'` between `w`-finitely presentable objects in `B`. This property is closed
   under isomorphisms, `w`-essentially small when `A` is finitely accessible and `B` is locally
   finitely presentable, and every object satisfying it is `w`-finitely presentable in
   `Comma F.dirImage (𝟭 B)`.

## Main declarations

- **Pointwise comma limits and filtered colimits**:
  `Papers.arxiv_2104_06537.Comma.hasLimitsOfSize_id`,
  `Papers.arxiv_2104_06537.Comma.preservesLimitsOfShape_toArrow`,
  `Papers.arxiv_2104_06537.Comma.toArrowLimitIso`,
  `Papers.arxiv_2104_06537.Comma.limitLeftIso`,
  `Papers.arxiv_2104_06537.Comma.limitRightIso`,
  `Papers.arxiv_2104_06537.Comma.mapLimitLeftIso`,
  `Papers.arxiv_2104_06537.Comma.toArrowColimitIsoOfFiltered`,
  `Papers.arxiv_2104_06537.Comma.colimitLeftIsoOfFiltered`,
  `Papers.arxiv_2104_06537.Comma.colimitRightIsoOfFiltered`,
  `Papers.arxiv_2104_06537.Comma.mapColimitLeftIsoOfFiltered`.
- **Coslice fiber functor**:
  `Papers.arxiv_2104_06537.Comma.fromUnder`,
  `Papers.arxiv_2104_06537.Comma.preservesColimitsOfShape_fromUnder_of_isConnected`,
  `Papers.arxiv_2104_06537.Comma.isFinitelyAccessible_fromUnder`.
- **Comma generator, essential smallness, and finite presentability**:
  `Papers.arxiv_2104_06537.Comma.commaGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.CommaGenerator`,
  `Papers.arxiv_2104_06537.Comma.commaGeneratorProp_mk_of_isPushout`,
  `Papers.arxiv_2104_06537.Comma.commaGeneratorProp_fromUnder`,
  `Papers.arxiv_2104_06537.Comma.commaGeneratorProp_unitPushout_obj`,
  `Papers.arxiv_2104_06537.Comma.instIsClosedUnderIsomorphismsCommaGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.instEssentiallySmallCommaGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.isFinitelyPresentable_of_commaGeneratorProp`,
  `Papers.arxiv_2104_06537.Comma.commaGeneratorProp_le_isFinitelyPresentable`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 3 (`CosliceLFP.tex`, lines 1553–1726 & 1859–1868):
  - Pointwise limits and filtered colimits in `F_* ↓ B` (lines 1553–1570):
    `Comma.hasLimitsOfSize_id`, `Comma.preservesLimitsOfShape_toArrow`, `Comma.toArrowLimitIso`,
    `Comma.limitLeftIso`, `Comma.limitRightIso`, `Comma.mapLimitLeftIso`,
    `Comma.toArrowColimitIsoOfFiltered`, `Comma.colimitLeftIsoOfFiltered`,
    `Comma.colimitRightIsoOfFiltered`, `Comma.mapColimitLeftIsoOfFiltered`.
  - Coslice fiber embedding `F_*(M) ↓ B ↪ F_* ↓ B` (lines 1859–1868):
    `Comma.fromUnder`, `Comma.fromUnder_comp_fst`, `Comma.fromUnder_comp_snd`,
    `Comma.preservesColimitsOfShape_fromUnder_of_isConnected`,
    `Comma.isFinitelyAccessible_fromUnder`.
  - Definition 3.1 (lines 1577–1589): `Comma.commaGeneratorProp`, `Comma.CommaGenerator`,
    `Comma.commaGeneratorProp_mk_of_isPushout`, `Comma.commaGeneratorProp_fromUnder`,
    `Comma.commaGeneratorProp_unitPushout_obj`,
    `Comma.instIsClosedUnderIsomorphismsCommaGeneratorProp`.
  - Remark on essential smallness (lines 1591–1593):
    `Comma.instEssentiallySmallCommaGeneratorProp`.
  - Lemma 3.2 (lines 1595–1726): `Comma.isFinitelyPresentable_of_commaGeneratorProp`,
    `Comma.commaGeneratorProp_le_isFinitelyPresentable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits Opposite

namespace Comma

/-! ### 1. Pointwise limits, filtered colimits, and coslice fiber functor in `Comma G (𝟭 B)` -/

section PointwiseLimitsAndFilteredColimits

universe w w' w'' v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- When `A` and `B` admit limits of shape `I`, `Comma G (𝟭 B)` admits limits of shape `I`. -/
scoped instance hasLimitsOfShape_id {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B) :
    HasLimitsOfShape I (CategoryTheory.Comma G (𝟭 B)) := inferInstance

/-- When `A` and `B` admit limits of size `(w', w'')`, `Comma G (𝟭 B)` admits limits of size
`(w', w'')`. -/
scoped instance hasLimitsOfSize_id [HasLimitsOfSize.{w', w''} A] [HasLimitsOfSize.{w', w''} B]
    (G : A ⥤ B) : HasLimitsOfSize.{w', w''} (CategoryTheory.Comma G (𝟭 B)) := inferInstance

/-- When `A` and `B` admit limits of shape `I` and `G : A ⥤ B` preserves them, `Comma.toArrow G`
preserves limits of shape `I`. -/
noncomputable instance preservesLimitsOfShape_toArrow {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B) [PreservesLimitsOfShape I G] :
    PreservesLimitsOfShape I (Comma.toArrow G) where
  preservesLimit := { preserves hc := ⟨CategoryTheory.Comma.fstSndJointlyReflectLimit
    (L := 𝟭 B) (R := 𝟭 B) (isLimitOfPreserves (CategoryTheory.Comma.fst G (𝟭 B) ⋙ G) hc)
    (isLimitOfPreserves (CategoryTheory.Comma.snd G (𝟭 B)) hc)⟩ }

/-- Pointwise limit formula in `Arrow B` for `D : I ⥤ Comma G (𝟭 B)`: when `A` and `B` have limits
of shape `I` and `G` preserves them, `(Comma.toArrow G).obj (limit D)` is canonically isomorphic
to `limit (D ⋙ Comma.toArrow G)`. -/
noncomputable def toArrowLimitIso {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B) [PreservesLimitsOfShape I G]
    (D : I ⥤ CategoryTheory.Comma G (𝟭 B)) :
    (Comma.toArrow G).obj (limit D) ≅ limit (D ⋙ Comma.toArrow G) :=
  preservesLimitIso (Comma.toArrow G) D

/-- Left-component limit isomorphism `(limit D).left ≅ limit (D ⋙ Comma.fst G (𝟭 B))` for any
diagram `D : I ⥤ Comma G (𝟭 B)` when `A` and `B` have limits of shape `I`. -/
noncomputable def limitLeftIso {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B)
    (D : I ⥤ CategoryTheory.Comma G (𝟭 B)) :
    (limit D).left ≅ limit (D ⋙ CategoryTheory.Comma.fst G (𝟭 B)) :=
  preservesLimitIso (CategoryTheory.Comma.fst G (𝟭 B)) D

/-- Right-component limit isomorphism `(limit D).right ≅ limit (D ⋙ Comma.snd G (𝟭 B))` for any
diagram `D : I ⥤ Comma G (𝟭 B)` when `A` and `B` have limits of shape `I`. -/
noncomputable def limitRightIso {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B)
    (D : I ⥤ CategoryTheory.Comma G (𝟭 B)) :
    (limit D).right ≅ limit (D ⋙ CategoryTheory.Comma.snd G (𝟭 B)) :=
  preservesLimitIso (CategoryTheory.Comma.snd G (𝟭 B)) D

/-- Direct-image limit comparison `G.obj (limit D).left ≅ limit (D ⋙ Comma.fst G (𝟭 B) ⋙ G)` when
`A` and `B` have limits of shape `I` and `G` preserves them. -/
noncomputable def mapLimitLeftIso {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B) [PreservesLimitsOfShape I G]
    (D : I ⥤ CategoryTheory.Comma G (𝟭 B)) :
    G.obj (limit D).left ≅ limit (D ⋙ CategoryTheory.Comma.fst G (𝟭 B) ⋙ G) :=
  preservesLimitIso (CategoryTheory.Comma.fst G (𝟭 B) ⋙ G) D

@[simp, grind =] theorem toArrowLimitIso_hom_π {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B) [PreservesLimitsOfShape I G]
    (D : I ⥤ CategoryTheory.Comma G (𝟭 B)) (i : I) :
    (Comma.toArrowLimitIso G D).hom ≫ limit.π (D ⋙ Comma.toArrow G) i =
      (Comma.toArrow G).map (limit.π D i) :=
  preservesLimitIso_hom_π (Comma.toArrow G) D i

@[simp, grind =] theorem limitLeftIso_hom_π {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B)
    (D : I ⥤ CategoryTheory.Comma G (𝟭 B)) (i : I) :
    (Comma.limitLeftIso G D).hom ≫ limit.π (D ⋙ CategoryTheory.Comma.fst G (𝟭 B)) i =
      (limit.π D i).left :=
  preservesLimitIso_hom_π (CategoryTheory.Comma.fst G (𝟭 B)) D i

@[simp, grind =] theorem limitRightIso_hom_π {I : Type w''} [Category.{w'} I]
    [HasLimitsOfShape I A] [HasLimitsOfShape I B] (G : A ⥤ B)
    (D : I ⥤ CategoryTheory.Comma G (𝟭 B)) (i : I) :
    (Comma.limitRightIso G D).hom ≫ limit.π (D ⋙ CategoryTheory.Comma.snd G (𝟭 B)) i =
      (limit.π D i).right :=
  preservesLimitIso_hom_π (CategoryTheory.Comma.snd G (𝟭 B)) D i

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Scoped bridge from `[HasCardinalFilteredColimits.{w} C Cardinal.aleph0.{w}]` to
`HasFilteredColimitsOfSize.{w, w} C` for `w`-filtered colimit synthesis. -/
scoped instance hasFilteredColimitsOfSize_of_hasCardinalFilteredColimits
    {C : Type u₁} [Category.{v₁} C] [HasCardinalFilteredColimits.{w} C Cardinal.aleph0.{w}] :
    HasFilteredColimitsOfSize.{w, w} C :=
  HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mp inferInstance

/-- Scoped bridge from `[G.IsFinitelyAccessible.{w}]` to
`PreservesFilteredColimitsOfSize.{w, w} G` for `w`-filtered colimit preservation synthesis. -/
scoped instance preservesFilteredColimitsOfSize_of_isFinitelyAccessible (G : A ⥤ B)
    [G.IsFinitelyAccessible.{w}] : PreservesFilteredColimitsOfSize.{w, w} G :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mp inferInstance

/-- When `A` and `B` have `ℵ₀`-filtered colimits relative to `w` and `G : A ⥤ B` is finitely
accessible relative to `w`, `Comma G (𝟭 B)` has `ℵ₀`-filtered colimits relative to `w`. -/
scoped instance hasCardinalFilteredColimits_id
    [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] :
    HasCardinalFilteredColimits.{w} (CategoryTheory.Comma G (𝟭 B)) Cardinal.aleph0.{w} :=
  inferInstance

/-- Pointwise filtered-colimit formula in `Arrow B` for `D : J ⥤ Comma G (𝟭 B)` over a `w`-small
filtered category `J`: `(Comma.toArrow G).obj (colimit D) ≅ colimit (D ⋙ Comma.toArrow G)`. -/
noncomputable def toArrowColimitIsoOfFiltered {J : Type w} [SmallCategory J] [IsFiltered J]
    [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] (D : J ⥤ CategoryTheory.Comma G (𝟭 B)) :
    (Comma.toArrow G).obj (colimit D) ≅ colimit (D ⋙ Comma.toArrow G) :=
  preservesColimitIso (Comma.toArrow G) D

/-- Left-component filtered-colimit isomorphism
`(colimit D).left ≅ colimit (D ⋙ Comma.fst G (𝟭 B))` over a `w`-small filtered category `J`. -/
noncomputable def colimitLeftIsoOfFiltered {J : Type w} [SmallCategory J] [IsFiltered J]
    [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] (D : J ⥤ CategoryTheory.Comma G (𝟭 B)) :
    (colimit D).left ≅ colimit (D ⋙ CategoryTheory.Comma.fst G (𝟭 B)) :=
  preservesColimitIso (CategoryTheory.Comma.fst G (𝟭 B)) D

/-- Right-component filtered-colimit isomorphism
`(colimit D).right ≅ colimit (D ⋙ Comma.snd G (𝟭 B))` over a `w`-small filtered category `J`. -/
noncomputable def colimitRightIsoOfFiltered {J : Type w} [SmallCategory J] [IsFiltered J]
    [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] (D : J ⥤ CategoryTheory.Comma G (𝟭 B)) :
    (colimit D).right ≅ colimit (D ⋙ CategoryTheory.Comma.snd G (𝟭 B)) :=
  preservesColimitIso (CategoryTheory.Comma.snd G (𝟭 B)) D

/-- Direct-image filtered-colimit comparison
`G.obj (colimit D).left ≅ colimit (D ⋙ Comma.fst G (𝟭 B) ⋙ G)` over a `w`-small filtered
category `J`. -/
noncomputable def mapColimitLeftIsoOfFiltered {J : Type w} [SmallCategory J] [IsFiltered J]
    [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] (D : J ⥤ CategoryTheory.Comma G (𝟭 B)) :
    G.obj (colimit D).left ≅ colimit (D ⋙ CategoryTheory.Comma.fst G (𝟭 B) ⋙ G) :=
  preservesColimitIso (CategoryTheory.Comma.fst G (𝟭 B) ⋙ G) D

@[simp, grind =] theorem ι_toArrowColimitIsoOfFiltered_inv {J : Type w} [SmallCategory J]
    [IsFiltered J] [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] (D : J ⥤ CategoryTheory.Comma G (𝟭 B)) (j : J) :
    colimit.ι (D ⋙ Comma.toArrow G) j ≫ (Comma.toArrowColimitIsoOfFiltered G D).inv =
      (Comma.toArrow G).map (colimit.ι D j) :=
  ι_preservesColimitIso_inv (Comma.toArrow G) D j

@[simp, grind =] theorem ι_colimitLeftIsoOfFiltered_inv {J : Type w} [SmallCategory J]
    [IsFiltered J] [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] (D : J ⥤ CategoryTheory.Comma G (𝟭 B)) (j : J) :
    colimit.ι (D ⋙ CategoryTheory.Comma.fst G (𝟭 B)) j ≫
        (Comma.colimitLeftIsoOfFiltered G D).inv = (colimit.ι D j).left :=
  ι_preservesColimitIso_inv (CategoryTheory.Comma.fst G (𝟭 B)) D j

@[simp, grind =] theorem ι_colimitRightIsoOfFiltered_inv {J : Type w} [SmallCategory J]
    [IsFiltered J] [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] (D : J ⥤ CategoryTheory.Comma G (𝟭 B)) (j : J) :
    colimit.ι (D ⋙ CategoryTheory.Comma.snd G (𝟭 B)) j ≫
        (Comma.colimitRightIsoOfFiltered G D).inv = (colimit.ι D j).right :=
  ι_preservesColimitIso_inv (CategoryTheory.Comma.snd G (𝟭 B)) D j

end PointwiseLimitsAndFilteredColimits

section CosliceFiberFunctor

universe w w' w'' v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Coslice fiber functor embedding `Under (G.obj M)` into `Comma G (𝟭 B)` at fixed domain object
`M : A`, sending `u : G.obj M ⟶ Y` to `{ left := M, right := Y, hom := u }` and `φ : u ⟶ v` to
`(𝟙 M, φ.right)`. -/
@[simps, implicit_reducible]
def fromUnder (G : A ⥤ B) (M : A) :
    CategoryTheory.Under (G.obj M) ⥤ CategoryTheory.Comma G (𝟭 B) where
  obj u := { left := M, right := u.right, hom := u.hom }
  map φ :=
    { left := 𝟙 M, right := φ.right
      w := by dsimp; rw [G.map_id, Category.id_comp]; exact (CategoryTheory.Under.w φ).symm }
  map_id _ := CommaMorphism.ext rfl rfl
  map_comp _ _ := CommaMorphism.ext (Category.id_comp _).symm rfl

/-- Definitional expansion of `Comma.fromUnder` on objects. -/
theorem fromUnder_def (G : A ⥤ B) (M : A) :
    (Comma.fromUnder G M).obj = (fun u ↦ { left := M, right := u.right, hom := u.hom }) := rfl

/-- Projecting `Comma.fromUnder G M` to `A` yields the constant functor with value `M`. -/
@[simp, grind =] theorem fromUnder_comp_fst (G : A ⥤ B) (M : A) :
    Comma.fromUnder G M ⋙ CategoryTheory.Comma.fst G (𝟭 B) =
      (Functor.const (CategoryTheory.Under (G.obj M))).obj M := rfl

/-- Projecting `Comma.fromUnder G M` to `B` yields `Under.forget (G.obj M)`. -/
@[simp, grind =] theorem fromUnder_comp_snd (G : A ⥤ B) (M : A) :
    Comma.fromUnder G M ⋙ CategoryTheory.Comma.snd G (𝟭 B) =
      CategoryTheory.Under.forget (G.obj M) := rfl

/-- `Comma.fromUnder G M` is faithful because `Under.forget (G.obj M)` recovers its action on
morphisms. -/
instance instFaithfulFromUnder (G : A ⥤ B) (M : A) : (Comma.fromUnder G M).Faithful where
  map_injective h := CategoryTheory.Under.UnderMorphism.ext congr($(h).right)

/-- When `J` is connected and `G : A ⥤ B` preserves `J`-colimits, `Comma.fromUnder G M` preserves
colimits of shape `J`, since the left projection is the constant cocone at `M` over the connected
category `J` and the right projection is `Under.forget (G.obj M)`. -/
noncomputable instance preservesColimitsOfShape_fromUnder_of_isConnected
    {J : Type w'} [Category.{w''} J] [IsConnected J] (G : A ⥤ B) [PreservesColimitsOfShape J G]
    (M : A) : PreservesColimitsOfShape J (Comma.fromUnder G M) where
  preservesColimit :=
    { preserves {c} hc := by
        have _ : PreservesColimitsOfShape J (CategoryTheory.Under.forget (G.obj M)) :=
          Under.preservesColimitsOfShape_forget_of_final_incl (G.obj M)
        have hLeft : IsColimit ((CategoryTheory.Comma.fst G (𝟭 B)).mapCocone
            ((Comma.fromUnder G M).mapCocone c)) :=
          IsColimit.ofIsoColimit (isColimitConstCocone J M)
            (Cocone.ext (Iso.refl M) (fun _ ↦ by dsimp; simp))
        have hRight : IsColimit ((CategoryTheory.Comma.snd G (𝟭 B)).mapCocone
            ((Comma.fromUnder G M).mapCocone c)) :=
          IsColimit.ofIsoColimit (isColimitOfPreserves (CategoryTheory.Under.forget (G.obj M)) hc)
            (Cocone.ext (Iso.refl c.pt.right) (fun _ ↦ by dsimp; simp))
        exact ⟨CategoryTheory.Comma.fstSndJointlyReflectColimit hLeft hRight⟩ }

/-- When `G : A ⥤ B` is finitely accessible relative to `w`, the coslice fiber functor
`Comma.fromUnder G M` is finitely accessible relative to `w`. -/
instance isFinitelyAccessible_fromUnder (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] (M : A) :
    (Comma.fromUnder G M).IsFinitelyAccessible.{w} := by
  have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨fun J _ _ ↦ ?_⟩
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{w}
  have : IsConnected J := IsFiltered.isConnected J
  have : PreservesColimitsOfShape J G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible Cardinal.aleph0.{w} J
  infer_instance

end CosliceFiberFunctor

/-! ### 2. Generator of the comma, essential smallness, and finite presentability -/

section CommaGenerator

universe w v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Object property on `Comma F.dirImage (𝟭 B)` selecting objects `x` whose domain `x.left` is
`w`-finitely presentable in `A` and whose arrow `x.hom : F.dirImage.obj x.left ⟶ x.right` arises
as a pushout in `B` of a morphism `k : K ⟶ K'` between `w`-finitely presentable objects of `B`. -/
@[pp_with_univ]
def commaGeneratorProp.{w', v₁', v₂', u₁', u₂'}
    {A' : Type u₁'} [Category.{v₁'} A'] {B' : Type u₂'} [Category.{v₂'} B']
    (F : LFPMorphism.{w'} A' B') : ObjectProperty (CategoryTheory.Comma F.dirImage (𝟭 B')) :=
  fun x ↦ IsFinitelyPresentable.{w'} x.left ∧
    ∃ (K K' : B') (_ : IsFinitelyPresentable.{w'} K) (_ : IsFinitelyPresentable.{w'} K')
      (k : K ⟶ K') (s : K ⟶ F.dirImage.obj x.left) (s' : K' ⟶ x.right), IsPushout k s s' x.hom

/-- Full subcategory of `Comma F.dirImage (𝟭 B)` cut out by `Comma.commaGeneratorProp.{w} F`. -/
@[pp_with_univ]
abbrev CommaGenerator.{w', v₁', v₂', u₁', u₂'}
    {A' : Type u₁'} [Category.{v₁'} A'] {B' : Type u₂'} [Category.{v₂'} B']
    (F : LFPMorphism.{w'} A' B') := (Comma.commaGeneratorProp.{w'} F).FullSubcategory

/-- Definitional expansion of `Comma.commaGeneratorProp`. -/
theorem commaGeneratorProp_def (F : LFPMorphism.{w} A B) :
    Comma.commaGeneratorProp.{w} F = fun x ↦ IsFinitelyPresentable.{w} x.left ∧
      ∃ (K K' : B) (_ : IsFinitelyPresentable.{w} K) (_ : IsFinitelyPresentable.{w} K')
        (k : K ⟶ K') (s : K ⟶ F.dirImage.obj x.left) (s' : K' ⟶ x.right),
        IsPushout k s s' x.hom := rfl

@[simp, grind =] theorem commaGeneratorProp_iff (F : LFPMorphism.{w} A B)
    (x : CategoryTheory.Comma F.dirImage (𝟭 B)) :
    Comma.commaGeneratorProp.{w} F x ↔ IsFinitelyPresentable.{w} x.left ∧
      ∃ (K K' : B) (_ : IsFinitelyPresentable.{w} K) (_ : IsFinitelyPresentable.{w} K')
        (k : K ⟶ K') (s : K ⟶ F.dirImage.obj x.left) (s' : K' ⟶ x.right),
        IsPushout k s s' x.hom := Iff.rfl

/-- Any pushout square `IsPushout k s s' f` with `M` `w`-finitely presentable in `A` and `K, K'`
`w`-finitely presentable in `B` exhibits `{ left := M, right := Y, hom := f }` as an element of
`Comma.commaGeneratorProp.{w} F`. -/
theorem commaGeneratorProp_mk_of_isPushout (F : LFPMorphism.{w} A B)
    {M : A} [IsFinitelyPresentable.{w} M]
    {K K' Y : B} [IsFinitelyPresentable.{w} K] [IsFinitelyPresentable.{w} K']
    {k : K ⟶ K'} {s : K ⟶ F.dirImage.obj M} {s' : K' ⟶ Y} {f : F.dirImage.obj M ⟶ Y}
    (h : IsPushout k s s' f) :
    Comma.commaGeneratorProp.{w} F { left := M, right := Y, hom := f } :=
  ⟨inferInstance, K, K', inferInstance, inferInstance, k, s, s', h⟩

/-- If `M : A` is `w`-finitely presentable and `u : Under (F.dirImage.obj M)` fits into a pushout
square `IsPushout k s s' u.hom` with `K, K'` `w`-finitely presentable in `B`, then the fiber image
`(Comma.fromUnder F.dirImage M).obj u` belongs to `Comma.commaGeneratorProp.{w} F`. -/
theorem commaGeneratorProp_fromUnder (F : LFPMorphism.{w} A B)
    {M : A} [IsFinitelyPresentable.{w} M] {u : CategoryTheory.Under (F.dirImage.obj M)}
    {K K' : B} [IsFinitelyPresentable.{w} K] [IsFinitelyPresentable.{w} K']
    {k : K ⟶ K'} {s : K ⟶ F.dirImage.obj M} {s' : K' ⟶ u.right} (h : IsPushout k s s' u.hom) :
    Comma.commaGeneratorProp.{w} F ((Comma.fromUnder F.dirImage M).obj u) :=
  commaGeneratorProp_mk_of_isPushout F h

/-- For any `f : Arrow B` whose domain and codomain are `w`-finitely presentable in `B`, its image
under the left adjoint `Comma.unitPushout F.adj` belongs to `Comma.commaGeneratorProp.{w} F`. -/
theorem commaGeneratorProp_unitPushout_obj (F : LFPMorphism.{w} A B) [HasPushouts B]
    (f : CategoryTheory.Arrow B) [IsFinitelyPresentable.{w} f.left]
    [IsFinitelyPresentable.{w} f.right] :
    Comma.commaGeneratorProp.{w} F ((Comma.unitPushout F.adj).obj f) :=
  commaGeneratorProp_mk_of_isPushout F (IsPushout.of_hasPushout f.hom (F.adj.unit.app f.left))

/-- `Comma.commaGeneratorProp.{w} F` is closed under isomorphisms in `Comma F.dirImage (𝟭 B)`. -/
instance instIsClosedUnderIsomorphismsCommaGeneratorProp (F : LFPMorphism.{w} A B) :
    (Comma.commaGeneratorProp.{w} F).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx := by
    obtain ⟨hM, K, K', hK, hK', k, s, s', hpo⟩ := hx
    have : IsFinitelyPresentable.{w} x.left := hM
    let eL : x.left ≅ y.left := (CategoryTheory.Comma.fst F.dirImage (𝟭 B)).mapIso e
    have hyL : IsFinitelyPresentable.{w} y.left :=
      isCardinalPresentable_of_iso eL Cardinal.aleph0.{w}
    refine ⟨hyL, K, K', hK, hK', k, s ≫ F.dirImage.map e.hom.left, s' ≫ e.hom.right, ?_⟩
    exact hpo.of_iso (Iso.refl K) (Iso.refl K') (F.dirImage.mapIso eL)
      ((CategoryTheory.Comma.snd F.dirImage (𝟭 B)).mapIso e)
      (by simp) (by simp [eL]) (by simp) (dsimp% e.hom.w).symm

/-- When `A` is finitely accessible relative to `w` and `B` is locally finitely presentable
relative to `w`, `Comma.commaGeneratorProp.{w} F` is `w`-essentially small, parametrized up to
isomorphism by `w`-small models of finitely presentable objects in `A` and `B` and `w`-shrunk
hom-types in `B`. -/
instance instEssentiallySmallCommaGeneratorProp [IsFinitelyAccessibleCategory.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] (F : LFPMorphism.{w} A B) :
    ObjectProperty.EssentiallySmall.{w} (Comma.commaGeneratorProp.{w} F) where
  exists_small_le' := by
    have : IsAccessibleCategory.{w} B := ⟨Cardinal.aleph0.{w}, inferInstance, inferInstance⟩
    have : HasPushouts B := hasPushouts_of_isLocallyFinitelyPresentable.{w} B
    obtain ⟨IA, objA, hIA⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w}
      (isCardinalPresentable A Cardinal.aleph0.{w})
    obtain ⟨IB, objB, hIB⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w}
      (isCardinalPresentable B Cardinal.aleph0.{w})
    let Param : Type w := Σ (m : IA) (g₁ g₂ : IB),
      Shrink.{w} (objB g₁ ⟶ objB g₂) × Shrink.{w} (objB g₁ ⟶ F.dirImage.obj (objA m))
    let repr : Param → CategoryTheory.Comma F.dirImage (𝟭 B) := fun p ↦
      let k₀ := (equivShrink.{w} (objB p.2.1 ⟶ objB p.2.2.1)).symm p.2.2.2.1
      let s₀ := (equivShrink.{w} (objB p.2.1 ⟶ F.dirImage.obj (objA p.1))).symm p.2.2.2.2
      { left := objA p.1, right := pushout k₀ s₀, hom := pushout.inr k₀ s₀ }
    refine ⟨ObjectProperty.ofObj repr, inferInstance, fun x hx ↦ ?_⟩
    obtain ⟨hM, K, K', hK, hK', k, s, s', hpo⟩ := hx
    have hM' : (ObjectProperty.ofObj objA).isoClosure x.left := hIA ▸ hM
    have hK₁ : (ObjectProperty.ofObj objB).isoClosure K := hIB ▸ hK
    have hK₂ : (ObjectProperty.ofObj objB).isoClosure K' := hIB ▸ hK'
    rw [ObjectProperty.prop_isoClosure_iff] at hM' hK₁ hK₂
    obtain ⟨_, ⟨m⟩, ⟨eM⟩⟩ := hM'; obtain ⟨_, ⟨g₁⟩, ⟨eK⟩⟩ := hK₁; obtain ⟨_, ⟨g₂⟩, ⟨eK'⟩⟩ := hK₂
    let k₀ : objB g₁ ⟶ objB g₂ := eK.inv ≫ k ≫ eK'.hom
    let s₀ : objB g₁ ⟶ F.dirImage.obj (objA m) := eK.inv ≫ s ≫ F.dirImage.map eM.hom
    have hpo₀ : IsPushout k₀ s₀ (eK'.inv ≫ s') (F.dirImage.map eM.inv ≫ x.hom) :=
      hpo.of_iso eK eK' (F.dirImage.mapIso eM) (Iso.refl x.right)
        (by simp [k₀]) (by simp [s₀]) (by simp)
        (by dsimp; rw [Category.comp_id, ← F.dirImage.map_comp_assoc, eM.hom_inv_id,
          F.dirImage.map_id, Category.id_comp])
    let p : Param := ⟨m, g₁, g₂, (equivShrink.{w} (objB g₁ ⟶ objB g₂)) k₀,
      (equivShrink.{w} (objB g₁ ⟶ F.dirImage.obj (objA m))) s₀⟩
    rw [ObjectProperty.prop_isoClosure_iff]
    refine ⟨repr p, ObjectProperty.ofObj_apply repr p, ⟨?_⟩⟩
    have hrepr : repr p =
        { left := objA m, right := pushout k₀ s₀, hom := pushout.inr k₀ s₀ } := by
      dsimp [repr, p]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hrepr]
    refine CategoryTheory.Comma.isoMk eM hpo₀.isoPushout ?_
    dsimp
    rw [← hpo₀.inr_isoPushout_hom, ← Category.assoc, ← F.dirImage.map_comp_assoc, eM.hom_inv_id,
      F.dirImage.map_id, Category.id_comp]

/-- Every object satisfying `Comma.commaGeneratorProp.{w} F` is `w`-finitely presentable in
`Comma F.dirImage (𝟭 B)` whenever `A` and `B` admit `w`-filtered colimits. -/
theorem isFinitelyPresentable_of_commaGeneratorProp
    [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (F : LFPMorphism.{w} A B) {x : CategoryTheory.Comma F.dirImage (𝟭 B)}
    (hx : Comma.commaGeneratorProp.{w} F x) : IsFinitelyPresentable.{w} x := by
  obtain ⟨hM, K, K', hK, hK', k, s, s', hpo⟩ := hx
  have : IsFinitelyPresentable.{w} x.left := hM
  have : IsFinitelyPresentable.{w} K := hK
  have : IsFinitelyPresentable.{w} K' := hK'
  refine IsCardinalPresentable.mk fun I _ _ D c hc ↦ ?_
  have : IsFiltered I := isFiltered_of_isCardinalFiltered I Cardinal.aleph0.{w}
  have : HasColimitsOfShape I A :=
    HasCardinalFilteredColimits.hasColimitsOfShape A Cardinal.aleph0.{w} I
  have : HasColimitsOfShape I B :=
    HasCardinalFilteredColimits.hasColimitsOfShape B Cardinal.aleph0.{w} I
  have : PreservesColimitsOfShape I F.dirImage :=
    F.dirImage.preservesColimitsOfShape_of_isCardinalAccessible Cardinal.aleph0.{w} I
  let hcL : IsColimit ((CategoryTheory.Comma.fst F.dirImage (𝟭 B)).mapCocone c) :=
    isColimitOfPreserves (CategoryTheory.Comma.fst F.dirImage (𝟭 B)) hc
  let hcR : IsColimit ((CategoryTheory.Comma.snd F.dirImage (𝟭 B)).mapCocone c) :=
    isColimitOfPreserves (CategoryTheory.Comma.snd F.dirImage (𝟭 B)) hc
  refine ⟨fun φ ↦ ?_, fun i ψ₁ ψ₂ hψ ↦ ?_⟩
  · obtain ⟨i₁, a₁, ha₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcL φ.left
    obtain ⟨i₂, b₂, hb₂⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcR (s' ≫ φ.right)
    dsimp at a₁ ha₁ b₂ hb₂
    let j₀ : I := IsFiltered.max i₁ i₂
    let a₀ : x.left ⟶ (D.obj j₀).left := a₁ ≫ (D.map (IsFiltered.leftToMax i₁ i₂)).left
    let b₀' : K' ⟶ (D.obj j₀).right := b₂ ≫ (D.map (IsFiltered.rightToMax i₁ i₂)).right
    have ha₀ : a₀ ≫ (c.ι.app j₀).left = φ.left := by
      dsimp [a₀]; rw [Category.assoc, ← CategoryTheory.Comma.comp_left, c.w, ha₁]
    have hb₀' : b₀' ≫ (c.ι.app j₀).right = s' ≫ φ.right := by
      dsimp [b₀']; rw [Category.assoc, ← CategoryTheory.Comma.comp_right, c.w, hb₂]
    have heq₀ : (k ≫ b₀') ≫ (c.ι.app j₀).right =
        (s ≫ F.dirImage.map a₀ ≫ (D.obj j₀).hom) ≫ (c.ι.app j₀).right := by
      have hcw : (D.obj j₀).hom ≫ (c.ι.app j₀).right =
          F.dirImage.map (c.ι.app j₀).left ≫ c.pt.hom := (dsimp% (c.ι.app j₀).w).symm
      have hφw : F.dirImage.map φ.left ≫ c.pt.hom = x.hom ≫ φ.right := dsimp% φ.w
      rw [Category.assoc, hb₀', ← Category.assoc, hpo.w, Category.assoc, Category.assoc,
        Category.assoc, hcw, ← Category.assoc (F.dirImage.map a₀), ← F.dirImage.map_comp,
        ha₀, hφw]
    obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w} hcR
      (k ≫ b₀') (s ≫ F.dirImage.map a₀ ≫ (D.obj j₀).hom) heq₀
    dsimp at hu
    let aBar : x.left ⟶ (D.obj j).left := a₀ ≫ (D.map u).left
    have hcomm : k ≫ (b₀' ≫ (D.map u).right) = s ≫ (F.dirImage.map aBar ≫ (D.obj j).hom) := by
      have huw : (D.obj j₀).hom ≫ (D.map u).right =
          F.dirImage.map (D.map u).left ≫ (D.obj j).hom := (dsimp% (D.map u).w).symm
      calc
        k ≫ b₀' ≫ (D.map u).right = (k ≫ b₀') ≫ (D.map u).right := (Category.assoc _ _ _).symm
        _ = (s ≫ F.dirImage.map a₀ ≫ (D.obj j₀).hom) ≫ (D.map u).right := hu
        _ = s ≫ F.dirImage.map a₀ ≫ (D.obj j₀).hom ≫ (D.map u).right := by
          simp only [Category.assoc]
        _ = s ≫ F.dirImage.map a₀ ≫ F.dirImage.map (D.map u).left ≫ (D.obj j).hom := by rw [huw]
        _ = s ≫ F.dirImage.map aBar ≫ (D.obj j).hom := by
          change _ = s ≫ F.dirImage.map (a₀ ≫ (D.map u).left) ≫ (D.obj j).hom
          rw [F.dirImage.map_comp a₀ (D.map u).left, Category.assoc]
    refine ⟨j,
      { left := aBar
        right := hpo.desc (b₀' ≫ (D.map u).right) (F.dirImage.map aBar ≫ (D.obj j).hom) hcomm
        w := (hpo.inr_desc _ _ _).symm }, ?_⟩
    have haBar : aBar ≫ (c.ι.app j).left = φ.left := by
      change (a₀ ≫ (D.map u).left) ≫ (c.ι.app j).left = φ.left
      rw [Category.assoc, ← CategoryTheory.Comma.comp_left, c.w, ha₀]
    refine CommaMorphism.ext haBar ?_; dsimp; apply hpo.hom_ext
    · rw [hpo.inl_desc_assoc, Category.assoc, ← CategoryTheory.Comma.comp_right, c.w, hb₀']
    · have hcj : (D.obj j).hom ≫ (c.ι.app j).right =
          F.dirImage.map (c.ι.app j).left ≫ c.pt.hom := (dsimp% (c.ι.app j).w).symm
      rw [hpo.inr_desc_assoc, Category.assoc, hcj, ← F.dirImage.map_comp_assoc, haBar]
      exact dsimp% φ.w
  · have hL : ψ₁.left ≫ (c.ι.app i).left = ψ₂.left ≫ (c.ι.app i).left :=
      congrArg CommaMorphism.left hψ
    have hR : (s' ≫ ψ₁.right) ≫ (c.ι.app i).right = (s' ≫ ψ₂.right) ≫ (c.ι.app i).right := by
      simp only [Category.assoc, ← CategoryTheory.Comma.comp_right, hψ]
    obtain ⟨j₁, d₁, hd₁⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w} hcL ψ₁.left ψ₂.left hL
    obtain ⟨j₂, d₂, hd₂⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w}
      hcR (s' ≫ ψ₁.right) (s' ≫ ψ₂.right) hR
    dsimp at hd₁ hd₂
    obtain ⟨l, e₁, e₂, he⟩ := IsFiltered.span d₁ d₂
    refine ⟨l, d₁ ≫ e₁, ?_⟩
    have hLeftEq : (ψ₁ ≫ D.map (d₁ ≫ e₁)).left = (ψ₂ ≫ D.map (d₁ ≫ e₁)).left := by
      dsimp; rw [D.map_comp, CategoryTheory.Comma.comp_left, reassoc_of% hd₁]
    refine CommaMorphism.ext hLeftEq ?_
    apply hpo.hom_ext
    · rw [he]; dsimp
      rw [D.map_comp, CategoryTheory.Comma.comp_right, ← Category.assoc, ← Category.assoc, hd₂,
        Category.assoc, Category.assoc]
    · have hw₁ : x.hom ≫ (ψ₁ ≫ D.map (d₁ ≫ e₁)).right =
          F.dirImage.map (ψ₁ ≫ D.map (d₁ ≫ e₁)).left ≫ (D.obj l).hom :=
        (dsimp% (ψ₁ ≫ D.map (d₁ ≫ e₁)).w).symm
      have hw₂ : x.hom ≫ (ψ₂ ≫ D.map (d₁ ≫ e₁)).right =
          F.dirImage.map (ψ₂ ≫ D.map (d₁ ≫ e₁)).left ≫ (D.obj l).hom :=
        (dsimp% (ψ₂ ≫ D.map (d₁ ≫ e₁)).w).symm
      rw [hw₁, hLeftEq, hw₂]

/-- Inclusion of `Comma.commaGeneratorProp.{w} F` in the object property of `w`-finitely
presentable objects of `Comma F.dirImage (𝟭 B)`. -/
theorem commaGeneratorProp_le_isFinitelyPresentable
    [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}]
    (F : LFPMorphism.{w} A B) :
    Comma.commaGeneratorProp.{w} F ≤
      ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Comma F.dirImage (𝟭 B)) :=
  fun _ hx ↦ isFinitelyPresentable_of_commaGeneratorProp F hx

end CommaGenerator

/-! ### 3. Concrete benchmark checks on `Type 0` -/

section ConcreteWitnesses

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Positive benchmark check: the identity arrow on `Bool` belongs to
`Comma.commaGeneratorProp.{0} (LFPMorphism.id.{0} (Type 0))` and is finitely presentable in
`Comma (𝟭 (Type 0)) (𝟭 (Type 0))`. -/
theorem commaGeneratorProp_idSection_bool :
    Comma.commaGeneratorProp.{0} (LFPMorphism.id.{0} (Type 0))
      ((Comma.idSection (LFPMorphism.id.{0} (Type 0)).dirImage).obj Bool) ∧
      IsFinitelyPresentable.{0}
        ((Comma.idSection (LFPMorphism.id.{0} (Type 0)).dirImage).obj Bool) := by
  have : IsFinitelyPresentable.{0} Bool :=
    ((CategoryTheory.Arrow.isFinitelyPresentable_iff
      (CategoryTheory.Arrow.mk (↾Bool.not : Bool ⟶ Bool))).mp
        CategoryTheory.isFinitelyPresentable_arrow_bool_not).1
  have hpo : IsPushout (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) := IsPushout.of_horiz_isIso ⟨rfl⟩
  have hGen : Comma.commaGeneratorProp.{0} (LFPMorphism.id.{0} (Type 0))
      ((Comma.idSection (LFPMorphism.id.{0} (Type 0)).dirImage).obj Bool) :=
    commaGeneratorProp_mk_of_isPushout (LFPMorphism.id.{0} (Type 0)) hpo
  exact ⟨hGen, isFinitelyPresentable_of_commaGeneratorProp _ hGen⟩

/-- Negative benchmark check: the identity arrow on `ℕ` does not satisfy
`Comma.commaGeneratorProp.{0} (LFPMorphism.id.{0} (Type 0))`, because `ℕ` is not finitely
presentable in `Type 0`. -/
theorem not_commaGeneratorProp_idSection_nat :
    ¬ Comma.commaGeneratorProp.{0} (LFPMorphism.id.{0} (Type 0))
      ((Comma.idSection (LFPMorphism.id.{0} (Type 0)).dirImage).obj ℕ) := by
  intro hx
  have hNat : IsFinitelyPresentable.{0} ℕ := hx.1
  exact CategoryTheory.not_isFinitelyPresentable_arrow_nat_succ
    ((CategoryTheory.Arrow.isFinitelyPresentable_iff
      (CategoryTheory.Arrow.mk (↾Nat.succ : ℕ ⟶ ℕ))).mpr ⟨hNat, hNat⟩)

end ConcreteWitnesses

end Comma

end Papers.arxiv_2104_06537
