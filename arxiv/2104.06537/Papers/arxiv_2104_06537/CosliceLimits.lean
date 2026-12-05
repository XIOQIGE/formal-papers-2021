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

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.WithTerminal.Cone

/-!
# Arrow Category Generalities, Coslice Limits, and Cone-Extended Colimits

This module formalizes the first half of Section 1 (*Generalities about coslices and comma
categories*, lines 298–404) of Axel Osmond, *On coslices and commas of locally finitely presentable
categories* (`arXiv:2104.06537v1`), under standard Lean axioms on canonical Mathlib categorical
carriers (`CategoryTheory.Under`, `CategoryTheory.Arrow`, and `CategoryTheory.WithInitial`).

## Mathematical overview

1. **Arrow category generalities**: For any category `A`, the arrow category `Arrow A` carries
   domain and codomain projections `Arrow.leftFunc` and `Arrow.rightFunc` together with a common
   identity-arrow section `Arrow.idFunc A : A ⥤ Arrow A` fitting into the adjoint triple
   `Arrow.rightFunc ⊣ Arrow.idFunc A ⊣ Arrow.leftFunc`. Pointwise limits and colimits in `Arrow A`
   are computed on domains and codomains, and `Arrow.leftFunc`, `Arrow.rightFunc`, and
   `Arrow.idFunc A` preserve limits and colimits.
2. **Coslice limits and cone-extended colimits**: For `A : C`, the codomain projection
   `Under.forget A : Under A ⥤ C` creates and preserves limits, whereas colimits of a diagram
   `F : I ⥤ Under A` are computed in `C` as colimits of the cone-extended diagram
   `Under.extendDiagram F : WithInitial I ⥤ C` sending `WithInitial.star` to `A`. Binary coproducts
   in `Under A` are computed in `C` as the coequalizer of `f₁.hom ≫ coprod.inl` and
   `f₂.hom ≫ coprod.inr`, and a concrete witness in `Under (PUnit : Type 0)` demonstrates that
   `Under.forget` fails to preserve binary coproducts.

## Main declarations

- **Arrow category section, adjoint triple, and limit/colimit preservation**:
  `Papers.arxiv_2104_06537.Arrow.idFunc`, `Papers.arxiv_2104_06537.Arrow.rightFuncIdFuncAdj`,
  `Papers.arxiv_2104_06537.Arrow.idFuncLeftFuncAdj`,
  `Papers.arxiv_2104_06537.Arrow.limitIsoMkLimMap`,
  `Papers.arxiv_2104_06537.Arrow.colimitIsoMkColimMap`.
- **Coslice limits, cone-extended colimits, and binary coproduct counterexample**:
  `Papers.arxiv_2104_06537.Under.limitCone`, `Papers.arxiv_2104_06537.Under.isLimitLimitCone`,
  `Papers.arxiv_2104_06537.Under.limitRightIso`, `Papers.arxiv_2104_06537.Under.extendDiagram`,
  `Papers.arxiv_2104_06537.Under.extendDiagramCocone`,
  `Papers.arxiv_2104_06537.Under.isColimitExtendDiagramCocone`,
  `Papers.arxiv_2104_06537.Under.colimitRightIsoExtendDiagram`,
  `Papers.arxiv_2104_06537.Under.forgetColimitComparison`,
  `Papers.arxiv_2104_06537.Under.coprodRightIsoCoequalizer`,
  `Papers.arxiv_2104_06537.Under.not_isIso_coprodComparison_punitBoolTrue`,
  `Papers.arxiv_2104_06537.Under.not_isIso_sumToCoprodRightPunitBoolTrue`,
  `Papers.arxiv_2104_06537.Under.not_preservesBinaryCoproducts_forget_punit`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 1 (`CosliceLFP.tex`, lines 298–404):
  - Definition 1.1 & coslice limits (lines 302–316, 369–378): `Under.limitCone`,
    `Under.isLimitLimitCone`, `Under.limitRightIso`, `Under.preservesLimitsOfSize_forget`.
  - Definition 1.2 & arrow category generalities (lines 320–367): `Arrow.idFunc`,
    `Arrow.idFunc_comp_leftFunc`, `Arrow.idFunc_comp_rightFunc`, `Arrow.rightFuncIdFuncAdj`,
    `Arrow.idFuncLeftFuncAdj`, `Arrow.preservesLimitsOfSize_idFunc`,
    `Arrow.preservesColimitsOfSize_idFunc`, `Arrow.preservesLimitsOfSize_leftFunc`,
    `Arrow.preservesColimitsOfSize_rightFunc`, `Arrow.preservesLimitsOfShape_rightFunc`,
    `Arrow.preservesLimitsOfSize_rightFunc`, `Arrow.preservesColimitsOfSize_leftFunc`,
    `Arrow.limitIsoMkLimMap`, `Arrow.colimitIsoMkColimMap`.
  - Cone-extended colimits in coslices & Remark on binary coproducts (lines 380–404):
    `Under.extendDiagram`, `Under.incl_comp_extendDiagram`, `Under.extendDiagramCocone`,
    `Under.isColimitExtendDiagramCocone`, `Under.colimitRightIsoExtendDiagram`,
    `Under.colimit_ι_extendDiagram_star_eq`, `Under.forgetColimitComparison`,
    `Under.coprodRightIsoCoequalizer`, `Under.not_isIso_coprodComparison_punitBoolTrue`,
    `Under.not_isIso_sumToCoprodRightPunitBoolTrue`,
    `Under.not_preservesBinaryCoproducts_forget_punit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Arrow category generalities, common section, and adjoint triple -/

namespace Arrow

section SectionAndAdjunctions

universe v u

variable (A : Type u) [Category.{v} A]

/-- The common section functor `A ⥤ Arrow A` sending each object `X` to its identity morphism
`𝟙 X : X ⟶ X` and each morphism `f : X ⟶ Y` to the commutative square `(f, f)`. -/
@[simps]
def idFunc : A ⥤ CategoryTheory.Arrow A where
  obj X := CategoryTheory.Arrow.mk (𝟙 X)
  map f := CategoryTheory.Arrow.homMk f f

/-- Definitional expansion of `Arrow.idFunc`. -/
theorem idFunc_def :
    Arrow.idFunc A =
      { obj := fun X ↦ CategoryTheory.Arrow.mk (𝟙 X)
        map := fun f ↦ CategoryTheory.Arrow.homMk f f } :=
  rfl

/-- `Arrow.idFunc A` is faithful since `Arrow.leftFunc` retracts its action on morphisms. -/
instance instFaithfulIdFunc : (Arrow.idFunc A).Faithful where
  map_injective h := congrArg CommaMorphism.left h

/-- `Arrow.idFunc A` is full since any commutative square between identity morphisms has equal
domain and codomain components. -/
instance instFullIdFunc : (Arrow.idFunc A).Full where
  map_surjective sq :=
    ⟨sq.left, CategoryTheory.Arrow.hom_ext _ _ rfl
      ((Category.comp_id sq.left).symm.trans (sq.w.trans (Category.id_comp sq.right)))⟩

/-- `Arrow.idFunc A` is a strict section of the domain projection `Arrow.leftFunc`. -/
@[simp, grind =] theorem idFunc_comp_leftFunc :
    Arrow.idFunc A ⋙ CategoryTheory.Arrow.leftFunc = 𝟭 A := rfl

/-- `Arrow.idFunc A` is a strict section of the codomain projection `Arrow.rightFunc`. -/
@[simp, grind =] theorem idFunc_comp_rightFunc :
    Arrow.idFunc A ⋙ CategoryTheory.Arrow.rightFunc = 𝟭 A := rfl

/-- The canonical natural isomorphism `Arrow.idFunc A ⋙ Arrow.leftFunc ≅ 𝟭 A`. -/
@[simps!] def idFuncCompLeftFuncIso :
    Arrow.idFunc A ⋙ CategoryTheory.Arrow.leftFunc ≅ 𝟭 A := Iso.refl (𝟭 A)

/-- The canonical natural isomorphism `Arrow.idFunc A ⋙ Arrow.rightFunc ≅ 𝟭 A`. -/
@[simps!] def idFuncCompRightFuncIso :
    Arrow.idFunc A ⋙ CategoryTheory.Arrow.rightFunc ≅ 𝟭 A := Iso.refl (𝟭 A)

/-- The codomain functor `Arrow.rightFunc : Arrow A ⥤ A` is left adjoint to the identity-arrow
section functor `Arrow.idFunc A : A ⥤ Arrow A`. -/
def rightFuncIdFuncAdj :
    (CategoryTheory.Arrow.rightFunc : CategoryTheory.Arrow A ⥤ A) ⊣ Arrow.idFunc A
    where
  unit :=
    { app f := CategoryTheory.Arrow.homMk f.hom (𝟙 f.right)
      naturality _ _ sq :=
        CategoryTheory.Arrow.hom_ext _ _ sq.w
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
  counit := { app Y := 𝟙 Y }
  left_triangle_components _ := Category.id_comp _
  right_triangle_components _ :=
    CategoryTheory.Arrow.hom_ext _ _ (Category.id_comp _) (Category.id_comp _)

/-- Definitional formula for `Arrow.rightFuncIdFuncAdj`. -/
theorem rightFuncIdFuncAdj_def :
    (Arrow.rightFuncIdFuncAdj A).unit =
        { app := fun f ↦ CategoryTheory.Arrow.homMk f.hom (𝟙 f.right)
          naturality := fun _ _ sq ↦
            CategoryTheory.Arrow.hom_ext _ _ sq.w
              ((Category.comp_id _).trans (Category.id_comp _).symm) } ∧
      (Arrow.rightFuncIdFuncAdj A).counit = { app := fun Y ↦ 𝟙 Y } :=
  ⟨rfl, rfl⟩

variable {A}

@[simp, grind =] theorem rightFuncIdFuncAdj_unit_app_left (f : CategoryTheory.Arrow A) :
    ((Arrow.rightFuncIdFuncAdj A).unit.app f).left = f.hom := rfl

@[simp, grind =] theorem rightFuncIdFuncAdj_unit_app_right (f : CategoryTheory.Arrow A) :
    ((Arrow.rightFuncIdFuncAdj A).unit.app f).right = 𝟙 f.right := rfl

@[simp, grind =] theorem rightFuncIdFuncAdj_counit_app (Y : A) :
    (Arrow.rightFuncIdFuncAdj A).counit.app Y = 𝟙 Y := rfl

/-- Left component of `(Arrow.rightFuncIdFuncAdj A).homEquiv`. -/
@[grind =] theorem rightFuncIdFuncAdj_homEquiv_apply_left (f : CategoryTheory.Arrow A)
    (Y : A) (g : f.right ⟶ Y) :
    ((Arrow.rightFuncIdFuncAdj A).homEquiv f Y g).left = f.hom ≫ g := rfl

/-- Right component of `(Arrow.rightFuncIdFuncAdj A).homEquiv`. -/
@[grind =] theorem rightFuncIdFuncAdj_homEquiv_apply_right (f : CategoryTheory.Arrow A)
    (Y : A) (g : f.right ⟶ Y) :
    ((Arrow.rightFuncIdFuncAdj A).homEquiv f Y g).right = g := by
  rw [Adjunction.homEquiv_unit]; exact Category.id_comp g

/-- Inverse of `(Arrow.rightFuncIdFuncAdj A).homEquiv`. -/
@[grind =] theorem rightFuncIdFuncAdj_homEquiv_symm_apply (f : CategoryTheory.Arrow A)
    (Y : A) (h : f ⟶ (Arrow.idFunc A).obj Y) :
    ((Arrow.rightFuncIdFuncAdj A).homEquiv f Y).symm h = h.right := by
  rw [Adjunction.homEquiv_counit]; exact Category.comp_id h.right

variable (A)

/-- The identity-arrow section functor `Arrow.idFunc A : A ⥤ Arrow A` is left adjoint to the
domain functor `Arrow.leftFunc : Arrow A ⥤ A`. -/
def idFuncLeftFuncAdj :
    Arrow.idFunc A ⊣ (CategoryTheory.Arrow.leftFunc : CategoryTheory.Arrow A ⥤ A)
    where
  unit := { app X := 𝟙 X }
  counit :=
    { app f := CategoryTheory.Arrow.homMk (𝟙 f.left) f.hom
      naturality _ _ sq :=
        CategoryTheory.Arrow.hom_ext _ _
          ((Category.comp_id _).trans (Category.id_comp _).symm) sq.w }
  left_triangle_components _ :=
    CategoryTheory.Arrow.hom_ext _ _ (Category.id_comp _) (Category.id_comp _)
  right_triangle_components _ := Category.id_comp _

/-- Definitional formula for `Arrow.idFuncLeftFuncAdj`. -/
theorem idFuncLeftFuncAdj_def :
    (Arrow.idFuncLeftFuncAdj A).unit = { app := fun X ↦ 𝟙 X } ∧
      (Arrow.idFuncLeftFuncAdj A).counit =
        { app := fun f ↦ CategoryTheory.Arrow.homMk (𝟙 f.left) f.hom
          naturality := fun _ _ sq ↦
            CategoryTheory.Arrow.hom_ext _ _
              ((Category.comp_id _).trans (Category.id_comp _).symm) sq.w } :=
  ⟨rfl, rfl⟩

variable {A}

@[simp, grind =] theorem idFuncLeftFuncAdj_unit_app (X : A) :
    (Arrow.idFuncLeftFuncAdj A).unit.app X = 𝟙 X := rfl

@[simp, grind =] theorem idFuncLeftFuncAdj_counit_app_left (f : CategoryTheory.Arrow A) :
    ((Arrow.idFuncLeftFuncAdj A).counit.app f).left = 𝟙 f.left := rfl

@[simp, grind =] theorem idFuncLeftFuncAdj_counit_app_right (f : CategoryTheory.Arrow A) :
    ((Arrow.idFuncLeftFuncAdj A).counit.app f).right = f.hom := rfl

/-- Forward direction of `(Arrow.idFuncLeftFuncAdj A).homEquiv`. -/
@[grind =] theorem idFuncLeftFuncAdj_homEquiv_apply (X : A) (f : CategoryTheory.Arrow A)
    (h : (Arrow.idFunc A).obj X ⟶ f) :
    (Arrow.idFuncLeftFuncAdj A).homEquiv X f h = h.left := by
  rw [Adjunction.homEquiv_unit]; exact Category.id_comp h.left

/-- Left component of the inverse of `(Arrow.idFuncLeftFuncAdj A).homEquiv`. -/
@[grind =] theorem idFuncLeftFuncAdj_homEquiv_symm_apply_left (X : A)
    (f : CategoryTheory.Arrow A) (g : X ⟶ f.left) :
    (((Arrow.idFuncLeftFuncAdj A).homEquiv X f).symm g).left = g := by
  rw [Adjunction.homEquiv_counit]; exact Category.comp_id g

/-- Right component of the inverse of `(Arrow.idFuncLeftFuncAdj A).homEquiv`. -/
@[grind =] theorem idFuncLeftFuncAdj_homEquiv_symm_apply_right (X : A)
    (f : CategoryTheory.Arrow A) (g : X ⟶ f.left) :
    (((Arrow.idFuncLeftFuncAdj A).homEquiv X f).symm g).right = g ≫ f.hom := rfl

end SectionAndAdjunctions

section PreservationAndPointwise

universe w' w v u

variable {A : Type u} [Category.{v} A]

variable (A) in
/-- As a right adjoint to `Arrow.rightFunc`, `Arrow.idFunc A` preserves all limits of any size. -/
noncomputable instance preservesLimitsOfSize_idFunc :
    PreservesLimitsOfSize.{w', w} (Arrow.idFunc A) :=
  (Arrow.rightFuncIdFuncAdj A).rightAdjoint_preservesLimits

variable (A) in
/-- As a left adjoint to `Arrow.leftFunc`, `Arrow.idFunc A` preserves all colimits of any size. -/
noncomputable instance preservesColimitsOfSize_idFunc :
    PreservesColimitsOfSize.{w', w} (Arrow.idFunc A) :=
  (Arrow.idFuncLeftFuncAdj A).leftAdjoint_preservesColimits

/-- As a right adjoint to `Arrow.idFunc A`, the domain functor `Arrow.leftFunc : Arrow A ⥤ A`
preserves all limits of any size without completeness assumptions on `A`. -/
noncomputable scoped instance preservesLimitsOfSize_leftFunc :
    PreservesLimitsOfSize.{w', w}
      (CategoryTheory.Arrow.leftFunc : CategoryTheory.Arrow A ⥤ A) :=
  (Arrow.idFuncLeftFuncAdj A).rightAdjoint_preservesLimits

/-- As a left adjoint to `Arrow.idFunc A`, the codomain functor `Arrow.rightFunc : Arrow A ⥤ A`
preserves all colimits of any size without cocompleteness assumptions on `A`. -/
noncomputable scoped instance preservesColimitsOfSize_rightFunc :
    PreservesColimitsOfSize.{w', w}
      (CategoryTheory.Arrow.rightFunc : CategoryTheory.Arrow A ⥤ A) :=
  (Arrow.rightFuncIdFuncAdj A).leftAdjoint_preservesColimits

/-- `Arrow A` inherits all limits of size `(w', w)` existing in `A`. -/
scoped instance hasLimitsOfSize [HasLimitsOfSize.{w', w} A] :
    HasLimitsOfSize.{w', w} (CategoryTheory.Arrow A) where

/-- `Arrow A` inherits all colimits of size `(w', w)` existing in `A`. -/
scoped instance hasColimitsOfSize [HasColimitsOfSize.{w', w} A] :
    HasColimitsOfSize.{w', w} (CategoryTheory.Arrow A) where

/-- When `A` has limits of shape `I`, the codomain functor `Arrow.rightFunc : Arrow A ⥤ A`
preserves limits of shape `I`. -/
noncomputable scoped instance preservesLimitsOfShape_rightFunc {I : Type w} [Category.{w'} I]
    [HasLimitsOfShape I A] :
    PreservesLimitsOfShape I
      (CategoryTheory.Arrow.rightFunc : CategoryTheory.Arrow A ⥤ A) where
  preservesLimit {F} :=
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit (L := 𝟭 A) (R := 𝟭 A) F
        (limit.isLimit (F ⋙ CategoryTheory.Arrow.leftFunc))
        (limit.isLimit (F ⋙ CategoryTheory.Arrow.rightFunc)))
      (limit.isLimit (F ⋙ CategoryTheory.Arrow.rightFunc))

/-- When `A` has limits of size `(w', w)`, the codomain functor `Arrow.rightFunc : Arrow A ⥤ A`
preserves limits of size `(w', w)`. -/
noncomputable scoped instance preservesLimitsOfSize_rightFunc [HasLimitsOfSize.{w', w} A] :
    PreservesLimitsOfSize.{w', w}
      (CategoryTheory.Arrow.rightFunc : CategoryTheory.Arrow A ⥤ A) where

/-- When `A` has colimits of size `(w', w)`, the domain functor `Arrow.leftFunc : Arrow A ⥤ A`
preserves colimits of size `(w', w)`. -/
noncomputable scoped instance preservesColimitsOfSize_leftFunc [HasColimitsOfSize.{w', w} A] :
    PreservesColimitsOfSize.{w', w}
      (CategoryTheory.Arrow.leftFunc : CategoryTheory.Arrow A ⥤ A) where

/-- Pointwise limit formula in `Arrow A`: for any diagram `F : I ⥤ Arrow A` in a category `A` with
limits of shape `I`, `limit F` is canonically isomorphic to the induced morphism between the
pointwise limits of domains and codomains. -/
@[simps!]
noncomputable def limitIsoMkLimMap {I : Type w} [Category.{w'} I] [HasLimitsOfShape I A]
    (F : I ⥤ CategoryTheory.Arrow A) :
    limit F ≅ CategoryTheory.Arrow.mk
      (limMap (Functor.whiskerLeft F CategoryTheory.Arrow.leftToRight)) :=
  CategoryTheory.Arrow.isoMk
    (preservesLimitIso CategoryTheory.Arrow.leftFunc F)
    (preservesLimitIso CategoryTheory.Arrow.rightFunc F) <| by
      apply limit.hom_ext
      intro i
      dsimp
      rw [Category.assoc, limMap_π, Functor.whiskerLeft_app,
        CategoryTheory.Arrow.leftToRight_app, preservesLimitIso_hom_π_assoc,
        Category.assoc, preservesLimitIso_hom_π]
      exact CategoryTheory.Arrow.w (limit.π F i)

/-- Pointwise colimit formula in `Arrow A`: for any diagram `F : I ⥤ Arrow A` in a category `A`
with colimits of shape `I`, `colimit F` is canonically isomorphic to the induced morphism between
the pointwise colimits of domains and codomains. -/
@[simps!]
noncomputable def colimitIsoMkColimMap {I : Type w} [Category.{w'} I] [HasColimitsOfShape I A]
    (F : I ⥤ CategoryTheory.Arrow A) :
    colimit F ≅ CategoryTheory.Arrow.mk
      (colimMap (Functor.whiskerLeft F CategoryTheory.Arrow.leftToRight)) :=
  CategoryTheory.Arrow.isoMk
    (preservesColimitIso CategoryTheory.Arrow.leftFunc F)
    (preservesColimitIso CategoryTheory.Arrow.rightFunc F) <| by
      apply (isColimitOfPreserves CategoryTheory.Arrow.leftFunc
        (colimit.isColimit F)).hom_ext
      intro i
      change CategoryTheory.Arrow.leftFunc.map (colimit.ι F i) ≫
          (preservesColimitIso CategoryTheory.Arrow.leftFunc F).hom ≫
            colimMap (Functor.whiskerLeft F CategoryTheory.Arrow.leftToRight) =
        (colimit.ι F i).left ≫ (colimit F).hom ≫
          (preservesColimitIso CategoryTheory.Arrow.rightFunc F).hom
      rw [ι_preservesColimitIso_hom_assoc, ι_colimMap, Functor.whiskerLeft_app,
        CategoryTheory.Arrow.leftToRight_app,
        CategoryTheory.Arrow.w_assoc (colimit.ι F i)]
      exact congrArg ((F.obj i).hom ≫ ·)
        (ι_preservesColimitIso_hom CategoryTheory.Arrow.rightFunc F i).symm

end PreservationAndPointwise

end Arrow

/-! ### 2. Coslice limits, cone-extended colimits, and binary coproduct counterexample -/

namespace Under

section Limits

universe w' w v u

variable {I : Type w} [Category.{w'} I] {C : Type u} [Category.{v} C]

/-- Explicit limit cone for a diagram `F : I ⥤ Under A` whose underlying diagram in `C` has a
limit, with vertex induced by the universal property of `limit (F ⋙ Under.forget A)` applied to the
cone of structure arrows `(F.obj i).hom : A ⟶ (F.obj i).right`. -/
@[simps]
noncomputable def limitCone {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasLimit (F ⋙ CategoryTheory.Under.forget A)] : Cone F where
  pt := CategoryTheory.Under.mk (limit.lift (F ⋙ CategoryTheory.Under.forget A)
    { pt := A, π := { app := fun i ↦ (F.obj i).hom, naturality := fun _ _ _ ↦ by simp } })
  π :=
    { app i := CategoryTheory.Under.homMk
        (limit.π (F ⋙ CategoryTheory.Under.forget A) i) (limit.lift_π _ _)
      naturality _ _ d := CategoryTheory.Under.UnderMorphism.ext (by
        dsimp
        exact (Category.id_comp _).trans
          (limit.w (F ⋙ CategoryTheory.Under.forget A) d).symm) }

/-- Definitional formula for `Under.limitCone`. -/
theorem limitCone_def {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasLimit (F ⋙ CategoryTheory.Under.forget A)] :
    (Under.limitCone F).pt =
      CategoryTheory.Under.mk (limit.lift (F ⋙ CategoryTheory.Under.forget A)
        { pt := A, π := { app := fun i ↦ (F.obj i).hom, naturality := fun _ _ _ ↦ by simp } }) :=
  rfl

/-- `Under.limitCone F` is a limit cone in `Under A`, reflected by `Under.forget A` from the limit
cone of `F ⋙ Under.forget A` in `C`. -/
noncomputable def isLimitLimitCone {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasLimit (F ⋙ CategoryTheory.Under.forget A)] :
    IsLimit (Under.limitCone F) :=
  isLimitOfReflects (CategoryTheory.Under.forget A)
    (limit.isLimit (F ⋙ CategoryTheory.Under.forget A))

/-- For any diagram `F : I ⥤ Under A` whose underlying diagram in `C` has a limit, the codomain of
`limit F` is canonically isomorphic to `limit (F ⋙ Under.forget A)`. -/
@[simps!]
noncomputable def limitRightIso {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasLimit (F ⋙ CategoryTheory.Under.forget A)] :
    (limit F).right ≅ limit (F ⋙ CategoryTheory.Under.forget A) :=
  preservesLimitIso (CategoryTheory.Under.forget A) F

/-- When `C` has limits of size `(w', w)`, the codomain functor `Under.forget A : Under A ⥤ C`
preserves limits of size `(w', w)`. -/
noncomputable scoped instance preservesLimitsOfSize_forget [HasLimitsOfSize.{w', w} C] (A : C) :
    PreservesLimitsOfSize.{w', w} (CategoryTheory.Under.forget A) :=
  inferInstance

end Limits

section ConeExtendedColimits

universe w' w v u

variable {I : Type w} [Category.{w'} I] {C : Type u} [Category.{v} C]

/-- The canonical cone-extended diagram `WithInitial I ⥤ C` associated to `F : I ⥤ Under A`,
sending the adjoined initial vertex `WithInitial.star` to `A`, each `WithInitial.of i` to
`(F.obj i).right`, and each cone arrow `WithInitial.star ⟶ WithInitial.of i` to `(F.obj i).hom`. -/
def extendDiagram {A : C} (F : I ⥤ CategoryTheory.Under A) : WithInitial I ⥤ C :=
  WithInitial.liftFromUnder.obj F

/-- Definitional expansion of `Under.extendDiagram` via `WithInitial.liftFromUnder`. -/
theorem extendDiagram_def {A : C} (F : I ⥤ CategoryTheory.Under A) :
    Under.extendDiagram F = WithInitial.liftFromUnder.obj F := rfl

@[simp, grind =] theorem extendDiagram_obj_star {A : C} (F : I ⥤ CategoryTheory.Under A) :
    (Under.extendDiagram F).obj .star = A := rfl

@[simp, grind =] theorem extendDiagram_obj_of {A : C} (F : I ⥤ CategoryTheory.Under A)
    (i : I) : (Under.extendDiagram F).obj (.of i) = (F.obj i).right := rfl

@[simp, grind =] theorem extendDiagram_obj_incl {A : C} (F : I ⥤ CategoryTheory.Under A)
    (i : I) : (Under.extendDiagram F).obj (WithInitial.incl.obj i) = (F.obj i).right := rfl

@[simp, grind =] theorem extendDiagram_map_star_to_of {A : C}
    (F : I ⥤ CategoryTheory.Under A) {i : I}
    (u : (WithInitial.star : WithInitial I) ⟶ .of i) :
    (Under.extendDiagram F).map u = (F.obj i).hom := rfl

@[simp, grind =] theorem extendDiagram_map_homTo {A : C} (F : I ⥤ CategoryTheory.Under A)
    (i : I) : (Under.extendDiagram F).map (WithInitial.homTo i) = (F.obj i).hom := rfl

@[simp, grind =] theorem extendDiagram_map_incl {A : C} (F : I ⥤ CategoryTheory.Under A)
    {i j : I} (d : i ⟶ j) :
    (Under.extendDiagram F).map (WithInitial.incl.map d) = (F.map d).right := rfl

/-- Restricting `Under.extendDiagram F` along `WithInitial.incl : I ⥤ WithInitial I` recovers
`F ⋙ Under.forget A` strictly. -/
@[simp, grind =]
theorem incl_comp_extendDiagram {A : C} (F : I ⥤ CategoryTheory.Under A) :
    WithInitial.incl ⋙ Under.extendDiagram F = F ⋙ CategoryTheory.Under.forget A := rfl

/-- Canonical natural isomorphism
`WithInitial.incl ⋙ Under.extendDiagram F ≅ F ⋙ Under.forget A`. -/
@[simps!]
def inclCompExtendDiagramIso {A : C} (F : I ⥤ CategoryTheory.Under A) :
    WithInitial.incl ⋙ Under.extendDiagram F ≅ F ⋙ CategoryTheory.Under.forget A :=
  Iso.refl (F ⋙ CategoryTheory.Under.forget A)

/-- Existence of a colimit for `F ⋙ Under.forget A` transfers to
`WithInitial.incl ⋙ Under.extendDiagram F`. -/
instance hasColimit_incl_comp_extendDiagram {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (F ⋙ CategoryTheory.Under.forget A)] :
    HasColimit (WithInitial.incl ⋙ Under.extendDiagram F) :=
  hasColimit_of_iso (Under.inclCompExtendDiagramIso F)

/-- The canonical cocone on `F : I ⥤ Under A` built from a colimit of `Under.extendDiagram F`,
whose vertex is the colimit coprojection `A ⟶ colimit (Under.extendDiagram F)` at
`WithInitial.star`. -/
@[simps]
noncomputable def extendDiagramCocone {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (Under.extendDiagram F)] : Cocone F where
  pt := CategoryTheory.Under.mk (colimit.ι (Under.extendDiagram F) .star)
  ι :=
    { app i := CategoryTheory.Under.homMk (colimit.ι (Under.extendDiagram F) (.of i))
        (colimit.w (Under.extendDiagram F) (WithInitial.homTo i))
      naturality _ _ d := CategoryTheory.Under.UnderMorphism.ext (by
        dsimp
        exact (colimit.w (Under.extendDiagram F) (WithInitial.incl.map d)).trans
          (Category.comp_id _).symm) }

/-- Definitional formula for `Under.extendDiagramCocone`. -/
theorem extendDiagramCocone_def {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (Under.extendDiagram F)] :
    (Under.extendDiagramCocone F).pt =
      CategoryTheory.Under.mk (colimit.ι (Under.extendDiagram F) .star) := rfl

/-- `Under.extendDiagramCocone F` is a colimit cocone of `F` in `Under A`. -/
noncomputable def isColimitExtendDiagramCocone {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (Under.extendDiagram F)] : IsColimit (Under.extendDiagramCocone F) :=
  WithInitial.isColimitEquiv <|
    IsColimit.ofIsoColimit (colimit.isColimit (Under.extendDiagram F))
      (WithInitial.coconeEquiv.counitIso.app (colimit.cocone (Under.extendDiagram F))).symm

/-- Whenever `Under.extendDiagram F` has a colimit in `C`, `F` has a colimit in `Under A`. -/
scoped instance (priority := 100) hasColimit_of_hasColimit_extendDiagram {A : C}
    (F : I ⥤ CategoryTheory.Under A) [HasColimit (Under.extendDiagram F)] :
    HasColimit F :=
  ⟨⟨Under.extendDiagramCocone F, Under.isColimitExtendDiagramCocone F⟩⟩

/-- Canonical isomorphism in `Under A` between `colimit F` and the structure morphism
`colimit.ι (Under.extendDiagram F) .star : A ⟶ colimit (Under.extendDiagram F)`. -/
@[simps!]
noncomputable def colimitIsoExtendDiagramPt {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (Under.extendDiagram F)] :
    colimit F ≅ CategoryTheory.Under.mk (colimit.ι (Under.extendDiagram F) .star) :=
  colimit.isoColimitCocone ⟨Under.extendDiagramCocone F, Under.isColimitExtendDiagramCocone F⟩

/-- The codomain `(colimit F).right` in `Under A` is canonically isomorphic to the colimit of the
cone-extended diagram `Under.extendDiagram F` in `C`. -/
@[simps!]
noncomputable def colimitRightIsoExtendDiagram {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (Under.extendDiagram F)] :
    (colimit F).right ≅ colimit (Under.extendDiagram F) :=
  (CategoryTheory.Under.forget A).mapIso (Under.colimitIsoExtendDiagramPt F)

/-- For every `i : I`, the colimit leg from `WithInitial.star` equals `(F.obj i).hom` followed by
the colimit leg from `WithInitial.of i`. -/
theorem colimit_ι_extendDiagram_star_eq {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (Under.extendDiagram F)] (i : I) :
    colimit.ι (Under.extendDiagram F) .star =
      (F.obj i).hom ≫ colimit.ι (Under.extendDiagram F) (.of i) :=
  (colimit.w (Under.extendDiagram F) (WithInitial.homTo i)).symm

/-- Canonical comparison morphism
`colimit (F ⋙ Under.forget A) ⟶ (Under.forget A).obj (colimit F)` measuring the failure of
`Under.forget A` to preserve arbitrary colimits. -/
noncomputable def forgetColimitComparison {A : C} (F : I ⥤ CategoryTheory.Under A)
    [HasColimit F] [HasColimit (F ⋙ CategoryTheory.Under.forget A)] :
    colimit (F ⋙ CategoryTheory.Under.forget A) ⟶
      (CategoryTheory.Under.forget A).obj (colimit F) :=
  colimit.post F (CategoryTheory.Under.forget A)

/-- Definitional expansion of `Under.forgetColimitComparison` as
`colimit.post F (Under.forget A)`. -/
theorem forgetColimitComparison_def {A : C} (F : I ⥤ CategoryTheory.Under A) [HasColimit F]
    [HasColimit (F ⋙ CategoryTheory.Under.forget A)] :
    Under.forgetColimitComparison F = colimit.post F (CategoryTheory.Under.forget A) := rfl

@[reassoc (attr := simp)]
theorem ι_forgetColimitComparison {A : C} (F : I ⥤ CategoryTheory.Under A) [HasColimit F]
    [HasColimit (F ⋙ CategoryTheory.Under.forget A)] (i : I) :
    colimit.ι (F ⋙ CategoryTheory.Under.forget A) i ≫ Under.forgetColimitComparison F =
      (colimit.ι F i).right :=
  colimit.ι_post F (CategoryTheory.Under.forget A) i

/-- Under the identification `(colimit F).right ≅ colimit (Under.extendDiagram F)`, the comparison
morphism `Under.forgetColimitComparison F` corresponds to the precomposition map along
`WithInitial.incl : I ⥤ WithInitial I`. -/
theorem forgetColimitComparison_comp_colimitRightIsoExtendDiagram_hom {A : C}
    (F : I ⥤ CategoryTheory.Under A)
    [HasColimit (F ⋙ CategoryTheory.Under.forget A)] [HasColimit (Under.extendDiagram F)] :
    Under.forgetColimitComparison F ≫ (Under.colimitRightIsoExtendDiagram F).hom =
      (HasColimit.isoOfNatIso (Under.inclCompExtendDiagramIso F)).inv ≫
        colimit.pre (Under.extendDiagram F) WithInitial.incl := by
  apply colimit.hom_ext; intro i
  have hR : colimit.ι (F ⋙ CategoryTheory.Under.forget A) i ≫
      (HasColimit.isoOfNatIso (Under.inclCompExtendDiagramIso F)).inv ≫
        colimit.pre (Under.extendDiagram F) WithInitial.incl =
      colimit.ι (Under.extendDiagram F) (.of i) := by
    rw [HasColimit.ι_isoOfNatIso_inv_assoc, colimit.ι_pre]; exact Category.id_comp _
  let cc : ColimitCocone F := ⟨Under.extendDiagramCocone F, Under.isColimitExtendDiagramCocone F⟩
  have hL : colimit.ι (F ⋙ CategoryTheory.Under.forget A) i ≫
      colimit.post F (CategoryTheory.Under.forget A) ≫
        (CategoryTheory.Under.forget A).map (colimit.isoColimitCocone cc).hom =
      (CategoryTheory.Under.forget A).map (cc.cocone.ι.app i) := by
    rw [colimit.ι_post_assoc, ← Functor.map_comp, colimit.isoColimitCocone_ι_hom cc i]
  exact hL.trans hR.symm

end ConeExtendedColimits

section BinaryCoproductRemark

universe v u

variable {C : Type u} [Category.{v} C]

/-- Explicit binary cofan on `f₁, f₂ : Under A` constructed from `f₁.right ⨿ f₂.right` and the
coequalizer of `f₁.hom ≫ coprod.inl` and `f₂.hom ≫ coprod.inr` in `C`. -/
@[simps!]
noncomputable def coprodCoequalizerCofan {A : C} (f₁ f₂ : CategoryTheory.Under A)
    [HasBinaryCoproduct f₁.right f₂.right]
    [HasCoequalizer (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr)] :
    BinaryCofan f₁ f₂ :=
  BinaryCofan.mk
    (P := CategoryTheory.Under.mk ((f₁.hom ≫ coprod.inl) ≫
      coequalizer.π (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr)))
    (CategoryTheory.Under.homMk
      (coprod.inl ≫ coequalizer.π (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr))
      (by dsimp; rw [Category.assoc]))
    (CategoryTheory.Under.homMk
      (coprod.inr ≫ coequalizer.π (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr))
      (by dsimp; rw [← Category.assoc, ← coequalizer.condition]))

/-- Definitional formula for the vertex of `Under.coprodCoequalizerCofan`. -/
theorem coprodCoequalizerCofan_pt_def {A : C} (f₁ f₂ : CategoryTheory.Under A)
    [HasBinaryCoproduct f₁.right f₂.right]
    [HasCoequalizer (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr)] :
    (Under.coprodCoequalizerCofan f₁ f₂).pt =
      CategoryTheory.Under.mk ((f₁.hom ≫ coprod.inl) ≫
        coequalizer.π (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr)) := rfl

/-- `Under.coprodCoequalizerCofan f₁ f₂` is a binary coproduct cocone in `Under A`. -/
noncomputable def isColimitCoprodCoequalizerCofan {A : C} (f₁ f₂ : CategoryTheory.Under A)
    [HasBinaryCoproduct f₁.right f₂.right]
    [HasCoequalizer (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr)] :
    IsColimit (Under.coprodCoequalizerCofan f₁ f₂) :=
  BinaryCofan.isColimitMk
    (fun s ↦ CategoryTheory.Under.homMk
      (coequalizer.desc (coprod.desc s.inl.right s.inr.right) (by
        simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc,
          CategoryTheory.Under.w]))
      (by dsimp; simp))
    (fun s ↦ CategoryTheory.Under.UnderMorphism.ext (by simp))
    (fun s ↦ CategoryTheory.Under.UnderMorphism.ext (by simp))
    (fun s m hm₁ hm₂ ↦ CategoryTheory.Under.UnderMorphism.ext <| by
      apply coequalizer.hom_ext
      apply coprod.hom_ext
      · simpa [coprodCoequalizerCofan] using congrArg CommaMorphism.right hm₁
      · simpa [coprodCoequalizerCofan] using congrArg CommaMorphism.right hm₂)

/-- If `C` has binary coproducts and coequalizers, then every coslice `Under A` has binary
coproducts. -/
scoped instance (priority := 100) hasBinaryCoproducts_of_hasCoequalizers [HasBinaryCoproducts C]
    [HasCoequalizers C] (A : C) : HasBinaryCoproducts (CategoryTheory.Under A) :=
  have (f₁ f₂ : CategoryTheory.Under A) : HasBinaryCoproduct f₁ f₂ :=
    ⟨⟨Under.coprodCoequalizerCofan f₁ f₂, Under.isColimitCoprodCoequalizerCofan f₁ f₂⟩⟩
  hasBinaryCoproducts_of_hasColimit_pair (CategoryTheory.Under A)

/-- In any category `C` with binary coproducts and coequalizers, the codomain `(f₁ ⨿ f₂).right` of
a binary coproduct in `Under A` is canonically isomorphic to
`coequalizer (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr)`. -/
noncomputable def coprodRightIsoCoequalizer [HasBinaryCoproducts C] [HasCoequalizers C]
    {A : C} (f₁ f₂ : CategoryTheory.Under A) :
    (f₁ ⨿ f₂).right ≅ coequalizer (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr) :=
  (CategoryTheory.Under.forget A).mapIso
    (colimit.isoColimitCocone
      ⟨Under.coprodCoequalizerCofan f₁ f₂, Under.isColimitCoprodCoequalizerCofan f₁ f₂⟩)

/-- Definitional formula for `Under.coprodRightIsoCoequalizer`. -/
theorem coprodRightIsoCoequalizer_def [HasBinaryCoproducts C] [HasCoequalizers C]
    {A : C} (f₁ f₂ : CategoryTheory.Under A) :
    Under.coprodRightIsoCoequalizer f₁ f₂ =
      (CategoryTheory.Under.forget A).mapIso
        (colimit.isoColimitCocone
          ⟨Under.coprodCoequalizerCofan f₁ f₂, Under.isColimitCoprodCoequalizerCofan f₁ f₂⟩) :=
  rfl

/-- Under `Under.coprodRightIsoCoequalizer`, the binary coproduct comparison morphism
`coprodComparison (Under.forget A) f₁ f₂` corresponds to the coequalizer projection
`coequalizer.π (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr)`. -/
@[reassoc (attr := simp)]
theorem coprodComparison_comp_coprodRightIsoCoequalizer_hom [HasBinaryCoproducts C]
    [HasCoequalizers C] {A : C} (f₁ f₂ : CategoryTheory.Under A) :
    coprodComparison (CategoryTheory.Under.forget A) f₁ f₂ ≫
        (Under.coprodRightIsoCoequalizer f₁ f₂).hom =
      coequalizer.π (f₁.hom ≫ coprod.inl) (f₂.hom ≫ coprod.inr) := by
  let cc : ColimitCocone (pair f₁ f₂) :=
    ⟨Under.coprodCoequalizerCofan f₁ f₂, Under.isColimitCoprodCoequalizerCofan f₁ f₂⟩
  change coprodComparison (CategoryTheory.Under.forget A) f₁ f₂ ≫
      (CategoryTheory.Under.forget A).map (colimit.isoColimitCocone cc).hom = _
  apply coprod.hom_ext
  · rw [inl_coprodComparison_assoc, ← Functor.map_comp,
      colimit.isoColimitCocone_ι_hom cc ⟨.left⟩]
    rfl
  · rw [inr_coprodComparison_assoc, ← Functor.map_comp,
      colimit.isoColimitCocone_ι_hom cc ⟨.right⟩]
    rfl

/-- Concrete object `PUnit ⟶ Bool` in `Under (PUnit : Type 0)` sending `PUnit.unit` to `true`,
serving as a witness that `Under.forget` does not preserve binary coproducts. -/
def punitBoolTrue : CategoryTheory.Under (PUnit : Type 0) :=
  CategoryTheory.Under.mk (TypeCat.ofHom fun _ : PUnit ↦ true)

/-- Definitional expansion of `Under.punitBoolTrue`. -/
theorem punitBoolTrue_def :
    Under.punitBoolTrue = CategoryTheory.Under.mk (TypeCat.ofHom fun _ : PUnit ↦ true) :=
  rfl

@[simp, grind =] theorem punitBoolTrue_right : Under.punitBoolTrue.right = Bool := rfl

/-- In `Type 0`, the two composite legs from `PUnit` into the binary coproduct of the codomain of
`Under.punitBoolTrue` with itself are distinct morphisms, whereas they become equal in
`Under.punitBoolTrue ⨿ Under.punitBoolTrue`. -/
theorem punitBoolTrue_hom_comp_inl_ne_inr :
    ((Under.punitBoolTrue.hom :
        PUnit ⟶ (CategoryTheory.Under.forget (PUnit : Type 0)).obj Under.punitBoolTrue) ≫
        coprod.inl) ≠
      ((Under.punitBoolTrue.hom :
        PUnit ⟶ (CategoryTheory.Under.forget (PUnit : Type 0)).obj Under.punitBoolTrue) ≫
        coprod.inr) := by
  intro h
  let X : Type 0 := (CategoryTheory.Under.forget (PUnit : Type 0)).obj Under.punitBoolTrue
  let u : PUnit ⟶ X := Under.punitBoolTrue.hom
  change u ≫ coprod.inl = u ≫ coprod.inr at h
  have hsum := congrArg (fun k ↦ k PUnit.unit) (h =≫ (Types.binaryCoproductIso X X).hom)
  rw [Category.assoc, Types.binaryCoproductIso_inl_comp_hom,
    Category.assoc, Types.binaryCoproductIso_inr_comp_hom] at hsum
  change Sum.inl true = Sum.inr true at hsum; nomatch hsum

/-- The canonical binary coproduct comparison morphism for `Under.punitBoolTrue` with itself under
`Under.forget (PUnit : Type 0)` is not an isomorphism in `Type 0`. -/
theorem not_isIso_coprodComparison_punitBoolTrue :
    ¬ IsIso (coprodComparison (CategoryTheory.Under.forget (PUnit : Type 0))
      Under.punitBoolTrue Under.punitBoolTrue) := by
  intro hIso; apply Under.punitBoolTrue_hom_comp_inl_ne_inr
  let X : Type 0 := (CategoryTheory.Under.forget (PUnit : Type 0)).obj Under.punitBoolTrue
  let u : PUnit ⟶ X := Under.punitBoolTrue.hom
  let cmp := coprodComparison (CategoryTheory.Under.forget (PUnit : Type 0))
    Under.punitBoolTrue Under.punitBoolTrue
  rw [← cancel_mono cmp]
  have h₁ : (u ≫ (coprod.inl : X ⟶ X ⨿ X)) ≫ cmp =
      u ≫ (CategoryTheory.Under.forget (PUnit : Type 0)).map coprod.inl := by
    rw [Category.assoc, inl_coprodComparison]
  have h₂ : (u ≫ (coprod.inr : X ⟶ X ⨿ X)) ≫ cmp =
      u ≫ (CategoryTheory.Under.forget (PUnit : Type 0)).map coprod.inr := by
    rw [Category.assoc, inr_coprodComparison]
  exact h₁.trans <| ((CategoryTheory.Under.w
    (coprod.inl : Under.punitBoolTrue ⟶ _)).trans
    (CategoryTheory.Under.w (coprod.inr : Under.punitBoolTrue ⟶ _)).symm).trans h₂.symm

/-- Explicit comparison morphism `Bool ⊕ Bool ⟶ (Under.punitBoolTrue ⨿ Under.punitBoolTrue).right`
induced by the two coproduct coprojections in `Under (PUnit : Type 0)`. -/
noncomputable def sumToCoprodRightPunitBoolTrue :
    (Bool ⊕ Bool : Type 0) ⟶ (Under.punitBoolTrue ⨿ Under.punitBoolTrue).right :=
  TypeCat.ofHom <| Sum.elim
    (fun b : Bool ↦
      (coprod.inl : Under.punitBoolTrue ⟶ Under.punitBoolTrue ⨿ Under.punitBoolTrue).right b)
    (fun b : Bool ↦
      (coprod.inr : Under.punitBoolTrue ⟶ Under.punitBoolTrue ⨿ Under.punitBoolTrue).right b)

/-- Definitional expansion of `Under.sumToCoprodRightPunitBoolTrue`. -/
theorem sumToCoprodRightPunitBoolTrue_def :
    Under.sumToCoprodRightPunitBoolTrue = TypeCat.ofHom (Sum.elim
      (fun b : Bool ↦
        (coprod.inl : Under.punitBoolTrue ⟶ Under.punitBoolTrue ⨿ Under.punitBoolTrue).right b)
      (fun b : Bool ↦
        (coprod.inr : Under.punitBoolTrue ⟶ Under.punitBoolTrue ⨿ Under.punitBoolTrue).right b)) :=
  rfl

/-- Concrete `Bool ⊕ Bool` formulation: the canonical comparison map
`Bool ⊕ Bool ⟶ (Under.punitBoolTrue ⨿ Under.punitBoolTrue).right` identifies `Sum.inl true` with
`Sum.inr true` and is therefore not an isomorphism in `Type 0`. -/
theorem not_isIso_sumToCoprodRightPunitBoolTrue :
    ¬ IsIso Under.sumToCoprodRightPunitBoolTrue := by
  intro hIso
  have h₁ := congrArg (fun k : PUnit ⟶ _ ↦ k PUnit.unit)
    (CategoryTheory.Under.w
      (coprod.inl : Under.punitBoolTrue ⟶ Under.punitBoolTrue ⨿ Under.punitBoolTrue))
  have h₂ := congrArg (fun k : PUnit ⟶ _ ↦ k PUnit.unit)
    (CategoryTheory.Under.w
      (coprod.inr : Under.punitBoolTrue ⟶ Under.punitBoolTrue ⨿ Under.punitBoolTrue))
  have hinj : (Under.sumToCoprodRightPunitBoolTrue ≫ inv Under.sumToCoprodRightPunitBoolTrue)
        (Sum.inl true) =
      (Under.sumToCoprodRightPunitBoolTrue ≫ inv Under.sumToCoprodRightPunitBoolTrue)
        (Sum.inr true) := congrArg (inv Under.sumToCoprodRightPunitBoolTrue) (h₁.trans h₂.symm)
  rw [IsIso.hom_inv_id] at hinj; change Sum.inl true = Sum.inr true at hinj; nomatch hinj

/-- The codomain functor `Under.forget (PUnit : Type 0)` does not preserve binary coproducts. -/
theorem not_preservesBinaryCoproducts_forget_punit :
    ¬ PreservesColimitsOfShape (Discrete WalkingPair)
      (CategoryTheory.Under.forget (PUnit : Type 0)) := by
  intro _
  exact Under.not_isIso_coprodComparison_punitBoolTrue inferInstance

end BinaryCoproductRemark

end Under

end Papers.arxiv_2104_06537
