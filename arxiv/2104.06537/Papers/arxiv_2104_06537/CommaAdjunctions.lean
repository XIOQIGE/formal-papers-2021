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

public import Papers.arxiv_2104_06537.LFPMorphism

import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Coreflection-Fibration Factorization and Explicit Comma Adjunctions

This module formalizes the coreflection-fibration factorization and the explicit comma adjunctions
of Section 3 (lines 1513–1574 and Propositions 3.6 and 3.7, lines 1975–2197) of Axel Osmond,
*On coslices and commas of locally finitely presentable categories* (`arXiv:2104.06537v1`), under
standard Lean axioms on canonical Mathlib categorical carriers (`CategoryTheory.Comma`,
`CategoryTheory.Arrow`, `CategoryTheory.StructuredArrow`, and
`CategoryTheory.IsLocallyFinitelyPresentable`).

## Mathematical overview

1. **Comma factorization and preservation**: Any functor `G : A ⥤ B` factors strictly through the
   coreflective section `Comma.idSection G` (`Comma.idSectionFstAdj G`) and embeds into `Arrow B`
   via `Comma.toArrow G`, preserving limits and `w`-filtered colimits when `G` does.
2. **Explicit comma adjunctions (Propositions 3.6 and 3.7)**: Given `adj : F_inv ⊣ F_dir`, pushing
   out along `adj.unit` yields `Comma.unitPushout adj ⊣ Comma.toArrow F_dir`, compatible with
   `Comma.codLeftAdjoint F_dir ⊣ Comma.snd F_dir (𝟭 B)` via `Comma.initialLeftCompUnitPushoutIso`.
   Moreover, `Comma.codToIdSectionInitial adj K` is initial in
   `StructuredArrow ((Comma.codLeftAdjoint F_dir).obj K) (Comma.idSection F_dir)`, yielding
   `Comma.codLeftAdjoint F_dir ⋙ L_id ≅ F_inv` for any `L_id ⊣ Comma.idSection F_dir`.

## Main declarations

- **Comma factorization and preservation**:
  `Papers.arxiv_2104_06537.Comma.idSection`, `Papers.arxiv_2104_06537.Comma.idSectionFstAdj`,
  `Papers.arxiv_2104_06537.Comma.instCoreflectiveIdSection`,
  `Papers.arxiv_2104_06537.Comma.toArrow`.
- **Explicit comma adjunctions and initiality**:
  `Papers.arxiv_2104_06537.Arrow.initialLeft`,
  `Papers.arxiv_2104_06537.Arrow.initialLeftRightFuncAdj`,
  `Papers.arxiv_2104_06537.Comma.unitPushout`,
  `Papers.arxiv_2104_06537.Comma.unitPushoutToArrowAdj`,
  `Papers.arxiv_2104_06537.Comma.codLeftAdjoint`,
  `Papers.arxiv_2104_06537.Comma.codLeftAdjointSndAdj`,
  `Papers.arxiv_2104_06537.Comma.initialLeftCompUnitPushoutIso`,
  `Papers.arxiv_2104_06537.Comma.codLFPMorphism`,
  `Papers.arxiv_2104_06537.Comma.pi1LFPMorphism`,
  `Papers.arxiv_2104_06537.Comma.idSectionLFPMorphism`,
  `Papers.arxiv_2104_06537.Comma.commaHom₂`,
  `Papers.arxiv_2104_06537.Comma.codToIdSectionInitial`,
  `Papers.arxiv_2104_06537.Comma.isInitialCodToIdSectionInitial`,
  `Papers.arxiv_2104_06537.Comma.codLeftAdjointCompLeftAdjointIso`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 3 (`CosliceLFP.tex`, lines 1513–1574 & 1975–2197):
  - Coreflection-fibration factorization and limit/filtered-colimit preservation (lines 1513–1574):
    `Comma.idSection`, `Comma.idSection_comp_snd`, `Comma.idSection_comp_fst`,
    `Comma.idSectionFstAdj`, `Comma.instCoreflectiveIdSection`, `Comma.toArrow`,
    `Comma.preservesLimitsOfSize_fst_id`, `Comma.preservesLimitsOfSize_snd_id`,
    `Comma.preservesLimitsOfSize_idSection`, `Comma.preservesLimitsOfSize_toArrow`,
    `Comma.isFinitelyAccessible_idSection`, `Comma.isFinitelyAccessible_toArrow`.
  - Proposition 3.6 (lines 1975–2101): `Arrow.initialLeft`, `Arrow.initialLeftRightFuncAdj`,
    `Comma.unitPushout`, `Comma.unitPushoutToArrowAdj`, `Comma.codLeftAdjoint`,
    `Comma.codLeftAdjointSndAdj`, `Comma.initialLeftCompUnitPushoutIso`, `Comma.codLFPMorphism`.
  - Proposition 3.7 & `π₁` LFP morphism (lines 2105–2197): `Comma.idSectionLFPMorphism`,
    `Comma.codToIdSectionInitial`, `Comma.isInitialCodToIdSectionInitial`,
    `Comma.codLeftAdjointCompLeftAdjointIso`, `Comma.pi1LFPMorphism`, `Comma.commaHom₂`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Initial-domain left adjoint to `Arrow.rightFunc` -/

namespace Arrow

section InitialLeft

universe v₂ u₂

variable (B : Type u₂) [Category.{v₂} B] [HasInitial B]

/-- Functor `B ⥤ Arrow B` sending each object `X` to the unique morphism `initial.to X : ⊥_ B ⟶ X`
from the initial object. -/
@[simps, implicit_reducible]
noncomputable def initialLeft : B ⥤ CategoryTheory.Arrow B where
  obj X := CategoryTheory.Arrow.mk (initial.to X)
  map f := CategoryTheory.Arrow.homMk (𝟙 (⊥_ B)) f (initial.hom_ext _ _)
  map_id _ := CategoryTheory.Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := CategoryTheory.Arrow.hom_ext _ _ (Category.id_comp _).symm rfl

/-- Definitional expansion of `Arrow.initialLeft`. -/
theorem initialLeft_def :
    (Arrow.initialLeft B).obj = (fun X ↦ CategoryTheory.Arrow.mk (initial.to X)) := rfl

@[simp, grind =] theorem initialLeft_comp_rightFunc :
    Arrow.initialLeft B ⋙ CategoryTheory.Arrow.rightFunc = 𝟭 B := rfl

/-- `Arrow.initialLeft B` is left adjoint to `Arrow.rightFunc : Arrow B ⥤ B`. -/
noncomputable def initialLeftRightFuncAdj :
    Arrow.initialLeft B ⊣ (CategoryTheory.Arrow.rightFunc : CategoryTheory.Arrow B ⥤ B) where
  unit := { app X := 𝟙 X }
  counit :=
    { app f := CategoryTheory.Arrow.homMk (f := (Arrow.initialLeft B).obj f.right) (g := f)
        (initial.to f.left) (𝟙 f.right) (initial.hom_ext _ _)
      naturality _ _ sq := CategoryTheory.Arrow.hom_ext _ _ (initial.hom_ext _ _)
        ((Category.comp_id sq.right).trans (Category.id_comp sq.right).symm) }
  left_triangle_components _ :=
    CategoryTheory.Arrow.hom_ext _ _ (initial.hom_ext _ _) (Category.id_comp _)
  right_triangle_components _ := Category.id_comp _

/-- Definitional expansion of `Arrow.initialLeftRightFuncAdj` on unit and counit components. -/
theorem initialLeftRightFuncAdj_def (X : B) (f : CategoryTheory.Arrow B) :
    (Arrow.initialLeftRightFuncAdj B).unit.app X = 𝟙 X ∧
      ((Arrow.initialLeftRightFuncAdj B).counit.app f).left = initial.to f.left ∧
      ((Arrow.initialLeftRightFuncAdj B).counit.app f).right = 𝟙 f.right := ⟨rfl, rfl, rfl⟩

variable {B}

@[simp, grind =] theorem initialLeftRightFuncAdj_unit_app (X : B) :
    (Arrow.initialLeftRightFuncAdj B).unit.app X = 𝟙 X := rfl
@[simp, grind =] theorem initialLeftRightFuncAdj_counit_app_left (f : CategoryTheory.Arrow B) :
    ((Arrow.initialLeftRightFuncAdj B).counit.app f).left = initial.to f.left := rfl
@[simp, grind =] theorem initialLeftRightFuncAdj_counit_app_right (f : CategoryTheory.Arrow B) :
    ((Arrow.initialLeftRightFuncAdj B).counit.app f).right = 𝟙 f.right := rfl

end InitialLeft

end Arrow

/-! ### 2. Coreflection-fibration factorization and comma adjunctions -/

namespace Comma

section FactorizationAndPreservation

universe w w' w'' v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Coreflective identity-arrow section `1_G : A ⥤ Comma G (𝟭 B)` sending `X : A` to
`{ left := X, right := G.obj X, hom := 𝟙 (G.obj X) }` and `u : X ⟶ Y` to `(u, G.map u)`. -/
@[simps, implicit_reducible]
def idSection (G : A ⥤ B) : A ⥤ CategoryTheory.Comma G (𝟭 B) where
  obj X := { left := X, right := G.obj X, hom := 𝟙 (G.obj X) }
  map u :=
    { left := u, right := G.map u, w := (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id _ := CommaMorphism.ext rfl (G.map_id _)
  map_comp _ _ := CommaMorphism.ext rfl (G.map_comp _ _)

/-- Definitional expansion of `Comma.idSection`. -/
theorem idSection_def (G : A ⥤ B) :
    (Comma.idSection G).obj =
      (fun X ↦ { left := X, right := G.obj X, hom := 𝟙 (G.obj X) }) := rfl

/-- Strict factorization `Comma.idSection G ⋙ Comma.snd G (𝟭 B) = G`. -/
@[simp, grind =] theorem idSection_comp_snd (G : A ⥤ B) :
    Comma.idSection G ⋙ CategoryTheory.Comma.snd G (𝟭 B) = G := rfl

/-- Strict retraction `Comma.idSection G ⋙ Comma.fst G (𝟭 B) = 𝟭 A`. -/
@[simp, grind =] theorem idSection_comp_fst (G : A ⥤ B) :
    Comma.idSection G ⋙ CategoryTheory.Comma.fst G (𝟭 B) = 𝟭 A := rfl

/-- `Comma.idSection G` is left adjoint to the first projection `Comma.fst G (𝟭 B)`. -/
def idSectionFstAdj (G : A ⥤ B) : Comma.idSection G ⊣ CategoryTheory.Comma.fst G (𝟭 B) where
  unit := { app X := 𝟙 X }
  counit :=
    { app x :=
        { left := 𝟙 x.left
          right := x.hom
          w := by dsimp; rw [G.map_id, Category.id_comp] }
      naturality _ _ φ :=
        CommaMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm) φ.w }
  left_triangle_components X :=
    CommaMorphism.ext (Category.id_comp _) (by dsimp; rw [G.map_id, Category.comp_id])
  right_triangle_components _ := Category.id_comp _

/-- Definitional expansion of `Comma.idSectionFstAdj` on unit and counit components. -/
theorem idSectionFstAdj_def (G : A ⥤ B) (X : A) (x : CategoryTheory.Comma G (𝟭 B)) :
    (Comma.idSectionFstAdj G).unit.app X = 𝟙 X ∧
      ((Comma.idSectionFstAdj G).counit.app x).left = 𝟙 x.left ∧
      ((Comma.idSectionFstAdj G).counit.app x).right = x.hom := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem idSectionFstAdj_unit_app (G : A ⥤ B) (X : A) :
    (Comma.idSectionFstAdj G).unit.app X = 𝟙 X := rfl
@[simp, grind =] theorem idSectionFstAdj_counit_app_left (G : A ⥤ B)
    (x : CategoryTheory.Comma G (𝟭 B)) :
    ((Comma.idSectionFstAdj G).counit.app x).left = 𝟙 x.left := rfl
@[simp, grind =] theorem idSectionFstAdj_counit_app_right (G : A ⥤ B)
    (x : CategoryTheory.Comma G (𝟭 B)) :
    ((Comma.idSectionFstAdj G).counit.app x).right = x.hom := rfl

/-- `Comma.idSection G` is faithful because `Comma.fst G (𝟭 B)` retracts its action on morphisms. -/
instance instFaithfulIdSection (G : A ⥤ B) : (Comma.idSection G).Faithful where
  map_injective h := congrArg CommaMorphism.left h

/-- `Comma.idSection G` is full because its unit for `Comma.idSectionFstAdj G` is the identity. -/
instance instFullIdSection (G : A ⥤ B) : (Comma.idSection G).Full where
  map_surjective φ :=
    ⟨φ.left, CommaMorphism.ext rfl
      ((Category.comp_id _).symm.trans (φ.w.trans (Category.id_comp _)))⟩

/-- `Comma.idSection G` exhibits `A` as a coreflective subcategory of `Comma G (𝟭 B)`. -/
instance instCoreflectiveIdSection (G : A ⥤ B) : Coreflective (Comma.idSection G) where
  R := CategoryTheory.Comma.fst G (𝟭 B)
  adj := Comma.idSectionFstAdj G

/-- Canonical functor `ι_G : Comma G (𝟭 B) ⥤ Arrow B` sending `x` to `Arrow.mk x.hom` and
`φ : x ⟶ y` to the square `(G.map φ.left, φ.right)`. -/
@[simps, implicit_reducible]
def toArrow (G : A ⥤ B) : CategoryTheory.Comma G (𝟭 B) ⥤ CategoryTheory.Arrow B where
  obj x := CategoryTheory.Arrow.mk x.hom
  map φ := CategoryTheory.Arrow.homMk (G.map φ.left) φ.right φ.w
  map_id _ := CategoryTheory.Arrow.hom_ext _ _ (G.map_id _) rfl
  map_comp _ _ := CategoryTheory.Arrow.hom_ext _ _ (G.map_comp _ _) rfl

/-- Definitional expansion of `Comma.toArrow`. -/
theorem toArrow_def (G : A ⥤ B) :
    (Comma.toArrow G).obj = (fun x ↦ CategoryTheory.Arrow.mk x.hom) := rfl

/-- Strict factorization `Comma.toArrow G ⋙ Arrow.rightFunc = Comma.snd G (𝟭 B)`. -/
@[simp, grind =] theorem toArrow_comp_rightFunc (G : A ⥤ B) :
    Comma.toArrow G ⋙ CategoryTheory.Arrow.rightFunc = CategoryTheory.Comma.snd G (𝟭 B) := rfl
/-- Strict commutation `Comma.toArrow G ⋙ Arrow.leftFunc = Comma.fst G (𝟭 B) ⋙ G`. -/
@[simp, grind =] theorem toArrow_comp_leftFunc (G : A ⥤ B) :
    Comma.toArrow G ⋙ CategoryTheory.Arrow.leftFunc = CategoryTheory.Comma.fst G (𝟭 B) ⋙ G := rfl
/-- Strict commutation `Comma.idSection G ⋙ Comma.toArrow G = G ⋙ Arrow.idFunc B`. -/
@[simp, grind =] theorem idSection_comp_toArrow (G : A ⥤ B) :
    Comma.idSection G ⋙ Comma.toArrow G = G ⋙ Arrow.idFunc B := rfl

/-- As a right adjoint to `Comma.idSection G`, `Comma.fst G (𝟭 B)` preserves limits of any size. -/
noncomputable scoped instance preservesLimitsOfSize_fst_id (G : A ⥤ B) :
    PreservesLimitsOfSize.{w', w''} (CategoryTheory.Comma.fst G (𝟭 B)) :=
  (Comma.idSectionFstAdj G).rightAdjoint_preservesLimits

/-- When `A` and `B` have limits of shape `J`, `Comma.snd G (𝟭 B)` preserves limits of shape `J`. -/
noncomputable scoped instance preservesLimitsOfShape_snd_id {J : Type w''} [Category.{w'} J]
    [HasLimitsOfShape J A] [HasLimitsOfShape J B] (G : A ⥤ B) :
    PreservesLimitsOfShape J (CategoryTheory.Comma.snd G (𝟭 B)) where
  preservesLimit {F} := preservesLimit_of_preserves_limit_cone
    (CategoryTheory.Comma.coneOfPreservesIsLimit F (limit.isLimit _) (limit.isLimit _))
    (limit.isLimit _)

/-- When `A` and `B` have limits of size `(w', w'')`, `Comma.snd G (𝟭 B)` preserves them. -/
noncomputable scoped instance preservesLimitsOfSize_snd_id [HasLimitsOfSize.{w', w''} A]
    [HasLimitsOfSize.{w', w''} B] (G : A ⥤ B) :
    PreservesLimitsOfSize.{w', w''} (CategoryTheory.Comma.snd G (𝟭 B)) where

/-- When `G` preserves limits of size `(w', w'')`, `Comma.idSection G` preserves them. -/
noncomputable instance preservesLimitsOfSize_idSection (G : A ⥤ B)
    [PreservesLimitsOfSize.{w', w''} G] :
    PreservesLimitsOfSize.{w', w''} (Comma.idSection G) where
  preservesLimitsOfShape {_ _} :=
    { preservesLimit := fun {_} ↦
        { preserves := fun {_} hc ↦
            ⟨CategoryTheory.Comma.fstSndJointlyReflectLimit hc (isLimitOfPreserves G hc)⟩ } }

/-- When `A` and `B` have limits of size `(w', w'')` and `G` preserves them, `Comma.toArrow G`
preserves limits of size `(w', w'')`. -/
noncomputable instance preservesLimitsOfSize_toArrow [HasLimitsOfSize.{w', w''} A]
    [HasLimitsOfSize.{w', w''} B] (G : A ⥤ B) [PreservesLimitsOfSize.{w', w''} G] :
    PreservesLimitsOfSize.{w', w''} (Comma.toArrow G) where
  preservesLimitsOfShape {_ _} :=
    { preservesLimit := fun {_} ↦
        { preserves := fun {_} hc ↦
            ⟨CategoryTheory.Comma.fstSndJointlyReflectLimit (L := 𝟭 B) (R := 𝟭 B)
              (isLimitOfPreserves (CategoryTheory.Comma.fst G (𝟭 B) ⋙ G) hc)
              (isLimitOfPreserves (CategoryTheory.Comma.snd G (𝟭 B)) hc)⟩ } }

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- When `G : A ⥤ B` is finitely accessible relative to `w` and `A`, `B` have `ℵ₀`-filtered
colimits, `Comma.fst G (𝟭 B)` is finitely accessible relative to `w`. -/
scoped instance isFinitelyAccessible_fst_id [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}] (G : A ⥤ B)
    [G.IsFinitelyAccessible.{w}] :
    (CategoryTheory.Comma.fst G (𝟭 B)).IsFinitelyAccessible.{w} := inferInstance

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- When `G : A ⥤ B` is finitely accessible relative to `w` and `A`, `B` have `ℵ₀`-filtered
colimits, `Comma.snd G (𝟭 B)` is finitely accessible relative to `w`. -/
scoped instance isFinitelyAccessible_snd_id [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}] (G : A ⥤ B)
    [G.IsFinitelyAccessible.{w}] :
    (CategoryTheory.Comma.snd G (𝟭 B)).IsFinitelyAccessible.{w} := inferInstance

/-- When `G : A ⥤ B` is finitely accessible relative to `w`, `Comma.idSection G` is finitely
accessible relative to `w` via `Comma.fstSndJointlyReflectColimit`. -/
instance isFinitelyAccessible_idSection (G : A ⥤ B) [G.IsFinitelyAccessible.{w}] :
    (Comma.idSection G).IsFinitelyAccessible.{w} := by
  have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {_} hc ↦ ?_⟩⟩⟩
  have : PreservesColimitsOfShape J G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible Cardinal.aleph0.{w} J
  have : PreservesColimit ((D ⋙ Comma.idSection G) ⋙ CategoryTheory.Comma.fst G (𝟭 B)) G :=
    inferInstanceAs (PreservesColimit D G)
  exact ⟨CategoryTheory.Comma.fstSndJointlyReflectColimit hc (isColimitOfPreserves G hc)⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- When `A` and `B` have `ℵ₀`-filtered colimits and `G : A ⥤ B` is finitely accessible relative
to `w`, `Comma.toArrow G` is finitely accessible relative to `w`. -/
instance isFinitelyAccessible_toArrow [HasCardinalFilteredColimits.{w} A Cardinal.aleph0.{w}]
    [HasCardinalFilteredColimits.{w} B Cardinal.aleph0.{w}] (G : A ⥤ B)
    [G.IsFinitelyAccessible.{w}] :
    (Comma.toArrow G).IsFinitelyAccessible.{w} := by
  refine ⟨fun J _ _ ↦ ⟨fun {_} ↦ ⟨fun {_} hc ↦ ?_⟩⟩⟩
  have : PreservesColimitsOfShape J (CategoryTheory.Comma.fst G (𝟭 B) ⋙ G) :=
    (CategoryTheory.Comma.fst G (𝟭 B) ⋙ G).preservesColimitsOfShape_of_isCardinalAccessible
      Cardinal.aleph0.{w} J
  have : PreservesColimitsOfShape J (CategoryTheory.Comma.snd G (𝟭 B)) :=
    (CategoryTheory.Comma.snd G (𝟭 B)).preservesColimitsOfShape_of_isCardinalAccessible
      Cardinal.aleph0.{w} J
  exact ⟨CategoryTheory.Comma.fstSndJointlyReflectColimit (L := 𝟭 B) (R := 𝟭 B)
    (isColimitOfPreserves (CategoryTheory.Comma.fst G (𝟭 B) ⋙ G) hc)
    (isColimitOfPreserves (CategoryTheory.Comma.snd G (𝟭 B)) hc)⟩

end FactorizationAndPreservation

section ExplicitCommaAdjunctions

universe w v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Explicit left adjoint `ι_F^* : Arrow B ⥤ Comma F_dir (𝟭 B)` to `Comma.toArrow F_dir`
associated to an adjunction `adj : F_inv ⊣ F_dir` (`F_inv : B ⥤ A`, `F_dir : A ⥤ B`), sending an
arrow `f : B₁ ⟶ B₂` to the pushout `pushout.inr f.hom (adj.unit.app f.left)`. -/
@[simps!, implicit_reducible]
noncomputable def unitPushout {F_inv : B ⥤ A} {F_dir : A ⥤ B} (adj : F_inv ⊣ F_dir)
    [HasPushouts B] : CategoryTheory.Arrow B ⥤ CategoryTheory.Comma F_dir (𝟭 B) where
  obj f :=
    { left := F_inv.obj f.left
      right := pushout f.hom (adj.unit.app f.left)
      hom := pushout.inr f.hom (adj.unit.app f.left) }
  map {f g} sq :=
    { left := F_inv.map sq.left
      right := pushout.desc (sq.right ≫ pushout.inl g.hom (adj.unit.app g.left))
        (F_dir.map (F_inv.map sq.left) ≫ pushout.inr g.hom (adj.unit.app g.left)) (by
          rw [← CategoryTheory.Arrow.w_assoc sq, pushout.condition,
            ← adj.unit_naturality_assoc sq.left])
      w := (pushout.inr_desc _ _ _).symm }
  map_id f := CommaMorphism.ext (F_inv.map_id f.left) (by dsimp; apply pushout.hom_ext <;> simp)
  map_comp sq₁ sq₂ := CommaMorphism.ext (F_inv.map_comp sq₁.left sq₂.left)
    (by dsimp; apply pushout.hom_ext <;> simp)

/-- Definitional expansion of `Comma.unitPushout` on objects. -/
theorem unitPushout_def {F_inv : B ⥤ A} {F_dir : A ⥤ B} (adj : F_inv ⊣ F_dir) [HasPushouts B]
    (f : CategoryTheory.Arrow B) :
    (Comma.unitPushout adj).obj f =
      { left := F_inv.obj f.left
        right := pushout f.hom (adj.unit.app f.left)
        hom := pushout.inr f.hom (adj.unit.app f.left) } := rfl

/-- Explicit hom-set equivalence `((Comma.unitPushout adj).obj f ⟶ x) ≃
(f ⟶ (Comma.toArrow F_dir).obj x)` underlying `Comma.unitPushoutToArrowAdj`. -/
noncomputable def unitPushoutHomEquiv {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasPushouts B] (f : CategoryTheory.Arrow B)
    (x : CategoryTheory.Comma F_dir (𝟭 B)) :
    ((Comma.unitPushout adj).obj f ⟶ x) ≃ (f ⟶ (Comma.toArrow F_dir).obj x) where
  toFun φ := CategoryTheory.Arrow.homMk (f := f) (g := (Comma.toArrow F_dir).obj x)
    (adj.homEquiv f.left x.left φ.left)
    (pushout.inl f.hom (adj.unit.app f.left) ≫ φ.right) (by
      dsimp; rw [← Category.assoc, pushout.condition, Category.assoc, ← dsimp% φ.w,
        Adjunction.homEquiv_unit, Category.assoc])
  invFun ψ :=
    { left := (adj.homEquiv f.left x.left).symm ψ.left
      right := pushout.desc ψ.right
        (F_dir.map ((adj.homEquiv f.left x.left).symm ψ.left) ≫ x.hom) (by
          have hw : f.hom ≫ ψ.right = ψ.left ≫ x.hom := (CategoryTheory.Arrow.w ψ).symm
          rw [hw, ← Category.assoc, ← Adjunction.homEquiv_unit,
            (adj.homEquiv f.left x.left).apply_symm_apply])
      w := (pushout.inr_desc _ _ _).symm }
  left_inv φ := CommaMorphism.ext ((adj.homEquiv f.left x.left).symm_apply_apply φ.left) (by
    dsimp; apply pushout.hom_ext
    · simp
    · rw [pushout.inr_desc, (adj.homEquiv f.left x.left).symm_apply_apply]; exact dsimp% φ.w)
  right_inv ψ := CategoryTheory.Arrow.hom_ext _ _
    ((adj.homEquiv f.left x.left).apply_symm_apply ψ.left)
    (pushout.inl_desc _ _ _)

private theorem unitPushoutHomEquiv_symm_right {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasPushouts B] (f : CategoryTheory.Arrow B)
    (x : CategoryTheory.Comma F_dir (𝟭 B))
    (ψ : f ⟶ (Comma.toArrow F_dir).obj x) :
    ((Comma.unitPushoutHomEquiv adj f x).symm ψ).right =
      pushout.desc ψ.right (F_dir.map ((adj.homEquiv f.left x.left).symm ψ.left) ≫ x.hom)
        (by
          have hw : f.hom ≫ ψ.right = ψ.left ≫ x.hom := (CategoryTheory.Arrow.w ψ).symm
          rw [hw, ← Category.assoc, ← Adjunction.homEquiv_unit,
            (adj.homEquiv f.left x.left).apply_symm_apply]) := rfl

/-- Explicit adjunction `Comma.unitPushout adj ⊣ Comma.toArrow F_dir` induced by `adj : F_inv ⊣
F_dir` and pushouts in `B`. -/
noncomputable def unitPushoutToArrowAdj {F_inv : B ⥤ A} {F_dir : A ⥤ B} (adj : F_inv ⊣ F_dir)
    [HasPushouts B] : Comma.unitPushout adj ⊣ Comma.toArrow F_dir :=
  Adjunction.mkOfHomEquiv
    { homEquiv := unitPushoutHomEquiv adj
      homEquiv_naturality_left_symm := fun {_ _ _} sq ψ ↦
        CommaMorphism.ext (adj.homEquiv_naturality_left_symm sq.left ψ.left) (by
          rw [CategoryTheory.Comma.comp_right, unitPushoutHomEquiv_symm_right,
            unitPushoutHomEquiv_symm_right, unitPushout_map_right]
          apply pushout.hom_ext
          · simp
          · rw [pushout.inr_desc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
            change F_dir.map ((adj.homEquiv _ _).symm (sq.left ≫ ψ.left)) ≫ _ = _
            rw [adj.homEquiv_naturality_left_symm, F_dir.map_comp, Category.assoc])
      homEquiv_naturality_right := fun {_ _ _} φ τ ↦
        CategoryTheory.Arrow.hom_ext _ _ (adj.homEquiv_naturality_right φ.left τ.left)
          (Category.assoc _ _ _).symm }

/-- Left component of `(Comma.unitPushoutToArrowAdj adj).homEquiv`. -/
@[grind =] theorem unitPushoutToArrowAdj_homEquiv_apply_left {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasPushouts B] (f : CategoryTheory.Arrow B)
    (x : CategoryTheory.Comma F_dir (𝟭 B))
    (φ : (Comma.unitPushout adj).obj f ⟶ x) :
    ((Comma.unitPushoutToArrowAdj adj).homEquiv f x φ).left =
      adj.homEquiv f.left x.left φ.left := by simp [unitPushoutToArrowAdj]; rfl

/-- Right component of `(Comma.unitPushoutToArrowAdj adj).homEquiv`. -/
@[grind =] theorem unitPushoutToArrowAdj_homEquiv_apply_right {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasPushouts B] (f : CategoryTheory.Arrow B)
    (x : CategoryTheory.Comma F_dir (𝟭 B))
    (φ : (Comma.unitPushout adj).obj f ⟶ x) :
    ((Comma.unitPushoutToArrowAdj adj).homEquiv f x φ).right =
      pushout.inl f.hom (adj.unit.app f.left) ≫ φ.right := by simp [unitPushoutToArrowAdj]; rfl

/-- Explicit left adjoint `cod^* : B ⥤ Comma F_dir (𝟭 B)` to `Comma.snd F_dir (𝟭 B)` sending
`Y : B` to `{ left := ⊥_ A, right := F_dir.obj (⊥_ A) ⨿ Y, hom := coprod.inl }`. -/
@[simps!, implicit_reducible]
noncomputable def codLeftAdjoint (F_dir : A ⥤ B) [HasInitial A] [HasBinaryCoproducts B] :
    B ⥤ CategoryTheory.Comma F_dir (𝟭 B) where
  obj Y := { left := ⊥_ A, right := F_dir.obj (⊥_ A) ⨿ Y, hom := coprod.inl }
  map g :=
    { left := 𝟙 (⊥_ A)
      right := coprod.map (𝟙 (F_dir.obj (⊥_ A))) g
      w := by dsimp; rw [F_dir.map_id, coprod.inl_map] }
  map_id _ := CommaMorphism.ext rfl (by dsimp; apply coprod.hom_ext <;> simp)
  map_comp _ _ := CommaMorphism.ext (Category.id_comp _).symm
    (by dsimp; apply coprod.hom_ext <;> simp)

/-- Definitional expansion of `Comma.codLeftAdjoint` on objects. -/
theorem codLeftAdjoint_def (F_dir : A ⥤ B) [HasInitial A] [HasBinaryCoproducts B] (Y : B) :
    (Comma.codLeftAdjoint F_dir).obj Y =
      { left := ⊥_ A, right := F_dir.obj (⊥_ A) ⨿ Y, hom := coprod.inl } := rfl

/-- Explicit adjunction `Comma.codLeftAdjoint F_dir ⊣ Comma.snd F_dir (𝟭 B)`. -/
noncomputable def codLeftAdjointSndAdj (F_dir : A ⥤ B) [HasInitial A] [HasBinaryCoproducts B] :
    Comma.codLeftAdjoint F_dir ⊣ CategoryTheory.Comma.snd F_dir (𝟭 B) where
  unit :=
    { app Y := coprod.inr
      naturality _ _ g := (coprod.inr_map (𝟙 (F_dir.obj (⊥_ A))) g).symm }
  counit :=
    { app x :=
        { left := initial.to x.left
          right := coprod.desc (F_dir.map (initial.to x.left) ≫ x.hom) (𝟙 x.right)
          w := (coprod.inl_desc _ _).symm }
      naturality x y φ := CommaMorphism.ext (initial.hom_ext _ _) (by
        dsimp
        apply coprod.hom_ext
        · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, coprod.inl_desc_assoc,
            Category.assoc, ← dsimp% φ.w, ← Category.assoc, ← F_dir.map_comp,
            initial.hom_ext (initial.to y.left) (initial.to x.left ≫ φ.left)]
        · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc,
            Category.id_comp, Category.comp_id]) }
  left_triangle_components _ := CommaMorphism.ext (initial.hom_ext _ _) (by
    dsimp
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, Category.comp_id,
        initial.hom_ext (initial.to (⊥_ A)) (𝟙 (⊥_ A)), F_dir.map_id, Category.id_comp]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, Category.comp_id])
  right_triangle_components x := coprod.inr_desc _ (𝟙 x.right)

/-- Definitional expansion of `Comma.codLeftAdjointSndAdj` on unit and counit components. -/
theorem codLeftAdjointSndAdj_def (F_dir : A ⥤ B) [HasInitial A] [HasBinaryCoproducts B]
    (Y : B) (x : CategoryTheory.Comma F_dir (𝟭 B)) :
    (Comma.codLeftAdjointSndAdj F_dir).unit.app Y = (coprod.inr : Y ⟶ F_dir.obj (⊥_ A) ⨿ Y) ∧
      ((Comma.codLeftAdjointSndAdj F_dir).counit.app x).left = initial.to x.left ∧
      ((Comma.codLeftAdjointSndAdj F_dir).counit.app x).right =
        coprod.desc (F_dir.map (initial.to x.left) ≫ x.hom) (𝟙 x.right) := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem codLeftAdjointSndAdj_unit_app (F_dir : A ⥤ B) [HasInitial A]
    [HasBinaryCoproducts B] (Y : B) :
    (Comma.codLeftAdjointSndAdj F_dir).unit.app Y = (coprod.inr : Y ⟶ F_dir.obj (⊥_ A) ⨿ Y) := rfl
@[simp, grind =] theorem codLeftAdjointSndAdj_counit_app_left (F_dir : A ⥤ B) [HasInitial A]
    [HasBinaryCoproducts B] (x : CategoryTheory.Comma F_dir (𝟭 B)) :
    ((Comma.codLeftAdjointSndAdj F_dir).counit.app x).left = initial.to x.left := rfl
@[simp, grind =] theorem codLeftAdjointSndAdj_counit_app_right (F_dir : A ⥤ B) [HasInitial A]
    [HasBinaryCoproducts B] (x : CategoryTheory.Comma F_dir (𝟭 B)) :
    ((Comma.codLeftAdjointSndAdj F_dir).counit.app x).right =
      coprod.desc (F_dir.map (initial.to x.left) ≫ x.hom) (𝟙 x.right) := rfl

/-- Canonical natural isomorphism `Arrow.initialLeft B ⋙ Comma.unitPushout adj ≅
Comma.codLeftAdjoint F_dir` obtained by uniqueness of left adjoints to
`Comma.toArrow F_dir ⋙ Arrow.rightFunc = Comma.snd F_dir (𝟭 B)`. -/
noncomputable def initialLeftCompUnitPushoutIso {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasInitial A] [HasInitial B] [HasBinaryCoproducts B] [HasPushouts B] :
    Arrow.initialLeft B ⋙ Comma.unitPushout adj ≅ Comma.codLeftAdjoint F_dir :=
  Adjunction.leftAdjointUniq
    ((Arrow.initialLeftRightFuncAdj B).comp (Comma.unitPushoutToArrowAdj adj))
    (Comma.codLeftAdjointSndAdj F_dir)

/-- The codomain projection `Comma.snd F.dirImage (𝟭 B) : Comma F.dirImage (𝟭 B) ⥤ B` packaged as
a morphism of locally finitely presentable categories (`Comma.codLeftAdjoint F.dirImage ⊣
Comma.snd F.dirImage (𝟭 B)`). -/
noncomputable def codLFPMorphism (F : LFPMorphism.{w} A B) [IsLocallyFinitelyPresentable.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] :
    LFPMorphism.{w} (CategoryTheory.Comma F.dirImage (𝟭 B)) B :=
  have hInit : HasInitial A := hasInitial_of_isLocallyFinitelyPresentable.{w} A
  have hCoprod : HasBinaryCoproducts B :=
    hasBinaryCoproducts_of_isLocallyFinitelyPresentable.{w} B
  have hFA : (CategoryTheory.Comma.snd F.dirImage (𝟭 B)).IsFinitelyAccessible.{w} := by
    have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0; infer_instance
  { invImage := @Comma.codLeftAdjoint _ _ _ _ F.dirImage hInit hCoprod
    dirImage := CategoryTheory.Comma.snd F.dirImage (𝟭 B)
    adj := @Comma.codLeftAdjointSndAdj _ _ _ _ F.dirImage hInit hCoprod
    isFinitelyAccessible_dirImage := hFA }

/-- Definitional expansion of `Comma.codLFPMorphism`. -/
theorem codLFPMorphism_def (F : LFPMorphism.{w} A B) [IsLocallyFinitelyPresentable.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.codLFPMorphism F).dirImage = CategoryTheory.Comma.snd F.dirImage (𝟭 B) := rfl

@[simp, grind =] theorem codLFPMorphism_dirImage (F : LFPMorphism.{w} A B)
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.codLFPMorphism F).dirImage = CategoryTheory.Comma.snd F.dirImage (𝟭 B) := rfl
@[simp, grind =] theorem codLFPMorphism_invImage (F : LFPMorphism.{w} A B)
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    [HasInitial A] [HasBinaryCoproducts B] :
    (Comma.codLFPMorphism F).invImage = Comma.codLeftAdjoint F.dirImage := rfl

/-- The first projection `Comma.fst F.dirImage (𝟭 B) : Comma F.dirImage (𝟭 B) ⥤ A` packaged as a
morphism of locally finitely presentable categories (`Comma.idSection F.dirImage ⊣
Comma.fst F.dirImage (𝟭 B)`). -/
def pi1LFPMorphism (F : LFPMorphism.{w} A B) [IsLocallyFinitelyPresentable.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] :
    LFPMorphism.{w} (CategoryTheory.Comma F.dirImage (𝟭 B)) A where
  invImage := Comma.idSection F.dirImage
  dirImage := CategoryTheory.Comma.fst F.dirImage (𝟭 B)
  adj := Comma.idSectionFstAdj F.dirImage
  isFinitelyAccessible_dirImage := by
    have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0; infer_instance

/-- Definitional expansion of `Comma.pi1LFPMorphism`. -/
theorem pi1LFPMorphism_def (F : LFPMorphism.{w} A B) [IsLocallyFinitelyPresentable.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.pi1LFPMorphism F).invImage = Comma.idSection F.dirImage ∧
      (Comma.pi1LFPMorphism F).dirImage = CategoryTheory.Comma.fst F.dirImage (𝟭 B) ∧
      (Comma.pi1LFPMorphism F).adj = Comma.idSectionFstAdj F.dirImage := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem pi1LFPMorphism_invImage (F : LFPMorphism.{w} A B)
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.pi1LFPMorphism F).invImage = Comma.idSection F.dirImage := rfl
@[simp, grind =] theorem pi1LFPMorphism_dirImage (F : LFPMorphism.{w} A B)
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.pi1LFPMorphism F).dirImage = CategoryTheory.Comma.fst F.dirImage (𝟭 B) := rfl
@[simp, grind =] theorem pi1LFPMorphism_adj (F : LFPMorphism.{w} A B)
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.pi1LFPMorphism F).adj = Comma.idSectionFstAdj F.dirImage := rfl

/-- The coreflective section `Comma.idSection F.dirImage : A ⥤ Comma F.dirImage (𝟭 B)` admits a
left adjoint and packages into `LFPMorphism.{w} A (Comma F.dirImage (𝟭 B))`. -/
noncomputable def idSectionLFPMorphism (F : LFPMorphism.{w} A B)
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B] :
    LFPMorphism.{w} A (CategoryTheory.Comma F.dirImage (𝟭 B)) :=
  have hAdj : (Comma.idSection F.dirImage).IsRightAdjoint := by
    have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
    have : IsAccessibleCategory.{w} A := ⟨Cardinal.aleph0.{w}, inferInstance, inferInstance⟩
    have : IsAccessibleCategory.{w} B := ⟨Cardinal.aleph0.{w}, inferInstance, inferInstance⟩
    have : F.dirImage.IsAccessible.{w} :=
      Functor.isAccessible_of_isCardinalAccessible F.dirImage Cardinal.aleph0.{w}
    exact isRightAdjoint_of_isFinitelyAccessible.{w} (Comma.idSection F.dirImage)
  { invImage := @Functor.leftAdjoint _ _ _ _ (Comma.idSection F.dirImage) hAdj
    dirImage := Comma.idSection F.dirImage
    adj := @Adjunction.ofIsRightAdjoint _ _ _ _ (Comma.idSection F.dirImage) hAdj }

/-- Definitional formula for `(Comma.idSectionLFPMorphism F).dirImage`. -/
theorem idSectionLFPMorphism_def (F : LFPMorphism.{w} A B) [IsLocallyFinitelyPresentable.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.idSectionLFPMorphism F).dirImage = Comma.idSection F.dirImage := rfl

@[simp, grind =] theorem idSectionLFPMorphism_dirImage (F : LFPMorphism.{w} A B)
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.idSectionLFPMorphism F).dirImage = Comma.idSection F.dirImage := rfl

/-- Canonical comma 2-morphism `(Comma.pi1LFPMorphism F).comp F ⟶
(Comma.codLFPMorphism F).comp (LFPMorphism.id B)` given on direct images by
`Comma.natTrans F.dirImage (𝟭 B)`. -/
noncomputable def commaHom₂ (F : LFPMorphism.{w} A B) [IsLocallyFinitelyPresentable.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.pi1LFPMorphism F).comp F ⟶ (Comma.codLFPMorphism F).comp (LFPMorphism.id B) where
  app := CategoryTheory.Comma.natTrans F.dirImage (𝟭 B)

@[simp, grind =] theorem commaHom₂_app (F : LFPMorphism.{w} A B)
    [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B] :
    (Comma.commaHom₂ F).app = CategoryTheory.Comma.natTrans F.dirImage (𝟭 B) := rfl

end ExplicitCommaAdjunctions

section InitialStructuredArrow

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Explicit object `(initial.to (F_inv.obj K), coprod.desc (F_dir.map (initial.to (F_inv.obj K)))
(adj.unit.app K))` of `StructuredArrow ((Comma.codLeftAdjoint F_dir).obj K)
(Comma.idSection F_dir)` exhibiting `F_inv.obj K` as the value at
`(Comma.codLeftAdjoint F_dir).obj K` of any left adjoint to `Comma.idSection F_dir`. -/
@[implicit_reducible]
noncomputable def codToIdSectionInitial {F_inv : B ⥤ A} {F_dir : A ⥤ B} (adj : F_inv ⊣ F_dir)
    [HasInitial A] [HasBinaryCoproducts B] (K : B) :
    StructuredArrow ((Comma.codLeftAdjoint F_dir).obj K) (Comma.idSection F_dir) :=
  StructuredArrow.mk (Y := F_inv.obj K)
    { left := initial.to (F_inv.obj K)
      right := coprod.desc (F_dir.map (initial.to (F_inv.obj K))) (adj.unit.app K)
      w := (Category.comp_id _).trans (coprod.inl_desc _ _).symm }

/-- Definitional expansion of `Comma.codToIdSectionInitial`. -/
theorem codToIdSectionInitial_def {F_inv : B ⥤ A} {F_dir : A ⥤ B} (adj : F_inv ⊣ F_dir)
    [HasInitial A] [HasBinaryCoproducts B] (K : B) :
    (Comma.codToIdSectionInitial adj K).right = F_inv.obj K ∧
      (Comma.codToIdSectionInitial adj K).hom.left = initial.to (F_inv.obj K) ∧
      (Comma.codToIdSectionInitial adj K).hom.right =
        coprod.desc (F_dir.map (initial.to (F_inv.obj K))) (adj.unit.app K) := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem codToIdSectionInitial_right {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasInitial A] [HasBinaryCoproducts B] (K : B) :
    (Comma.codToIdSectionInitial adj K).right = F_inv.obj K := rfl
@[simp, grind =] theorem codToIdSectionInitial_hom_left {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasInitial A] [HasBinaryCoproducts B] (K : B) :
    (Comma.codToIdSectionInitial adj K).hom.left = initial.to (F_inv.obj K) := rfl
@[simp, grind =] theorem codToIdSectionInitial_hom_right {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasInitial A] [HasBinaryCoproducts B] (K : B) :
    (Comma.codToIdSectionInitial adj K).hom.right =
      coprod.desc (F_dir.map (initial.to (F_inv.obj K))) (adj.unit.app K) := rfl

/-- `Comma.codToIdSectionInitial adj K` is an initial object in
`StructuredArrow ((Comma.codLeftAdjoint F_dir).obj K) (Comma.idSection F_dir)`. -/
noncomputable def isInitialCodToIdSectionInitial {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasInitial A] [HasBinaryCoproducts B] (K : B) :
    IsInitial (Comma.codToIdSectionInitial adj K) :=
  IsInitial.ofUniqueHom
    (fun s ↦
      let u : F_inv.obj K ⟶ s.right :=
        (adj.homEquiv K s.right).symm (coprod.inr ≫ s.hom.right)
      StructuredArrow.homMk u (CommaMorphism.ext (initial.hom_ext _ _) (by
        dsimp [codToIdSectionInitial]
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc, ← F_dir.map_comp,
            initial.hom_ext (initial.to (F_inv.obj K) ≫ u) s.hom.left]
          have hw : F_dir.map s.hom.left ≫ 𝟙 (F_dir.obj s.right) = coprod.inl ≫ s.hom.right :=
            dsimp% s.hom.w
          exact (Category.comp_id _).symm.trans hw
        · rw [coprod.inr_desc_assoc]
          exact (Adjunction.homEquiv_unit adj K s.right u).symm.trans
            ((adj.homEquiv K s.right).apply_symm_apply (coprod.inr ≫ s.hom.right)))))
    (fun s m ↦ by
      apply StructuredArrow.hom_ext; dsimp [codToIdSectionInitial]
      apply (adj.homEquiv K s.right).injective
      rw [(adj.homEquiv K s.right).apply_symm_apply, Adjunction.homEquiv_unit]
      have hright : coprod.desc (F_dir.map (initial.to (F_inv.obj K))) (adj.unit.app K) ≫
          F_dir.map m.right = s.hom.right :=
        dsimp% congrArg CommaMorphism.right (StructuredArrow.w m)
      calc
        adj.unit.app K ≫ F_dir.map m.right
          = coprod.inr ≫ (coprod.desc (F_dir.map (initial.to (F_inv.obj K))) (adj.unit.app K) ≫
              F_dir.map m.right) := (coprod.inr_desc_assoc _ _ _).symm
        _ = coprod.inr ≫ s.hom.right := congrArg (coprod.inr ≫ ·) hright)

/-- For any adjunction `adj : L ⊣ R` and object `X`, the unit arrow `StructuredArrow.mk (Y :=
L.obj X) (adj.unit.app X)` is initial in `StructuredArrow X R`. -/
noncomputable def isInitialStructuredArrowMkUnit
    {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂] {L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁}
    (adj : L ⊣ R) (X : C₁) :
    IsInitial (StructuredArrow.mk (Y := L.obj X) (adj.unit.app X) : StructuredArrow X R) :=
  IsInitial.ofUniqueHom
    (fun s ↦ StructuredArrow.homMk ((adj.homEquiv X s.right).symm s.hom) (by
      dsimp; rw [← Adjunction.homEquiv_unit, (adj.homEquiv X s.right).apply_symm_apply]))
    (fun s m ↦ by
      apply StructuredArrow.hom_ext; dsimp
      apply (adj.homEquiv X s.right).injective
      rw [(adj.homEquiv X s.right).apply_symm_apply, Adjunction.homEquiv_unit]
      exact dsimp% StructuredArrow.w m)

/-- For any adjunction `adj : F_inv ⊣ F_dir` and any left adjoint `adj_id : L_id ⊣
Comma.idSection F_dir`, the composite `Comma.codLeftAdjoint F_dir ⋙ L_id` is canonically
isomorphic to `F_inv`. -/
noncomputable def codLeftAdjointCompLeftAdjointIso {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasInitial A] [HasBinaryCoproducts B]
    {L_id : CategoryTheory.Comma F_dir (𝟭 B) ⥤ A} (adj_id : L_id ⊣ Comma.idSection F_dir) :
    Comma.codLeftAdjoint F_dir ⋙ L_id ≅ F_inv :=
  Adjunction.leftAdjointUniq ((Comma.codLeftAdjointSndAdj F_dir).comp adj_id) adj

/-- Pointwise characterization of `Comma.codLeftAdjointCompLeftAdjointIso`: at every `K : B`, its
component `L_id.obj ((Comma.codLeftAdjoint F_dir).obj K) ≅ F_inv.obj K` coincides with the
underlying `A`-morphism between the two initial objects
`StructuredArrow.mk (Y := L_id.obj ((Comma.codLeftAdjoint F_dir).obj K))
(adj_id.unit.app ((Comma.codLeftAdjoint F_dir).obj K))` and `Comma.codToIdSectionInitial adj K`. -/
theorem codLeftAdjointCompLeftAdjointIso_app_hom {F_inv : B ⥤ A} {F_dir : A ⥤ B}
    (adj : F_inv ⊣ F_dir) [HasInitial A] [HasBinaryCoproducts B]
    {L_id : CategoryTheory.Comma F_dir (𝟭 B) ⥤ A} (adj_id : L_id ⊣ Comma.idSection F_dir)
    (K : B) :
    ((Comma.codLeftAdjointCompLeftAdjointIso adj adj_id).app K).hom =
      ((Comma.isInitialStructuredArrowMkUnit adj_id ((Comma.codLeftAdjoint F_dir).obj K)).to
        (Comma.codToIdSectionInitial adj K)).right := by
  let X₀ := (Comma.codLeftAdjoint F_dir).obj K
  let s₀ := Comma.codToIdSectionInitial adj K
  have hto : ((Comma.isInitialStructuredArrowMkUnit adj_id X₀).to s₀).right =
      (adj_id.homEquiv X₀ s₀.right).symm s₀.hom :=
    congrArg StructuredArrow.Hom.right <|
      (Comma.isInitialStructuredArrowMkUnit adj_id X₀).hom_ext _
        (StructuredArrow.homMk ((adj_id.homEquiv X₀ s₀.right).symm s₀.hom) (by
          dsimp; rw [← Adjunction.homEquiv_unit, (adj_id.homEquiv X₀ s₀.right).apply_symm_apply]))
  rw [hto]
  apply (((Comma.codLeftAdjointSndAdj F_dir).comp adj_id).homEquiv K (F_inv.obj K)).injective
  have hL : (((Comma.codLeftAdjointSndAdj F_dir).comp adj_id).homEquiv K (F_inv.obj K))
      (((Comma.codLeftAdjointCompLeftAdjointIso adj adj_id).app K).hom) = adj.unit.app K :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app
      ((Comma.codLeftAdjointSndAdj F_dir).comp adj_id) adj K
  rw [hL, Adjunction.comp_homEquiv, Equiv.trans_apply]
  dsimp [X₀, s₀]
  rw [(adj_id.homEquiv ((Comma.codLeftAdjoint F_dir).obj K) (F_inv.obj K)).apply_symm_apply,
    Adjunction.homEquiv_unit]
  exact (coprod.inr_desc _ _).symm

end InitialStructuredArrow

end Comma

end Papers.arxiv_2104_06537
