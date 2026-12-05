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

public import PaperLib.CategoryTheory.Adjunction.OverAdjunction
public import PaperLib.CategoryTheory.Presentable.DiagramCategories
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Papers.arxiv_2104_06537.CosliceColimits

/-!
# Bicategory of Locally Finitely Presentable Categories and Coslice LFP Morphisms

This module formalizes the bicategorical framework of locally finitely presentable categories and
the explicit coslice adjunctions and functoriality of Section 2 (Propositions 2.13 and 2.15) of
Axel Osmond, *On coslices and commas of locally finitely presentable categories*
(`arXiv:2104.06537v1`), under standard Lean axioms on canonical Mathlib and PaperLib carriers
(`CategoryTheory.IsLocallyFinitelyPresentable`, `CategoryTheory.Bicategory`,
`CategoryTheory.Pseudofunctor`, `CategoryTheory.Cat`, and `CategoryTheory.Under`).

## Mathematical overview

1. **Morphisms and the bicategory `LFPCat`**: A morphism `F : LFPMorphism.{w} A B` consists of an
   adjunction `F.invImage ⊣ F.dirImage` whose direct image `F.dirImage : A ⥤ B` is finitary; hence
   `F.dirImage` preserves limits and filtered colimits, `F.invImage` restricts to `F.invImageOmega`
   on finitely presentable objects, and continuous finitary functors lift via
   `LFPMorphism.ofDirImage`. Natural transformations `F.dirImage ⟶ G.dirImage` organize
   `LFPCat.{w, v, u}` into a `Bicategory` with locally fully faithful forgetful pseudofunctor
   `LFPCat.forgetToCat` into `Cat.{v, u}`.
2. **Coslice adjunctions and functoriality**: `Under.coprodLeftAdjoint B ⊣ Under.forget B` exhibits
   `B ⟶ B ⨿ K` as a pushout along `initial.to B` and packages `Under.codLFPMorphism B`, while
   `Under.pushout f ⊣ Under.map f` packages `Under.mapLFPMorphism f` with strict codomain triangle.

## Main declarations

- **LFP morphisms and 2-cells**:
  `Papers.arxiv_2104_06537.LFPMorphism`, `Papers.arxiv_2104_06537.LFPMorphism.mk'`,
  `Papers.arxiv_2104_06537.LFPMorphism.invImageOmega`,
  `Papers.arxiv_2104_06537.LFPMorphism.ofDirImage`,
  `Papers.arxiv_2104_06537.LFPMorphism.id`, `Papers.arxiv_2104_06537.LFPMorphism.comp`,
  `Papers.arxiv_2104_06537.LFPMorphism.Hom₂`, `Papers.arxiv_2104_06537.LFPMorphism.Hom₂.invApp`,
  `Papers.arxiv_2104_06537.LFPMorphism.hom₂EquivInvApp`,
  `Papers.arxiv_2104_06537.LFPMorphism.constTerminalType`,
  `Papers.arxiv_2104_06537.LFPMorphism.instNontrivialType`.
- **Bundled bicategory `LFPCat` and forgetful pseudofunctor**:
  `Papers.arxiv_2104_06537.LFPCat`, `Papers.arxiv_2104_06537.LFPCat.of`,
  `Papers.arxiv_2104_06537.LFPCat.instBicategory`, `Papers.arxiv_2104_06537.LFPCat.forgetToCat`,
  `Papers.arxiv_2104_06537.LFPCat.fullyFaithfulForgetToCatMapFunctor`,
  `Papers.arxiv_2104_06537.LFPCat.instNontrivial`.
- **Coslice left adjoints and LFP functoriality**:
  `Papers.arxiv_2104_06537.Under.coprodLeftAdjoint`,
  `Papers.arxiv_2104_06537.Under.coprodForgetAdj`,
  `Papers.arxiv_2104_06537.Under.isPushout_coprodLeftAdjoint`,
  `Papers.arxiv_2104_06537.Under.codLFPMorphism`,
  `Papers.arxiv_2104_06537.Under.isFinitelyAccessible_map`,
  `Papers.arxiv_2104_06537.Under.mapLFPMorphism`,
  `Papers.arxiv_2104_06537.Under.mapLFPMorphism_dirImage_comp_codLFPMorphism_dirImage`,
  `Papers.arxiv_2104_06537.Under.mapCompCodLFPMorphismIso`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 2 (`CosliceLFP.tex`, lines 1382–1492):
  - Proposition 2.13 (lines 1382–1399): `Under.coprodLeftAdjoint`, `Under.coprodForgetAdj`,
    `Under.isPushout_coprodLeftAdjoint`, `Under.codLFPMorphism`.
  - Proposition 2.15 & coslice triangle (lines 1425–1474): `Under.isFinitelyAccessible_map`,
    `Under.mapLFPMorphism`, `Under.mapLFPMorphism_dirImage_comp_codLFPMorphism_dirImage`,
    `Under.mapCompCodLFPMorphismIso`.
- `arXiv:2104.06537v1`, Section 3 (`CosliceLFP.tex`, lines 1507, 1543, 2186–2240):
  - LFP morphisms, restricted inverse image, and bicategory `LFP`: `LFPMorphism`,
    `LFPMorphism.invImageOmega`, `LFPMorphism.ofDirImage`, `LFPMorphism.Hom₂`,
    `LFPMorphism.hom₂EquivInvApp`, `LFPCat`, `LFPCat.instBicategory`, `LFPCat.forgetToCat`,
    `LFPCat.fullyFaithfulForgetToCatMapFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory

/-! ### 1. Finite colimit consequences of local finite presentability -/

section PresentableFiniteColimits

universe w v u

/-- Every locally finitely presentable category admits all finite colimits. -/
theorem hasFiniteColimits_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{w} C] : HasFiniteColimits C :=
  hasFiniteColimits_of_hasColimitsOfSize.{w, w} C

/-- Every locally finitely presentable category has an initial object. -/
theorem hasInitial_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{w} C] : HasInitial C := by
  have := hasFiniteColimits_of_isLocallyFinitelyPresentable.{w} C; infer_instance

/-- Every locally finitely presentable category has binary coproducts. -/
theorem hasBinaryCoproducts_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{w} C] : HasBinaryCoproducts C := by
  have := hasFiniteColimits_of_isLocallyFinitelyPresentable.{w} C; infer_instance

/-- Every locally finitely presentable category has pushouts. -/
theorem hasPushouts_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{w} C] : HasPushouts C := by
  have := hasFiniteColimits_of_isLocallyFinitelyPresentable.{w} C; infer_instance

/-- `Type u` is locally finitely presentable relative to `u`. -/
scoped instance instIsLocallyFinitelyPresentableType :
    IsLocallyFinitelyPresentable.{u} (Type u) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0; infer_instance

end PresentableFiniteColimits

/-! ### 2. Morphisms of locally finitely presentable categories (`LFPMorphism`) -/

/-- A morphism `F : A → B` of locally finitely presentable categories (relative to universe `w`)
consists of an adjoint pair `F.invImage ⊣ F.dirImage` (`F^* ⊣ F_*`) whose right adjoint
`F.dirImage : A ⥤ B` is finitely accessible (`IsFinitelyAccessible.{w}`). -/
@[pp_with_univ]
structure LFPMorphism.{w, v₁, v₂, u₁, u₂} (A : Type u₁) [Category.{v₁} A]
    (B : Type u₂) [Category.{v₂} B] where
  /-- The left adjoint (inverse-image) functor `F^* : B ⥤ A`. -/
  invImage : B ⥤ A
  /-- The finitary right adjoint (direct-image) functor `F_* : A ⥤ B`. -/
  dirImage : A ⥤ B
  /-- The adjunction `F^* ⊣ F_*`. -/
  adj : invImage ⊣ dirImage
  /-- Finitariness (`ℵ₀`-accessibility relative to `w`) of the direct-image functor `F_*`. -/
  isFinitelyAccessible_dirImage : dirImage.IsFinitelyAccessible.{w} := by infer_instance

namespace LFPMorphism

section Basic

universe w w₁ w₂ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C]

/-- Explicit constructor for `LFPMorphism.{w} A B`. -/
def mk' (invImage : B ⥤ A) (dirImage : A ⥤ B) (adj : invImage ⊣ dirImage)
    (h : dirImage.IsFinitelyAccessible.{w} := by infer_instance) : LFPMorphism.{w} A B :=
  ⟨invImage, dirImage, adj, h⟩

/-- Definitional expansion of `LFPMorphism.mk'`. -/
theorem mk'_def (invImage : B ⥤ A) (dirImage : A ⥤ B) (adj : invImage ⊣ dirImage)
    (h : dirImage.IsFinitelyAccessible.{w}) :
    LFPMorphism.mk'.{w} invImage dirImage adj h = ⟨invImage, dirImage, adj, h⟩ := rfl

@[simp, grind =] theorem mk'_invImage (invImage : B ⥤ A) (dirImage : A ⥤ B)
    (adj : invImage ⊣ dirImage) (h : dirImage.IsFinitelyAccessible.{w}) :
    (LFPMorphism.mk'.{w} invImage dirImage adj h).invImage = invImage := rfl
@[simp, grind =] theorem mk'_dirImage (invImage : B ⥤ A) (dirImage : A ⥤ B)
    (adj : invImage ⊣ dirImage) (h : dirImage.IsFinitelyAccessible.{w}) :
    (LFPMorphism.mk'.{w} invImage dirImage adj h).dirImage = dirImage := rfl
@[simp, grind =] theorem mk'_adj (invImage : B ⥤ A) (dirImage : A ⥤ B)
    (adj : invImage ⊣ dirImage) (h : dirImage.IsFinitelyAccessible.{w}) :
    (LFPMorphism.mk'.{w} invImage dirImage adj h).adj = adj := rfl

/-- The direct-image functor `F.dirImage` of an `LFPMorphism` is finitely accessible. -/
instance instIsFinitelyAccessibleDirImage (F : LFPMorphism.{w} A B) :
    F.dirImage.IsFinitelyAccessible.{w} := F.isFinitelyAccessible_dirImage

/-- The direct-image functor `F.dirImage` preserves `{w, w}`-filtered colimits. -/
instance instPreservesFilteredColimitsOfSizeDirImage (F : LFPMorphism.{w} A B) :
    PreservesFilteredColimitsOfSize.{w, w} F.dirImage :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mp
    F.isFinitelyAccessible_dirImage

/-- As a right adjoint, `F.dirImage` preserves limits of any size. -/
noncomputable instance instPreservesLimitsOfSizeDirImage (F : LFPMorphism.{w} A B) :
    PreservesLimitsOfSize.{w₁, w₂} F.dirImage := F.adj.rightAdjoint_preservesLimits

/-- As a left adjoint, `F.invImage` preserves colimits of any size. -/
noncomputable instance instPreservesColimitsOfSizeInvImage (F : LFPMorphism.{w} A B) :
    PreservesColimitsOfSize.{w₁, w₂} F.invImage := F.adj.leftAdjoint_preservesColimits

/-- Because `F.dirImage` is finitely accessible, `F.invImage` preserves `ℵ₀`-presentable
objects. -/
instance instPreservesFinitelyPresentableInvImage (F : LFPMorphism.{w} A B) :
    F.invImage.PreservesFinitelyPresentable.{w} := by
  have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact F.adj.preservesCardinalPresentable Cardinal.aleph0.{w}

/-- `F.invImage` sends every finitely presentable object of `B` to a finitely presentable object
of `A`. -/
instance instIsFinitelyPresentableInvImageObj (F : LFPMorphism.{w} A B) (K : B)
    [IsFinitelyPresentable.{w} K] : IsFinitelyPresentable.{w} (F.invImage.obj K) := by
  have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact F.adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{w} K

/-- Restriction `F^*_ω` of `F.invImage : B ⥤ A` to the full subcategories of finitely presentable
objects. -/
def invImageOmega (F : LFPMorphism.{w} A B) :
    (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory ⥤
      (ObjectProperty.isFinitelyPresentable.{w} A).FullSubcategory :=
  (ObjectProperty.isFinitelyPresentable.{w} A).lift
    ((ObjectProperty.isFinitelyPresentable.{w} B).ι ⋙ F.invImage)
    (fun K ↦ by
      have : IsFinitelyPresentable.{w} K.obj := K.property
      change IsFinitelyPresentable.{w} (F.invImage.obj K.obj); infer_instance)

/-- Definitional expansion of `LFPMorphism.invImageOmega`. -/
theorem invImageOmega_def (F : LFPMorphism.{w} A B) :
    F.invImageOmega =
      (ObjectProperty.isFinitelyPresentable.{w} A).lift
        ((ObjectProperty.isFinitelyPresentable.{w} B).ι ⋙ F.invImage)
        (fun K ↦ by
          have : IsFinitelyPresentable.{w} K.obj := K.property
          change IsFinitelyPresentable.{w} (F.invImage.obj K.obj); infer_instance) := rfl

@[simp, grind =] theorem invImageOmega_obj_obj (F : LFPMorphism.{w} A B)
    (K : (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory) :
    (F.invImageOmega.obj K).obj = F.invImage.obj K.obj := rfl

@[simp, grind =] theorem invImageOmega_map_hom (F : LFPMorphism.{w} A B)
    {K₁ K₂ : (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory} (f : K₁ ⟶ K₂) :
    (F.invImageOmega.map f).hom = F.invImage.map f.hom := rfl

/-- `F.invImageOmega` commutes strictly with the full-subcategory inclusions into `B` and `A`. -/
@[simp, grind =] theorem invImageOmega_comp_ι (F : LFPMorphism.{w} A B) :
    F.invImageOmega ⋙ (ObjectProperty.isFinitelyPresentable.{w} A).ι =
      (ObjectProperty.isFinitelyPresentable.{w} B).ι ⋙ F.invImage := rfl

/-- Canonical natural isomorphism expressing the commutation of `F.invImageOmega` with full
subcategory inclusions. -/
def invImageOmegaCompιIso (F : LFPMorphism.{w} A B) :
    F.invImageOmega ⋙ (ObjectProperty.isFinitelyPresentable.{w} A).ι ≅
      (ObjectProperty.isFinitelyPresentable.{w} B).ι ⋙ F.invImage := Iso.refl _

/-- Upgrade any `{w, w}`-limit-preserving finitely accessible functor `G : A ⥤ B` between locally
finitely presentable categories to an `LFPMorphism.{w} A B` via the accessible adjoint functor
theorem (`isRightAdjoint_of_isFinitelyAccessible`). -/
noncomputable def ofDirImage [IsLocallyFinitelyPresentable.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] (G : A ⥤ B) [PreservesLimitsOfSize.{w, w} G]
    [G.IsFinitelyAccessible.{w}] : LFPMorphism.{w} A B :=
  have hAcc : IsAccessibleCategory.{w} B :=
    ⟨Cardinal.aleph0.{w}, Cardinal.fact_isRegular_aleph0, inferInstance⟩
  have hAdj : G.IsRightAdjoint :=
    @isRightAdjoint_of_isFinitelyAccessible.{w} _ _ _ _ _ hAcc G _ _
  { invImage := @Functor.leftAdjoint _ _ _ _ G hAdj
    dirImage := G
    adj := @Adjunction.ofIsRightAdjoint _ _ _ _ G hAdj }

/-- Definitional formula for `(LFPMorphism.ofDirImage G).dirImage`. -/
theorem ofDirImage_def [IsLocallyFinitelyPresentable.{w} A] [IsLocallyFinitelyPresentable.{w} B]
    (G : A ⥤ B) [PreservesLimitsOfSize.{w, w} G] [G.IsFinitelyAccessible.{w}] :
    (LFPMorphism.ofDirImage.{w} G).dirImage = G := rfl

@[simp, grind =] theorem ofDirImage_dirImage [IsLocallyFinitelyPresentable.{w} A]
    [IsLocallyFinitelyPresentable.{w} B] (G : A ⥤ B) [PreservesLimitsOfSize.{w, w} G]
    [G.IsFinitelyAccessible.{w}] : (LFPMorphism.ofDirImage.{w} G).dirImage = G := rfl

/-- Identity morphism `LFPMorphism.{w} A A` on a category `A`. -/
def id (A : Type u₁) [Category.{v₁} A] : LFPMorphism.{w} A A where
  invImage := 𝟭 A
  dirImage := 𝟭 A
  adj := Adjunction.id
  isFinitelyAccessible_dirImage := by
    have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0; infer_instance

/-- Definitional expansion of `LFPMorphism.id`. -/
theorem id_def (A : Type u₁) [Category.{v₁} A] :
    (LFPMorphism.id.{w} A).invImage = 𝟭 A ∧ (LFPMorphism.id.{w} A).dirImage = 𝟭 A := ⟨rfl, rfl⟩

@[simp, grind =] theorem id_invImage (A : Type u₁) [Category.{v₁} A] :
    (LFPMorphism.id.{w} A).invImage = 𝟭 A := rfl
@[simp, grind =] theorem id_dirImage (A : Type u₁) [Category.{v₁} A] :
    (LFPMorphism.id.{w} A).dirImage = 𝟭 A := rfl
@[simp, grind =] theorem id_adj (A : Type u₁) [Category.{v₁} A] :
    (LFPMorphism.id.{w} A).adj = Adjunction.id := rfl

/-- Composition of morphisms `F : LFPMorphism.{w} A B` and `G : LFPMorphism.{w} B C`, with
inverse image `G.invImage ⋙ F.invImage` and direct image `F.dirImage ⋙ G.dirImage`. -/
def comp (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} B C) : LFPMorphism.{w} A C where
  invImage := G.invImage ⋙ F.invImage
  dirImage := F.dirImage ⋙ G.dirImage
  adj := G.adj.comp F.adj
  isFinitelyAccessible_dirImage := by
    have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0; infer_instance

/-- Definitional expansion of `LFPMorphism.comp`. -/
theorem comp_def (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} B C) :
    (F.comp G).invImage = G.invImage ⋙ F.invImage ∧
      (F.comp G).dirImage = F.dirImage ⋙ G.dirImage ∧
      (F.comp G).adj = G.adj.comp F.adj := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem comp_invImage (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} B C) :
    (F.comp G).invImage = G.invImage ⋙ F.invImage := rfl
@[simp, grind =] theorem comp_dirImage (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} B C) :
    (F.comp G).dirImage = F.dirImage ⋙ G.dirImage := rfl
@[simp, grind =] theorem comp_adj (F : LFPMorphism.{w} A B) (G : LFPMorphism.{w} B C) :
    (F.comp G).adj = G.adj.comp F.adj := rfl

/-- A 2-morphism `F ⟹ G` between `LFPMorphism`s is a natural transformation
`F.dirImage ⟶ G.dirImage` between their direct-image functors. -/
@[ext]
structure Hom₂ (F G : LFPMorphism.{w} A B) where
  /-- Underlying natural transformation `F_* ⟶ G_*`. -/
  app : F.dirImage ⟶ G.dirImage

/-- Conjugate natural transformation `G.invImage ⟶ F.invImage` (`G^* ⟶ F^*`) associated to a
2-morphism `α : Hom₂ F G`. -/
def Hom₂.invApp {F G : LFPMorphism.{w} A B} (α : Hom₂ F G) : G.invImage ⟶ F.invImage :=
  (conjugateEquiv F.adj G.adj).symm α.app

/-- Definitional expansion of `LFPMorphism.Hom₂.invApp`. -/
theorem Hom₂.invApp_def {F G : LFPMorphism.{w} A B} (α : Hom₂ F G) :
    α.invApp = (conjugateEquiv F.adj G.adj).symm α.app := rfl

/-- Equivalence between 2-morphisms `Hom₂ F G` (`F_* ⟶ G_*`) and contravariant conjugate natural
transformations `G.invImage ⟶ F.invImage` (`G^* ⟶ F^*`). -/
def hom₂EquivInvApp (F G : LFPMorphism.{w} A B) :
    Hom₂ F G ≃ (G.invImage ⟶ F.invImage) where
  toFun α := α.invApp
  invFun β := ⟨conjugateEquiv F.adj G.adj β⟩
  left_inv α := Hom₂.ext ((conjugateEquiv F.adj G.adj).apply_symm_apply α.app)
  right_inv β := (conjugateEquiv F.adj G.adj).symm_apply_apply β

/-- Definitional expansion of `LFPMorphism.hom₂EquivInvApp`. -/
theorem hom₂EquivInvApp_def (F G : LFPMorphism.{w} A B) (α : Hom₂ F G) :
    hom₂EquivInvApp F G α = α.invApp := rfl

@[simp, grind =] theorem hom₂EquivInvApp_apply {F G : LFPMorphism.{w} A B} (α : Hom₂ F G) :
    hom₂EquivInvApp F G α = α.invApp := rfl

@[simp, grind =] theorem hom₂EquivInvApp_symm_apply_app {F G : LFPMorphism.{w} A B}
    (β : G.invImage ⟶ F.invImage) :
    ((hom₂EquivInvApp F G).symm β).app = conjugateEquiv F.adj G.adj β := rfl

/-- Category structure on `LFPMorphism.{w} A B` with `Hom₂` as morphisms. -/
instance instCategory : Category (LFPMorphism.{w} A B) where
  Hom := Hom₂
  id F := ⟨𝟙 F.dirImage⟩
  comp α β := ⟨α.app ≫ β.app⟩
  id_comp _ := Hom₂.ext (Category.id_comp _)
  comp_id _ := Hom₂.ext (Category.comp_id _)
  assoc _ _ _ := Hom₂.ext (Category.assoc _ _ _)

@[simp, grind =] theorem hom₂_id_app (F : LFPMorphism.{w} A B) :
    (𝟙 F : F ⟶ F).app = 𝟙 F.dirImage := rfl
@[simp, grind =] theorem hom₂_comp_app {F G H : LFPMorphism.{w} A B} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).app = α.app ≫ β.app := rfl

@[ext] theorem hom_ext {F G : LFPMorphism.{w} A B} {α β : F ⟶ G} (h : α.app = β.app) : α = β :=
  Hom₂.ext h

@[simp, grind =] theorem Hom₂.invApp_id (F : LFPMorphism.{w} A B) :
    (𝟙 F : F ⟶ F).invApp = 𝟙 F.invImage := conjugateEquiv_symm_id F.adj
@[simp, grind =] theorem Hom₂.invApp_comp {F G H : LFPMorphism.{w} A B} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).invApp = β.invApp ≫ α.invApp :=
  (conjugateEquiv_symm_comp F.adj G.adj H.adj α.app β.app).symm

/-- Construct a 2-isomorphism `F ≅ G` from `F.dirImage ≅ G.dirImage`. -/
@[simps] def isoMk {F G : LFPMorphism.{w} A B} (e : F.dirImage ≅ G.dirImage) : F ≅ G where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

/-- Extract `F.dirImage ≅ G.dirImage` from `F ≅ G`. -/
@[simps] def dirImageIso {F G : LFPMorphism.{w} A B} (e : F ≅ G) : F.dirImage ≅ G.dirImage where
  hom := e.hom.app
  inv := e.inv.app
  hom_inv_id := congrArg Hom₂.app e.hom_inv_id
  inv_hom_id := congrArg Hom₂.app e.inv_hom_id

end Basic

section ConcreteWitness

/-- Constant-terminal LFP endomorphism of `Type 0`, with left adjoint sending every type to
`Empty` and right adjoint sending every type to `PUnit.{1}`. -/
def constTerminalType : LFPMorphism.{0} (Type 0) (Type 0) where
  invImage := (Functor.const (Type 0)).obj Empty
  dirImage := (Functor.const (Type 0)).obj PUnit.{1}
  adj :=
    { unit := { app X := TypeCat.ofHom (fun _ : X ↦ PUnit.unit) }
      counit := { app Y := TypeCat.ofHom (Empty.elim : Empty → Y) }
      left_triangle_components _ := by ext x; exact x.elim
      right_triangle_components _ := by ext x; cases x; rfl }
  isFinitelyAccessible_dirImage := by
    have : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0; infer_instance

/-- Definitional formula for `LFPMorphism.constTerminalType.dirImage`. -/
theorem constTerminalType_def :
    constTerminalType.dirImage = (Functor.const (Type 0)).obj PUnit.{1} := rfl

/-- `LFPMorphism.id (Type 0)` and `LFPMorphism.constTerminalType` are distinct LFP morphisms
because their direct images evaluate to `Empty` and `PUnit.{1}` at `Empty`. -/
theorem id_ne_constTerminalType :
    LFPMorphism.id.{0} (Type 0) ≠ LFPMorphism.constTerminalType := by
  intro h
  have hemp : Empty = PUnit.{1} := congrArg (fun F ↦ F.dirImage.obj Empty) h
  exact Empty.elim (cast hemp.symm PUnit.unit)

/-- `LFPMorphism.{0} (Type 0) (Type 0)` has at least two distinct morphisms. -/
instance instNontrivialType : Nontrivial (LFPMorphism.{0} (Type 0) (Type 0)) :=
  ⟨⟨LFPMorphism.id.{0} (Type 0), LFPMorphism.constTerminalType, id_ne_constTerminalType⟩⟩

end ConcreteWitness

end LFPMorphism

/-! ### 3. Bundled bicategory `LFPCat` and forgetful pseudofunctor to `Cat` -/

/-- Bundled object type of locally finitely presentable categories relative to cardinal universe
`w`, morphism universe `v`, and object universe `u`. -/
@[pp_with_univ]
structure LFPCat.{w, v, u} where
  /-- Underlying carrier type of the locally finitely presentable category. -/
  carrier : Type u
  /-- Category structure on `carrier`. -/
  [str : Category.{v} carrier]
  /-- Local finite presentability of `carrier` relative to `w`. -/
  [isLFP : IsLocallyFinitelyPresentable.{w} carrier]

namespace LFPCat

section Bicategory

universe w v u

instance instCoeSort : CoeSort (LFPCat.{w, v, u}) (Type u) := ⟨LFPCat.carrier⟩

/-- Category structure on the carrier of an object of `LFPCat`. -/
instance instCategory (X : LFPCat.{w, v, u}) : Category.{v} (LFPCat.carrier X) := X.str

/-- Local finite presentability of the carrier of an object of `LFPCat`. -/
instance instIsLocallyFinitelyPresentable (X : LFPCat.{w, v, u}) :
    IsLocallyFinitelyPresentable.{w} (LFPCat.carrier X) := X.isLFP

/-- Bundle a category `C` equipped with `[IsLocallyFinitelyPresentable.{w} C]` as an object of
`LFPCat.{w, v, u}`. -/
def of (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C] : LFPCat.{w, v, u} :=
  ⟨C⟩

/-- Definitional expansion of `LFPCat.of`. -/
theorem of_def (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C] :
    LFPCat.of.{w} C = ⟨C⟩ := rfl

@[simp, grind =] theorem coe_of (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{w} C] : (LFPCat.of.{w} C : Type u) = C := rfl

/-- Bicategory structure on `LFPCat.{w, v, u}` with `LFPMorphism.{w} X Y` as 1-morphisms and
natural transformations `F.dirImage ⟶ G.dirImage` as 2-morphisms. -/
instance instBicategory : Bicategory.{max v u, max v u} (LFPCat.{w, v, u}) where
  Hom X Y := LFPMorphism.{w} X Y
  id X := LFPMorphism.id X
  comp F G := F.comp G
  homCategory _ _ := inferInstance
  whiskerLeft {_ _ _} F {_ _} η := ⟨Functor.whiskerLeft F.dirImage η.app⟩
  whiskerRight {_ _ _} {_ _} η H := ⟨Functor.whiskerRight η.app H.dirImage⟩
  associator F G H := LFPMorphism.isoMk (Functor.associator F.dirImage G.dirImage H.dirImage)
  leftUnitor F := LFPMorphism.isoMk (Functor.leftUnitor F.dirImage)
  rightUnitor F := LFPMorphism.isoMk (Functor.rightUnitor F.dirImage)
  whiskerLeft_id := by intros; ext; rfl
  whiskerLeft_comp := by intros; ext; rfl
  id_whiskerLeft := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  comp_whiskerLeft := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  id_whiskerRight := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  comp_whiskerRight := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  whiskerRight_id := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  whiskerRight_comp := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  whisker_assoc := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  whisker_exchange := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  pentagon := by intros; ext; dsimp [LFPMorphism.isoMk]; simp
  triangle := by intros; ext; dsimp [LFPMorphism.isoMk]; simp

@[simp, grind =] theorem id_dirImage (X : LFPCat.{w, v, u}) : (𝟙 X : X ⟶ X).dirImage = 𝟭 X := rfl
@[simp, grind =] theorem id_invImage (X : LFPCat.{w, v, u}) : (𝟙 X : X ⟶ X).invImage = 𝟭 X := rfl

@[simp, grind =] theorem comp_dirImage {X Y Z : LFPCat.{w, v, u}} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).dirImage = F.dirImage ⋙ G.dirImage := rfl
@[simp, grind =] theorem comp_invImage {X Y Z : LFPCat.{w, v, u}} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).invImage = G.invImage ⋙ F.invImage := rfl

@[simp, grind =] theorem whiskerLeft_app {X Y Z : LFPCat.{w, v, u}} (F : X ⟶ Y) {G H : Y ⟶ Z}
    (η : G ⟶ H) : (F ◁ η).app = Functor.whiskerLeft F.dirImage η.app := rfl
@[simp, grind =] theorem whiskerRight_app {X Y Z : LFPCat.{w, v, u}} {F G : X ⟶ Y} (η : F ⟶ G)
    (H : Y ⟶ Z) : (η ▷ H).app = Functor.whiskerRight η.app H.dirImage := rfl

@[simp, grind =] theorem associator_hom_app {W X Y Z : LFPCat.{w, v, u}} (F : W ⟶ X) (G : X ⟶ Y)
    (H : Y ⟶ Z) : (α_ F G H).hom.app = (Functor.associator F.dirImage G.dirImage H.dirImage).hom :=
  rfl
@[simp, grind =] theorem associator_inv_app {W X Y Z : LFPCat.{w, v, u}} (F : W ⟶ X) (G : X ⟶ Y)
    (H : Y ⟶ Z) : (α_ F G H).inv.app = (Functor.associator F.dirImage G.dirImage H.dirImage).inv :=
  rfl

@[simp, grind =] theorem leftUnitor_hom_app {X Y : LFPCat.{w, v, u}} (F : X ⟶ Y) :
    (λ_ F).hom.app = (Functor.leftUnitor F.dirImage).hom := rfl
@[simp, grind =] theorem leftUnitor_inv_app {X Y : LFPCat.{w, v, u}} (F : X ⟶ Y) :
    (λ_ F).inv.app = (Functor.leftUnitor F.dirImage).inv := rfl
@[simp, grind =] theorem rightUnitor_hom_app {X Y : LFPCat.{w, v, u}} (F : X ⟶ Y) :
    (ρ_ F).hom.app = (Functor.rightUnitor F.dirImage).hom := rfl
@[simp, grind =] theorem rightUnitor_inv_app {X Y : LFPCat.{w, v, u}} (F : X ⟶ Y) :
    (ρ_ F).inv.app = (Functor.rightUnitor F.dirImage).inv := rfl

/-- Forgetful pseudofunctor `LFPCat.{w, v, u} ⥤ᵖ Cat.{v, u}` sending each locally finitely
presentable category `X` to `Cat.of X`, each 1-morphism `F` to `F.dirImage.toCatHom`, and each
2-morphism `α` to `Cat.Hom₂.ofNatTrans α.app`. -/
def forgetToCat : LFPCat.{w, v, u} ⥤ᵖ Cat.{v, u} where
  obj X := Cat.of X
  map F := F.dirImage.toCatHom
  map₂ α := Cat.Hom₂.ofNatTrans α.app
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId X := Iso.refl (𝟙 (Cat.of X))
  mapComp F G := Iso.refl (F.dirImage.toCatHom ≫ G.dirImage.toCatHom)
  map₂_whisker_left := by intros; apply Cat.Hom₂.ext; ext; simp
  map₂_whisker_right := by intros; apply Cat.Hom₂.ext; ext; simp
  map₂_associator := by intros; apply Cat.Hom₂.ext; ext; simp
  map₂_left_unitor := by intros; apply Cat.Hom₂.ext; ext; simp
  map₂_right_unitor := by intros; apply Cat.Hom₂.ext; ext; simp

/-- Definitional expansion of `LFPCat.forgetToCat` on objects, 1-morphisms, and 2-morphisms. -/
theorem forgetToCat_def (X Y : LFPCat.{w, v, u}) (F G : X ⟶ Y) (α : F ⟶ G) :
    forgetToCat.obj X = Cat.of X ∧
      forgetToCat.map F = F.dirImage.toCatHom ∧
      forgetToCat.map₂ α = Cat.Hom₂.ofNatTrans α.app := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem forgetToCat_obj (X : LFPCat.{w, v, u}) :
    forgetToCat.obj X = Cat.of X := rfl
@[simp, grind =] theorem forgetToCat_map {X Y : LFPCat.{w, v, u}} (F : X ⟶ Y) :
    forgetToCat.map F = F.dirImage.toCatHom := rfl
@[simp, grind =] theorem forgetToCat_map₂ {X Y : LFPCat.{w, v, u}} {F G : X ⟶ Y} (α : F ⟶ G) :
    forgetToCat.map₂ α = Cat.Hom₂.ofNatTrans α.app := rfl

/-- `LFPCat.forgetToCat` is locally fully faithful on 2-cells: for any `X, Y : LFPCat.{w, v, u}`,
the hom-functor `forgetToCat.mapFunctor X Y` is canonically fully faithful. -/
def fullyFaithfulForgetToCatMapFunctor (X Y : LFPCat.{w, v, u}) :
    (forgetToCat.mapFunctor X Y).FullyFaithful where
  preimage η := ⟨η.toNatTrans⟩

/-- `forgetToCat.mapFunctor X Y` is faithful on 2-cells. -/
instance instFaithfulForgetToCatMapFunctor (X Y : LFPCat.{w, v, u}) :
    (forgetToCat.mapFunctor X Y).Faithful :=
  (fullyFaithfulForgetToCatMapFunctor X Y).faithful

/-- `forgetToCat.mapFunctor X Y` is full on 2-cells. -/
instance instFullForgetToCatMapFunctor (X Y : LFPCat.{w, v, u}) :
    (forgetToCat.mapFunctor X Y).Full :=
  (fullyFaithfulForgetToCatMapFunctor X Y).full

end Bicategory

section Inhabitation

universe u

/-- `Type u` bundled as an object of `LFPCat.{u, u, u + 1}`. -/
def typeObj : LFPCat.{u, u, u + 1} := LFPCat.of.{u} (Type u)

/-- Any small-diagram functor category `C ⥤ Type u` bundled as an object of
`LFPCat.{u, u, u + 1}`. -/
def functorTypeObj (C : Type u) [SmallCategory C] : LFPCat.{u, u, u + 1} :=
  LFPCat.of.{u} (C ⥤ Type u)

instance instInhabited : Inhabited (LFPCat.{u, u, u + 1}) := ⟨typeObj⟩

private def terminalSeparatesProp (C : Type 1) [Category.{0} C] : Prop :=
  ∀ (T : C) (_ : IsTerminal T) {A B : C} (f g : A ⟶ B),
    (∀ x : T ⟶ A, x ≫ f = x ≫ g) → f = g

private lemma terminalSeparatesProp_type0 : terminalSeparatesProp (Type 0) := by
  intro T hT A B f g hsep
  have t₀ : T := (hT.from PUnit.{1}) PUnit.unit
  ext a
  exact congrArg (fun k : T ⟶ B ↦ k t₀) (hsep (TypeCat.ofHom (fun _ : T ↦ a)))

private lemma not_terminalSeparatesProp_parallelPair :
    ¬ terminalSeparatesProp (WalkingParallelPair ⥤ Type 0) := by
  intro hsep
  let G : WalkingParallelPair ⥤ Type 0 :=
    parallelPair (TypeCat.ofHom (Empty.elim : Empty → Bool)) (TypeCat.ofHom Empty.elim)
  let τ : G ⟶ G :=
    { app := fun | .zero => 𝟙 Empty | .one => TypeCat.ofHom Bool.not
      naturality := fun
        | .zero, .zero, .id .zero => rfl
        | .one, .one, .id .one => rfl
        | .zero, .one, .left | .zero, .one, .right => by ext x; exact x.elim }
  let T : WalkingParallelPair ⥤ Type 0 := (Functor.const WalkingParallelPair).obj PUnit.{1}
  have hT : IsTerminal T :=
    IsTerminal.ofUniqueHom (fun _ ↦ { app _ := TypeCat.ofHom (fun _ ↦ PUnit.unit) })
      (fun _ m ↦ by ext j x; cases m.app j x; rfl)
  have heq : (𝟙 G : G ⟶ G) = τ :=
    hsep T hT (𝟙 G) τ (fun x ↦ Empty.elim (x.app .zero PUnit.unit))
  have htrue : (𝟙 G : G ⟶ G).app .one true = τ.app .one true :=
    congrArg (fun η : G ⟶ G ↦ η.app .one true) heq
  change true = false at htrue; nomatch htrue

/-- `LFPCat.of (Type 0)` and `LFPCat.of (WalkingParallelPair ⥤ Type 0)` are distinct objects of
`LFPCat.{0, 0, 1}` because terminal objects separate morphisms in `Type 0` whereas the graph with
no vertices and two edges has distinct automorphisms and no morphisms from the terminal graph. -/
theorem typeObj_ne_parallelPairFunctorTypeObj :
    LFPCat.of.{0} (Type 0) ≠ LFPCat.of.{0} (WalkingParallelPair ⥤ Type 0) := by
  intro h
  have hType : @terminalSeparatesProp (LFPCat.of.{0} (Type 0)).carrier
      (LFPCat.of.{0} (Type 0)).str := terminalSeparatesProp_type0
  have hGraph : @terminalSeparatesProp
      (LFPCat.of.{0} (WalkingParallelPair ⥤ Type 0)).carrier
      (LFPCat.of.{0} (WalkingParallelPair ⥤ Type 0)).str := h ▸ hType
  exact not_terminalSeparatesProp_parallelPair hGraph

/-- `LFPCat.{0, 0, 1}` is nontrivial. -/
instance instNontrivial : Nontrivial (LFPCat.{0, 0, 1}) :=
  ⟨⟨LFPCat.of.{0} (Type 0), LFPCat.of.{0} (WalkingParallelPair ⥤ Type 0),
    typeObj_ne_parallelPairFunctorTypeObj⟩⟩

end Inhabitation

end LFPCat

/-! ### 4. Coslice left adjoints and LFP functoriality (Propositions 2.13 and 2.15) -/

namespace Under

section CoprodLeftAdjoint

universe w v u

variable {B_cat : Type u} [Category.{v} B_cat]

/-- Explicit left adjoint `cod^* : B_cat ⥤ Under B` to the coslice codomain projection
`Under.forget B`, sending `C` to `coprod.inl : B ⟶ B ⨿ C` and `f : C₁ ⟶ C₂` to
`coprod.map (𝟙 B) f`. -/
@[simps, implicit_reducible]
noncomputable def coprodLeftAdjoint [HasBinaryCoproducts B_cat] (B : B_cat) :
    B_cat ⥤ CategoryTheory.Under B where
  obj C := CategoryTheory.Under.mk (coprod.inl : B ⟶ B ⨿ C)
  map f := CategoryTheory.Under.homMk (coprod.map (𝟙 B) f)
    (by dsimp; rw [coprod.inl_map, Category.id_comp])
  map_id _ := CategoryTheory.Under.UnderMorphism.ext (by dsimp; apply coprod.hom_ext <;> simp)
  map_comp _ _ := CategoryTheory.Under.UnderMorphism.ext (by dsimp; apply coprod.hom_ext <;> simp)

/-- Definitional expansion of `Under.coprodLeftAdjoint`. -/
theorem coprodLeftAdjoint_def [HasBinaryCoproducts B_cat] (B : B_cat) :
    (Under.coprodLeftAdjoint B).obj =
      (fun C ↦ CategoryTheory.Under.mk (coprod.inl : B ⟶ B ⨿ C)) := rfl

/-- Explicit adjunction `Under.coprodLeftAdjoint B ⊣ Under.forget B` between binary-coproduct
cobase-change and the coslice codomain functor. -/
noncomputable def coprodForgetAdj [HasBinaryCoproducts B_cat] (B : B_cat) :
    Under.coprodLeftAdjoint B ⊣ CategoryTheory.Under.forget B where
  unit :=
    { app C := coprod.inr
      naturality _ _ f := (coprod.inr_map (𝟙 B) f).symm }
  counit :=
    { app x := CategoryTheory.Under.homMk
        (U := (Under.coprodLeftAdjoint B).obj x.right) (V := x)
        (coprod.desc x.hom (𝟙 x.right)) (coprod.inl_desc _ _)
      naturality _ _ φ := CategoryTheory.Under.UnderMorphism.ext (by
        dsimp
        apply coprod.hom_ext
        · simp [CategoryTheory.Under.w φ]
        · simp) }
  left_triangle_components _ :=
    CategoryTheory.Under.UnderMorphism.ext (by dsimp; apply coprod.hom_ext <;> simp)
  right_triangle_components x := coprod.inr_desc x.hom (𝟙 x.right)

/-- Definitional expansion of `Under.coprodForgetAdj` on unit and counit components. -/
theorem coprodForgetAdj_def [HasBinaryCoproducts B_cat] (B C : B_cat)
    (x : CategoryTheory.Under B) :
    (Under.coprodForgetAdj B).unit.app C = (coprod.inr : C ⟶ B ⨿ C) ∧
      ((Under.coprodForgetAdj B).counit.app x).right = coprod.desc x.hom (𝟙 x.right) := ⟨rfl, rfl⟩

@[simp, grind =] theorem coprodForgetAdj_unit_app [HasBinaryCoproducts B_cat] (B C : B_cat) :
    (Under.coprodForgetAdj B).unit.app C = (coprod.inr : C ⟶ B ⨿ C) := rfl
@[simp, grind =] theorem coprodForgetAdj_counit_app_right [HasBinaryCoproducts B_cat] (B : B_cat)
    (x : CategoryTheory.Under B) :
    ((Under.coprodForgetAdj B).counit.app x).right = coprod.desc x.hom (𝟙 x.right) := rfl

/-- Direct pushout square exhibiting `((Under.coprodLeftAdjoint B).obj K).hom : B ⟶ B ⨿ K` as the
pushout of `initial.to K : ⊥_ B_cat ⟶ K` along `initial.to B : ⊥_ B_cat ⟶ B`. -/
theorem isPushout_coprodLeftAdjoint [HasInitial B_cat] [HasBinaryCoproducts B_cat] (B K : B_cat) :
    IsPushout (initial.to K) (initial.to B) coprod.inr ((Under.coprodLeftAdjoint B).obj K).hom :=
  IsPushout.of_isColimit_binaryCofan_of_isInitial (coprodIsCoprod B K) initialIsInitial

/-- The coslice codomain functor `Under.forget B : Under B ⥤ B_cat` is finitely accessible. -/
scoped instance isFinitelyAccessible_forget (B : B_cat) :
    (CategoryTheory.Under.forget B).IsFinitelyAccessible.{w} :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr
    (Under.preservesFilteredColimitsOfSize_forget B)

/-- The coslice codomain functor `Under.forget B : Under B ⥤ B_cat` packaged as a morphism of
locally finitely presentable categories (`Under.coprodLeftAdjoint B ⊣ Under.forget B`). -/
noncomputable def codLFPMorphism [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    LFPMorphism.{w} (CategoryTheory.Under B) B_cat :=
  let _ : HasBinaryCoproducts B_cat := hasBinaryCoproducts_of_isLocallyFinitelyPresentable.{w} B_cat
  { invImage := Under.coprodLeftAdjoint B
    dirImage := CategoryTheory.Under.forget B
    adj := Under.coprodForgetAdj B }

/-- Definitional expansion of `Under.codLFPMorphism`. -/
theorem codLFPMorphism_def [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    let _ : HasBinaryCoproducts B_cat :=
      hasBinaryCoproducts_of_isLocallyFinitelyPresentable.{w} B_cat
    (Under.codLFPMorphism.{w} B).invImage = Under.coprodLeftAdjoint B ∧
      (Under.codLFPMorphism.{w} B).dirImage = CategoryTheory.Under.forget B ∧
      (Under.codLFPMorphism.{w} B).adj = Under.coprodForgetAdj B := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem codLFPMorphism_dirImage [IsLocallyFinitelyPresentable.{w} B_cat]
    (B : B_cat) : (Under.codLFPMorphism.{w} B).dirImage = CategoryTheory.Under.forget B := rfl
@[simp, grind =] theorem codLFPMorphism_invImage [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasBinaryCoproducts B_cat] (B : B_cat) :
    (Under.codLFPMorphism.{w} B).invImage = Under.coprodLeftAdjoint B := rfl
@[simp, grind =] theorem codLFPMorphism_adj [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasBinaryCoproducts B_cat] (B : B_cat) :
    (Under.codLFPMorphism.{w} B).adj = Under.coprodForgetAdj B := rfl

end CoprodLeftAdjoint

section MapLFPMorphism

universe w v u

variable {B_cat : Type u} [Category.{v} B_cat]

/-- `Under.map f : Under B₂ ⥤ Under B₁` is finitely accessible relative to any universe `w`. -/
scoped instance isFinitelyAccessible_map {B₁ B₂ : B_cat} (f : B₁ ⟶ B₂) :
    (CategoryTheory.Under.map f).IsFinitelyAccessible.{w} :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr
    (Under.preservesFilteredColimitsOfSize_map f)

/-- For any morphism `f : B₁ ⟶ B₂` in a locally finitely presentable category `B_cat`, the adjoint
pair `Under.pushout f ⊣ Under.map f` defines a morphism `LFPMorphism.{w} (Under B₂) (Under B₁)`. -/
noncomputable def mapLFPMorphism [IsLocallyFinitelyPresentable.{w} B_cat] {B₁ B₂ : B_cat}
    (f : B₁ ⟶ B₂) : LFPMorphism.{w} (CategoryTheory.Under B₂) (CategoryTheory.Under B₁) :=
  let _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  { invImage := CategoryTheory.Under.pushout f
    dirImage := CategoryTheory.Under.map f
    adj := CategoryTheory.Under.mapPushoutAdj f }

/-- Definitional expansion of `Under.mapLFPMorphism`. -/
theorem mapLFPMorphism_def [IsLocallyFinitelyPresentable.{w} B_cat] {B₁ B₂ : B_cat}
    (f : B₁ ⟶ B₂) :
    let _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
    (Under.mapLFPMorphism.{w} f).invImage = CategoryTheory.Under.pushout f ∧
      (Under.mapLFPMorphism.{w} f).dirImage = CategoryTheory.Under.map f ∧
      (Under.mapLFPMorphism.{w} f).adj = CategoryTheory.Under.mapPushoutAdj f := ⟨rfl, rfl, rfl⟩

@[simp, grind =] theorem mapLFPMorphism_dirImage [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (f : B₁ ⟶ B₂) :
    (Under.mapLFPMorphism.{w} f).dirImage = CategoryTheory.Under.map f := rfl
@[simp, grind =] theorem mapLFPMorphism_invImage [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (f : B₁ ⟶ B₂) [HasPushoutsAlong f] :
    (Under.mapLFPMorphism.{w} f).invImage = CategoryTheory.Under.pushout f := rfl
@[simp, grind =] theorem mapLFPMorphism_adj [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (f : B₁ ⟶ B₂) [HasPushoutsAlong f] :
    (Under.mapLFPMorphism.{w} f).adj = CategoryTheory.Under.mapPushoutAdj f := rfl

/-- Strict commutation of direct-image functors for the coslice triangle over `B_cat`:
`(Under.mapLFPMorphism f).dirImage ⋙ (Under.codLFPMorphism B₁).dirImage =
(Under.codLFPMorphism B₂).dirImage`. -/
@[grind =] theorem mapLFPMorphism_dirImage_comp_codLFPMorphism_dirImage
    [IsLocallyFinitelyPresentable.{w} B_cat] {B₁ B₂ : B_cat} (f : B₁ ⟶ B₂) :
    (Under.mapLFPMorphism.{w} f).dirImage ⋙ (Under.codLFPMorphism.{w} B₁).dirImage =
      (Under.codLFPMorphism.{w} B₂).dirImage := rfl

/-- Canonical 2-isomorphism `(Under.mapLFPMorphism f).comp (Under.codLFPMorphism B₁) ≅
Under.codLFPMorphism B₂` in `LFPMorphism.{w} (Under B₂) B_cat`. -/
noncomputable def mapCompCodLFPMorphismIso [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (f : B₁ ⟶ B₂) :
    (Under.mapLFPMorphism.{w} f).comp (Under.codLFPMorphism.{w} B₁) ≅
      Under.codLFPMorphism.{w} B₂ :=
  LFPMorphism.isoMk (Iso.refl (CategoryTheory.Under.forget B₂))

end MapLFPMorphism

end Under

end Papers.arxiv_2104_06537
