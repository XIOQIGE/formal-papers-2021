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

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Papers.arxiv_2104_06537.CosliceGenerator

/-!
# Lifting Finite Diagrams of Coslice Generators and Finite Colimit Closure

This module formalizes Lemma 2.8 and Corollary 2.9 of Section 2
(*Coslices of locally finitely presentable categories*, lines 923–1129) of Axel Osmond,
*On coslices and commas of locally finitely presentable categories* (`arXiv:2104.06537v1`), under
standard Lean axioms on canonical Mathlib and PaperLib carriers
(`CategoryTheory.IsLocallyFinitelyPresentable`, `CategoryTheory.IsFinitelyPresentable`,
`CategoryTheory.FinCategory`, `CategoryTheory.ObjectProperty`, `CategoryTheory.IsPushout`, and
`CategoryTheory.Under`).

## Mathematical overview

1. **Cobase-change functors on coslice generators**: Because `Under.cosliceGeneratorProp` is stable
   under cobase change (`Under.cosliceGeneratorProp_pushout`), any morphism `b : B₁ ⟶ B₂` in a
   locally finitely presentable category induces `Under.cosliceGeneratorPushout b :
   Under.CosliceGenerator B₁ ⥤ Under.CosliceGenerator B₂` together with pseudofunctorial coherence
   isomorphisms `Under.cosliceGeneratorPushoutIdIso` and `Under.cosliceGeneratorPushoutCompIso`.
2. **Lifting finite diagrams in the coslice generator**: Every finite diagram
   `F : I ⥤ Under.CosliceGenerator B` lifts along some `a : K ⟶ B` from a finitely presentable
   object `K` to a diagram `F_bar : I ⥤ Under.CosliceGenerator K` with
   `F_bar ⋙ Under.cosliceGeneratorPushout a ≅ F` (`Under.exists_lift_finCategory_cosliceGenerator`,
   together with explicit specializations to finite discrete diagrams and parallel pairs, and the
   pushout-square characterization of all transition morphisms).
3. **Closure under finite colimits**: Over a finitely presentable base `K`, every generator object
   has finitely presentable codomain (`Under.isFinitelyPresentable_right_of_cosliceGeneratorProp`),
   so finite colimits in `Under K` preserve `Under.cosliceGeneratorProp K`. Pushing out along
   `a : K ⟶ B` via left adjointness of `CategoryTheory.Under.pushout a` shows that
   `Under.cosliceGeneratorProp B` is closed under all finite colimits in `Under B`, making
   `Under.CosliceGenerator B` finitely cocomplete with finite-colimit-preserving inclusion.

## Main declarations

- **Cobase change on coslice generators**:
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorPushout`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorPushout_def`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorPushout_comp_ι`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorPushout_obj_obj`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorPushout_map_hom`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorPushoutIdIso`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorPushoutCompIso`.
- **Finite-diagram lifting**:
  `Papers.arxiv_2104_06537.Under.isFinitelyPresentable_right_of_cosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_iff_isFinitelyPresentable_right`,
  `Papers.arxiv_2104_06537.Under.isPushout_of_cosliceGeneratorPushout_iso`,
  `Papers.arxiv_2104_06537.Under.exists_lift_discrete_cosliceGenerator`,
  `Papers.arxiv_2104_06537.Under.exists_lift_finCategory_cosliceGenerator`,
  `Papers.arxiv_2104_06537.Under.exists_lift_finCategory_cosliceGenerator_isPushout`,
  `Papers.arxiv_2104_06537.Under.exists_lift_parallelPair_cosliceGenerator`.
- **Closure under finite colimits**:
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_colimit_of_isFinitelyPresentable`,
  `Papers.arxiv_2104_06537.Under.exists_colimit_isPushout_of_finCategory`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_colimit_of_finCategory`,
  `Papers.arxiv_2104_06537.Under.instIsClosedUnderColimitsOfShapeCosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Under.instCreatesFiniteColimitsCosliceGeneratorι`,
  `Papers.arxiv_2104_06537.Under.instHasFiniteColimitsCosliceGenerator`,
  `Papers.arxiv_2104_06537.Under.instPreservesFiniteColimitsCosliceGeneratorι`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 2 (`CosliceLFP.tex`, lines 923–1129):
  - Lemma 2.8 (lines 925–1090):
    `Under.cosliceGeneratorPushout`, `Under.exists_lift_discrete_cosliceGenerator`,
    `Under.exists_lift_parallelPair_cosliceGenerator`,
    `Under.exists_lift_finCategory_cosliceGenerator`,
    `Under.isPushout_of_cosliceGeneratorPushout_iso`.
  - Corollary 2.9 (lines 1092–1129):
    `Under.cosliceGeneratorProp_colimit_of_isFinitelyPresentable`,
    `Under.exists_colimit_isPushout_of_finCategory`,
    `Under.cosliceGeneratorProp_colimit_of_finCategory`,
    `Under.instIsClosedUnderColimitsOfShapeCosliceGeneratorProp`,
    `Under.instHasFiniteColimitsCosliceGenerator`,
    `Under.instPreservesFiniteColimitsCosliceGeneratorι`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits

namespace Under

/-! ### 1. Cobase-change functor on coslice generators -/

section PushoutFunctor

universe w v u

variable {B_cat : Type u} [Category.{v} B_cat]

/-- Cobase-change functor `Under.CosliceGenerator B₁ ⥤ Under.CosliceGenerator B₂` along a morphism
`b : B₁ ⟶ B₂` in a locally finitely presentable category, induced by `CategoryTheory.Under.pushout`
via `ObjectProperty.lift` and `Under.cosliceGeneratorProp_pushout`. -/
@[pp_with_univ]
noncomputable def cosliceGeneratorPushout [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (b : B₁ ⟶ B₂) :
    Under.CosliceGenerator.{w} B₁ ⥤ Under.CosliceGenerator.{w} B₂ :=
  let _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  (Under.cosliceGeneratorProp.{w} B₂).lift
    ((Under.cosliceGeneratorProp.{w} B₁).ι ⋙ CategoryTheory.Under.pushout b)
    (fun x ↦ Under.cosliceGeneratorProp_pushout b x.property)

/-- Definitional characterization of `Under.cosliceGeneratorPushout` as an `ObjectProperty.lift` of
`CategoryTheory.Under.pushout b`. -/
theorem cosliceGeneratorPushout_def [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (b : B₁ ⟶ B₂) [HasPushoutsAlong b] :
    Under.cosliceGeneratorPushout.{w} b =
      (Under.cosliceGeneratorProp.{w} B₂).lift
        ((Under.cosliceGeneratorProp.{w} B₁).ι ⋙ CategoryTheory.Under.pushout b)
        (fun x ↦ Under.cosliceGeneratorProp_pushout b x.property) := by
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  rfl

/-- `Under.cosliceGeneratorPushout b` commutes strictly with the full-subcategory inclusions into
`CategoryTheory.Under`. -/
@[simp, grind =] theorem cosliceGeneratorPushout_comp_ι [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (b : B₁ ⟶ B₂) [HasPushoutsAlong b] :
    Under.cosliceGeneratorPushout.{w} b ⋙ (Under.cosliceGeneratorProp.{w} B₂).ι =
      (Under.cosliceGeneratorProp.{w} B₁).ι ⋙ CategoryTheory.Under.pushout b := rfl

/-- Underlying coslice object of `(Under.cosliceGeneratorPushout b).obj x`. -/
@[simp, grind =] theorem cosliceGeneratorPushout_obj_obj [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (b : B₁ ⟶ B₂) [HasPushoutsAlong b] (x : Under.CosliceGenerator.{w} B₁) :
    ((Under.cosliceGeneratorPushout.{w} b).obj x).obj =
      (CategoryTheory.Under.pushout b).obj x.obj := rfl

/-- Underlying coslice morphism of `(Under.cosliceGeneratorPushout b).map f`. -/
@[simp, grind =] theorem cosliceGeneratorPushout_map_hom [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ : B_cat} (b : B₁ ⟶ B₂) [HasPushoutsAlong b]
    {x y : Under.CosliceGenerator.{w} B₁} (f : x ⟶ y) :
    ((Under.cosliceGeneratorPushout.{w} b).map f).hom =
      (CategoryTheory.Under.pushout b).map f.hom := rfl

/-- Identity coherence `Under.cosliceGeneratorPushout (𝟙 B) ≅ 𝟭 _` induced from
`CategoryTheory.Under.pushoutId` by full faithfulness of the generator inclusion. -/
noncomputable def cosliceGeneratorPushoutIdIso [IsLocallyFinitelyPresentable.{w} B_cat]
    (B : B_cat) :
    Under.cosliceGeneratorPushout.{w} (𝟙 B) ≅ 𝟭 (Under.CosliceGenerator.{w} B) :=
  NatIso.ofComponents
    (fun x ↦ (Under.cosliceGeneratorProp.{w} B).fullyFaithfulι.preimageIso
      (CategoryTheory.Under.pushoutId.app x.obj))
    (fun f ↦ (Under.cosliceGeneratorProp.{w} B).hom_ext
      (CategoryTheory.Under.pushoutId.hom.naturality f.hom))

/-- Composition coherence `Under.cosliceGeneratorPushout (b₁ ≫ b₂) ≅
Under.cosliceGeneratorPushout b₁ ⋙ Under.cosliceGeneratorPushout b₂` induced from
`CategoryTheory.Under.pushoutComp` by full faithfulness of the generator inclusion. -/
noncomputable def cosliceGeneratorPushoutCompIso [IsLocallyFinitelyPresentable.{w} B_cat]
    {B₁ B₂ B₃ : B_cat} (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃) :
    Under.cosliceGeneratorPushout.{w} (b₁ ≫ b₂) ≅
      Under.cosliceGeneratorPushout.{w} b₁ ⋙ Under.cosliceGeneratorPushout.{w} b₂ :=
  let _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  NatIso.ofComponents
    (fun x ↦ (Under.cosliceGeneratorProp.{w} B₃).fullyFaithfulι.preimageIso
      ((CategoryTheory.Under.pushoutComp b₁ b₂).app x.obj))
    (fun f ↦ (Under.cosliceGeneratorProp.{w} B₃).hom_ext
      ((CategoryTheory.Under.pushoutComp b₁ b₂).hom.naturality f.hom))

/-- Forward component of `Under.cosliceGeneratorPushoutIdIso` on underlying coslice morphisms. -/
@[simp, grind =] theorem cosliceGeneratorPushoutIdIso_hom_app_hom
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) (x : Under.CosliceGenerator.{w} B) :
    ((Under.cosliceGeneratorPushoutIdIso.{w} B).hom.app x).hom =
      CategoryTheory.Under.pushoutId.hom.app x.obj := rfl

/-- Inverse component of `Under.cosliceGeneratorPushoutIdIso` on underlying coslice morphisms. -/
@[simp, grind =] theorem cosliceGeneratorPushoutIdIso_inv_app_hom
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) (x : Under.CosliceGenerator.{w} B) :
    ((Under.cosliceGeneratorPushoutIdIso.{w} B).inv.app x).hom =
      CategoryTheory.Under.pushoutId.inv.app x.obj := rfl

/-- Forward component of `Under.cosliceGeneratorPushoutCompIso` on underlying coslice morphisms. -/
@[simp, grind =] theorem cosliceGeneratorPushoutCompIso_hom_app_hom
    [IsLocallyFinitelyPresentable.{w} B_cat] {B₁ B₂ B₃ : B_cat} (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃)
    [HasPushoutsAlong b₁] [HasPushoutsAlong b₂] (x : Under.CosliceGenerator.{w} B₁) :
    ((Under.cosliceGeneratorPushoutCompIso.{w} b₁ b₂).hom.app x).hom =
      (CategoryTheory.Under.pushoutComp b₁ b₂).hom.app x.obj := rfl

/-- Inverse component of `Under.cosliceGeneratorPushoutCompIso` on underlying coslice morphisms. -/
@[simp, grind =] theorem cosliceGeneratorPushoutCompIso_inv_app_hom
    [IsLocallyFinitelyPresentable.{w} B_cat] {B₁ B₂ B₃ : B_cat} (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃)
    [HasPushoutsAlong b₁] [HasPushoutsAlong b₂] (x : Under.CosliceGenerator.{w} B₁) :
    ((Under.cosliceGeneratorPushoutCompIso.{w} b₁ b₂).inv.app x).hom =
      (CategoryTheory.Under.pushoutComp b₁ b₂).inv.app x.obj := rfl

end PushoutFunctor

/-! ### 2. Lifting finite diagrams in the coslice generator -/

section DiagramLifting

universe w u' v u

variable {B_cat : Type u} [Category.{v} B_cat]

/-- Over a finitely presentable base `K`, every object `y : Under K` in
`Under.cosliceGeneratorProp K` has finitely presentable codomain `y.right`. -/
theorem isFinitelyPresentable_right_of_cosliceGeneratorProp
    [IsLocallyFinitelyPresentable.{w} B_cat] {K : B_cat} [hK : IsFinitelyPresentable.{w} K]
    {y : CategoryTheory.Under K} (hy : Under.cosliceGeneratorProp.{w} K y) :
    IsFinitelyPresentable.{w} y.right := by
  rcases hy with ⟨L, L', hL, hL', k, a, a', hpo⟩
  exact isFinitelyPresentable_of_isPushout hpo hL hL' hK

/-- Over a finitely presentable base `K`, an object `y : Under K` belongs to
`Under.cosliceGeneratorProp K` if and only if its codomain `y.right` is finitely presentable. -/
theorem cosliceGeneratorProp_iff_isFinitelyPresentable_right
    [IsLocallyFinitelyPresentable.{w} B_cat] {K : B_cat} [hK : IsFinitelyPresentable.{w} K]
    (y : CategoryTheory.Under K) :
    Under.cosliceGeneratorProp.{w} K y ↔ IsFinitelyPresentable.{w} y.right :=
  ⟨Under.isFinitelyPresentable_right_of_cosliceGeneratorProp,
    fun hy ↦ ⟨K, y.right, hK, hy, y.hom, 𝟙 K, 𝟙 y.right, IsPushout.id_vert y.hom⟩⟩

private lemma isPushout_pushout_map_right {K B : B_cat} (a : K ⟶ B) [HasPushoutsAlong a]
    {x y : CategoryTheory.Under K} (φ : x ⟶ y) :
    IsPushout φ.right (pushout.inl x.hom a) (pushout.inl y.hom a)
      ((CategoryTheory.Under.pushout a).map φ).right := by
  suffices ∀ (f : pushout x.hom a ⟶ pushout y.hom a),
      φ.right ≫ pushout.inl y.hom a = pushout.inl x.hom a ≫ f →
      pushout.inr x.hom a ≫ f = pushout.inr y.hom a →
      IsPushout φ.right (pushout.inl x.hom a) (pushout.inl y.hom a) f by
    exact this ((CategoryTheory.Under.pushout a).map φ).right
      (pushout.inl_desc (φ.right ≫ pushout.inl y.hom a) (pushout.inr y.hom a)
        (by simp [← pushout.condition])).symm
      (CategoryTheory.Under.w ((CategoryTheory.Under.pushout a).map φ))
  intro f hsq hbot
  have houter : IsPushout (x.hom ≫ φ.right) a (pushout.inl y.hom a) (pushout.inr x.hom a ≫ f) := by
    rw [CategoryTheory.Under.w φ, hbot]
    exact IsPushout.of_hasPushout y.hom a
  exact houter.of_left hsq (IsPushout.of_hasPushout x.hom a)

private lemma isPushout_of_cosliceGeneratorPushout_obj_iso
    [IsLocallyFinitelyPresentable.{w} B_cat] [HasPushouts B_cat]
    {K B : B_cat} (a : K ⟶ B) (x : Under.CosliceGenerator.{w} K)
    (xB : Under.CosliceGenerator.{w} B) (ex : (Under.cosliceGeneratorPushout.{w} a).obj x ≅ xB) :
    IsPushout x.obj.hom a (pushout.inl x.obj.hom a ≫ ex.hom.hom.right) xB.obj.hom := by
  let eR : pushout x.obj.hom a ≅ xB.obj.right :=
    ((Under.cosliceGeneratorProp.{w} B).ι ⋙ CategoryTheory.Under.forget B).mapIso ex
  have hw : pushout.inr x.obj.hom a ≫ eR.hom = xB.obj.hom := CategoryTheory.Under.w ex.hom.hom
  exact (IsPushout.of_hasPushout x.obj.hom a).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) eR (by simp) (by simp) (Category.id_comp _).symm
    (hw.trans (Category.id_comp _).symm)

/-- From any natural isomorphism `e : F_bar ⋙ Under.cosliceGeneratorPushout a ≅ F`, every object
and every transition morphism of `F` sits in a canonical pushout square under the corresponding
object and transition morphism of `F_bar`. -/
theorem isPushout_of_cosliceGeneratorPushout_iso [IsLocallyFinitelyPresentable.{w} B_cat]
    {K B : B_cat} {I : Type u'} [Category* I] {a : K ⟶ B}
    {F_bar : I ⥤ Under.CosliceGenerator.{w} K} {F : I ⥤ Under.CosliceGenerator.{w} B}
    (e : F_bar ⋙ Under.cosliceGeneratorPushout.{w} a ≅ F) :
    ∃ u : ∀ i : I, (F_bar.obj i).obj.right ⟶ (F.obj i).obj.right,
      (∀ i : I, IsPushout (F_bar.obj i).obj.hom a (u i) (F.obj i).obj.hom) ∧
        (∀ {i j : I} (d : i ⟶ j),
          IsPushout (F_bar.map d).hom.right (u i) (u j) (F.map d).hom.right) := by
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  let eRight : ∀ i : I, pushout (F_bar.obj i).obj.hom a ≅ (F.obj i).obj.right := fun i ↦
    ((Under.cosliceGeneratorProp.{w} B).ι ⋙ CategoryTheory.Under.forget B).mapIso (e.app i)
  refine ⟨fun i ↦ pushout.inl (F_bar.obj i).obj.hom a ≫ (eRight i).hom,
    ⟨fun i ↦ isPushout_of_cosliceGeneratorPushout_obj_iso a (F_bar.obj i) (F.obj i) (e.app i),
      fun {i j} d ↦ ?_⟩⟩
  exact (isPushout_pushout_map_right a (F_bar.map d).hom).of_iso
    (Iso.refl _) (Iso.refl _) (eRight i) (eRight j) (by simp) (by simp) (by simp)
    (congr($(e.hom.naturality d).hom.right))

private noncomputable def cosliceGeneratorPushoutFactorIso
    [IsLocallyFinitelyPresentable.{w} B_cat] {K K' B : B_cat}
    {b : K ⟶ K'} {a' : K' ⟶ B} {a : K ⟶ B} (hb : b ≫ a' = a) :
    Under.cosliceGeneratorPushout.{w} b ⋙ Under.cosliceGeneratorPushout.{w} a' ≅
      Under.cosliceGeneratorPushout.{w} a :=
  (Under.cosliceGeneratorPushoutCompIso.{w} b a').symm ≪≫ eqToIso (by subst hb; rfl)

private lemma inl_inl_cosliceGeneratorPushoutFactorIso
    [IsLocallyFinitelyPresentable.{w} B_cat] [HasPushouts B_cat]
    {K K' B : B_cat} {b : K ⟶ K'} {a' : K' ⟶ B} {a : K ⟶ B} (hb : b ≫ a' = a)
    (x : Under.CosliceGenerator.{w} K) :
    pushout.inl x.obj.hom b ≫
        pushout.inl ((CategoryTheory.Under.pushout b).obj x.obj).hom a' ≫
        ((cosliceGeneratorPushoutFactorIso.{w} hb).hom.app x).hom.right =
      pushout.inl x.obj.hom a := by
  subst hb
  let x' : CategoryTheory.Under K' := (CategoryTheory.Under.pushout b).obj x.obj
  let inl₂ : pushout x.obj.hom b ⟶ pushout x'.hom a' := pushout.inl x'.hom a'
  let pHom : pushout x.obj.hom (b ≫ a') ⟶ pushout x'.hom a' :=
    ((CategoryTheory.Under.pushoutComp b a').hom.app x.obj).right
  let pInv : pushout x'.hom a' ⟶ pushout x.obj.hom (b ≫ a') :=
    ((CategoryTheory.Under.pushoutComp b a').inv.app x.obj).right
  have hhom : pushout.inl x.obj.hom b ≫ inl₂ = pushout.inl x.obj.hom (b ≫ a') ≫ pHom := by
    let u₁ : x.obj.right ⟶ pushout x.obj.hom b :=
      ((CategoryTheory.Under.mapPushoutAdj b).unit.app x.obj).right
    let u₂ : pushout x.obj.hom b ⟶ pushout x'.hom a' :=
      ((CategoryTheory.Under.mapPushoutAdj a').unit.app x').right
    let u₃ : x.obj.right ⟶ pushout x.obj.hom (b ≫ a') :=
      ((CategoryTheory.Under.mapPushoutAdj (b ≫ a')).unit.app x.obj).right
    let r₂ : pushout x'.hom a' ⟶ pushout x'.hom a' :=
      ((CategoryTheory.Under.mapComp b a').inv.app
        ((CategoryTheory.Under.pushout b ⋙ CategoryTheory.Under.pushout a').obj x.obj)).right
    have hunit : (u₁ ≫ u₂) ≫ r₂ = u₃ ≫ pHom := by
      have h := congrArg CategoryTheory.Under.Hom.right <| unit_conjugateEquiv_symm
        ((CategoryTheory.Under.mapPushoutAdj b).comp (CategoryTheory.Under.mapPushoutAdj a'))
        (CategoryTheory.Under.mapPushoutAdj (b ≫ a'))
        (CategoryTheory.Under.mapComp b a').inv x.obj
      rw [CategoryTheory.Under.comp_right, CategoryTheory.Under.comp_right,
        Adjunction.comp_unit_app, CategoryTheory.Under.comp_right] at h
      simp only [CategoryTheory.Under.map_map_right] at h
      exact h
    have hu₁ : u₁ = pushout.inl x.obj.hom b :=
      congrArg CategoryTheory.Under.Hom.right
        (show (CategoryTheory.Under.mapPushoutAdj b).unit.app x.obj = _ from
          CategoryTheory.Under.mapPushoutAdj_unit_app ..)
    have hu₂ : u₂ = inl₂ :=
      congrArg CategoryTheory.Under.Hom.right
        (show (CategoryTheory.Under.mapPushoutAdj a').unit.app x' = _ from
          CategoryTheory.Under.mapPushoutAdj_unit_app ..)
    have hu₃ : u₃ = pushout.inl x.obj.hom (b ≫ a') :=
      congrArg CategoryTheory.Under.Hom.right
        (show (CategoryTheory.Under.mapPushoutAdj (b ≫ a')).unit.app x.obj = _ from
          CategoryTheory.Under.mapPushoutAdj_unit_app ..)
    have hr₂_raw : CategoryTheory.Under.Hom.right ((CategoryTheory.Under.mapComp b a').inv.app
        ((CategoryTheory.Under.pushout b ⋙ CategoryTheory.Under.pushout a').obj x.obj)) = 𝟙 _ := by
      simp [CategoryTheory.Under.mapComp]
    have hr₂ : r₂ = 𝟙 _ := hr₂_raw
    rw [hu₁, hu₂, hu₃, hr₂, Category.comp_id] at hunit
    exact hunit
  have hinv : pHom ≫ pInv = 𝟙 _ :=
    congr($((CategoryTheory.Under.pushoutComp b a').hom_inv_id_app x.obj).right)
  let q : pushout x'.hom a' ⟶ pushout x.obj.hom (b ≫ a') :=
    ((cosliceGeneratorPushoutFactorIso.{w} (hb := rfl)
      (b := b) (a' := a')).hom.app x).hom.right
  have hfac_gen : (cosliceGeneratorPushoutFactorIso.{w} (hb := rfl)
      (b := b) (a' := a')).hom.app x =
      (Under.cosliceGeneratorPushoutCompIso.{w} b a').inv.app x := by
    simp [cosliceGeneratorPushoutFactorIso]
  have hfac : q = pInv := congrArg (fun f ↦ f.hom.right) hfac_gen
  change pushout.inl x.obj.hom b ≫ inl₂ ≫ q = pushout.inl x.obj.hom (b ≫ a')
  rw [hfac]
  exact (Category.assoc (pushout.inl x.obj.hom b) inl₂ pInv).symm.trans
    (by rw [hhom, Category.assoc, hinv, Category.comp_id])

private lemma cosliceGeneratorPushout_map_comm_iff
    [IsLocallyFinitelyPresentable.{w} B_cat] [HasPushouts B_cat]
    {K B : B_cat} {x y : Under.CosliceGenerator.{w} K} {xB yB : Under.CosliceGenerator.{w} B}
    (a : K ⟶ B) (ex : (Under.cosliceGeneratorPushout.{w} a).obj x ≅ xB)
    (ey : (Under.cosliceGeneratorPushout.{w} a).obj y ≅ yB) (m : x ⟶ y) (φ : xB ⟶ yB) :
    (Under.cosliceGeneratorPushout.{w} a).map m ≫ ey.hom = ex.hom ≫ φ ↔
      m.hom.right ≫ (pushout.inl y.obj.hom a ≫ ey.hom.hom.right) =
        (pushout.inl x.obj.hom a ≫ ex.hom.hom.right) ≫ φ.hom.right := by
  let βx : pushout x.obj.hom a ⟶ xB.obj.right := ex.hom.hom.right
  let βy : pushout y.obj.hom a ⟶ yB.obj.right := ey.hom.hom.right
  let d : pushout x.obj.hom a ⟶ pushout y.obj.hom a :=
    pushout.desc (m.hom.right ≫ pushout.inl y.obj.hom a) (pushout.inr y.obj.hom a)
      (by simp [← pushout.condition])
  constructor
  · intro h
    have hr : d ≫ βy = βx ≫ φ.hom.right := congr($(h).hom.right)
    have hinl : pushout.inl x.obj.hom a ≫ (d ≫ βy) =
        pushout.inl x.obj.hom a ≫ (βx ≫ φ.hom.right) :=
      congrArg (pushout.inl x.obj.hom a ≫ ·) hr
    rw [← Category.assoc, pushout.inl_desc, Category.assoc,
      ← Category.assoc (pushout.inl x.obj.hom a)] at hinl
    exact hinl
  · intro h
    apply (Under.cosliceGeneratorProp.{w} B).hom_ext
    apply CategoryTheory.Under.UnderMorphism.ext
    change d ≫ βy = βx ≫ φ.hom.right
    refine pushout.hom_ext ?_ ?_
    · rw [← Category.assoc, pushout.inl_desc, Category.assoc,
        ← Category.assoc (pushout.inl x.obj.hom a)]
      exact h
    · have hwy : pushout.inr y.obj.hom a ≫ βy = yB.obj.hom := CategoryTheory.Under.w ey.hom.hom
      have hwx : pushout.inr x.obj.hom a ≫ βx = xB.obj.hom := CategoryTheory.Under.w ex.hom.hom
      rw [← Category.assoc, pushout.inr_desc, hwy, ← Category.assoc, hwx,
        CategoryTheory.Under.w φ.hom]

private lemma exists_lift_list_objs [IsLocallyFinitelyPresentable.{w} B_cat] {B : B_cat}
    {J : Type u'} (X : J → Under.CosliceGenerator.{w} B) (l : List J) :
    ∃ (K : B_cat) (_ : IsFinitelyPresentable.{w} K) (a : K ⟶ B),
      ∀ j ∈ l, ∃ Y : Under.CosliceGenerator.{w} K,
        Nonempty ((Under.cosliceGeneratorPushout.{w} a).obj Y ≅ X j) := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  have _ : HasInitial B_cat := hasInitial_of_isLocallyFinitelyPresentable.{w} B_cat
  induction l with
  | nil =>
    exact ⟨⊥_ B_cat, isFinitelyPresentable_initial.{w}, initial.to B, fun _ hj ↦ nomatch hj⟩
  | cons j₀ tl ih =>
    obtain ⟨K₁, hK₁, a₁, htl⟩ := ih
    rcases (X j₀).property with ⟨L, L', hL, hL', k, α, α', hpo⟩
    let c₁ : CostructuredArrow (ObjectProperty.isFinitelyPresentable.{w} B_cat).ι B :=
      { left := ⟨K₁, hK₁⟩, right := ⟨⟨⟩⟩, hom := a₁ }
    let c₂ : CostructuredArrow (ObjectProperty.isFinitelyPresentable.{w} B_cat).ι B :=
      { left := ⟨L, hL⟩, right := ⟨⟨⟩⟩, hom := α }
    let c₃ := IsFiltered.max c₁ c₂
    let b₁ : K₁ ⟶ c₃.left.obj := (IsFiltered.leftToMax c₁ c₂).left.hom
    let b₂ : L ⟶ c₃.left.obj := (IsFiltered.rightToMax c₁ c₂).left.hom
    have hb₁ : b₁ ≫ c₃.hom = a₁ := by
      simpa [b₁, c₁] using CostructuredArrow.w (IsFiltered.leftToMax c₁ c₂)
    have hb₂ : b₂ ≫ c₃.hom = α := by
      simpa [b₂, c₂] using CostructuredArrow.w (IsFiltered.rightToMax c₁ c₂)
    refine ⟨c₃.left.obj, c₃.left.property, c₃.hom, fun j hj ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · let Z₀ : Under.CosliceGenerator.{w} L :=
        ⟨CategoryTheory.Under.mk k,
          @Under.cosliceGeneratorProp_mk_of_isPushout _ _ _ _ _ _ hL hL' _ _ _ _
            (IsPushout.id_vert k)⟩
      let eZ₀ : (Under.cosliceGeneratorPushout.{w} α).obj Z₀ ≅ X j :=
        (Under.cosliceGeneratorProp.{w} B).isoMk
          (CategoryTheory.Under.isoMk (f := CategoryTheory.Under.mk (pushout.inr k α))
            (g := (X j).obj) hpo.isoPushout.symm
            (by change pushout.inr k α ≫ hpo.isoPushout.inv = (X j).obj.hom; simp))
      exact ⟨(Under.cosliceGeneratorPushout.{w} b₂).obj Z₀,
        ⟨(cosliceGeneratorPushoutFactorIso.{w} hb₂).app Z₀ ≪≫ eZ₀⟩⟩
    · obtain ⟨Y₁, ⟨e₁⟩⟩ := htl j hj'
      exact ⟨(Under.cosliceGeneratorPushout.{w} b₁).obj Y₁,
        ⟨(cosliceGeneratorPushoutFactorIso.{w} hb₁).app Y₁ ≪≫ e₁⟩⟩

/-- **Finite discrete diagram lift**: any finite discrete diagram
`F : Discrete J ⥤ Under.CosliceGenerator B` lifts along some `a : K ⟶ B` from a finitely
presentable object `K` to `F_bar : Discrete J ⥤ Under.CosliceGenerator K` with
`F_bar ⋙ Under.cosliceGeneratorPushout a ≅ F`. -/
theorem exists_lift_discrete_cosliceGenerator [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} {J : Type u'} [Finite J] (F : Discrete J ⥤ Under.CosliceGenerator.{w} B) :
    ∃ (K : B_cat) (_ : IsFinitelyPresentable.{w} K) (a : K ⟶ B)
      (F_bar : Discrete J ⥤ Under.CosliceGenerator.{w} K),
      Nonempty (F_bar ⋙ Under.cosliceGeneratorPushout.{w} a ≅ F) := by
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨K, hK, a, hJ⟩ :=
    exists_lift_list_objs (fun j ↦ F.obj (Discrete.mk j)) (Finset.univ : Finset J).toList
  choose Y hY using fun j : J ↦ hJ j (Finset.mem_toList.mpr (Finset.mem_univ j))
  exact ⟨K, hK, a, Discrete.functor Y, ⟨Discrete.natIso fun ⟨j⟩ ↦ (hY j).some⟩⟩

private lemma inl_inr_factorIso_comp [IsLocallyFinitelyPresentable.{w} B_cat] [HasPushouts B_cat]
    {K K' B : B_cat} {b : K ⟶ K'} {a' : K' ⟶ B} {a : K ⟶ B} (hb : b ≫ a' = a)
    (x : Under.CosliceGenerator.{w} K) {xB : Under.CosliceGenerator.{w} B}
    (ex : (Under.cosliceGeneratorPushout.{w} a).obj x ≅ xB) :
    (pushout.inl x.obj.hom b ≫
        (pushout.inl ((CategoryTheory.Under.pushout b).obj x.obj).hom a' ≫
          (((cosliceGeneratorPushoutFactorIso.{w} hb).app x ≪≫ ex).hom).hom.right) =
      pushout.inl x.obj.hom a ≫ ex.hom.hom.right) ∧
      (pushout.inr x.obj.hom b ≫
          (pushout.inl ((CategoryTheory.Under.pushout b).obj x.obj).hom a' ≫
            (((cosliceGeneratorPushoutFactorIso.{w} hb).app x ≪≫ ex).hom).hom.right) =
        a' ≫ xB.obj.hom) := by
  let x' : CategoryTheory.Under K' := (CategoryTheory.Under.pushout b).obj x.obj
  let fx : (CategoryTheory.Under.pushout a').obj x' ⟶ xB.obj :=
    (((cosliceGeneratorPushoutFactorIso.{w} hb).app x ≪≫ ex).hom).hom
  let αx : pushout x'.hom a' ⟶ pushout x.obj.hom a :=
    ((cosliceGeneratorPushoutFactorIso.{w} hb).hom.app x).hom.right
  constructor
  · exact (Category.assoc (pushout.inl x.obj.hom b) (pushout.inl x'.hom a')
        (αx ≫ ex.hom.hom.right)).symm.trans <|
      (Category.assoc _ αx ex.hom.hom.right).symm.trans <|
        congrArg (· ≫ ex.hom.hom.right) <|
          (Category.assoc (pushout.inl x.obj.hom b) (pushout.inl x'.hom a') αx).trans
            (inl_inl_cosliceGeneratorPushoutFactorIso hb x)
  · let γx : pushout x'.hom a' ⟶ xB.obj.right := fx.right
    have hwx : pushout.inr x'.hom a' ≫ γx = xB.obj.hom := CategoryTheory.Under.w fx
    change x'.hom ≫ (pushout.inl x'.hom a' ≫ γx) = a' ≫ xB.obj.hom
    rw [← Category.assoc, pushout.condition, Category.assoc, hwx]

private lemma exists_lift_single_hom [IsLocallyFinitelyPresentable.{w} B_cat]
    {K B : B_cat} [hK : IsFinitelyPresentable.{w} K] (a : K ⟶ B)
    {x y : Under.CosliceGenerator.{w} K} {xB yB : Under.CosliceGenerator.{w} B}
    (ex : (Under.cosliceGeneratorPushout.{w} a).obj x ≅ xB)
    (ey : (Under.cosliceGeneratorPushout.{w} a).obj y ≅ yB) (φ : xB ⟶ yB) :
    ∃ (K' : B_cat) (_ : IsFinitelyPresentable.{w} K') (b : K ⟶ K') (a' : K' ⟶ B)
      (hb : b ≫ a' = a)
      (m : (Under.cosliceGeneratorPushout.{w} b).obj x ⟶
        (Under.cosliceGeneratorPushout.{w} b).obj y),
      (Under.cosliceGeneratorPushout.{w} a').map m ≫
          ((cosliceGeneratorPushoutFactorIso.{w} hb).app y ≪≫ ey).hom =
        ((cosliceGeneratorPushoutFactorIso.{w} hb).app x ≪≫ ex).hom ≫ φ := by
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  have _ : IsFinitelyPresentable.{w} x.obj.right :=
    Under.isFinitelyPresentable_right_of_cosliceGeneratorProp x.property
  have _ : IsFinitelyPresentable.{w} y.obj.right :=
    Under.isFinitelyPresentable_right_of_cosliceGeneratorProp y.property
  let ux : x.obj.right ⟶ xB.obj.right := pushout.inl x.obj.hom a ≫ ex.hom.hom.right
  let uy : y.obj.right ⟶ yB.obj.right := pushout.inl y.obj.hom a ≫ ey.hom.hom.right
  have hpox : IsPushout x.obj.hom a ux xB.obj.hom :=
    isPushout_of_cosliceGeneratorPushout_obj_iso a x xB ex
  have hpoy : IsPushout y.obj.hom a uy yB.obj.hom :=
    isPushout_of_cosliceGeneratorPushout_obj_iso a y yB ey
  obtain ⟨K₁, P₁, hK₁, hP₁, b₀, a₁, k₁, u₁, v₁, m₀, hb₀, hu₁, htop₁, hbot₁, hm₀⟩ :=
    Under.anel_factorization hpoy (ux ≫ φ.hom.right)
  have hcomm : (x.obj.hom ≫ m₀) ≫ v₁ = (b₀ ≫ k₁) ≫ v₁ := by
    rw [Category.assoc, hm₀, ← Category.assoc, hpox.w, Category.assoc,
      CategoryTheory.Under.w φ.hom, Category.assoc, hbot₁.w, ← Category.assoc, hb₀]
  obtain ⟨K₂, P₂, hK₂, _, b₁, a₂, k₂, u₂, v₂, hb₁, hu₂, htop₂, hbot₂, heq⟩ :=
    Under.anel_parallel_equalization hbot₁ hcomm
  let b : K ⟶ K₂ := b₀ ≫ b₁
  have hb : b ≫ a₂ = a := by rw [Category.assoc, hb₁, hb₀]
  have hpob : IsPushout y.obj.hom b (u₁ ≫ u₂) k₂ := htop₁.paste_vert htop₂
  let q : P₂ ⟶ pushout y.obj.hom b := hpob.isoPushout.hom
  have hqu₁ : (u₁ ≫ u₂) ≫ q = pushout.inl y.obj.hom b := by simp [q]
  have hqk₂ : k₂ ≫ q = pushout.inr y.obj.hom b := by simp [q]
  have hsq : x.obj.hom ≫ (m₀ ≫ u₂ ≫ q) = b ≫ pushout.inr y.obj.hom b := by
    calc
      x.obj.hom ≫ (m₀ ≫ u₂ ≫ q) = ((x.obj.hom ≫ m₀) ≫ u₂) ≫ q := by simp [Category.assoc]
      _ = ((b₀ ≫ k₁) ≫ u₂) ≫ q := by rw [heq]
      _ = b₀ ≫ (b₁ ≫ k₂) ≫ q := by simp [htop₂.w, Category.assoc]
      _ = b ≫ pushout.inr y.obj.hom b := by simp [b, hqk₂, Category.assoc]
  let r : pushout x.obj.hom b ⟶ pushout y.obj.hom b :=
    pushout.desc (m₀ ≫ u₂ ≫ q) (pushout.inr y.obj.hom b) hsq
  let m : (Under.cosliceGeneratorPushout.{w} b).obj x ⟶
      (Under.cosliceGeneratorPushout.{w} b).obj y :=
    ObjectProperty.homMk (CategoryTheory.Under.homMk r
      (by change pushout.inr x.obj.hom b ≫ r = pushout.inr y.obj.hom b; simp [r]))
  refine ⟨K₂, hK₂, b, a₂, hb, m, (cosliceGeneratorPushout_map_comm_iff _ _ _ _ _).2 ?_⟩
  let ux' : pushout x.obj.hom b ⟶ xB.obj.right :=
    pushout.inl ((CategoryTheory.Under.pushout b).obj x.obj).hom a₂ ≫
      (((cosliceGeneratorPushoutFactorIso.{w} hb).app x ≪≫ ex).hom).hom.right
  let uy' : pushout y.obj.hom b ⟶ yB.obj.right :=
    pushout.inl ((CategoryTheory.Under.pushout b).obj y.obj).hom a₂ ≫
      (((cosliceGeneratorPushoutFactorIso.{w} hb).app y ≪≫ ey).hom).hom.right
  have hinlx : pushout.inl x.obj.hom b ≫ ux' = ux := (inl_inr_factorIso_comp hb x ex).1
  have hinrx : pushout.inr x.obj.hom b ≫ ux' = a₂ ≫ xB.obj.hom := (inl_inr_factorIso_comp hb x ex).2
  have hinly : pushout.inl y.obj.hom b ≫ uy' = uy := (inl_inr_factorIso_comp hb y ey).1
  have hinry : pushout.inr y.obj.hom b ≫ uy' = a₂ ≫ yB.obj.hom := (inl_inr_factorIso_comp hb y ey).2
  change r ≫ uy' = ux' ≫ φ.hom.right
  have hquy : q ≫ uy' = v₂ := hpob.hom_ext
    (by rw [← Category.assoc, hqu₁, hinly, ← hu₁, ← hu₂, Category.assoc])
    (by rw [← Category.assoc, hqk₂, hinry, ← hbot₂.w])
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, pushout.inl_desc, Category.assoc, Category.assoc, hquy, hu₂, hm₀,
      ← Category.assoc, hinlx]
  · rw [← Category.assoc, pushout.inr_desc, hinry, ← Category.assoc, hinrx, Category.assoc,
      CategoryTheory.Under.w φ.hom]

private lemma exists_lift_list_arrows [IsLocallyFinitelyPresentable.{w} B_cat] {B : B_cat}
    {I : Type u'} [SmallCategory I] [FinCategory I]
    (F : I ⥤ Under.CosliceGenerator.{w} B) (arrs : List (Σ (i j : I), (i ⟶ j))) :
    ∃ (K : B_cat) (_ : IsFinitelyPresentable.{w} K) (a : K ⟶ B)
      (X : I → Under.CosliceGenerator.{w} K)
      (e : ∀ i : I, (Under.cosliceGeneratorPushout.{w} a).obj (X i) ≅ F.obj i),
      ∀ p ∈ arrs, ∃ m : X p.1 ⟶ X p.2.1,
        (Under.cosliceGeneratorPushout.{w} a).map m ≫ (e p.2.1).hom =
          (e p.1).hom ≫ F.map p.2.2 := by
  induction arrs with
  | nil =>
    obtain ⟨K, hK, a, hI⟩ := exists_lift_list_objs F.obj (Finset.univ : Finset I).toList
    choose X hX using fun i : I ↦ hI i (Finset.mem_toList.mpr (Finset.mem_univ i))
    exact ⟨K, hK, a, X, fun i ↦ (hX i).some, fun _ hp ↦ nomatch hp⟩
  | cons p₀ tl ih =>
    obtain ⟨K, hK, a, X, e, htl⟩ := ih
    obtain ⟨K', hK', b, a', hb, m₀, hm₀⟩ :=
      exists_lift_single_hom a (e p₀.1) (e p₀.2.1) (F.map p₀.2.2)
    let Φ := cosliceGeneratorPushoutFactorIso.{w} hb
    refine ⟨K', hK', a', fun i ↦ (Under.cosliceGeneratorPushout.{w} b).obj (X i),
      fun i ↦ Φ.app (X i) ≪≫ e i, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨m₀, hm₀⟩
    · obtain ⟨m, hm⟩ := htl p hp'
      refine ⟨(Under.cosliceGeneratorPushout.{w} b).map m, ?_⟩
      simp only [Iso.trans_hom]
      have hnat := Φ.hom.naturality m
      change (Under.cosliceGeneratorPushout.{w} b ⋙
          Under.cosliceGeneratorPushout.{w} a').map m ≫
        (Φ.hom.app (X p.2.1) ≫ (e p.2.1).hom) =
        (Φ.hom.app (X p.1) ≫ (e p.1).hom) ≫ F.map p.2.2
      rw [← Category.assoc, hnat, Category.assoc, hm, Category.assoc]

private lemma exists_refinement_equalize_list_aux [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasPushouts B_cat] {B : B_cat} :
    ∀ (n : ℕ) {K : B_cat} [IsFinitelyPresentable.{w} K] (a : K ⟶ B)
      (ps : List (Σ (x y : Under.CosliceGenerator.{w} K), (x ⟶ y) × (x ⟶ y))),
      ps.length = n →
      (∀ p ∈ ps, (Under.cosliceGeneratorPushout.{w} a).map p.2.2.1 =
          (Under.cosliceGeneratorPushout.{w} a).map p.2.2.2) →
      ∃ (K' : B_cat) (_ : IsFinitelyPresentable.{w} K') (b : K ⟶ K') (a' : K' ⟶ B),
        b ≫ a' = a ∧ ∀ p ∈ ps, (Under.cosliceGeneratorPushout.{w} b).map p.2.2.1 =
          (Under.cosliceGeneratorPushout.{w} b).map p.2.2.2
  | 0, K, hK, a, [], _, _ => ⟨K, hK, 𝟙 K, a, Category.id_comp a, fun _ hp ↦ nomatch hp⟩
  | n + 1, K, _, a, p₀ :: tl, hlen, hps => by
    have hp₀ := hps p₀ List.mem_cons_self
    have _ : IsFinitelyPresentable.{w} p₀.1.obj.right :=
      Under.isFinitelyPresentable_right_of_cosliceGeneratorProp p₀.1.property
    have _ : IsFinitelyPresentable.{w} p₀.2.1.obj.right :=
      Under.isFinitelyPresentable_right_of_cosliceGeneratorProp p₀.2.1.property
    have hinl : p₀.2.2.1.hom.right ≫ pushout.inl p₀.2.1.obj.hom a =
        p₀.2.2.2.hom.right ≫ pushout.inl p₀.2.1.obj.hom a := by
      let d₁ : pushout p₀.1.obj.hom a ⟶ pushout p₀.2.1.obj.hom a :=
        pushout.desc (p₀.2.2.1.hom.right ≫ pushout.inl p₀.2.1.obj.hom a)
          (pushout.inr p₀.2.1.obj.hom a) (by simp [← pushout.condition])
      let d₂ : pushout p₀.1.obj.hom a ⟶ pushout p₀.2.1.obj.hom a :=
        pushout.desc (p₀.2.2.2.hom.right ≫ pushout.inl p₀.2.1.obj.hom a)
          (pushout.inr p₀.2.1.obj.hom a) (by simp [← pushout.condition])
      have hr : d₁ = d₂ := congr($(hp₀).hom.right)
      simpa only [d₁, d₂, pushout.inl_desc] using congr(pushout.inl p₀.1.obj.hom a ≫ $(hr))
    obtain ⟨K₁, _, hK₁, _, b₁, a₁, _, _, _, hb₁, _, htop₁, _, heq₁⟩ :=
      Under.anel_parallel_equalization (IsPushout.of_hasPushout p₀.2.1.obj.hom a) hinl
    have hm₁ : (Under.cosliceGeneratorPushout.{w} b₁).map p₀.2.2.1 =
        (Under.cosliceGeneratorPushout.{w} b₁).map p₀.2.2.2 := by
      apply (Under.cosliceGeneratorProp.{w} K₁).hom_ext
      apply CategoryTheory.Under.UnderMorphism.ext
      change pushout.desc (p₀.2.2.1.hom.right ≫ pushout.inl p₀.2.1.obj.hom b₁)
          (pushout.inr p₀.2.1.obj.hom b₁) _ =
        pushout.desc (p₀.2.2.2.hom.right ≫ pushout.inl p₀.2.1.obj.hom b₁)
          (pushout.inr p₀.2.1.obj.hom b₁) _
      refine pushout.hom_ext ?_ (by simp)
      simpa [Category.assoc] using congr($(heq₁) ≫ htop₁.isoPushout.hom)
    let tl₁ : List (Σ (x y : Under.CosliceGenerator.{w} K₁), (x ⟶ y) × (x ⟶ y)) :=
      tl.map fun p ↦ ⟨(Under.cosliceGeneratorPushout.{w} b₁).obj p.1,
        (Under.cosliceGeneratorPushout.{w} b₁).obj p.2.1,
        ((Under.cosliceGeneratorPushout.{w} b₁).map p.2.2.1,
          (Under.cosliceGeneratorPushout.{w} b₁).map p.2.2.2)⟩
    have htl₁ : ∀ q ∈ tl₁, (Under.cosliceGeneratorPushout.{w} a₁).map q.2.2.1 =
        (Under.cosliceGeneratorPushout.{w} a₁).map q.2.2.2 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      let Φ := cosliceGeneratorPushoutFactorIso.{w} hb₁
      have hmap := hps p (List.mem_cons_of_mem _ hp)
      rw [← cancel_mono (Φ.hom.app p.2.1)]
      exact (Φ.hom.naturality p.2.2.1).trans
        (by rw [hmap, ← Φ.hom.naturality p.2.2.2]; rfl)
    have hlen₁ : tl₁.length = n := by simp [tl₁] at hlen ⊢; omega
    obtain ⟨K₂, hK₂, b₂, a₂, hb₂, heq_tl₁⟩ :=
      exists_refinement_equalize_list_aux n a₁ tl₁ hlen₁ htl₁
    let Ψ := Under.cosliceGeneratorPushoutCompIso.{w} b₁ b₂
    refine ⟨K₂, hK₂, b₁ ≫ b₂, a₂, by rw [Category.assoc, hb₂, hb₁], fun p hp ↦ ?_⟩
    rw [← cancel_mono (Ψ.hom.app p.2.1), Ψ.hom.naturality p.2.2.1, Ψ.hom.naturality p.2.2.2]
    congr 1
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact congrArg (Under.cosliceGeneratorPushout.{w} b₂).map hm₁
    · exact heq_tl₁ _ (List.mem_map_of_mem hp')

/-- **Lifting of finite diagrams in the coslice generator**: for any finite category `I` and any
diagram `F : I ⥤ Under.CosliceGenerator B` in a locally finitely presentable category, there exist
a finitely presentable object `K`, a morphism `a : K ⟶ B`, and a lifted diagram
`F_bar : I ⥤ Under.CosliceGenerator K` with `F_bar ⋙ Under.cosliceGeneratorPushout a ≅ F`. -/
theorem exists_lift_finCategory_cosliceGenerator [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} {I : Type u'} [SmallCategory I] [FinCategory I]
    (F : I ⥤ Under.CosliceGenerator.{w} B) :
    ∃ (K : B_cat) (_ : IsFinitelyPresentable.{w} K) (a : K ⟶ B)
      (F_bar : I ⥤ Under.CosliceGenerator.{w} K),
      Nonempty (F_bar ⋙ Under.cosliceGeneratorPushout.{w} a ≅ F) := by
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  obtain ⟨K₁, hK₁, a₁, X₁, e₁, hArr⟩ :=
    exists_lift_list_arrows F (Finset.univ : Finset (Σ (i j : I), (i ⟶ j))).toList
  choose M₁ hM₁ using fun (i j : I) (d : i ⟶ j) ↦
    hArr ⟨i, j, d⟩ (Finset.mem_toList.mpr (Finset.mem_univ _))
  let Pair := Σ (x y : Under.CosliceGenerator.{w} K₁), (x ⟶ y) × (x ⟶ y)
  let idList : List Pair :=
    (Finset.univ : Finset I).toList.map fun i ↦ ⟨X₁ i, X₁ i, (M₁ i i (𝟙 i), 𝟙 (X₁ i))⟩
  let compIdx := Σ (i : I), Σ (j : I), Σ (m : I), (i ⟶ j) × (j ⟶ m)
  let compList : List Pair :=
    (Finset.univ : Finset compIdx).toList.map fun t ↦ ⟨X₁ t.1, X₁ t.2.2.1,
      (M₁ t.1 t.2.2.1 (t.2.2.2.1 ≫ t.2.2.2.2),
        M₁ t.1 t.2.1 t.2.2.2.1 ≫ M₁ t.2.1 t.2.2.1 t.2.2.2.2)⟩
  have hps : ∀ p ∈ idList ++ compList,
      (Under.cosliceGeneratorPushout.{w} a₁).map p.2.2.1 =
        (Under.cosliceGeneratorPushout.{w} a₁).map p.2.2.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hid | hcomp
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hid
      rw [← cancel_mono (e₁ i).hom]
      simpa using hM₁ i i (𝟙 i)
    · obtain ⟨⟨i, j, m, f, g⟩, _, rfl⟩ := List.mem_map.mp hcomp
      rw [← cancel_mono (e₁ m).hom]
      calc
        (Under.cosliceGeneratorPushout.{w} a₁).map (M₁ i m (f ≫ g)) ≫ (e₁ m).hom
          = ((e₁ i).hom ≫ F.map f) ≫ F.map g := by simp [hM₁ i m (f ≫ g)]
        _ = (Under.cosliceGeneratorPushout.{w} a₁).map (M₁ i j f) ≫
              ((Under.cosliceGeneratorPushout.{w} a₁).map (M₁ j m g) ≫ (e₁ m).hom) := by
          rw [← hM₁ i j f, Category.assoc, ← hM₁ j m g]
        _ = (Under.cosliceGeneratorPushout.{w} a₁).map (M₁ i j f ≫ M₁ j m g) ≫ (e₁ m).hom := by
          simp
  obtain ⟨K₂, hK₂, b, a₂, hb, heq⟩ :=
    exists_refinement_equalize_list_aux (idList ++ compList).length a₁ (idList ++ compList) rfl hps
  let F_bar : I ⥤ Under.CosliceGenerator.{w} K₂ :=
    { obj := fun i ↦ (Under.cosliceGeneratorPushout.{w} b).obj (X₁ i)
      map := fun {i j} d ↦ (Under.cosliceGeneratorPushout.{w} b).map (M₁ i j d)
      map_id := fun i ↦ heq (⟨X₁ i, X₁ i, (M₁ i i (𝟙 i), 𝟙 (X₁ i))⟩ : Pair)
        (List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i))))
        |>.trans ((Under.cosliceGeneratorPushout.{w} b).map_id _)
      map_comp := fun {i j m} f g ↦
        let t : compIdx := ⟨i, j, m, f, g⟩
        heq (⟨X₁ i, X₁ m, (M₁ i m (f ≫ g), M₁ i j f ≫ M₁ j m g)⟩ : Pair)
          (List.mem_append_right _
            (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ t)))) |>.trans
          ((Under.cosliceGeneratorPushout.{w} b).map_comp _ _) }
  let Φ := cosliceGeneratorPushoutFactorIso.{w} hb
  refine ⟨K₂, hK₂, a₂, F_bar,
    ⟨NatIso.ofComponents (fun i ↦ Φ.app (X₁ i) ≪≫ e₁ i) fun {i j} d ↦ ?_⟩⟩
  simp only [Functor.comp_obj, Functor.comp_map, F_bar, Iso.trans_hom]
  have hnat := Φ.hom.naturality (M₁ i j d)
  change (Under.cosliceGeneratorPushout.{w} b ⋙ Under.cosliceGeneratorPushout.{w} a₂).map
      (M₁ i j d) ≫ (Φ.hom.app (X₁ j) ≫ (e₁ j).hom) =
    (Φ.hom.app (X₁ i) ≫ (e₁ i).hom) ≫ F.map d
  rw [← Category.assoc, hnat, Category.assoc, hM₁ i j d, Category.assoc]

/-- Finite-diagram lifting packaged together with explicit object and transition pushout squares in
`B_cat`. -/
theorem exists_lift_finCategory_cosliceGenerator_isPushout
    [IsLocallyFinitelyPresentable.{w} B_cat] {B : B_cat}
    {I : Type u'} [SmallCategory I] [FinCategory I]
    (F : I ⥤ Under.CosliceGenerator.{w} B) :
    ∃ (K : B_cat) (_ : IsFinitelyPresentable.{w} K) (a : K ⟶ B)
      (F_bar : I ⥤ Under.CosliceGenerator.{w} K)
      (_ : F_bar ⋙ Under.cosliceGeneratorPushout.{w} a ≅ F)
      (u : ∀ i : I, (F_bar.obj i).obj.right ⟶ (F.obj i).obj.right),
      (∀ i : I, IsPushout (F_bar.obj i).obj.hom a (u i) (F.obj i).obj.hom) ∧
        (∀ {i j : I} (d : i ⟶ j),
          IsPushout (F_bar.map d).hom.right (u i) (u j) (F.map d).hom.right) := by
  obtain ⟨K, hK, a, F_bar, ⟨e⟩⟩ := Under.exists_lift_finCategory_cosliceGenerator F
  obtain ⟨u, hobj, hmap⟩ := Under.isPushout_of_cosliceGeneratorPushout_iso e
  exact ⟨K, hK, a, F_bar, e, u, hobj, hmap⟩

/-- **Parallel-pair lift in the coslice generator**: any parallel pair `f, g : x₁ ⟶ x₂` in
`Under.CosliceGenerator B` lifts along some `a : K ⟶ B` from a finitely presentable object `K` to a
parallel pair `f_bar, g_bar : y₁ ⟶ y₂` in `Under.CosliceGenerator K` whose cobase change along `a`
is naturally isomorphic to `parallelPair f g` and exhibits both `f.hom.right` and `g.hom.right` as
pushouts of `f_bar.hom.right` and `g_bar.hom.right`. -/
theorem exists_lift_parallelPair_cosliceGenerator [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} {x₁ x₂ : Under.CosliceGenerator.{w} B} (f g : x₁ ⟶ x₂) :
    ∃ (K : B_cat) (_ : IsFinitelyPresentable.{w} K) (a : K ⟶ B)
      (y₁ y₂ : Under.CosliceGenerator.{w} K) (f_bar g_bar : y₁ ⟶ y₂),
      Nonempty (parallelPair f_bar g_bar ⋙ Under.cosliceGeneratorPushout.{w} a ≅
        parallelPair f g) ∧
      ∃ (u₁ : y₁.obj.right ⟶ x₁.obj.right) (u₂ : y₂.obj.right ⟶ x₂.obj.right),
        IsPushout y₁.obj.hom a u₁ x₁.obj.hom ∧ IsPushout y₂.obj.hom a u₂ x₂.obj.hom ∧
          IsPushout f_bar.hom.right u₁ u₂ f.hom.right ∧
          IsPushout g_bar.hom.right u₁ u₂ g.hom.right := by
  obtain ⟨K, hK, a, F_bar, ⟨e⟩⟩ :=
    Under.exists_lift_finCategory_cosliceGenerator (parallelPair f g)
  let ePair : parallelPair (F_bar.map WalkingParallelPairHom.left)
      (F_bar.map WalkingParallelPairHom.right) ⋙ Under.cosliceGeneratorPushout.{w} a ≅
      parallelPair f g :=
    Functor.isoWhiskerRight (diagramIsoParallelPair F_bar).symm
      (Under.cosliceGeneratorPushout.{w} a) ≪≫ e
  obtain ⟨u, hobj, hmap⟩ := Under.isPushout_of_cosliceGeneratorPushout_iso ePair
  exact ⟨K, hK, a, F_bar.obj .zero, F_bar.obj .one,
    F_bar.map WalkingParallelPairHom.left, F_bar.map WalkingParallelPairHom.right,
    ⟨ePair⟩, u .zero, u .one, hobj .zero, hobj .one,
    hmap WalkingParallelPairHom.left, hmap WalkingParallelPairHom.right⟩

end DiagramLifting

/-! ### 3. Closure of the coslice generator under finite colimits -/

section FiniteColimitClosure

universe w u' v u

variable {B_cat : Type u} [Category.{v} B_cat]

@[instance_reducible]
private noncomputable def finCategoryWithInitial (I : Type u') [SmallCategory I] [FinCategory I] :
    FinCategory (WithInitial I) where
  fintypeObj := Fintype.ofEquiv (Option I)
    { toFun := fun | none => .star | some i => .of i
      invFun := fun | .star => none | .of i => some i
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  fintypeHom := fun
    | .of i, .of j => inferInstanceAs (Fintype (i ⟶ j))
    | .of _, .star => inferInstanceAs (Fintype PEmpty)
    | .star, .of _ => inferInstanceAs (Fintype PUnit)
    | .star, .star => inferInstanceAs (Fintype PUnit)

/-- Every coslice `Under B` of a locally finitely presentable category has colimits of any finite
shape `I`. -/
theorem hasColimitsOfShape_of_finCategory [IsLocallyFinitelyPresentable.{w} B_cat]
    (B : B_cat) (I : Type u') [SmallCategory I] [FinCategory I] :
    HasColimitsOfShape I (CategoryTheory.Under B) := by
  have _ : HasFiniteColimits B_cat := hasFiniteColimits_of_isLocallyFinitelyPresentable.{w} B_cat
  let _ : FinCategory (WithInitial I) := finCategoryWithInitial I
  exact ⟨fun _ ↦ inferInstance⟩

/-- Every coslice `Under B` of a locally finitely presentable category has all finite colimits. -/
theorem hasFiniteColimits [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    HasFiniteColimits (CategoryTheory.Under B) :=
  ⟨fun I _ _ ↦ Under.hasColimitsOfShape_of_finCategory.{w} B I⟩

/-- Over a finitely presentable base `K`, the colimit in `Under K` of any finite diagram `G` of
objects satisfying `Under.cosliceGeneratorProp K` has finitely presentable codomain and again
satisfies `Under.cosliceGeneratorProp K`. -/
theorem cosliceGeneratorProp_colimit_of_isFinitelyPresentable
    [IsLocallyFinitelyPresentable.{w} B_cat] {K : B_cat} [hK : IsFinitelyPresentable.{w} K]
    {I : Type u'} [SmallCategory I] [FinCategory I] (G : I ⥤ CategoryTheory.Under K)
    [HasColimit G] (hG : ∀ i : I, Under.cosliceGeneratorProp.{w} K (G.obj i)) :
    IsFinitelyPresentable.{w} (colimit G).right ∧
      Under.cosliceGeneratorProp.{w} K (colimit G) := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : HasFiniteColimits B_cat := hasFiniteColimits_of_isLocallyFinitelyPresentable.{w} B_cat
  let _ : FinCategory (WithInitial I) := finCategoryWithInitial I
  have _ : ∀ x : WithInitial I, IsFinitelyPresentable.{w} ((Under.extendDiagram G).obj x) := by
    rintro (i | _)
    · rw [Under.extendDiagram_obj_of]
      exact Under.isFinitelyPresentable_right_of_cosliceGeneratorProp (hG i)
    · rw [Under.extendDiagram_obj_star]; exact hK
  have _ : IsFinitelyPresentable.{w} (colimit (Under.extendDiagram G)) :=
    isFinitelyPresentable_colimit_of_finCategory (Under.extendDiagram G)
  have hR : IsFinitelyPresentable.{w} (colimit G).right :=
    isCardinalPresentable_of_iso (Under.colimitRightIsoExtendDiagram G).symm Cardinal.aleph0.{w}
  exact ⟨hR, (Under.cosliceGeneratorProp_iff_isFinitelyPresentable_right (colimit G)).2 hR⟩

/-- For any finite diagram `D : I ⥤ Under B` of coslice generator objects, there exist a finitely
presentable object `K`, a morphism `a : K ⟶ B`, and a diagram `G : I ⥤ Under K` of coslice
generator objects whose colimit in `Under K` has finitely presentable codomain and pushes out along
`a` to `colimit D`, exhibiting both `(colimit D).hom` and every colimit cocone leg
`(colimit.ι D i).right` as pushouts of `(colimit G).hom` and `(colimit.ι G i).right`. -/
theorem exists_colimit_isPushout_of_finCategory [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} {I : Type u'} [SmallCategory I] [FinCategory I]
    (D : I ⥤ CategoryTheory.Under B) [HasColimit D]
    (hD : ∀ i : I, Under.cosliceGeneratorProp.{w} B (D.obj i)) :
    ∃ (K : B_cat) (_ : IsFinitelyPresentable.{w} K) (a : K ⟶ B)
      (G : I ⥤ CategoryTheory.Under K) (_ : HasColimit G),
      (∀ i : I, Under.cosliceGeneratorProp.{w} K (G.obj i)) ∧
      IsFinitelyPresentable.{w} (colimit G).right ∧
      Under.cosliceGeneratorProp.{w} K (colimit G) ∧
      ∃ (u : ∀ i : I, (G.obj i).right ⟶ (D.obj i).right)
        (uColim : (colimit G).right ⟶ (colimit D).right),
        IsPushout (colimit G).hom a uColim (colimit D).hom ∧
        (∀ i : I, IsPushout (G.obj i).hom a (u i) (D.obj i).hom) ∧
        (∀ i : I, IsPushout (colimit.ι G i).right (u i) uColim (colimit.ι D i).right) := by
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  let F : I ⥤ Under.CosliceGenerator.{w} B := (Under.cosliceGeneratorProp.{w} B).lift D hD
  obtain ⟨K, hK, a, F_bar, ⟨e⟩⟩ := Under.exists_lift_finCategory_cosliceGenerator F
  let G : I ⥤ CategoryTheory.Under K := F_bar ⋙ (Under.cosliceGeneratorProp.{w} K).ι
  have _ : HasColimitsOfShape I (CategoryTheory.Under K) :=
    Under.hasColimitsOfShape_of_finCategory.{w} K I
  have hG : ∀ i : I, Under.cosliceGeneratorProp.{w} K (G.obj i) := fun i ↦ (F_bar.obj i).property
  obtain ⟨hRight, hColimG⟩ := Under.cosliceGeneratorProp_colimit_of_isFinitelyPresentable G hG
  let eD : G ⋙ CategoryTheory.Under.pushout a ≅ D :=
    Functor.isoWhiskerRight e (Under.cosliceGeneratorProp.{w} B).ι
  let eColim : (CategoryTheory.Under.pushout a).obj (colimit G) ≅ colimit D :=
    preservesColimitIso (CategoryTheory.Under.pushout a) G ≪≫ HasColimit.isoOfNatIso eD
  let eRC : pushout (colimit G).hom a ≅ (colimit D).right :=
    (CategoryTheory.Under.forget B).mapIso eColim
  let eRi : ∀ i : I, pushout (G.obj i).hom a ≅ (D.obj i).right :=
    fun i ↦ (CategoryTheory.Under.forget B).mapIso (eD.app i)
  refine ⟨K, hK, a, G, inferInstance, hG, hRight, hColimG,
    fun i ↦ pushout.inl (G.obj i).hom a ≫ (eRi i).hom,
    pushout.inl (colimit G).hom a ≫ eRC.hom, ?_, ?_, ?_⟩
  · have hw : pushout.inr (colimit G).hom a ≫ eRC.hom = (colimit D).hom :=
      CategoryTheory.Under.w eColim.hom
    exact (IsPushout.of_hasPushout (colimit G).hom a).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) eRC (by simp) (by simp) (by simp) (by simp [hw])
  · intro i
    have hw : pushout.inr (G.obj i).hom a ≫ (eRi i).hom = (D.obj i).hom :=
      CategoryTheory.Under.w (eD.app i).hom
    exact (IsPushout.of_hasPushout (G.obj i).hom a).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (eRi i) (by simp) (by simp) (by simp) (by simp [hw])
  · intro i
    have hι : (CategoryTheory.Under.pushout a).map (colimit.ι G i) ≫ eColim.hom =
        (eD.app i).hom ≫ colimit.ι D i := by
      simp only [eColim, Iso.trans_hom, ← Category.assoc, ι_preservesColimitIso_hom,
        HasColimit.ι_isoOfNatIso_hom]
      rfl
    exact (isPushout_pushout_map_right a (colimit.ι G i)).of_iso
      (Iso.refl _) (Iso.refl _) (eRi i) eRC (by simp) (by simp) (by simp)
      (congrArg CategoryTheory.Under.Hom.right hι)

/-- For any object `B` in a locally finitely presentable category, the colimit in `Under B` of any
finite diagram `D` of objects satisfying `Under.cosliceGeneratorProp B` again satisfies
`Under.cosliceGeneratorProp B`. -/
theorem cosliceGeneratorProp_colimit_of_finCategory [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} {I : Type u'} [SmallCategory I] [FinCategory I]
    (D : I ⥤ CategoryTheory.Under B) [HasColimit D]
    (hD : ∀ i : I, Under.cosliceGeneratorProp.{w} B (D.obj i)) :
    Under.cosliceGeneratorProp.{w} B (colimit D) := by
  obtain ⟨K, hK, a, G, _, _, hRight, _, _, uColim, hpoColim, _, _⟩ :=
    Under.exists_colimit_isPushout_of_finCategory D hD
  exact ⟨K, (colimit G).right, hK, hRight, (colimit G).hom, a, uColim, hpoColim⟩

/-- `Under.cosliceGeneratorProp B` is closed under colimits of any finite shape `I` in
`CategoryTheory.Under B`. -/
instance instIsClosedUnderColimitsOfShapeCosliceGeneratorProp
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat)
    (I : Type u') [SmallCategory I] [FinCategory I] :
    (Under.cosliceGeneratorProp.{w} B).IsClosedUnderColimitsOfShape I :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' <| by
    rintro _ ⟨D, hD⟩; exact Under.cosliceGeneratorProp_colimit_of_finCategory D hD

/-- The full-subcategory inclusion `(Under.cosliceGeneratorProp B).ι` creates all finite
colimits. -/
noncomputable instance instCreatesFiniteColimitsCosliceGeneratorι
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    CreatesFiniteColimits (Under.cosliceGeneratorProp.{w} B).ι :=
  createsFiniteColimitsOfCreatesFiniteColimitsOfSize _ fun (I : Type) _ _ ↦
    have _ : HasColimitsOfShape I (CategoryTheory.Under B) :=
      Under.hasColimitsOfShape_of_finCategory.{w} B I
    inferInstance

/-- `Under.CosliceGenerator B` has all finite colimits. -/
noncomputable instance instHasFiniteColimitsCosliceGenerator
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    HasFiniteColimits (Under.CosliceGenerator.{w} B) := by
  have _ : HasFiniteColimits (CategoryTheory.Under B) := Under.hasFiniteColimits.{w} B
  exact hasFiniteColimits_of_hasColimits_of_createsFiniteColimits
    (Under.cosliceGeneratorProp.{w} B).ι

/-- The full-subcategory inclusion `(Under.cosliceGeneratorProp B).ι` preserves all finite
colimits. -/
noncomputable instance instPreservesFiniteColimitsCosliceGeneratorι
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    PreservesFiniteColimits (Under.cosliceGeneratorProp.{w} B).ι := by
  have _ : HasFiniteColimits (CategoryTheory.Under B) := Under.hasFiniteColimits.{w} B
  infer_instance

end FiniteColimitClosure

/-! ### 4. Concrete non-vacuity witness over an infinite base in `Type 0` -/

section ConcreteWitness

/-- Over the non-finitely-presentable base `ℕ : Type 0`, a finite diagram in
`Under.CosliceGenerator.{0} ℕ` lifts to `Under.CosliceGenerator.{0} K` over a genuinely finite type
`K : Type 0` while `Under.CosliceGenerator.{0} ℕ` has finite colimits. -/
theorem exists_lift_parallelPair_and_hasFiniteColimits_nat :
    HasFiniteColimits (Under.CosliceGenerator.{0} (ℕ : Type 0)) ∧
      ∃ (x : Under.CosliceGenerator.{0} (ℕ : Type 0)) (K : Type 0)
        (_ : IsFinitelyPresentable.{0} K) (a : K ⟶ (ℕ : Type 0))
        (F_bar : WalkingParallelPair ⥤ Under.CosliceGenerator.{0} K),
        Nonempty (F_bar ⋙ Under.cosliceGeneratorPushout.{0} a ≅ parallelPair (𝟙 x) (𝟙 x)) := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : IsFinitelyPresentable.{0} (⊥_ Type 0) := isFinitelyPresentable_initial.{0}
  have _ : IsFinitelyPresentable.{0} Bool :=
    (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
      ((hasCardinalLT_aleph0_iff Bool).2 inferInstance)
  let x : Under.CosliceGenerator.{0} (ℕ : Type 0) :=
    ⟨(Under.coprodLeftAdjoint (ℕ : Type 0)).obj Bool,
      ⟨⊥_ Type 0, Bool, inferInstance, inferInstance, initial.to Bool, initial.to (ℕ : Type 0),
        coprod.inr, Under.isPushout_coprodLeftAdjoint (ℕ : Type 0) Bool⟩⟩
  obtain ⟨K, hK, a, F_bar, hIso⟩ :=
    Under.exists_lift_finCategory_cosliceGenerator (parallelPair (𝟙 x) (𝟙 x))
  exact ⟨inferInstance, x, K, hK, a, F_bar, hIso⟩

end ConcreteWitness

end Under

end Papers.arxiv_2104_06537
