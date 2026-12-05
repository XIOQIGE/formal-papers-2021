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

import Mathlib.CategoryTheory.Comma.LocallySmall
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Coslice Generators, Anel's Factorization Lemma, and Lifting of Triangles

This module formalizes the first part of Section 2 (*Coslices of locally finitely presentable
categories*, lines 555–921) of Axel Osmond, *On coslices and commas of locally finitely
presentable categories* (`arXiv:2104.06537v1`), under standard Lean axioms on canonical Mathlib
and PaperLib carriers (`CategoryTheory.IsLocallyFinitelyPresentable`,
`CategoryTheory.IsFinitelyPresentable`, `CategoryTheory.ObjectProperty`, `CategoryTheory.Arrow`,
`CategoryTheory.IsPushout`, and `CategoryTheory.Under`).

## Mathematical overview

1. **Generalities on locally finitely presentable categories and finite colimit closure**:
   Finitely presentable objects jointly test filtered colimits (`testing_filtered_colimits`), left
   adjoints preserve finitely presentable objects if and only if their right adjoints are finitary
   (`leftAdjoint_preservesFinitelyPresentable_iff_isFinitelyAccessible`), finite-diagram and arrow
   categories inherit local finite presentability with pointwise finitely presentable objects
   (`isLocallyFinitelyPresentable_functor_and_omega_equiv`,
   `isLocallyFinitelyPresentable_arrow_and_omega_equiv`), and finitely presentable objects are
   closed under all finite colimits, initial objects, pushouts, and coequalizers
   (`isFinitelyPresentable_of_isColimit_finCategory` and specializations).
2. **The coslice generator `Under.CosliceGenerator B`**: An object `x : Under B` belongs to
   `Under.cosliceGeneratorProp B` when `x.hom : B ⟶ x.right` sits in a pushout square under a
   morphism `k : K ⟶ K'` between finitely presentable objects of `B_cat`. This object property is
   closed under isomorphisms, stable under cobase change `Under.pushout f`, essentially `w`-small
   when `B_cat` is locally finitely presentable, and consists entirely of finitely presentable
   objects in `Under B` (`Under.isFinitelyPresentable_of_cosliceGeneratorProp`).
3. **Anel's pushout factorization and lifting of coslice triangles**: Viewing a pushout `C` of
   `k : K₀ ⟶ K₀'` along `a₀ : K₀ ⟶ B` as the filtered colimit of intermediate pushouts along
   factorizations `K₀ ⟶ K₁ ⟶ B` through finitely presentable objects yields Anel's factorization
   lemma (`Under.anel_factorization`), parallel-lift equalization
   (`Under.anel_parallel_equalization`), and the triangle-lifting theorem
   (`Under.exists_pushout_triangle_of_hom`), exhibiting any morphism in `Under.CosliceGenerator B`
   as a cobase change of a morphism between finitely presentable objects.

## Main declarations

- **Generalities and finite colimit closure**:
  `Papers.arxiv_2104_06537.testing_filtered_colimits`,
  `Papers.arxiv_2104_06537.leftAdjoint_preservesFinitelyPresentable_iff_isFinitelyAccessible`,
  `Papers.arxiv_2104_06537.isLocallyFinitelyPresentable_functor_and_omega_equiv`,
  `Papers.arxiv_2104_06537.isLocallyFinitelyPresentable_arrow_and_omega_equiv`,
  `Papers.arxiv_2104_06537.isFinitelyPresentable_of_isColimit_finCategory`,
  `Papers.arxiv_2104_06537.isFinitelyPresentable_colimit_of_finCategory`,
  `Papers.arxiv_2104_06537.isFinitelyPresentable_of_isInitial`,
  `Papers.arxiv_2104_06537.isFinitelyPresentable_initial`,
  `Papers.arxiv_2104_06537.isFinitelyPresentable_of_isPushout`,
  `Papers.arxiv_2104_06537.isFinitelyPresentable_pushout`,
  `Papers.arxiv_2104_06537.isFinitelyPresentable_coequalizer`,
  `Papers.arxiv_2104_06537.isFinitelyPresentable_arrow_comp_cancel_right`.
- **Coslice generator and finite presentability**:
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Under.CosliceGenerator`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_iff_arrow`,
  `Papers.arxiv_2104_06537.Under.instIsClosedUnderIsomorphismsCosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_mk_of_isPushout`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_pushout`,
  `Papers.arxiv_2104_06537.Under.instEssentiallySmallCosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Under.isFinitelyPresentable_of_cosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_le_isFinitelyPresentable`.
- **Anel's lemma and triangle lifting**:
  `Papers.arxiv_2104_06537.Under.anel_factorization`,
  `Papers.arxiv_2104_06537.Under.anel_parallel_equalization`,
  `Papers.arxiv_2104_06537.Under.exists_pushout_triangle_of_hom`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_mk_hom_right`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 2 (`CosliceLFP.tex`, lines 555–921):
  - Lemma 2.1 (lines 555–564): `testing_filtered_colimits`.
  - Lemma 2.2 (lines 568–582):
    `leftAdjoint_preservesFinitelyPresentable_iff_isFinitelyAccessible`.
  - Proposition 2.3 & arrow specialization (lines 586–595):
    `isLocallyFinitelyPresentable_functor_and_omega_equiv`,
    `isLocallyFinitelyPresentable_arrow_and_omega_equiv`.
  - Definition 2.4 (lines 601–612): `Under.cosliceGeneratorProp`, `Under.CosliceGenerator`,
    `Under.cosliceGeneratorProp_iff_arrow`, `Under.instEssentiallySmallCosliceGeneratorProp`.
  - Lemma 2.5 (lines 617–667): `Under.isFinitelyPresentable_of_cosliceGeneratorProp`,
    `Under.cosliceGeneratorProp_le_isFinitelyPresentable`.
  - Lemma 2.6 (lines 671–711) & Remark (lines 714–731):
    `Under.anel_factorization`, `Under.anel_parallel_equalization`.
  - Lemma 2.7 (lines 735–921):
    `Under.exists_pushout_triangle_of_hom`, `Under.cosliceGeneratorProp_mk_hom_right`,
    `isFinitelyPresentable_arrow_comp_cancel_right`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Generalities on locally finitely presentable categories and finite colimit closure -/

section LFPGeneralities

universe w v' u' v u

/-- In a locally finitely presentable category `B_cat`, a cocone `c` on an essentially `w`-small
filtered diagram `D : I ⥤ B_cat` is colimiting if and only if `coyoneda.obj (op K)` maps `c` to a
colimit cocone for every finitely presentable object `K : B_cat`. -/
theorem testing_filtered_colimits {B_cat : Type u} [Category.{v} B_cat]
    [IsLocallyFinitelyPresentable.{w} B_cat] {I : Type u'} [Category.{v'} I]
    [EssentiallySmall.{w} I] [IsFiltered I] {D : I ⥤ B_cat} (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      ∀ (K : B_cat) [IsFinitelyPresentable.{w} K],
        Nonempty (IsColimit ((coyoneda.obj (op K)).mapCocone c)) :=
  isColimit_iff_forall_isFinitelyPresentable c

/-- For an adjunction `adj : F ⊣ G` out of a locally finitely presentable category `B_cat`, the
left adjoint `F` preserves finitely presentable objects if and only if the right adjoint `G` is
finitely accessible. -/
theorem leftAdjoint_preservesFinitelyPresentable_iff_isFinitelyAccessible
    {B_cat : Type u} [Category.{v} B_cat] {A_cat : Type u'} [Category.{v'} A_cat]
    [IsLocallyFinitelyPresentable.{w} B_cat]
    {F : B_cat ⥤ A_cat} {G : A_cat ⥤ B_cat} (adj : F ⊣ G) :
    F.PreservesFinitelyPresentable.{w} ↔ G.IsFinitelyAccessible.{w} :=
  adj.preservesFinitelyPresentable_iff_isFinitelyAccessible

/-- For any finite category `D` and locally finitely presentable category `B_cat`, the functor
category `D ⥤ B_cat` is locally finitely presentable and its full subcategory of finitely
presentable objects is equivalent to `D ⥤ (isFinitelyPresentable B_cat).FullSubcategory`. -/
theorem isLocallyFinitelyPresentable_functor_and_omega_equiv
    (D : Type u') [SmallCategory D] [FinCategory D]
    (B_cat : Type u) [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat] :
    IsLocallyFinitelyPresentable.{w} (D ⥤ B_cat) ∧
      Nonempty ((ObjectProperty.isFinitelyPresentable.{w} (D ⥤ B_cat)).FullSubcategory ≌
        (D ⥤ (ObjectProperty.isFinitelyPresentable.{w} B_cat).FullSubcategory)) :=
  ⟨isLocallyFinitelyPresentable_functor_of_finCategory D B_cat,
    ⟨isFinitelyPresentableFunctorEquiv D B_cat⟩⟩

/-- For any locally finitely presentable category `B_cat`, the arrow category `Arrow B_cat` is
locally finitely presentable and its full subcategory of finitely presentable objects is equivalent
to `Arrow (isFinitelyPresentable B_cat).FullSubcategory`. -/
theorem isLocallyFinitelyPresentable_arrow_and_omega_equiv
    (B_cat : Type u) [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat] :
    IsLocallyFinitelyPresentable.{w} (Arrow B_cat) ∧
      Nonempty ((ObjectProperty.isFinitelyPresentable.{w} (Arrow B_cat)).FullSubcategory ≌
        Arrow (ObjectProperty.isFinitelyPresentable.{w} B_cat).FullSubcategory) :=
  ⟨isLocallyFinitelyPresentable_arrow, ⟨isFinitelyPresentableArrowEquiv B_cat⟩⟩

/-- In a locally finitely presentable category `B_cat`, the colimit point of any colimit cocone
over a finite diagram of finitely presentable objects is finitely presentable. -/
theorem isFinitelyPresentable_of_isColimit_finCategory
    {B_cat : Type u} [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat]
    {J : Type u'} [SmallCategory J] [FinCategory J] {D : J ⥤ B_cat}
    (c : Cocone D) (hc : IsColimit c) [∀ j, IsFinitelyPresentable.{w} (D.obj j)] :
    IsFinitelyPresentable.{w} c.pt := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : HasFiniteLimits (Type w) :=
    hasFiniteLimits_of_isLocallyFinitelyPresentable.{w} (Type w)
  have hJ : HasCardinalLT (Arrow J) Cardinal.aleph0.{w} :=
    (hasCardinalLT_aleph0_iff (Arrow J)).2 inferInstance
  exact CategoryTheory.isCardinalPresentable_of_isColimit c hc Cardinal.aleph0.{w} hJ

/-- In a locally finitely presentable category `B_cat`, `colimit D` of any finite diagram
`D : J ⥤ B_cat` of finitely presentable objects is finitely presentable. -/
theorem isFinitelyPresentable_colimit_of_finCategory
    {B_cat : Type u} [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat]
    {J : Type u'} [SmallCategory J] [FinCategory J] (D : J ⥤ B_cat) [HasColimit D]
    [∀ j, IsFinitelyPresentable.{w} (D.obj j)] :
    IsFinitelyPresentable.{w} (colimit D) :=
  isFinitelyPresentable_of_isColimit_finCategory (colimit.cocone D) (colimit.isColimit D)

/-- Any initial object in a locally finitely presentable category is finitely presentable. -/
theorem isFinitelyPresentable_of_isInitial
    {B_cat : Type u} [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat]
    {X : B_cat} (hX : IsInitial X) :
    IsFinitelyPresentable.{w} X := by
  have _ : ∀ j : Discrete PEmpty.{1},
      IsFinitelyPresentable.{w} ((Functor.empty.{0} B_cat).obj j) := fun j ↦ j.as.elim
  exact isFinitelyPresentable_of_isColimit_finCategory (asEmptyCocone X) hX

/-- The chosen initial object `⊥_ B_cat` of a locally finitely presentable category is finitely
presentable. -/
theorem isFinitelyPresentable_initial
    {B_cat : Type u} [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasInitial B_cat] :
    IsFinitelyPresentable.{w} (⊥_ B_cat) :=
  isFinitelyPresentable_of_isInitial initialIsInitial

/-- In a locally finitely presentable category, the vertex `P` of any pushout square whose three
other vertices `X, Y, Z` are finitely presentable is finitely presentable. -/
theorem isFinitelyPresentable_of_isPushout
    {B_cat : Type u} [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat]
    {X Y Z P : B_cat} {f : X ⟶ Y} {g : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P}
    (hpo : IsPushout f g inl inr)
    (hX : IsFinitelyPresentable.{w} X) (hY : IsFinitelyPresentable.{w} Y)
    (hZ : IsFinitelyPresentable.{w} Z) :
    IsFinitelyPresentable.{w} P := by
  have _ : ∀ j : WalkingSpan, IsFinitelyPresentable.{w} ((span f g).obj j) := by
    rintro (_ | _ | _) <;> assumption
  exact isFinitelyPresentable_of_isColimit_finCategory
    (PushoutCocone.mk inl inr hpo.w) hpo.isColimit

/-- In a locally finitely presentable category, `pushout f g` of morphisms between finitely
presentable objects is finitely presentable. -/
theorem isFinitelyPresentable_pushout
    {B_cat : Type u} [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat]
    {X Y Z : B_cat} [IsFinitelyPresentable.{w} X] [IsFinitelyPresentable.{w} Y]
    [IsFinitelyPresentable.{w} Z] (f : X ⟶ Y) (g : X ⟶ Z) [HasPushout f g] :
    IsFinitelyPresentable.{w} (pushout f g) :=
  isFinitelyPresentable_of_isPushout (IsPushout.of_hasPushout f g)
    inferInstance inferInstance inferInstance

/-- In a locally finitely presentable category, `coequalizer f g` of parallel morphisms between
finitely presentable objects is finitely presentable. -/
theorem isFinitelyPresentable_coequalizer
    {B_cat : Type u} [Category.{v} B_cat] [IsLocallyFinitelyPresentable.{w} B_cat]
    {X Y : B_cat} [IsFinitelyPresentable.{w} X] [IsFinitelyPresentable.{w} Y]
    (f g : X ⟶ Y) [HasCoequalizer f g] :
    IsFinitelyPresentable.{w} (coequalizer f g) := by
  have _ : ∀ j : WalkingParallelPair,
      IsFinitelyPresentable.{w} ((parallelPair f g).obj j) := by
    rintro (_ | _)
    · change IsFinitelyPresentable.{w} X; infer_instance
    · change IsFinitelyPresentable.{w} Y; infer_instance
  exact isFinitelyPresentable_colimit_of_finCategory (parallelPair f g)

/-- Right cancellation of finitely presentable arrows in a finitely accessible category: if
`Arrow.mk f` and `Arrow.mk (f ≫ g)` are finitely presentable in `Arrow B_cat`, then `Arrow.mk g`
is finitely presentable in `Arrow B_cat`. -/
theorem isFinitelyPresentable_arrow_comp_cancel_right
    {B_cat : Type u} [Category.{v} B_cat] [IsFinitelyAccessibleCategory.{w} B_cat]
    {X Y Z : B_cat} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsFinitelyPresentable.{w} (Arrow.mk f))
    (hfg : IsFinitelyPresentable.{w} (Arrow.mk (f ≫ g))) :
    IsFinitelyPresentable.{w} (Arrow.mk g) :=
  (Arrow.isFinitelyPresentable_iff _).2
    ⟨((Arrow.isFinitelyPresentable_iff _).1 hf).2,
      ((Arrow.isFinitelyPresentable_iff _).1 hfg).2⟩

end LFPGeneralities

/-! ### 2. Coslice generator and finite presentability in coslices -/

namespace Under

section CosliceGenerator

universe w v u

variable {B_cat : Type u} [Category.{v} B_cat]

/-- Object property on `Under B` cutting out the coslice generator at `B`: a coslice object
`x : Under B` belongs to `Under.cosliceGeneratorProp B` when `x.hom : B ⟶ x.right` is the pushout
of a morphism `k : K ⟶ K'` between `w`-finitely presentable objects along some `a : K ⟶ B`. -/
@[pp_with_univ]
def cosliceGeneratorProp (B : B_cat) : ObjectProperty (CategoryTheory.Under B) :=
  fun x ↦ ∃ (K K' : B_cat) (_ : IsFinitelyPresentable.{w} K) (_ : IsFinitelyPresentable.{w} K')
    (k : K ⟶ K') (a : K ⟶ B) (a' : K' ⟶ x.right), IsPushout k a a' x.hom

/-- Full subcategory of `Under B` spanned by `Under.cosliceGeneratorProp B`. -/
@[pp_with_univ]
abbrev CosliceGenerator (B : B_cat) :=
  (Under.cosliceGeneratorProp.{w} B).FullSubcategory

/-- Definitional expansion of `Under.cosliceGeneratorProp`. -/
theorem cosliceGeneratorProp_def (B : B_cat) :
    Under.cosliceGeneratorProp.{w} B =
      fun x ↦ ∃ (K K' : B_cat) (_ : IsFinitelyPresentable.{w} K)
        (_ : IsFinitelyPresentable.{w} K') (k : K ⟶ K') (a : K ⟶ B) (a' : K' ⟶ x.right),
        IsPushout k a a' x.hom := rfl

@[simp, grind =]
theorem cosliceGeneratorProp_iff {B : B_cat} (x : CategoryTheory.Under B) :
    Under.cosliceGeneratorProp.{w} B x ↔
      ∃ (K K' : B_cat) (_ : IsFinitelyPresentable.{w} K) (_ : IsFinitelyPresentable.{w} K')
        (k : K ⟶ K') (a : K ⟶ B) (a' : K' ⟶ x.right), IsPushout k a a' x.hom := Iff.rfl

/-- Reformulation of `Under.cosliceGeneratorProp B` via finitely presentable objects of the arrow
category `Arrow B_cat` when `B_cat` is finitely accessible. -/
theorem cosliceGeneratorProp_iff_arrow [IsFinitelyAccessibleCategory.{w} B_cat]
    {B : B_cat} (x : CategoryTheory.Under B) :
    Under.cosliceGeneratorProp.{w} B x ↔
      ∃ (k : (ObjectProperty.isFinitelyPresentable.{w}
            (CategoryTheory.Arrow B_cat)).FullSubcategory)
        (a : k.obj.left ⟶ B) (a' : k.obj.right ⟶ x.right),
        IsPushout k.obj.hom a a' x.hom := by
  constructor
  · rintro ⟨K, K', hK, hK', k, a, a', hpo⟩
    exact ⟨⟨Arrow.mk k, (Arrow.isFinitelyPresentable_iff _).2 ⟨hK, hK'⟩⟩, a, a', hpo⟩
  · rintro ⟨k, a, a', hpo⟩
    obtain ⟨hK, hK'⟩ := (Arrow.isFinitelyPresentable_iff k.obj).1 k.property
    exact ⟨k.obj.left, k.obj.right, hK, hK', k.obj.hom, a, a', hpo⟩

/-- `Under.cosliceGeneratorProp B` is closed under isomorphisms in `Under B`. -/
instance instIsClosedUnderIsomorphismsCosliceGeneratorProp (B : B_cat) :
    (Under.cosliceGeneratorProp.{w} B).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx := by
    rcases hx with ⟨K, K', hK, hK', k, a, a', hpo⟩
    refine ⟨K, K', hK, hK', k, a, a' ≫ e.hom.right, ?_⟩
    exact hpo.of_iso (Iso.refl K) (Iso.refl K') (Iso.refl B)
      ((CategoryTheory.Under.forget B).mapIso e) (by simp) (by simp) (by simp)
      (by simp [CategoryTheory.Under.w e.hom])

/-- Direct constructor showing `Under.mk l` belongs to `Under.cosliceGeneratorProp B` from a
pushout square `IsPushout k a a' l` with `K` and `K'` finitely presentable. -/
theorem cosliceGeneratorProp_mk_of_isPushout {B C K K' : B_cat}
    [IsFinitelyPresentable.{w} K] [IsFinitelyPresentable.{w} K']
    {k : K ⟶ K'} {a : K ⟶ B} {a' : K' ⟶ C} {l : B ⟶ C}
    (hpo : IsPushout k a a' l) :
    Under.cosliceGeneratorProp.{w} B (CategoryTheory.Under.mk l) :=
  ⟨K, K', inferInstance, inferInstance, k, a, a', hpo⟩

/-- Cobase change `Under.pushout f : Under B₁ ⥤ Under B₂` preserves the coslice generator
property by vertical pasting of pushout squares. -/
theorem cosliceGeneratorProp_pushout {B₁ B₂ : B_cat} (f : B₁ ⟶ B₂) [HasPushoutsAlong f]
    {x : CategoryTheory.Under B₁} (hx : Under.cosliceGeneratorProp.{w} B₁ x) :
    Under.cosliceGeneratorProp.{w} B₂ ((CategoryTheory.Under.pushout f).obj x) := by
  rcases hx with ⟨K, K', hK, hK', k, a, a', hpo⟩
  exact ⟨K, K', hK, hK', k, a ≫ f, a' ≫ pushout.inl x.hom f,
    hpo.paste_vert (IsPushout.of_hasPushout x.hom f)⟩

/-- When `B_cat` is locally finitely presentable, `Under.cosliceGeneratorProp B` is essentially
`w`-small. -/
instance instEssentiallySmallCosliceGeneratorProp
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    ObjectProperty.EssentiallySmall.{w} (Under.cosliceGeneratorProp.{w} B) := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  let P_fp := isCardinalPresentable B_cat Cardinal.aleph0.{w}
  let S : Type w := PresentableSmallModel B_cat Cardinal.aleph0.{w}
  let ι : S ⥤ B_cat := presentableSmallInclusion B_cat Cardinal.aleph0.{w}
  let eS := equivSmallModel.{w} P_fp.FullSubcategory
  let Param : Type w :=
    Σ (g₁ g₂ : S), Shrink.{w} (ι.obj g₁ ⟶ ι.obj g₂) × Shrink.{w} (ι.obj g₁ ⟶ B)
  let rep : Param → CategoryTheory.Under B := fun p ↦
    CategoryTheory.Under.mk
      (pushout.inr ((equivShrink _).symm p.2.2.1) ((equivShrink _).symm p.2.2.2))
  refine ObjectProperty.EssentiallySmall.of_le (Q := (ObjectProperty.ofObj rep).isoClosure)
    fun x hx ↦ ?_
  rcases hx with ⟨K, K', hK, hK', k, a, a', hpo⟩
  let K_sub : P_fp.FullSubcategory := ⟨K, hK⟩
  let K'_sub : P_fp.FullSubcategory := ⟨K', hK'⟩
  let g₁ : S := eS.functor.obj K_sub
  let g₂ : S := eS.functor.obj K'_sub
  let e₁ : ι.obj g₁ ≅ K := (P_fp.ι.mapIso (eS.unitIso.app K_sub)).symm
  let e₂ : ι.obj g₂ ≅ K' := (P_fp.ι.mapIso (eS.unitIso.app K'_sub)).symm
  let k₀ : ι.obj g₁ ⟶ ι.obj g₂ := e₁.hom ≫ k ≫ e₂.inv
  let a₀ : ι.obj g₁ ⟶ B := e₁.hom ≫ a
  have hpo₀ : IsPushout k₀ a₀ (e₂.hom ≫ a') x.hom :=
    hpo.of_iso e₁.symm e₂.symm (Iso.refl B) (Iso.refl x.right)
      (by simp [k₀]) (by simp [a₀]) (by simp) (by simp)
  let p : Param := ⟨g₁, g₂, equivShrink _ k₀, equivShrink _ a₀⟩
  have hk₀ : (equivShrink _).symm p.2.2.1 = k₀ := (equivShrink _).symm_apply_apply k₀
  have ha₀ : (equivShrink _).symm p.2.2.2 = a₀ := (equivShrink _).symm_apply_apply a₀
  have hrep : rep p = CategoryTheory.Under.mk (pushout.inr k₀ a₀) := by
    dsimp [rep]; rw [hk₀, ha₀]
  refine ⟨rep p, ObjectProperty.ofObj_apply rep p, ⟨?_⟩⟩
  rw [hrep]
  exact CategoryTheory.Under.isoMk
    (f := x) (g := CategoryTheory.Under.mk (pushout.inr k₀ a₀))
    hpo₀.isoPushout hpo₀.inr_isoPushout_hom

/-- Every object satisfying `Under.cosliceGeneratorProp B` is finitely presentable in `Under B`. -/
theorem isFinitelyPresentable_of_cosliceGeneratorProp {B : B_cat}
    {x : CategoryTheory.Under B} (hx : Under.cosliceGeneratorProp.{w} B x) :
    IsFinitelyPresentable.{w} x := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  rcases hx with ⟨K, K', hK, hK', k, b, b', hpo⟩
  refine IsCardinalPresentable.mk fun I _ _ F c hc ↦ ?_
  have _ : IsFiltered I := isFiltered_of_isCardinalFiltered I Cardinal.aleph0.{w}
  have _ : PreservesFilteredColimitsOfSize.{w, w} (CategoryTheory.Under.forget B) :=
    Under.preservesFilteredColimitsOfSize_forget B
  let hc' : IsColimit ((CategoryTheory.Under.forget B).mapCocone c) :=
    isColimitOfPreserves (CategoryTheory.Under.forget B) hc
  refine ⟨fun α ↦ ?_, fun i f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨i, a_bar, ha_bar⟩ :=
      IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} hc' (b' ≫ α.right)
    have hcomm : (k ≫ a_bar) ≫ (c.ι.app i).right =
        (b ≫ (F.obj i).hom) ≫ (c.ι.app i).right := by
      dsimp at ha_bar
      rw [Category.assoc, ha_bar, ← Category.assoc, hpo.w, Category.assoc,
        CategoryTheory.Under.w α, Category.assoc, CategoryTheory.Under.w (c.ι.app i)]
      rfl
    obtain ⟨i', d, hd⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w} hc'
        (k ≫ a_bar) (b ≫ (F.obj i).hom) hcomm
    dsimp at hd
    have hsq : k ≫ (a_bar ≫ (F.map d).right) = b ≫ (F.obj i').hom := by
      rw [← Category.assoc, hd, Category.assoc, CategoryTheory.Under.w (F.map d)]
    refine ⟨i', CategoryTheory.Under.homMk (hpo.desc (a_bar ≫ (F.map d).right) (F.obj i').hom hsq)
      (hpo.inr_desc _ _ _), CategoryTheory.Under.UnderMorphism.ext ?_⟩
    simp only [CategoryTheory.Under.comp_right, CategoryTheory.Under.homMk_right]
    refine hpo.hom_ext ?_ ?_
    · rw [← Category.assoc, hpo.inl_desc, Category.assoc]
      have hcw : (F.map d).right ≫ (c.ι.app i').right = (c.ι.app i).right :=
        congr($(c.w d).right)
      rw [hcw]
      exact ha_bar
    · rw [← Category.assoc, hpo.inr_desc, CategoryTheory.Under.w (c.ι.app i'),
        CategoryTheory.Under.w α]
      rfl
  · have hcomm : (b' ≫ f₁.right) ≫ (c.ι.app i).right =
        (b' ≫ f₂.right) ≫ (c.ι.app i).right := by
      simp only [Category.assoc]
      exact congr(b' ≫ $(hf).right)
    obtain ⟨i', d, hd⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w} hc'
        (b' ≫ f₁.right) (b' ≫ f₂.right) hcomm
    dsimp at hd
    refine ⟨i', d, CategoryTheory.Under.UnderMorphism.ext ?_⟩
    dsimp
    refine hpo.hom_ext ?_ ?_
    · simpa only [Category.assoc] using hd
    · rw [← Category.assoc, CategoryTheory.Under.w f₁, ← Category.assoc,
        CategoryTheory.Under.w f₂]

/-- Containment of object properties `Under.cosliceGeneratorProp B ≤ isFinitelyPresentable`. -/
theorem cosliceGeneratorProp_le_isFinitelyPresentable (B : B_cat) :
    Under.cosliceGeneratorProp.{w} B ≤
      ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Under B) :=
  fun _ hx ↦ Under.isFinitelyPresentable_of_cosliceGeneratorProp hx

end CosliceGenerator

/-! ### 3. Anel's pushout factorization lemma and lifting of coslice triangles -/

section AnelAndTriangleLifting

universe w v u

private lemma essentiallySmall_structuredArrow
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    [EssentiallySmall.{w} C] [LocallySmall.{w} D] (X : D) (F : C ⥤ D) :
    EssentiallySmall.{w} (StructuredArrow X F) := by
  let S : Type w := SmallModel.{w} C
  let e : C ≌ S := equivSmallModel.{w} C
  let F' : S ⥤ D := e.inverse ⋙ F
  have hSmall : Small.{w} (StructuredArrow X F') := by
    let Param : Type w := Σ s : S, Shrink.{w} (X ⟶ F'.obj s)
    refine small_of_surjective
      (f := fun p : Param ↦ StructuredArrow.mk ((equivShrink _).symm p.2)) fun u ↦ ?_
    refine ⟨⟨u.right, equivShrink _ u.hom⟩, ?_⟩
    exact StructuredArrow.obj_ext _ _ rfl (by simp)
  have _ : EssentiallySmall.{w} (StructuredArrow X F') :=
    essentiallySmall_of_small_of_locallySmall (StructuredArrow X F')
  exact (essentiallySmall_congr (StructuredArrow.pre X e.inverse F).asEquivalence).mp inferInstance

private lemma essentiallySmall_costructuredArrow
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    [EssentiallySmall.{w} C] [LocallySmall.{w} D] (F : C ⥤ D) (X : D) :
    EssentiallySmall.{w} (CostructuredArrow F X) := by
  have _ : EssentiallySmall.{w} (StructuredArrow (op X) F.op) :=
    essentiallySmall_structuredArrow (op X) F.op
  have _ : EssentiallySmall.{w} (CostructuredArrow F X)ᵒᵖ :=
    (essentiallySmall_congr (costructuredArrowOpEquivalence F X)).mpr inferInstance
  exact (essentiallySmall_congr (opOpEquivalence (CostructuredArrow F X))).mp inferInstance

private lemma isFiltered_structuredArrow_id {J : Type*} [Category* J] [IsFiltered J] (j₀ : J) :
    IsFiltered (StructuredArrow j₀ (𝟭 J)) := by
  have _ : Nonempty (StructuredArrow j₀ (𝟭 J)) := ⟨StructuredArrow.mk (𝟙 j₀)⟩
  have _ : IsFilteredOrEmpty (StructuredArrow j₀ (𝟭 J)) :=
    { cocone_objs α β := by
        let l := IsFiltered.leftToMax α.right β.right
        let r := IsFiltered.rightToMax α.right β.right
        let h := IsFiltered.coeqHom (α.hom ≫ l) (β.hom ≫ r)
        have hcond : (α.hom ≫ l) ≫ h = (β.hom ≫ r) ≫ h :=
          IsFiltered.coeq_condition (α.hom ≫ l) (β.hom ≫ r)
        refine ⟨StructuredArrow.mk (α.hom ≫ l ≫ h),
          StructuredArrow.homMk (l ≫ h) rfl,
          StructuredArrow.homMk (r ≫ h) (by
            change β.hom ≫ r ≫ h = α.hom ≫ l ≫ h
            rw [← Category.assoc, ← Category.assoc, hcond]),
          trivial⟩
      cocone_maps {α β} f g := by
        let h := IsFiltered.coeqHom f.right g.right
        refine ⟨StructuredArrow.mk (β.hom ≫ h), StructuredArrow.homMk h rfl, ?_⟩
        exact StructuredArrow.hom_ext _ _ (IsFiltered.coeq_condition f.right g.right) }
  exact IsFiltered.mk

private lemma final_structuredArrow_proj_id {J : Type*} [Category* J] [IsFiltered J] (j₀ : J) :
    (StructuredArrow.proj j₀ (𝟭 J)).Final := by
  have _ : IsFiltered (StructuredArrow j₀ (𝟭 J)) := isFiltered_structuredArrow_id j₀
  rw [Functor.final_iff_of_isFiltered]
  refine ⟨fun j ↦ ⟨StructuredArrow.mk (IsFiltered.leftToMax j₀ j),
    ⟨IsFiltered.rightToMax j₀ j⟩⟩, fun {j α} s s' ↦ ?_⟩
  let h := IsFiltered.coeqHom s s'
  exact ⟨StructuredArrow.mk (α.hom ≫ h), StructuredArrow.homMk h rfl,
    IsFiltered.coeq_condition s s'⟩

section AnelColimitAux

variable {B_cat : Type u} [Category.{v} B_cat]

private abbrev fpInclusion :
    (ObjectProperty.isFinitelyPresentable.{w} B_cat).FullSubcategory ⥤ B_cat :=
  (ObjectProperty.isFinitelyPresentable.{w} B_cat).ι

private abbrev fpComma (B : B_cat) :=
  CostructuredArrow (fpInclusion.{w} (B_cat := B_cat)) B

@[implicit_reducible, simps]
private def fpCommaBase {B K₀ : B_cat} [IsFinitelyPresentable.{w} K₀] (a₀ : K₀ ⟶ B) :
    fpComma.{w} B where
  left := ⟨K₀, ‹_›⟩
  right := ⟨⟨⟩⟩
  hom := a₀

private abbrev anelIndex {B K₀ : B_cat} [IsFinitelyPresentable.{w} K₀] (a₀ : K₀ ⟶ B) :=
  StructuredArrow (fpCommaBase.{w} a₀) (𝟭 (fpComma.{w} B))

@[implicit_reducible, simps]
private noncomputable def anelPushoutDiagram [HasPushouts B_cat] {B K₀ K₀' : B_cat}
    [IsFinitelyPresentable.{w} K₀] (k : K₀ ⟶ K₀') (a₀ : K₀ ⟶ B) :
    anelIndex.{w} a₀ ⥤ B_cat where
  obj α := pushout k α.hom.left.hom
  map {α₁ α₂} φ :=
    pushout.desc (pushout.inl k α₂.hom.left.hom)
      (φ.right.left.hom ≫ pushout.inr k α₂.hom.left.hom)
      (by
        have hw : α₁.hom.left.hom ≫ φ.right.left.hom = α₂.hom.left.hom :=
          congr($(StructuredArrow.w φ).left.hom)
        rw [pushout.condition, ← hw, Category.assoc])
  map_id _ := by apply pushout.hom_ext <;> simp
  map_comp _ _ := by apply pushout.hom_ext <;> simp

@[implicit_reducible, simps]
private noncomputable def anelPushoutCocone [HasPushouts B_cat] {B C K₀ K₀' : B_cat}
    [IsFinitelyPresentable.{w} K₀] {k : K₀ ⟶ K₀'} {a₀ : K₀ ⟶ B} {i₀ : K₀' ⟶ C} {n : B ⟶ C}
    (hpo : IsPushout k a₀ i₀ n) :
    Cocone (anelPushoutDiagram.{w} k a₀) where
  pt := C
  ι :=
    { app α := pushout.desc i₀ (α.right.hom ≫ n) (by
        have hw : α.hom.left.hom ≫ α.right.hom = a₀ := by
          simpa using CostructuredArrow.w α.hom
        rw [hpo.w, ← Category.assoc, hw])
      naturality {α₁ α₂} φ := by
        simp only [anelPushoutDiagram_obj, anelPushoutDiagram_map, Functor.const_obj_obj,
          Functor.const_obj_map, Category.comp_id]
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, pushout.inl_desc, pushout.inl_desc]
        · have hw : φ.right.left.hom ≫ α₂.right.hom = α₁.right.hom := by
            simpa using CostructuredArrow.w φ.right
          rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, pushout.inr_desc,
            ← Category.assoc, hw] }

private noncomputable def isColimitAnelPushoutCocone
    [IsLocallyFinitelyPresentable.{w} B_cat] [HasPushouts B_cat] {B C K₀ K₀' : B_cat}
    [IsFinitelyPresentable.{w} K₀] {k : K₀ ⟶ K₀'} {a₀ : K₀ ⟶ B} {i₀ : K₀' ⟶ C} {n : B ⟶ C}
    (hpo : IsPushout k a₀ i₀ n) :
    IsColimit (anelPushoutCocone.{w} hpo) := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  let ι := fpInclusion.{w} (B_cat := B_cat)
  let J := fpComma.{w} B
  let j₀ := fpCommaBase.{w} a₀
  let I₀ := anelIndex.{w} a₀
  have _ : IsFiltered I₀ := isFiltered_structuredArrow_id j₀
  have _ : IsConnected I₀ := IsFiltered.isConnected I₀
  let proj₀ : I₀ ⥤ J := StructuredArrow.proj j₀ (𝟭 J)
  have _ : proj₀.Final := final_structuredArrow_proj_id j₀
  let F₁ : I₀ ⥤ B_cat := (Functor.const I₀).obj K₀
  let F₂ : I₀ ⥤ B_cat := (Functor.const I₀).obj K₀'
  let F₃ : I₀ ⥤ B_cat := proj₀ ⋙ CostructuredArrow.proj ι B ⋙ ι
  let F₄ : I₀ ⥤ B_cat := anelPushoutDiagram.{w} k a₀
  let t : F₁ ⟶ F₂ := (Functor.const I₀).map k
  let l : F₁ ⟶ F₃ :=
    { app α := α.hom.left.hom
      naturality _ _ φ := by
        change 𝟙 K₀ ≫ _ = _ ≫ φ.right.left.hom
        rw [Category.id_comp]
        exact (congr($(StructuredArrow.w φ).left.hom)).symm }
  let r : F₂ ⟶ F₄ :=
    { app α := pushout.inl k α.hom.left.hom
      naturality _ _ φ := by
        change 𝟙 K₀' ≫ _ = pushout.inl _ _ ≫ (anelPushoutDiagram.{w} k a₀).map φ
        rw [Category.id_comp, anelPushoutDiagram_map, pushout.inl_desc] }
  let b_nat : F₃ ⟶ F₄ :=
    { app α := pushout.inr k α.hom.left.hom
      naturality _ _ φ := by
        change φ.right.left.hom ≫ pushout.inr _ _ =
          pushout.inr _ _ ≫ (anelPushoutDiagram.{w} k a₀).map φ
        rw [anelPushoutDiagram_map, pushout.inr_desc] }
  have sq : IsPushout t l r b_nat :=
    IsPushout.of_forall_isPushout_app fun α ↦ IsPushout.of_hasPushout k α.hom.left.hom
  let c₁ : Cocone F₁ := constCocone I₀ K₀
  let c₂ : Cocone F₂ := constCocone I₀ K₀'
  let cJ := (Functor.LeftExtension.mk (𝟭 B_cat) ι.rightUnitor.inv).coconeAt B
  have hcJ : IsColimit cJ := ι.denseAtEquiv B (ι.denseAt B)
  let c₃ : Cocone F₃ := cJ.whisker proj₀
  have hc₃ : IsColimit c₃ := (Functor.Final.isColimitWhiskerEquiv proj₀ cJ).symm hcJ
  exact IsPushout.isColimitOfIsColimitOfIsPushout sq c₁ c₂ c₃ (anelPushoutCocone.{w} hpo)
    (isColimitConstCocone I₀ K₀) (isColimitConstCocone I₀ K₀') hc₃ hpo
    (fun _ ↦ by change 𝟙 K₀ ≫ k = k ≫ 𝟙 K₀'; simp)
    (fun α ↦ by
      change 𝟙 K₀ ≫ a₀ = α.hom.left.hom ≫ (𝟙 _ ≫ α.right.hom)
      rw [Category.id_comp, Category.id_comp]
      exact (by simpa using CostructuredArrow.w α.hom : α.hom.left.hom ≫ α.right.hom = a₀).symm)
    (fun α ↦ by
      change 𝟙 K₀' ≫ i₀ = pushout.inl _ _ ≫ (anelPushoutCocone.{w} hpo).ι.app α
      rw [Category.id_comp, anelPushoutCocone_ι_app, pushout.inl_desc])
    (fun α ↦ by
      change (𝟙 _ ≫ α.right.hom) ≫ n = pushout.inr _ _ ≫ (anelPushoutCocone.{w} hpo).ι.app α
      rw [Category.id_comp, anelPushoutCocone_ι_app, pushout.inr_desc])

end AnelColimitAux

variable {B_cat : Type u} [Category.{v} B_cat]

/-- **Anel's pushout factorization lemma**: if `IsPushout k a₀ i₀ n` in a locally finitely
presentable category `B_cat` with `K, K₀, K₀'` finitely presentable and `a : K ⟶ C`, then `a₀`
factors as `b₀ ≫ a₁ = a₀` through a finitely presentable object `K₁` so that `a` lifts through the
intermediate pushout `P₁` of `k` along `b₀`. -/
theorem anel_factorization [IsLocallyFinitelyPresentable.{w} B_cat]
    {B C K K₀ K₀' : B_cat} [IsFinitelyPresentable.{w} K] [IsFinitelyPresentable.{w} K₀]
    [IsFinitelyPresentable.{w} K₀'] {k : K₀ ⟶ K₀'} {a₀ : K₀ ⟶ B} {i₀ : K₀' ⟶ C} {n : B ⟶ C}
    (hpo : IsPushout k a₀ i₀ n) (a : K ⟶ C) :
    ∃ (K₁ P₁ : B_cat) (_ : IsFinitelyPresentable.{w} K₁) (_ : IsFinitelyPresentable.{w} P₁)
      (b₀ : K₀ ⟶ K₁) (a₁ : K₁ ⟶ B) (k₁ : K₁ ⟶ P₁) (u₁ : K₀' ⟶ P₁) (v₁ : P₁ ⟶ C) (m : K ⟶ P₁),
      b₀ ≫ a₁ = a₀ ∧ u₁ ≫ v₁ = i₀ ∧ IsPushout k b₀ u₁ k₁ ∧ IsPushout k₁ a₁ v₁ n ∧ m ≫ v₁ = a := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  have _ : EssentiallySmall.{w} (fpComma.{w} B) :=
    essentiallySmall_costructuredArrow (fpInclusion.{w} (B_cat := B_cat)) B
  have _ : EssentiallySmall.{w} (anelIndex.{w} a₀) :=
    essentiallySmall_structuredArrow (fpCommaBase.{w} a₀) (𝟭 (fpComma.{w} B))
  have _ : IsFiltered (anelIndex.{w} a₀) :=
    isFiltered_structuredArrow_id (fpCommaBase.{w} a₀)
  have _ : IsCardinalFiltered (anelIndex.{w} a₀) Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  let hc := isColimitAnelPushoutCocone.{w} hpo
  obtain ⟨α, m, hm⟩ :=
    IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} hc a
  let K₁ : B_cat := α.right.left.obj
  have hK₁ : IsFinitelyPresentable.{w} K₁ := α.right.left.property
  let b₀ : K₀ ⟶ K₁ := α.hom.left.hom
  let a₁ : K₁ ⟶ B := α.right.hom
  have hb₀ : b₀ ≫ a₁ = a₀ := by simpa [b₀, a₁] using CostructuredArrow.w α.hom
  let P₁ : B_cat := pushout k b₀
  have hP₁ : IsFinitelyPresentable.{w} P₁ := isFinitelyPresentable_pushout k b₀
  let u₁ : K₀' ⟶ P₁ := pushout.inl k b₀
  let k₁ : K₁ ⟶ P₁ := pushout.inr k b₀
  let v₁ : P₁ ⟶ C := (anelPushoutCocone.{w} hpo).ι.app α
  have hu₁ : u₁ ≫ v₁ = i₀ := by
    change pushout.inl k α.hom.left.hom ≫ (anelPushoutCocone.{w} hpo).ι.app α = i₀
    rw [anelPushoutCocone_ι_app, pushout.inl_desc]
  have hkv : k₁ ≫ v₁ = a₁ ≫ n := by
    change pushout.inr k α.hom.left.hom ≫ (anelPushoutCocone.{w} hpo).ι.app α = α.right.hom ≫ n
    rw [anelPushoutCocone_ι_app, pushout.inr_desc]
  have htop : IsPushout k b₀ u₁ k₁ := IsPushout.of_hasPushout k b₀
  have houter : IsPushout k (b₀ ≫ a₁) (u₁ ≫ v₁) n := by rw [hb₀, hu₁]; exact hpo
  exact ⟨K₁, P₁, hK₁, hP₁, b₀, a₁, k₁, u₁, v₁, m, hb₀, hu₁, htop,
    houter.of_top hkv htop, hm⟩

/-- **Equalization of parallel Anel lifts**: if `IsPushout k₁ a₁ v₁ n` in a locally finitely
presentable category `B_cat` with `K, K₁, P₁` finitely presentable and two morphisms
`m, m' : K ⟶ P₁` satisfy `m ≫ v₁ = m' ≫ v₁`, then `a₁` factors further as `b₁ ≫ a₂ = a₁` through a
finitely presentable `K₂` so that `m` and `m'` become equal in the intermediate pushout `P₂` of
`k₁` along `b₁`. -/
theorem anel_parallel_equalization [IsLocallyFinitelyPresentable.{w} B_cat]
    {B C K K₁ P₁ : B_cat} [IsFinitelyPresentable.{w} K] [IsFinitelyPresentable.{w} K₁]
    [IsFinitelyPresentable.{w} P₁] {k₁ : K₁ ⟶ P₁} {a₁ : K₁ ⟶ B} {v₁ : P₁ ⟶ C} {n : B ⟶ C}
    (hpo : IsPushout k₁ a₁ v₁ n) {m m' : K ⟶ P₁} (hm : m ≫ v₁ = m' ≫ v₁) :
    ∃ (K₂ P₂ : B_cat) (_ : IsFinitelyPresentable.{w} K₂) (_ : IsFinitelyPresentable.{w} P₂)
      (b₁ : K₁ ⟶ K₂) (a₂ : K₂ ⟶ B) (k₂ : K₂ ⟶ P₂) (u₂ : P₁ ⟶ P₂) (v₂ : P₂ ⟶ C),
      b₁ ≫ a₂ = a₁ ∧ u₂ ≫ v₂ = v₁ ∧ IsPushout k₁ b₁ u₂ k₂ ∧
        IsPushout k₂ a₂ v₂ n ∧ m ≫ u₂ = m' ≫ u₂ := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  have _ : EssentiallySmall.{w} (fpComma.{w} B) :=
    essentiallySmall_costructuredArrow (fpInclusion.{w} (B_cat := B_cat)) B
  have _ : EssentiallySmall.{w} (anelIndex.{w} a₁) :=
    essentiallySmall_structuredArrow (fpCommaBase.{w} a₁) (𝟭 (fpComma.{w} B))
  have _ : IsFiltered (anelIndex.{w} a₁) :=
    isFiltered_structuredArrow_id (fpCommaBase.{w} a₁)
  have _ : IsCardinalFiltered (anelIndex.{w} a₁) Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  let hc := isColimitAnelPushoutCocone.{w} hpo
  let α₀ : anelIndex.{w} a₁ := StructuredArrow.mk (𝟙 (fpCommaBase.{w} a₁))
  let r₀ : P₁ ⟶ (anelPushoutDiagram.{w} k₁ a₁).obj α₀ := pushout.inl k₁ α₀.hom.left.hom
  have hr₀ : r₀ ≫ (anelPushoutCocone.{w} hpo).ι.app α₀ = v₁ := by
    change pushout.inl k₁ α₀.hom.left.hom ≫ (anelPushoutCocone.{w} hpo).ι.app α₀ = v₁
    rw [anelPushoutCocone_ι_app, pushout.inl_desc]
  have hcomm : (m ≫ r₀) ≫ (anelPushoutCocone.{w} hpo).ι.app α₀ =
      (m' ≫ r₀) ≫ (anelPushoutCocone.{w} hpo).ι.app α₀ := by
    rw [Category.assoc, hr₀, Category.assoc, hr₀, hm]
  obtain ⟨α, φ, hφ⟩ :=
    IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w} hc
      (m ≫ r₀) (m' ≫ r₀) hcomm
  let K₂ : B_cat := α.right.left.obj
  have hK₂ : IsFinitelyPresentable.{w} K₂ := α.right.left.property
  let b₁ : K₁ ⟶ K₂ := α.hom.left.hom
  let a₂ : K₂ ⟶ B := α.right.hom
  have hb₁ : b₁ ≫ a₂ = a₁ := by simpa [b₁, a₂] using CostructuredArrow.w α.hom
  let P₂ : B_cat := pushout k₁ b₁
  have hP₂ : IsFinitelyPresentable.{w} P₂ := isFinitelyPresentable_pushout k₁ b₁
  let u₂ : P₁ ⟶ P₂ := pushout.inl k₁ b₁
  let k₂ : K₂ ⟶ P₂ := pushout.inr k₁ b₁
  let v₂ : P₂ ⟶ C := (anelPushoutCocone.{w} hpo).ι.app α
  have hu₂ : u₂ ≫ v₂ = v₁ := by
    change pushout.inl k₁ α.hom.left.hom ≫ (anelPushoutCocone.{w} hpo).ι.app α = v₁
    rw [anelPushoutCocone_ι_app, pushout.inl_desc]
  have hkv : k₂ ≫ v₂ = a₂ ≫ n := by
    change pushout.inr k₁ α.hom.left.hom ≫ (anelPushoutCocone.{w} hpo).ι.app α = α.right.hom ≫ n
    rw [anelPushoutCocone_ι_app, pushout.inr_desc]
  have htop : IsPushout k₁ b₁ u₂ k₂ := IsPushout.of_hasPushout k₁ b₁
  have houter : IsPushout k₁ (b₁ ≫ a₂) (u₂ ≫ v₂) n := by rw [hb₁, hu₂]; exact hpo
  have hrφ : r₀ ≫ (anelPushoutDiagram.{w} k₁ a₁).map φ = u₂ := by
    change pushout.inl k₁ α₀.hom.left.hom ≫ (anelPushoutDiagram.{w} k₁ a₁).map φ =
      pushout.inl k₁ α.hom.left.hom
    rw [anelPushoutDiagram_map, pushout.inl_desc]
  have hmu : m ≫ u₂ = m' ≫ u₂ := by
    have hφ' : m ≫ (r₀ ≫ (anelPushoutDiagram.{w} k₁ a₁).map φ) =
        m' ≫ (r₀ ≫ (anelPushoutDiagram.{w} k₁ a₁).map φ) := by
      simpa only [Category.assoc] using hφ
    rwa [hrφ] at hφ'
  exact ⟨K₂, P₂, hK₂, hP₂, b₁, a₂, k₂, u₂, v₂, hb₁, hu₂, htop,
    houter.of_top hkv htop, hmu⟩

/-- **Lifting of coslice triangles**: for any morphism `φ : x₁ ⟶ x₂` in `Under B` between objects
satisfying `Under.cosliceGeneratorProp B` in a locally finitely presentable category `B_cat`, there
exist finitely presentable objects `K, K₁, K₂ : B_cat`, a commuting triangle `m₁ ≫ m = m₂` among
them, and `a : K ⟶ B`, `a₁ : K₁ ⟶ x₁.right`, `a₂ : K₂ ⟶ x₂.right` such that all three squares over
`x₁.hom`, `x₂.hom`, and `φ.right` are pushouts in `B_cat`. -/
theorem exists_pushout_triangle_of_hom [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} {x₁ x₂ : CategoryTheory.Under B}
    (hx₁ : Under.cosliceGeneratorProp.{w} B x₁)
    (hx₂ : Under.cosliceGeneratorProp.{w} B x₂) (φ : x₁ ⟶ x₂) :
    ∃ (K K₁ K₂ : B_cat) (_ : IsFinitelyPresentable.{w} K) (_ : IsFinitelyPresentable.{w} K₁)
      (_ : IsFinitelyPresentable.{w} K₂) (m₁ : K ⟶ K₁) (m₂ : K ⟶ K₂) (m : K₁ ⟶ K₂)
      (a : K ⟶ B) (a₁ : K₁ ⟶ x₁.right) (a₂ : K₂ ⟶ x₂.right),
      m₁ ≫ m = m₂ ∧ a₁ ≫ φ.right = m ≫ a₂ ∧
        IsPushout m₁ a a₁ x₁.hom ∧ IsPushout m₂ a a₂ x₂.hom ∧
        IsPushout m a₁ a₂ φ.right := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : HasPushouts B_cat := hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat
  rcases hx₁ with ⟨L₁, L₁', hL₁, hL₁', μ₁, α₁, α₁', hpo₁⟩
  rcases hx₂ with ⟨L₂, L₂', hL₂, hL₂', μ₂, α₂, α₂', hpo₂⟩
  have _ := hL₁
  have _ := hL₂
  -- Step 1: merge `α₁ : L₁ ⟶ B` and `α₂ : L₂ ⟶ B` in the filtered category `fpComma B`.
  let j₁ : fpComma.{w} B := fpCommaBase.{w} α₁
  let j₂ : fpComma.{w} B := fpCommaBase.{w} α₂
  let j₃ : fpComma.{w} B := IsFiltered.max j₁ j₂
  let K₃ : B_cat := j₃.left.obj
  have hK₃ : IsFinitelyPresentable.{w} K₃ := j₃.left.property
  let a₃ : K₃ ⟶ B := j₃.hom
  let b₁ : L₁ ⟶ K₃ := (IsFiltered.leftToMax j₁ j₂).left.hom
  let b₂ : L₂ ⟶ K₃ := (IsFiltered.rightToMax j₁ j₂).left.hom
  have hb₁ : b₁ ≫ a₃ = α₁ := by
    simpa [b₁, a₃, j₁] using CostructuredArrow.w (IsFiltered.leftToMax j₁ j₂)
  have hb₂ : b₂ ≫ a₃ = α₂ := by
    simpa [b₂, a₃, j₂] using CostructuredArrow.w (IsFiltered.rightToMax j₁ j₂)
  -- Step 2: factor both initial pushout squares through `K₃`.
  let P₁' : B_cat := pushout μ₁ b₁
  have hP₁' : IsFinitelyPresentable.{w} P₁' := isFinitelyPresentable_pushout μ₁ b₁
  let k₃₁ : K₃ ⟶ P₁' := pushout.inr μ₁ b₁
  let v₃₁ : P₁' ⟶ x₁.right :=
    pushout.desc α₁' (a₃ ≫ x₁.hom) (by rw [hpo₁.w, ← hb₁, Category.assoc])
  have htop₃₁ : IsPushout μ₁ b₁ (pushout.inl μ₁ b₁) k₃₁ := IsPushout.of_hasPushout μ₁ b₁
  have houter₃₁ : IsPushout μ₁ (b₁ ≫ a₃) (pushout.inl μ₁ b₁ ≫ v₃₁) x₁.hom := by
    have hinl : pushout.inl μ₁ b₁ ≫ v₃₁ = α₁' := by simp [v₃₁]
    rw [hb₁, hinl]; exact hpo₁
  have hbot₃₁ : IsPushout k₃₁ a₃ v₃₁ x₁.hom :=
    houter₃₁.of_top (by simp [k₃₁, v₃₁]) htop₃₁
  let P₂' : B_cat := pushout μ₂ b₂
  have hP₂' : IsFinitelyPresentable.{w} P₂' := isFinitelyPresentable_pushout μ₂ b₂
  let k₃₂ : K₃ ⟶ P₂' := pushout.inr μ₂ b₂
  let v₃₂ : P₂' ⟶ x₂.right :=
    pushout.desc α₂' (a₃ ≫ x₂.hom) (by rw [hpo₂.w, ← hb₂, Category.assoc])
  have htop₃₂ : IsPushout μ₂ b₂ (pushout.inl μ₂ b₂) k₃₂ := IsPushout.of_hasPushout μ₂ b₂
  have houter₃₂ : IsPushout μ₂ (b₂ ≫ a₃) (pushout.inl μ₂ b₂ ≫ v₃₂) x₂.hom := by
    have hinl : pushout.inl μ₂ b₂ ≫ v₃₂ = α₂' := by simp [v₃₂]
    rw [hb₂, hinl]; exact hpo₂
  have hbot₃₂ : IsPushout k₃₂ a₃ v₃₂ x₂.hom :=
    houter₃₂.of_top (by simp [k₃₂, v₃₂]) htop₃₂
  -- Step 3: apply Anel's factorization lemma to `v₃₁ ≫ φ.right : P₁' ⟶ x₂.right` and `hbot₃₂`.
  obtain ⟨K₄, Q₄, hK₄, hQ₄, b₃, a₄, k₄₂, u₄₂, v₄₂, m₀, hb₃, _, _, hbot₄₂, hm₀⟩ :=
    Under.anel_factorization.{w} hbot₃₂ (v₃₁ ≫ φ.right)
  -- Step 4: equalize the parallel lifts `k₃₁ ≫ m₀` and `b₃ ≫ k₄₂ : K₃ ⟶ Q₄` over `x₂.right`.
  have hpar : (k₃₁ ≫ m₀) ≫ v₄₂ = (b₃ ≫ k₄₂) ≫ v₄₂ := by
    rw [Category.assoc, hm₀, ← Category.assoc, hbot₃₁.w, Category.assoc,
      CategoryTheory.Under.w φ, Category.assoc, hbot₄₂.w, ← Category.assoc, hb₃]
  obtain ⟨K₅, K₂, hK₅, hK₂, b₄, a₅, m₂, u₅₂, a₂, hb₄, hu₅₂, htop₅₂, hpo_outer, heq₅⟩ :=
    Under.anel_parallel_equalization.{w} hbot₄₂ hpar
  -- Step 5: push `k₃₁ : K₃ ⟶ P₁'` forward along `b₃ ≫ b₄ : K₃ ⟶ K₅` and cancel pushouts.
  have hb₃₄ : (b₃ ≫ b₄) ≫ a₅ = a₃ := by rw [Category.assoc, hb₄, hb₃]
  let K₁ : B_cat := pushout k₃₁ (b₃ ≫ b₄)
  have hK₁ : IsFinitelyPresentable.{w} K₁ := isFinitelyPresentable_pushout k₃₁ (b₃ ≫ b₄)
  let u₅₁ : P₁' ⟶ K₁ := pushout.inl k₃₁ (b₃ ≫ b₄)
  let m₁ : K₅ ⟶ K₁ := pushout.inr k₃₁ (b₃ ≫ b₄)
  let a₁ : K₁ ⟶ x₁.right :=
    pushout.desc v₃₁ (a₅ ≫ x₁.hom) (by rw [hbot₃₁.w, ← hb₃₄, Category.assoc])
  have htop₅₁ : IsPushout k₃₁ (b₃ ≫ b₄) u₅₁ m₁ := IsPushout.of_hasPushout k₃₁ (b₃ ≫ b₄)
  have houter₅₁ : IsPushout k₃₁ ((b₃ ≫ b₄) ≫ a₅) (u₅₁ ≫ a₁) x₁.hom := by
    have hinl : u₅₁ ≫ a₁ = v₃₁ := by simp [u₅₁, a₁]
    rw [hb₃₄, hinl]; exact hbot₃₁
  have hpo_left : IsPushout m₁ a₅ a₁ x₁.hom :=
    houter₅₁.of_top (by simp [m₁, a₁]) htop₅₁
  have hm_cond : k₃₁ ≫ (m₀ ≫ u₅₂) = (b₃ ≫ b₄) ≫ m₂ := by
    rw [← Category.assoc, heq₅, Category.assoc, htop₅₂.w, ← Category.assoc]
  let m : K₁ ⟶ K₂ := pushout.desc (m₀ ≫ u₅₂) m₂ hm_cond
  have hm₁m : m₁ ≫ m = m₂ := by simp [m₁, m]
  have ha₁φ : a₁ ≫ φ.right = m ≫ a₂ := by
    apply pushout.hom_ext
    · change u₅₁ ≫ a₁ ≫ φ.right = u₅₁ ≫ m ≫ a₂
      have hlhs : u₅₁ ≫ a₁ ≫ φ.right = v₃₁ ≫ φ.right := by
        have hua₁ : u₅₁ ≫ a₁ = v₃₁ := by simp [u₅₁, a₁]
        rw [← Category.assoc, hua₁]
      have hrhs : u₅₁ ≫ m ≫ a₂ = v₃₁ ≫ φ.right := by
        have hum : u₅₁ ≫ m = m₀ ≫ u₅₂ := by simp [u₅₁, m]
        rw [← Category.assoc, hum, Category.assoc, hu₅₂, hm₀]
      exact hlhs.trans hrhs.symm
    · change m₁ ≫ a₁ ≫ φ.right = m₁ ≫ m ≫ a₂
      rw [← Category.assoc, hpo_left.w, Category.assoc, CategoryTheory.Under.w φ,
        ← Category.assoc, hm₁m, hpo_outer.w]
  have hpo_pasted : IsPushout (m₁ ≫ m) a₅ a₂ (x₁.hom ≫ φ.right) := by
    rw [hm₁m, CategoryTheory.Under.w φ]; exact hpo_outer
  exact ⟨K₅, K₁, K₂, hK₅, hK₁, hK₂, m₁, m₂, m, a₅, a₁, a₂, hm₁m, ha₁φ, hpo_left, hpo_outer,
    hpo_pasted.of_left ha₁φ.symm hpo_left⟩

/-- Every morphism `φ : x₁ ⟶ x₂` between objects of `Under.CosliceGenerator B` belongs to the
iterated coslice generator `Under.cosliceGeneratorProp x₁.right (Under.mk φ.right)`. -/
theorem cosliceGeneratorProp_mk_hom_right [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} {x₁ x₂ : CategoryTheory.Under B}
    (hx₁ : Under.cosliceGeneratorProp.{w} B x₁)
    (hx₂ : Under.cosliceGeneratorProp.{w} B x₂) (φ : x₁ ⟶ x₂) :
    Under.cosliceGeneratorProp.{w} x₁.right (CategoryTheory.Under.mk φ.right) := by
  obtain ⟨_, K₁, K₂, _, hK₁, hK₂, _, _, m, _, a₁, a₂, _, _, _, _, hpo_right⟩ :=
    Under.exists_pushout_triangle_of_hom hx₁ hx₂ φ
  exact ⟨K₁, K₂, hK₁, hK₂, m, a₁, a₂, hpo_right⟩

end AnelAndTriangleLifting

/-! ### 4. Concrete non-vacuity witnesses on `Type 0` -/

section ConcreteWitnesses

/-- Positive witness on `Under Bool` in `Type 0`: the binary-coproduct inclusion
`Bool ⟶ Bool ⨿ Bool` belongs to `Under.cosliceGeneratorProp.{0} Bool`. -/
theorem cosliceGeneratorProp_coprod_bool :
    Under.cosliceGeneratorProp.{0} Bool ((Under.coprodLeftAdjoint Bool).obj Bool) := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : IsFinitelyPresentable.{0} (⊥_ Type 0) := isFinitelyPresentable_initial.{0}
  have _ : IsFinitelyPresentable.{0} Bool :=
    (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
      ((hasCardinalLT_aleph0_iff Bool).2 inferInstance)
  exact ⟨⊥_ Type 0, Bool, inferInstance, inferInstance, initial.to Bool, initial.to Bool,
    coprod.inr, Under.isPushout_coprodLeftAdjoint Bool Bool⟩

/-- Negative witness on `Under Bool` in `Type 0`: the coslice object
`Bool ⟶ ℕ` (`true ↦ 1`, `false ↦ 0`) does not belong to `Under.cosliceGeneratorProp.{0} Bool`. -/
theorem not_cosliceGeneratorProp_bool_to_nat :
    ¬ Under.cosliceGeneratorProp.{0} Bool
      (CategoryTheory.Under.mk (TypeCat.ofHom fun b : Bool ↦ if b then (1 : ℕ) else 0)) := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  rintro ⟨K, K', hK, hK', k, a, a', hpo⟩
  have hBool : IsFinitelyPresentable.{0} Bool :=
    (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
      ((hasCardinalLT_aleph0_iff Bool).2 inferInstance)
  have hNat : IsFinitelyPresentable.{0} ℕ :=
    isFinitelyPresentable_of_isPushout hpo hK hK' hBool
  have hFin : Finite ℕ :=
    (hasCardinalLT_aleph0_iff ℕ).1 ((Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).1 hNat)
  exact Infinite.not_finite hFin

/-- Non-tautology witness on `Under Bool` in `Type 0`: both generator and non-generator coslice
objects exist under `Bool`. -/
theorem exists_cosliceGeneratorProp_and_not_cosliceGeneratorProp_bool :
    (∃ x : CategoryTheory.Under Bool, Under.cosliceGeneratorProp.{0} Bool x) ∧
      (∃ x : CategoryTheory.Under Bool, ¬ Under.cosliceGeneratorProp.{0} Bool x) :=
  ⟨⟨_, cosliceGeneratorProp_coprod_bool⟩, ⟨_, not_cosliceGeneratorProp_bool_to_nat⟩⟩

end ConcreteWitnesses

end Under

end Papers.arxiv_2104_06537
