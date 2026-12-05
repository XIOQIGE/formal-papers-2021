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

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Papers.arxiv_2104_06537.CosliceGenerator

import Mathlib.CategoryTheory.Comma.LocallySmall
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Presentable.CardinalFilteredPresentation
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Local Finite Presentability of Coslices and the Coslice Pseudofunctor

This module formalizes the second half of Section 2 (*Coslices of locally finitely presentable
categories*, lines 1131–1492) of Axel Osmond, *On coslices and commas of locally finitely
presentable categories* (`arXiv:2104.06537v1`), under standard Lean axioms on canonical Mathlib
and PaperLib carriers (`CategoryTheory.IsLocallyFinitelyPresentable`,
`CategoryTheory.IsFinitelyAccessibleCategory`, `CategoryTheory.IsFinitelyPresentable`,
`CategoryTheory.Under`, `CategoryTheory.Retract`, `CategoryTheory.Functor.Final`, and
`CategoryTheory.Pseudofunctor`).

## Mathematical overview

1. **Closure of `Under.CosliceGenerator B` under retracts**: Given a retract `y` of `x` in
   `Under.CosliceGenerator B`, the idempotent `e = r ≫ i : x ⟶ x` lifts by Anel's factorization
   and parallel-equalization lemmas to `l : P₁ ⟶ P₁` fixing `k₁ : K₁ ⟶ P₁`; coequalizing `l` and
   `𝟙 P₁` exhibits `y.hom` as a pushout of a morphism between finitely presentable objects
   (`Under.cosliceGeneratorProp_of_retract`).
2. **Dense filtered generation of `Under B`**: Decomposing `f.hom : B ⟶ f.right` over finitely
   presentable arrows yields `Under.arrowColimitOfShape f` and the pushout functor
   `Under.arrowToCosliceGenerator f`, proving `IsFinitelyAccessibleCategory (Under B)`,
   essential surjectivity and finality of `Under.arrowToCosliceGenerator f`, and density of
   `(Under.cosliceGeneratorProp B).ι`.
3. **Local finite presentability, finitely presentable base, and pseudofunctor**: Completeness of
   `Under B` yields `IsLocallyFinitelyPresentable (Under B)` and `(Under B)_ω ≌ CosliceGenerator B`
   (`Under.isFinitelyPresentableUnderEquiv`), the coproduct generator bridge, the equivalence
   `(Under K)_ω ≌ Under K_ω` for finitely presentable `K`
   (`Under.isFinitelyPresentableUnderOfFPEquiv`), the contravariant pseudofunctor
   `Under.coslicePseudofunctor`, and concrete witnesses in `Under (ℕ : Type 0)`.

## Main declarations

- `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_of_retract`,
  `Papers.arxiv_2104_06537.Under.instIsStableUnderRetractsCosliceGeneratorProp`.
- `Papers.arxiv_2104_06537.Under.arrowColimitOfShape`,
  `Papers.arxiv_2104_06537.Under.arrowToCosliceGenerator`,
  `Papers.arxiv_2104_06537.Under.essSurj_arrowToCosliceGenerator`,
  `Papers.arxiv_2104_06537.Under.isCardinalFilteredGenerator_cosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Under.isFinitelyAccessibleCategory`,
  `Papers.arxiv_2104_06537.Under.final_arrowToCosliceGenerator`,
  `Papers.arxiv_2104_06537.Under.isFiltered_costructuredArrow_cosliceGenerator`,
  `Papers.arxiv_2104_06537.Under.isDense_cosliceGenerator_ι`,
  `Papers.arxiv_2104_06537.Under.boolToFin3`,
  `Papers.arxiv_2104_06537.Under.not_full_arrowToCosliceGenerator_boolToFin3`.
- `Papers.arxiv_2104_06537.Under.isLocallyFinitelyPresentable`,
  `Papers.arxiv_2104_06537.Under.isFinitelyPresentable_eq_cosliceGeneratorProp`,
  `Papers.arxiv_2104_06537.Under.isFinitelyPresentable_under_iff`,
  `Papers.arxiv_2104_06537.Under.isFinitelyPresentableUnderEquiv`,
  `Papers.arxiv_2104_06537.Under.cosliceGeneratorProp_coprodLeftAdjoint`,
  `Papers.arxiv_2104_06537.Under.isFinitelyPresentable_under_iff_right_of_isFinitelyPresentable`,
  `Papers.arxiv_2104_06537.Under.isFinitelyPresentableUnderOfFPEquiv`,
  `Papers.arxiv_2104_06537.Under.coslicePseudofunctor`,
  `Papers.arxiv_2104_06537.Under.natSumBool`,
  `Papers.arxiv_2104_06537.Under.isFinitelyPresentable_natSumBool`,
  `Papers.arxiv_2104_06537.Under.natSumNat`,
  `Papers.arxiv_2104_06537.Under.not_isFinitelyPresentable_natSumNat`.

## Source correspondence

- `arXiv:2104.06537v1`, Section 2 (`CosliceLFP.tex`, lines 1131–1492):
  - Lemma 2.10 (lines 1131–1260):
    `Under.cosliceGeneratorProp_of_retract`, `Under.instIsStableUnderRetractsCosliceGeneratorProp`.
  - Lemma 2.11 (lines 1271–1371):
    `Under.arrowColimitOfShape`, `Under.arrowToCosliceGenerator`,
    `Under.essSurj_arrowToCosliceGenerator`,
    `Under.isCardinalFilteredGenerator_cosliceGeneratorProp`,
    `Under.isFinitelyAccessibleCategory`, `Under.final_arrowToCosliceGenerator`,
    `Under.isFiltered_costructuredArrow_cosliceGenerator`, `Under.isDense_cosliceGenerator_ι`.
  - Theorem 2.12 (lines 1375–1378): `Under.isLocallyFinitelyPresentable`,
    `Under.isFinitelyPresentable_eq_cosliceGeneratorProp`, `Under.isFinitelyPresentable_under_iff`,
    `Under.isFinitelyPresentableUnderEquiv`.
  - Proposition 2.13 generator bridge (lines 1388–1399) & Corollary 2.14 (lines 1403–1421):
    `Under.cosliceGeneratorProp_coprodLeftAdjoint`,
    `Under.isFinitelyPresentable_under_iff_right_of_isFinitelyPresentable`,
    `Under.isFinitelyPresentableUnderOfFPEquiv`.
  - Contravariant coslice pseudofunctor (lines 1486–1492): `Under.coslicePseudofunctor`.

## Formalization Notes

- In `arXiv:2104.06537v1`, `CosliceLFP.tex`, line 1336 (inside the proof of Lemma 2.11), the
  intermediate step asserts that `\langle f, - \rangle : \mathcal{B}^2_\omega \downarrow f \to
  \mathcal{G}_B \downarrow f` is full by Lemma 2.7; Lemma 2.7 lifts pushout morphisms only after
  refining intermediate pushouts, and `Under.not_full_arrowToCosliceGenerator_boolToFin3` gives a
  counterexample in `Under (Bool : Type 0)`. All conclusions of Lemma 2.11 hold unconditionally
  (`Under.final_arrowToCosliceGenerator`, `Under.isFiltered_costructuredArrow_cosliceGenerator`,
  `Under.isDense_cosliceGenerator_ι`).
-/

@[expose] public section

namespace Papers.arxiv_2104_06537

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory

namespace Under

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-! ### 1. Closure of the coslice generator under retracts -/

section RetractClosure

universe w v u

variable {B_cat : Type u} [Category.{v} B_cat]

/-- **Closure of `Under.cosliceGeneratorProp` under retracts**: in a locally finitely presentable
category `B_cat`, any retract `y` in `Under B` of an object `x` satisfying
`Under.cosliceGeneratorProp B x` also satisfies `Under.cosliceGeneratorProp B y`, proved by lifting
the associated idempotent `hret.r ≫ hret.i : x ⟶ x` to an endomorphism `l : P₁ ⟶ P₁` of an
intermediate finitely presentable pushout and coequalizing `l` with `𝟙 P₁`. -/
theorem cosliceGeneratorProp_of_retract [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} {y x : CategoryTheory.Under B} (hret : Retract y x)
    (hx : Under.cosliceGeneratorProp.{w} B x) :
    Under.cosliceGeneratorProp.{w} B y := by
  rcases hx with ⟨K, K', hK, hK', k, a, a', hpo⟩
  have _ : IsFinitelyPresentable.{w} K := hK
  have _ : IsFinitelyPresentable.{w} K' := hK'
  have _ : HasFiniteColimits B_cat := hasFiniteColimits_of_isLocallyFinitelyPresentable.{w} B_cat
  let e : x ⟶ x := hret.r ≫ hret.i
  have he_right : e.right = hret.r.right ≫ hret.i.right := rfl
  have he_w : x.hom ≫ e.right = x.hom := CategoryTheory.Under.w e
  have hir_right : hret.i.right ≫ hret.r.right = 𝟙 y.right := congr(($hret.retract).right)
  have hr_w : x.hom ≫ hret.r.right = y.hom := CategoryTheory.Under.w hret.r
  have hi_w : y.hom ≫ hret.i.right = x.hom := CategoryTheory.Under.w hret.i
  obtain ⟨K₀, P₀, hK₀, hP₀, b₀, a₀, k₀, u₀, v₀, l₀, hb₀, hu₀, hpo_top₀, hpo_bot₀, hl₀⟩ :=
    Under.anel_factorization.{w} hpo (a' ≫ e.right)
  have _ : IsFinitelyPresentable.{w} K₀ := hK₀
  have _ : IsFinitelyPresentable.{w} P₀ := hP₀
  have hpar : (k ≫ l₀) ≫ v₀ = (b₀ ≫ k₀) ≫ v₀ := by
    rw [Category.assoc, hl₀, ← Category.assoc, hpo.w, Category.assoc, he_w, ← hb₀,
      Category.assoc, ← hpo_bot₀.w, ← Category.assoc]
  obtain ⟨K₁, P₁, hK₁, hP₁, b₁, a₁, k₁, u₁, v₁, _, hu₁, hpo_mid, hpo_bot₁, heq⟩ :=
    Under.anel_parallel_equalization.{w} hpo_bot₀ hpar
  have _ : IsFinitelyPresentable.{w} K₁ := hK₁
  have _ : IsFinitelyPresentable.{w} P₁ := hP₁
  have hpo_top₁ : IsPushout k (b₀ ≫ b₁) (u₀ ≫ u₁) k₁ := hpo_top₀.paste_vert hpo_mid
  have hcond_l : k ≫ l₀ ≫ u₁ = (b₀ ≫ b₁) ≫ k₁ := by
    rw [← Category.assoc, heq, Category.assoc, hpo_mid.w, ← Category.assoc]
  let l : P₁ ⟶ P₁ := hpo_top₁.desc (l₀ ≫ u₁) k₁ hcond_l
  have hl_inl : (u₀ ≫ u₁) ≫ l = l₀ ≫ u₁ := hpo_top₁.inl_desc _ _ _
  have hl_inr : k₁ ≫ l = k₁ := hpo_top₁.inr_desc _ _ _
  have hlv : l ≫ v₁ = v₁ ≫ e.right := hpo_top₁.hom_ext
    (by rw [← Category.assoc, hl_inl, Category.assoc, hu₁, hl₀, ← Category.assoc,
      Category.assoc u₀, hu₁, hu₀])
    (by rw [← Category.assoc, hl_inr, hpo_bot₁.w, ← Category.assoc, hpo_bot₁.w,
      Category.assoc, he_w])
  let Q : B_cat := coequalizer l (𝟙 P₁)
  have hQ : IsFinitelyPresentable.{w} Q := isFinitelyPresentable_coequalizer l (𝟙 P₁)
  let π : P₁ ⟶ Q := coequalizer.π l (𝟙 P₁)
  have hπ : l ≫ π = π := by simpa using coequalizer.condition l (𝟙 P₁)
  have hw_coeq : l ≫ v₁ ≫ hret.r.right = 𝟙 P₁ ≫ v₁ ≫ hret.r.right := by
    rw [← Category.assoc, hlv, he_right, Category.id_comp, Category.assoc, Category.assoc,
      hir_right, Category.comp_id]
  let q : Q ⟶ y.right := coequalizer.desc (v₁ ≫ hret.r.right) hw_coeq
  have hπq : π ≫ q = v₁ ≫ hret.r.right := coequalizer.π_desc (v₁ ≫ hret.r.right) hw_coeq
  have hpo_y : IsPushout (k₁ ≫ π) a₁ q y.hom := by
    refine IsPushout.mk'
      (by rw [Category.assoc, hπq, ← Category.assoc, hpo_bot₁.w, Category.assoc, hr_w]) ?_ ?_
    · intro T φ φ' h₁ h₂
      have hrφ : hret.r.right ≫ φ = hret.r.right ≫ φ' := hpo_bot₁.hom_ext
        (by rw [← Category.assoc, ← hπq, Category.assoc, h₁, ← Category.assoc, hπq, Category.assoc])
        (by rw [← Category.assoc, hr_w, h₂, ← hr_w, Category.assoc])
      rw [← Category.id_comp φ, ← Category.id_comp φ', ← hir_right, Category.assoc, hrφ,
        Category.assoc]
    · intro T α β hcond
      let γ : x.right ⟶ T := hpo_bot₁.desc (π ≫ α) β (by rwa [← Category.assoc])
      refine ⟨hret.i.right ≫ γ, coequalizer.hom_ext ?_,
        by rw [← Category.assoc, hi_w, hpo_bot₁.inr_desc]⟩
      rw [← Category.assoc, hπq, Category.assoc, ← Category.assoc hret.r.right, ← he_right,
        ← Category.assoc, ← hlv, Category.assoc, hpo_bot₁.inl_desc, ← Category.assoc, hπ]
  exact ⟨K₁, Q, hK₁, hQ, k₁ ≫ π, a₁, q, hpo_y⟩

/-- `Under.cosliceGeneratorProp B` is stable under retracts in `Under B`. -/
instance instIsStableUnderRetractsCosliceGeneratorProp
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    (Under.cosliceGeneratorProp.{w} B).IsStableUnderRetracts where
  of_retract h hx := Under.cosliceGeneratorProp_of_retract h hx

end RetractClosure

/-! ### 2. Pushout functor, dense filtered generation, and non-fullness counterexample -/

section DenseGenerator

universe w v u

variable {B_cat : Type u} [Category.{v} B_cat]

/-- If `C` is essentially `w`-small and `D` is locally `w`-small, then `CostructuredArrow F X` is
essentially `w`-small for every `F : C ⥤ D` and `X : D`. -/
theorem essentiallySmall_costructuredArrow
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    [EssentiallySmall.{w} C] [LocallySmall.{w} D] (F : C ⥤ D) (X : D) :
    EssentiallySmall.{w} (CostructuredArrow F X) := by
  let S : Type w := SmallModel.{w} C
  let e : C ≌ S := equivSmallModel.{w} C
  let F' : S ⥤ D := e.inverse ⋙ F
  have _ : Small.{w} (CostructuredArrow F' X) := by
    let Param : Type w := Σ s : S, Shrink.{w} (F'.obj s ⟶ X)
    refine small_of_surjective
      (f := fun p : Param ↦ CostructuredArrow.mk ((equivShrink _).symm p.2)) fun u ↦ ?_
    exact ⟨⟨u.left, equivShrink _ u.hom⟩, CostructuredArrow.obj_ext _ _ rfl (by simp)⟩
  have _ : EssentiallySmall.{w} (CostructuredArrow F' X) :=
    essentiallySmall_of_small_of_locallySmall (CostructuredArrow F' X)
  exact (essentiallySmall_congr (CostructuredArrow.pre e.inverse F X).asEquivalence).mp
    inferInstance

/-- Diagram in `Under B` indexed by `w`-finitely presentable arrows over `Arrow.mk f.hom`, sending
each square `(k, b, b')` to the cobase-change coslice object `Under.mk (pushout.inr k b)`. -/
@[implicit_reducible, simps]
noncomputable def arrowPushoutDiagram [HasPushouts B_cat] {B : B_cat}
    (f : CategoryTheory.Under B) :
    CostructuredArrow
      (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
      (CategoryTheory.Arrow.mk f.hom) ⥤ CategoryTheory.Under B where
  obj y := CategoryTheory.Under.mk (pushout.inr y.left.obj.hom y.hom.left)
  map {y₁ y₂} φ := CategoryTheory.Under.homMk
    (pushout.desc (φ.left.hom.right ≫ pushout.inl y₂.left.obj.hom y₂.hom.left)
      (pushout.inr y₂.left.obj.hom y₂.hom.left) (by
        have hw₁ := CategoryTheory.Arrow.w φ.left.hom
        have hw₂ : φ.left.hom.left ≫ y₂.hom.left = y₁.hom.left :=
          congr($(CostructuredArrow.w φ).left)
        rw [← Category.assoc, ← hw₁, Category.assoc, pushout.condition,
          ← Category.assoc, hw₂]))
    (pushout.inr_desc _ _ _)
  map_id _ := CategoryTheory.Under.UnderMorphism.ext (by dsimp; apply pushout.hom_ext <;> simp)
  map_comp _ _ :=
    CategoryTheory.Under.UnderMorphism.ext (by dsimp; apply pushout.hom_ext <;> simp)

/-- Definitional expansion of `Under.arrowPushoutDiagram` on objects. -/
theorem arrowPushoutDiagram_def [HasPushouts B_cat] {B : B_cat} (f : CategoryTheory.Under B) :
    (Under.arrowPushoutDiagram.{w} f).obj =
      fun y ↦ CategoryTheory.Under.mk (pushout.inr y.left.obj.hom y.hom.left) := rfl

/-- Canonical cocone with vertex `f` over `Under.arrowPushoutDiagram f` induced by pushout
universal properties. -/
@[implicit_reducible, simps]
noncomputable def arrowPushoutCocone [HasPushouts B_cat] {B : B_cat}
    (f : CategoryTheory.Under B) :
    Cocone (Under.arrowPushoutDiagram.{w} f) where
  pt := f
  ι :=
    { app y := CategoryTheory.Under.homMk
        (pushout.desc y.hom.right f.hom (CategoryTheory.Arrow.w_mk_right y.hom).symm)
        (pushout.inr_desc _ _ _)
      naturality {y₁ y₂} φ := CategoryTheory.Under.UnderMorphism.ext (by
        simp only [arrowPushoutDiagram_obj, arrowPushoutDiagram_map, Functor.const_obj_obj,
          Functor.const_obj_map, Category.comp_id, CategoryTheory.Under.comp_right,
          CategoryTheory.Under.homMk_right]
        apply pushout.hom_ext
        · have hw : φ.left.hom.right ≫ y₂.hom.right = y₁.hom.right :=
            congr($(CostructuredArrow.w φ).right)
          rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, pushout.inl_desc, hw]
        · rw [pushout.inr_desc_assoc, pushout.inr_desc, pushout.inr_desc]) }

/-- Definitional expansion of `Under.arrowPushoutCocone` at its cocone point. -/
theorem arrowPushoutCocone_def [HasPushouts B_cat] {B : B_cat} (f : CategoryTheory.Under B) :
    (Under.arrowPushoutCocone.{w} f).pt = f := rfl

/-- The canonical pushout cocone `Under.arrowPushoutCocone f` is a colimit cocone in `Under B`. -/
noncomputable def isColimitArrowPushoutCocone [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasPushouts B_cat] {B : B_cat} (f : CategoryTheory.Under B) :
    IsColimit (Under.arrowPushoutCocone.{w} f) := by
  have _ : IsLocallyFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat) :=
    isLocallyFinitelyPresentable_arrow
  let ι_arr := (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
  let I := CostructuredArrow ι_arr (CategoryTheory.Arrow.mk f.hom)
  have _ : EssentiallySmall.{w} I :=
    essentiallySmall_costructuredArrow.{w} ι_arr (CategoryTheory.Arrow.mk f.hom)
  have _ : IsFiltered I := inferInstance
  have _ : IsConnected I := IsFiltered.isConnected I
  have _ : HasColimitsOfShape I B_cat := hasColimitsOfShape_of_essentiallySmall.{w} I B_cat
  have hc_right :
      IsColimit ((CategoryTheory.Under.forget B).mapCocone (Under.arrowPushoutCocone.{w} f)) := by
    let proj_arr : I ⥤ CategoryTheory.Arrow B_cat :=
      CostructuredArrow.proj ι_arr (CategoryTheory.Arrow.mk f.hom) ⋙ ι_arr
    let F₁ : I ⥤ B_cat := proj_arr ⋙ CategoryTheory.Arrow.leftFunc
    let F₂ : I ⥤ B_cat := proj_arr ⋙ CategoryTheory.Arrow.rightFunc
    let F₃ : I ⥤ B_cat := (Functor.const I).obj B
    let F₄ : I ⥤ B_cat := Under.arrowPushoutDiagram.{w} f ⋙ CategoryTheory.Under.forget B
    let t : F₁ ⟶ F₂ :=
      { app y := y.left.obj.hom, naturality _ _ φ := CategoryTheory.Arrow.w φ.left.hom }
    let l : F₁ ⟶ F₃ :=
      { app y := y.hom.left
        naturality _ _ φ := by
          dsimp [ι_arr, F₁, F₃, proj_arr]; rw [Category.comp_id]
          exact congr($(CostructuredArrow.w φ).left) }
    let r : F₂ ⟶ F₄ :=
      { app y := pushout.inl y.left.obj.hom y.hom.left
        naturality _ _ φ := by dsimp [ι_arr, F₂, F₄, proj_arr]; simp }
    let b_nat : F₃ ⟶ F₄ :=
      { app y := pushout.inr y.left.obj.hom y.hom.left
        naturality _ _ φ := by dsimp [ι_arr, F₃, F₄]; simp }
    have sq : IsPushout t l r b_nat := IsPushout.of_forall_isPushout_app fun y ↦
      IsPushout.of_hasPushout y.left.obj.hom y.hom.left
    let c_arr := (Functor.LeftExtension.mk (𝟭 (CategoryTheory.Arrow B_cat))
      ι_arr.rightUnitor.inv).coconeAt (CategoryTheory.Arrow.mk f.hom)
    have hc_arr : IsColimit c_arr :=
      ι_arr.denseAtEquiv (CategoryTheory.Arrow.mk f.hom)
        (ι_arr.denseAt (CategoryTheory.Arrow.mk f.hom))
    let c₁ : Cocone F₁ :=
      (CategoryTheory.Arrow.leftFunc : CategoryTheory.Arrow B_cat ⥤ B_cat).mapCocone c_arr
    let c₂ : Cocone F₂ :=
      (CategoryTheory.Arrow.rightFunc : CategoryTheory.Arrow B_cat ⥤ B_cat).mapCocone c_arr
    let c₃ : Cocone F₃ := constCocone I B
    have hpo_tip : IsPushout f.hom (𝟙 B) (𝟙 f.right) f.hom :=
      IsPushout.mk' (by simp) (fun _ _ _ h₁ _ ↦ by simpa using h₁)
        (fun _ α β h ↦ ⟨α, by simp, by simpa using h⟩)
    exact IsPushout.isColimitOfIsColimitOfIsPushout sq c₁ c₂ c₃
      ((CategoryTheory.Under.forget B).mapCocone (Under.arrowPushoutCocone.{w} f))
      (isColimitOfPreserves _ hc_arr) (isColimitOfPreserves _ hc_arr)
      (isColimitConstCocone I B) hpo_tip
      (fun y ↦ by
        dsimp [ι_arr, c₁, c₂, c_arr, t]; erw [Category.id_comp, Category.id_comp]
        exact CategoryTheory.Arrow.w_mk_right y.hom)
      (fun y ↦ by dsimp [ι_arr, c₁, c₃, c_arr, l]; erw [Category.id_comp, Category.comp_id])
      (fun y ↦ by
        dsimp [ι_arr, c₂, c_arr, r, arrowPushoutCocone]
        erw [Category.id_comp, Category.comp_id, pushout.inl_desc])
      (fun y ↦ by
        dsimp [ι_arr, c₃, b_nat, arrowPushoutCocone]; erw [Category.id_comp, pushout.inr_desc])
  exact
    { desc s := CategoryTheory.Under.homMk
        (hc_right.desc ((CategoryTheory.Under.forget B).mapCocone s)) (by
          let y₀ : I := Classical.arbitrary I
          have hw₀ : ((Under.arrowPushoutDiagram.{w} f).obj y₀).hom ≫
              ((Under.arrowPushoutCocone.{w} f).ι.app y₀).right = f.hom :=
            CategoryTheory.Under.w ((Under.arrowPushoutCocone.{w} f).ι.app y₀)
          have hfac₀ : ((Under.arrowPushoutCocone.{w} f).ι.app y₀).right ≫
              hc_right.desc ((CategoryTheory.Under.forget B).mapCocone s) = (s.ι.app y₀).right :=
            hc_right.fac ((CategoryTheory.Under.forget B).mapCocone s) y₀
          exact (congrArg (· ≫ _) hw₀.symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hfac₀).trans (CategoryTheory.Under.w (s.ι.app y₀)))))
      fac s y := CategoryTheory.Under.UnderMorphism.ext
        (hc_right.fac ((CategoryTheory.Under.forget B).mapCocone s) y)
      uniq s m hm := CategoryTheory.Under.UnderMorphism.ext
        (hc_right.uniq ((CategoryTheory.Under.forget B).mapCocone s) m.right
          fun y ↦ congr($(hm y).right)) }

/-- Explicit filtered colimit presentation of a coslice object `f : Under B` over the comma
category of `w`-finitely presentable arrows over `Arrow.mk f.hom` given `[HasPushouts B_cat]`. -/
@[simps]
noncomputable def arrowColimitOfShapeOfHasPushouts [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasPushouts B_cat] {B : B_cat} (f : CategoryTheory.Under B) :
    (Under.cosliceGeneratorProp.{w} B).ColimitOfShape
      (CostructuredArrow
        (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
        (CategoryTheory.Arrow.mk f.hom)) f where
  diag := Under.arrowPushoutDiagram.{w} f
  ι := (Under.arrowPushoutCocone.{w} f).ι
  isColimit := Under.isColimitArrowPushoutCocone.{w} f
  prop_diag_obj y := (Under.cosliceGeneratorProp_iff_arrow.{w} _).2
    ⟨y.left, y.hom.left, pushout.inl y.left.obj.hom y.hom.left,
      IsPushout.of_hasPushout y.left.obj.hom y.hom.left⟩

/-- Definitional expansion of `Under.arrowColimitOfShapeOfHasPushouts` on diagram objects. -/
theorem arrowColimitOfShapeOfHasPushouts_def [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasPushouts B_cat] {B : B_cat} (f : CategoryTheory.Under B) :
    (Under.arrowColimitOfShapeOfHasPushouts.{w} f).diag = Under.arrowPushoutDiagram.{w} f := rfl

/-- Explicit filtered colimit presentation of a coslice object `f : Under B` over the comma
category of `w`-finitely presentable arrows over `Arrow.mk f.hom`, sending each square `(k, b, b')`
to the cobase-change coslice object `Under.mk (pushout.inr k b)`. -/
noncomputable def arrowColimitOfShape [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} (f : CategoryTheory.Under B) :
    (Under.cosliceGeneratorProp.{w} B).ColimitOfShape
      (CostructuredArrow
        (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
        (CategoryTheory.Arrow.mk f.hom)) f :=
  @Under.arrowColimitOfShapeOfHasPushouts.{w} _ _ _
    (hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat) B f

/-- Characterization of `Under.arrowColimitOfShape` on objects, identifying each diagram object as
the cobase-change coslice object `Under.mk (pushout.inr y.left.obj.hom y.hom.left)`. -/
theorem arrowColimitOfShape_def [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasPushouts B_cat] {B : B_cat} (f : CategoryTheory.Under B)
    (y : CostructuredArrow
      (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
      (CategoryTheory.Arrow.mk f.hom)) :
    (Under.arrowColimitOfShape.{w} f).diag.obj y =
      CategoryTheory.Under.mk (pushout.inr y.left.obj.hom y.hom.left) := by
  change (@Under.arrowColimitOfShapeOfHasPushouts.{w} _ _ _
    (hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat) B f).diag.obj y = _
  rw [Subsingleton.elim (hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat) ‹HasPushouts B_cat›]
  rfl

/-- Explicit pushout functor `\langle f, - \rangle` sending a square `(k, b, b')` in
`CostructuredArrow (isFinitelyPresentable (Arrow B_cat)).ι (Arrow.mk f.hom)` to the induced
morphism `Under.mk (pushout.inr k b) ⟶ f` in
`CostructuredArrow (Under.cosliceGeneratorProp B).ι f`. -/
noncomputable def arrowToCosliceGenerator [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} (f : CategoryTheory.Under B) :
    CostructuredArrow
      (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
      (CategoryTheory.Arrow.mk f.hom) ⥤
      CostructuredArrow (Under.cosliceGeneratorProp.{w} B).ι f :=
  (Under.arrowColimitOfShape.{w} f).toCostructuredArrow

/-- Definitional expansion of `Under.arrowToCosliceGenerator`. -/
theorem arrowToCosliceGenerator_def [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} (f : CategoryTheory.Under B) :
    Under.arrowToCosliceGenerator.{w} f =
      (Under.arrowColimitOfShape.{w} f).toCostructuredArrow := rfl

/-- Underlying coslice object of `(Under.arrowToCosliceGenerator f).obj y`. -/
@[simp, grind =]
theorem arrowToCosliceGenerator_obj_left_obj [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasPushouts B_cat] {B : B_cat} (f : CategoryTheory.Under B)
    (y : CostructuredArrow
      (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
      (CategoryTheory.Arrow.mk f.hom)) :
    ((Under.arrowToCosliceGenerator.{w} f).obj y).left.obj =
      CategoryTheory.Under.mk (pushout.inr y.left.obj.hom y.hom.left) :=
  Under.arrowColimitOfShape_def.{w} f y

private lemma essSurj_arrowColimitOfShapeOfHasPushouts [IsLocallyFinitelyPresentable.{w} B_cat]
    [HasPushouts B_cat] {B : B_cat} (f : CategoryTheory.Under B) :
    ((Under.arrowColimitOfShapeOfHasPushouts.{w} f).toCostructuredArrow).EssSurj where
  mem_essImage u := by
    obtain ⟨k, a, a', hpo⟩ :=
      (Under.cosliceGeneratorProp_iff_arrow.{w} u.left.obj).1 u.left.property
    have hu_w : u.left.obj.hom ≫ u.hom.right = f.hom := CategoryTheory.Under.w u.hom
    let y : CostructuredArrow
        (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
        (CategoryTheory.Arrow.mk f.hom) :=
      CostructuredArrow.mk (Y := k) (CategoryTheory.Arrow.homMk a (a' ≫ u.hom.right)
        (by dsimp; rw [← hu_w, ← Category.assoc, ← hpo.w, Category.assoc]))
    let e_right : pushout k.obj.hom a ≅ u.left.obj.right := hpo.isoPushout.symm
    have he_hom : pushout.inr k.obj.hom a ≫ e_right.hom = u.left.obj.hom := by simp [e_right]
    let e_under :
        (((Under.arrowColimitOfShapeOfHasPushouts.{w} f).toCostructuredArrow).obj y).left.obj ≅
          u.left.obj := CategoryTheory.Under.isoMk e_right he_hom
    refine ⟨y, ⟨CostructuredArrow.isoMk ((Under.cosliceGeneratorProp.{w} B).isoMk e_under) ?_⟩⟩
    refine CategoryTheory.Under.UnderMorphism.ext ?_
    dsimp [ObjectProperty.ColimitOfShape.toCostructuredArrow,
      arrowColimitOfShapeOfHasPushouts, arrowPushoutCocone, y, e_under, e_right]
    apply pushout.hom_ext
    · simp
    · simp [hu_w]

/-- The pushout functor `Under.arrowToCosliceGenerator f` is essentially surjective. -/
instance essSurj_arrowToCosliceGenerator [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} (f : CategoryTheory.Under B) :
    (Under.arrowToCosliceGenerator.{w} f).EssSurj :=
  @essSurj_arrowColimitOfShapeOfHasPushouts.{w} _ _ _
    (hasPushouts_of_isLocallyFinitelyPresentable.{w} B_cat) B f

/-- `Under.cosliceGeneratorProp B` is a cardinal-filtered generator of `Under B` for `ℵ₀`. -/
theorem isCardinalFilteredGenerator_cosliceGeneratorProp
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    (Under.cosliceGeneratorProp.{w} B).IsCardinalFilteredGenerator Cardinal.aleph0.{w} := by
  have _ : IsLocallyFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat) :=
    isLocallyFinitelyPresentable_arrow
  let ι_arr := (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
  refine ObjectProperty.IsCardinalFilteredGenerator.mk'
    (by
      rw [← ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
      exact Under.cosliceGeneratorProp_le_isFinitelyPresentable.{w} B) fun f ↦ ?_
  let I := CostructuredArrow ι_arr (CategoryTheory.Arrow.mk f.hom)
  have _ : EssentiallySmall.{w} I :=
    essentiallySmall_costructuredArrow.{w} ι_arr (CategoryTheory.Arrow.mk f.hom)
  have _ : IsCardinalFiltered I Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff I).2 inferInstance
  exact ⟨I, inferInstance, inferInstance, inferInstance,
    (Under.arrowColimitOfShape.{w} f).colimitsOfShape⟩

/-- For any locally finitely presentable category `B_cat` and `B : B_cat`, the coslice category
`Under B` is finitely accessible. -/
scoped instance isFinitelyAccessibleCategory [IsLocallyFinitelyPresentable.{w} B_cat]
    (B : B_cat) : IsFinitelyAccessibleCategory.{w} (CategoryTheory.Under B) := by
  have _ : HasFilteredColimitsOfSize.{w, w} B_cat :=
    (HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize (C := B_cat)).1 inferInstance
  have _ : HasCardinalFilteredColimits.{w} (CategoryTheory.Under B) Cardinal.aleph0.{w} :=
    (HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize
      (C := CategoryTheory.Under B)).2 (Under.hasFilteredColimitsOfSize B)
  have _ : HasCardinalFilteredGenerator (CategoryTheory.Under B) Cardinal.aleph0.{w} :=
    (Under.isCardinalFilteredGenerator_cosliceGeneratorProp.{w} B).hasCardinalFilteredGenerator
  exact ⟨⟩

/-- The pushout functor `Under.arrowToCosliceGenerator f` is final (`Cofinal`). -/
instance final_arrowToCosliceGenerator [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} (f : CategoryTheory.Under B) :
    (Under.arrowToCosliceGenerator.{w} f).Final := by
  have _ : IsLocallyFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat) :=
    isLocallyFinitelyPresentable_arrow
  let ι_arr := (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
  let I := CostructuredArrow ι_arr (CategoryTheory.Arrow.mk f.hom)
  have _ : EssentiallySmall.{w} I :=
    essentiallySmall_costructuredArrow.{w} ι_arr (CategoryTheory.Arrow.mk f.hom)
  have _ : IsFiltered I := inferInstance
  have _ : IsCardinalFiltered I Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff I).2 inferInstance
  let p := Under.arrowColimitOfShape.{w} f
  rw [Under.arrowToCosliceGenerator_def, Functor.final_iff_of_isFiltered]
  refine ⟨fun u ↦ ?_, fun {u y} g₁ g₂ ↦ ?_⟩
  · have _ : IsCardinalPresentable ((Under.cosliceGeneratorProp.{w} B).ι.obj u.left)
        Cardinal.aleph0.{w} := Under.isFinitelyPresentable_of_cosliceGeneratorProp u.left.property
    obtain ⟨j, g, hg⟩ :=
      IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w} p.isColimit u.hom
    exact ⟨j, ⟨CostructuredArrow.homMk (ObjectProperty.homMk g) hg⟩⟩
  · have _ : IsCardinalPresentable u.left.obj Cardinal.aleph0.{w} :=
      Under.isFinitelyPresentable_of_cosliceGeneratorProp u.left.property
    obtain ⟨k, a, h⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w}
      p.isColimit g₁.left.hom g₂.left.hom
      ((CostructuredArrow.w g₁).trans (CostructuredArrow.w g₂).symm)
    exact ⟨k, a, CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext h)⟩

/-- For every `f : Under B`, the comma category
`CostructuredArrow (Under.cosliceGeneratorProp B).ι f` is filtered. -/
instance isFiltered_costructuredArrow_cosliceGenerator
    [IsLocallyFinitelyPresentable.{w} B_cat] {B : B_cat} (f : CategoryTheory.Under B) :
    IsFiltered (CostructuredArrow (Under.cosliceGeneratorProp.{w} B).ι f) := by
  have _ : IsLocallyFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat) :=
    isLocallyFinitelyPresentable_arrow
  let ι_arr := (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Arrow B_cat)).ι
  have _ : IsCardinalFiltered (CostructuredArrow ι_arr (CategoryTheory.Arrow.mk f.hom))
      Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff _).2 inferInstance
  exact (isCardinalFiltered_aleph0_iff _).1
    (IsCardinalFiltered.of_final (Under.arrowToCosliceGenerator.{w} f) Cardinal.aleph0.{w})

/-- The inclusion `(Under.cosliceGeneratorProp B).ι : Under.CosliceGenerator B ⥤ Under B` is a
dense functor. -/
instance isDense_cosliceGenerator_ι [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    (Under.cosliceGeneratorProp.{w} B).ι.IsDense where
  isDenseAt f := ⟨(Functor.Final.isColimitWhiskerEquiv
    (F := Under.arrowToCosliceGenerator.{w} f) _).1
      (IsColimit.ofIsoColimit (Under.arrowColimitOfShape.{w} f).isColimit
        (Cocone.ext (Iso.refl _)))⟩

/-- Concrete non-degenerate coslice object `Bool ⟶ Fin 3` (`true ↦ 0`, `false ↦ 1`) in
`Under (Bool : Type 0)`. -/
def boolToFin3 : CategoryTheory.Under (Bool : Type 0) :=
  CategoryTheory.Under.mk (TypeCat.ofHom fun b : Bool ↦ if b then (0 : Fin 3) else 1)

/-- Definitional expansion of `Under.boolToFin3`. -/
theorem boolToFin3_def : Under.boolToFin3 =
    CategoryTheory.Under.mk (TypeCat.ofHom fun b : Bool ↦ if b then (0 : Fin 3) else 1) := rfl

/-- Codomain of `Under.boolToFin3`. -/
@[simp, grind =]
theorem boolToFin3_right : Under.boolToFin3.right = Fin 3 := rfl

/-- Counterexample showing that the pushout functor `Under.arrowToCosliceGenerator` is not full in
general on `Under (Bool : Type 0)`: the identity arrows on `PUnit` and `Empty` both push out along
maps to `Bool` to coslice objects isomorphic to `𝟙 Bool` over `Under.boolToFin3`, admitting a
coslice-comma morphism whose source arrow presentation `PUnit` has no morphism into `Empty`. -/
theorem not_full_arrowToCosliceGenerator_boolToFin3 :
    ¬ (Under.arrowToCosliceGenerator.{0} Under.boolToFin3).Full := by
  let f₃ : CategoryTheory.Under (Bool : Type 0) :=
    CategoryTheory.Under.mk (TypeCat.ofHom fun b : Bool ↦ if b then (0 : Fin 3) else 1)
  rw [Under.arrowToCosliceGenerator_def]
  change ¬ (@Under.arrowColimitOfShapeOfHasPushouts.{0} _ _ _
    (hasPushouts_of_isLocallyFinitelyPresentable.{0} (Type 0)) _ f₃).toCostructuredArrow.Full
  rw [Subsingleton.elim (hasPushouts_of_isLocallyFinitelyPresentable.{0} (Type 0)) inferInstance]
  intro hFull
  let ι_arr := (ObjectProperty.isFinitelyPresentable.{0} (CategoryTheory.Arrow (Type 0))).ι
  let k₁ : (ObjectProperty.isFinitelyPresentable.{0}
      (CategoryTheory.Arrow (Type 0))).FullSubcategory :=
    ⟨CategoryTheory.Arrow.mk (𝟙 (PUnit.{1} : Type 0)),
      show ObjectProperty.isFinitelyPresentable.{0} _ _ from (Arrow.isFinitelyPresentable_iff _).2
        ⟨(Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
          ((hasCardinalLT_aleph0_iff PUnit.{1}).2 inferInstance),
         (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
          ((hasCardinalLT_aleph0_iff PUnit.{1}).2 inferInstance)⟩⟩
  let k₂ : (ObjectProperty.isFinitelyPresentable.{0}
      (CategoryTheory.Arrow (Type 0))).FullSubcategory :=
    ⟨CategoryTheory.Arrow.mk (𝟙 (Empty : Type 0)),
      show ObjectProperty.isFinitelyPresentable.{0} _ _ from (Arrow.isFinitelyPresentable_iff _).2
        ⟨(Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
          ((hasCardinalLT_aleph0_iff Empty).2 inferInstance),
         (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
          ((hasCardinalLT_aleph0_iff Empty).2 inferInstance)⟩⟩
  let b₁ : (PUnit.{1} : Type 0) ⟶ Bool := TypeCat.ofHom fun _ ↦ true
  let b₁' : (PUnit.{1} : Type 0) ⟶ Fin 3 := TypeCat.ofHom fun _ ↦ (0 : Fin 3)
  let b₂ : (Empty : Type 0) ⟶ Bool := TypeCat.ofHom Empty.elim
  let b₂' : (Empty : Type 0) ⟶ Fin 3 := TypeCat.ofHom Empty.elim
  let y₁ : CostructuredArrow ι_arr (CategoryTheory.Arrow.mk f₃.hom) :=
    CostructuredArrow.mk (Y := k₁) (CategoryTheory.Arrow.homMk b₁ b₁' (by ext x; rfl))
  let y₂ : CostructuredArrow ι_arr (CategoryTheory.Arrow.mk f₃.hom) :=
    CostructuredArrow.mk (Y := k₂) (CategoryTheory.Arrow.homMk b₂ b₂' (by ext ⟨⟩))
  let r₁ : pushout (𝟙 (PUnit.{1} : Type 0)) b₁ ⟶ Bool :=
    pushout.desc b₁ (𝟙 Bool) (Category.id_comp b₁)
  let F := (Under.arrowColimitOfShapeOfHasPushouts.{0} f₃).toCostructuredArrow
  let μ : F.obj y₁ ⟶ F.obj y₂ := CostructuredArrow.homMk
    (ObjectProperty.homMk (CategoryTheory.Under.homMk (r₁ ≫ pushout.inr (𝟙 (Empty : Type 0)) b₂) (by
      change pushout.inr (𝟙 (PUnit.{1} : Type 0)) b₁ ≫
        (r₁ ≫ pushout.inr (𝟙 (Empty : Type 0)) b₂) = pushout.inr (𝟙 (Empty : Type 0)) b₂
      rw [← Category.assoc, pushout.inr_desc, Category.id_comp])))
    (CategoryTheory.Under.UnderMorphism.ext (by
      change (r₁ ≫ pushout.inr (𝟙 (Empty : Type 0)) b₂) ≫
          pushout.desc b₂' f₃.hom (CategoryTheory.Arrow.w_mk_right y₂.hom).symm =
        pushout.desc b₁' f₃.hom (CategoryTheory.Arrow.w_mk_right y₁.hom).symm
      apply pushout.hom_ext
      · rw [← Category.assoc, ← Category.assoc, pushout.inl_desc, Category.assoc,
          pushout.inr_desc, pushout.inl_desc]; rfl
      · rw [← Category.assoc, ← Category.assoc, pushout.inr_desc, Category.id_comp,
          pushout.inr_desc, pushout.inr_desc]))
  obtain ⟨φ, -⟩ := hFull.map_surjective μ
  exact Empty.elim (φ.left.hom.left PUnit.unit)

end DenseGenerator

/-! ### 3. Local finite presentability of coslices, finitely presentable base, and pseudofunctor -/

section PresentableAndPseudofunctor

universe w v u

variable {B_cat : Type u} [Category.{v} B_cat]

/-- For any locally finitely presentable category `B_cat` and `B : B_cat`, the coslice category
`Under B` is locally finitely presentable. -/
scoped instance isLocallyFinitelyPresentable [IsLocallyFinitelyPresentable.{w} B_cat]
    (B : B_cat) : IsLocallyFinitelyPresentable.{w} (CategoryTheory.Under B) := by
  have _ : HasLimitsOfSize.{w, w} B_cat := hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w} B_cat
  have _ : HasLimitsOfSize.{w, w} (CategoryTheory.Under B) :=
    ⟨fun _ _ ↦ ⟨fun F ↦ ⟨⟨⟨Under.limitCone F, Under.isLimitLimitCone F⟩⟩⟩⟩⟩
  exact isLocallyFinitelyPresentable_of_hasLimitsOfSize.{w} (CategoryTheory.Under B)

/-- In `Under B` over a locally finitely presentable category `B_cat`, the object property of
`w`-finitely presentable objects coincides with `Under.cosliceGeneratorProp B`. -/
theorem isFinitelyPresentable_eq_cosliceGeneratorProp
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Under B) =
      Under.cosliceGeneratorProp.{w} B := by
  rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable,
    (Under.isCardinalFilteredGenerator_cosliceGeneratorProp.{w} B).isPresentable_eq_retractClosure,
    ObjectProperty.retractClosure_eq_self]

/-- Characterization of `w`-finitely presentable objects of `Under B` as pushouts of morphisms
between `w`-finitely presentable objects of `B_cat`. -/
theorem isFinitelyPresentable_under_iff [IsLocallyFinitelyPresentable.{w} B_cat]
    {B : B_cat} (x : CategoryTheory.Under B) :
    IsFinitelyPresentable.{w} x ↔ Under.cosliceGeneratorProp.{w} B x := by
  change ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Under B) x ↔ _
  rw [Under.isFinitelyPresentable_eq_cosliceGeneratorProp.{w} B]

/-- Canonical equivalence `(Under B)_ω ≌ Under.CosliceGenerator B` between the full subcategory of
`w`-finitely presentable objects of `Under B` and the coslice generator subcategory. -/
@[simps!]
noncomputable def isFinitelyPresentableUnderEquiv
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat) :
    (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Under B)).FullSubcategory ≌
      Under.CosliceGenerator.{w} B where
  functor := { obj x := ⟨x.obj, (Under.isFinitelyPresentable_under_iff.{w} x.obj).1 x.property⟩
               map f := ObjectProperty.homMk f.hom }
  inverse := { obj x := ⟨x.obj, (Under.isFinitelyPresentable_under_iff.{w} x.obj).2 x.property⟩
               map f := ObjectProperty.homMk f.hom }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)

/-- Definitional expansion of `Under.isFinitelyPresentableUnderEquiv` on objects. -/
theorem isFinitelyPresentableUnderEquiv_def [IsLocallyFinitelyPresentable.{w} B_cat] (B : B_cat)
    (x : (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Under B)).FullSubcategory) :
    ((Under.isFinitelyPresentableUnderEquiv.{w} B).functor.obj x).obj = x.obj := rfl

/-- Direct pushout generator bridge for `Under.coprodLeftAdjoint`: when `K : B_cat` is `w`-finitely
presentable, `coprod.inl : B ⟶ B ⨿ K` lies in `Under.cosliceGeneratorProp B` as the pushout of
`initial.to K : ⊥_ B_cat ⟶ K` along `initial.to B : ⊥_ B_cat ⟶ B`. -/
theorem cosliceGeneratorProp_coprodLeftAdjoint
    [IsLocallyFinitelyPresentable.{w} B_cat] [HasBinaryCoproducts B_cat]
    (B K : B_cat) [IsFinitelyPresentable.{w} K] :
    Under.cosliceGeneratorProp.{w} B ((Under.coprodLeftAdjoint B).obj K) := by
  have _ : HasInitial B_cat := hasInitial_of_isLocallyFinitelyPresentable.{w} B_cat
  have _ : IsFinitelyPresentable.{w} (⊥_ B_cat) := isFinitelyPresentable_initial.{w}
  exact ⟨⊥_ B_cat, K, inferInstance, inferInstance, initial.to K, initial.to B, coprod.inr,
    Under.isPushout_coprodLeftAdjoint B K⟩

/-- Version of `Under.cosliceGeneratorProp_coprodLeftAdjoint` formulated directly on the inverse
image `(Under.codLFPMorphism B).invImage.obj K` without an external `[HasBinaryCoproducts B_cat]`
argument. -/
theorem cosliceGeneratorProp_codLFPMorphism_invImage
    [IsLocallyFinitelyPresentable.{w} B_cat] (B K : B_cat) [IsFinitelyPresentable.{w} K] :
    Under.cosliceGeneratorProp.{w} B ((Under.codLFPMorphism.{w} B).invImage.obj K) := by
  let _ : HasBinaryCoproducts B_cat := hasBinaryCoproducts_of_isLocallyFinitelyPresentable.{w} B_cat
  exact Under.cosliceGeneratorProp_coprodLeftAdjoint.{w} B K

/-- When the base object `K : B_cat` is `w`-finitely presentable, a coslice object `x : Under K`
is `w`-finitely presentable in `Under K` if and only if its codomain `x.right` is `w`-finitely
presentable in `B_cat`. -/
theorem isFinitelyPresentable_under_iff_right_of_isFinitelyPresentable
    [IsLocallyFinitelyPresentable.{w} B_cat] {K : B_cat} [IsFinitelyPresentable.{w} K]
    (x : CategoryTheory.Under K) :
    IsFinitelyPresentable.{w} x ↔ IsFinitelyPresentable.{w} x.right := by
  rw [Under.isFinitelyPresentable_under_iff.{w}]
  exact ⟨fun ⟨_, _, hK₀, hK₀', _, _, _, hpo⟩ ↦
      isFinitelyPresentable_of_isPushout hpo hK₀ hK₀' inferInstance,
    fun hx ↦ ⟨K, x.right, inferInstance, hx, x.hom, 𝟙 K, 𝟙 x.right,
      IsPushout.mk' (by simp) (fun _ _ _ h₁ _ ↦ by simpa using h₁)
        (fun _ α _ h ↦ ⟨α, by simp, by simpa using h⟩)⟩⟩

/-- Canonical equivalence `(Under K)_ω ≌ Under K_ω` between the finitely presentable objects of
`Under K` and the coslice category under `⟨K, hK⟩` in
`(isFinitelyPresentable B_cat).FullSubcategory` when `K` is `w`-finitely presentable. -/
@[simps!]
noncomputable def isFinitelyPresentableUnderOfFPEquiv
    [IsLocallyFinitelyPresentable.{w} B_cat] (K : B_cat) [hK : IsFinitelyPresentable.{w} K] :
    (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Under K)).FullSubcategory ≌
      CategoryTheory.Under
        (⟨K, hK⟩ : (ObjectProperty.isFinitelyPresentable.{w} B_cat).FullSubcategory) where
  functor :=
    { obj x := CategoryTheory.Under.mk (ObjectProperty.homMk
        (X := (⟨K, hK⟩ : (ObjectProperty.isFinitelyPresentable.{w} B_cat).FullSubcategory))
        (Y := ⟨x.obj.right,
          (Under.isFinitelyPresentable_under_iff_right_of_isFinitelyPresentable.{w} x.obj).1
            x.property⟩) x.obj.hom)
      map φ := CategoryTheory.Under.homMk (ObjectProperty.homMk φ.hom.right)
        (InducedCategory.hom_ext (CategoryTheory.Under.w φ.hom))
      map_id _ := CategoryTheory.Under.UnderMorphism.ext (InducedCategory.hom_ext rfl)
      map_comp _ _ := CategoryTheory.Under.UnderMorphism.ext (InducedCategory.hom_ext rfl) }
  inverse :=
    { obj y := ⟨CategoryTheory.Under.mk y.hom.hom,
        (Under.isFinitelyPresentable_under_iff_right_of_isFinitelyPresentable.{w}
          (CategoryTheory.Under.mk y.hom.hom)).2 y.right.property⟩
      map ψ := ObjectProperty.homMk
        (CategoryTheory.Under.homMk ψ.right.hom (congr($(CategoryTheory.Under.w ψ).hom)))
      map_id _ := InducedCategory.hom_ext (CategoryTheory.Under.UnderMorphism.ext rfl)
      map_comp _ _ := InducedCategory.hom_ext (CategoryTheory.Under.UnderMorphism.ext rfl) }
  unitIso := NatIso.ofComponents
    (fun x ↦ (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Under K)).isoMk
      (CategoryTheory.Under.isoMk (Iso.refl x.obj.right) (by dsimp; simp)))
    (fun _ ↦ InducedCategory.hom_ext (CategoryTheory.Under.UnderMorphism.ext (by dsimp; simp)))
  counitIso := NatIso.ofComponents
    (fun y ↦ CategoryTheory.Under.isoMk
      ((ObjectProperty.isFinitelyPresentable.{w} B_cat).isoMk (Iso.refl y.right.obj))
      (InducedCategory.hom_ext (by dsimp; simp)))
    (fun _ ↦ CategoryTheory.Under.UnderMorphism.ext (InducedCategory.hom_ext (by dsimp; simp)))
  functor_unitIso_comp _ :=
    CategoryTheory.Under.UnderMorphism.ext (InducedCategory.hom_ext (by dsimp; simp))

/-- Definitional expansion of `Under.isFinitelyPresentableUnderOfFPEquiv` on objects. -/
theorem isFinitelyPresentableUnderOfFPEquiv_def
    [IsLocallyFinitelyPresentable.{w} B_cat] (K : B_cat) [hK : IsFinitelyPresentable.{w} K]
    (x : (ObjectProperty.isFinitelyPresentable.{w} (CategoryTheory.Under K)).FullSubcategory) :
    (((Under.isFinitelyPresentableUnderOfFPEquiv.{w} K).functor.obj x).right).obj =
      x.obj.right := rfl

end PresentableAndPseudofunctor

section CoslicePseudofunctor

universe w v u

/-- Two-cell equality criterion in `LFPCat` between morphisms of coslice categories whose direct
images preserve underlying objects up to definitional equality. -/
theorem lfpCat_under_eq_eqToHom {B_cat : Type u} [Category.{v} B_cat]
    [IsLocallyFinitelyPresentable.{w} B_cat] {B₁ B₂ : B_cat}
    {F G : LFPCat.of.{w} (CategoryTheory.Under B₁) ⟶ LFPCat.of.{w} (CategoryTheory.Under B₂)}
    (α : F ⟶ G) (hFG : F = G)
    (h : ∀ x : CategoryTheory.Under B₁,
      ∃ hr : (F.dirImage.obj x).right = (G.dirImage.obj x).right,
        (α.app.app x).right = eqToHom hr) :
    α = eqToHom hFG := by
  subst hFG
  refine LFPMorphism.hom_ext (NatTrans.ext (funext fun x ↦ ?_))
  obtain ⟨hr, hx⟩ := h x
  exact CategoryTheory.Under.UnderMorphism.ext (hx.trans (eqToHom_refl _ hr))

/-- Contravariant coslice pseudofunctor `(-) ↓ B_cat : LocallyDiscrete B_catᵒᵖ ⥤ᵖ LFPCat`,
sending each `B : B_catᵒᵖ` to `LFPCat.of (Under B.unop)` and each morphism `f : B₁ ⟶ B₂` in
`B_catᵒᵖ` to `Under.mapLFPMorphism f.unop` (`Under.pushout f.unop ⊣ Under.map f.unop`). -/
noncomputable def coslicePseudofunctor.{w', v', u'}
    (B_cat : Type u') [Category.{v'} B_cat] [IsLocallyFinitelyPresentable.{w'} B_cat] :
    LocallyDiscrete B_catᵒᵖ ⥤ᵖ LFPCat.{w', v', max u' v'} :=
  LocallyDiscrete.mkPseudofunctor
    (fun B ↦ LFPCat.of.{w'} (CategoryTheory.Under B.unop))
    (fun {B₁ B₂} f ↦ (Under.mapLFPMorphism.{w'} f.unop :
      LFPCat.of.{w'} (CategoryTheory.Under B₁.unop) ⟶
        LFPCat.of.{w'} (CategoryTheory.Under B₂.unop)))
    (fun _ ↦ LFPMorphism.isoMk (NatIso.ofComponents
      (fun x ↦ CategoryTheory.Under.isoMk (Iso.refl x.right)
        (by change (𝟙 _ ≫ x.hom) ≫ 𝟙 x.right = x.hom; simp))
      (fun φ ↦ CategoryTheory.Under.UnderMorphism.ext
        (by change φ.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.right; simp))))
    (fun f g ↦ LFPMorphism.isoMk (NatIso.ofComponents
      (fun x ↦ CategoryTheory.Under.isoMk (Iso.refl x.right)
        (by change ((g.unop ≫ f.unop) ≫ x.hom) ≫ 𝟙 x.right = g.unop ≫ f.unop ≫ x.hom; simp))
      (fun φ ↦ CategoryTheory.Under.UnderMorphism.ext
        (by change φ.right ≫ 𝟙 _ = 𝟙 _ ≫ φ.right; simp))))
    (fun _ _ _ ↦ lfpCat_under_eq_eqToHom.{w', v', u'} _ _ fun x ↦
      ⟨rfl, by
        change 𝟙 x.right ≫ 𝟙 x.right ≫ 𝟙 x.right ≫ 𝟙 x.right ≫ 𝟙 x.right = 𝟙 x.right; simp⟩)
    (fun _ ↦ lfpCat_under_eq_eqToHom.{w', v', u'} _ _ fun x ↦
      ⟨rfl, by change 𝟙 x.right ≫ 𝟙 x.right ≫ 𝟙 x.right = 𝟙 x.right; simp⟩)
    (fun _ ↦ lfpCat_under_eq_eqToHom.{w', v', u'} _ _ fun x ↦
      ⟨rfl, by change 𝟙 x.right ≫ 𝟙 x.right ≫ 𝟙 x.right = 𝟙 x.right; simp⟩)

/-- Definitional expansion of `Under.coslicePseudofunctor` on objects and 1-morphisms. -/
theorem coslicePseudofunctor_def (B_cat : Type u) [Category.{v} B_cat]
    [IsLocallyFinitelyPresentable.{w} B_cat] {B₁ B₂ : LocallyDiscrete B_catᵒᵖ} (f : B₁ ⟶ B₂) :
    (Under.coslicePseudofunctor.{w, v, u} B_cat).obj B₁ =
        LFPCat.of.{w} (CategoryTheory.Under B₁.as.unop) ∧
      (Under.coslicePseudofunctor.{w, v, u} B_cat).map f =
        Under.mapLFPMorphism.{w} f.as.unop := ⟨rfl, rfl⟩

/-- Object-level action of `Under.coslicePseudofunctor`. -/
@[simp, grind =]
theorem coslicePseudofunctor_obj (B_cat : Type u) [Category.{v} B_cat]
    [IsLocallyFinitelyPresentable.{w} B_cat] (B : LocallyDiscrete B_catᵒᵖ) :
    (Under.coslicePseudofunctor.{w, v, u} B_cat).obj B =
      LFPCat.of.{w} (CategoryTheory.Under B.as.unop) := rfl

/-- 1-morphism action of `Under.coslicePseudofunctor`. -/
@[simp, grind =]
theorem coslicePseudofunctor_map (B_cat : Type u) [Category.{v} B_cat]
    [IsLocallyFinitelyPresentable.{w} B_cat] {B₁ B₂ : LocallyDiscrete B_catᵒᵖ} (f : B₁ ⟶ B₂) :
    (Under.coslicePseudofunctor.{w, v, u} B_cat).map f =
      Under.mapLFPMorphism.{w} f.as.unop := rfl

end CoslicePseudofunctor

/-! ### 4. Concrete non-degenerate intended-domain witnesses in `Under (ℕ : Type 0)` -/

section ConcreteWitnesses

/-- Coslice object `Sum.inl : ℕ ⟶ ℕ ⊕ Bool` in `Under (ℕ : Type 0)` over the infinite base `ℕ`. -/
def natSumBool : CategoryTheory.Under (ℕ : Type 0) :=
  CategoryTheory.Under.mk (TypeCat.ofHom (Sum.inl : ℕ → ℕ ⊕ Bool))

/-- Definitional expansion of `Under.natSumBool`. -/
theorem natSumBool_def :
    Under.natSumBool = CategoryTheory.Under.mk (TypeCat.ofHom (Sum.inl : ℕ → ℕ ⊕ Bool)) := rfl

/-- Codomain of `Under.natSumBool`. -/
@[simp, grind =]
theorem natSumBool_right : Under.natSumBool.right = (ℕ ⊕ Bool : Type 0) := rfl

/-- Coslice object `Sum.inl : ℕ ⟶ ℕ ⊕ ℕ` in `Under (ℕ : Type 0)` over the infinite base `ℕ`. -/
def natSumNat : CategoryTheory.Under (ℕ : Type 0) :=
  CategoryTheory.Under.mk (TypeCat.ofHom (Sum.inl : ℕ → ℕ ⊕ ℕ))

/-- Definitional expansion of `Under.natSumNat`. -/
theorem natSumNat_def :
    Under.natSumNat = CategoryTheory.Under.mk (TypeCat.ofHom (Sum.inl : ℕ → ℕ ⊕ ℕ)) := rfl

/-- Codomain of `Under.natSumNat`. -/
@[simp, grind =]
theorem natSumNat_right : Under.natSumNat.right = (ℕ ⊕ ℕ : Type 0) := rfl

/-- Neither the domain `ℕ` nor the codomain `ℕ ⊕ Bool` of `Under.natSumBool` is finitely
presentable in `Type 0`. -/
theorem not_isFinitelyPresentable_nat_and_natSumBool_cod :
    ¬ IsFinitelyPresentable.{0} (ℕ : Type 0) ∧
      ¬ IsFinitelyPresentable.{0} (ℕ ⊕ Bool : Type 0) :=
  ⟨fun hNat ↦ Infinite.not_finite
      ((hasCardinalLT_aleph0_iff ℕ).1
        ((Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).1 hNat)),
    fun hSum ↦ Infinite.not_finite
      ((hasCardinalLT_aleph0_iff (ℕ ⊕ Bool)).1
        ((Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).1 hSum))⟩

/-- Even though neither `ℕ` nor `ℕ ⊕ Bool` is finitely presentable in `Type 0`, the coslice object
`Under.natSumBool` (`Sum.inl : ℕ → ℕ ⊕ Bool`) is finitely presentable in `Under (ℕ : Type 0)`. -/
theorem isFinitelyPresentable_natSumBool :
    IsFinitelyPresentable.{0} Under.natSumBool := by
  rw [Under.isFinitelyPresentable_under_iff.{0}]
  refine ⟨Empty, Bool,
    (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
      ((hasCardinalLT_aleph0_iff Empty).2 inferInstance),
    (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
      ((hasCardinalLT_aleph0_iff Bool).2 inferInstance),
    TypeCat.ofHom Empty.elim, TypeCat.ofHom Empty.elim, TypeCat.ofHom Sum.inr,
    IsPushout.mk' (by ext ⟨⟩) (fun _ _ _ h₁ h₂ ↦ ?_)
      (fun _ α β _ ↦ ⟨TypeCat.ofHom (Sum.elim β α), rfl, rfl⟩)⟩
  ext (n | b)
  · exact ConcreteCategory.congr_hom h₂ n
  · exact ConcreteCategory.congr_hom h₁ b

/-- The coslice object `Under.natSumNat` (`Sum.inl : ℕ → ℕ ⊕ ℕ`) is not finitely presentable in
`Under (ℕ : Type 0)`. -/
theorem not_isFinitelyPresentable_natSumNat :
    ¬ IsFinitelyPresentable.{0} Under.natSumNat := by
  classical
  rw [Under.isFinitelyPresentable_under_iff.{0}]
  rintro ⟨K, K', _, hK', _, _, a', hpo⟩
  have _ : Finite K' :=
    (hasCardinalLT_aleph0_iff K').1 ((Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).1 hK')
  let fn : K' → ℕ ⊕ ℕ := a'
  let P : ℕ ⊕ ℕ → Prop := fun z ↦ (∃ x : K', fn x = z) ∨ (∃ n : ℕ, Sum.inl n = z)
  let φ₁ : (ℕ ⊕ ℕ : Type 0) ⟶ Bool := TypeCat.ofHom fun _ ↦ true
  let φ₂ : (ℕ ⊕ ℕ : Type 0) ⟶ Bool := TypeCat.ofHom fun z ↦ decide (P z)
  have hφ : φ₁ = φ₂ := hpo.hom_ext
    (by ext x; exact (decide_eq_true (Or.inl ⟨x, rfl⟩)).symm)
    (by ext n; exact (decide_eq_true (Or.inr ⟨n, rfl⟩)).symm)
  have hsurj : Function.Surjective (fun x : K' ↦ Sum.elim (fun _ ↦ 0) id (fn x)) := fun m ↦ by
    have hm : true = decide (P (Sum.inr m)) :=
      ConcreteCategory.congr_hom hφ (Sum.inr m : ℕ ⊕ ℕ)
    rcases of_decide_eq_true hm.symm with ⟨x, hx⟩ | ⟨_, hn⟩
    · exact ⟨x, by dsimp; rw [hx]; rfl⟩
    · exact nomatch hn
  exact Infinite.not_finite (Finite.of_surjective _ hsurj)

end ConcreteWitnesses

end Under

end Papers.arxiv_2104_06537
