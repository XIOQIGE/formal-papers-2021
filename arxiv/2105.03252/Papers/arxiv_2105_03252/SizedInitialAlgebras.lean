module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Pitts, S. C. Steenkamp,
   "Constructing Initial Algebras Using Inflationary Iteration", arXiv:2105.03252,
   https://arxiv.org/abs/2105.03252, DOI: https://doi.org/10.4204/EPTCS.372.7. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03252.InflationaryIteration
public import Papers.arxiv_2105_03252.SizedFunctors
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Initial Algebras for Sized Endofunctors and Parameterized Fixpoints

This module formalizes Theorem 4.4 (``) and Corollary 4.11
(``) from Section 4 (``) of Andrew M. Pitts and
S. C. Steenkamp, *"Constructing Initial Algebras Using Inflationary Iteration"*
(`arXiv:2105.03252`):

- Theorem 4.4 (``): every `S`-sized endofunctor `F : C ⥤ C` on a cocomplete
  category admits a canonical initial `F`-algebra `sizedInitialAlgebra S F hF` constructed via
  inflationary iteration over the plump size `plumpSize S`, and every `IsSized.{u} F` endofunctor
  admits an initial algebra (`exists_initialAlgebra_of_isSized`,
  `hasInitial_algebra_of_isSized`);
- Corollary 4.11 (``): for any `S`-sized bifunctor `F : C × D ⥤ D` with `D`
  cocomplete, each slice `F(X, -) : D ⥤ D` is `S`-sized (`isSigmaSized_slice_right`), the
  assignment `X ↦ μ Y. F(X, Y)` canonically forms a functor `paramMuFunctor S F : C ⥤ D` via the
  inflationary iteration of `paramStepEndofunctor F : (C ⥤ D) ⥤ (C ⥤ D)`, each `X`-component
  carries an initial `F(X, -)`-algebra `paramMuAlgebra S F hF X` isomorphic to
  `sizedInitialAlgebra S ((Functor.curry.obj F).obj X) _` (`paramMuAlgebraIsoSizedInitial`,
  `isInitial_paramMuAlgebra`), its morphism action is uniquely determined as the induced
  catamorphism (`paramMuFunctor_map_eq_catamorphism`), and the induced functor
  `paramMuFunctor S F : C ⥤ D` is `S`-sized (`isSigmaSized_paramMuFunctor`, proved by well-founded
  induction on `plumpSize S` using `isSigmaSized_colimit` without needing `Set.WiscAxiom`,
  yielding both `isSized_paramMuFunctor` and `exists_paramMuFunctor_of_isSized`);
- a non-degenerate intended-domain instantiation on the list polynomial functor
  `X ↦ PUnit.{u + 1} ⊕ (A × X)` on `Type u`, verifying joint satisfiability of the hypotheses of
  Theorem 4.4 and Corollary 4.11 on genuine domain objects.

## Main declarations

- `sizedInitialAlgebra`, `isInitial_sizedInitialAlgebra`, `exists_initialAlgebra_of_isSized`,
  `hasInitial_algebra_of_isSized`: Theorem 4.4 (``).
- `isSigmaSized_slice_right`, `isSized_slice_right`, `paramStepEndofunctor`, `paramMuFunctor`,
  `paramMuAlgStr`, `paramMuAlgebra`, `paramMuFunctor_map_alg_comm`,
  `paramMuAlgebraIsoSizedInitial`, `isInitial_paramMuAlgebra`,
  `paramMuFunctor_map_eq_catamorphism`, `isSigmaSized_paramInflIter`,
  `isSigmaSized_paramMuFunctor`, `isSized_paramMuFunctor`, `exists_paramMuFunctor_of_isSized`:
  parameterized initial algebras (``).
- `listPolyFunctor`, `isSigmaSized_listPolyFunctor`, `listPolyInitialAlgebra`,
  `isInitial_listPolyInitialAlgebra`, `listPolyParamFunctor`,
  `isSigmaSized_listPolyParamFunctor`, `isSigmaSized_paramMu_listPoly`: concrete instantiations
  on `Type u`.

## Source correspondence

- `content.tex`:
  - ``: `sizedInitialAlgebra`, `isInitial_sizedInitialAlgebra`,
    `exists_initialAlgebra_of_isSized`, `hasInitial_algebra_of_isSized`.
  - ``: `isSigmaSized_slice_right`, `paramStepEndofunctor`, `paramMuFunctor`,
    `paramMuAlgebra`, `paramMuAlgebraIsoSizedInitial`, `isInitial_paramMuAlgebra`,
    `paramMuFunctor_map_eq_catamorphism`, `isSigmaSized_paramInflIter`,
    `isSigmaSized_paramMuFunctor`, `isSized_paramMuFunctor`, `exists_paramMuFunctor_of_isSized`.

## Formalization Notes

None.
-/

public section

universe u u₁ v₁ u₂ v₂

namespace Papers.arxiv_2105_03252

open CategoryTheory CategoryTheory.Limits

section SizedEndofunctorInitialAlgebra

/-- Given a signature `S : Signature.{u}` and an `S`-sized endofunctor `F : C ⥤ C` on a
cocomplete category `C`, `sizedInitialAlgebra S F hF` is the canonical `F`-algebra built by
inflationary iteration over the `S`-filtered plump size `plumpSize S`
(``). -/
@[expose] noncomputable def sizedInitialAlgebra {C : Type u₁} [Category.{v₁} C]
    [HasColimitsOfSize.{u, u} C] (S : Signature.{u}) (F : C ⥤ C) (hF : IsSigmaSized S F) :
    Endofunctor.Algebra F :=
  @inflIterAlgebra _ _ _ (plumpSize S) F (hF (plumpSize S) (isSigFiltered_plumpSize S))

/-- `sizedInitialAlgebra S F hF` is an initial `F`-algebra (``). -/
noncomputable def isInitial_sizedInitialAlgebra {C : Type u₁} [Category.{v₁} C]
    [HasColimitsOfSize.{u, u} C] (S : Signature.{u}) (F : C ⥤ C) (hF : IsSigmaSized S F) :
    IsInitial (sizedInitialAlgebra S F hF) :=
  @isInitial_inflIterAlgebra _ _ _ (plumpSize S) F
    (hF (plumpSize S) (isSigFiltered_plumpSize S))

/-- Every sized endofunctor `F : C ⥤ C` on a cocomplete category admits an initial `F`-algebra
(``). -/
theorem exists_initialAlgebra_of_isSized {C : Type u₁} [Category.{v₁} C]
    [HasColimitsOfSize.{u, u} C] (F : C ⥤ C) (hF : IsSized.{u} F) :
    ∃ A : Endofunctor.Algebra F, Nonempty (IsInitial A) := by
  obtain ⟨S, hS⟩ := hF
  exact ⟨sizedInitialAlgebra S F hS, ⟨isInitial_sizedInitialAlgebra S F hS⟩⟩

/-- Existence of an initial `F`-algebra expressed as `HasInitial (Endofunctor.Algebra F)` for any
sized endofunctor `F : C ⥤ C` (``). -/
theorem hasInitial_algebra_of_isSized {C : Type u₁} [Category.{v₁} C]
    [HasColimitsOfSize.{u, u} C] (F : C ⥤ C) (hF : IsSized.{u} F) :
    HasInitial (Endofunctor.Algebra F) := by
  obtain ⟨S, hS⟩ := hF
  exact (isInitial_sizedInitialAlgebra S F hS).hasInitial

end SizedEndofunctorInitialAlgebra

section ParameterizedInitialAlgebras

private theorem isSigmaSized_of_sigFiltered_imp {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {S S' : Signature.{u}} {F : C ⥤ D}
    (hS : ∀ κ : Size.{u}, IsSigFiltered S κ → IsSigFiltered S' κ)
    (hF : IsSigmaSized S' F) : IsSigmaSized S F :=
  fun κ hκ ↦ hF κ (hS κ hκ)

private def constPairRightIsoSlice {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C × D ⥤ D) (X : C) :
    ((Functor.star.{0} D ⋙ Functor.fromPUnit.{0} X).prod' (𝟭 D)) ⋙ F ≅
      (Functor.curry.obj F).obj X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {Y₁ Y₂} g ↦ by
    dsimp [Functor.prod']
    rw [Category.id_comp, Category.comp_id]

/-- If `F : C × D ⥤ D` is `S`-sized, then for every `X : C` the slice endofunctor
`F(X, -) = (Functor.curry.obj F).obj X : D ⥤ D` is also `S`-sized (``). -/
theorem isSigmaSized_slice_right {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {S : Signature.{u}} {F : C × D ⥤ D}
    (hF : IsSigmaSized S F) (X : C) :
    IsSigmaSized S ((Functor.curry.obj F).obj X) := by
  have hconst : IsSigmaSized Signature.empty.{u}
      (Functor.star.{0} D ⋙ Functor.fromPUnit.{0} X) := by
    refine isSigmaSized_of_sigFiltered_imp (S' := Signature.empty.sum Signature.empty)
      (fun κ _ ↦ (isSigFiltered_sum_iff _ _ κ).mpr
        ⟨isSigFiltered_empty κ, isSigFiltered_empty κ⟩)
      ((IsSigmaSized.terminal D).comp (IsSigmaSized.const X))
  have hpair : IsSigmaSized Signature.empty.{u}
      ((Functor.star.{0} D ⋙ Functor.fromPUnit.{0} X).prod' (𝟭 D)) := by
    refine isSigmaSized_of_sigFiltered_imp (S' := Signature.empty.sum Signature.empty)
      (fun κ _ ↦ (isSigFiltered_sum_iff _ _ κ).mpr
        ⟨isSigFiltered_empty κ, isSigFiltered_empty κ⟩)
      (hconst.prod' (IsSigmaSized.id D))
  have hcomp : IsSigmaSized S
      (((Functor.star.{0} D ⋙ Functor.fromPUnit.{0} X).prod' (𝟭 D)) ⋙ F) :=
    isSigmaSized_of_sigFiltered_imp (S' := Signature.empty.sum S)
      (fun κ hκ ↦ (isSigFiltered_sum_iff _ _ κ).mpr ⟨isSigFiltered_empty κ, hκ⟩)
      (hpair.comp hF)
  exact hcomp.of_natIso (constPairRightIsoSlice F X)

/-- If `F : C × D ⥤ D` is sized, then `F(X, -) : D ⥤ D` is sized for every `X : C`. -/
theorem isSized_slice_right {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C × D ⥤ D} (hF : IsSized.{u} F) (X : C) :
    IsSized.{u} ((Functor.curry.obj F).obj X) :=
  let ⟨S, hS⟩ := hF
  ⟨S, isSigmaSized_slice_right hS X⟩

/-- The step endofunctor `Φ_F : (C ⥤ D) ⥤ (C ⥤ D)` sending `G ↦ (X ↦ F(X, G(X)))`, i.e.,
`G ↦ ((𝟭 C).prod' G) ⋙ F`, used to lift inflationary iteration from `D` to `C ⥤ D`
(``). -/
@[expose] def paramStepEndofunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C × D ⥤ D) :
    (C ⥤ D) ⥤ (C ⥤ D) where
  obj G := ((𝟭 C).prod' G) ⋙ F
  map {G₁ G₂} η :=
    { app := fun X ↦ F.map (CategoryTheory.Prod.mkHom (𝟙 X) (η.app X))
      naturality := fun {X₁ X₂} f ↦ by
        dsimp [Functor.prod']
        rw [← F.map_comp, ← F.map_comp]
        congr 1
        apply CategoryTheory.Prod.hom_ext
        · simp
        · simp }
  map_id G := by
    ext X
    dsimp [Functor.prod']
    rw [← prod_id, F.map_id]
  map_comp η θ := by
    ext X
    dsimp [Functor.prod']
    rw [← F.map_comp]
    congr 1
    apply CategoryTheory.Prod.hom_ext
    · simp
    · simp

@[simp]
theorem paramStepEndofunctor_obj_obj {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C × D ⥤ D) (G : C ⥤ D) (X : C) :
    ((paramStepEndofunctor F).obj G).obj X = F.obj (X, G.obj X) :=
  rfl

@[simp]
theorem paramStepEndofunctor_obj_map {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C × D ⥤ D) (G : C ⥤ D) {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    ((paramStepEndofunctor F).obj G).map f = F.map (CategoryTheory.Prod.mkHom f (G.map f)) :=
  rfl

@[simp]
theorem paramStepEndofunctor_map_app {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C × D ⥤ D) {G₁ G₂ : C ⥤ D} (η : G₁ ⟶ G₂) (X : C) :
    ((paramStepEndofunctor F).map η).app X = F.map (CategoryTheory.Prod.mkHom (𝟙 X) (η.app X)) :=
  rfl

/-- If `G : C ⥤ D` is `S`-sized and `F : C × D ⥤ D` is `S`-sized, then
`(paramStepEndofunctor F).obj G = ((𝟭 C).prod' G) ⋙ F` is `S`-sized (``). -/
theorem isSigmaSized_paramStepEndofunctor_obj {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {S : Signature.{u}} {F : C × D ⥤ D}
    (hF : IsSigmaSized S F) {G : C ⥤ D} (hG : IsSigmaSized S G) :
    IsSigmaSized S ((paramStepEndofunctor F).obj G) := by
  have hpair : IsSigmaSized S ((𝟭 C).prod' G) := by
    refine isSigmaSized_of_sigFiltered_imp (S' := Signature.empty.sum S)
      (fun κ hκ ↦ (isSigFiltered_sum_iff _ _ κ).mpr ⟨isSigFiltered_empty κ, hκ⟩)
      ((IsSigmaSized.id C).prod' hG)
  exact isSigmaSized_of_sigFiltered_imp (S' := S.sum S)
    (fun κ hκ ↦ (isSigFiltered_sum_iff S S κ).mpr ⟨hκ, hκ⟩)
    (hpair.comp hF)

private def evalParamStepIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C × D ⥤ D) (X : C) :
    paramStepEndofunctor F ⋙ (evaluation C D).obj X ≅
      (evaluation C D).obj X ⋙ (Functor.curry.obj F).obj X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    dsimp [paramStepEndofunctor, Functor.curry]
    rw [Category.id_comp, Category.comp_id]
    rfl

/-- For an `S`-sized bifunctor `F : C × D ⥤ D` and an `S`-filtered size `κ`,
`paramStepEndofunctor F : (C ⥤ D) ⥤ (C ⥤ D)` preserves colimits of shape `SizeCat κ`. -/
theorem preservesColimitsOfShape_paramStepEndofunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    {S : Signature.{u}} {F : C × D ⥤ D} (hF : IsSigmaSized S F)
    {κ : Size.{u}} (hκ : IsSigFiltered S κ) :
    PreservesColimitsOfShape (SizeCat κ) (paramStepEndofunctor F) := by
  refine preservesColimitsOfShape_of_evaluation (paramStepEndofunctor F) (SizeCat κ) fun X ↦ ?_
  have := (isSigmaSized_slice_right hF X).preservesColimitsOfShape hκ
  have := evaluation_preservesColimitsOfShape (J := SizeCat κ) (K := C) (C := D) X
  exact preservesColimitsOfShape_of_natIso (evalParamStepIso F X).symm

/-- The induced parameterized initial-algebra functor `μ Y. F(-, Y) : C ⥤ D`, constructed as
`inflIterColimit (plumpSize S) (paramStepEndofunctor F)` (``). -/
@[expose] noncomputable def paramMuFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (S : Signature.{u}) (F : C × D ⥤ D) : C ⥤ D :=
  inflIterColimit (plumpSize S) (paramStepEndofunctor F)

/-- Each stage `(inflIter κ (paramStepEndofunctor F)).obj i : C ⥤ D` of the functor-valued
inflationary iteration is `S`-sized, proved by well-founded induction on `i : κ` using
`isSigmaSized_colimit` (``). -/
theorem isSigmaSized_paramInflIter {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    {S : Signature.{u}} {F : C × D ⥤ D} (hF : IsSigmaSized S F)
    (κ : Size.{u}) (i : κ) :
    IsSigmaSized S ((inflIter κ (paramStepEndofunctor F)).obj i) := by
  induction i using κ.wellFounded.induction with
  | h i ih =>
    have hobj := (isInflationaryIteration_inflIter κ (paramStepEndofunctor F)).obj_eq i
    rw [hobj]
    refine isSigmaSized_colimit
      ((((inflIter κ (paramStepEndofunctor F)).restrict i).mapFunctor
        (paramStepEndofunctor F)).toFunctor) fun j ↦ ?_
    exact isSigmaSized_paramStepEndofunctor_obj hF (ih j.toVal.1 j.toVal.2)

/-- `S`-sizedness of the parameterized fixpoint functor (``): if `F : C × D ⥤ D` is
`S`-sized and `D` is cocomplete, then `paramMuFunctor S F : C ⥤ D` is `S`-sized. Note that the
uniform-`Σ` proof via `isSigmaSized_colimit` holds unconditionally (without `Set.WiscAxiom`). -/
theorem isSigmaSized_paramMuFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    {S : Signature.{u}} {F : C × D ⥤ D} (hF : IsSigmaSized S F) :
    IsSigmaSized S (paramMuFunctor S F) :=
  isSigmaSized_colimit (inflIter (plumpSize S) (paramStepEndofunctor F)).toFunctor
    fun i ↦ isSigmaSized_paramInflIter hF (plumpSize S) i.toVal

/-- Sizedness of the parameterized fixpoint functor (``): if `F : C × D ⥤ D` is
`S`-sized and `D` is cocomplete, then `paramMuFunctor S F : C ⥤ D` is sized. -/
theorem isSized_paramMuFunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    {S : Signature.{u}} {F : C × D ⥤ D} (hF : IsSigmaSized S F) :
    IsSized.{u} (paramMuFunctor S F) :=
  ⟨S, isSigmaSized_paramMuFunctor hF⟩

section PointwiseInitiality

/-- The `F(X, -)`-algebra structure map `F(X, μ_F(X)) ⟶ μ_F(X)` obtained by evaluating the
`(paramStepEndofunctor F)`-algebra structure at `X : C`. -/
noncomputable def paramMuAlgStr {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (S : Signature.{u}) (F : C × D ⥤ D) (hF : IsSigmaSized S F) (X : C) :
    ((Functor.curry.obj F).obj X).obj ((paramMuFunctor S F).obj X) ⟶
      (paramMuFunctor S F).obj X :=
  have := preservesColimitsOfShape_paramStepEndofunctor hF (isSigFiltered_plumpSize S)
  (inflIterAlgStr (plumpSize S) (paramStepEndofunctor F)).app X

/-- The `F(X, -)`-algebra on `(paramMuFunctor S F).obj X` for each `X : C` (``). -/
@[expose] noncomputable def paramMuAlgebra {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (S : Signature.{u}) (F : C × D ⥤ D) (hF : IsSigmaSized S F) (X : C) :
    Endofunctor.Algebra ((Functor.curry.obj F).obj X) where
  a := (paramMuFunctor S F).obj X
  str := paramMuAlgStr S F hF X

/-- Naturality of the algebra structure on `paramMuFunctor S F`: for every `f : X₁ ⟶ X₂` in `C`,
`(paramMuFunctor S F).map f` intertwines `paramMuAlgStr` along `F(f, -)`. -/
theorem paramMuFunctor_map_alg_comm {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (S : Signature.{u}) (F : C × D ⥤ D) (hF : IsSigmaSized S F)
    {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    F.map (CategoryTheory.Prod.mkHom f ((paramMuFunctor S F).map f)) ≫
        paramMuAlgStr S F hF X₂ =
      paramMuAlgStr S F hF X₁ ≫ (paramMuFunctor S F).map f := by
  have := preservesColimitsOfShape_paramStepEndofunctor hF (isSigFiltered_plumpSize S)
  exact (inflIterAlgStr (plumpSize S) (paramStepEndofunctor F)).naturality f

private lemma eval_paramIter_hom_ext {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (κ : Size.{u}) (F : C × D ⥤ D) (X : C) {i : κ} {Z : D}
    {f g : ((inflIter κ (paramStepEndofunctor F)).obj i).obj X ⟶ Z}
    (h : ∀ {j : κ} (hji : j < i),
      (inflIterIncl κ (paramStepEndofunctor F) hji).app X ≫ f =
        (inflIterIncl κ (paramStepEndofunctor F) hji).app X ≫ g) :
    f = g := by
  let hobj := (isInflationaryIteration_inflIter κ (paramStepEndofunctor F)).obj_eq i
  rw [← Iso.cancel_iso_hom_left (eqToIso (congrArg (fun G : C ⥤ D ↦ G.obj X) hobj)).symm]
  simp only [Iso.symm_hom]
  apply colimit_obj_ext
  intro ⟨⟨j, hji⟩⟩
  have hj : (colimit.ι
      ((((inflIter κ (paramStepEndofunctor F)).restrict i).mapFunctor
        (paramStepEndofunctor F)).toFunctor) (SizeCat.of ⟨j, hji⟩) ≫
      eqToHom hobj.symm).app X ≫ f =
      (colimit.ι
      ((((inflIter κ (paramStepEndofunctor F)).restrict i).mapFunctor
        (paramStepEndofunctor F)).toFunctor) (SizeCat.of ⟨j, hji⟩) ≫
      eqToHom hobj.symm).app X ≫ g := h hji
  erw [NatTrans.comp_app, eqToHom_app, Category.assoc, Category.assoc] at hj
  exact hj

private def IsEvalUpToAlgHom {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (κ : Size.{u}) (F : C × D ⥤ D) (X : C)
    (A : Endofunctor.Algebra ((Functor.curry.obj F).obj X)) (i : κ)
    (h : ((inflIter κ (paramStepEndofunctor F)).obj i).obj X ⟶ A.a) : Prop :=
  ∀ {j : κ} (hji : j < i),
    (inflIterIncl κ (paramStepEndofunctor F) hji).app X ≫ h =
      ((Functor.curry.obj F).obj X).map
        (((inflIter κ (paramStepEndofunctor F)).map hji).app X ≫ h) ≫ A.str

private theorem IsEvalUpToAlgHom.comp_map {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    {κ : Size.{u}} {F : C × D ⥤ D} {X : C}
    {A : Endofunctor.Algebra ((Functor.curry.obj F).obj X)}
    {i : κ} {h : ((inflIter κ (paramStepEndofunctor F)).obj i).obj X ⟶ A.a}
    (hh : IsEvalUpToAlgHom κ F X A i h) {j : κ} (hji : j < i) :
    IsEvalUpToAlgHom κ F X A j
      (((inflIter κ (paramStepEndofunctor F)).map hji).app X ≫ h) := by
  intro k hkj
  have h1 : (inflIterIncl κ (paramStepEndofunctor F) hkj).app X ≫
      ((inflIter κ (paramStepEndofunctor F)).map hji).app X =
      (inflIterIncl κ (paramStepEndofunctor F) (κ.lt_trans hkj hji)).app X := by
    rw [← NatTrans.comp_app, inflIter_map_comp_incl]
  have h2 : ((inflIter κ (paramStepEndofunctor F)).map hkj).app X ≫
      ((inflIter κ (paramStepEndofunctor F)).map hji).app X =
      ((inflIter κ (paramStepEndofunctor F)).map (κ.lt_trans hkj hji)).app X := by
    rw [← NatTrans.comp_app, (inflIter κ (paramStepEndofunctor F)).map_comp]
  rw [← Category.assoc, h1, hh (κ.lt_trans hkj hji), ← Category.assoc, h2]

private theorem IsEvalUpToAlgHom.unique {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    {κ : Size.{u}} {F : C × D ⥤ D} {X : C}
    {A : Endofunctor.Algebra ((Functor.curry.obj F).obj X)}
    {i : κ} {h₁ h₂ : ((inflIter κ (paramStepEndofunctor F)).obj i).obj X ⟶ A.a}
    (hh₁ : IsEvalUpToAlgHom κ F X A i h₁) (hh₂ : IsEvalUpToAlgHom κ F X A i h₂) :
    h₁ = h₂ := by
  induction i using κ.wellFounded.induction with
  | h i ih =>
    apply eval_paramIter_hom_ext κ F X
    intro j hji
    rw [hh₁ hji, hh₂ hji, ih j hji (hh₁.comp_map hji) (hh₂.comp_map hji)]

private noncomputable def evalUpToAlgHomPair {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (κ : Size.{u}) (F : C × D ⥤ D) (X : C)
    (A : Endofunctor.Algebra ((Functor.curry.obj F).obj X)) :
    ∀ i : κ,
      { h : ((inflIter κ (paramStepEndofunctor F)).obj i).obj X ⟶ A.a //
        IsEvalUpToAlgHom κ F X A i h } :=
  κ.wfRec
    (fun i ↦ { h : ((inflIter κ (paramStepEndofunctor F)).obj i).obj X ⟶ A.a //
      IsEvalUpToAlgHom κ F X A i h })
    fun i prev ↦ by
      let Fx : D ⥤ D := (Functor.curry.obj F).obj X
      have hcoh : ∀ {k j : κ} (hkj : k < j) (hji : j < i),
          ((inflIter κ (paramStepEndofunctor F)).map hkj).app X ≫ (prev j hji).1 =
            (prev k (κ.lt_trans hkj hji)).1 :=
        fun {k j} hkj hji ↦
          IsEvalUpToAlgHom.unique (IsEvalUpToAlgHom.comp_map (prev j hji).2 hkj)
            (prev k (κ.lt_trans hkj hji)).2
      let H : SizeCat (Subsize κ i) ⥤ C ⥤ D :=
        (((inflIter κ (paramStepEndofunctor F)).restrict i).mapFunctor
          (paramStepEndofunctor F)).toFunctor
      let hobj := (isInflationaryIteration_inflIter κ (paramStepEndofunctor F)).obj_eq i
      let hi : ((inflIter κ (paramStepEndofunctor F)).obj i).obj X ⟶ A.a :=
        eqToHom (congrArg (fun G : C ⥤ D ↦ G.obj X) hobj) ≫
          (colimitObjIsoColimitCompEvaluation H X).hom ≫
          colimit.desc (H ⋙ (evaluation C D).obj X)
            { pt := A.a
              ι :=
                { app := fun j ↦ Fx.map (prev j.toVal.1 j.toVal.2).1 ≫ A.str
                  naturality := fun {k j} f ↦ by
                    classical
                    obtain ⟨⟨k, hk⟩⟩ := k; obtain ⟨⟨j, hj⟩⟩ := j
                    by_cases hkj : k = j
                    · subst hkj
                      have hf : f = 𝟙 _ := Subsingleton.elim _ _
                      subst hf; simp
                    · have hlt : (⟨k, hk⟩ : Subsize κ i) < ⟨j, hj⟩ :=
                        f.down.down.resolve_left fun heq ↦ hkj (congrArg Subtype.val heq)
                      have hf : f = SizeCat.homOfLt hlt := Subsingleton.elim _ _
                      subst hf
                      dsimp only [H, Functor.comp_map, evaluation_obj_map, Functor.const_obj_map]
                      erw [Category.comp_id, SemiDiagram.toFunctor_map_homOfLt]
                      change Fx.map (((inflIter κ (paramStepEndofunctor F)).map hlt).app X) ≫
                        Fx.map (prev j hj).1 ≫ A.str =
                        Fx.map (prev k hk).1 ≫ A.str
                      rw [← Category.assoc, ← Fx.map_comp, hcoh hlt hj] } }
      have hincl : ∀ {j : κ} (hji : j < i),
          (inflIterIncl κ (paramStepEndofunctor F) hji).app X ≫ hi =
            Fx.map (prev j hji).1 ≫ A.str := by
        intro j hji
        change (colimit.ι H (SizeCat.of ⟨j, hji⟩) ≫ eqToHom hobj.symm).app X ≫ hi = _
        dsimp only [hi]
        erw [NatTrans.comp_app, eqToHom_app, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc, colimit.ι_desc]
        rfl
      have hmap : ∀ {j : κ} (hji : j < i),
          ((inflIter κ (paramStepEndofunctor F)).map hji).app X ≫ hi = (prev j hji).1 := by
        intro j hji
        apply eval_paramIter_hom_ext κ F X
        intro k hkj
        have hcomp_incl : (inflIterIncl κ (paramStepEndofunctor F) hkj).app X ≫
            ((inflIter κ (paramStepEndofunctor F)).map hji).app X =
            (inflIterIncl κ (paramStepEndofunctor F) (κ.lt_trans hkj hji)).app X := by
          rw [← NatTrans.comp_app, inflIter_map_comp_incl]
        rw [← Category.assoc, hcomp_incl, hincl (κ.lt_trans hkj hji),
          (prev j hji).2 hkj, hcoh hkj hji]
      refine ⟨hi, fun {j} hji ↦ ?_⟩
      rw [hincl hji, hmap hji]

/-- Pointwise initiality (``): for every `X : C`, the `F(X, -)`-algebra
`paramMuAlgebra S F hF X` carried by `(paramMuFunctor S F).obj X` is initial in
`Endofunctor.Algebra ((Functor.curry.obj F).obj X)`. -/
noncomputable def isInitial_paramMuAlgebra {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (S : Signature.{u}) (F : C × D ⥤ D) (hF : IsSigmaSized S F) (X : C) :
    IsInitial (paramMuAlgebra S F hF X) := by
  let κ := plumpSize S
  let Φ := paramStepEndofunctor F
  let Fx := (Functor.curry.obj F).obj X
  have hΦ : PreservesColimitsOfShape (SizeCat κ) Φ :=
    preservesColimitsOfShape_paramStepEndofunctor hF (isSigFiltered_plumpSize S)
  have hFx : PreservesColimitsOfShape (SizeCat κ) Fx :=
    (isSigmaSized_slice_right hF X).preservesColimitsOfShape (isSigFiltered_plumpSize S)
  have hEv : PreservesColimitsOfShape (SizeCat κ) ((evaluation C D).obj X) :=
    evaluation_preservesColimitsOfShape X
  have hιstr : ∀ i : κ,
      Fx.map ((colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of i)).app X) ≫
          paramMuAlgStr S F hF X =
        (inflIterIncl κ Φ (κ.lt_succ i)).app X ≫
          (colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of (κ.succ i))).app X := by
    intro i
    have hstep := congrArg (fun η ↦ η.app X) (map_ι_comp_inflIterAlgStr κ Φ i)
    erw [NatTrans.comp_app, NatTrans.comp_app] at hstep
    exact hstep
  have hmap_ι : ∀ {j i : κ} (hji : j < i),
      ((inflIter κ Φ).map hji).app X ≫
          (colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of i)).app X =
        (colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of j)).app X := by
    intro j i hji
    exact congrArg (fun η ↦ η.app X) (map_comp_ι_inflIter κ Φ hji)
  let mkCocone (A : Endofunctor.Algebra Fx) :
      Cocone ((inflIter κ Φ).toFunctor ⋙ (evaluation C D).obj X) :=
    { pt := A.a
      ι :=
        { app := fun i ↦ (evalUpToAlgHomPair κ F X A i.toVal).1
          naturality := fun {j i} m ↦ by
            classical
            obtain ⟨j⟩ := j; obtain ⟨i⟩ := i
            by_cases hji : j = i
            · subst hji
              have hm : m = 𝟙 _ := Subsingleton.elim _ _
              subst hm; simp
            · have hlt : j < i := m.down.down.resolve_left hji
              have hm : m = SizeCat.homOfLt hlt := Subsingleton.elim _ _
              subst hm; dsimp
              rw [Category.comp_id, SemiDiagram.toFunctor_map_homOfLt]
              exact IsEvalUpToAlgHom.unique
                (IsEvalUpToAlgHom.comp_map (evalUpToAlgHomPair κ F X A i).2 hlt)
                (evalUpToAlgHomPair κ F X A j).2 } }
  refine IsInitial.ofUniqueHom (fun A ↦ ?_) (fun A g ↦ ?_)
  · let h := fun i ↦ (evalUpToAlgHomPair κ F X A i).1
    have hh : ∀ i : κ, IsEvalUpToAlgHom κ F X A i (h i) :=
      fun i ↦ (evalUpToAlgHomPair κ F X A i).2
    let mor : (paramMuFunctor S F).obj X ⟶ A.a :=
      (colimitObjIsoColimitCompEvaluation (inflIter κ Φ).toFunctor X).hom ≫
        colimit.desc ((inflIter κ Φ).toFunctor ⋙ (evaluation C D).obj X) (mkCocone A)
    have hmor_ι : ∀ i : κ,
        (colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of i)).app X ≫ mor = h i := by
      intro i
      change (colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of i)).app X ≫
        (colimitObjIsoColimitCompEvaluation (inflIter κ Φ).toFunctor X).hom ≫
          colimit.desc ((inflIter κ Φ).toFunctor ⋙ (evaluation C D).obj X) (mkCocone A) = h i
      rw [colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc, colimit.ι_desc]
    refine ⟨mor, ?_⟩
    have hc_isColim : IsColimit
        (((evaluation C D).obj X ⋙ Fx).mapCocone (colimit.cocone (inflIter κ Φ).toFunctor)) :=
      isColimitOfPreserves ((evaluation C D).obj X ⋙ Fx)
        (colimit.isColimit (inflIter κ Φ).toFunctor)
    apply hc_isColim.hom_ext
    intro ⟨i⟩
    change Fx.map ((colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of i)).app X) ≫
        Fx.map mor ≫ A.str =
      Fx.map ((colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of i)).app X) ≫
        paramMuAlgStr S F hF X ≫ mor
    erw [← Category.assoc (Fx.map _), ← Fx.map_comp, hmor_ι i]
    erw [← Category.assoc (Fx.map _), hιstr i, Category.assoc, hmor_ι (κ.succ i)]
    erw [hh (κ.succ i) (κ.lt_succ i),
      IsEvalUpToAlgHom.unique (IsEvalUpToAlgHom.comp_map (hh (κ.succ i)) (κ.lt_succ i)) (hh i)]
    rfl
  · ext
    change (g.f : (colimit (inflIter κ Φ).toFunctor).obj X ⟶ A.a) =
      (colimitObjIsoColimitCompEvaluation (inflIter κ Φ).toFunctor X).hom ≫
        colimit.desc ((inflIter κ Φ).toFunctor ⋙ (evaluation C D).obj X) (mkCocone A)
    apply colimit_obj_ext
    intro ⟨i⟩
    have hcomp : ∀ k : κ, IsEvalUpToAlgHom κ F X A k
        ((colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of k)).app X ≫ g.f) := by
      intro k j hjk
      let w := κ.sup k (κ.succ j)
      have hkw : k < w := κ.left_lt_sup _ _
      have hjw : κ.succ j < w := κ.right_lt_sup _ _
      have hg_alg : paramMuAlgStr S F hF X ≫ g.f = Fx.map g.f ≫ A.str := g.h.symm
      have h1_nat : inflIterIncl κ Φ hjk ≫ colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of k) =
          inflIterIncl κ Φ (κ.lt_succ j) ≫
            colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of (κ.succ j)) := by
        erw [← map_comp_ι_inflIter κ Φ hkw, inflIter_map_comp_incl_assoc,
          ← map_comp_ι_inflIter κ Φ hjw, inflIter_map_comp_incl_assoc]
      have h1 : (inflIterIncl κ Φ hjk).app X ≫
          (colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of k)).app X =
          (inflIterIncl κ Φ (κ.lt_succ j)).app X ≫
            (colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of (κ.succ j))).app X :=
        congrArg (fun η ↦ η.app X) h1_nat
      have h2 : Fx.map ((colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of j)).app X) ≫
          (paramMuAlgStr S F hF X ≫ g.f) =
          Fx.map ((((inflIter κ Φ).map hjk).app X ≫
            (colimit.ι (inflIter κ Φ).toFunctor (SizeCat.of k)).app X) ≫ g.f) ≫ A.str := by
        erw [hg_alg, ← Category.assoc, ← Fx.map_comp, hmap_ι hjk]
        rfl
      erw [← Category.assoc, h1, ← Category.assoc]
      have hιstr_comp := congrArg (fun m ↦ m ≫ g.f) (hιstr j)
      erw [← hιstr_comp, Category.assoc]
      exact h2
    have huniq := IsEvalUpToAlgHom.unique (hcomp i) (evalUpToAlgHomPair κ F X A i).2
    rw [colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc, colimit.ι_desc]
    exact huniq

/-- Canonical isomorphism of `F(X, -)`-algebras between `paramMuAlgebra S F hF X` and
`sizedInitialAlgebra S ((Functor.curry.obj F).obj X) (isSigmaSized_slice_right hF X)`. -/
noncomputable def paramMuAlgebraIsoSizedInitial {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (S : Signature.{u}) (F : C × D ⥤ D) (hF : IsSigmaSized S F) (X : C) :
    paramMuAlgebra S F hF X ≅
      sizedInitialAlgebra S ((Functor.curry.obj F).obj X) (isSigmaSized_slice_right hF X) :=
  (isInitial_paramMuAlgebra S F hF X).uniqueUpToIso
    (isInitial_sizedInitialAlgebra S ((Functor.curry.obj F).obj X)
      (isSigmaSized_slice_right hF X))

/-- For every morphism `f : X₁ ⟶ X₂` in `C`, the morphism action `(paramMuFunctor S F).map f` is
the unique `F(X₁, -)`-algebra morphism (catamorphism) from `paramMuAlgebra S F hF X₁` into
`⟨(paramMuFunctor S F).obj X₂, F(f, id) ≫ paramMuAlgStr S F hF X₂⟩`. -/
theorem paramMuFunctor_map_eq_catamorphism {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (S : Signature.{u}) (F : C × D ⥤ D) (hF : IsSigmaSized S F)
    {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    (paramMuFunctor S F).map f =
      ((isInitial_paramMuAlgebra S F hF X₁).to
        ⟨(paramMuFunctor S F).obj X₂,
          F.map (CategoryTheory.Prod.mkHom f (𝟙 ((paramMuFunctor S F).obj X₂))) ≫
            paramMuAlgStr S F hF X₂⟩).f := by
  let target : Endofunctor.Algebra ((Functor.curry.obj F).obj X₁) :=
    ⟨(paramMuFunctor S F).obj X₂,
      F.map (CategoryTheory.Prod.mkHom f (𝟙 ((paramMuFunctor S F).obj X₂))) ≫
        paramMuAlgStr S F hF X₂⟩
  let mor : paramMuAlgebra S F hF X₁ ⟶ target :=
    { f := (paramMuFunctor S F).map f
      h := by
        dsimp only [paramMuAlgebra, target, Functor.curry_obj_obj_map]
        rw [← Category.assoc, ← F.map_comp]
        have hcomp : CategoryTheory.Prod.mkHom (𝟙 X₁) ((paramMuFunctor S F).map f) ≫
            CategoryTheory.Prod.mkHom f (𝟙 ((paramMuFunctor S F).obj X₂)) =
            CategoryTheory.Prod.mkHom f ((paramMuFunctor S F).map f) := by
          apply CategoryTheory.Prod.hom_ext <;> simp
        rw [hcomp]
        exact paramMuFunctor_map_alg_comm S F hF f }
  exact congrArg Endofunctor.Algebra.Hom.f
    ((isInitial_paramMuAlgebra S F hF X₁).hom_ext mor
      ((isInitial_paramMuAlgebra S F hF X₁).to target))

/-- Bundled existential existence of a parameterized initial-algebra functor (``):
for any sized bifunctor `F : C × D ⥤ D` with `D` cocomplete, there exists a sized functor
`μF : C ⥤ D` together with an initial `F(X, -)`-algebra structure on `μF.obj X` for each `X : C`
whose structure maps are natural in `X`. (The uniform-`Σ` proof does not require `Set.WiscAxiom`
or cocompleteness of `C`.) -/
theorem exists_paramMuFunctor_of_isSized {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasColimitsOfSize.{u, u} D]
    (F : C × D ⥤ D) (hF : IsSized.{u} F) :
    ∃ (μF : C ⥤ D) (str : ∀ X : C, ((Functor.curry.obj F).obj X).obj (μF.obj X) ⟶ μF.obj X),
      (∀ X : C, Nonempty (IsInitial (⟨μF.obj X, str X⟩ :
          Endofunctor.Algebra ((Functor.curry.obj F).obj X)))) ∧
        (∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂),
          F.map (CategoryTheory.Prod.mkHom f (μF.map f)) ≫ str X₂ = str X₁ ≫ μF.map f) ∧
        IsSized.{u} μF := by
  obtain ⟨S, hS⟩ := hF
  exact ⟨paramMuFunctor S F, paramMuAlgStr S F hS,
    fun X ↦ ⟨isInitial_paramMuAlgebra S F hS X⟩,
    fun f ↦ paramMuFunctor_map_alg_comm S F hS f,
    isSized_paramMuFunctor hS⟩

end PointwiseInitiality

end ParameterizedInitialAlgebras

section ConcreteInstantiation

/-- The polynomial endofunctor `Y ↦ PUnit.{u + 1} ⊕ (A × Y)` on `Type u` (for fixed alphabet
`A : Type u`), whose initial algebra is `List A`. -/
@[expose] def listPolyFunctor (A : Type u) : Type u ⥤ Type u where
  obj Y := PUnit.{u + 1} ⊕ (A × Y)
  map f := TypeCat.ofHom (Sum.map id (Prod.map id f))
  map_id _ := by
    ext x
    rcases x with ⟨⟩ | ⟨a, y⟩ <;> rfl
  map_comp _ _ := by
    ext x
    rcases x with ⟨⟩ | ⟨a, y⟩ <;> rfl

/-- Object action of `listPolyFunctor A`. -/
theorem listPolyFunctor_obj (A Y : Type u) :
    (listPolyFunctor A).obj Y = (PUnit.{u + 1} ⊕ (A × Y)) :=
  rfl

@[simp]
theorem listPolyFunctor_map_inl (A : Type u) {X Y : Type u} (f : X ⟶ Y) (u₀ : PUnit.{u + 1}) :
    (listPolyFunctor A).map f (Sum.inl u₀) = Sum.inl u₀ :=
  rfl

@[simp]
theorem listPolyFunctor_map_inr (A : Type u) {X Y : Type u} (f : X ⟶ Y) (a : A) (x : X) :
    (listPolyFunctor A).map f (Sum.inr (a, x)) = Sum.inr (a, f x) :=
  rfl

/-- `listPolyFunctor A` is `Signature.empty`-sized on `Type u`: for every size `κ : Size.{u}`,
`SizeCat κ` is connected and filtered, so `Y ↦ PUnit ⊕ (A × Y)` preserves `SizeCat κ`-colimits. -/
theorem isSigmaSized_listPolyFunctor (A : Type u) :
    IsSigmaSized Signature.empty.{u} (listPolyFunctor A) := by
  intro κ _
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  refine Types.FilteredColimit.isColimitOf' _ ((listPolyFunctor A).mapCocone c) ?_ ?_
  · rintro (⟨⟩ | ⟨a, y⟩)
    · exact ⟨SizeCat.of κ.zero, Sum.inl PUnit.unit, rfl⟩
    · obtain ⟨i, yi, hyi⟩ := Types.jointly_surjective_of_isColimit hc y
      refine ⟨i, Sum.inr (a, yi), ?_⟩
      change Sum.inr (a, y) = Sum.inr (a, c.ι.app i yi)
      rw [hyi]
  · intro i x y hxy
    rcases x with ⟨⟩ | ⟨a₁, y₁⟩ <;> rcases y with ⟨⟩ | ⟨a₂, y₂⟩
    · exact ⟨i, 𝟙 i, rfl⟩
    · change Sum.inl _ = Sum.inr _ at hxy
      cases hxy
    · change Sum.inr _ = Sum.inl _ at hxy
      cases hxy
    · change Sum.inr (a₁, c.ι.app i y₁) = Sum.inr (a₂, c.ι.app i y₂) at hxy
      have hpair : a₁ = a₂ ∧ c.ι.app i y₁ = c.ι.app i y₂ := by
        simpa only [Sum.inr.injEq, Prod.mk.injEq] using hxy
      rcases hpair with ⟨rfl, hy⟩
      obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc y₁ y₂).mp hy
      refine ⟨k, f, ?_⟩
      change Sum.inr (a₁, K.map f y₁) = Sum.inr (a₁, K.map f y₂)
      rw [hf]

/-- Concrete non-degenerate instantiation of `sizedInitialAlgebra` (``) on
`Type u`: the list polynomial endofunctor `listPolyFunctor A` admits an initial algebra. -/
noncomputable def listPolyInitialAlgebra (A : Type u) :
    Endofunctor.Algebra (listPolyFunctor A) :=
  sizedInitialAlgebra Signature.empty.{u} (listPolyFunctor A) (isSigmaSized_listPolyFunctor A)

/-- Initiality of `listPolyInitialAlgebra A` on `Type u`. -/
noncomputable def isInitial_listPolyInitialAlgebra (A : Type u) :
    IsInitial (listPolyInitialAlgebra A) :=
  isInitial_sizedInitialAlgebra Signature.empty.{u} (listPolyFunctor A)
    (isSigmaSized_listPolyFunctor A)

/-- The parameterized bifunctor `(A, Y) ↦ PUnit.{u + 1} ⊕ (A × Y)` on `Type u × Type u`. -/
@[expose] def listPolyParamFunctor : Type u × Type u ⥤ Type u where
  obj p := PUnit.{u + 1} ⊕ (p.1 × p.2)
  map f := TypeCat.ofHom (Sum.map id (Prod.map f.1 f.2))
  map_id _ := by
    ext x
    rcases x with ⟨⟩ | ⟨a, y⟩ <;> rfl
  map_comp _ _ := by
    ext x
    rcases x with ⟨⟩ | ⟨a, y⟩ <;> rfl

/-- Object action of `listPolyParamFunctor`. -/
theorem listPolyParamFunctor_obj (p : Type u × Type u) :
    listPolyParamFunctor.obj p = (PUnit.{u + 1} ⊕ (p.1 × p.2)) :=
  rfl

@[simp]
theorem listPolyParamFunctor_map_inl {p q : Type u × Type u} (f : p ⟶ q) (u₀ : PUnit.{u + 1}) :
    listPolyParamFunctor.map f (Sum.inl u₀) = Sum.inl u₀ :=
  rfl

@[simp]
theorem listPolyParamFunctor_map_inr {p q : Type u × Type u} (f : p ⟶ q) (a : p.1) (y : p.2) :
    listPolyParamFunctor.map f (Sum.inr (a, y)) = Sum.inr (f.1 a, f.2 y) :=
  rfl

/-- `listPolyParamFunctor` is `Signature.empty`-sized on `Type u × Type u`. -/
theorem isSigmaSized_listPolyParamFunctor :
    IsSigmaSized Signature.empty.{u} listPolyParamFunctor.{u} := by
  intro κ _
  have := (IsSigmaSized.fst (Type u) (Type u)).preservesColimitsOfShape (isSigFiltered_empty κ)
  have := (IsSigmaSized.snd (Type u) (Type u)).preservesColimitsOfShape (isSigFiltered_empty κ)
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hc₁ : IsColimit ((CategoryTheory.Prod.fst (Type u) (Type u)).mapCocone c) :=
    isColimitOfPreserves (CategoryTheory.Prod.fst (Type u) (Type u)) hc
  have hc₂ : IsColimit ((CategoryTheory.Prod.snd (Type u) (Type u)).mapCocone c) :=
    isColimitOfPreserves (CategoryTheory.Prod.snd (Type u) (Type u)) hc
  refine Types.FilteredColimit.isColimitOf' _ (listPolyParamFunctor.mapCocone c) ?_ ?_
  · rintro (⟨⟩ | ⟨a, y⟩)
    · exact ⟨SizeCat.of κ.zero, Sum.inl PUnit.unit, rfl⟩
    · obtain ⟨i₁, a₁, ha₁⟩ := Types.jointly_surjective_of_isColimit hc₁ a
      obtain ⟨i₂, y₂, hy₂⟩ := Types.jointly_surjective_of_isColimit hc₂ y
      let w := κ.sup i₁.toVal i₂.toVal
      let f₁ : i₁ ⟶ SizeCat.of w := SizeCat.homOfLt (κ.left_lt_sup i₁.toVal i₂.toVal)
      let f₂ : i₂ ⟶ SizeCat.of w := SizeCat.homOfLt (κ.right_lt_sup i₁.toVal i₂.toVal)
      refine ⟨SizeCat.of w, Sum.inr ((K.map f₁).1 a₁, (K.map f₂).2 y₂), ?_⟩
      have h1 : (c.ι.app (SizeCat.of w)).1 ((K.map f₁).1 a₁) = a := by
        have hw : (K.map f₁).1 ≫ (c.ι.app (SizeCat.of w)).1 = (c.ι.app i₁).1 :=
          congrArg Prod.fst (c.w f₁)
        have hwa := ConcreteCategory.congr_hom hw a₁
        exact hwa.trans ha₁
      have h2 : (c.ι.app (SizeCat.of w)).2 ((K.map f₂).2 y₂) = y := by
        have hw : (K.map f₂).2 ≫ (c.ι.app (SizeCat.of w)).2 = (c.ι.app i₂).2 :=
          congrArg Prod.snd (c.w f₂)
        have hwy := ConcreteCategory.congr_hom hw y₂
        exact hwy.trans hy₂
      change Sum.inr (a, y) =
        Sum.inr ((c.ι.app (SizeCat.of w)).1 ((K.map f₁).1 a₁),
          (c.ι.app (SizeCat.of w)).2 ((K.map f₂).2 y₂))
      rw [h1, h2]
  · intro i x y hxy
    rcases x with ⟨⟩ | ⟨a₁, y₁⟩ <;> rcases y with ⟨⟩ | ⟨a₂, y₂⟩
    · exact ⟨i, 𝟙 i, rfl⟩
    · change Sum.inl _ = Sum.inr _ at hxy
      cases hxy
    · change Sum.inr _ = Sum.inl _ at hxy
      cases hxy
    · change Sum.inr ((c.ι.app i).1 a₁, (c.ι.app i).2 y₁) =
        Sum.inr ((c.ι.app i).1 a₂, (c.ι.app i).2 y₂) at hxy
      have hpair : (c.ι.app i).1 a₁ = (c.ι.app i).1 a₂ ∧
          (c.ι.app i).2 y₁ = (c.ι.app i).2 y₂ := by
        simpa only [Sum.inr.injEq, Prod.mk.injEq] using hxy
      rcases hpair with ⟨ha, hy⟩
      obtain ⟨k₁, f₁, hf₁⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc₁ a₁ a₂).mp ha
      obtain ⟨k₂, f₂, hf₂⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc₂ y₁ y₂).mp hy
      let w := κ.sup k₁.toVal k₂.toVal
      let g₁ : k₁ ⟶ SizeCat.of w := SizeCat.homOfLt (κ.left_lt_sup k₁.toVal k₂.toVal)
      let g₂ : k₂ ⟶ SizeCat.of w := SizeCat.homOfLt (κ.right_lt_sup k₁.toVal k₂.toVal)
      have heq : f₁ ≫ g₁ = f₂ ≫ g₂ := Subsingleton.elim _ _
      refine ⟨SizeCat.of w, f₁ ≫ g₁, ?_⟩
      change Sum.inr ((K.map (f₁ ≫ g₁)).1 a₁, (K.map (f₁ ≫ g₁)).2 y₁) =
        Sum.inr ((K.map (f₁ ≫ g₁)).1 a₂, (K.map (f₁ ≫ g₁)).2 y₂)
      have h1 : (K.map (f₁ ≫ g₁)).1 a₁ = (K.map (f₁ ≫ g₁)).1 a₂ := by
        have hcomp : (K.map (f₁ ≫ g₁)).1 = (K.map f₁).1 ≫ (K.map g₁).1 := by
          rw [K.map_comp]; rfl
        rw [hcomp]
        change (K.map g₁).1 ((K.map f₁).1 a₁) = (K.map g₁).1 ((K.map f₁).1 a₂)
        exact congrArg (fun z ↦ (K.map g₁).1 z) hf₁
      have h2 : (K.map (f₁ ≫ g₁)).2 y₁ = (K.map (f₁ ≫ g₁)).2 y₂ := by
        rw [heq]
        have hcomp : (K.map (f₂ ≫ g₂)).2 = (K.map f₂).2 ≫ (K.map g₂).2 := by
          rw [K.map_comp]; rfl
        rw [hcomp]
        change (K.map g₂).2 ((K.map f₂).2 y₁) = (K.map g₂).2 ((K.map f₂).2 y₂)
        exact congrArg (fun z ↦ (K.map g₂).2 z) hf₂
      rw [h1, h2]

/-- Concrete non-degenerate instantiation of `isSigmaSized_paramMuFunctor` (``) on
`Type u`: the parameterized fixpoint functor `A ↦ μ Y. PUnit ⊕ (A × Y)` is
`Signature.empty`-sized. -/
theorem isSigmaSized_paramMu_listPoly :
    IsSigmaSized Signature.empty.{u}
      (paramMuFunctor Signature.empty.{u} listPolyParamFunctor.{u}) :=
  isSigmaSized_paramMuFunctor isSigmaSized_listPolyParamFunctor

end ConcreteInstantiation

end Papers.arxiv_2105_03252
