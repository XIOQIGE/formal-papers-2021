module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.L1DirectSum.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Papers.arxiv_2109_01786.FreeDuality

import Mathlib.Algebra.Module.Shrink

/-!
# Coproduct Construction of `⊙`-Free `L`-Spaces, Freeness Criterion, and Explicit Quotient Maps

This module completes the formalization of Section 2 of Helemskii and Oikhberg (*Free and
projective generalized multinormed spaces*, arXiv:2109.01786v1) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), assembling `⊙`-free `L`-spaces via algebraic
`ℓ^1`-direct sums, establishing the general categorical coproduct remarks and the failure of
infinite coproducts in `LNor`, proving the finite-dimensionality criterion for the existence of
`⊙`-free and `○`-free `L`-spaces, and computing `‖I_E(f)‖_{Lb}` and the explicit admissible
quotient map `π : F^⊙(⊙ E) → E`.

## Main declarations

- `Papers.arxiv_2109_01786.odotStarSpace`, `Papers.arxiv_2109_01786.odotStarLSpace`,
  `Papers.arxiv_2109_01786.odotStarEquiv`, `Papers.arxiv_2109_01786.odotStarFree`,
  `Papers.arxiv_2109_01786.odotStar_isFreeLSpace`: singleton-base `⊙`-free `L`-space
  `F^⊙(★) = ⊕_1 MIN((L^ν)^*)`.
- `Papers.arxiv_2109_01786.odotFreeSpace`, `Papers.arxiv_2109_01786.odotFreeLSpace`,
  `Papers.arxiv_2109_01786.odotFreeEquiv`, `Papers.arxiv_2109_01786.odotFree`,
  `Papers.arxiv_2109_01786.odotFree_isFreeLSpace`: arbitrary-base `⊙`-free `L`-space
  `F^⊙(M) = ⊕_{t ∈ M} F^⊙(★)`.
- `Papers.arxiv_2109_01786.CatFreeObject`, `Papers.arxiv_2109_01786.IsCatFreeObject`,
  `Papers.arxiv_2109_01786.catFreeObject_of_coproduct_family`,
  `Papers.arxiv_2109_01786.catFreeObject_of_coproduct_base`: general categorical coproduct
  principles for `□`-free objects.
- `Papers.arxiv_2109_01786.overlineOdotMap`, `Papers.arxiv_2109_01786.odotNuLBoundedEquiv`,
  `Papers.arxiv_2109_01786.not_exists_coprod_in_lNor`: freeness of `MIN((L^ν)^*)` in `LNor`
  for `\overline{⊙}_ν` and nonexistence of infinite coproducts in `LNor`.
- `Papers.arxiv_2109_01786.exists_odotFree_iff_finiteDimensional`,
  `Papers.arxiv_2109_01786.circleOdotTopEquiv`,
  `Papers.arxiv_2109_01786.finiteDimensional_of_circleFree`,
  `Papers.arxiv_2109_01786.exists_circleFree_iff_finiteDimensional`: necessary and sufficient
  finite-dimensionality criteria for `⊙`-free and `○`-free `L`-spaces.
- `Papers.arxiv_2109_01786.odotFunNorm`, `Papers.arxiv_2109_01786.odotFunSmul`,
  `Papers.arxiv_2109_01786.FreeLSpace.lbNorm_equiv_eq`,
  `Papers.arxiv_2109_01786.lbNorm_odotFreeEquiv_eq`: exact operator-norm identity
  `‖I_E(f)‖_{Lb} = |||f|||`.
- `Papers.arxiv_2109_01786.odotPi`, `Papers.arxiv_2109_01786.odotPiSection`,
  `Papers.arxiv_2109_01786.odotMap_odotPi_odotPiSection`,
  `Papers.arxiv_2109_01786.odotPi_isAdmissible`: explicit formula and right inverse section for
  the canonical `⊙`-admissible quotient `π : F^⊙(⊙ E) → E`.

## Source correspondence

- `\label{p:adding free}`: `odotStarSpace`, `odotStarLSpace`, `odotStarEquiv`, `odotStarFree`,
  `odotStar_isFreeLSpace`, `odotFreeSpace`, `odotFreeLSpace`, `odotFreeEquiv`, `odotFree`,
  `odotFree_isFreeLSpace`.
- `\label{r:general free}`: `CatFreeObject`, `IsCatFreeObject`, `catProductFunctor`,
  `catFreeObject_of_coproduct_family`, `isCatFreeObject_of_coproduct_family`,
  `catFreeObject_of_coproduct_base`, `isCatFreeObject_of_coproduct_base`.
- `\label{r:a kind of freeness}`: `overlineOdotMap`, `odotNuLBoundedEquiv`,
  `not_exists_coprod_in_lNor_const`, `not_exists_coprod_in_lNor`.
- `\label{t:criterion for freeness}` & unit-ball specialization:
  `exists_odotFree_iff_finiteDimensional`, `circleOdotTopEquiv`, `finiteDimensional_of_circleFree`,
  `exists_circleFree_iff_finiteDimensional`.
- `\label{p:norm of I_Ef}`: `odotFunNorm`, `odotFunSmul`, `FreeLSpace.lbNorm_equiv_eq`,
  `lbNorm_odotFreeEquiv_eq`.
- `\label{r: form of pi}`: `odotPi`, `odotPiSection`, `odotMap_odotPi_odotPiSection`,
  `odotPi_surjective`, `odotPi_isAdmissible`.
-/

public section

noncomputable section

open scoped BigOperators TensorProduct

namespace Papers.arxiv_2109_01786

open NormedSpace (L1DirectSum)

section CoproductFreeAndCriterion

universe u𝕜 uL uΛ uE uG uM uF uC vC uS uι

section AddingFree

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- Underlying carrier `⊕_1 (L^ν)^*` of the `⊙`-free `L`-space on a singleton base. -/
abbrev odotStarSpace (fam : ComplementedFamily 𝕜 L Λ) : Type (max uΛ uL u𝕜) :=
  L1DirectSum 𝕜 (fun ν : Λ ↦ StrongDual 𝕜 (fam.subspace ν))

/-- Canonical `LSpace` structure on `odotStarSpace fam` as the `ℓ^1`-direct sum of
`minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))`. -/
@[expose] def odotStarLSpace (fam : ComplementedFamily 𝕜 L Λ) : LSpace 𝕜 L (odotStarSpace fam) :=
  l1DirectSumLSpace fun ν : Λ ↦ minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))

/-- Cross-universe universal bijection for `odotStarLSpace fam`. -/
def odotStarEquiv (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    (∀ ν : Λ, OdotFiber fam ν S_E) ≃
      {φ : odotStarSpace fam →ₗ[𝕜] E // IsLContractive (odotStarLSpace fam) S_E φ} :=
  let e₁ := Equiv.piCongrRight fun ν ↦ odotNuFreeEquiv fam ν (hfin ν) S_E
  let e₂ := (Equiv.subtypePiEquivPi (p := fun ν φ ↦
    IsLContractive (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E φ)).symm
  let e₃ := coprodLContractionEquiv
    (fun ν : Λ ↦ minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E
  (e₁.trans e₂).trans e₃

/-- Forward operator of `odotStarEquiv` as a coproduct linear map. -/
@[simp]
theorem odotStarEquiv_apply (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (u : ∀ ν : Λ, OdotFiber fam ν S_E) :
    (odotStarEquiv fam hfin S_E u).1 =
      L1DirectSum.coprodLM fun ν ↦ (odotNuFreeEquiv fam ν (hfin ν) S_E (u ν)).1 := by
  unfold odotStarEquiv
  refine L1DirectSum.linearMap_ext fun ν v ↦ ?_
  let φ : {f : ∀ μ : Λ, StrongDual 𝕜 (fam.subspace μ) →ₗ[𝕜] E //
      ∀ μ, IsLContractive (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace μ))) S_E (f μ)} :=
    ⟨fun μ ↦ (odotNuFreeEquiv fam μ (hfin μ) S_E (u μ)).1,
      fun μ ↦ (odotNuFreeEquiv fam μ (hfin μ) S_E (u μ)).2⟩
  change (coprodLContractionEquiv
      (fun μ : Λ ↦ minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace μ))) S_E φ).1
      (L1DirectSum.single (𝕜 := 𝕜) ν v) = _
  rw [coprodLContractionEquiv_apply, L1DirectSum.coprodLM_single]

/-- Inverse map of `odotStarEquiv` evaluated at coordinate `ν`. -/
@[simp]
theorem odotStarEquiv_symm_apply (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (φ : {φ : odotStarSpace fam →ₗ[𝕜] E // IsLContractive (odotStarLSpace fam) S_E φ})
    (ν : Λ) :
    (odotStarEquiv fam hfin S_E).symm φ ν = (odotNuFreeEquiv fam ν (hfin ν) S_E).symm
      ⟨φ.1.comp (L1DirectSum.single (𝕜 := 𝕜)
          (X := fun μ : Λ ↦ StrongDual 𝕜 (fam.subspace μ)) ν).toLinearMap,
        φ.2.comp (single_isLIsometric
          (fun μ : Λ ↦ minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace μ))) ν).isLContractive⟩ := by
  unfold odotStarEquiv
  let S := fun μ : Λ ↦ minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace μ))
  change (odotNuFreeEquiv fam ν (hfin ν) S_E).symm
      ⟨((coprodLContractionEquiv S S_E).symm φ).1 ν,
        ((coprodLContractionEquiv S S_E).symm φ).2 ν⟩ = _
  congr 1
  exact Subtype.ext (coprodLContractionEquiv_symm_apply S S_E φ ν)

/-- Naturality of `odotStarEquiv` with respect to `odotMap`. -/
theorem odotStarEquiv_natural (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} (ψ : G →ₗ[𝕜] E) (hψ : IsLContractive S_G S_E ψ)
    (u : ∀ ν : Λ, OdotFiber fam ν S_G) :
    (odotStarEquiv fam hfin S_E (odotMap fam ψ hψ u)).1 =
      ψ.comp (odotStarEquiv fam hfin S_G u).1 := by
  rw [odotStarEquiv_apply, odotStarEquiv_apply, comp_coprodLM]
  congr 1
  funext ν
  rw [odotMap_apply, odotNuFreeEquiv_natural]

/-- Free `L`-space structure exhibiting `odotStarLSpace fam` as `⊙`-free over `PUnit`. -/
def odotStarFree (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) :
    FreeLSpace (odotFunctor.{u𝕜, uL, max uΛ uL u𝕜, uΛ} fam)
      (odotStarLSpace fam) PUnit.{uM + 1} where
  equiv S_E := ((Equiv.funUnique PUnit.{uM + 1} _).trans
    (odotFunctorObjEquiv fam S_E)).trans (odotStarEquiv fam hfin S_E)
  naturality ψ hψ f := by
    change (odotStarEquiv fam hfin _ (odotMap fam ψ hψ (f PUnit.unit))).1 = _
    exact odotStarEquiv_natural fam hfin ψ hψ (f PUnit.unit)

/-- When all subspaces `L^ν` are finite-dimensional, `odotStarLSpace fam` is `⊙`-free over
`PUnit`. -/
theorem odotStar_isFreeLSpace (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) :
    IsFreeLSpace (odotFunctor.{u𝕜, uL, max uΛ uL u𝕜, uΛ} fam)
      (odotStarLSpace fam) PUnit.{uM + 1} :=
  (isFreeLSpace_iff _ _ _).mpr ⟨odotStarFree fam hfin⟩

/-- Underlying carrier `⊕_1 (t : M), F^⊙(★)` of the `⊙`-free `L`-space on an arbitrary base `M`.
-/
abbrev odotFreeSpace (fam : ComplementedFamily 𝕜 L Λ) (M : Type uM) :
    Type (max uM uΛ uL u𝕜) :=
  L1DirectSum 𝕜 (fun _ : M ↦ odotStarSpace fam)

/-- Canonical `LSpace` structure on `odotFreeSpace fam M`. -/
@[expose] def odotFreeLSpace (fam : ComplementedFamily 𝕜 L Λ) (M : Type uM) :
    LSpace 𝕜 L (odotFreeSpace fam M) :=
  l1DirectSumLSpace fun _ : M ↦ odotStarLSpace fam

/-- Cross-universe universal bijection for `odotFreeLSpace fam M`. -/
def odotFreeEquiv (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    (M → ∀ ν : Λ, OdotFiber fam ν S_E) ≃
      {φ : odotFreeSpace fam M →ₗ[𝕜] E // IsLContractive (odotFreeLSpace fam M) S_E φ} :=
  let e₁ := Equiv.piCongrRight fun (_ : M) ↦ odotStarEquiv fam hfin S_E
  let e₂ := (Equiv.subtypePiEquivPi (p := fun (_ : M) φ ↦
    IsLContractive (odotStarLSpace fam) S_E φ)).symm
  let e₃ := coprodLContractionEquiv (fun _ : M ↦ odotStarLSpace fam) S_E
  (e₁.trans e₂).trans e₃

/-- Forward operator of `odotFreeEquiv` as a coproduct linear map. -/
@[simp]
theorem odotFreeEquiv_apply (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) :
    (odotFreeEquiv fam hfin M S_E f).1 =
      L1DirectSum.coprodLM fun t ↦ (odotStarEquiv fam hfin S_E (f t)).1 := by
  unfold odotFreeEquiv
  refine L1DirectSum.linearMap_ext fun t v ↦ ?_
  let φ : {g : ∀ s : M, odotStarSpace fam →ₗ[𝕜] E //
      ∀ s, IsLContractive (odotStarLSpace fam) S_E (g s)} :=
    ⟨fun s ↦ (odotStarEquiv fam hfin S_E (f s)).1,
      fun s ↦ (odotStarEquiv fam hfin S_E (f s)).2⟩
  change (coprodLContractionEquiv (fun _ : M ↦ odotStarLSpace fam) S_E φ).1
      (L1DirectSum.single (𝕜 := 𝕜) t v) = _
  rw [coprodLContractionEquiv_apply, L1DirectSum.coprodLM_single]

/-- Inverse map of `odotFreeEquiv` evaluated at base point `t : M`. -/
@[simp]
theorem odotFreeEquiv_symm_apply (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (φ : {φ : odotFreeSpace fam M →ₗ[𝕜] E // IsLContractive (odotFreeLSpace fam M) S_E φ})
    (t : M) :
    (odotFreeEquiv fam hfin M S_E).symm φ t = (odotStarEquiv fam hfin S_E).symm
      ⟨φ.1.comp (L1DirectSum.single (𝕜 := 𝕜)
          (X := fun _ : M ↦ odotStarSpace fam) t).toLinearMap,
        φ.2.comp (single_isLIsometric (fun _ : M ↦ odotStarLSpace fam) t).isLContractive⟩ := by
  unfold odotFreeEquiv
  let S := fun _ : M ↦ odotStarLSpace fam
  change (odotStarEquiv fam hfin S_E).symm
      ⟨((coprodLContractionEquiv S S_E).symm φ).1 t,
        ((coprodLContractionEquiv S S_E).symm φ).2 t⟩ = _
  congr 1
  exact Subtype.ext (coprodLContractionEquiv_symm_apply S S_E φ t)

/-- Naturality of `odotFreeEquiv` with respect to `odotMap`. -/
theorem odotFreeEquiv_natural (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM)
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} (ψ : G →ₗ[𝕜] E) (hψ : IsLContractive S_G S_E ψ)
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_G) :
    (odotFreeEquiv fam hfin M S_E (odotMap fam ψ hψ ∘ f)).1 =
      ψ.comp (odotFreeEquiv fam hfin M S_G f).1 := by
  rw [odotFreeEquiv_apply, odotFreeEquiv_apply, comp_coprodLM]
  congr 1
  funext t
  exact odotStarEquiv_natural fam hfin ψ hψ (f t)

/-- Free `L`-space structure exhibiting `odotFreeLSpace fam M` as `⊙`-free over `M`. -/
def odotFree (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM) :
    FreeLSpace (odotFunctor.{u𝕜, uL, max uM uΛ uL u𝕜, uΛ} fam)
      (odotFreeLSpace fam M) M where
  equiv S_E := (Equiv.piCongrRight fun _ ↦ odotFunctorObjEquiv fam S_E).trans
    (odotFreeEquiv fam hfin M S_E)
  naturality ψ hψ f := by
    change (odotFreeEquiv fam hfin M _ (odotMap fam ψ hψ ∘ fun t ↦ _)).1 = _
    exact odotFreeEquiv_natural fam hfin M ψ hψ _

/-- When all subspaces `L^ν` are finite-dimensional, `odotFreeLSpace fam M` is `⊙`-free over `M`.
-/
theorem odotFree_isFreeLSpace (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM) :
    IsFreeLSpace (odotFunctor.{u𝕜, uL, max uM uΛ uL u𝕜, uΛ} fam)
      (odotFreeLSpace fam M) M :=
  (isFreeLSpace_iff _ _ _).mpr ⟨odotFree fam hfin M⟩

end AddingFree

section GeneralCatFree

open CategoryTheory CategoryTheory.Limits

/-- Universal bijection and naturality structure for a `□`-free object `F` with base `M` in an
arbitrary category `C`. -/
structure CatFreeObject {C : Type uC} [Category.{vC, uC} C]
    (sq : C ⥤ Type uS) (F : C) (M : Type uM) where
  /-- Universal bijection `(M → sq.obj Y) ≃ (F ⟶ Y)`. -/
  equiv : ∀ Y : C, (M → sq.obj Y) ≃ (F ⟶ Y)
  /-- Naturality in `Y`. -/
  naturality : ∀ {Y Z : C} (φ : Y ⟶ Z) (f : M → sq.obj Y),
    equiv Z (fun t ↦ sq.map φ (f t)) = equiv Y f ≫ φ

/-- Proposition asserting that `F` is `□`-free over `M` in a general category `C`. -/
def IsCatFreeObject {C : Type uC} [Category.{vC, uC} C]
    (sq : C ⥤ Type uS) (F : C) (M : Type uM) : Prop :=
  Nonempty (CatFreeObject sq F M)

/-- Definitional equality for `IsCatFreeObject`. -/
theorem isCatFreeObject_def {C : Type uC} [Category.{vC, uC} C]
    (sq : C ⥤ Type uS) (F : C) (M : Type uM) :
    IsCatFreeObject sq F M = Nonempty (CatFreeObject sq F M) := by
  unfold IsCatFreeObject; rfl

/-- Characterization of `IsCatFreeObject` as nonemptiness of `CatFreeObject`. -/
@[simp]
theorem isCatFreeObject_iff {C : Type uC} [Category.{vC, uC} C]
    (sq : C ⥤ Type uS) (F : C) (M : Type uM) :
    IsCatFreeObject sq F M ↔ Nonempty (CatFreeObject sq F M) := by
  rw [isCatFreeObject_def]

/-- Product functor `Y ↦ ∀ μ, sq μ Y` in a general category `C`. -/
abbrev catProductFunctor {C : Type uC} [Category.{vC, uC} C]
    {ι : Type uι} (sq : ι → C ⥤ Type uS) : C ⥤ Type (max uι uS) where
  obj Y := ∀ μ : ι, (sq μ).obj Y
  map φ := TypeCat.ofHom fun u μ ↦ (sq μ).map φ (u μ)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- A categorical coproduct of `□_μ`-free objects over a singleton base is `(∏_μ □_μ)`-free over a
singleton base. -/
def catFreeObject_of_coproduct_family {C : Type uC} [Category.{vC, uC} C]
    {ι : Type uι} (sq : ι → C ⥤ Type uS) (F_mu : ι → C)
    (d_mu : ∀ μ : ι, CatFreeObject (sq μ) (F_mu μ) PUnit.{uM + 1})
    (c : Cofan F_mu) (hc : IsColimit c) :
    CatFreeObject (catProductFunctor sq) c.pt PUnit.{uM + 1} where
  equiv Y :=
    { toFun := fun u ↦ Cofan.IsColimit.desc hc fun μ ↦ (d_mu μ).equiv Y fun _ ↦ u PUnit.unit μ
      invFun := fun Φ _ μ ↦ ((d_mu μ).equiv Y).symm (c.inj μ ≫ Φ) PUnit.unit
      left_inv := fun u ↦ by
        funext t μ
        cases t
        simp [Cofan.IsColimit.fac]
      right_inv := fun Φ ↦ Cofan.IsColimit.hom_ext hc _ _ fun μ ↦ by
        rw [Cofan.IsColimit.fac]
        have heq : (fun _ : PUnit.{uM + 1} ↦
            ((d_mu μ).equiv Y).symm (c.inj μ ≫ Φ) PUnit.unit) =
            ((d_mu μ).equiv Y).symm (c.inj μ ≫ Φ) := funext fun t ↦ by cases t; rfl
        rw [heq, Equiv.apply_symm_apply] }
  naturality φ f := Cofan.IsColimit.hom_ext hc _ _ fun μ ↦ by
    dsimp only [Equiv.coe_fn_mk]
    rw [Cofan.IsColimit.fac, ← Category.assoc, Cofan.IsColimit.fac]
    exact (d_mu μ).naturality φ (fun _ ↦ f PUnit.unit μ)

/-- Existence form of `catFreeObject_of_coproduct_family`. -/
theorem isCatFreeObject_of_coproduct_family {C : Type uC} [Category.{vC, uC} C]
    {ι : Type uι} (sq : ι → C ⥤ Type uS) (F_mu : ι → C)
    (h_mu : ∀ μ : ι, IsCatFreeObject (sq μ) (F_mu μ) PUnit.{uM + 1})
    (c : Cofan F_mu) (hc : IsColimit c) :
    IsCatFreeObject (catProductFunctor sq) c.pt PUnit.{uM + 1} :=
  ⟨catFreeObject_of_coproduct_family sq F_mu (fun μ ↦ Classical.choice (h_mu μ)) c hc⟩

/-- A categorical coproduct of `M` copies of a `□`-free object over a singleton base is `□`-free
over `M`. -/
def catFreeObject_of_coproduct_base {C : Type uC} [Category.{vC, uC} C]
    (sq : C ⥤ Type uS) (F₀ : C) (d₀ : CatFreeObject sq F₀ PUnit.{uG + 1})
    (M : Type uM) (c : Cofan (fun _ : M ↦ F₀)) (hc : IsColimit c) :
    CatFreeObject sq c.pt M where
  equiv Y :=
    { toFun := fun f ↦ Cofan.IsColimit.desc hc fun t ↦ d₀.equiv Y fun _ ↦ f t
      invFun := fun Φ t ↦ (d₀.equiv Y).symm (c.inj t ≫ Φ) PUnit.unit
      left_inv := fun f ↦ funext fun t ↦ by simp [Cofan.IsColimit.fac]
      right_inv := fun Φ ↦ Cofan.IsColimit.hom_ext hc _ _ fun t ↦ by
        rw [Cofan.IsColimit.fac]
        have heq : (fun _ : PUnit.{uG + 1} ↦ (d₀.equiv Y).symm (c.inj t ≫ Φ) PUnit.unit) =
            (d₀.equiv Y).symm (c.inj t ≫ Φ) := funext fun p ↦ by cases p; rfl
        rw [heq, Equiv.apply_symm_apply] }
  naturality φ f := Cofan.IsColimit.hom_ext hc _ _ fun t ↦ by
    dsimp
    rw [Cofan.IsColimit.fac, ← Category.assoc, Cofan.IsColimit.fac]
    exact d₀.naturality φ (fun _ ↦ f t)

/-- Existence form of `catFreeObject_of_coproduct_base`. -/
theorem isCatFreeObject_of_coproduct_base {C : Type uC} [Category.{vC, uC} C]
    (sq : C ⥤ Type uS) (F₀ : C) (h₀ : IsCatFreeObject sq F₀ PUnit.{uG + 1})
    (M : Type uM) (c : Cofan (fun _ : M ↦ F₀)) (hc : IsColimit c) :
    IsCatFreeObject sq c.pt M :=
  ⟨catFreeObject_of_coproduct_base sq F₀ (Classical.choice h₀) M c hc⟩

end GeneralCatFree

section RemarkAKindOfFreeness

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- Morphism assignment of `\overline{⊙}_ν : LNor → Set` sending `φ : G →ₗ[𝕜] E` to
`lTensorMap (fam.subspace ν) φ`. -/
def overlineOdotMap (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (φ : G →ₗ[𝕜] E) : fam.subspace ν ⊗[𝕜] G →ₗ[𝕜] fam.subspace ν ⊗[𝕜] E :=
  lTensorMap (fam.subspace ν) φ

/-- Universal bijection exhibiting `(L^ν)^*` with `minLSpace` as free with respect to
`\overline{⊙}_ν` on a singleton base in the category `LNor` of `L`-spaces and `L`-bounded
operators. -/
def odotNuLBoundedEquiv (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    (fam.subspace ν ⊗[𝕜] E) ≃
      {φ : StrongDual 𝕜 (fam.subspace ν) →ₗ[𝕜] E //
        IsLBounded (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν))) S_E φ} where
  toFun v := ⟨iNuEquiv fam ν hfin E v, isLBounded_of_strongDual fam ν hfin S_E _⟩
  invFun φ := (iNuEquiv fam ν hfin E).symm φ.1
  left_inv v := (iNuEquiv fam ν hfin E).symm_apply_apply v
  right_inv φ := Subtype.ext ((iNuEquiv fam ν hfin E).apply_symm_apply φ.1)

/-- Forward operator of `odotNuLBoundedEquiv`. -/
@[simp]
theorem odotNuLBoundedEquiv_apply (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (v : fam.subspace ν ⊗[𝕜] E) :
    (odotNuLBoundedEquiv fam ν hfin S_E v).1 = iNuAux fam ν E v := by
  unfold odotNuLBoundedEquiv; simp

/-- Naturality of `odotNuLBoundedEquiv` with respect to `overlineOdotMap`. -/
theorem odotNuLBoundedEquiv_natural (fam : ComplementedFamily 𝕜 L Λ) (ν : Λ)
    (hfin : FiniteDimensional 𝕜 (fam.subspace ν))
    {G : Type uG} {E : Type uE} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    (S_G : LSpace 𝕜 L G) (S_E : LSpace 𝕜 L E) (ψ : G →ₗ[𝕜] E)
    (v : fam.subspace ν ⊗[𝕜] G) :
    (odotNuLBoundedEquiv fam ν hfin S_E (overlineOdotMap fam ν ψ v)).1 =
      ψ.comp (odotNuLBoundedEquiv fam ν hfin S_G v).1 := by
  rw [odotNuLBoundedEquiv_apply, odotNuLBoundedEquiv_apply]
  unfold overlineOdotMap
  ext g
  induction v using TensorProduct.inductionOn with
  | tmul _ _ => simp [map_smul]
  | add _ _ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]

private theorem lbNorm_id_eq_one [Nontrivial L] {X : Type uE} [AddCommGroup X] [Module 𝕜 X]
    [Nontrivial X] (S : LSpace 𝕜 L X) : lbNorm S S (LinearMap.id : X →ₗ[𝕜] X) = 1 := by
  refine le_antisymm (lbNorm_id_le S) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_pos : 0 < S.norm x :=
    lt_of_le_of_ne (S.norm_nonneg x) (Ne.symm (mt S.norm_eq_zero_iff.mp hx))
  have hle := (isLBounded_id S).norm_apply_le x
  rw [LinearMap.id_apply, le_mul_iff_one_le_left hx_pos] at hle
  exact hle

/-- In `LNor` (for `[Nontrivial L]`), an infinite family of copies of any nontrivial `LSpace` has
no categorical coproduct. -/
theorem not_exists_coprod_in_lNor_const [Nontrivial L] (ι : Type uι) [Infinite ι]
    {X₀ : Type uE} [AddCommGroup X₀] [Module 𝕜 X₀] [Nontrivial X₀] (S₀ : LSpace 𝕜 L X₀) :
    ¬ ∃ (C : Type uE) (_ : AddCommGroup C) (_ : Module 𝕜 C) (S_C : LSpace 𝕜 L C)
        (in_i : ∀ _ : ι, X₀ →ₗ[𝕜] C),
        (∀ i, IsLBounded S₀ S_C (in_i i)) ∧
        ∀ (E : Type uE) [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
          (φ : ∀ _ : ι, X₀ →ₗ[𝕜] E), (∀ i, IsLBounded S₀ S_E (φ i)) →
          ∃ Φ : C →ₗ[𝕜] E, IsLBounded S_C S_E Φ ∧ ∀ i, Φ.comp (in_i i) = φ i := by
  classical
  rintro ⟨C, _, _, S_C, in_i, hin_bdd, hcop⟩
  by_cases hzero : ∃ i₀ : ι, in_i i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    obtain ⟨Φ, _, hΦ⟩ := hcop X₀ S₀ (fun _ ↦ LinearMap.id) (fun _ ↦ isLBounded_id S₀)
    have hcomp := hΦ i₀
    rw [hi₀, LinearMap.comp_zero] at hcomp
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X₀)
    exact hx₀ (LinearMap.congr_fun hcomp x₀).symm
  · push Not at hzero
    have hpos : ∀ i : ι, 0 < lbNorm S₀ S_C (in_i i) := fun i ↦
      lt_of_le_of_ne (lbNorm_nonneg _ _ _)
        (Ne.symm fun h0 ↦ hzero i (eq_zero_of_lbNorm_eq_zero (hin_bdd i) h0))
    let e : ℕ ↪ ι := Infinite.natEmbedding ι
    let c : ι → ℝ := fun i ↦
      if h : i ∈ Set.range e then (Classical.choose h + 1 : ℝ) * lbNorm S₀ S_C (in_i i) else 0
    have hc_pos : ∀ k : ℕ, c (e k) = (k + 1 : ℝ) * lbNorm S₀ S_C (in_i (e k)) := fun k ↦ by
      dsimp only [c]
      split_ifs with h
      · rw [e.injective (Classical.choose_spec h)]
      · exact (h ⟨k, rfl⟩).elim
    let φ : ∀ _ : ι, X₀ →ₗ[𝕜] X₀ := fun i ↦ (c i : 𝕜) • LinearMap.id
    obtain ⟨Φ, hΦ_bdd, hΦ_eq⟩ := hcop X₀ S₀ φ (fun i ↦ (isLBounded_id S₀).smul (c i : 𝕜))
    obtain ⟨N, hN⟩ := exists_nat_gt (lbNorm S_C S₀ Φ)
    have h1 : lbNorm S₀ S₀ (φ (e N)) = (N + 1 : ℝ) * lbNorm S₀ S_C (in_i (e N)) := by
      dsimp [φ]
      rw [lbNorm_smul _ (isLBounded_id S₀), lbNorm_id_eq_one S₀, mul_one,
        RCLike.norm_ofReal, abs_of_pos, hc_pos N]
      rw [hc_pos N]
      exact mul_pos (by positivity) (hpos (e N))
    have h2 : lbNorm S₀ S₀ (φ (e N)) ≤ lbNorm S_C S₀ Φ * lbNorm S₀ S_C (in_i (e N)) := by
      rw [← hΦ_eq (e N)]
      exact lbNorm_comp_le hΦ_bdd (hin_bdd (e N))
    rw [h1] at h2
    have hle := le_of_mul_le_mul_right h2 (hpos (e N))
    linarith

/-- For `[Nontrivial L]` and any infinite index type `ι`, `LNor` does not admit arbitrary
`ι`-indexed coproducts in `Type uE`. -/
theorem not_exists_coprod_in_lNor [Nontrivial L] (ι : Type uι) [Infinite ι] :
    ∃ (X : ι → Type uE) (_ : ∀ i, AddCommGroup (X i)) (_ : ∀ i, Module 𝕜 (X i))
      (S : ∀ i, LSpace 𝕜 L (X i)),
      ¬ ∃ (C : Type uE) (_ : AddCommGroup C) (_ : Module 𝕜 C) (S_C : LSpace 𝕜 L C)
          (in_i : ∀ i : ι, X i →ₗ[𝕜] C),
          (∀ i, IsLBounded (S i) S_C (in_i i)) ∧
          ∀ (E : Type uE) [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
            (φ : ∀ i : ι, X i →ₗ[𝕜] E), (∀ i, IsLBounded (S i) S_E (φ i)) →
            ∃ Φ : C →ₗ[𝕜] E, IsLBounded S_C S_E Φ ∧ ∀ i, Φ.comp (in_i i) = φ i := by
  have hinj : Function.Injective (fun c : 𝕜 ↦ (RCLike.re c, RCLike.im c)) :=
    fun _ _ h ↦ RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have : Small.{0} 𝕜 := small_of_injective hinj
  have : Small.{uE} 𝕜 := small_lift.{u𝕜, uE, 0} 𝕜
  let e₀ : Shrink.{uE} 𝕜 ≃ₗ[𝕜] 𝕜 := Shrink.linearEquiv 𝕜 𝕜
  let S₀ := pullbackLSpace (minLSpace 𝕜 L 𝕜) e₀
  have : Nontrivial (Shrink.{uE} 𝕜) := ⟨⟨e₀.symm 1, e₀.symm 0,
    fun h ↦ one_ne_zero (e₀.symm.injective h)⟩⟩
  exact ⟨fun _ ↦ Shrink.{uE} 𝕜, inferInstance, inferInstance, fun _ ↦ S₀,
    not_exists_coprod_in_lNor_const ι S₀⟩

end RemarkAKindOfFreeness

section CriterionAndRemark

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- `⊙`-free `L`-spaces exist for every base `M` if and only if every subspace `L^ν` in `fam` is
finite-dimensional. -/
theorem exists_odotFree_iff_finiteDimensional (fam : ComplementedFamily 𝕜 L Λ) :
    (∀ M : Type uM, ∃ (F : Type (max uM uΛ uL u𝕜)) (_ : AddCommGroup F) (_ : Module 𝕜 F)
      (S_F : LSpace 𝕜 L F), IsFreeLSpace (odotFunctor fam) S_F M) ↔
    ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν) := by
  refine ⟨fun hex ↦ ?_, fun hfin M ↦ ⟨odotFreeSpace fam M, inferInstance, inferInstance,
    odotFreeLSpace fam M, odotFree_isFreeLSpace fam hfin M⟩⟩
  obtain ⟨F, _, _, S_F, hfree⟩ := hex PUnit.{uM + 1}
  exact finiteDimensional_of_odotFree fam S_F hfree

private def topSubEquiv (ν : PUnit.{1}) :
    (ComplementedFamily.top 𝕜 L).subspace ν ≃ₗ[𝕜] L :=
  Submodule.topEquiv

private theorem tensorEmb_top_eq (ν : PUnit.{1}) {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (u : (ComplementedFamily.top 𝕜 L).subspace ν ⊗[𝕜] E) :
    tensorEmb (ComplementedFamily.top 𝕜 L) ν E u =
      (LinearEquiv.rTensor E (topSubEquiv ν)) u := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ =>
      rw [tensorEmb_tmul]
      rfl
  | add _ _ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]

/-- Natural equivalence between `S_E.closedUnitBall` and
`∀ ν : PUnit.{1}, OdotFiber (ComplementedFamily.top 𝕜 L) ν S_E`. -/
def circleOdotTopEquiv {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    S_E.closedUnitBall ≃ ∀ ν : PUnit.{1}, OdotFiber (ComplementedFamily.top 𝕜 L) ν S_E where
  toFun v ν :=
    ⟨(LinearEquiv.rTensor E (topSubEquiv ν)).symm v.1, by
      rw [tensorEmb_top_eq ν, LinearEquiv.apply_symm_apply]
      exact (S_E.mem_closedUnitBall_iff).mp v.2⟩
  invFun u :=
    ⟨LinearEquiv.rTensor E (topSubEquiv ()) (u ()).toTensor, by
      rw [S_E.mem_closedUnitBall_iff, ← tensorEmb_top_eq ()]
      exact (u ()).norm_le⟩
  left_inv v := Subtype.ext ((LinearEquiv.rTensor E (topSubEquiv ())).apply_symm_apply v.1)
  right_inv u := funext fun ν ↦ OdotFiber.ext <| by
    cases ν
    exact (LinearEquiv.rTensor E (topSubEquiv ())).symm_apply_apply (u ()).toTensor

private theorem circleOdotTopEquiv_apply_toTensor {E : Type uE} [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) (v : S_E.closedUnitBall) (ν : PUnit.{1}) :
    (circleOdotTopEquiv S_E v ν).toTensor =
      (LinearEquiv.rTensor E (topSubEquiv ν)).symm v.1 := by
  unfold circleOdotTopEquiv; rfl

private theorem circleOdotTopEquiv_natural {G : Type uG} {E : Type uE}
    [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E}
    (ψ : G →ₗ[𝕜] E) (hψ : IsLContractive S_G S_E ψ) (v : S_G.closedUnitBall) :
    circleOdotTopEquiv S_E (circleMap ψ hψ v) =
      odotMap (ComplementedFamily.top.{u𝕜, uL, 0} 𝕜 L) ψ hψ (circleOdotTopEquiv S_G v) := by
  ext ν : 1
  cases ν
  apply OdotFiber.ext
  rw [odotMap_apply, odotNuMap_apply, circleOdotTopEquiv_apply_toTensor,
    circleOdotTopEquiv_apply_toTensor]
  apply (LinearEquiv.rTensor E (topSubEquiv ())).injective
  rw [LinearEquiv.apply_symm_apply, circleMap_apply, ← tensorEmb_top_eq (),
    ← lTensorMap_tensorEmb, tensorEmb_top_eq (), LinearEquiv.apply_symm_apply]

/-- If a `○`-free `L`-space over a nonempty base `M` exists, then `L` is finite-dimensional. -/
theorem finiteDimensional_of_circleFree {F : Type uF} [AddCommGroup F] [Module 𝕜 F]
    (S_F : LSpace 𝕜 L F) {M : Type uM} [Nonempty M]
    (hfree : IsFreeLSpace (circleFunctor 𝕜 L) S_F M) : FiniteDimensional 𝕜 L := by
  rw [isFreeLSpace_def] at hfree
  obtain ⟨d⟩ := hfree
  let fam0 : ComplementedFamily 𝕜 L PUnit.{1} := ComplementedFamily.top 𝕜 L
  let d' : FreeLSpace (odotFunctor fam0) S_F M :=
    { equiv := fun S_E ↦
        (Equiv.piCongrRight fun _ ↦
          ((odotFunctorObjEquiv fam0 S_E).trans
            (circleOdotTopEquiv S_E).symm).trans
            (circleFunctorObjEquiv S_E).symm).trans (d.equiv S_E)
      naturality := fun ψ hψ f ↦ by
        let g : M → (circleFunctor 𝕜 L).obj _ := fun t ↦
          (circleFunctorObjEquiv _).symm ((circleOdotTopEquiv _).symm
            ((odotFunctorObjEquiv fam0 _) (f t)))
        have hnat := d.naturality ψ hψ g
        have hg_eq : (Equiv.piCongrRight fun _ ↦
            ((odotFunctorObjEquiv fam0 _).trans
              (circleOdotTopEquiv _).symm).trans
              (circleFunctorObjEquiv _).symm) f = g := rfl
        dsimp only [Equiv.trans_apply]
        rw [hg_eq, ← hnat]
        congr 2
        funext t
        dsimp only [g, Function.comp_apply]
        rw [circleFunctor_map_symm]
        change (circleFunctorObjEquiv _).symm ((circleOdotTopEquiv _).symm
            (odotMap fam0 ψ hψ ((odotFunctorObjEquiv fam0 _) (f t)))) = _
        congr 1
        apply (circleOdotTopEquiv _).injective
        rw [Equiv.apply_symm_apply, circleOdotTopEquiv_natural, Equiv.apply_symm_apply] }
  have htop : FiniteDimensional 𝕜 (fam0.subspace ()) :=
    finiteDimensional_of_odotFree fam0 S_F ((isFreeLSpace_iff _ _ _).mpr ⟨d'⟩) ()
  exact (topSubEquiv (𝕜 := 𝕜) (L := L) ()).finiteDimensional

/-- `○`-free `L`-spaces exist for every base `M` if and only if `L` is finite-dimensional. -/
theorem exists_circleFree_iff_finiteDimensional :
    (∀ M : Type uM, ∃ (F : Type (max uM uL u𝕜)) (_ : AddCommGroup F) (_ : Module 𝕜 F)
      (S_F : LSpace 𝕜 L F), IsFreeLSpace (circleFunctor 𝕜 L) S_F M) ↔
    FiniteDimensional 𝕜 L := by
  refine ⟨fun hex ↦ ?_, fun hfin M ↦ ?_⟩
  · obtain ⟨F, _, _, S_F, hfree⟩ := hex PUnit.{uM + 1}
    exact finiteDimensional_of_circleFree S_F hfree
  · let fam0 : ComplementedFamily 𝕜 L PUnit.{1} := ComplementedFamily.top 𝕜 L
    have htop : ∀ ν : PUnit.{1}, FiniteDimensional 𝕜 (fam0.subspace ν) :=
      fun ν ↦ (topSubEquiv (𝕜 := 𝕜) (L := L) ν).symm.finiteDimensional
    refine ⟨odotFreeSpace fam0 M, inferInstance, inferInstance,
      odotFreeLSpace fam0 M,
      (isFreeLSpace_iff _ _ _).mpr ⟨{ equiv := fun S_E ↦ ?_, naturality := ?_ }⟩⟩
    · exact (Equiv.piCongrRight fun _ ↦
        (circleFunctorObjEquiv S_E).trans (circleOdotTopEquiv S_E)).trans
          (odotFreeEquiv fam0 htop M S_E)
    · intro G E _ _ _ _ S_G S_E ψ hψ f
      change (odotFreeEquiv fam0 htop M S_E
          (fun t ↦ circleOdotTopEquiv S_E ((circleFunctorObjEquiv S_E)
            (((circleFunctor 𝕜 L).map ψ hψ ∘ f) t)))).1 =
        ψ.comp (odotFreeEquiv fam0 htop M S_G
          (fun t ↦ circleOdotTopEquiv S_G ((circleFunctorObjEquiv S_G) (f t)))).1
      have hf : (fun t ↦ circleOdotTopEquiv S_E ((circleFunctorObjEquiv S_E)
          (((circleFunctor 𝕜 L).map ψ hψ ∘ f) t))) =
          odotMap fam0 ψ hψ ∘
            fun t ↦ circleOdotTopEquiv S_G ((circleFunctorObjEquiv S_G) (f t)) := by
        funext t
        exact circleOdotTopEquiv_natural ψ hψ ((circleFunctorObjEquiv S_G) (f t))
      rw [hf]
      exact odotFreeEquiv_natural fam0 htop M ψ hψ _

end CriterionAndRemark

section NormOfIEfAndPi

variable {𝕜 : Type u𝕜} {L : Type uL} {Λ : Type uΛ}
  [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L]

/-- Supremum norm `|||f||| := sup_t sup_ν ‖f(t)_ν‖_{L ⊗ E}` for `f : M → ⊙(E)`. -/
def odotFunNorm (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) : ℝ :=
  ⨆ t : M, ⨆ ν : Λ, S_E.tensorNorm (tensorEmb fam ν E (f t ν).toTensor)

private theorem odotFunNorm_bddAbove_inner (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) (t : M) :
    BddAbove (Set.range fun ν : Λ ↦ S_E.tensorNorm (tensorEmb fam ν E (f t ν).toTensor)) :=
  ⟨1, by rintro _ ⟨ν, rfl⟩; exact (f t ν).norm_le⟩

private theorem odotFunNorm_bddAbove_outer (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) :
    BddAbove (Set.range fun t : M ↦
      ⨆ ν : Λ, S_E.tensorNorm (tensorEmb fam ν E (f t ν).toTensor)) :=
  ⟨1, by
    rintro _ ⟨t, rfl⟩
    by_cases hΛ : Nonempty Λ
    · exact ciSup_le fun ν ↦ (f t ν).norm_le
    · rw [not_nonempty_iff] at hΛ; simp⟩

/-- Nonnegativity of `odotFunNorm fam f`. -/
theorem odotFunNorm_nonneg (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) : 0 ≤ odotFunNorm fam f :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ S_E.tensorNorm_nonneg _

/-- Upper bound `odotFunNorm fam f ≤ 1`. -/
theorem odotFunNorm_le_one (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) : odotFunNorm fam f ≤ 1 := by
  by_cases hM : Nonempty M
  · refine ciSup_le fun t ↦ ?_
    by_cases hΛ : Nonempty Λ
    · exact ciSup_le fun ν ↦ (f t ν).norm_le
    · rw [not_nonempty_iff] at hΛ; simp
  · rw [not_nonempty_iff] at hM; simp [odotFunNorm]

/-- Every coordinate tensor norm `(f t ν).toTensor` is bounded above by `odotFunNorm fam f`. -/
theorem le_odotFunNorm (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) (t : M) (ν : Λ) :
    S_E.tensorNorm (tensorEmb fam ν E (f t ν).toTensor) ≤ odotFunNorm fam f :=
  (le_ciSup (odotFunNorm_bddAbove_inner fam f t) ν).trans
    (le_ciSup (odotFunNorm_bddAbove_outer fam f) t)

/-- Scalar multiplication `λ · f` on `M → ⊙(E)` for `λ ∈ [0, 1]`. -/
def odotFunSmul (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) : M → ∀ ν : Λ, OdotFiber fam ν S_E :=
  fun t ν ↦ ⟨(lam : 𝕜) • (f t ν).toTensor, by
    rw [map_smul, S_E.tensorNorm_smul, RCLike.norm_ofReal, abs_of_nonneg hlam0]
    exact (mul_le_mul_of_nonneg_left (f t ν).norm_le hlam0).trans (by linarith)⟩

/-- Underlying tensor of `odotFunSmul fam hlam0 hlam1 f t ν`. -/
@[simp]
theorem odotFunSmul_toTensor (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) (t : M) (ν : Λ) :
    (odotFunSmul fam hlam0 hlam1 f t ν).toTensor = (lam : 𝕜) • (f t ν).toTensor := by
  unfold odotFunSmul; rfl

/-- Homogeneity of `odotFunNorm` under `odotFunSmul` for `λ ∈ [0, 1]`. -/
theorem odotFunNorm_smul (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] {S_E : LSpace 𝕜 L E}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) :
    odotFunNorm fam (odotFunSmul fam hlam0 hlam1 f) = lam * odotFunNorm fam f := by
  dsimp [odotFunNorm]
  rw [Real.mul_iSup_of_nonneg hlam0]
  congr 1
  funext t
  rw [Real.mul_iSup_of_nonneg hlam0]
  congr 1
  funext ν
  rw [odotFunSmul_toTensor, map_smul, S_E.tensorNorm_smul, RCLike.norm_ofReal, abs_of_nonneg hlam0]

private theorem lbNorm_odotEquiv_eq_aux (fam : ComplementedFamily 𝕜 L Λ) {M : Type uM}
    {F : Type uF} [AddCommGroup F] [Module 𝕜 F] (S_F : LSpace 𝕜 L F)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (equiv : (M → ∀ ν : Λ, OdotFiber fam ν S_E) ≃ {φ : F →ₗ[𝕜] E // IsLContractive S_F S_E φ})
    (hnat : ∀ (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (f : M → ∀ ν : Λ, OdotFiber fam ν S_E),
      (equiv (odotFunSmul fam hc0 hc1 f)).1 = (c : 𝕜) • (equiv f).1)
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) :
    lbNorm S_F S_E (equiv f).1 = odotFunNorm fam f := by
  have h_unit : ∀ g : M → ∀ ν : Λ, OdotFiber fam ν S_E,
      odotFunNorm fam g = 1 → lbNorm S_F S_E (equiv g).1 = 1 := by
    intro g hg
    refine le_antisymm (equiv g).2.lbNorm_le_one ?_
    by_contra hlt
    push Not at hlt
    let lam : ℝ := (lbNorm S_F S_E (equiv g).1 + 1) / 2
    have hlam0 : 0 < lam := by dsimp only [lam]; linarith [lbNorm_nonneg S_F S_E (equiv g).1]
    have hlam1 : lam < 1 := by dsimp only [lam]; linarith
    have hle_lam : lbNorm S_F S_E (equiv g).1 ≤ lam := by dsimp only [lam]; linarith
    let ψ : {φ : F →ₗ[𝕜] E // IsLContractive S_F S_E φ} :=
      ⟨((lam⁻¹ : ℝ) : 𝕜) • (equiv g).1, (isLContractive_iff _ _ _).mpr
        ⟨(equiv g).2.isLBounded.smul _, by
          rw [lbNorm_smul _ (equiv g).2.isLBounded, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.mpr hlam0)]
          exact (mul_le_mul_of_nonneg_left hle_lam (inv_pos.mpr hlam0).le).trans_eq
            (inv_mul_cancel₀ hlam0.ne')⟩⟩
    let h := equiv.symm ψ
    have heqh : equiv (odotFunSmul fam hlam0.le hlam1.le h) = equiv g := Subtype.ext <| by
      rw [hnat lam hlam0.le hlam1.le h, equiv.apply_symm_apply ψ]
      dsimp only [ψ]
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hlam0.ne', RCLike.ofReal_one, one_smul]
    have hgh := equiv.injective heqh
    have hcontr : 1 = lam * odotFunNorm fam h := by
      rw [← hg, ← hgh, odotFunNorm_smul]
    have hle : lam * odotFunNorm fam h ≤ lam :=
      (mul_le_mul_of_nonneg_left (odotFunNorm_le_one fam h) hlam0.le).trans_eq (mul_one _)
    linarith
  let r := odotFunNorm fam f
  have hr0 : 0 ≤ r := odotFunNorm_nonneg fam f
  have hr1 : r ≤ 1 := odotFunNorm_le_one fam f
  by_cases hr_zero : r = 0
  · have hfz : odotFunSmul fam le_rfl zero_le_one f = f := funext fun t ↦ funext fun ν ↦
      OdotFiber.ext <| by
        have htn : S_E.tensorNorm (tensorEmb fam ν E (f t ν).toTensor) = 0 :=
          le_antisymm ((le_odotFunNorm fam f t ν).trans_eq hr_zero) (S_E.tensorNorm_nonneg _)
        have h0 := tensorEmb_injective fam ν E ((S_E.eq_zero_of_tensorNorm_eq_zero htn).trans
          (map_zero _).symm)
        simp [h0]
    have h0 := hnat 0 le_rfl zero_le_one f
    rw [hfz, RCLike.ofReal_zero, zero_smul] at h0
    rw [h0, lbNorm_zero, ← hr_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    let f₀ : M → ∀ ν : Λ, OdotFiber fam ν S_E := fun t ν ↦
      ⟨((r⁻¹ : ℝ) : 𝕜) • (f t ν).toTensor, by
        rw [map_smul, S_E.tensorNorm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (mul_le_mul_of_nonneg_left (le_odotFunNorm fam f t ν)
          (inv_pos.mpr hr_pos).le).trans_eq (inv_mul_cancel₀ hr_pos.ne')⟩
    have hf_eq : odotFunSmul fam hr0 hr1 f₀ = f := funext fun t ↦ funext fun ν ↦
      OdotFiber.ext <| by
        rw [odotFunSmul_toTensor]
        dsimp only [f₀]
        rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', RCLike.ofReal_one, one_smul]
    have hf0_norm : odotFunNorm fam f₀ = 1 := by
      have hsm := odotFunNorm_smul fam hr0 hr1 f₀
      rw [hf_eq] at hsm
      exact mul_left_cancel₀ hr_pos.ne' (hsm.symm.trans (mul_one r).symm)
    have hI := hnat r hr0 hr1 f₀
    rw [hf_eq] at hI
    rw [hI, lbNorm_smul _ (equiv f₀).2.isLBounded, h_unit f₀ hf0_norm, mul_one,
      RCLike.norm_ofReal, abs_of_nonneg hr0]

/-- For any `⊙`-free `L`-space `d : FreeLSpace (odotFunctor fam) S_F M`, the universal operator
`I_E(f)` satisfies `‖I_E(f)‖_{Lb} = |||f|||`. -/
theorem FreeLSpace.lbNorm_equiv_eq (fam : ComplementedFamily 𝕜 L Λ)
    {F E : Type uE} [AddCommGroup F] [Module 𝕜 F] [AddCommGroup E] [Module 𝕜 E]
    {S_F : LSpace 𝕜 L F} {S_E : LSpace 𝕜 L E} {M : Type uM}
    (d : FreeLSpace (odotFunctor fam) S_F M) (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) :
    lbNorm S_F S_E (d.equiv S_E ((odotFunctorObjEquiv fam S_E).symm ∘ f)).1 =
      odotFunNorm fam f := by
  let equiv' := (Equiv.piCongrRight fun _ : M ↦ (odotFunctorObjEquiv fam S_E).symm).trans
    (d.equiv S_E)
  refine lbNorm_odotEquiv_eq_aux fam S_F S_E equiv' (fun c hc0 hc1 g ↦ ?_) f
  have hc : IsLContractive S_E S_E ((c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)) := by
    rw [isLContractive_def]
    intro u
    rw [lTensorMap_smul, lTensorMap_id, LinearMap.id_apply, S_E.tensorNorm_smul,
      RCLike.norm_ofReal, abs_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_right hc1 (S_E.tensorNorm_nonneg u)).trans_eq (one_mul _)
  have hnat := d.naturality ((c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)) hc
    ((odotFunctorObjEquiv fam S_E).symm ∘ g)
  have hmap : (odotFunctor fam).map ((c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)) hc ∘
      ((odotFunctorObjEquiv fam S_E).symm ∘ g) =
      (odotFunctorObjEquiv fam S_E).symm ∘ odotFunSmul fam hc0 hc1 g := by
    funext t ν
    apply OdotFiber.ext
    change (odotMap fam ((c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)) hc (g t) ν).toTensor =
      (odotFunSmul fam hc0 hc1 g t ν).toTensor
    rw [odotMap_apply, odotNuMap_apply, odotFunSmul_toTensor]
    simp
  rw [hmap] at hnat
  dsimp only [equiv', Equiv.trans_apply]
  change (d.equiv S_E ((odotFunctorObjEquiv fam S_E).symm ∘ odotFunSmul fam hc0 hc1 g)).1 =
    (c : 𝕜) • (d.equiv S_E ((odotFunctorObjEquiv fam S_E).symm ∘ g)).1
  rw [hnat]
  ext x
  simp

/-- Cross-universe operator-norm identity `‖I_E(f)‖_{Lb} = |||f|||` for `odotFreeEquiv`. -/
theorem lbNorm_odotFreeEquiv_eq (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν)) (M : Type uM)
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (f : M → ∀ ν : Λ, OdotFiber fam ν S_E) :
    lbNorm (odotFreeLSpace fam M) S_E (odotFreeEquiv fam hfin M S_E f).1 = odotFunNorm fam f := by
  refine lbNorm_odotEquiv_eq_aux fam (odotFreeLSpace fam M) S_E
    (odotFreeEquiv fam hfin M S_E) (fun c hc0 hc1 g ↦ ?_) f
  have hc : IsLContractive S_E S_E ((c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)) := by
    rw [isLContractive_def]
    intro u
    rw [lTensorMap_smul, lTensorMap_id, LinearMap.id_apply, S_E.tensorNorm_smul,
      RCLike.norm_ofReal, abs_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_right hc1 (S_E.tensorNorm_nonneg u)).trans_eq (one_mul _)
  have hnat := odotFreeEquiv_natural fam hfin M ((c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)) hc g
  have hmap : odotMap fam ((c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)) hc ∘ g =
      odotFunSmul fam hc0 hc1 g := by
    funext t ν
    apply OdotFiber.ext
    dsimp only [Function.comp_apply]
    rw [odotMap_apply, odotNuMap_apply, odotFunSmul_toTensor]
    simp
  rw [hmap] at hnat
  rw [hnat]
  ext x
  simp

/-- Explicit canonical quotient operator `π = ⊕_{u, ν} I^ν_E(u_ν) : F^⊙(⊙ E) →ₗ[𝕜] E`. -/
def odotPi (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    odotFreeSpace fam (∀ ν : Λ, OdotFiber fam ν S_E) →ₗ[𝕜] E :=
  (odotFreeEquiv fam hfin (∀ ν : Λ, OdotFiber fam ν S_E) S_E id).1

/-- Double coproduct formula for `odotPi`. -/
theorem odotPi_eq_coprodLM (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    odotPi fam hfin S_E = L1DirectSum.coprodLM fun u ↦ L1DirectSum.coprodLM fun ν ↦
      (odotNuFreeEquiv fam ν (hfin ν) S_E (u ν)).1 := by
  unfold odotPi
  rw [odotFreeEquiv_apply]
  congr 1
  funext u
  rw [odotStarEquiv_apply]
  rfl

/-- `odotPi fam hfin S_E` is `L`-contractive. -/
theorem odotPi_isLContractive (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    IsLContractive (odotFreeLSpace fam (∀ ν : Λ, OdotFiber fam ν S_E)) S_E
      (odotPi fam hfin S_E) :=
  (odotFreeEquiv fam hfin (∀ ν : Λ, OdotFiber fam ν S_E) S_E id).2

/-- Explicit right-inverse section `z ↦ (..., w^ν_{(ν, z)}, ...)` in `⊙ F^⊙(⊙ E)`. -/
def odotPiSection (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (z : ∀ ν : Λ, OdotFiber fam ν S_E) :
    ∀ ν : Λ, OdotFiber fam ν (odotFreeLSpace fam (∀ μ : Λ, OdotFiber fam μ S_E)) :=
  fun ν ↦
    let s₁ := L1DirectSum.single (𝕜 := 𝕜)
      (X := fun _ : (∀ μ : Λ, OdotFiber fam μ S_E) ↦ odotStarSpace fam) z
    let s₂ := L1DirectSum.single (𝕜 := 𝕜)
      (X := fun μ : Λ ↦ StrongDual 𝕜 (fam.subspace μ)) ν
    ⟨lTensorMap (fam.subspace ν) (s₁.toLinearMap.comp s₂.toLinearMap)
      (wNuSub fam ν (hfin ν)), by
        rw [← lTensorMap_tensorEmb, tensorEmb_wNuSub]
        have h1 : IsLContractive (odotStarLSpace fam)
            (odotFreeLSpace fam (∀ μ : Λ, OdotFiber fam μ S_E)) s₁.toLinearMap :=
          (single_isLIsometric (fun _ ↦ odotStarLSpace fam) z).isLContractive
        have h2 : IsLContractive (minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace ν)))
            (odotStarLSpace fam) s₂.toLinearMap :=
          (single_isLIsometric (fun μ ↦ minLSpace 𝕜 L (StrongDual 𝕜 (fam.subspace μ)))
            ν).isLContractive
        exact ((isLContractive_def _ _ _).mp (h1.comp h2) (wNu fam ν (hfin ν))).trans
          (tensorNorm_wNu_le_one fam ν (hfin ν))⟩

/-- Direct verification `(⊙ π)(odotPiSection z) = z`. -/
theorem odotMap_odotPi_odotPiSection (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E)
    (z : ∀ ν : Λ, OdotFiber fam ν S_E) :
    odotMap fam (odotPi fam hfin S_E) (odotPi_isLContractive fam hfin S_E)
      (odotPiSection fam hfin S_E z) = z := by
  funext ν
  apply OdotFiber.ext
  rw [odotMap_apply, odotNuMap_apply]
  dsimp [odotPiSection]
  rw [← LinearMap.comp_apply, ← lTensorMap_comp, ← LinearMap.comp_assoc, odotPi_eq_coprodLM,
    L1DirectSum.coprodLM_comp_single, L1DirectSum.coprodLM_comp_single]
  have hsymm := congrArg OdotFiber.toTensor
    ((odotNuFreeEquiv fam ν (hfin ν) S_E).symm_apply_apply (z ν))
  rwa [odotNuFreeEquiv_symm_apply] at hsymm

/-- Cross-universe surjectivity of `odotMap` on `odotPi`. -/
theorem odotPi_surjective (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    Function.Surjective (odotMap fam (odotPi fam hfin S_E) (odotPi_isLContractive fam hfin S_E)) :=
  fun z ↦ ⟨odotPiSection fam hfin S_E z, odotMap_odotPi_odotPiSection fam hfin S_E z⟩

/-- When `E` shares the free-space universe, `odotPi fam hfin S_E` is `⊙`-admissible. -/
theorem odotPi_isAdmissible (fam : ComplementedFamily 𝕜 L Λ)
    (hfin : ∀ ν : Λ, FiniteDimensional 𝕜 (fam.subspace ν))
    {E : Type (max uE uΛ uL u𝕜)} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 L E) :
    (odotFunctor fam).IsAdmissible (odotFreeLSpace fam (∀ ν : Λ, OdotFiber fam ν S_E)) S_E
      (odotPi fam hfin S_E) := by
  rw [LFunctor.isAdmissible_iff]
  refine ⟨odotPi_isLContractive fam hfin S_E, ?_⟩
  rw [odotFunctor_map_surjective_iff]
  exact odotPi_surjective fam hfin S_E

end NormOfIEfAndPi

end CoproductFreeAndCriterion

end Papers.arxiv_2109_01786

end
