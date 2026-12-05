/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Negro, "Sample distribution theory
   using Coarea Formula", arXiv:2110.01441v1, https://arxiv.org/abs/2110.01441v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2110_01441.SampleDistribution

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Algebra of Absolutely Continuous Random Variables: Squares and Affine Maps (Section 6.1)

This module formalizes Examples 6.1 and 6.2 of Section 6.1 (`\label{Section apll}`, lines
699–757) of Luigi Negro, *"Sample distribution theory using Coarea Formula"* (`arXiv:2110.01441`),
applying the area and coarea pushforward theorems of Section 4 (`SampleDistribution.lean`) to
squares and affine transformations of absolutely continuous random vectors (Examples 6.3 and 6.4
continue in `SumProductRatio.lean` and `ProductRatioReciprocal.lean`):

1. **Example 6.1 (`\label{Square function}`)**:
   * Univariate square `Y = X ^ 2` (`sqRealDensity`, `sq_isAbsContRealRV`) via Corollary 4.3
     (`distribution_isAbsCont_of_eq_partition`).
   * Multivariate Euclidean norm squared `Y = ‖X‖ ^ 2` (`normSqDensity`, `normSq_isAbsContRealRV`)
     via Corollary 4.5 (`distribution_isAbsContRealRV_of_ge`).
2. **Example 6.2 (`\label{Affine transformations}`)**:
   * General rank `m` affine transformation `Y = A X + y₀` (`affineJacobian`,
     `affineImageDensity`, `affine_hasMeasureDensity_of_rank`) with respect to `μHE[m]` on
     `range (fun x ↦ A.toEuclideanLin x + y₀)`, together with the coset reformulation over
     `ker A + x_y` (`affine_fiber_eq_ker_add`).
   * Surjective specialization `m = n ≤ k` (`affine_isAbsCont_of_surjective`) with normalization
     `1 / √(det (A Aᵀ))`, and nonsingular specialization `k = n`
     (`affine_isAbsCont_of_invertible`) with density `f_X (A⁻¹ (y - y₀)) / |det A|`.

## Main declarations

* `Papers.arxiv_2110_01441.sqRealDensity`
* `Papers.arxiv_2110_01441.sq_isAbsContRealRV`
* `Papers.arxiv_2110_01441.normSqDensity`
* `Papers.arxiv_2110_01441.normSq_isAbsContRealRV`
* `Papers.arxiv_2110_01441.affineJacobian`
* `Papers.arxiv_2110_01441.affineImageDensity`
* `Papers.arxiv_2110_01441.affine_fiber_eq_ker_add`
* `Papers.arxiv_2110_01441.affine_hasMeasureDensity_of_rank`
* `Papers.arxiv_2110_01441.affine_isAbsCont_of_surjective`
* `Papers.arxiv_2110_01441.affine_isAbsCont_of_invertible`

## Source correspondence

* `SamplingDistrTheory.tex` (Section 6.1, lines 699–757:
  Example 6.1 `\label{Square function}` and Example 6.2 `\label{Affine transformations}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2110_01441

/-! ### 1. Example 6.1 (`\label{Square function}`): Univariate and Multivariate Squares -/

section SquareFunction

/-- Explicit density `f_Y(y) = (f_X(√y) + f_X(-√y)) / (2√y)` for `y > 0` (and `0` for `y ≤ 0`) of
the square `Y = X ^ 2` of a real-valued random variable `X` with density `f_X`
(`SamplingDistrTheory.tex`, Example 6.1 `\label{Square function}`). -/
def sqRealDensity (f_X : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then (f_X (Real.sqrt y) + f_X (-Real.sqrt y)) / (2 * Real.sqrt y) else 0

/-- Definitional unfolding of `sqRealDensity`. -/
theorem sqRealDensity_def (f_X : ℝ → ℝ) (y : ℝ) :
    sqRealDensity f_X y =
      if 0 < y then (f_X (Real.sqrt y) + f_X (-Real.sqrt y)) / (2 * Real.sqrt y) else 0 := by
  rfl

/-- `sqRealDensity` vanishes on `(-∞, 0]`. -/
theorem sqRealDensity_of_nonpos (f_X : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    sqRealDensity f_X y = 0 := by
  rw [sqRealDensity, ite_eq_right (not_lt.mpr hy)]

/-- **Example 6.1(i) (`\label{Square function}`, 1D square)**: if `X : Ω → ℝ` is an absolutely
continuous real random variable with density `f_X`, then `Y = X ^ 2` is an absolutely continuous
real random variable with density `sqRealDensity f_X`. -/
theorem sq_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f_X : ℝ → ℝ}
    (hX : IsAbsContRealRV X P f_X) :
    IsAbsContRealRV (fun ω ↦ (X ω) ^ 2) P (sqRealDensity f_X) := by
  let toF : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
      map_add' := fun a b ↦ by ext i; simp
      map_smul' := fun c a ↦ by ext i; simp }
  let invF : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap toF invF
        (by ext x i; simp [toF, invF, Subsingleton.elim (0 : Fin 1) i])
        (by ext; change (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)).ofLp 0 = 1; rfl)
      norm_map' := fun t ↦ by
        simp [toF, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }
  have he_apply (t : ℝ) : (e t).ofLp 0 = t := rfl
  have he_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : e.symm x = x.ofLp 0 := rfl
  let em : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := e.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving em volume volume := e.measurePreserving
  let X₁ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ e (X ω)
  let f_X₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ f_X (x.ofLp 0)
  have hX₁ : IsAbsContRandomVec X₁ P f_X₁ := by
    refine ⟨e.continuous.measurable.comp_aemeasurable hX.1,
      (hX.2.1.comp_quasiMeasurePreserving he_mp.symm.quasiMeasurePreserving),
      ?_, ?_⟩
    · filter_upwards [he_mp.symm.quasiMeasurePreserving.ae hX.2.2.1] with x hx
      exact hx
    · have hmap : P.map X₁ = (P.map X).map em :=
        (AEMeasurable.map_map_of_aemeasurable e.continuous.aemeasurable hX.1).symm
      rw [hmap, hX.2.2.2, em.map_withDensity, he_mp.map_eq]
      rfl
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ e ((x.ofLp 0) ^ 2)
  have hφ_c1 : ContDiff ℝ 1 φ := by
    have hcoord : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact e.toContinuousLinearEquiv.contDiff.comp (hcoord.pow 2)
  have hφ_lip : LocallyLipschitz φ := hφ_c1.locallyLipschitz
  have hfd_apply (x v : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ φ x v = e (2 * x.ofLp 0 * v.ofLp 0) := by
    have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0) ^ 2)
        ((2 * x.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x := by
      simpa [mul_comm] using hcoord.pow 2
    have htot :=
      (e.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt.comp x hsq
    change fderiv ℝ (⇑(e.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) ∘
      fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0) ^ 2) x v =
      e (2 * x.ofLp 0 * v.ofLp 0)
    rw [htot.fderiv]
    change (2 * x.ofLp 0) • e (v.ofLp 0) = e (2 * x.ofLp 0 * v.ofLp 0)
    rw [← e.map_smul, smul_eq_mul, mul_assoc]
  have hdet (x : EuclideanSpace ℝ (Fin 1)) :
      (fderiv ℝ φ x).det = 2 * x.ofLp 0 := by
    let b := EuclideanSpace.basisFun (Fin 1) ℝ
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ φ x).toLinearMap =
        Matrix.of fun (_ _ : Fin 1) ↦ 2 * x.ofLp 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [b, LinearMap.toMatrix_apply, hfd_apply, he_apply]
    rw [hmat, Matrix.det_fin_one]
    rfl
  have hrank : ∀ᵐ x ∂volume, 0 < mJacobian 1 φ x := by
    have hnull : volume {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 = 0} = 0 := by
      have hpre : {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 = 0} =
          em.symm ⁻¹' {(0 : ℝ)} := rfl
      rw [hpre, he_mp.symm.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
      simp
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    rw [mem_ofPred_eq, mJacobian_eq_abs_det, hdet] at hx
    by_contra hne
    exact hx (abs_pos.mpr (mul_ne_zero two_ne_zero hne))
  let E : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun i ↦
    Fin.cases {x | x.ofLp 0 < 0} (fun _ ↦ {x | 0 < x.ofLp 0}) i
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    dsimp only [onFun]
    rw [disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · dsimp only [E, Fin.cases_zero] at hxi
      change x.ofLp 0 < 0 at hxi
      change 0 < x.ofLp 0 at hxj
      exact not_lt_of_gt hxi hxj
    · dsimp only [E, Fin.cases_zero] at hxj
      change 0 < x.ofLp 0 at hxi
      change x.ofLp 0 < 0 at hxj
      exact not_lt_of_gt hxj hxi
    · exact hij rfl
  have hcov : ∀ᵐ x ∂volume, x ∈ ⋃ i, E i := by
    have hnull : volume {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 = 0} = 0 := by
      have hpre : {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 = 0} =
          em.symm ⁻¹' {(0 : ℝ)} := rfl
      rw [hpre, he_mp.symm.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
      simp
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    rw [mem_ofPred_eq, mem_iUnion] at hx
    rcases lt_trichotomy (x.ofLp 0) 0 with hlt | heq | hgt
    · exact absurd ⟨0, hlt⟩ hx
    · exact heq
    · exact absurd ⟨1, hgt⟩ hx
  have hinj : ∀ i, InjOn φ (E i) := by
    intro i x hx y hy hxy
    have hsq : (x.ofLp 0) ^ 2 = (y.ofLp 0) ^ 2 := e.injective hxy
    ext j
    fin_cases j
    simp only [Fin.zero_eta]
    fin_cases i
    · dsimp only [E, Fin.cases_zero] at hx hy
      change x.ofLp 0 < 0 at hx
      change y.ofLp 0 < 0 at hy
      nlinarith
    · change 0 < x.ofLp 0 at hx
      change 0 < y.ofLp 0 at hy
      nlinarith
  have hdist := distribution_isAbsCont_of_eq_partition hX₁ hφ_lip hrank hdisj hcov hinj
  have hE0 : E 0 = {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 < 0} := rfl
  have hE1 : E 1 = {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0} := rfl
  have hdens_eq (y : ℝ) :
      (∑' i : Fin 2, (φ '' E i).indicator
        (fun z ↦ f_X₁ (Function.invFunOn φ (E i) z) /
          |(fderiv ℝ φ (Function.invFunOn φ (E i) z)).det|) (e y)) =
        sqRealDensity f_X y := by
    rw [tsum_fintype, Fin.sum_univ_two, hE0, hE1]
    dsimp only [sqRealDensity]
    by_cases hy : 0 < y
    · rw [ite_eq_left hy]
      have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
      have hmem0 : e (-Real.sqrt y) ∈ {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 < 0} :=
        neg_lt_zero.mpr hsqrt_pos
      have hmem1 : e (Real.sqrt y) ∈ {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0} :=
        hsqrt_pos
      have hφ_neg : φ (e (-Real.sqrt y)) = e y := by
        dsimp only [φ]
        rw [he_apply, neg_sq, Real.sq_sqrt hy.le]
      have hφ_pos : φ (e (Real.sqrt y)) = e y := by
        dsimp only [φ]
        rw [he_apply, Real.sq_sqrt hy.le]
      have hy0 : e y ∈ φ '' {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 < 0} :=
        Exists.intro (e (-Real.sqrt y)) (And.intro hmem0 hφ_neg)
      have hy1 : e y ∈ φ '' {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0} :=
        Exists.intro (e (Real.sqrt y)) (And.intro hmem1 hφ_pos)
      have hinj0 : InjOn φ {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 < 0} := hinj 0
      have hinj1 : InjOn φ {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0} := hinj 1
      have hex0 : ∃ a ∈ {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 < 0}, φ a = e y :=
        ⟨e (-Real.sqrt y), hmem0, hφ_neg⟩
      have hex1 : ∃ a ∈ {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0}, φ a = e y :=
        ⟨e (Real.sqrt y), hmem1, hφ_pos⟩
      have hinv0 : Function.invFunOn φ {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 < 0} (e y) =
          e (-Real.sqrt y) :=
        hinj0 (Function.invFunOn_mem hex0) hmem0 ((Function.invFunOn_eq hex0).trans hφ_neg.symm)
      have hinv1 : Function.invFunOn φ {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0} (e y) =
          e (Real.sqrt y) :=
        hinj1 (Function.invFunOn_mem hex1) hmem1 ((Function.invFunOn_eq hex1).trans hφ_pos.symm)
      rw [indicator_of_mem hy0, indicator_of_mem hy1, hinv0, hinv1]
      simp only [f_X₁, hdet, he_apply, mul_neg, abs_neg,
        abs_of_pos (mul_pos two_pos hsqrt_pos)]
      ring
    · rw [ite_eq_right hy]
      have hny0 : e y ∉ φ '' {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 < 0} := by
        rintro ⟨x, hx, hxy⟩
        have h1 : (x.ofLp 0) ^ 2 = y := e.injective hxy
        have hpos : 0 < (x.ofLp 0) ^ 2 := sq_pos_of_neg hx
        linarith
      have hny1 : e y ∉ φ '' {x : EuclideanSpace ℝ (Fin 1) | 0 < x.ofLp 0} := by
        rintro ⟨x, hx, hxy⟩
        have h1 : (x.ofLp 0) ^ 2 = y := e.injective hxy
        have hpos : 0 < (x.ofLp 0) ^ 2 := sq_pos_of_pos hx
        linarith
      rw [indicator_of_notMem hny0, indicator_of_notMem hny1, add_zero]
  have hcomp : (fun ω ↦ (X ω) ^ 2) = em.symm ∘ (φ ∘ X₁) := by
    ext ω
    simp [φ, X₁, em, he_symm_apply, he_apply]
  rw [hcomp]
  have hmap_eq : P.map (em.symm ∘ (φ ∘ X₁)) = (P.map (φ ∘ X₁)).map em.symm :=
    (AEMeasurable.map_map_of_aemeasurable em.symm.measurable.aemeasurable hdist.1).symm
  refine ⟨em.symm.measurable.comp_aemeasurable hdist.1,
    (hdist.2.1.comp_quasiMeasurePreserving he_mp.quasiMeasurePreserving).congr
      (Filter.Eventually.of_forall hdens_eq), ?_, ?_⟩
  · filter_upwards [he_mp.quasiMeasurePreserving.ae hdist.2.2.1] with y hy
    rw [← hdens_eq y]
    exact hy
  · rw [hmap_eq, hdist.2.2.2, em.symm.map_withDensity, he_mp.symm.map_eq]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hem : em.symm.symm y = e y := rfl
    dsimp only
    rw [hem, hdens_eq y]

/-- Explicit density `f_Y(y) = (1 / (2√y)) ∫_{‖x‖ = √y} f_X(x) dμHE[k - 1](x)` for `y > 0`
(and `0` for `y ≤ 0`) of the squared Euclidean norm `Y = ‖X‖ ^ 2` of an absolutely continuous
random vector `X` with density `f_X` (`SamplingDistrTheory.tex`, Example 6.1
`\label{Square function}`). -/
def normSqDensity {k : ℕ} (f_X : EuclideanSpace ℝ (Fin k) → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then
    (1 / (2 * Real.sqrt y)) *
      ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt y), f_X x ∂μHE[k - 1]
  else 0

/-- Definitional unfolding of `normSqDensity`. -/
theorem normSqDensity_def {k : ℕ} (f_X : EuclideanSpace ℝ (Fin k) → ℝ) (y : ℝ) :
    normSqDensity f_X y =
      if 0 < y then
        (1 / (2 * Real.sqrt y)) *
          ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt y), f_X x ∂μHE[k - 1]
      else 0 := by
  rfl

/-- `normSqDensity` vanishes on `(-∞, 0]`. -/
theorem normSqDensity_of_nonpos {k : ℕ} (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    {y : ℝ} (hy : y ≤ 0) : normSqDensity f_X y = 0 := by
  rw [normSqDensity, ite_eq_right (not_lt.mpr hy)]

/-- **Example 6.1(ii) (`\label{Square function}`, `k`-dimensional norm squared)**: if
`X : Ω → EuclideanSpace ℝ (Fin k)` (`k ≥ 1`) is an absolutely continuous random vector with density
`f_X`, then `Y = ‖X‖ ^ 2` is an absolutely continuous real random variable with density
`normSqDensity f_X`. -/
theorem normSq_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X) :
    IsAbsContRealRV (fun ω ↦ ‖X ω‖ ^ 2) P (normSqDensity f_X) := by
  let φ : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_norm_sq ℝ
  have hφ_lip : LocallyLipschitz φ := hφ_c1.locallyLipschitz
  have hfd (x : EuclideanSpace ℝ (Fin k)) : fderiv ℝ φ x = (2 : ℝ) • innerSL ℝ x := by
    have hinner := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have heq : φ = fun z ↦ ⟪id z, id z⟫ := funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
    rw [heq, hinner.fderiv]
    ext v
    simp [two_smul, real_inner_comm]
  have hnorm_fd (x : EuclideanSpace ℝ (Fin k)) : ‖fderiv ℝ φ x‖ = 2 * ‖x‖ := by
    rw [hfd, norm_smul, Real.norm_of_nonneg (by norm_num), innerSL_apply_norm]
  have hrank : ∀ᵐ x ∂volume, 0 < ‖fderiv ℝ φ x‖ := by
    have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
      omega
    have hnull : volume ({(0 : EuclideanSpace ℝ (Fin k))} : Set _) = 0 :=
      measure_singleton 0
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    rw [mem_ofPred_eq, hnorm_fd] at hx
    rw [mem_singleton_iff]
    by_contra hne
    exact hx (mul_pos two_pos (norm_pos_iff.mpr hne))
  have hdist := distribution_isAbsContRealRV_of_ge hk hX hφ_lip hrank
  have hdens_eq (y : ℝ) : realImageDensityOfGe φ f_X y = normSqDensity f_X y := by
    rw [realImageDensityOfGe_def]
    dsimp only [normSqDensity]
    by_cases hy : 0 < y
    · have hy_mem : y ∈ range φ := by
        refine ⟨WithLp.toLp 2 (fun _ : Fin k ↦ Real.sqrt (y / k)), ?_⟩
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsq : Real.sqrt (y / k) ^ 2 = y / k := Real.sq_sqrt (by positivity)
        dsimp only [φ]
        rw [EuclideanSpace.norm_eq]
        simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hsq, mul_div_cancel₀ _ hk0, Real.sq_sqrt hy.le]
      rw [ite_eq_left hy_mem, ite_eq_left hy]
      have hfib : φ ⁻¹' {y} = Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt y) := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Metric.mem_sphere, dist_zero_right, φ]
        constructor
        · intro h
          rw [← h, Real.sqrt_sq (norm_nonneg x)]
        · intro h
          rw [h, Real.sq_sqrt hy.le]
      rw [hfib]
      have hconst : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt y),
          f_X x / ‖fderiv ℝ φ x‖ = (1 / (2 * Real.sqrt y)) * f_X x := by
        intro x hx
        rw [Metric.mem_sphere, dist_zero_right] at hx
        rw [hnorm_fd, hx]
        ring
      rw [setIntegral_congr_fun Metric.isClosed_sphere.measurableSet
        (fun x hx ↦ hconst x hx), integral_const_mul]
    · rw [ite_eq_right hy]
      by_cases hy0 : y = 0
      · subst hy0
        have hy_mem : (0 : ℝ) ∈ range φ := ⟨0, by simp [φ]⟩
        rw [ite_eq_left hy_mem]
        have hfib0 : φ ⁻¹' {(0 : ℝ)} = {(0 : EuclideanSpace ℝ (Fin k))} := by
          ext x
          simp [φ]
        rw [hfib0]
        by_cases hk1 : k = 1
        · subst hk1
          simp only [Nat.sub_self, euclideanHausdorffMeasure_zero_eq_count]
          rw [integral_singleton]
          simp [hnorm_fd]
        · have hkpos : 0 < ((k - 1 : ℕ) : ℝ) := by
            have : 1 < k := lt_of_le_of_ne hk (Ne.symm hk1)
            exact Nat.cast_pos.mpr (by omega)
          rw [setIntegral_measure_zero _ (by
            have hconst0 : LipschitzWith 0
                (fun _ : EuclideanSpace ℝ (Fin k) ↦ (0 : EuclideanSpace ℝ (Fin k))) :=
              LipschitzWith.const 0
            have hle := hconst0.hausdorffMeasure_image_le hkpos.le
              ({(0 : EuclideanSpace ℝ (Fin k))} : Set _)
            have himg0 :
                ((fun _ : EuclideanSpace ℝ (Fin k) ↦ (0 : EuclideanSpace ℝ (Fin k))) ''
                  {(0 : EuclideanSpace ℝ (Fin k))}) = {(0 : EuclideanSpace ℝ (Fin k))} := by
              ext x; simp
            rw [himg0, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hkpos, zero_mul] at hle
            rw [Measure.euclideanHausdorffMeasure_def (X := EuclideanSpace ℝ (Fin k)) (k - 1)]
            simp [nonpos_iff_eq_zero.mp hle])]
      · have hy_neg : y < 0 := lt_of_le_of_ne (not_lt.mp hy) hy0
        have hy_nmem : y ∉ range φ := by
          rintro ⟨x, hx⟩
          have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
          linarith
        rw [ite_eq_right hy_nmem]
  have hcomp : (fun ω ↦ ‖X ω‖ ^ 2) = φ ∘ X := rfl
  rw [hcomp]
  refine ⟨hdist.1, hdist.2.1.congr (Filter.Eventually.of_forall hdens_eq), ?_, ?_⟩
  · filter_upwards [hdist.2.2.1] with y hy
    rwa [← hdens_eq y]
  · rw [hdist.2.2.2]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hdens_eq y]

end SquareFunction

/-! ### 2. Example 6.2 (`\label{Affine transformations}`): Affine Images of Random Vectors -/

section AffineTransformations

/-- The `m`-dimensional Jacobian constant `A_m := J_m(A)` of a matrix `A : Matrix (Fin n) (Fin k) ℝ`
(`SamplingDistrTheory.tex`, Example 6.2 `\label{Affine transformations}`). -/
def affineJacobian {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (m : ℕ) : ℝ :=
  mJacobianLinear A.toEuclideanLin m

/-- Definitional unfolding of `affineJacobian`. -/
theorem affineJacobian_def {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (m : ℕ) :
    affineJacobian A m = mJacobianLinear A.toEuclideanLin m := by
  rfl

/-- At every point `x`, the `m`-dimensional Jacobian of the affine map `x ↦ A x + y₀` equals
`affineJacobian A m`. -/
theorem mJacobian_affine {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (m : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    mJacobian m (fun z ↦ A.toEuclideanLin z + y₀) x = affineJacobian A m := by
  have hfd : fderiv ℝ (fun z ↦ A.toEuclideanLin z + y₀) x =
      A.toEuclideanLin.toContinuousLinearMap :=
    ((A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := x)).add_const y₀).fderiv
  rw [mJacobian_def, hfd, affineJacobian_def]
  rfl

private lemma toEuclideanLin_apply_ofLp {k n : ℕ}
    (A : Matrix (Fin n) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (A.toEuclideanLin x).ofLp i = ∑ j, A i j * x.ofLp j :=
  rfl

private lemma toEuclideanLin_adjoint_eq_transpose {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    toEuclideanLin_apply_ofLp, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma toEuclideanLin_mul {k m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x i
  simp only [LinearMap.comp_apply, toEuclideanLin_apply_ofLp, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma toEuclideanLin_one {k : ℕ} :
    (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin = LinearMap.id := by
  ext x i
  simp only [toEuclideanLin_apply_ofLp, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, LinearMap.id_apply]

private lemma toMatrix_toEuclideanLin {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toEuclideanLin = A := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, toEuclideanLin_apply_ofLp]
  change ∑ l, A i l * Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) l = A i j
  simp [Pi.single_apply]

private lemma finrank_range_toEuclideanLin {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    finrank ℝ (LinearMap.range A.toEuclideanLin) = Matrix.rank A := by
  let eK : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] (Fin k → ℝ) := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
  let eN : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hcomp : A.mulVecLin ∘ₗ eK.toLinearMap = eN.toLinearMap ∘ₗ A.toEuclideanLin := by
    ext x i
    rfl
  have hrange : LinearMap.range (A.mulVecLin ∘ₗ eK.toLinearMap) =
      Submodule.map eN.toLinearMap (LinearMap.range A.toEuclideanLin) := by
    rw [hcomp, LinearMap.range_comp]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eK)] at hrange
  rw [Matrix.rank, hrange, LinearEquiv.finrank_map_eq]

/-- When `m = n ≤ k`, `affineJacobian A n = √(det (A * Aᵀ))`
(`SamplingDistrTheory.tex`, line 752). -/
theorem affineJacobian_fin_target {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    affineJacobian A n = Real.sqrt (A * Aᵀ).det := by
  rw [affineJacobian_def, mJacobianLinear_adjoint_eq_sqrt_det_gram]
  congr 1
  have hcomp : A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint = (A * Aᵀ).toEuclideanLin := by
    rw [toEuclideanLin_adjoint_eq_transpose, toEuclideanLin_mul]
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let vGram : Fin n → EuclideanSpace ℝ (Fin k) :=
    fun i ↦ A.toEuclideanLin.adjoint ((EuclideanSpace.basisFun (Fin n) ℝ) i)
  have hgram : Matrix.gram ℝ vGram =
      LinearMap.toMatrix b b (A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint) := by
    ext i j
    rw [Matrix.gram_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    dsimp only [vGram]
    rw [EuclideanSpace.basisFun_apply, ← LinearMap.adjoint_inner_right,
      EuclideanSpace.inner_single_left]
    simp
  rw [hgram, hcomp, toMatrix_toEuclideanLin]

/-- Explicit `μHE[m]`-density `f_Y(y) = (1 / A_m) ∫_{Ax + y₀ = y} f_X(x) dμHE[k - m](x)` for
`y ∈ range (fun x ↦ A x + y₀)` and `0` otherwise (`SamplingDistrTheory.tex`, Example 6.2). -/
def affineImageDensity {k n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin k) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if y ∈ range (fun x ↦ A.toEuclideanLin x + y₀) then
    (1 / affineJacobian A m) *
      ∫ x in {x : EuclideanSpace ℝ (Fin k) | A.toEuclideanLin x + y₀ = y}, f_X x ∂μHE[k - m]
  else 0

/-- Definitional unfolding of `affineImageDensity`. -/
theorem affineImageDensity_def {k n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin k) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (f_X : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    affineImageDensity m A y₀ f_X y = by
      classical
      exact if y ∈ range (fun x ↦ A.toEuclideanLin x + y₀) then
        (1 / affineJacobian A m) *
          ∫ x in {x : EuclideanSpace ℝ (Fin k) | A.toEuclideanLin x + y₀ = y}, f_X x ∂μHE[k - m]
      else 0 := by
  rfl

/-- Coset reformulation of the affine fiber: if `A x_y + y₀ = y`, then
`{x | A x + y₀ = y} = (fun z ↦ z + x_y) '' (LinearMap.ker A.toEuclideanLin : Set _)`
(`SamplingDistrTheory.tex`, line 746). -/
theorem affine_fiber_eq_ker_add {k n : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    {x_y : EuclideanSpace ℝ (Fin k)} (hxy : A.toEuclideanLin x_y + y₀ = y) :
    {x : EuclideanSpace ℝ (Fin k) | A.toEuclideanLin x + y₀ = y} =
      (fun z ↦ z + x_y) '' (LinearMap.ker A.toEuclideanLin : Set (EuclideanSpace ℝ (Fin k))) := by
  ext x
  simp only [mem_ofPred_eq, mem_image, SetLike.mem_coe, LinearMap.mem_ker]
  constructor
  · intro hx
    refine ⟨x - x_y, ?_, sub_add_cancel x x_y⟩
    rw [map_sub]
    have hdiff : A.toEuclideanLin x = A.toEuclideanLin x_y := add_right_cancel (hx.trans hxy.symm)
    rw [hdiff, sub_self]
  · rintro ⟨z, hz, rfl⟩
    rw [map_add, hz, zero_add, hxy]

/-- **Example 6.2(i) (`\label{Affine transformations}`, general rank `m`)**: if `A` has rank `m ≥ 1`
and `X` is an absolutely continuous random vector with density `f_X`, then `Y = A X + y₀` has
density `affineImageDensity m A y₀ f_X` with respect to `μHE[m]`. -/
theorem affine_hasMeasureDensity_of_rank {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n m : ℕ}
    {A : Matrix (Fin n) (Fin k) ℝ} (hrankA : Matrix.rank A = m)
    (y₀ : EuclideanSpace ℝ (Fin n))
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X) :
    HasMeasureDensity (P.map (fun ω ↦ A.toEuclideanLin (X ω) + y₀)) μHE[m]
      (affineImageDensity m A y₀ f_X) := by
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range A.toEuclideanLin
  have hfinR : finrank ℝ R = m := (finrank_range_toEuclideanLin A).trans hrankA
  have hmk : m ≤ k := by
    rw [← hfinR]
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_le A.toEuclideanLin
  have hmn : m ≤ n := by
    rw [← hfinR]
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le R
  let eR : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] R :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfinR.symm)).trans
      (stdOrthonormalBasis ℝ R).repr.symm
  let ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    R.subtypeₗᵢ.comp eR.toLinearIsometry
  have hι_range : LinearMap.range ι.toLinearMap = R := by
    ext y
    simp only [ι, LinearMap.mem_range]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (eR u).2, fun hy ↦ ⟨eR.symm ⟨y, hy⟩, by dsimp [ι]; simp⟩⟩
  let B : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ι.toLinearMap.adjoint ∘ₗ A.toEuclideanLin
  have hιB : ∀ x, ι (B x) = A.toEuclideanLin x := by
    intro x
    have hxR : A.toEuclideanLin x ∈ LinearMap.range ι.toLinearMap := hι_range.symm ▸ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := hxR
    have hBu : B x = u := by
      apply ext_inner_right ℝ
      intro v
      dsimp [B]
      rw [LinearMap.adjoint_inner_left, ← hu]
      exact ι.inner_map_map u v
    rw [hBu]
    exact hu
  have hJB_eq : mJacobianLinear B m = affineJacobian A m := by
    rw [affineJacobian_def, mJacobianLinear_def, mJacobianLinear_def]
    have hnorm_eq : ∀ x, ‖B x‖ = ‖A.toEuclideanLin x‖ := fun x ↦ by
      rw [← hιB x, ι.norm_map]
    rw [LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq]
  have hJB_pos : 0 < mJacobianLinear B m := by
    rw [hJB_eq, affineJacobian_def, mJacobianLinear_pos_iff, finrank_range_toEuclideanLin]
    exact hrankA.ge
  let ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ ι u + y₀
  have hψ_lip : LocallyLipschitz ψ :=
    (ι.toContinuousLinearMap.contDiff.add contDiff_const).locallyLipschitz
  have hψ_inj : Injective ψ := fun u₁ u₂ h ↦ ι.injective (add_right_cancel h)
  have hJψ (u : EuclideanSpace ℝ (Fin m)) : mJacobian m ψ u = 1 := by
    have hfd : fderiv ℝ ψ u = ι.toContinuousLinearMap :=
      ((ι.toContinuousLinearMap.hasFDerivAt (x := u)).add_const y₀).fderiv
    rw [mJacobian_def, hfd, mJacobianLinear_def]
    have hnorm_eq : ∀ v, ‖ι.toLinearMap v‖ =
        ‖(LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) v‖ :=
      fun v ↦ ι.norm_map v
    have hid : mJacobianLinear
        (LinearMap.id : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
        (finrank ℝ (EuclideanSpace ℝ (Fin m))) = 1 := by
      rw [mJacobianLinear_eq_normDet, LinearMap.normDet_eq_abs_det, LinearMap.det_id, abs_one]
    have hprod_id :
        (∏ i ∈ Finset.range m,
          (LinearMap.id :
            EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).singularValues i) = 1 := by
      simpa [mJacobianLinear_def, finrank_euclideanSpace_fin] using hid
    change ∏ i ∈ Finset.range m, ι.toLinearMap.singularValues i = 1
    rw [LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq, hprod_id]
  have hB_lip : LocallyLipschitz (fun x ↦ B x) := B.toContinuousLinearMap.contDiff.locallyLipschitz
  have hJB_x (x : EuclideanSpace ℝ (Fin k)) : mJacobian m (fun z ↦ B z) x = affineJacobian A m := by
    have hfd : fderiv ℝ (fun z ↦ B z) x = B.toContinuousLinearMap :=
      B.toContinuousLinearMap.hasFDerivAt.fderiv
    rw [mJacobian_def, hfd, LinearMap.coe_toContinuousLinearMap, hJB_eq]
  have hdistB := distribution_isAbsCont_of_ge hmk hX hB_lip
    (Filter.Eventually.of_forall fun x ↦ by rw [hJB_x, ← hJB_eq]; exact hJB_pos)
  let g_Y : EuclideanSpace ℝ (Fin m) → ℝ := imageDensityOfGe (fun z ↦ B z) f_X
  have hB_surj : Surjective B := by
    intro u
    have huR : ι u ∈ LinearMap.range A.toEuclideanLin := by
      change ι u ∈ R
      rw [← hι_range]
      exact LinearMap.mem_range_self ι.toLinearMap u
    obtain ⟨x, hx⟩ := huR
    refine ⟨x, ι.injective ?_⟩
    rw [hιB, hx]
  have hrange_eq : range (fun x ↦ A.toEuclideanLin x + y₀) = range ψ := by
    ext y
    simp only [mem_range, ψ]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨B x, by rw [hιB, hx]⟩,
      fun ⟨u, hu⟩ ↦ let ⟨x, hx⟩ := hB_surj u; ⟨x, by rw [← hιB, hx, hu]⟩⟩
  have hdens_comp (u : EuclideanSpace ℝ (Fin m)) :
      affineImageDensity m A y₀ f_X (ψ u) = g_Y u := by
    dsimp only [affineImageDensity, g_Y]
    rw [imageDensityOfGe_def, ite_eq_left (hrange_eq.symm ▸ mem_range_self u),
      ite_eq_left (mem_range.mpr (hB_surj u))]
    have hfib : {x : EuclideanSpace ℝ (Fin k) | A.toEuclideanLin x + y₀ = ψ u} =
        (fun z ↦ B z) ⁻¹' {u} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ψ]
      exact ⟨fun h ↦ ι.injective (by rw [hιB]; exact add_right_cancel h),
        fun h ↦ by rw [← hιB, h]⟩
    rw [hfib]
    have hdiv : (∫ x in (fun z ↦ B z) ⁻¹' {u}, f_X x / mJacobian m (fun z ↦ B z) x ∂μHE[k - m]) =
        (1 / affineJacobian A m) * ∫ x in (fun z ↦ B z) ⁻¹' {u}, f_X x ∂μHE[k - m] := by
      simp_rw [hJB_x]
      rw [integral_div, div_eq_inv_mul, one_div]
    exact hdiv.symm
  have hψ_isom : Isometry ψ := (isometry_add_right y₀).comp ι.isometry
  have hψ_emb : MeasurableEmbedding ψ := hψ_isom.isClosedEmbedding.measurableEmbedding
  have hmap_ψ : μHE[m].map ψ = μHE[m].restrict (range ψ) := by
    ext E hE
    rw [Measure.map_apply hψ_lip.continuous.measurable hE, Measure.restrict_apply hE,
      ← image_preimage_eq_inter_range,
      parametrizedManifold_measure_eq_lintegral hψ_lip
        (hE.preimage hψ_lip.continuous.measurable) (hψ_inj.injOn)]
    simp_rw [hJψ, ENNReal.ofReal_one]
    rw [setLIntegral_const, one_mul, euclideanHausdorffMeasure_fin_eq_volume]
  let g_m : EuclideanSpace ℝ (Fin m) → ℝ := hdistB.2.1.mk g_Y
  have hg_m_meas : Measurable g_m := hdistB.2.1.measurable_mk
  have hg_m_ae : g_Y =ᵐ[volume] g_m := hdistB.2.1.ae_eq_mk
  let extFn : EuclideanSpace ℝ (Fin n) → ℝ := Function.extend ψ g_m (fun _ ↦ 0)
  have hext_meas : Measurable extFn := by
    have h1 := hψ_emb.measurable_extend hg_m_meas measurable_zero
    convert h1 using 1
  have himg_null {S : Set (EuclideanSpace ℝ (Fin m))} (hS : volume S = 0) :
      μHE[m] (ψ '' S) = 0 := by
    obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hS
    refine measure_mono_null (image_mono hST) ?_
    have hpre : ψ ⁻¹' (ψ '' T) = T := hψ_inj.preimage_image T
    have himg_m : MeasurableSet (ψ '' T) := hψ_emb.measurableSet_image.mpr hTm
    have hmap_T := congrArg (· (ψ '' T)) hmap_ψ
    rw [Measure.map_apply hψ_lip.continuous.measurable himg_m, hpre,
      Measure.restrict_apply himg_m, inter_eq_left.mpr (image_subset_range ψ T)] at hmap_T
    rw [← hmap_T, euclideanHausdorffMeasure_fin_eq_volume, hT0]
  have hae_ext : affineImageDensity m A y₀ f_X =ᵐ[μHE[m]] extFn := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (himg_null (ae_iff.mp hg_m_ae))
    by_cases hyr : y ∈ range ψ
    · obtain ⟨u, rfl⟩ := hyr
      refine ⟨u, fun hgu ↦ hy ?_, rfl⟩
      dsimp only [extFn]
      rw [hdens_comp u, hgu, hψ_inj.extend_apply]
    · exfalso
      apply hy
      have hyr' : y ∉ range (fun x ↦ A.toEuclideanLin x + y₀) := by rwa [hrange_eq]
      dsimp only [affineImageDensity, extFn]
      rw [ite_eq_right hyr', Function.extend_apply' _ _ _ hyr]
  have hnn_dens : 0 ≤ᵐ[μHE[m]] affineImageDensity m A y₀ f_X := by
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (himg_null (ae_iff.mp hdistB.2.2.1))
    by_cases hyr : y ∈ range ψ
    · obtain ⟨u, rfl⟩ := hyr
      refine ⟨u, fun hgu ↦ hy ?_, rfl⟩
      rw [hdens_comp u]
      exact hgu
    · exfalso
      apply hy
      have hyr' : y ∉ range (fun x ↦ A.toEuclideanLin x + y₀) := by rwa [hrange_eq]
      simp [affineImageDensity, ite_eq_right hyr']
  refine ⟨hext_meas.aemeasurable.congr hae_ext.symm, hnn_dens, ?_⟩
  ext E hE
  have hmap_comp : P.map (fun ω ↦ A.toEuclideanLin (X ω) + y₀) =
      (P.map ((fun x ↦ B x) ∘ X)).map ψ := by
    have hcomp : (fun ω ↦ A.toEuclideanLin (X ω) + y₀) = ψ ∘ ((fun x ↦ B x) ∘ X) := by
      ext ω
      simp [ψ, hιB]
    rw [hcomp, AEMeasurable.map_map_of_aemeasurable hψ_lip.continuous.aemeasurable hdistB.1]
  rw [hmap_comp, Measure.map_apply hψ_lip.continuous.measurable hE, hdistB.2.2.2,
    withDensity_apply _ (hE.preimage hψ_lip.continuous.measurable),
    withDensity_apply _ hE]
  have hset_eq : E ∩ range ψ = ψ '' (ψ ⁻¹' E) := image_preimage_eq_inter_range.symm
  have hnull_out :
      (∫⁻ y in E \ range ψ, ENNReal.ofReal (affineImageDensity m A y₀ f_X y) ∂μHE[m]) = 0 := by
    refine setLIntegral_eq_zero (hE.diff hψ_emb.measurableSet_range) fun y hy ↦ ?_
    have hyr' : y ∉ range (fun x ↦ A.toEuclideanLin x + y₀) := by
      rw [hrange_eq]
      exact hy.2
    dsimp only [affineImageDensity]
    rw [ite_eq_right hyr', ENNReal.ofReal_zero]
    rfl
  have hext_part_E :
      (∫⁻ y in E, ENNReal.ofReal (extFn y) ∂μHE[m]) =
        ∫⁻ y in ψ '' (ψ ⁻¹' E), ENNReal.ofReal (extFn y) ∂μHE[m] := by
    have hunion : E = (E ∩ range ψ) ∪ (E \ range ψ) := (inter_union_sdiff E (range ψ)).symm
    conv_lhs => rw [hunion]
    have hnull_out : (∫⁻ y in E \ range ψ, ENNReal.ofReal (extFn y) ∂μHE[m]) = 0 :=
      setLIntegral_eq_zero (hE.diff hψ_emb.measurableSet_range) fun y hy ↦ by
        simp [extFn, Function.extend_apply' _ _ _ hy.2]
    rw [lintegral_union (hE.diff hψ_emb.measurableSet_range) disjoint_inf_sdiff,
      hnull_out, add_zero, hset_eq]
  have hmeas_ofReal_ext : Measurable (fun y ↦ ENNReal.ofReal (extFn y)) :=
    ENNReal.measurable_ofReal.comp hext_meas
  rw [lintegral_congr_ae (ae_restrict_of_ae (hae_ext.mono fun y hy ↦ by rw [hy])), hext_part_E,
    parametrizedManifold_lintegral_image hψ_lip
      (hE.preimage hψ_lip.continuous.measurable) (hψ_inj.injOn) hmeas_ofReal_ext]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hg_m_ae] with u hu
  dsimp only [g_Y] at hu
  simp [hJψ, extFn, hψ_inj.extend_apply, hu]

/-- **Example 6.2(ii) (`\label{Affine transformations}`, surjective case `m = n ≤ k`)**: when `A`
has full row rank `n ≤ k` (`1 ≤ n`), `Y = A X + y₀` is an absolutely continuous random vector with
Lebesgue density `y ↦ (1 / √(det (A Aᵀ))) ∫_{Ax + y₀ = y} f_X(x) dμHE[k - n](x)`. -/
theorem affine_isAbsCont_of_surjective {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k n : ℕ} (hnk : n ≤ k)
    {A : Matrix (Fin n) (Fin k) ℝ} (hrankA : Matrix.rank A = n)
    (y₀ : EuclideanSpace ℝ (Fin n))
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X) :
    IsAbsContRandomVec (fun ω ↦ A.toEuclideanLin (X ω) + y₀) P fun y ↦
      (1 / Real.sqrt (A * Aᵀ).det) *
        ∫ x in {x : EuclideanSpace ℝ (Fin k) | A.toEuclideanLin x + y₀ = y}, f_X x ∂μHE[k - n] := by
  let φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ A.toEuclideanLin x + y₀
  have hlip : LocallyLipschitz φ :=
    (A.toEuclideanLin.toContinuousLinearMap.contDiff.add contDiff_const).locallyLipschitz
  have hrank : ∀ᵐ x ∂volume, 0 < mJacobian n φ x := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [mJacobian_affine, affineJacobian_def, mJacobianLinear_pos_iff, finrank_range_toEuclideanLin]
    exact hrankA.ge
  have hdist := distribution_isAbsCont_of_ge hnk hX hlip hrank
  have hsurj : Surjective φ := by
    have hlin_surj : Surjective A.toEuclideanLin := by
      rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq, finrank_euclideanSpace_fin,
        finrank_range_toEuclideanLin]
      exact hrankA
    intro y
    obtain ⟨x, hx⟩ := hlin_surj (y - y₀)
    exact ⟨x, by dsimp [φ]; rw [hx, sub_add_cancel]⟩
  have hdens_eq (y : EuclideanSpace ℝ (Fin n)) :
      imageDensityOfGe φ f_X y =
        (1 / Real.sqrt (A * Aᵀ).det) *
          ∫ x in {x : EuclideanSpace ℝ (Fin k) | A.toEuclideanLin x + y₀ = y},
            f_X x ∂μHE[k - n] := by
    rw [imageDensityOfGe_def, ite_eq_left (mem_range.mpr (hsurj y))]
    have hfib : φ ⁻¹' {y} =
        {x : EuclideanSpace ℝ (Fin k) | A.toEuclideanLin x + y₀ = y} := rfl
    rw [hfib]
    simp_rw [φ, mJacobian_affine A y₀ n, affineJacobian_fin_target]
    rw [integral_div, div_eq_inv_mul, one_div]
  have hcomp : (fun ω ↦ A.toEuclideanLin (X ω) + y₀) = φ ∘ X := rfl
  rw [hcomp]
  refine ⟨hdist.1, hdist.2.1.congr (Filter.Eventually.of_forall hdens_eq), ?_, ?_⟩
  · filter_upwards [hdist.2.2.1] with y hy
    rwa [← hdens_eq y]
  · rw [hdist.2.2.2]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hdens_eq y]

/-- **Example 6.2(iii) (`\label{Affine transformations}`, invertible square case `k = n`)**: when
`A : Matrix (Fin k) (Fin k) ℝ` has `A.det ≠ 0`, `Y = A X + y₀` is an absolutely continuous random
vector with Lebesgue density `y ↦ f_X (A⁻¹ (y - y₀)) / |A.det|`. -/
theorem affine_isAbsCont_of_invertible {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hdet : A.det ≠ 0)
    (y₀ : EuclideanSpace ℝ (Fin k))
    {X : Ω → EuclideanSpace ℝ (Fin k)} {f_X : EuclideanSpace ℝ (Fin k) → ℝ}
    (hX : IsAbsContRandomVec X P f_X) :
    IsAbsContRandomVec (fun ω ↦ A.toEuclideanLin (X ω) + y₀) P fun y ↦
      f_X (A⁻¹.toEuclideanLin (y - y₀)) / |A.det| := by
  let φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ A.toEuclideanLin x + y₀
  have hlip : LocallyLipschitz φ :=
    (A.toEuclideanLin.toContinuousLinearMap.contDiff.add contDiff_const).locallyLipschitz
  have hfd (x : EuclideanSpace ℝ (Fin k)) :
      fderiv ℝ φ x = A.toEuclideanLin.toContinuousLinearMap :=
    ((A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := x)).add_const y₀).fderiv
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have hdet_fd (x : EuclideanSpace ℝ (Fin k)) : (fderiv ℝ φ x).det = A.det := by
    have h1 : (fderiv ℝ φ x).det = LinearMap.det (fderiv ℝ φ x).toLinearMap := rfl
    rw [h1, hfd, LinearMap.coe_toContinuousLinearMap, ← LinearMap.det_toMatrix b,
      toMatrix_toEuclideanLin]
  have hrank : ∀ᵐ x ∂volume, 0 < mJacobian k φ x := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [mJacobian_eq_abs_det, hdet_fd]
    exact abs_pos.mpr hdet
  have hdist := distribution_isAbsCont_of_eq hX hlip hrank
  have hinv_A : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hbij : Bijective φ := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · have hlin : A.toEuclideanLin x₁ = A.toEuclideanLin x₂ := add_right_cancel h
      calc x₁ = (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin x₁ := by
            rw [toEuclideanLin_one, LinearMap.id_apply]
        _ = (A⁻¹ * A).toEuclideanLin x₁ := by rw [Matrix.nonsing_inv_mul A hinv_A]
        _ = A⁻¹.toEuclideanLin (A.toEuclideanLin x₁) := by rw [toEuclideanLin_mul]; rfl
        _ = A⁻¹.toEuclideanLin (A.toEuclideanLin x₂) := by rw [hlin]
        _ = (A⁻¹ * A).toEuclideanLin x₂ := by rw [toEuclideanLin_mul]; rfl
        _ = x₂ := by rw [Matrix.nonsing_inv_mul A hinv_A, toEuclideanLin_one, LinearMap.id_apply]
    · refine ⟨A⁻¹.toEuclideanLin (y - y₀), ?_⟩
      dsimp only [φ]
      have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin (y - y₀)) = y - y₀ := by
        change (A.toEuclideanLin ∘ₗ A⁻¹.toEuclideanLin) (y - y₀) = y - y₀
        rw [← toEuclideanLin_mul, Matrix.mul_nonsing_inv A hinv_A,
          toEuclideanLin_one, LinearMap.id_apply]
      rw [hmul, sub_add_cancel]
  let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun y ↦ A⁻¹.toEuclideanLin (y - y₀)
  have hψ_cont : Continuous ψ :=
    A⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const)
  have hφ_glip : LipschitzWith ‖A.toEuclideanLin.toContinuousLinearMap‖₊ φ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    dsimp only [φ]
    rw [dist_eq_norm (A.toEuclideanLin x₁ + y₀), dist_eq_norm x₁]
    have hsub : (A.toEuclideanLin x₁ + y₀) - (A.toEuclideanLin x₂ + y₀) =
        A.toEuclideanLin (x₁ - x₂) := by
      rw [map_sub]
      abel
    rw [hsub]
    exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm (x₁ - x₂)
  have hψ_qmp : QuasiMeasurePreserving ψ volume volume := by
    refine ⟨hψ_cont.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    have hpre : ψ ⁻¹' s = φ '' s := by
      ext x
      simp only [mem_preimage, mem_image, ψ, φ]
      constructor
      · intro h
        refine ⟨ψ x, h, ?_⟩
        dsimp only [ψ]
        have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin (x - y₀)) = x - y₀ := by
          change (A.toEuclideanLin ∘ₗ A⁻¹.toEuclideanLin) (x - y₀) = x - y₀
          rw [← toEuclideanLin_mul, Matrix.mul_nonsing_inv A hinv_A,
            toEuclideanLin_one, LinearMap.id_apply]
        rw [hmul, sub_add_cancel]
      · rintro ⟨y, hy, rfl⟩
        have hmul : A⁻¹.toEuclideanLin (A.toEuclideanLin y + y₀ - y₀) = y := by
          rw [add_sub_cancel_right]
          change (A⁻¹.toEuclideanLin ∘ₗ A.toEuclideanLin) y = y
          rw [← toEuclideanLin_mul, Matrix.nonsing_inv_mul A hinv_A,
            toEuclideanLin_one, LinearMap.id_apply]
        rwa [hmul]
    rw [Measure.map_apply hψ_cont.measurable hs, hpre]
    have hle := hφ_glip.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ k) s
    rw [← euclideanHausdorffMeasure_fin_eq_volume k,
      Measure.euclideanHausdorffMeasure_def (X := EuclideanSpace ℝ (Fin k)) k] at hs0 ⊢
    change volume.addHaarScalarFactor μH[↑k] * μH[↑k] s = 0 at hs0
    change volume.addHaarScalarFactor μH[↑k] * μH[↑k] (φ '' s) = 0
    rw [mul_eq_zero] at hs0 ⊢
    exact hs0.imp_right fun h ↦ nonpos_iff_eq_zero.mp (hle.trans (by simp [h]))
  have hae_dens_eq : ∀ᵐ y ∂volume,
      imageDensityOfLe φ f_X y = f_X (A⁻¹.toEuclideanLin (y - y₀)) / |A.det| := by
    filter_upwards [hψ_qmp.ae hX.2.2.1] with y hy_nn
    rw [imageDensityOfLe_def, ite_eq_left (mem_range.mpr (hbij.2 y))]
    have hx₀ : φ (A⁻¹.toEuclideanLin (y - y₀)) = y := by
      dsimp only [φ]
      have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin (y - y₀)) = y - y₀ := by
        change (A.toEuclideanLin ∘ₗ A⁻¹.toEuclideanLin) (y - y₀) = y - y₀
        rw [← toEuclideanLin_mul, Matrix.mul_nonsing_inv A hinv_A,
          toEuclideanLin_one, LinearMap.id_apply]
      rw [hmul, sub_add_cancel]
    have hfib : φ ⁻¹' {y} = {A⁻¹.toEuclideanLin (y - y₀)} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ hbij.1 (h.trans hx₀.symm), fun h ↦ h.symm ▸ hx₀⟩
    rw [hfib, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    change (ENNReal.ofReal
      (f_X (A⁻¹.toEuclideanLin (y - y₀)) / mJacobian k φ (A⁻¹.toEuclideanLin (y - y₀)))).toReal =
      f_X (A⁻¹.toEuclideanLin (y - y₀)) / |A.det|
    rw [mJacobian_eq_abs_det, hdet_fd, ENNReal.toReal_ofReal]
    exact div_nonneg hy_nn (abs_nonneg _)
  have hcomp : (fun ω ↦ A.toEuclideanLin (X ω) + y₀) = φ ∘ X := rfl
  rw [hcomp]
  refine ⟨hdist.1, hdist.2.1.congr hae_dens_eq, ?_, ?_⟩
  · filter_upwards [hdist.2.2.1, hae_dens_eq] with y hy hyeq
    rwa [← hyeq]
  · rw [hdist.2.2.2]
    refine withDensity_congr_ae (hae_dens_eq.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy]

end AffineTransformations

end Papers.arxiv_2110_01441
