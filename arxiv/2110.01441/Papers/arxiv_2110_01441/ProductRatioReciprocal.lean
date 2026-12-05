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

public import Papers.arxiv_2110_01441.ManifoldGeneralization
public import Papers.arxiv_2110_01441.SampleDistribution

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Map

/-!
# Product, Ratio, and Reciprocal of Random Variables (Example 6.4)

This module formalizes Example 6.4 (`SamplingDistrTheory.tex`, lines 799–836) of Luigi Negro,
*"Sample distribution theory using Coarea Formula"* (`arXiv:2110.01441`):

1. **Product `X₁ X₂` (Example 6.4(i), lines 802–811)**:
   * Coarea density `prodDensity f_X y = ∫_{x₁ x₂ = y} f_X(x) / √(x₁² + x₂²) dμHE[1](x)`
     (`prod_isAbsContRealRV`) and hyperbolic parametrization
     `prodDensity f_X y = ∫_{t ≠ 0} f_X(t, y / t) / |t| dt` for `y ≠ 0`
     (`prodDensity_eq_integral_hyperbola`).
2. **Ratio `X₁ / X₂` (Example 6.4(ii), lines 813–822)**:
   * Coarea density
     `ratioDensity f_X y = ∫_{x₂ ≠ 0, x₁ / x₂ = y} f_X(x) (x₂² / √(x₁² + x₂²)) dμHE[1](x)`,
     linear ray parametrization `ratioDensity f_X y = ∫_ℝ f_X(t y, t) |t| dt`
     (`ratioDensity_eq_integral_line`), and absolute continuity of `X₁ / X₂`
     (`ratio_isAbsContRealRV`).
3. **Reciprocal `1 / X` (Example 6.4(iii), lines 823–830)**:
   * Density `reciprocalDensity f_X y = if y = 0 then 0 else f_X(1 / y) * (1 / y²)` for `1 / X`
     (`reciprocal_isAbsContRealRV`).

## Source correspondence

* `SamplingDistrTheory.tex` (Section 6.1, Example 6.4
  `\label{ratio}`, lines 799–836).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2110_01441

private def realToEucl1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  invFun x := x.ofLp 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma realToEucl1_measurePreserving :
    MeasurePreserving realToEucl1 volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume : Measure ℝ) (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
      (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    PiLp.volume_preserving_toLp (Fin 1)
  exact h2.comp h1

private def eucl2ToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ where
  toFun x := (x.ofLp 0, x.ofLp 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    ((measurable_pi_apply (0 : Fin 2)).comp
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable).prodMk
      ((measurable_pi_apply (1 : Fin 2)).comp
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable)
  measurable_invFun :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)

private lemma eucl2ToProd_measurePreserving :
    MeasurePreserving eucl2ToProd volume (volume.prod volume) := by
  have hpi : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm
  have hfin2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) (volume.prod volume) :=
    volume_preserving_finTwoArrow ℝ
  exact hfin2.comp hpi

private lemma mJacobian_one_eucl2 {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hγ : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight v) t) :
    mJacobian 1 γ t = ‖v‖ := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hfd : fderiv ℝ γ t = L := hγ.fderiv
  have h1 : mJacobianLinear L.toLinearMap 1 = L.toLinearMap.normDet := by
    simpa [Module.finrank_self] using mJacobianLinear_eq_normDet L.toLinearMap
  have hsq := L.toLinearMap.normDet_sq_eq_det_gram (OrthonormalBasis.singleton (Fin 1) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq, OrthonormalBasis.singleton_apply] at hsq
  rw [Matrix.det_unique] at hsq
  simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hsq
  have hnorm_det : L.toLinearMap.normDet = ‖L 1‖ :=
    (sq_eq_sq₀ L.toLinearMap.normDet_nonneg (norm_nonneg _)).mp hsq
  rw [mJacobian_def, hfd, h1, hnorm_det]
  simp [L]

private lemma parametrizedManifold_lintegral_image_real
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : LocallyLipschitz φ)
    {E : Set ℝ} (hE : MeasurableSet E) (hinj : InjOn φ E)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in φ '' E, g x ∂μHE[1] =
      ∫⁻ t in E, g (φ t) * ENNReal.ofReal (mJacobian 1 φ t) := by
  let φ₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := φ ∘ realToEucl1.symm
  let E₁ : Set (EuclideanSpace ℝ (Fin 1)) := realToEucl1 '' E
  have hφ₁ : LocallyLipschitz φ₁ := hφ.comp realToEucl1.symm.lipschitzWith.locallyLipschitz
  have hE₁ : MeasurableSet E₁ :=
    realToEucl1.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hE
  have hinj₁ : InjOn φ₁ E₁ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ h
    simp only [φ₁, comp_apply, LinearIsometryEquiv.symm_apply_apply] at h
    rw [hinj ht₁ ht₂ h]
  have himg_eq : φ '' E = φ₁ '' E₁ := by
    ext x
    simp only [mem_image, E₁, φ₁, comp_apply]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨realToEucl1 t, ⟨t, ht, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by simp⟩
  have hjac_eq (t : ℝ) : mJacobian 1 φ₁ (realToEucl1 t) = mJacobian 1 φ t := by
    by_cases hdiff : DifferentiableAt ℝ φ t
    · have hfd₁ : fderiv ℝ φ₁ (realToEucl1 t) =
          (fderiv ℝ φ t).comp realToEucl1.symm.toContinuousLinearMap := by
        have hd : HasFDerivAt φ (fderiv ℝ φ t) (realToEucl1.symm (realToEucl1 t)) := by
          simpa using hdiff.hasFDerivAt
        exact (hd.comp (realToEucl1 t) realToEucl1.symm.toContinuousLinearMap.hasFDerivAt).fderiv
      have hvec : EuclideanSpace.basisFun (Fin 1) ℝ default = realToEucl1 1 := by
        ext i; fin_cases i; simp [EuclideanSpace.basisFun_apply, realToEucl1]
      have hL1 : mJacobian 1 φ₁ (realToEucl1 t) =
          ‖(fderiv ℝ φ₁ (realToEucl1 t)) (realToEucl1 1)‖ := by
        rw [mJacobian_def, mJacobianLinear_eq_sqrt_det_gram]
        have hdet1 :
            (Matrix.gram ℝ fun i : Fin 1 ↦
              (fderiv ℝ φ₁ (realToEucl1 t)).toLinearMap
                (EuclideanSpace.basisFun (Fin 1) ℝ i)).det =
            ⟪(fderiv ℝ φ₁ (realToEucl1 t)) (realToEucl1 1),
              (fderiv ℝ φ₁ (realToEucl1 t)) (realToEucl1 1)⟫ := by
          rw [Matrix.det_unique]
          simp only [Matrix.gram_apply, hvec]
          rfl
        rw [hdet1, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      have hL0 : mJacobian 1 φ t = ‖(fderiv ℝ φ t) 1‖ := by
        have h1 : mJacobianLinear (fderiv ℝ φ t).toLinearMap 1 =
            (fderiv ℝ φ t).toLinearMap.normDet := by
          simpa [Module.finrank_self] using mJacobianLinear_eq_normDet (fderiv ℝ φ t).toLinearMap
        have hsq :=
          (fderiv ℝ φ t).toLinearMap.normDet_sq_eq_det_gram (OrthonormalBasis.singleton (Fin 1) ℝ)
        simp only [RCLike.ofReal_real_eq_id, id_eq, OrthonormalBasis.singleton_apply] at hsq
        rw [Matrix.det_unique] at hsq
        simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq] at hsq
        rw [mJacobian_def, h1]
        exact (sq_eq_sq₀ (fderiv ℝ φ t).toLinearMap.normDet_nonneg (norm_nonneg _)).mp hsq
      rw [hL1, hL0, hfd₁]
      simp
    · have hdiff₁ : ¬ DifferentiableAt ℝ φ₁ (realToEucl1 t) := by
        intro hd₁
        have hcomp : φ = φ₁ ∘ realToEucl1 := by
          ext s; simp [φ₁]
        rw [hcomp] at hdiff
        exact hdiff (hd₁.comp t realToEucl1.toContinuousLinearMap.differentiableAt)
      have hz₁ : mJacobianLinear (fderiv ℝ φ₁ (realToEucl1 t)).toLinearMap 1 = 0 := by
        rw [fderiv_zero_of_not_differentiableAt hdiff₁, mJacobianLinear_eq_zero_iff]; simp
      have hz₀ : mJacobianLinear (fderiv ℝ φ t).toLinearMap 1 = 0 := by
        rw [fderiv_zero_of_not_differentiableAt hdiff, mJacobianLinear_eq_zero_iff]; simp
      rw [mJacobian_def, mJacobian_def, hz₁, hz₀]
  rw [himg_eq, parametrizedManifold_lintegral_image hφ₁ hE₁ hinj₁ hg,
    ← lintegral_indicator hE₁,
    ← realToEucl1_measurePreserving.lintegral_comp_emb
      realToEucl1.toHomeomorph.isClosedEmbedding.measurableEmbedding _,
    ← lintegral_indicator hE]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ E
  · have ht₁ : realToEucl1 t ∈ E₁ := ⟨t, ht, rfl⟩
    simp only [indicator_of_mem ht, indicator_of_mem ht₁, φ₁, comp_apply,
      LinearIsometryEquiv.symm_apply_apply, hjac_eq t, mul_comm]
  · have ht₁ : realToEucl1 t ∉ E₁ := fun ⟨s, hs, hst⟩ ↦ ht (realToEucl1.injective hst ▸ hs)
    simp only [indicator_of_notMem ht, indicator_of_notMem ht₁]

/-! ### Example 6.4(i): Product of Two Random Variables -/

section ProductRV

/-- Coarea density `f_{X₁ X₂}(y) = ∫_{x₁ x₂ = y} f_X(x) / √(x₁² + x₂²) dμHE[1](x)` of the
product `X₁ X₂` (`SamplingDistrTheory.tex`, line 809). -/
def prodDensity (f_X : EuclideanSpace ℝ (Fin 2) → ℝ) (y : ℝ) : ℝ :=
  ∫ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y},
    f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ∂μHE[1]

private lemma norm_fderiv_mul_eucl2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 * z.ofLp 1) x‖ =
      Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hφ : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 * z.ofLp 1) = fun z ↦ p0 z * p1 z := rfl
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 * z.ofLp 1) x =
      x.ofLp 0 • p1 + x.ofLp 1 • p0 := by
    rw [hφ]
    exact (p0.hasFDerivAt.mul p1.hasFDerivAt).fderiv
  rw [hfd]
  have hnonneg : 0 ≤ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by positivity
  have hle : ‖x.ofLp 0 • p1 + x.ofLp 1 • p0‖ ≤ Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs, p0, p1]
    have hv_norm : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hcs : (x.ofLp 0 * v.ofLp 1 + x.ofLp 1 * v.ofLp 0) ^ 2 ≤
        (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * ‖v‖ ^ 2 := by
      rw [hv_norm]
      nlinarith [sq_nonneg (x.ofLp 0 * v.ofLp 0 - x.ofLp 1 * v.ofLp 1)]
    calc |x.ofLp 0 * v.ofLp 1 + x.ofLp 1 * v.ofLp 0|
        = Real.sqrt ((x.ofLp 0 * v.ofLp 1 + x.ofLp 1 * v.ofLp 0) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * ‖v‖ := by
          rw [Real.sqrt_mul hnonneg, Real.sqrt_sq (norm_nonneg v)]
  have hge : Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ ‖x.ofLp 0 • p1 + x.ofLp 1 • p0‖ := by
    by_cases hx0 : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 0
    · rw [hx0, Real.sqrt_zero]; exact norm_nonneg _
    · have hx_pos : 0 < x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := lt_of_le_of_ne hnonneg (Ne.symm hx0)
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
      have hv_norm : ‖v‖ = Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [v, Real.norm_eq_abs, sq_abs, add_comm]
      have h1 := (x.ofLp 0 • p1 + x.ofLp 1 • p0).le_opNorm v
      have heval_v : (x.ofLp 0 • p1 + x.ofLp 1 • p0) v = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        simp only [add_apply, smul_apply, smul_eq_mul, p0, p1]
        change x.ofLp 0 * x.ofLp 0 + x.ofLp 1 * x.ofLp 1 = _
        ring
      rw [heval_v, Real.norm_eq_abs, hv_norm, abs_of_pos hx_pos] at h1
      have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 =
          Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) :=
        (Real.mul_self_sqrt hnonneg).symm
      nlinarith [Real.sqrt_pos.mpr hx_pos]
  exact le_antisymm hle hge

/-- **Example 6.4(i) (`\label{ratio}`, product of random variables, line 809)**:
if `X : Ω → EuclideanSpace ℝ (Fin 2)` is an absolutely continuous random vector with density
`f_X`, then `X₁ X₂` is an absolutely continuous real random variable with density
`prodDensity f_X`. -/
theorem prod_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {f_X : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hX : IsAbsContRandomVec X P f_X) :
    IsAbsContRealRV (fun ω ↦ (X ω).ofLp 0 * (X ω).ofLp 1) P (prodDensity f_X) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0 * x.ofLp 1
  have hφ_cont : ContDiff ℝ 1 φ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hφ_lip : LocallyLipschitz φ := hφ_cont.locallyLipschitz
  have hrank : ∀ᵐ x ∂volume, 0 < ‖fderiv ℝ φ x‖ := by
    filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 2))).ae_ne 0] with x hx
    rw [norm_fderiv_mul_eucl2 x, Real.sqrt_pos]
    by_contra hle
    push Not at hle
    have h0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have h1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    exact hx (by ext i; fin_cases i <;> simp [h0, h1])
  have hdist := distribution_isAbsContRealRV_of_ge (by decide : 1 ≤ 2) hX hφ_lip hrank
  have hsurj : Surjective φ := fun y ↦ ⟨WithLp.toLp 2 ![y, 1], by simp [φ]⟩
  have hdens_eq (y : ℝ) : realImageDensityOfGe φ f_X y = prodDensity f_X y := by
    rw [realImageDensityOfGe_def]
    dsimp only [prodDensity, φ]
    rw [ite_eq_left (mem_range.mpr (hsurj y))]
    simp_rw [norm_fderiv_mul_eucl2]
    rfl
  refine ⟨hdist.1, hdist.2.1.congr (Filter.Eventually.of_forall hdens_eq), ?_, ?_⟩
  · filter_upwards [hdist.2.2.1] with y hy
    rwa [← hdens_eq y]
  · exact hdist.2.2.2.trans
      (withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hdens_eq y]))

/-- **Example 6.4(i) (`\label{ratio}`, hyperbolic parametrization, line 809)**:
for every `y ≠ 0` and nonnegative measurable `f_X`,
`prodDensity f_X y = ∫ t in {t : ℝ | t ≠ 0}, f_X (t, y / t) * (1 / |t|)`. -/
theorem prodDensity_eq_integral_hyperbola
    {f_X : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f_X)
    (hf_nn : ∀ x, 0 ≤ f_X x) {y : ℝ} (hy : y ≠ 0) :
    prodDensity f_X y =
      ∫ t in {t : ℝ | t ≠ 0}, f_X (WithLp.toLp 2 ![t, y / t]) * (1 / |t|) := by
  let U : Set ℝ := {t : ℝ | t ≠ 0}
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, y / t]
  have hψ_diff : ∀ t ∈ U, HasFDerivAt ψ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (WithLp.toLp 2 ![1, -y / t ^ 2])) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hcomp : ψ = fun s : ℝ ↦ s • e0 + (y * s⁻¹) • e1 := by
      ext s i; fin_cases i <;> simp [ψ, e0, e1, div_eq_mul_inv]
    have hd0 := (hasFDerivAt_id (𝕜 := ℝ) t).smul_const e0
    have hinv : HasDerivAt (fun s : ℝ ↦ y * s⁻¹) _ t := ((hasDerivAt_id t).inv ht0).const_mul y
    have hd1 := hinv.hasFDerivAt.smul_const e1
    have hderiv_eq : ((1 : ℝ →L[ℝ] ℝ).smulRight (WithLp.toLp 2 ![1, -y / t ^ 2])) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight e0 +
          (ContinuousLinearMap.toSpanSingleton ℝ (y * (-1 / id t ^ 2))).smulRight e1 := by
      refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
      fin_cases i
      · simp [e0, e1]
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, Fin.mk_one, Fin.isValue, PiLp.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul, id_eq, add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.toSpanSingleton_apply, PiLp.add_apply, e0, e1]
        ring
    rw [hcomp, hderiv_eq]
    exact hd0.add hd1
  have hjac (t : ℝ) (ht : t ∈ U) :
      mJacobian 1 ψ t = Real.sqrt (t ^ 2 + (y / t) ^ 2) / |t| := by
    rw [mJacobian_one_eucl2 (hψ_diff t ht), EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, Real.norm_eq_abs, sq_abs]
    have ht0 : t ≠ 0 := ht
    have hsq_eq : (1 + (-y / t ^ 2) ^ 2) * |t| ^ 2 = t ^ 2 + (y / t) ^ 2 := by
      rw [sq_abs]
      field_simp
    calc Real.sqrt (1 + (-y / t ^ 2) ^ 2)
        = Real.sqrt (1 + (-y / t ^ 2) ^ 2) * |t| / |t| :=
          (mul_div_cancel_right₀ _ (abs_ne_zero.mpr ht0)).symm
      _ = Real.sqrt ((1 + (-y / t ^ 2) ^ 2) * |t| ^ 2) / |t| := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg t)]
      _ = Real.sqrt (t ^ 2 + (y / t) ^ 2) / |t| := by rw [hsq_eq]
  have hmeas_g : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) := by
    refine ENNReal.measurable_ofReal.comp (hf_meas.div (Real.continuous_sqrt.measurable.comp ?_))
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2)
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr_pos (n : ℕ) : 0 < r n := by positivity
  have hr_anti : Antitone r := fun m n hmn ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let ψPos (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, y / max t (r n)]
  let ψNeg (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, y / min t (-(r n))]
  have hψPos_lip (n : ℕ) : LocallyLipschitz (ψPos n) := by
    let K : ℝ≥0 := ⟨1 + |y| / (r n) ^ 2, by positivity⟩
    refine LipschitzWith.locallyLipschitz (K := K) fun s t ↦ ?_
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff0 : (ψPos n s - ψPos n t).ofLp 0 = s - t := rfl
    have hdiff1 : |(ψPos n s - ψPos n t).ofLp 1| ≤ (|y| / (r n) ^ 2) * |s - t| := by
      have hs_ge : r n ≤ max s (r n) := le_max_right _ _
      have ht_ge : r n ≤ max t (r n) := le_max_right _ _
      have hs_pos : 0 < max s (r n) := lt_of_lt_of_le (hr_pos n) hs_ge
      have ht_pos : 0 < max t (r n) := lt_of_lt_of_le (hr_pos n) ht_ge
      have hsub : y / max s (r n) - y / max t (r n) =
          y * (max t (r n) - max s (r n)) / (max s (r n) * max t (r n)) := by
        field_simp [hs_pos.ne', ht_pos.ne']
      have hmax_lip : |max t (r n) - max s (r n)| ≤ |s - t| := by
        rw [abs_sub_comm]
        exact ((LipschitzWith.id.max_const (r n)).dist_le_mul s t).trans_eq
          (by simp [dist_eq_norm, Real.norm_eq_abs])
      change |y / max s (r n) - y / max t (r n)| ≤ _
      rw [hsub, abs_div, abs_mul, abs_of_pos (mul_pos hs_pos ht_pos)]
      calc |y| * |max t (r n) - max s (r n)| / (max s (r n) * max t (r n))
          ≤ |y| * |s - t| / ((r n) ^ 2) := by
            gcongr
            nlinarith [hr_pos n]
        _ = (|y| / (r n) ^ 2) * |s - t| := by ring
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hdiff0]
    have hle_sum : Real.sqrt ((s - t) ^ 2 + (ψPos n s - ψPos n t).ofLp 1 ^ 2) ≤
        |s - t| + |(ψPos n s - ψPos n t).ofLp 1| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg (s - t), abs_nonneg ((ψPos n s - ψPos n t).ofLp 1),
        sq_abs (s - t), sq_abs ((ψPos n s - ψPos n t).ofLp 1)]
    calc Real.sqrt ((s - t) ^ 2 + (ψPos n s - ψPos n t).ofLp 1 ^ 2)
        ≤ |s - t| + (|y| / (r n) ^ 2) * |s - t| := hle_sum.trans (by linarith)
      _ = (K : ℝ) * dist s t := by
        have hK : (K : ℝ) = 1 + |y| / (r n) ^ 2 := rfl
        rw [hK, dist_eq_norm, Real.norm_eq_abs]
        ring
  have hψNeg_lip (n : ℕ) : LocallyLipschitz (ψNeg n) := by
    let K : ℝ≥0 := ⟨1 + |y| / (r n) ^ 2, by positivity⟩
    refine LipschitzWith.locallyLipschitz (K := K) fun s t ↦ ?_
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff0 : (ψNeg n s - ψNeg n t).ofLp 0 = s - t := rfl
    have hdiff1 : |(ψNeg n s - ψNeg n t).ofLp 1| ≤ (|y| / (r n) ^ 2) * |s - t| := by
      have hs_le : min s (-(r n)) ≤ -(r n) := min_le_right _ _
      have ht_le : min t (-(r n)) ≤ -(r n) := min_le_right _ _
      have hs_neg : min s (-(r n)) < 0 := lt_of_le_of_lt hs_le (neg_lt_zero.mpr (hr_pos n))
      have ht_neg : min t (-(r n)) < 0 := lt_of_le_of_lt ht_le (neg_lt_zero.mpr (hr_pos n))
      have hsub : y / min s (-(r n)) - y / min t (-(r n)) =
          y * (min t (-(r n)) - min s (-(r n))) / (min s (-(r n)) * min t (-(r n))) := by
        field_simp [hs_neg.ne, ht_neg.ne]
      have hmin_lip : |min t (-(r n)) - min s (-(r n))| ≤ |s - t| := by
        rw [abs_sub_comm]
        exact ((LipschitzWith.id.min_const (-(r n))).dist_le_mul s t).trans_eq
          (by simp [dist_eq_norm, Real.norm_eq_abs])
      have hprod_pos : 0 < min s (-(r n)) * min t (-(r n)) := mul_pos_of_neg_of_neg hs_neg ht_neg
      change |y / min s (-(r n)) - y / min t (-(r n))| ≤ _
      rw [hsub, abs_div, abs_mul, abs_of_pos hprod_pos]
      calc |y| * |min t (-(r n)) - min s (-(r n))| / (min s (-(r n)) * min t (-(r n)))
          ≤ |y| * |s - t| / ((r n) ^ 2) := by
            gcongr
            nlinarith [hr_pos n]
        _ = (|y| / (r n) ^ 2) * |s - t| := by ring
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hdiff0]
    have hle_sum : Real.sqrt ((s - t) ^ 2 + (ψNeg n s - ψNeg n t).ofLp 1 ^ 2) ≤
        |s - t| + |(ψNeg n s - ψNeg n t).ofLp 1| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg (s - t), abs_nonneg ((ψNeg n s - ψNeg n t).ofLp 1),
        sq_abs (s - t), sq_abs ((ψNeg n s - ψNeg n t).ofLp 1)]
    calc Real.sqrt ((s - t) ^ 2 + (ψNeg n s - ψNeg n t).ofLp 1 ^ 2)
        ≤ |s - t| + (|y| / (r n) ^ 2) * |s - t| := hle_sum.trans (by linarith)
      _ = (K : ℝ) * dist s t := by
        have hK : (K : ℝ) = 1 + |y| / (r n) ^ 2 := rfl
        rw [hK, dist_eq_norm, Real.norm_eq_abs]
        ring
  have hpos_piece (n : ℕ) :
      (∫⁻ x in ψPos n '' Ioi (r n),
        ENNReal.ofReal (f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ∂μHE[1]) =
      ∫⁻ t in Ioi (r n), ENNReal.ofReal (f_X (ψ t) * (1 / |t|)) := by
    have hinj : InjOn (ψPos n) (Ioi (r n)) := fun t₁ _ t₂ _ h ↦
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    rw [parametrizedManifold_lintegral_image_real (hψPos_lip n) measurableSet_Ioi hinj hmeas_g]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (lt_trans (hr_pos n) ht).ne'
    have hagree : ψPos n =ᶠ[𝓝 t] ψ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by
        simp [ψPos, ψ, max_eq_left (le_of_lt hs)]
    have hjac_n : mJacobian 1 (ψPos n) t = mJacobian 1 ψ t := by
      simp only [mJacobian_def, hagree.fderiv_eq]
    have hval_n : ψPos n t = ψ t := hagree.eq_of_nhds
    have hden_pos : 0 < Real.sqrt (t ^ 2 + (y / t) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity [pow_pos (abs_pos.mpr ht0) 2])
    have hnorm_ψ : (ψ t).ofLp 0 ^ 2 + (ψ t).ofLp 1 ^ 2 = t ^ 2 + (y / t) ^ 2 := rfl
    rw [hjac_n, hjac t ht0, hval_n,
      ← ENNReal.ofReal_mul (div_nonneg (hf_nn _) (Real.sqrt_nonneg _)), hnorm_ψ]
    congr 1
    field_simp [hden_pos.ne', abs_ne_zero.mpr ht0]
  have hneg_piece (n : ℕ) :
      (∫⁻ x in ψNeg n '' Iio (-(r n)),
        ENNReal.ofReal (f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ∂μHE[1]) =
      ∫⁻ t in Iio (-(r n)), ENNReal.ofReal (f_X (ψ t) * (1 / |t|)) := by
    have hinj : InjOn (ψNeg n) (Iio (-(r n))) := fun t₁ _ t₂ _ h ↦
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    rw [parametrizedManifold_lintegral_image_real (hψNeg_lip n) measurableSet_Iio hinj hmeas_g]
    refine setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (lt_trans ht (neg_lt_zero.mpr (hr_pos n))).ne
    have hagree : ψNeg n =ᶠ[𝓝 t] ψ :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦ by
        simp [ψNeg, ψ, min_eq_left (le_of_lt hs)]
    have hjac_n : mJacobian 1 (ψNeg n) t = mJacobian 1 ψ t := by
      simp only [mJacobian_def, hagree.fderiv_eq]
    have hval_n : ψNeg n t = ψ t := hagree.eq_of_nhds
    have hden_pos : 0 < Real.sqrt (t ^ 2 + (y / t) ^ 2) :=
      Real.sqrt_pos.mpr (by positivity [pow_pos (abs_pos.mpr ht0) 2])
    have hnorm_ψ : (ψ t).ofLp 0 ^ 2 + (ψ t).ofLp 1 ^ 2 = t ^ 2 + (y / t) ^ 2 := rfl
    rw [hjac_n, hjac t ht0, hval_n,
      ← ENNReal.ofReal_mul (div_nonneg (hf_nn _) (Real.sqrt_nonneg _)), hnorm_ψ]
    congr 1
    field_simp [hden_pos.ne', abs_ne_zero.mpr ht0]
  have hiUnion_Ioi : (⋃ n : ℕ, Ioi (r n)) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; exact lt_trans (hr_pos n) hn
    · intro ht
      obtain ⟨n, hn⟩ := ((tendsto_order.mp hr_tendsto).2 t ht).exists
      exact ⟨n, hn⟩
  have hiUnion_Iio : (⋃ n : ℕ, Iio (-(r n))) = Iio (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩; exact lt_trans hn (neg_lt_zero.mpr (hr_pos n))
    · intro ht
      obtain ⟨n, hn⟩ := ((tendsto_order.mp hr_tendsto).2 (-t) (neg_pos.mpr ht)).exists
      exact ⟨n, by linarith⟩
  have hbranch_pos :
      (⋃ n : ℕ, ψPos n '' Ioi (r n)) =
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ 0 < x.ofLp 0} := by
    ext x
    simp only [mem_iUnion, mem_image, mem_Ioi, mem_ofPred_eq]
    constructor
    · rintro ⟨n, t, ht, rfl⟩
      have ht0 : t ≠ 0 := (lt_trans (hr_pos n) ht).ne'
      simp [ψPos, max_eq_left ht.le, mul_div_cancel₀ _ ht0, lt_trans (hr_pos n) ht]
    · rintro ⟨hx, hx0⟩
      obtain ⟨n, hn⟩ := ((tendsto_order.mp hr_tendsto).2 (x.ofLp 0) hx0).exists
      refine ⟨n, x.ofLp 0, hn, ?_⟩
      ext i; fin_cases i
      · rfl
      · simp [ψPos, max_eq_left hn.le, ← hx, mul_div_cancel_left₀ _ hx0.ne']
  have hbranch_neg :
      (⋃ n : ℕ, ψNeg n '' Iio (-(r n))) =
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ x.ofLp 0 < 0} := by
    ext x
    simp only [mem_iUnion, mem_image, mem_Iio, mem_ofPred_eq]
    constructor
    · rintro ⟨n, t, ht, rfl⟩
      have ht0 : t ≠ 0 := (lt_trans ht (neg_lt_zero.mpr (hr_pos n))).ne
      simp [ψNeg, min_eq_left ht.le, mul_div_cancel₀ _ ht0,
        lt_trans ht (neg_lt_zero.mpr (hr_pos n))]
    · rintro ⟨hx, hx0⟩
      obtain ⟨n, hn⟩ := ((tendsto_order.mp hr_tendsto).2 (-x.ofLp 0) (neg_pos.mpr hx0)).exists
      refine ⟨n, x.ofLp 0, by linarith, ?_⟩
      ext i; fin_cases i
      · rfl
      · simp [ψNeg, min_eq_left (by linarith : x.ofLp 0 ≤ -(r n)), ← hx,
          mul_div_cancel_left₀ _ hx0.ne]
  have hfull_split :
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y} =
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ 0 < x.ofLp 0} ∪
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ x.ofLp 0 < 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro hx
      have hx0 : x.ofLp 0 ≠ 0 := fun h ↦ by simp [h] at hx; exact hy hx.symm
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj_branches :
      Disjoint {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ 0 < x.ofLp 0}
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ x.ofLp 0 < 0} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2
  have hmeas_neg_branch :
      MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ x.ofLp 0 < 0} :=
    ((isClosed_singleton.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).measurableSet).inter
      (isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet
  have hlint_iSup_eucl (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      {s : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s)
      {h : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hh : Measurable h) :
      (∫⁻ x in ⋃ n, s n, h x ∂μ) = ⨆ n, ∫⁻ x in s n, h x ∂μ := by
    rw [← lintegral_indicator (MeasurableSet.iUnion hs)]
    have hind_eq : (⋃ n, s n).indicator h = fun x ↦ ⨆ n, (s n).indicator h x := by
      ext x
      by_cases hx : x ∈ ⋃ n, s n
      · rw [indicator_of_mem hx]
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
        refine le_antisymm (le_iSup_of_le n₀ (le_of_eq (indicator_of_mem hn₀ h).symm)) ?_
        refine iSup_le fun n ↦ ?_
        by_cases hn : x ∈ s n
        · rw [indicator_of_mem hn]
        · simp [indicator_of_notMem hn]
      · rw [indicator_of_notMem hx]
        symm
        refine iSup_eq_bot.mpr fun n ↦ ?_
        have hn : x ∉ s n := fun hmem ↦ hx (mem_iUnion.mpr ⟨n, hmem⟩)
        simp [indicator_of_notMem hn]
    rw [hind_eq, lintegral_iSup (fun n ↦ hh.indicator (hs n)) fun m n hmn x ↦ by
      by_cases hxm : x ∈ s m
      · simp [indicator_of_mem hxm, indicator_of_mem (hmono hmn hxm)]
      · simp [indicator_of_notMem hxm]]
    simp_rw [lintegral_indicator (hs _)]
  have hlint_iSup_real (μ : Measure ℝ)
      {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s)
      {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
      (∫⁻ x in ⋃ n, s n, h x ∂μ) = ⨆ n, ∫⁻ x in s n, h x ∂μ := by
    rw [← lintegral_indicator (MeasurableSet.iUnion hs)]
    have hind_eq : (⋃ n, s n).indicator h = fun x ↦ ⨆ n, (s n).indicator h x := by
      ext x
      by_cases hx : x ∈ ⋃ n, s n
      · rw [indicator_of_mem hx]
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx
        refine le_antisymm (le_iSup_of_le n₀ (le_of_eq (indicator_of_mem hn₀ h).symm)) ?_
        refine iSup_le fun n ↦ ?_
        by_cases hn : x ∈ s n
        · rw [indicator_of_mem hn]
        · simp [indicator_of_notMem hn]
      · rw [indicator_of_notMem hx]
        symm
        refine iSup_eq_bot.mpr fun n ↦ ?_
        have hn : x ∉ s n := fun hmem ↦ hx (mem_iUnion.mpr ⟨n, hmem⟩)
        simp [indicator_of_notMem hn]
    rw [hind_eq, lintegral_iSup (fun n ↦ hh.indicator (hs n)) fun m n hmn x ↦ by
      by_cases hxm : x ∈ s m
      · simp [indicator_of_mem hxm, indicator_of_mem (hmono hmn hxm)]
      · simp [indicator_of_notMem hxm]]
    simp_rw [lintegral_indicator (hs _)]
  have hlint_union_eucl (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      {A B : Set (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint A B) (hB : MeasurableSet B)
      (h : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
      (∫⁻ x in A ∪ B, h x ∂μ) = (∫⁻ x in A, h x ∂μ) + (∫⁻ x in B, h x ∂μ) := by
    rw [← lintegral_add_measure, Measure.restrict_union hdisj hB]
  have hlint_union_real (μ : Measure ℝ)
      {A B : Set ℝ} (hdisj : Disjoint A B) (hB : MeasurableSet B)
      (h : ℝ → ℝ≥0∞) :
      (∫⁻ x in A ∪ B, h x ∂μ) = (∫⁻ x in A, h x ∂μ) + (∫⁻ x in B, h x ∂μ) := by
    rw [← lintegral_add_measure, Measure.restrict_union hdisj hB]
  have hlint :
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y},
        ENNReal.ofReal (f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ∂μHE[1]) =
      ∫⁻ t in U, ENNReal.ofReal (f_X (ψ t) * (1 / |t|)) := by
    have hpos_mono : Monotone fun n ↦ ψPos n '' Ioi (r n) := by
      intro m n hmn _ ⟨t, ht, hx⟩
      subst hx
      have hle : r n ≤ r m := hr_anti hmn
      refine ⟨t, lt_of_le_of_lt hle ht, ?_⟩
      ext i; fin_cases i
      · rfl
      · simp [ψPos, max_eq_left ht.le, max_eq_left (le_trans hle ht.le)]
    have hneg_mono : Monotone fun n ↦ ψNeg n '' Iio (-(r n)) := by
      intro m n hmn _ ⟨t, ht, hx⟩
      subst hx
      have hle : -(r m) ≤ -(r n) := neg_le_neg (hr_anti hmn)
      refine ⟨t, lt_of_lt_of_le ht hle, ?_⟩
      ext i; fin_cases i
      · rfl
      · simp [ψNeg, min_eq_left ht.le, min_eq_left (le_trans ht.le hle)]
    have hmeas_pos_n (n : ℕ) : MeasurableSet (ψPos n '' Ioi (r n)) :=
      (isOpen_Ioi.measurableSet).image_of_continuousOn_injOn
        (hψPos_lip n).continuous.continuousOn
        (fun t₁ _ t₂ _ h ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h)
    have hmeas_neg_n (n : ℕ) : MeasurableSet (ψNeg n '' Iio (-(r n))) :=
      (isOpen_Iio.measurableSet).image_of_continuousOn_injOn
        (hψNeg_lip n).continuous.continuousOn
        (fun t₁ _ t₂ _ h ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h)
    have hmeas_rhs_enn : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f_X (ψ t) * (1 / |t|))) := by
      refine ENNReal.measurable_ofReal.comp
        ((hf_meas.comp ?_).mul (measurable_const.div measurable_norm))
      exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
    have hpos_sup :
        (∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ 0 < x.ofLp 0},
          ENNReal.ofReal (f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ∂μHE[1]) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f_X (ψ t) * (1 / |t|)) := by
      rw [← hbranch_pos, hlint_iSup_eucl μHE[1] hmeas_pos_n hpos_mono hmeas_g]
      simp_rw [hpos_piece]
      rw [← hlint_iSup_real volume (fun _ ↦ measurableSet_Ioi)
        (fun _ _ hmn ↦ Ioi_subset_Ioi (hr_anti hmn)) hmeas_rhs_enn, hiUnion_Ioi]
    have hneg_sup :
        (∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y ∧ x.ofLp 0 < 0},
          ENNReal.ofReal (f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ∂μHE[1]) =
        ∫⁻ t in Iio (0 : ℝ), ENNReal.ofReal (f_X (ψ t) * (1 / |t|)) := by
      rw [← hbranch_neg, hlint_iSup_eucl μHE[1] hmeas_neg_n hneg_mono hmeas_g]
      simp_rw [hneg_piece]
      rw [← hlint_iSup_real volume (fun _ ↦ measurableSet_Iio)
        (fun _ _ hmn ↦ Iio_subset_Iio (neg_le_neg (hr_anti hmn))) hmeas_rhs_enn, hiUnion_Iio]
    have hU_split : U = Ioi (0 : ℝ) ∪ Iio (0 : ℝ) := by
      ext t
      simp only [U, mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact ⟨fun _ ↦ Or.inr hlt, fun _ ↦ hlt.ne⟩
      · simp
      · exact ⟨fun _ ↦ Or.inl hgt, fun _ ↦ hgt.ne'⟩
    rw [hfull_split, hlint_union_eucl μHE[1] hdisj_branches hmeas_neg_branch _,
      hpos_sup, hneg_sup, hU_split,
      hlint_union_real volume (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
        measurableSet_Iio _]
  have hmeas_rhs : Measurable (fun t : ℝ ↦ f_X (ψ t) * (1 / |t|)) := by
    refine (hf_meas.comp ?_).mul (measurable_const.div measurable_norm)
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  have hlhs_int :
      (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y},
        f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ∂μHE[1]) =
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = y},
        ENNReal.ofReal (f_X x / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ∂μHE[1]).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ div_nonneg (hf_nn x) (Real.sqrt_nonneg _))
      (Measurable.aestronglyMeasurable
        (hf_meas.div (Real.continuous_sqrt.measurable.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2)))))
  have hrhs_int :
      (∫ t in {t : ℝ | t ≠ 0}, f_X (WithLp.toLp 2 ![t, y / t]) * (1 / |t|)) =
      (∫⁻ t in U, ENNReal.ofReal (f_X (ψ t) * (1 / |t|))).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t ↦ mul_nonneg (hf_nn _) (one_div_nonneg.mpr (abs_nonneg t)))
      hmeas_rhs.aestronglyMeasurable
  rw [prodDensity, hlhs_int, hrhs_int, hlint]

end ProductRV

/-! ### Example 6.4(ii): Ratio of Two Random Variables -/

section RatioRV

/-- Coarea density `f_{X₁ / X₂}(y) = ∫_{x₂ ≠ 0, x₁ / x₂ = y} f_X(x) (x₂² / √(x₁² + x₂²)) dμHE[1](x)`
of the ratio `X₁ / X₂` (`SamplingDistrTheory.tex`, line 820). -/
def ratioDensity (f_X : EuclideanSpace ℝ (Fin 2) → ℝ) (y : ℝ) : ℝ :=
  ∫ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0 ∧ x.ofLp 0 / x.ofLp 1 = y},
    f_X x * (x.ofLp 1 ^ 2 / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ∂μHE[1]

private lemma exists_measurable_nonneg_ae_eq_density {α : Type*} [MeasurableSpace α]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure α}
    {X : Ω → α} {f : α → ℝ} (hX : HasMeasureDensity (P.map X) μ f) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ g =ᵐ[μ] f ∧
      HasMeasureDensity (P.map X) μ g := by
  let g : α → ℝ := fun x ↦ max (hX.1.mk f x) 0
  have hg_meas : Measurable g := hX.1.measurable_mk.max measurable_const
  have hg_ae : g =ᵐ[μ] f := by
    filter_upwards [hX.1.ae_eq_mk, hX.2.1] with x hmk hnn
    dsimp [g]
    rw [← hmk]
    exact max_eq_left hnn
  have hwith : P.map X = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [hX.2.2]
    exact withDensity_congr_ae (hg_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  exact ⟨g, hg_meas, fun _ ↦ le_max_right _ _, hg_ae,
    ⟨hg_meas.aemeasurable, ae_of_all _ fun _ ↦ le_max_right _ _, hwith⟩⟩

private lemma ratioLine_spec (y : ℝ) :
    let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t * y, t]
    LocallyLipschitz ψ ∧ InjOn ψ {t : ℝ | t ≠ 0} ∧
      ψ '' {t : ℝ | t ≠ 0} =
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0 ∧ x.ofLp 0 / x.ofLp 1 = y} ∧
      (∀ t : ℝ, mJacobian 1 ψ t = Real.sqrt (y ^ 2 + 1)) ∧ Measurable ψ := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then ContinuousLinearMap.id ℝ ℝ |>.smulRight y
        else ContinuousLinearMap.id ℝ ℝ)
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t * y, t]
  have hψ_eq : ψ = L := by
    ext t i; fin_cases i <;> simp [ψ, L, mul_comm]
  have hψ_diff (t : ℝ) : HasFDerivAt ψ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (WithLp.toLp 2 ![y, 1])) t := by
    rw [hψ_eq]
    convert L.hasFDerivAt using 1
    ext s; fin_cases s <;> simp [L]
  refine ⟨show LocallyLipschitz ψ from by rw [hψ_eq]; exact L.lipschitzWith.locallyLipschitz,
    fun _ _ _ _ h ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h,
    ?_, fun t ↦ ?_, show Measurable ψ from by rw [hψ_eq]; exact L.measurable⟩
  · ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, mul_div_cancel_left₀ y ht⟩
    · rintro ⟨hx1, hxdiv⟩
      refine ⟨x.ofLp 1, hx1, ?_⟩
      ext i; fin_cases i
      · change x.ofLp 1 * y = x.ofLp 0
        rw [← hxdiv, mul_div_cancel₀ _ hx1]
      · rfl
  · rw [mJacobian_one_eucl2 (hψ_diff t), EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]

/-- **Example 6.4(ii) (`\label{ratio}`, ray parametrization, line 820)**:
for every `y : ℝ` and nonnegative measurable `f_X`,
`ratioDensity f_X y = ∫ t : ℝ, f_X (t * y, t) * |t|`. -/
theorem ratioDensity_eq_integral_line
    {f_X : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f_X)
    (hf_nn : ∀ x, 0 ≤ f_X x) (y : ℝ) :
    ratioDensity f_X y =
      ∫ t : ℝ, f_X (WithLp.toLp 2 ![t * y, t]) * |t| := by
  let U : Set ℝ := {t : ℝ | t ≠ 0}
  have hU_open : IsOpen U := isOpen_ne
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t * y, t]
  obtain ⟨hψ_lip, hψ_inj, hψ_range, hjac, hψ_meas⟩ := ratioLine_spec y
  have hmeas_g : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (f_X x * (x.ofLp 1 ^ 2 / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)))) := by
    refine ENNReal.measurable_ofReal.comp (hf_meas.mul ?_)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2).div
      (Real.continuous_sqrt.measurable.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2)))
  have hlint :
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0 ∧ x.ofLp 0 / x.ofLp 1 = y},
        ENNReal.ofReal (f_X x * (x.ofLp 1 ^ 2 / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) ∂μHE[1]) =
      ∫⁻ t : ℝ, ENNReal.ofReal (f_X (ψ t) * |t|) := by
    rw [← hψ_range,
      parametrizedManifold_lintegral_image_real hψ_lip hU_open.measurableSet hψ_inj hmeas_g]
    have hU_ae : U =ᵐ[volume] (univ : Set ℝ) := by
      rw [ae_eq_univ]
      simp [U]
    rw [setLIntegral_congr hU_ae, setLIntegral_univ]
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
    rw [hjac t]
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hden_pos : 0 < Real.sqrt (y ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq_eq : Real.sqrt ((t * y) ^ 2 + t ^ 2) = |t| * Real.sqrt (y ^ 2 + 1) := by
      have h1 : (t * y) ^ 2 + t ^ 2 = |t| ^ 2 * (y ^ 2 + 1) := by
        rw [sq_abs]; ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg t)]
    rw [hsq_eq, ← ENNReal.ofReal_mul (mul_nonneg (hf_nn _)
      (div_nonneg (sq_nonneg t) (mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg _))))]
    congr 1
    have ht_abs_pos : 0 < |t| := abs_pos.mpr ht
    have htsq : t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
    rw [htsq]
    field_simp [hden_pos.ne', ht_abs_pos.ne']
  have hmeas_rhs : Measurable (fun t : ℝ ↦ f_X (ψ t) * |t|) :=
    (hf_meas.comp hψ_meas).mul measurable_norm
  have hlhs_int :
      (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0 ∧ x.ofLp 0 / x.ofLp 1 = y},
        f_X x * (x.ofLp 1 ^ 2 / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ∂μHE[1]) =
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0 ∧ x.ofLp 0 / x.ofLp 1 = y},
        ENNReal.ofReal (f_X x * (x.ofLp 1 ^ 2 / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)))
          ∂μHE[1]).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_nonneg (hf_nn x) (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)))
      (hf_meas.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2).div
        (Real.continuous_sqrt.measurable.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const
              2))))).aestronglyMeasurable
  have hrhs_int :
      (∫ t : ℝ, f_X (WithLp.toLp 2 ![t * y, t]) * |t|) =
      (∫⁻ t : ℝ, ENNReal.ofReal (f_X (ψ t) * |t|)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t ↦ mul_nonneg (hf_nn _) (abs_nonneg t))
      hmeas_rhs.aestronglyMeasurable
  rw [ratioDensity, hlhs_int, hrhs_int, hlint]

private lemma lintegral_ratio_kernel_eq {h : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hh : Measurable h) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ x in (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 / x.ofLp 1) ⁻¹' A, h x) =
      ∫⁻ y in A, ∫⁻ t : ℝ, h (WithLp.toLp 2 ![t * y, t]) * ENNReal.ofReal |t| := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0 / x.ofLp 1
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.div
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable
  have hnull_x1 : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 = 0} = 0 := by
    have hpre_eq : {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 = 0} =
        eucl2ToProd ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and]
      rfl
    rw [hpre_eq,
      eucl2ToProd_measurePreserving.measure_preimage_emb eucl2ToProd.measurableEmbedding
        ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)),
      Measure.prod_prod, measure_singleton, mul_zero]
  have hne1 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2), x.ofLp 1 ≠ 0 := by
    rw [ae_iff]
    simpa using hnull_x1
  have hset_ae_A : (φ ⁻¹' A) =ᵐ[volume]
      ({x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0} ∩ (φ ⁻¹' A)) := by
    filter_upwards [hne1] with x hx
    simp [hx]
  rw [show (∫⁻ x in φ ⁻¹' A, h x) =
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0} ∩ (φ ⁻¹' A), h x from
    setLIntegral_congr hset_ae_A]
  classical
  let GA : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.2 ≠ 0 ∧ p.1 / p.2 ∈ A then h (WithLp.toLp 2 ![p.1, p.2]) else 0
  have hGA_meas : Measurable GA := by
    have hset_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0 ∧ p.1 / p.2 ∈ A} :=
      (measurable_snd (isOpen_ne (x := (0 : ℝ))).measurableSet).inter
        ((measurable_fst.div measurable_snd) hA)
    exact Measurable.ite hset_meas (hh.comp eucl2ToProd.symm.measurable) measurable_const
  have hstep1_A :
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0} ∩ (φ ⁻¹' A), h x) =
      ∫⁻ t : ℝ, ∫⁻ s : ℝ, GA (s, t) := by
    have hset_meas1 :
        MeasurableSet ({x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0} ∩ (φ ⁻¹' A)) :=
      ((isOpen_ne (x := (0 : ℝ))).preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet.inter (hφ_meas hA)
    have hcomp_GA :
        (fun p : ℝ × ℝ ↦
          ({x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0} ∩ (φ ⁻¹' A)).indicator
            h (eucl2ToProd.symm p)) = GA := by
      ext p
      dsimp only [GA, indicator, φ]
      change ({x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 / x.ofLp 1 ∈ A}).indicator
        h (WithLp.toLp 2 ![p.1, p.2]) =
        if p.2 ≠ 0 ∧ p.1 / p.2 ∈ A then h (WithLp.toLp 2 ![p.1, p.2]) else 0
      by_cases hp : p.2 ≠ 0 ∧ p.1 / p.2 ∈ A
      · rw [ite_eq_left hp, indicator_of_mem]
        exact hp
      · rw [ite_eq_right hp, indicator_of_notMem]
        exact hp
    rw [← lintegral_indicator hset_meas1,
      ← eucl2ToProd_measurePreserving.symm.map_eq,
      eucl2ToProd.symm.measurableEmbedding.lintegral_map,
      hcomp_GA, lintegral_prod_symm GA hGA_meas.aemeasurable]
  have hstep2_A (t : ℝ) (ht : t ≠ 0) :
      (∫⁻ s : ℝ, GA (s, t)) =
      ∫⁻ y in A, h (WithLp.toLp 2 ![t * y, t]) * ENNReal.ofReal |t| := by
    have hmul_meas : MeasurableSet ((fun y : ℝ ↦ t * y) '' A) :=
      (MeasurableEquiv.mulLeft₀ t ht).measurableEmbedding.measurableSet_image.mpr hA
    have hset_eq : (∫⁻ s : ℝ, GA (s, t)) =
        ∫⁻ s in (fun y : ℝ ↦ t * y) '' A, h (WithLp.toLp 2 ![s, t]) := by
      rw [← lintegral_indicator hmul_meas]
      refine lintegral_congr fun s ↦ ?_
      dsimp only [GA, indicator]
      simp only [ne_eq, ht, not_false_eq_true, true_and]
      by_cases hs : s ∈ (fun y : ℝ ↦ t * y) '' A
      · obtain ⟨y, hyA, rfl⟩ := hs
        have hdiv : t * y / t ∈ A := by rwa [mul_div_cancel_left₀ y ht]
        have hmem : t * y ∈ (fun y : ℝ ↦ t * y) '' A := ⟨y, hyA, rfl⟩
        rw [ite_eq_left hdiv, ite_eq_left hmem]
      · have hnotdiv : s / t ∉ A := fun hdiv ↦ hs ⟨s / t, hdiv, mul_div_cancel₀ s ht⟩
        rw [ite_eq_right hnotdiv, ite_eq_right hs]
    rw [hset_eq,
      MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hA
        (f := fun y : ℝ ↦ t * y) (f' := fun _ : ℝ ↦ t)
        (fun y _ ↦ ((hasDerivAt_id y).const_mul t |>.congr_deriv (mul_one t)).hasDerivWithinAt)
        (mul_right_injective₀ ht).injOn]
    refine setLIntegral_congr_fun hA fun y _ ↦ ?_
    rw [mul_comm]
  have hprod_B : Measurable (fun p : ℝ × ℝ ↦
      h (WithLp.toLp 2 ![p.1 * p.2, p.1]) * ENNReal.ofReal |p.1|) := by
    refine (hh.comp ?_).mul (ENNReal.measurable_ofReal.comp (measurable_norm.comp measurable_fst))
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  rw [hstep1_A]
  have hswap_A :
      (∫⁻ t : ℝ, ∫⁻ s : ℝ, GA (s, t)) =
      ∫⁻ t : ℝ, ∫⁻ y in A, h (WithLp.toLp 2 ![t * y, t]) * ENNReal.ofReal |t| := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
    exact hstep2_A t ht
  rw [hswap_A, lintegral_lintegral_swap hprod_B.aemeasurable]

private lemma ratio_isAbsContRealRV_of_measurable_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {f_X : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hX : IsAbsContRandomVec X P f_X) (hf_meas : Measurable f_X)
    (hf_nn : ∀ x, 0 ≤ f_X x) :
    IsAbsContRealRV (fun ω ↦ (X ω).ofLp 0 / (X ω).ofLp 1) P (ratioDensity f_X) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0 / x.ofLp 1
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.div
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable
  have hdens_eq (y : ℝ) : ratioDensity f_X y = ∫ t : ℝ, f_X (WithLp.toLp 2 ![t * y, t]) * |t| :=
    ratioDensity_eq_integral_line hf_meas hf_nn y
  have hprod_B : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (f_X (WithLp.toLp 2 ![p.1 * p.2, p.1]) * |p.1|)) := by
    refine ENNReal.measurable_ofReal.comp
      ((hf_meas.comp ?_).mul (measurable_norm.comp measurable_fst))
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  have hm_slice (y : ℝ) : Measurable (fun t : ℝ ↦ f_X (WithLp.toLp 2 ![t * y, t]) * |t|) := by
    refine (hf_meas.comp ?_).mul measurable_norm
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  have hdens_meas : Measurable (ratioDensity f_X) := by
    rw [funext hdens_eq]
    have hlint_meas : Measurable (fun y : ℝ ↦
        ∫⁻ t : ℝ, ENNReal.ofReal (f_X (WithLp.toLp 2 ![t * y, t]) * |t|)) :=
      hprod_B.lintegral_prod_left
    have heq_lint (y : ℝ) :
        (∫ t : ℝ, f_X (WithLp.toLp 2 ![t * y, t]) * |t|) =
          (∫⁻ t : ℝ, ENNReal.ofReal (f_X (WithLp.toLp 2 ![t * y, t]) * |t|)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun t ↦ mul_nonneg (hf_nn _) (abs_nonneg t))
        (hm_slice y).aestronglyMeasurable
    simp_rw [heq_lint]
    exact hlint_meas.ennreal_toReal
  have hdens_nn (y : ℝ) : 0 ≤ ratioDensity f_X y := by
    rw [hdens_eq y]
    exact integral_nonneg fun t ↦ mul_nonneg (hf_nn _) (abs_nonneg t)
  refine ⟨hφ_meas.aemeasurable.comp_aemeasurable hX.1, hdens_meas.aemeasurable,
    ae_of_all _ hdens_nn, ?_⟩
  have hlint_eq (A : Set ℝ) (hA : MeasurableSet A) :
      (Measure.map (φ ∘ X) P) A =
      ∫⁻ y in A, ∫⁻ t : ℝ, ENNReal.ofReal (f_X (WithLp.toLp 2 ![t * y, t]) * |t|) := by
    calc (Measure.map (φ ∘ X) P) A
        = (P.map X).map φ A := by
            rw [(AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hX.1).symm]
      _ = (volume.withDensity (fun x ↦ ENNReal.ofReal (f_X x))).map φ A := by rw [hX.2.2.2]
      _ = ∫⁻ x in φ ⁻¹' A, ENNReal.ofReal (f_X x) := by
            rw [Measure.map_apply hφ_meas hA, withDensity_apply _ (hφ_meas hA)]
      _ = ∫⁻ y in A, ∫⁻ t : ℝ,
            ENNReal.ofReal (f_X (WithLp.toLp 2 ![t * y, t])) * ENNReal.ofReal |t| :=
            lintegral_ratio_kernel_eq (ENNReal.measurable_ofReal.comp hf_meas) hA
      _ = ∫⁻ y in A, ∫⁻ t : ℝ, ENNReal.ofReal (f_X (WithLp.toLp 2 ![t * y, t]) * |t|) := by
            refine setLIntegral_congr_fun hA fun y _ ↦ lintegral_congr fun t ↦ ?_
            rw [← ENNReal.ofReal_mul (hf_nn _)]
  have htot_lt_top :
      (∫⁻ y : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (f_X (WithLp.toLp 2 ![t * y, t]) * |t|)) < ⊤ := by
    have huniv := hlint_eq univ MeasurableSet.univ
    rw [setLIntegral_univ,
      Measure.map_apply_of_aemeasurable (hφ_meas.aemeasurable.comp_aemeasurable hX.1)
        MeasurableSet.univ,
      preimage_univ, measure_univ] at huniv
    rw [← huniv]
    exact ENNReal.one_lt_top
  have hae_fin : ∀ᵐ y ∂(volume : Measure ℝ),
      (∫⁻ t : ℝ, ENNReal.ofReal (f_X (WithLp.toLp 2 ![t * y, t]) * |t|)) < ⊤ :=
    ae_lt_top hprod_B.lintegral_prod_left htot_lt_top.ne
  ext B hB
  rw [withDensity_apply _ hB]
  change (Measure.map (φ ∘ X) P) B = _
  rw [hlint_eq B hB, ← lintegral_indicator hB, ← lintegral_indicator hB]
  refine lintegral_congr_ae (hae_fin.mono fun y hy_lt ↦ ?_)
  by_cases hyB : y ∈ B
  · simp only [indicator_of_mem hyB]
    rw [hdens_eq y,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun t ↦ mul_nonneg (hf_nn _) (abs_nonneg t))
        (hm_slice y).aestronglyMeasurable,
      ENNReal.ofReal_toReal hy_lt.ne]
  · simp [indicator_of_notMem hyB]

/-- **Example 6.4(ii) (`\label{ratio}`, ratio of random variables, line 820)**:
if `X : Ω → EuclideanSpace ℝ (Fin 2)` is an absolutely continuous random vector with density
`f_X`, then `X₁ / X₂` is an absolutely continuous real random variable with density
`ratioDensity f_X`. -/
theorem ratio_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin 2)} {f_X : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hX : IsAbsContRandomVec X P f_X) :
    IsAbsContRealRV (fun ω ↦ (X ω).ofLp 0 / (X ω).ofLp 1) P (ratioDensity f_X) := by
  obtain ⟨g_X, hg_meas, hg_nn, hg_ae, hgX⟩ := exists_measurable_nonneg_ae_eq_density hX.2
  have hres := ratio_isAbsContRealRV_of_measurable_nonneg ⟨hX.1, hgX⟩ hg_meas hg_nn
  obtain ⟨N, hSN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hg_ae)
  let hN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
  have hhN_meas : Measurable hN := measurable_const.indicator hN_meas
  have hker := lintegral_ratio_kernel_eq hhN_meas MeasurableSet.univ
  have hzero_total :
      (∫⁻ y : ℝ, ∫⁻ t : ℝ, hN (WithLp.toLp 2 ![t * y, t]) * ENNReal.ofReal |t|) = 0 := by
    rw [← setLIntegral_univ, ← hker, preimage_univ, setLIntegral_univ]
    calc (∫⁻ x, hN x) = volume N := by
          rw [lintegral_indicator hN_meas]; simp
      _ = 0 := hN_null
  have hslice_meas : Measurable (fun y : ℝ ↦
      ∫⁻ t : ℝ, hN (WithLp.toLp 2 ![t * y, t]) * ENNReal.ofReal |t|) := by
    refine Measurable.lintegral_prod_left ?_
    refine (hhN_meas.comp ?_).mul
      (ENNReal.measurable_ofReal.comp (measurable_norm.comp measurable_fst))
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  have hy_zero : ∀ᵐ y ∂(volume : Measure ℝ),
      (∫⁻ t : ℝ, hN (WithLp.toLp 2 ![t * y, t]) * ENNReal.ofReal |t|) = 0 :=
    (lintegral_eq_zero_iff' hslice_meas.aemeasurable).mp hzero_total
  let F_y : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun y ↦
    {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 ≠ 0 ∧ x.ofLp 0 / x.ofLp 1 = y}
  have hF_meas (y : ℝ) : MeasurableSet (F_y y) :=
    ((isOpen_ne (x := (0 : ℝ))).preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet.inter
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.div
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable) (measurableSet_singleton y))
  have hfib_null : ∀ᵐ y ∂(volume : Measure ℝ), μHE[1] (N ∩ F_y y) = 0 := by
    filter_upwards [hy_zero] with y hy
    obtain ⟨hψ_lip, hψ_inj, hψ_range, _, hψ_meas⟩ := ratioLine_spec y
    let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t * y, t]
    have ht_meas : Measurable (fun t : ℝ ↦ hN (ψ t) * ENNReal.ofReal |t|) :=
      (hhN_meas.comp hψ_meas).mul (ENNReal.measurable_ofReal.comp measurable_norm)
    have ht_zero : ∀ᵐ t ∂(volume : Measure ℝ), hN (ψ t) * ENNReal.ofReal |t| = 0 :=
      (lintegral_eq_zero_iff' ht_meas.aemeasurable).mp hy
    have ht_ind_zero : ∀ᵐ t ∂(volume : Measure ℝ), hN (ψ t) = 0 := by
      filter_upwards [ht_zero, (volume : Measure ℝ).ae_ne 0] with t ht hne
      rcases mul_eq_zero.mp ht with h0 | h0
      · exact h0
      · exfalso
        have hpos : 0 < ENNReal.ofReal |t| := ENNReal.ofReal_pos.mpr (abs_pos.mpr hne)
        exact hpos.ne' h0
    rw [← Measure.restrict_apply' (hF_meas y), ← lintegral_indicator_one hN_meas]
    calc (∫⁻ x in F_y y, hN x ∂μHE[1])
        = ∫⁻ t in {t : ℝ | t ≠ 0}, hN (ψ t) * ENNReal.ofReal (mJacobian 1 ψ t) := by
            dsimp only [F_y]
            rw [← hψ_range]
            exact parametrizedManifold_lintegral_image_real hψ_lip
              isOpen_ne.measurableSet hψ_inj hhN_meas
      _ = ∫⁻ t in {t : ℝ | t ≠ 0}, 0 :=
            setLIntegral_congr_fun_ae isOpen_ne.measurableSet
              (ht_ind_zero.mono fun t ht _ ↦ by simp [ht])
      _ = 0 := by simp
  have hdens_ae : ratioDensity g_X =ᵐ[volume] ratioDensity f_X := by
    filter_upwards [hfib_null] with y hy
    have hae_fib : g_X =ᵐ[μHE[1].restrict (F_y y)] f_X := by
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' (hF_meas y)]
      exact measure_mono_null (Set.inter_subset_inter_left (F_y y) hSN) hy
    refine integral_congr_ae (hae_fib.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  refine ⟨hres.1, hres.2.1.congr hdens_ae, ?_,
    hres.2.2.2.trans (withDensity_congr_ae (hdens_ae.mono fun y hy ↦ by dsimp only; rw [hy]))⟩
  filter_upwards [hres.2.2.1, hdens_ae] with y hnn hy
  rwa [← hy]

end RatioRV

/-! ### Example 6.4(iii): Reciprocal of a Real Random Variable -/

section ReciprocalRV

/-- Density `f_{1/X}(y) = f_X(1 / y) / y²` (for `y ≠ 0`, and `0` at `y = 0`) of the reciprocal
`1 / X` (`SamplingDistrTheory.tex`, line 828). -/
def reciprocalDensity (f_X : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y = 0 then 0 else f_X y⁻¹ * (1 / y ^ 2)

private lemma reciprocal_isAbsContRealRV_of_measurable_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f_X : ℝ → ℝ}
    (hX : IsAbsContRealRV X P f_X) (hf_meas : Measurable f_X)
    (hf_nn : ∀ t, 0 ≤ f_X t) :
    IsAbsContRealRV (fun ω ↦ (X ω)⁻¹) P (reciprocalDensity f_X) := by
  have hdens_meas : Measurable (reciprocalDensity f_X) := by
    unfold reciprocalDensity
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      ((hf_meas.comp measurable_inv).mul (measurable_const.div (measurable_id.pow_const 2)))
  have hdens_nn (y : ℝ) : 0 ≤ reciprocalDensity f_X y := by
    unfold reciprocalDensity
    split_ifs with hy
    · exact le_rfl
    · exact mul_nonneg (hf_nn _) (one_div_nonneg.mpr (sq_nonneg y))
  refine ⟨measurable_inv.aemeasurable.comp_aemeasurable hX.1, hdens_meas.aemeasurable,
    ae_of_all _ hdens_nn, ?_⟩
  ext B hB
  have hmap_lhs :
      (Measure.map (fun ω ↦ (X ω)⁻¹) P) B =
        ∫⁻ t in Inv.inv ⁻¹' B, ENNReal.ofReal (f_X t) :=
    calc (Measure.map (fun ω ↦ (X ω)⁻¹) P) B
        = Measure.map (Inv.inv ∘ X) P B := rfl
      _ = (P.map X).map Inv.inv B := by
            rw [(AEMeasurable.map_map_of_aemeasurable measurable_inv.aemeasurable hX.1).symm]
      _ = (volume.withDensity (fun t ↦ ENNReal.ofReal (f_X t))).map Inv.inv B := by rw [hX.2.2.2]
      _ = ∫⁻ t in Inv.inv ⁻¹' B, ENNReal.ofReal (f_X t) := by
            rw [Measure.map_apply measurable_inv hB, withDensity_apply _ (measurable_inv hB)]
  rw [hmap_lhs, withDensity_apply _ hB]
  have hpre_ae : (Inv.inv ⁻¹' B : Set ℝ) =ᵐ[volume] ((Inv.inv ⁻¹' B) \ {0}) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
    simp [ht]
  have himg_eq : ((Inv.inv ⁻¹' B) \ {0}) = Inv.inv '' (B \ {0}) := by
    ext t
    simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff, mem_image]
    constructor
    · rintro ⟨htB, ht0⟩
      exact ⟨t⁻¹, ⟨htB, inv_ne_zero ht0⟩, inv_inv t⟩
    · rintro ⟨y, ⟨hyB, hy0⟩, rfl⟩
      exact ⟨by rwa [inv_inv], inv_ne_zero hy0⟩
  have hB_ae : B =ᵐ[volume] (B \ {0}) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy
    simp [hy]
  rw [setLIntegral_congr hpre_ae, himg_eq,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (hB.diff (measurableSet_singleton 0))
      (fun y hy ↦ (hasDerivAt_inv hy.2).hasDerivWithinAt) inv_injective.injOn,
    setLIntegral_congr hB_ae]
  refine setLIntegral_congr_fun (hB.diff (measurableSet_singleton 0)) fun y hy ↦ ?_
  have hy0 : y ≠ 0 := hy.2
  simp only [reciprocalDensity, hy0, ↓reduceIte, abs_neg, abs_inv, abs_pow, sq_abs,
    mul_comm (ENNReal.ofReal ((y ^ 2)⁻¹)), ← ENNReal.ofReal_mul (hf_nn _), one_div]

/-- **Example 6.4(iii) (`\label{ratio}`, reciprocal of a random variable, line 828)**:
if `X : Ω → ℝ` is an absolutely continuous real random variable with density `f_X`
(so `X ≠ 0` almost surely), then `1 / X` is an absolutely continuous real random variable
with density `reciprocalDensity f_X`. -/
theorem reciprocal_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {f_X : ℝ → ℝ}
    (hX : IsAbsContRealRV X P f_X) :
    IsAbsContRealRV (fun ω ↦ (X ω)⁻¹) P (reciprocalDensity f_X) := by
  obtain ⟨g_X, hg_meas, hg_nn, hg_ae, hgX⟩ := exists_measurable_nonneg_ae_eq_density hX.2
  have hres := reciprocal_isAbsContRealRV_of_measurable_nonneg ⟨hX.1, hgX⟩ hg_meas hg_nn
  obtain ⟨N, hSN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hg_ae)
  have himg_null : (volume : Measure ℝ) (Inv.inv '' (N \ {0})) = 0 := by
    rw [← setLIntegral_one,
      MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        (hN_meas.diff (measurableSet_singleton 0))
        (fun t ht ↦ (hasDerivAt_inv ht.2).hasDerivWithinAt) inv_injective.injOn]
    exact setLIntegral_measure_zero _ _ (measure_mono_null sdiff_subset hN_null)
  have hdens_ae : reciprocalDensity g_X =ᵐ[volume] reciprocalDensity f_X := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) himg_null
    by_cases hy0 : y = 0
    · exfalso; exact hy (by simp [reciprocalDensity, hy0])
    · refine ⟨y⁻¹, ⟨hSN fun hgf ↦ hy ?_, inv_ne_zero hy0⟩, inv_inv y⟩
      dsimp only [reciprocalDensity]
      rw [ite_eq_right hy0, ite_eq_right hy0, hgf]
  refine ⟨hres.1, hres.2.1.congr hdens_ae, ?_,
    hres.2.2.2.trans (withDensity_congr_ae (hdens_ae.mono fun y hy ↦ by dsimp only; rw [hy]))⟩
  filter_upwards [hres.2.2.1, hdens_ae] with y hnn hy
  rwa [← hy]

end ReciprocalRV

end Papers.arxiv_2110_01441
