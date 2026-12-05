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

public import Papers.arxiv_2110_01441.GaussianAndChiSquared
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2110_01441.ProductRatioReciprocal
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Chi-Squared, Non-Central Chi-Squared, and Student's t Distributions (Section 6.4)

This module formalizes Section 6.4 (`SamplingDistrTheory.tex`, lines 1033–1104) of Luigi Negro,
*"Sample distribution theory using Coarea Formula"* (`arXiv:2110.01441`), faithfully following the
coarea derivations via Example 6.1 (`normSq_isAbsContRealRV`) and Example 6.4(ii)
(`ratio_isAbsContRealRV` + `ratioDensity_eq_integral_line`):

1. **Central Chi-Squared Distribution (Proposition 6.10(i) `\label{section chi squared}`,
   lines 1044–1060)**:
   * Pointwise evaluation of `normSqDensity (multivariateGaussianPDFReal 0 1)` via spherical
     Hausdorff measure (`normSqDensity_stdGaussian`), yielding `chiSquared_normSq_isAbsContRealRV`
     directly from Example 6.1 (`normSq_isAbsContRealRV`).
2. **Non-Central Chi-Squared Distribution (Proposition 6.10(ii) `\label{section chi squared}`,
   lines 1049–1076)**:
   * Exact spherical reduction of `normSqDensity (multivariateGaussianPDFReal μ 1)` to the unit
     sphere integral (`normSqDensity_gaussian_eq_sphere_integral`), Bessel density
     `noncentralChiSquared_normSq_isAbsContRealRV`, and a.e. identification with `normSqDensity`
     (`normSqDensity_gaussian_ae_eq_noncentralChiSquared`).
3. **Student's t-Distribution (Proposition 6.11, lines 1083–1103)**:
   * Density of `√(Y / k)` for `Y ~ χ²(k)` (`sqrt_chiSquared_div_isAbsContRealRV`).
   * Derivation of `studentT_ratio_isAbsContRealRV` for `T = X / √(Y / k)` directly via
     Example 6.4(ii) (`ratio_isAbsContRealRV` and `ratioDensity_eq_integral_line`) and the Gamma
     substitution `s = t² (y² + k) / 2`.

## Source correspondence

* `SamplingDistrTheory.tex` (Section 6.4, lines 1033–1104:
  Proposition 6.10 `\label{section chi squared}` and Proposition 6.11).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2110_01441

section ChiSquaredAndStudentT

private lemma isProbabilityMeasure_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ] {X : Ω → α} (hX : HasLaw X μ P) :
    IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have h1 := Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ
  rw [preimage_univ, hX.map_eq, measure_univ] at h1
  exact h1.symm

private lemma multivariateGaussianPDFReal_id {k : ℕ}
    (μ x : EuclideanSpace ℝ (Fin k)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ (1 : Matrix (Fin k) (Fin k) ℝ) x =
      (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖x - μ‖ ^ 2 / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have h1inv : (1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, h1inv]
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin (x - μ) = x - μ := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [h1, real_inner_self_eq_norm_sq]

/-- Pointwise evaluation of `normSqDensity` for the standard `k`-dimensional Gaussian density
`multivariateGaussianPDFReal 0 1` (`SamplingDistrTheory.tex`, lines 1058–1060): for every `y > 0`,
`normSqDensity (multivariateGaussianPDFReal 0 1) y = y ^ (k/2 - 1) exp(-y/2) / (2^(k/2) Γ(k/2))`.
-/
theorem normSqDensity_stdGaussian {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    normSqDensity (TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin k))
      (1 : Matrix (Fin k) (Fin k) ℝ)) y =
      if 0 < y then
        y ^ ((k : ℝ) / 2 - 1) * Real.exp (-y / 2) /
          (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))
      else 0 := by
  rw [normSqDensity_def]
  split_ifs with hy
  · have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
    have hconst :
        (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt y),
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 x ∂μHE[k - 1]) =
        (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-y / 2) *
          (Real.sqrt y ^ (k - 1) *
            (2 * Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2))) := by
      have hcongr :
          (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt y),
            TauCeti.Probability.multivariateGaussianPDFReal 0 1 x ∂μHE[k - 1]) =
          ∫ _ in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) (Real.sqrt y),
            ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-y / 2)) ∂μHE[k - 1] := by
        refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
        rw [multivariateGaussianPDFReal_id, sub_zero, mem_sphere_zero_iff_norm.mp hx,
          Real.sq_sqrt hy.le]
      rw [hcongr,
        TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (k - 1) 0 hsqy_pos,
        setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real]
      have hsph := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
        (E := EuclideanSpace ℝ (Fin k))
      rw [finrank_euclideanSpace_fin] at hsph
      rw [hsph, ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [hconst]
    have h2pi : (2 * Real.pi) ^ (-(k : ℝ) / 2) =
        (2 ^ ((k : ℝ) / 2))⁻¹ * (Real.pi ^ ((k : ℝ) / 2))⁻¹ := by
      rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        Real.mul_rpow (by positivity) (by positivity), mul_inv]
    have hpow_y : Real.sqrt y ^ (k - 1) / Real.sqrt y = y ^ ((k : ℝ) / 2 - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
        ← Real.rpow_sub hy, Nat.cast_sub hk, Nat.cast_one]
      congr 1
      ring
    have hpi_ne : Real.pi ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have h2_ne : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hG_ne : Real.Gamma ((k : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hsq_ne : Real.sqrt y ≠ 0 := hsqy_pos.ne'
    rw [h2pi, ← hpow_y]
    field_simp [hpi_ne, h2_ne, hG_ne, hsq_ne]
  · rfl

/-- **Proposition 6.10(i) (`\label{section chi squared}`, central chi-squared distribution,
`SamplingDistrTheory.tex`, line 1047)**: if `1 ≤ k` and `X ~ 𝒩(0, I_k)`, then `‖X‖²` is an
absolutely continuous real random variable with density
`f_{χ²(k)}(y) = y ^ (k / 2 - 1) * exp (-y / 2) / (2 ^ (k / 2) * Γ(k / 2))` for `y > 0`
(and `0` otherwise), proved directly via Example 6.1 (`normSq_isAbsContRealRV`). -/
theorem chiSquared_normSq_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {X : Ω → EuclideanSpace ℝ (Fin k)}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P) :
    IsAbsContRealRV (fun ω ↦ ‖X ω‖ ^ 2) P (fun y ↦
      if 0 < y then
        y ^ ((k : ℝ) / 2 - 1) * Real.exp (-y / 2) / (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2))
      else 0) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw hX
  have hX_ac : IsAbsContRandomVec X P
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin k) (Fin k) ℝ)) :=
    multivariateNormal_isAbsCont_of_posDef Matrix.PosDef.one hX
  have hnormSq := normSq_isAbsContRealRV hk hX_ac
  rwa [funext (normSqDensity_stdGaussian hk)] at hnormSq

/-- Spherical reduction of `normSqDensity` for a non-centered Gaussian `𝒩(μ, I_k)`
(`SamplingDistrTheory.tex`, lines 1063–1065): for every `y > 0`,
`normSqDensity (multivariateGaussianPDFReal μ 1) y =`
`y ^ (k/2 - 1) / (2 * (2π)^(k/2)) * exp (-(y + ‖μ‖²)/2) * ∫_{‖z‖=1} exp ⟪√y • z, μ⟫ dμHE[k-1]`.
-/
theorem normSqDensity_gaussian_eq_sphere_integral {k : ℕ} (hk : 1 ≤ k)
    (μ : EuclideanSpace ℝ (Fin k)) {y : ℝ} (hy : 0 < y) :
    normSqDensity (TauCeti.Probability.multivariateGaussianPDFReal μ
      (1 : Matrix (Fin k) (Fin k) ℝ)) y =
      y ^ ((k : ℝ) / 2 - 1) / (2 * (2 * Real.pi) ^ ((k : ℝ) / 2)) *
        Real.exp (-(y + ‖μ‖ ^ 2) / 2) *
        ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          Real.exp ⟪Real.sqrt y • z, μ⟫ ∂μHE[k - 1] := by
  have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  rw [normSqDensity_def, ite_eq_left hy,
    TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (k - 1) 0 hsqy_pos]
  have hintegrand :
      (∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        TauCeti.Probability.multivariateGaussianPDFReal μ 1 (0 + Real.sqrt y • z) ∂μHE[k - 1]) =
      ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(y + ‖μ‖ ^ 2) / 2)) *
        ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          Real.exp ⟪Real.sqrt y • z, μ⟫ ∂μHE[k - 1] := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun z hz ↦ ?_
    rw [zero_add, multivariateGaussianPDFReal_id]
    have hnz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hnorm_sq : ‖Real.sqrt y • z - μ‖ ^ 2 = y + ‖μ‖ ^ 2 - 2 * ⟪Real.sqrt y • z, μ⟫ := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hsqy_pos.le, hnz, mul_one,
        Real.sq_sqrt hy.le]
      ring
    rw [hnorm_sq, show -(y + ‖μ‖ ^ 2 - 2 * ⟪Real.sqrt y • z, μ⟫) / 2 =
        -(y + ‖μ‖ ^ 2) / 2 + ⟪Real.sqrt y • z, μ⟫ by ring, Real.exp_add, mul_assoc]
  rw [smul_eq_mul, hintegrand]
  have hpow_y : Real.sqrt y ^ (k - 1) / Real.sqrt y = y ^ ((k : ℝ) / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
      ← Real.rpow_sub hy, Nat.cast_sub hk, Nat.cast_one]
    congr 1; ring
  have h2pi : (2 * Real.pi) ^ (-(k : ℝ) / 2) = ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ := by
    rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
  rw [h2pi, ← hpow_y]
  have hsq_ne : Real.sqrt y ≠ 0 := hsqy_pos.ne'
  have h2pi_ne : (2 * Real.pi) ^ ((k : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp [hsq_ne, h2pi_ne]

/-- **Proposition 6.10(ii) (`\label{section chi squared}`, non-central chi-squared distribution,
`SamplingDistrTheory.tex`, line 1052)**: if `1 ≤ k`, `μ ∈ ℝ^k \ {0}`, `λ = ‖μ‖₊² > 0`, and
`X ~ 𝒩(μ, I_k)`, then `‖X‖²` is an absolutely continuous real random variable with Bessel density
`f_{χ²(k, λ)}(y) = (1 / 2) * exp (-(y + λ) / 2) * (y / λ) ^ (k / 4 - 1 / 2) * I_{k/2 - 1}(√(λ y))`
for `y > 0` (and `0` otherwise). -/
theorem noncentralChiSquared_normSq_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {μ : EuclideanSpace ℝ (Fin k)} (hμ : μ ≠ 0)
    {X : Ω → EuclideanSpace ℝ (Fin k)}
    (hX : HasLaw X (multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)) P) :
    let l : ℝ≥0 := ‖μ‖₊ ^ 2
    IsAbsContRealRV (fun ω ↦ ‖X ω‖ ^ 2) P (fun y ↦
      if 0 < y then
        (1 / 2 : ℝ) * Real.exp (-(y + (l : ℝ)) / 2) *
          (y / (l : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) *
          Real.besselI ((k : ℝ) / 2 - 1) (Real.sqrt ((l : ℝ) * y))
      else 0) := by
  intro l
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hl_pos : 0 < l := pow_pos (nnNorm_pos.mpr hμ) 2
  have hlaw_nchi :
      HasLaw (fun ω ↦ ‖X ω‖ ^ 2) (TauCeti.Probability.noncentralChiSquaredMeasure k l) P := by
    simpa using ProbabilityTheory.HasLaw.norm_sq_multivariateGaussian hX
  let f_target : ℝ → ℝ := fun y ↦
    if 0 < y then
      (1 / 2 : ℝ) * Real.exp (-(y + (l : ℝ)) / 2) *
        (y / (l : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) *
        Real.besselI ((k : ℝ) / 2 - 1) (Real.sqrt ((l : ℝ) * y))
    else 0
  have heq_all (y : ℝ) : TauCeti.Probability.noncentralChiSquaredPDFReal k l y = f_target y := by
    by_cases hy : 0 < y
    · simp only [f_target, hy, ↓reduceIte]
      exact TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI hk_pos.le hl_pos hy
    · simp only [f_target, hy, ↓reduceIte]
      exact TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos (not_lt.mp hy)
  have hf_meas : Measurable f_target := by
    have hfun : f_target = TauCeti.Probability.noncentralChiSquaredPDFReal k l :=
      (funext heq_all).symm
    rw [hfun]
    exact TauCeti.Probability.measurable_noncentralChiSquaredPDFReal k l
  refine ⟨hlaw_nchi.aemeasurable, hf_meas.aemeasurable,
    ae_of_all _ fun y ↦ by
      change 0 ≤ f_target y
      rw [← heq_all y]
      exact TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg k l y, ?_⟩
  rw [hlaw_nchi.map_eq, TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity hk_pos l]
  exact withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    rw [TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal, heq_all y])

/-- Connection between Example 6.1 (`normSqDensity`) and Proposition 6.10(ii): for `μ ≠ 0` and
`l = ‖μ‖₊²`, the spherical coarea density `normSqDensity (multivariateGaussianPDFReal μ 1)` agrees
Lebesgue-a.e. with the non-central chi-squared Bessel density. -/
theorem normSqDensity_gaussian_ae_eq_noncentralChiSquared {k : ℕ} (hk : 1 ≤ k)
    {μ : EuclideanSpace ℝ (Fin k)} (hμ : μ ≠ 0) :
    let l : ℝ≥0 := ‖μ‖₊ ^ 2
    normSqDensity (TauCeti.Probability.multivariateGaussianPDFReal μ
      (1 : Matrix (Fin k) (Fin k) ℝ)) =ᵐ[volume] fun y ↦
      if 0 < y then
        (1 / 2 : ℝ) * Real.exp (-(y + (l : ℝ)) / 2) *
          (y / (l : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) *
          Real.besselI ((k : ℝ) / 2 - 1) (Real.sqrt ((l : ℝ) * y))
      else 0 := by
  intro l
  let P : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)
  have hX : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h1 := normSq_isAbsContRealRV hk (multivariateNormal_isAbsCont_of_posDef Matrix.PosDef.one hX)
  have h2 := noncentralChiSquared_normSq_isAbsContRealRV hk hμ hX
  exact h1.2.ae_eq h2.2

/-- Intermediate density in Proposition 6.11 (`SamplingDistrTheory.tex`, line 1092): if `1 ≤ k`
and `Y ~ χ²(k)`, then `S = √(Y / k)` is an absolutely continuous real random variable with density
`f_S(t) = (2 * k ^ (k / 2) / (2 ^ (k / 2) * Γ(k / 2))) * t ^ (k - 1) * exp (-k * t ^ 2 / 2)` for
`t > 0` (and `0` for `t ≤ 0`). -/
theorem sqrt_chiSquared_div_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (hk : 1 ≤ k) {Y : Ω → ℝ}
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) P) :
    IsAbsContRealRV (fun ω ↦ Real.sqrt (Y ω / k)) P (fun t ↦
      if 0 < t then
        (2 * (k : ℝ) ^ ((k : ℝ) / 2)) / (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
          t ^ (k - 1) * Real.exp (-(k : ℝ) * t ^ 2 / 2)
      else 0) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  let fS : ℝ → ℝ := fun t ↦
    if 0 < t then
      (2 * (k : ℝ) ^ ((k : ℝ) / 2)) / (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
        t ^ (k - 1) * Real.exp (-(k : ℝ) * t ^ 2 / 2)
    else 0
  have hfS_meas : Measurable fS := by
    refine Measurable.ite isOpen_Ioi.measurableSet ?_ measurable_const
    exact ((measurable_const.mul (measurable_id.pow_const (k - 1))).mul
      (Real.measurable_exp.comp (((measurable_const.mul (measurable_id.pow_const 2)).div_const 2))))
  have hfS_nn : ∀ t, 0 ≤ fS t := fun t ↦ by
    dsimp only [fS]; split_ifs with ht
    · have hG : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    · exact le_rfl
  have hphi_meas : Measurable (fun u : ℝ ↦ Real.sqrt (u / k)) :=
    Real.continuous_sqrt.measurable.comp (measurable_id.div_const _)
  refine ⟨hphi_meas.aemeasurable.comp_aemeasurable hY.aemeasurable, hfS_meas.aemeasurable,
    ae_of_all _ hfS_nn, ?_⟩
  have hmap_comp : Measure.map (fun ω ↦ Real.sqrt (Y ω / k)) P =
      (TauCeti.Probability.chiSquaredMeasure k).map (fun u : ℝ ↦ Real.sqrt (u / k)) := by
    rw [show (fun ω ↦ Real.sqrt (Y ω / k)) = (fun u : ℝ ↦ Real.sqrt (u / k)) ∘ Y from rfl,
      ← hphi_meas.aemeasurable.map_map_of_aemeasurable hY.aemeasurable, hY.map_eq]
  rw [hmap_comp, TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk_pos]
  ext B hB
  rw [Measure.map_apply hphi_meas hB, withDensity_apply _ (hB.preimage hphi_meas),
    withDensity_apply _ hB]
  let ψ : ℝ → ℝ := fun t ↦ (k : ℝ) * t ^ 2
  have hψ_im : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; dsimp only [ψ]; positivity
    · intro hu
      refine ⟨Real.sqrt (u / k), Real.sqrt_pos.mpr (div_pos hu hk_pos), ?_⟩
      dsimp only [ψ]
      rw [Real.sq_sqrt (div_nonneg hu.le hk_pos.le), mul_div_cancel₀ _ hk_pos.ne']
  have hψ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (2 * (k : ℝ) * t) (Ioi 0) t := by
    intro t _
    have h1 := ((hasDerivAt_pow 2 t).const_mul (k : ℝ)).hasDerivWithinAt (s := Ioi 0)
    convert h1 using 1; ring
  have hψ_inj : InjOn ψ (Ioi (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    dsimp only [ψ] at hEq
    have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ hk_pos.ne' hEq
    nlinarith [mem_Ioi.mp ht₁, mem_Ioi.mp ht₂]
  have hzero_nonpos :
      (∫⁻ u in (fun u : ℝ ↦ Real.sqrt (u / k)) ⁻¹' B,
        TauCeti.Probability.chiSquaredPDF k u) =
      ∫⁻ u in Ioi (0 : ℝ),
        ((fun u : ℝ ↦ Real.sqrt (u / k)) ⁻¹' B).indicator
          (TauCeti.Probability.chiSquaredPDF k) u := by
    rw [← lintegral_indicator (hB.preimage hphi_meas),
      ← lintegral_indicator isOpen_Ioi.measurableSet]
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.mpr hlt.le)]
      by_cases huB : u ∈ (fun u : ℝ ↦ Real.sqrt (u / k)) ⁻¹' B
      · rw [indicator_of_mem huB, TauCeti.Probability.chiSquaredPDF_eq_ofReal,
          TauCeti.Probability.chiSquaredPDFReal_of_neg hlt, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem huB]
    · rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hgt)]
  rw [hzero_nonpos, ← hψ_im,
    lintegral_image_eq_lintegral_abs_deriv_mul isOpen_Ioi.measurableSet hψ_deriv hψ_inj]
  rw [← lintegral_indicator hB, ← lintegral_indicator isOpen_Ioi.measurableSet]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : 0 < t
  · have ht_mem : t ∈ Ioi (0 : ℝ) := ht
    rw [indicator_of_mem ht_mem]
    have hphi_ψ : Real.sqrt (ψ t / k) = t := by
      dsimp only [ψ]
      rw [mul_div_cancel_left₀ _ hk_pos.ne', Real.sqrt_sq ht.le]
    by_cases htB : t ∈ B
    · have hψB : ψ t ∈ (fun u : ℝ ↦ Real.sqrt (u / k)) ⁻¹' B := by
        simpa only [mem_preimage, hphi_ψ] using htB
      rw [indicator_of_mem htB, indicator_of_mem hψB,
        TauCeti.Probability.chiSquaredPDF_eq_ofReal,
        TauCeti.Probability.chiSquaredPDFReal_of_nonneg
          (show 0 ≤ ψ t by dsimp only [ψ]; positivity),
        abs_of_pos (show 0 < 2 * (k : ℝ) * t by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [fS, ψ]
      rw [ite_eq_left ht]
      have hpow : ((k : ℝ) * t ^ 2) ^ ((k : ℝ) / 2 - 1) * (2 * (k : ℝ) * t) =
          2 * (k : ℝ) ^ ((k : ℝ) / 2) * t ^ (k - 1) := by
        rw [Real.mul_rpow hk_pos.le (sq_nonneg t), ← Real.rpow_natCast t 2,
          ← Real.rpow_mul ht.le]
        have hk_pow : (k : ℝ) ^ ((k : ℝ) / 2 - 1) * (k : ℝ) = (k : ℝ) ^ ((k : ℝ) / 2) := by
          conv_lhs => rhs; rw [← Real.rpow_one (k : ℝ)]
          rw [← Real.rpow_add hk_pos]; congr 1; ring
        have ht_pow : t ^ (2 * ((k : ℝ) / 2 - 1)) * t = t ^ (k - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]
          congr 1; ring
        calc (k : ℝ) ^ ((k : ℝ) / 2 - 1) * t ^ ((2 : ℕ) * ((k : ℝ) / 2 - 1)) *
              (2 * (k : ℝ) * t)
            = 2 * ((k : ℝ) ^ ((k : ℝ) / 2 - 1) * (k : ℝ)) *
                (t ^ (2 * ((k : ℝ) / 2 - 1)) * t) := by push_cast; ring
          _ = 2 * (k : ℝ) ^ ((k : ℝ) / 2) * t ^ (k - 1) := by rw [hk_pow, ht_pow]
      have hexp_eq : Real.exp (-((k : ℝ) * t ^ 2) / 2) = Real.exp (-(k : ℝ) * t ^ 2 / 2) := by
        congr 1; ring
      rw [hexp_eq]
      calc 2 * (k : ℝ) * t *
            (((k : ℝ) * t ^ 2) ^ ((k : ℝ) / 2 - 1) * Real.exp (-(k : ℝ) * t ^ 2 / 2) /
              (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)))
          = (((k : ℝ) * t ^ 2) ^ ((k : ℝ) / 2 - 1) * (2 * (k : ℝ) * t)) *
              Real.exp (-(k : ℝ) * t ^ 2 / 2) /
              (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) := by ring
        _ = (2 * (k : ℝ) ^ ((k : ℝ) / 2) * t ^ (k - 1)) * Real.exp (-(k : ℝ) * t ^ 2 / 2) /
              (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) := by rw [hpow]
        _ = 2 * (k : ℝ) ^ ((k : ℝ) / 2) / (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
              t ^ (k - 1) * Real.exp (-(k : ℝ) * t ^ 2 / 2) := by ring
    · have hψB : ψ t ∉ (fun u : ℝ ↦ Real.sqrt (u / k)) ⁻¹' B := by
        simpa only [mem_preimage, hphi_ψ] using htB
      rw [indicator_of_notMem htB, indicator_of_notMem hψB, mul_zero]
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    by_cases htB : t ∈ B
    · rw [indicator_of_mem htB]; dsimp only [fS]; simp [ht]
    · rw [indicator_of_notMem htB]

private lemma studentT_integral_eval {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    (∫ t : ℝ, gaussianPDFReal 0 1 (t * y) *
      (if 0 < t then
        (2 * (k : ℝ) ^ ((k : ℝ) / 2)) / (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
          t ^ (k - 1) * Real.exp (-(k : ℝ) * t ^ 2 / 2)
      else 0) * |t|) =
      TauCeti.Probability.studentTPDFReal k y := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  let c : ℝ :=
    (2 * (k : ℝ) ^ ((k : ℝ) / 2)) /
      (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) * Real.sqrt (2 * Real.pi))
  let r : ℝ := (y ^ 2 + k) / 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hzero_nonpos :
      (∫ t : ℝ, gaussianPDFReal 0 1 (t * y) *
        (if 0 < t then
          (2 * (k : ℝ) ^ ((k : ℝ) / 2)) / (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
            t ^ (k - 1) * Real.exp (-(k : ℝ) * t ^ 2 / 2)
        else 0) * |t|) =
      ∫ t in Ioi (0 : ℝ),
        (c / 2) * ((2 * t ^ ((2 : ℝ) - 1)) *
          ((t ^ (2 : ℝ)) ^ (((k : ℝ) + 1) / 2 - 1) * Real.exp (-(r * t ^ (2 : ℝ))))) := by
    rw [← integral_indicator isOpen_Ioi.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
      dsimp only
      rw [ite_eq_left ht, abs_of_pos ht, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have ht_sq : t ^ (2 : ℝ) = t ^ 2 := Real.rpow_two t
      have ht_pow : t ^ ((2 : ℝ) - 1) * (t ^ (2 : ℝ)) ^ (((k : ℝ) + 1) / 2 - 1) =
          t ^ (k - 1) * t := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← Real.rpow_mul ht.le,
          show 2 * (((k : ℝ) + 1) / 2 - 1) = (k : ℝ) - 1 by ring,
          ← Nat.cast_one, ← Nat.cast_sub hk, Real.rpow_natCast]
        ring
      have hexp : Real.exp (-(t * y) ^ 2 / 2) * Real.exp (-(k : ℝ) * t ^ 2 / 2) =
          Real.exp (-(r * t ^ 2)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
      have ht_pow' : t ^ ((2 : ℝ) - 1) * (t ^ 2) ^ (((k : ℝ) + 1) / 2 - 1) =
          t ^ (k - 1) * t := by
        simpa [ht_sq] using ht_pow
      dsimp only [c]
      rw [ht_sq]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t * y) ^ 2 / 2) *
            (2 * (k : ℝ) ^ ((k : ℝ) / 2) / (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
              t ^ (k - 1) * Real.exp (-(k : ℝ) * t ^ 2 / 2)) * t
          = 2 * (k : ℝ) ^ ((k : ℝ) / 2) /
              (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) * Real.sqrt (2 * Real.pi)) *
              (t ^ (k - 1) * t) *
              (Real.exp (-(t * y) ^ 2 / 2) * Real.exp (-(k : ℝ) * t ^ 2 / 2)) := by
                ring
        _ = 2 * (k : ℝ) ^ ((k : ℝ) / 2) /
              (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) * Real.sqrt (2 * Real.pi)) / 2 *
              (2 * (t ^ ((2 : ℝ) - 1) * (t ^ 2) ^ (((k : ℝ) + 1) / 2 - 1)) *
                Real.exp (-(r * t ^ 2))) := by
              rw [hexp, ht_pow']; ring
        _ = _ := by ring
    · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
      dsimp only
      rw [ite_eq_right ht, mul_zero, zero_mul]
  rw [hzero_nonpos, integral_const_mul]
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos (p := (2 : ℝ)) (by norm_num)
    (g := fun s : ℝ ↦ s ^ (((k : ℝ) + 1) / 2 - 1) * Real.exp (-(r * s)))
  simp only [smul_eq_mul] at hsub
  rw [hsub, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr_pos,
    TauCeti.Probability.studentTPDFReal_of_pos hk_pos]
  have h1r : (1 / r) ^ (((k : ℝ) + 1) / 2) =
      2 ^ (((k : ℝ) + 1) / 2) * (k : ℝ) ^ (-(((k : ℝ) + 1) / 2)) *
        (1 + y ^ 2 / k) ^ (-(((k : ℝ) + 1) / 2)) := by
    have hfactor : y ^ 2 + (k : ℝ) = (k : ℝ) * (1 + y ^ 2 / k) := by
      field_simp [hk_pos.ne']; ring
    have h1r_eq : 1 / r = 2 * ((k : ℝ) * (1 + y ^ 2 / k))⁻¹ := by
      dsimp only [r]; rw [hfactor]; field_simp [hk_pos.ne']
    rw [h1r_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), Real.mul_rpow hk_pos.le (by positivity), mul_inv,
      ← Real.rpow_neg hk_pos.le, ← Real.rpow_neg (by positivity), mul_assoc]
  rw [h1r]
  have h2pow : (2 : ℝ) ^ (((k : ℝ) + 1) / 2) = 2 ^ ((k : ℝ) / 2) * Real.sqrt 2 := by
    rw [show ((k : ℝ) + 1) / 2 = (k : ℝ) / 2 + 1 / 2 by ring,
      Real.rpow_add two_pos, Real.sqrt_eq_rpow]
  have hkpow : (k : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) ^ (-(((k : ℝ) + 1) / 2)) =
      (Real.sqrt k)⁻¹ := by
    rw [← Real.rpow_add hk_pos, show (k : ℝ) / 2 + -(((k : ℝ) + 1) / 2) = -(1 / 2) by ring,
      Real.rpow_neg hk_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by positivity) Real.pi
  have hsqrtkpi : Real.sqrt ((k : ℝ) * Real.pi) = Real.sqrt k * Real.sqrt Real.pi :=
    Real.sqrt_mul hk_pos.le Real.pi
  have h2_ne : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG_ne : Real.Gamma ((k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  dsimp only [c]
  rw [h2pow, hsqrt2pi, hsqrtkpi]
  calc 2 * (k : ℝ) ^ ((k : ℝ) / 2) /
        (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) * (Real.sqrt 2 * Real.sqrt Real.pi)) / 2 *
        (2 ^ ((k : ℝ) / 2) * Real.sqrt 2 * (k : ℝ) ^ (-(((k : ℝ) + 1) / 2)) *
          (1 + y ^ 2 / k) ^ (-(((k : ℝ) + 1) / 2)) * Real.Gamma (((k : ℝ) + 1) / 2))
      = ((k : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) ^ (-(((k : ℝ) + 1) / 2))) *
          (Real.Gamma (((k : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) / 2))) *
          (1 + y ^ 2 / k) ^ (-(((k : ℝ) + 1) / 2)) := by
            field_simp [h2_ne, hs2_ne, hspi_ne, hG_ne]
    _ = Real.Gamma (((k : ℝ) + 1) / 2) /
          (Real.sqrt k * Real.sqrt Real.pi * Real.Gamma ((k : ℝ) / 2)) *
          (1 + y ^ 2 / k) ^ (-(((k : ℝ) + 1) / 2)) := by
            rw [hkpow]; field_simp [hsk_ne, hspi_ne, hG_ne]

/-- **Proposition 6.11 (Student's t-Distribution, `SamplingDistrTheory.tex`, line 1086)**:
if `1 ≤ k` and `X, Y : Ω → ℝ` are independent with `X ~ 𝒩(0, 1)` and `Y ~ χ²(k)`, then
`T = X / √(Y / k)` is an absolutely continuous real random variable with Student's t density
`f_T(y) = Γ((k + 1) / 2) / (√(k * π) * Γ(k / 2)) * (1 + y ^ 2 / k) ^ (-(k + 1) / 2)`,
proved directly via `sqrt_chiSquared_div_isAbsContRealRV` and Example 6.4(ii)
(`ratio_isAbsContRealRV` + `ratioDensity_eq_integral_line`). -/
theorem studentT_ratio_isAbsContRealRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {X Y : Ω → ℝ} (hind : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure k) P) :
    IsAbsContRealRV (fun ω ↦ X ω / Real.sqrt (Y ω / k)) P
      (TauCeti.Probability.studentTPDFReal k) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw hX
  let fS : ℝ → ℝ := fun t ↦
    if 0 < t then
      (2 * (k : ℝ) ^ ((k : ℝ) / 2)) / (2 ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
        t ^ (k - 1) * Real.exp (-(k : ℝ) * t ^ 2 / 2)
    else 0
  have hX_ac : IsAbsContRealRV X P (gaussianPDFReal 0 1) := by
    refine ⟨hX.aemeasurable, (measurable_gaussianPDFReal 0 1).aemeasurable,
      ae_of_all _ fun t ↦ gaussianPDFReal_nonneg 0 1 t, ?_⟩
    rw [hX.map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hS_ac : IsAbsContRealRV (fun ω ↦ Real.sqrt (Y ω / k)) P fS :=
    sqrt_chiSquared_div_isAbsContRealRV hk hY
  have hind_XS : IndepFun X (fun ω ↦ Real.sqrt (Y ω / k)) P :=
    hind.comp measurable_id (Real.continuous_sqrt.measurable.comp (measurable_id.div_const _))
  let Z : Fin 2 → Ω → ℝ := ![X, fun ω ↦ Real.sqrt (Y ω / k)]
  let fZ : Fin 2 → ℝ → ℝ := ![gaussianPDFReal 0 1, fS]
  have hZ_indep : iIndepFun Z P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS_eq : S = ({0, 1} : Finset (Fin 2)) := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS_eq]
      simpa [Z] using
        hind_XS.measure_inter_preimage_eq_mul (sets 0) (sets 1) (hsets 0 h0) (hsets 1 h1)
    · have hS_eq : S = ({0} : Finset (Fin 2)) := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS_eq]; simp
    · have hS_eq : S = ({1} : Finset (Fin 2)) := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS_eq]; simp
    · have hS_eq : S = ∅ := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [hS_eq]; simp
  have hZ_ac : ∀ i : Fin 2, IsAbsContRealRV (Z i) P (fZ i) := fun i ↦ by
    fin_cases i
    · simpa [Z, fZ] using hX_ac
    · simpa [Z, fZ] using hS_ac
  have hvec_ac := isAbsContRandomVec_of_iIndepFun hZ_indep hZ_ac
  have hratio := ratio_isAbsContRealRV hvec_ac
  have hfprod_meas :
      Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, fZ i (x.ofLp i)) := by
    refine Finset.measurable_fun_prod Finset.univ fun i _ ↦ ?_
    fin_cases i
    · change Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ gaussianPDFReal 0 1 (x.ofLp 0))
      exact (measurable_gaussianPDFReal 0 1).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable
    · have hfS_meas : Measurable fS := by
        refine Measurable.ite isOpen_Ioi.measurableSet ?_ measurable_const
        exact ((measurable_const.mul (measurable_id.pow_const (k - 1))).mul
          (Real.measurable_exp.comp
            ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)))
      change Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ fS (x.ofLp 1))
      exact hfS_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable
  have hfprod_nn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ ∏ i : Fin 2, fZ i (x.ofLp i) := fun x ↦
    Finset.prod_nonneg fun i _ ↦ by
      fin_cases i
      · exact gaussianPDFReal_nonneg 0 1 _
      · change 0 ≤ fS (x.ofLp 1)
        dsimp only [fS]; split_ifs with ht
        · have hG : 0 < Real.Gamma ((k : ℝ) / 2) :=
            Real.Gamma_pos_of_pos (by positivity)
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
          positivity
        · exact le_rfl
  have hdens_eq : ratioDensity (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, fZ i (x.ofLp i)) =
      TauCeti.Probability.studentTPDFReal k := by
    ext y
    rw [ratioDensity_eq_integral_line hfprod_meas hfprod_nn y]
    have hprod_fin2 (t : ℝ) :
        (∏ i : Fin 2, fZ i ((WithLp.toLp 2 ![t * y, t]).ofLp i)) =
          gaussianPDFReal 0 1 (t * y) * fS t := by
      rw [Fin.prod_univ_two]; rfl
    simp_rw [hprod_fin2]
    exact studentT_integral_eval hk y
  have hfun_eq :
      (fun ω ↦ ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 ↦ Z i ω)).ofLp 0 /
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 ↦ Z i ω)).ofLp 1) =
      fun ω ↦ X ω / Real.sqrt (Y ω / k) := rfl
  rwa [hfun_eq, hdens_eq] at hratio

end ChiSquaredAndStudentT

end Papers.arxiv_2110_01441
