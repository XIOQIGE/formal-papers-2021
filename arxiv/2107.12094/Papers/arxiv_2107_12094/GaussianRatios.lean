module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.LogConcavity
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2107_12094.ConditionalExamples
public import Papers.arxiv_2107_12094.Defs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2107_12094.OligopolyODEUniqueness
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Gaussian Ratio Helpers and Oligopoly Barrier Functions (`arXiv:2107.12094`)

Develops the Gaussian CDF/PDF and Mills-ratio calculus together with the variance-normalized
Glosten-style auxiliary functions `oliGaussAuxMinus` and `oliGaussAuxPlus` and the MVT barrier
comparison (`oliGauss_odeSol_bounds`) used to verify Remark 2.13 (`\label{rem:normal2}`) and
Remark 2.20 (`\label{rem:normaoli}`, `July26.tex:1281-1343`, repaired with `vY = vS + γc^2 * vM`)
in `Papers/arxiv-2107.12094/GaussianSpecialization.lean`.
-/

public section

namespace Papers.arxiv_2107_12094

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

section GaussianRatioHelpers

/-- Standard normal CDF-to-PDF ratio `(Φ / φ)(z)`. -/
noncomputable def gaussianRatioPhi (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z / gaussianPDFReal 0 1 z

/-- Defining formula for `gaussianRatioPhi`. -/
theorem gaussianRatioPhi_def (z : ℝ) :
    gaussianRatioPhi z = cdf (gaussianReal 0 1) z / gaussianPDFReal 0 1 z := by
  rfl

/-- Standard normal CDF-to-PDF ratio expressed via Mills' ratio:
`(Φ / φ)(z) = millsRatio (-z)`. -/
@[simp]
theorem gaussianRatioPhi_eq_millsRatio (z : ℝ) : gaussianRatioPhi z = millsRatio (-z) := by
  have hcdf : cdf (gaussianReal 0 1) z = gaussianQ (-z) := by
    rw [gaussianQ_eq_cdf_neg, neg_neg]
  rw [gaussianRatioPhi_def, hcdf, ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 z,
    ← millsRatio_def]

/-- Value of `(Φ / φ)(0)` at the origin: `√(π / 2)`. -/
theorem gaussianRatioPhi_zero : gaussianRatioPhi 0 = Real.sqrt (Real.pi / 2) := by
  rw [gaussianRatioPhi_eq_millsRatio, neg_zero, millsRatio_zero]

/-- Derivative of `gaussianRatioPhi`: `(Φ / φ)'(z) = 1 + z * (Φ / φ)(z)`. -/
theorem hasDerivAt_gaussianRatioPhi (z : ℝ) :
    HasDerivAt gaussianRatioPhi (1 + z * gaussianRatioPhi z) z := by
  rw [show gaussianRatioPhi = fun u ↦ millsRatio (-u) from funext gaussianRatioPhi_eq_millsRatio]
  exact ((hasDerivAt_millsRatio (-z)).comp z (hasDerivAt_id z).neg).congr_deriv (by
    dsimp only; ring)

/-- Pointwise `deriv` formula for `gaussianRatioPhi`. -/
theorem deriv_gaussianRatioPhi (z : ℝ) :
    deriv gaussianRatioPhi z = 1 + z * millsRatio (-z) := by
  rw [(hasDerivAt_gaussianRatioPhi z).deriv, gaussianRatioPhi_eq_millsRatio]

/-- `(Φ / φ)'(z) > 0` for all `z : ℝ`. -/
theorem deriv_gaussianRatioPhi_pos (z : ℝ) : 0 < deriv gaussianRatioPhi z := by
  rw [deriv_gaussianRatioPhi]
  linarith [mul_millsRatio_lt_one (-z)]

/-- Value of `(Φ / φ)'(0)` at the origin: `1`. -/
theorem deriv_gaussianRatioPhi_zero : deriv gaussianRatioPhi 0 = 1 := by
  rw [deriv_gaussianRatioPhi, zero_mul, add_zero]

/-- `deriv gaussianRatioPhi` is strictly increasing globally on `ℝ`. -/
theorem strictMono_deriv_gaussianRatioPhi : StrictMono (deriv gaussianRatioPhi) := by
  let ψ : ℝ → ℝ := fun x ↦ 1 - x * millsRatio x
  have hψ_anti : StrictAnti ψ := by
    have hneg_mono : StrictMono (fun x ↦ -ψ x) := by
      refine strictMono_of_hasDerivAt_pos (f' := fun x ↦ (1 + x ^ 2) * millsRatio x - x)
        (fun x ↦ ?_) (fun x ↦ ?_)
      · exact (((hasDerivAt_id' x).mul (hasDerivAt_millsRatio x)).const_sub 1).neg.congr_deriv
          (by ring)
      · have hx := div_add_one_lt_millsRatio x
        have hden : (0 : ℝ) < x ^ 2 + 1 := by positivity
        rw [div_lt_iff₀ hden] at hx
        linarith
    exact fun _ _ hxy ↦ neg_lt_neg_iff.mp (hneg_mono hxy)
  intro z₁ z₂ hlt
  rw [deriv_gaussianRatioPhi z₁, deriv_gaussianRatioPhi z₂]
  have h1 := hψ_anti (neg_lt_neg hlt)
  dsimp only [ψ] at h1
  linarith

/-- Continuity of `deriv gaussianRatioPhi`. -/
theorem continuous_deriv_gaussianRatioPhi : Continuous (deriv gaussianRatioPhi) := by
  rw [show deriv gaussianRatioPhi = fun z ↦ 1 + z * millsRatio (-z) from
    funext deriv_gaussianRatioPhi]
  exact continuous_const.add (continuous_id.mul (continuous_millsRatio.comp continuous_neg))

/-- Asymptotic limit `(Φ / φ)'(z) → 0` as `z → -∞`. -/
theorem tendsto_deriv_gaussianRatioPhi_atBot :
    Tendsto (deriv gaussianRatioPhi) atBot (𝓝 0) := by
  have ht : Tendsto (fun z : ℝ ↦ 1 - (-z) * millsRatio (-z)) atBot (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_mul_millsRatio_atTop.comp tendsto_neg_atBot_atTop)
  rw [sub_self] at ht
  exact ht.congr fun z ↦ by rw [deriv_gaussianRatioPhi]; ring

/-- Derivative of `φ / Φ`: `(φ / Φ)'(z) = logGaussianQSecondDeriv (-z)`. -/
theorem hasDerivAt_gaussianPDFReal_div_cdf (z : ℝ) :
    HasDerivAt (fun u ↦ gaussianPDFReal 0 1 u / cdf (gaussianReal 0 1) u)
      (logGaussianQSecondDeriv (-z)) z := by
  have heq : (fun u ↦ gaussianPDFReal 0 1 u / cdf (gaussianReal 0 1) u) =
      fun u ↦ -logGaussianQDeriv (-u) := funext fun u ↦ by
    have hcdf : cdf (gaussianReal 0 1) u = gaussianQ (-u) := by
      rw [gaussianQ_eq_cdf_neg, neg_neg]
    rw [logGaussianQDeriv_def, hcdf, ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 u]
    ring
  rw [heq]
  exact (((hasDerivAt_logGaussianQDeriv (-z)).comp z (hasDerivAt_id z).neg).fun_neg).congr_deriv
    (by ring)

/-- Global enclosure `-1 < (φ / Φ)'(z) < 0` for all `z : ℝ`. -/
theorem deriv_gaussianPDFReal_div_cdf_mem_Ioo (z : ℝ) :
    deriv (fun u ↦ gaussianPDFReal 0 1 u / cdf (gaussianReal 0 1) u) z ∈ Set.Ioo (-1) 0 := by
  rw [(hasDerivAt_gaussianPDFReal_div_cdf z).deriv]
  exact ⟨neg_one_lt_logGaussianQSecondDeriv (-z), logGaussianQSecondDeriv_neg (-z)⟩

/-- Nondegeneracy of the effective Gaussian variance `vS + γc^2 * vM` whenever `vS ≠ 0`. -/
theorem effVariance_gaussian_ne_zero {vM vS : ℝ≥0} (hvS : vS ≠ 0) (γc : ℝ) :
    vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM ≠ 0 := by
  rw [← NNReal.coe_ne_zero]
  have hvS_pos : (0 : ℝ) < (vS : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvS)
  have hvM_nn : (0 : ℝ) ≤ γc ^ 2 * (vM : ℝ) := mul_nonneg (sq_nonneg γc) (NNReal.coe_nonneg vM)
  change (vS : ℝ) + γc ^ 2 * (vM : ℝ) ≠ 0
  linarith

private lemma inv_millsRatio_sub_bounds {t : ℝ} (ht : 0 < t) :
    0 < (millsRatio t)⁻¹ - t ∧ (millsRatio t)⁻¹ - t < t⁻¹ := by
  have hm_pos := millsRatio_pos t
  have h1 := mul_millsRatio_lt_one t
  have hlow : t < (millsRatio t)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hm_pos]
    exact h1
  have h2 := div_add_one_lt_millsRatio t
  have hden : 0 < t ^ 2 + 1 := by positivity
  rw [div_lt_iff₀ hden] at h2
  have hrec : (millsRatio t)⁻¹ < t + t⁻¹ := by
    rw [inv_eq_one_div, div_lt_iff₀ hm_pos]
    have hmul : (t + t⁻¹) * millsRatio t = (millsRatio t * (t ^ 2 + 1)) / t := by
      field_simp [ht.ne']
    rw [hmul, lt_div_iff₀ ht, one_mul]
    exact h2
  exact ⟨sub_pos.mpr hlow, by linarith⟩

private lemma logGaussianQSecondDeriv_mul_millsRatio (w : ℝ) :
    logGaussianQSecondDeriv w * millsRatio w = w - (millsRatio w)⁻¹ := by
  have hφ : gaussianPDFReal 0 1 w ≠ 0 := (gaussianPDFReal_pos 0 1 w one_ne_zero).ne'
  have hQ : gaussianQ w ≠ 0 := gaussianQ_ne_zero w
  rw [logGaussianQSecondDeriv_def, millsRatio_def]
  field_simp [hφ, hQ]

/-- Effective Gaussian CDF in terms of the standard normal CDF. -/
theorem effCDF_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    effCDF (gaussianPDFReal m v) y = cdf (gaussianReal 0 1) ((y - m) / Real.sqrt (v : ℝ)) := by
  rw [effCDF_def, TauCeti.Probability.integral_Iic_gaussianPDFReal m hv y,
    ← TauCeti.Probability.cdf_gaussianReal_eq m hv y,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv y]

/-- Effective Gaussian CDF in terms of `gaussianQ`. -/
theorem effCDF_gaussianPDFReal_eq_gaussianQ (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    effCDF (gaussianPDFReal m v) y = gaussianQ (-((y - m) / Real.sqrt (v : ℝ))) := by
  rw [effCDF_gaussianPDFReal m hv y, gaussianQ_eq_cdf_neg, neg_neg]

/-- Effective Gaussian survival function in terms of `gaussianQ`. -/
theorem effSurvival_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    effSurvival (gaussianPDFReal m v) y = gaussianQ ((y - m) / Real.sqrt (v : ℝ)) := by
  rw [effSurvival_def, TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf m hv y,
    gaussianQ_eq_cdf_neg]
  congr 1; ring

private lemma gaussianPDFReal_scaled_neg (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianPDFReal m v y =
      gaussianPDFReal 0 1 (-((y - m) / Real.sqrt (v : ℝ))) / Real.sqrt (v : ℝ) := by
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v y,
    TauCeti.Probability.gaussianPDFReal_zero_neg 1 ((y - m) / Real.sqrt (v : ℝ))]

/-- Ratio `(F / f)(y)` for a nondegenerate Gaussian density `gaussianPDFReal m v`. -/
theorem effCDF_div_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    effCDF (gaussianPDFReal m v) y / gaussianPDFReal m v y =
      Real.sqrt (v : ℝ) * millsRatio (-((y - m) / Real.sqrt (v : ℝ))) := by
  rw [effCDF_gaussianPDFReal_eq_gaussianQ m hv y, gaussianPDFReal_scaled_neg m v y, millsRatio_def,
    div_div_eq_mul_div, mul_comm (gaussianQ _), ← mul_div_assoc]

/-- Ratio `(F̄ / f)(y)` for a nondegenerate Gaussian density `gaussianPDFReal m v`. -/
theorem effSurvival_div_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    effSurvival (gaussianPDFReal m v) y / gaussianPDFReal m v y =
      Real.sqrt (v : ℝ) * millsRatio ((y - m) / Real.sqrt (v : ℝ)) := by
  rw [effSurvival_gaussianPDFReal m hv y,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v y, millsRatio_def,
    div_div_eq_mul_div, mul_comm (gaussianQ _), ← mul_div_assoc]

/-- Reciprocal ratio `(f / F)(y)` for a nondegenerate Gaussian density `gaussianPDFReal m v`. -/
theorem gaussianPDFReal_div_effCDF (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    gaussianPDFReal m v y / effCDF (gaussianPDFReal m v) y =
      -logGaussianQDeriv (-((y - m) / Real.sqrt (v : ℝ))) / Real.sqrt (v : ℝ) := by
  rw [effCDF_gaussianPDFReal_eq_gaussianQ m hv y, gaussianPDFReal_scaled_neg m v y,
    logGaussianQDeriv_def]
  ring

/-- Reciprocal ratio `(f / F̄)(y)` for a nondegenerate Gaussian density `gaussianPDFReal m v`. -/
theorem gaussianPDFReal_div_effSurvival (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    gaussianPDFReal m v y / effSurvival (gaussianPDFReal m v) y =
      -logGaussianQDeriv ((y - m) / Real.sqrt (v : ℝ)) / Real.sqrt (v : ℝ) := by
  rw [effSurvival_gaussianPDFReal m hv y,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v y, logGaussianQDeriv_def]
  ring

/-- Derivative of `y ↦ F(y) / f(y)` for a nondegenerate Gaussian density. -/
theorem hasDerivAt_effCDF_div_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    HasDerivAt (fun u ↦ effCDF (gaussianPDFReal m v) u / gaussianPDFReal m v u)
      (1 + ((y - m) / Real.sqrt (v : ℝ)) * millsRatio (-((y - m) / Real.sqrt (v : ℝ)))) y := by
  have hσ_ne : Real.sqrt (v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  rw [show (fun u ↦ effCDF (gaussianPDFReal m v) u / gaussianPDFReal m v u) =
      fun u ↦ Real.sqrt (v : ℝ) * millsRatio (-((u - m) / Real.sqrt (v : ℝ))) from
    funext (effCDF_div_gaussianPDFReal m hv)]
  have hlin : HasDerivAt (fun u : ℝ ↦ -((u - m) / Real.sqrt (v : ℝ)))
      (-(1 / Real.sqrt (v : ℝ))) y :=
    (((hasDerivAt_id' y).sub_const m).div_const (Real.sqrt (v : ℝ))).fun_neg
  refine ((hasDerivAt_millsRatio (-((y - m) / Real.sqrt (v : ℝ)))).comp y hlin).const_mul
    (Real.sqrt (v : ℝ)) |>.congr_deriv ?_
  field_simp [hσ_ne]
  ring

/-- Derivative of `y ↦ -(F̄(y) / f(y))` for a nondegenerate Gaussian density. -/
theorem hasDerivAt_neg_effSurvival_div_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    HasDerivAt (fun u ↦ -(effSurvival (gaussianPDFReal m v) u / gaussianPDFReal m v u))
      (1 - ((y - m) / Real.sqrt (v : ℝ)) * millsRatio ((y - m) / Real.sqrt (v : ℝ))) y := by
  have hσ_ne : Real.sqrt (v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  rw [show (fun u ↦ -(effSurvival (gaussianPDFReal m v) u / gaussianPDFReal m v u)) =
      fun u ↦ -(Real.sqrt (v : ℝ) * millsRatio ((u - m) / Real.sqrt (v : ℝ))) from
    funext fun u ↦ by rw [effSurvival_div_gaussianPDFReal m hv u]]
  have hlin : HasDerivAt (fun u : ℝ ↦ (u - m) / Real.sqrt (v : ℝ)) (1 / Real.sqrt (v : ℝ)) y :=
    ((hasDerivAt_id' y).sub_const m).div_const (Real.sqrt (v : ℝ))
  refine (((hasDerivAt_millsRatio ((y - m) / Real.sqrt (v : ℝ))).comp y hlin).const_mul
    (Real.sqrt (v : ℝ))).fun_neg.congr_deriv ?_
  field_simp [hσ_ne]
  ring

/-- Derivative of `y ↦ f(y) / F(y)` for a nondegenerate Gaussian density:
`(f / F)'(y) = logGaussianQSecondDeriv (-((y - m) / √v)) / v`. -/
theorem hasDerivAt_gaussianPDFReal_div_effCDF (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    HasDerivAt (fun u ↦ gaussianPDFReal m v u / effCDF (gaussianPDFReal m v) u)
      (logGaussianQSecondDeriv (-((y - m) / Real.sqrt (v : ℝ))) / (v : ℝ)) y := by
  have hσ_ne : Real.sqrt (v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  rw [show (fun u ↦ gaussianPDFReal m v u / effCDF (gaussianPDFReal m v) u) =
      fun u ↦ -logGaussianQDeriv (-((u - m) / Real.sqrt (v : ℝ))) / Real.sqrt (v : ℝ) from
    funext (gaussianPDFReal_div_effCDF m hv)]
  have hlin : HasDerivAt (fun u : ℝ ↦ -((u - m) / Real.sqrt (v : ℝ)))
      (-(1 / Real.sqrt (v : ℝ))) y :=
    (((hasDerivAt_id' y).sub_const m).div_const (Real.sqrt (v : ℝ))).fun_neg
  refine (((hasDerivAt_logGaussianQDeriv (-((y - m) / Real.sqrt (v : ℝ)))).comp y
    hlin).fun_neg.div_const (Real.sqrt (v : ℝ))).congr_deriv ?_
  have hsq : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) :=
    Real.mul_self_sqrt (NNReal.coe_nonneg v)
  rw [show -(logGaussianQSecondDeriv (-((y - m) / Real.sqrt (v : ℝ))) *
        -(1 / Real.sqrt (v : ℝ))) / Real.sqrt (v : ℝ) =
      logGaussianQSecondDeriv (-((y - m) / Real.sqrt (v : ℝ))) /
        (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ)) by field_simp [hσ_ne], hsq]

/-- Derivative of `y ↦ f(y) / F̄(y)` for a nondegenerate Gaussian density:
`(f / F̄)'(y) = -logGaussianQSecondDeriv ((y - m) / √v) / v`. -/
theorem hasDerivAt_gaussianPDFReal_div_effSurvival (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    HasDerivAt (fun u ↦ gaussianPDFReal m v u / effSurvival (gaussianPDFReal m v) u)
      (-logGaussianQSecondDeriv ((y - m) / Real.sqrt (v : ℝ)) / (v : ℝ)) y := by
  have hσ_ne : Real.sqrt (v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  rw [show (fun u ↦ gaussianPDFReal m v u / effSurvival (gaussianPDFReal m v) u) =
      fun u ↦ -logGaussianQDeriv ((u - m) / Real.sqrt (v : ℝ)) / Real.sqrt (v : ℝ) from
    funext (gaussianPDFReal_div_effSurvival m hv)]
  have hlin : HasDerivAt (fun u : ℝ ↦ (u - m) / Real.sqrt (v : ℝ)) (1 / Real.sqrt (v : ℝ)) y :=
    ((hasDerivAt_id' y).sub_const m).div_const (Real.sqrt (v : ℝ))
  refine (((hasDerivAt_logGaussianQDeriv ((y - m) / Real.sqrt (v : ℝ))).comp y
    hlin).fun_neg.div_const (Real.sqrt (v : ℝ))).congr_deriv ?_
  have hsq : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) :=
    Real.mul_self_sqrt (NNReal.coe_nonneg v)
  rw [show -(logGaussianQSecondDeriv ((y - m) / Real.sqrt (v : ℝ)) *
        (1 / Real.sqrt (v : ℝ))) / Real.sqrt (v : ℝ) =
      -logGaussianQSecondDeriv ((y - m) / Real.sqrt (v : ℝ)) /
        (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ)) by field_simp [hσ_ne], hsq]

/-- Pointwise formula for `(F / f)'(y)` via standardized `deriv gaussianRatioPhi`. -/
theorem deriv_effCDF_div_gaussianPDFReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    deriv (fun u ↦ effCDF (gaussianPDFReal m v) u / gaussianPDFReal m v u) y =
      deriv gaussianRatioPhi ((y - m) / Real.sqrt (v : ℝ)) := by
  rw [(hasDerivAt_effCDF_div_gaussianPDFReal m hv y).deriv, deriv_gaussianRatioPhi]

/-- Pointwise formula for `(-F̄ / f)'(y)` via standardized `deriv gaussianRatioPhi`. -/
theorem deriv_neg_effSurvival_div_gaussianPDFReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    deriv (fun u ↦ -(effSurvival (gaussianPDFReal m v) u / gaussianPDFReal m v u)) y =
      deriv gaussianRatioPhi (-((y - m) / Real.sqrt (v : ℝ))) := by
  rw [(hasDerivAt_neg_effSurvival_div_gaussianPDFReal m hv y).deriv, deriv_gaussianRatioPhi,
    neg_neg]
  ring

/-- Continuity of `deriv (F / f)` for a nondegenerate Gaussian density. -/
theorem continuous_deriv_effCDF_div_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous (deriv (fun u ↦ effCDF (gaussianPDFReal m v) u / gaussianPDFReal m v u)) := by
  rw [show deriv (fun u ↦ effCDF (gaussianPDFReal m v) u / gaussianPDFReal m v u) =
      fun y ↦ deriv gaussianRatioPhi ((y - m) / Real.sqrt (v : ℝ)) from
    funext (deriv_effCDF_div_gaussianPDFReal_eq m hv)]
  exact continuous_deriv_gaussianRatioPhi.comp ((continuous_id.sub continuous_const).div_const _)

/-- Continuity of `deriv (-F̄ / f)` for a nondegenerate Gaussian density. -/
theorem continuous_deriv_neg_effSurvival_div_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Continuous
      (deriv (fun u ↦ -(effSurvival (gaussianPDFReal m v) u / gaussianPDFReal m v u))) := by
  rw [show deriv (fun u ↦ -(effSurvival (gaussianPDFReal m v) u / gaussianPDFReal m v u)) =
      fun y ↦ deriv gaussianRatioPhi (-((y - m) / Real.sqrt (v : ℝ))) from
    funext (deriv_neg_effSurvival_div_gaussianPDFReal_eq m hv)]
  exact continuous_deriv_gaussianRatioPhi.comp
    ((continuous_id.sub continuous_const).div_const _).neg

/-- Constant derivative of the Gaussian conditional mean `g'(y) = β`. -/
theorem deriv_condMean_gaussian {γc : ℝ} (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0)
    (hvS : vS ≠ 0) (y : ℝ) :
    deriv (condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc) y =
      (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) := by
  let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
  let μY := μS - γc * μM
  have hg : condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc =
      fun u ↦ (1 - β) * μY + γc * μM + β * u :=
    funext (condMean_gaussian_eq_proj μM μS hvM hvS γc)
  rw [hg]
  exact (((hasDerivAt_id y).const_mul β).const_add ((1 - β) * μY + γc * μM)).congr_deriv
    (by ring) |>.deriv

end GaussianRatioHelpers

section Remark220GaussianAux

/-- Left Glosten-style auxiliary function `h_-(y) = β v_Y (f / F)(y) + y - μ_Y - γ_c μ_M`
for Remark 2.20 (`July26.tex:1284`, repaired with `v_Y = σ_Y^2`). -/
noncomputable def oliGaussAuxMinus (γc μM μS : ℝ) (vM vS : ℝ≥0) (y : ℝ) : ℝ :=
  let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
  let β : ℝ := (vS : ℝ) / vY
  let μY : ℝ := μS - γc * μM
  let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
  β * vY * (f y / effCDF f y) + y - μY - γc * μM

/-- Defining formula for `oliGaussAuxMinus`. -/
theorem oliGaussAuxMinus_def (γc μM μS : ℝ) (vM vS : ℝ≥0) (y : ℝ) :
    oliGaussAuxMinus γc μM μS vM vS y =
      let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
      let β : ℝ := (vS : ℝ) / vY
      let μY : ℝ := μS - γc * μM
      let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
      β * vY * (f y / effCDF f y) + y - μY - γc * μM := by
  rfl

/-- Right Glosten-style auxiliary function `h_+(y) = -β v_Y (f / F̄)(y) + y - μ_Y - γ_c μ_M`
for Remark 2.20 (`July26.tex:1285`, repaired with `v_Y = σ_Y^2`). -/
noncomputable def oliGaussAuxPlus (γc μM μS : ℝ) (vM vS : ℝ≥0) (y : ℝ) : ℝ :=
  let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
  let β : ℝ := (vS : ℝ) / vY
  let μY : ℝ := μS - γc * μM
  let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
  (-β) * vY * (f y / effSurvival f y) + y - μY - γc * μM

/-- Defining formula for `oliGaussAuxPlus`. -/
theorem oliGaussAuxPlus_def (γc μM μS : ℝ) (vM vS : ℝ≥0) (y : ℝ) :
    oliGaussAuxPlus γc μM μS vM vS y =
      let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
      let β : ℝ := (vS : ℝ) / vY
      let μY : ℝ := μS - γc * μM
      let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
      (-β) * vY * (f y / effSurvival f y) + y - μY - γc * μM := by
  rfl

/-- Variance-normalized expression for `oliGaussAuxMinus`. -/
theorem oliGaussAuxMinus_eq_scaled {γc : ℝ} (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0)
    (hvS : vS ≠ 0) (y : ℝ) :
    let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
    let σY : ℝ := Real.sqrt vY
    let β : ℝ := (vS : ℝ) / vY
    let z : ℝ := (y - (μS - γc * μM)) / σY
    oliGaussAuxMinus γc μM μS vM vS y = σY * (β / millsRatio (-z) + z - γc * μM / σY) := by
  intro vY σY β z
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  have hvY_coe : (vY' : ℝ) = vY := rfl
  have hvY_pos : 0 < vY := hvY_coe ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY')
  have hσY_pos : 0 < σY := Real.sqrt_pos.mpr hvY_pos
  have hf_eq : effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc =
      gaussianPDFReal (μS - γc * μM) vY' :=
    funext (effDensity_gaussian μM μS hvM hvS γc)
  have hdiv : effCDF (gaussianPDFReal (μS - γc * μM) vY') y /
      gaussianPDFReal (μS - γc * μM) vY' y = σY * millsRatio (-z) :=
    effCDF_div_gaussianPDFReal (μS - γc * μM) hvY' y
  have hrecip : gaussianPDFReal (μS - γc * μM) vY' y /
      effCDF (gaussianPDFReal (μS - γc * μM) vY') y = (σY * millsRatio (-z))⁻¹ := by
    rw [← hdiv, inv_div]
  have hsq : σY ^ 2 = (vS : ℝ) + γc ^ 2 * (vM : ℝ) := Real.sq_sqrt hvY_pos.le
  let m := millsRatio (-((y - (μS - γc * μM)) / σY))
  have hm_ne : m ≠ 0 := millsRatio_ne_zero _
  have halg : (vS : ℝ) / σY ^ 2 * σY ^ 2 * (σY * m)⁻¹ + y - (μS - γc * μM) - γc * μM =
      σY * ((vS : ℝ) / σY ^ 2 / m + (y - (μS - γc * μM)) / σY - γc * μM / σY) := by
    field_simp [hσY_pos.ne', hm_ne]
    ring
  rw [oliGaussAuxMinus_def]
  dsimp only
  rw [hf_eq, hrecip]
  dsimp only [β, vY, z]
  rw [← hsq]
  exact halg

/-- Variance-normalized expression for `oliGaussAuxPlus`. -/
theorem oliGaussAuxPlus_eq_scaled {γc : ℝ} (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0)
    (hvS : vS ≠ 0) (y : ℝ) :
    let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
    let σY : ℝ := Real.sqrt vY
    let β : ℝ := (vS : ℝ) / vY
    let z : ℝ := (y - (μS - γc * μM)) / σY
    oliGaussAuxPlus γc μM μS vM vS y = σY * (-β / millsRatio z + z - γc * μM / σY) := by
  intro vY σY β z
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  have hvY_coe : (vY' : ℝ) = vY := rfl
  have hvY_pos : 0 < vY := hvY_coe ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY')
  have hσY_pos : 0 < σY := Real.sqrt_pos.mpr hvY_pos
  have hf_eq : effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc =
      gaussianPDFReal (μS - γc * μM) vY' :=
    funext (effDensity_gaussian μM μS hvM hvS γc)
  have hdiv : effSurvival (gaussianPDFReal (μS - γc * μM) vY') y /
      gaussianPDFReal (μS - γc * μM) vY' y = σY * millsRatio z :=
    effSurvival_div_gaussianPDFReal (μS - γc * μM) hvY' y
  have hrecip : gaussianPDFReal (μS - γc * μM) vY' y /
      effSurvival (gaussianPDFReal (μS - γc * μM) vY') y = (σY * millsRatio z)⁻¹ := by
    rw [← hdiv, inv_div]
  have hsq : σY ^ 2 = (vS : ℝ) + γc ^ 2 * (vM : ℝ) := Real.sq_sqrt hvY_pos.le
  let m := millsRatio ((y - (μS - γc * μM)) / σY)
  have hm_ne : m ≠ 0 := millsRatio_ne_zero _
  have halg : -((vS : ℝ) / σY ^ 2) * σY ^ 2 * (σY * m)⁻¹ + y - (μS - γc * μM) - γc * μM =
      σY * (-((vS : ℝ) / σY ^ 2) / m + (y - (μS - γc * μM)) / σY - γc * μM / σY) := by
    field_simp [hσY_pos.ne', hm_ne]
    ring
  rw [oliGaussAuxPlus_def]
  dsimp only
  rw [hf_eq, hrecip]
  dsimp only [β, vY, z]
  rw [← hsq]
  exact halg

/-- Regularity, exact derivative, and uniform `(1 - β, 1)` slope bounds for
`oliGaussAuxMinus`. -/
theorem oliGaussAuxMinus_deriv_props {γc : ℝ} (hγc : 0 < γc) (μM μS : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
    let σY : ℝ := Real.sqrt vY
    let β : ℝ := (vS : ℝ) / vY
    let μY : ℝ := μS - γc * μM
    let hM := oliGaussAuxMinus γc μM μS vM vS
    ContDiff ℝ 1 hM ∧
      (∀ y : ℝ, HasDerivAt hM (1 + β * logGaussianQSecondDeriv (-((y - μY) / σY))) y) ∧
      (∀ y : ℝ, 1 - β < deriv hM y ∧ deriv hM y < 1) := by
  intro vY σY β μY hM
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  have hvY_coe : (vY' : ℝ) = vY := rfl
  have hvY_pos : 0 < vY := hvY_coe ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY')
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  change 0 < β ∧ β < 1 at hβ
  have hf_eq : effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc =
      gaussianPDFReal μY vY' :=
    funext (effDensity_gaussian μM μS hvM hvS γc)
  have hd : ∀ y : ℝ, HasDerivAt hM
      (1 + β * logGaussianQSecondDeriv (-((y - μY) / σY))) y := fun y ↦ by
    have hfun : hM = fun u ↦ β * vY *
        (gaussianPDFReal μY vY' u / effCDF (gaussianPDFReal μY vY') u) + u - μY - γc * μM :=
      funext fun u ↦ by dsimp only [hM]; rw [oliGaussAuxMinus_def]; dsimp only; rw [hf_eq]
    rw [hfun]
    refine ((((hasDerivAt_gaussianPDFReal_div_effCDF μY hvY' y).const_mul (β * vY)).add
      (hasDerivAt_id y)).sub_const μY).sub_const (γc * μM) |>.congr_deriv ?_
    change β * (vY' : ℝ) * (logGaussianQSecondDeriv (-((y - μY) / Real.sqrt (vY' : ℝ))) /
        (vY' : ℝ)) + 1 = 1 + β * logGaussianQSecondDeriv (-((y - μY) / σY))
    have h1 : Real.sqrt (vY' : ℝ) = σY := rfl
    rw [h1]
    field_simp [hvY_pos.ne']
    ring
  have hcont_d : Continuous (deriv hM) := by
    rw [show deriv hM = fun y ↦ 1 + β * logGaussianQSecondDeriv (-((y - μY) / σY)) from
      funext fun y ↦ (hd y).deriv]
    exact continuous_const.add (continuous_const.mul
      (continuous_logGaussianQSecondDeriv.comp
        ((continuous_id.sub continuous_const).div_const σY).neg))
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hd y).differentiableAt, hcont_d⟩, hd, fun y ↦ ?_⟩
  rw [(hd y).deriv]
  have hq := neg_one_lt_logGaussianQSecondDeriv (-((y - μY) / σY))
  have hq0 := logGaussianQSecondDeriv_neg (-((y - μY) / σY))
  exact ⟨by nlinarith, by nlinarith⟩

private lemma mvt_lower_of_contDiff {φ : ℝ → ℝ} {a b l : ℝ} (hφ : ContDiff ℝ 1 φ) (hab : a ≤ b)
    (hl : ∀ y ∈ Set.Icc a b, l ≤ deriv φ y) : l * (b - a) ≤ φ b - φ a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope φ hlt hφ.continuous.continuousOn
    ((hφ.differentiable one_ne_zero).differentiableOn.mono Ioo_subset_Icc_self)
  rw [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm]
  exact mul_le_mul_of_nonneg_right (hl ξ ⟨hξ.1.le, hξ.2.le⟩) (sub_nonneg.mpr hab)

private lemma invFun_global_props {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_deriv : ∀ y : ℝ, δ ≤ deriv φ y) :
    StrictMono φ ∧ (∀ t : ℝ, φ (Function.invFun φ t) = t) ∧
      (∀ y : ℝ, Function.invFun φ (φ y) = y) ∧ Continuous (Function.invFun φ) ∧
      (∀ t : ℝ, HasDerivAt (Function.invFun φ) (deriv φ (Function.invFun φ t))⁻¹ t) := by
  have hφ_sm : StrictMono φ := strictMono_of_deriv_pos fun y ↦ hδ.trans_le (hφ_deriv y)
  have hex : ∀ t : ℝ, ∃ y : ℝ, φ y = t := fun t ↦ by
    let d := (t - φ 0) / δ
    have hlo : φ (min 0 d) ≤ t := by
      have hm := mvt_lower_of_contDiff hφ_cd (min_le_left 0 d) fun c _ ↦ hφ_deriv c
      linarith [(le_div_iff₀ hδ).mp (min_le_right 0 d)]
    have hhi : t ≤ φ (max 0 d) := by
      have hm := mvt_lower_of_contDiff hφ_cd (le_max_left 0 d) fun c _ ↦ hφ_deriv c
      linarith [(div_le_iff₀ hδ).mp (le_max_right 0 d)]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc ((min_le_left 0 d).trans (le_max_left 0 d))
      hφ_cd.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨y, hy⟩
  let ψ := Function.invFun φ
  have hright : ∀ t : ℝ, φ (ψ t) = t := fun t ↦ Function.invFun_eq (hex t)
  have hleft : ∀ y : ℝ, ψ (φ y) = y := fun y ↦ hφ_sm.injective (hright (φ y))
  have hψ_mono : StrictMono ψ := fun t₁ t₂ hlt ↦
    hφ_sm.lt_iff_lt.mp (by rw [hright t₁, hright t₂]; exact hlt)
  have hψ_lip : ∀ t₁ t₂ : ℝ, |ψ t₁ - ψ t₂| ≤ |t₁ - t₂| / δ := fun t₁ t₂ ↦ by
    rcases le_total t₁ t₂ with hle | hle
    · have hm := mvt_lower_of_contDiff hφ_cd (hψ_mono.monotone hle) fun c _ ↦ hφ_deriv c
      rw [hright t₁, hright t₂] at hm
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hψ_mono.monotone hle)),
        abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (le_div_iff₀' hδ).mpr hm
    · have hm := mvt_lower_of_contDiff hφ_cd (hψ_mono.monotone hle) fun c _ ↦ hφ_deriv c
      rw [hright t₁, hright t₂] at hm
      rw [abs_of_nonneg (sub_nonneg.mpr (hψ_mono.monotone hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (le_div_iff₀' hδ).mpr hm
  have hψ_cont : Continuous ψ := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨δ * ε, mul_pos hδ hε, fun s hs ↦ ?_⟩
    rw [Real.dist_eq] at hs ⊢
    exact (hψ_lip s t).trans_lt ((div_lt_iff₀' hδ).mpr hs)
  exact ⟨hφ_sm, hright, hleft, hψ_cont, fun t ↦ HasDerivAt.of_local_left_inverse
    hψ_cont.continuousAt (hφ_cd.differentiable one_ne_zero (ψ t)).hasDerivAt
    (hδ.trans_le (hφ_deriv (ψ t))).ne' (Eventually.of_forall hright)⟩

/-- Root property of `Function.invFun (oliGaussAuxMinus γc μM μS vM vS) 0`. -/
theorem oliGaussAuxMinus_zero_invFun {γc : ℝ} (hγc : 0 < γc) (μM μS : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    oliGaussAuxMinus γc μM μS vM vS (Function.invFun (oliGaussAuxMinus γc μM μS vM vS) 0) = 0 := by
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  have h1β : 0 < 1 - (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) := sub_pos.mpr hβ.2
  obtain ⟨hcd, _, hbnd⟩ := oliGaussAuxMinus_deriv_props hγc μM μS hvM hvS
  exact (invFun_global_props h1β hcd fun y ↦ (hbnd y).1.le).2.1 0

/-- Root property and reflection identity for
`Function.invFun (oliGaussAuxPlus γc μM μS vM vS) 0`. -/
theorem oliGaussAuxPlus_zero_invFun {γc : ℝ} (hγc : 0 < γc) (μM μS : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    let yP := Function.invFun (oliGaussAuxPlus γc μM μS vM vS) 0
    oliGaussAuxPlus γc μM μS vM vS yP = 0 ∧
      yP = -Function.invFun (oliGaussAuxMinus γc (-μM) (-μS) vM vS) 0 := by
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  have h1β : 0 < 1 - (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) := sub_pos.mpr hβ.2
  obtain ⟨hcd, _, hbnd⟩ := oliGaussAuxMinus_deriv_props hγc (-μM) (-μS) hvM hvS
  obtain ⟨hsm_ref, hr_ref, _⟩ := invFun_global_props h1β hcd fun y ↦ (hbnd y).1.le
  let σY := Real.sqrt ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
  have haux_sym (y : ℝ) :
      oliGaussAuxMinus γc (-μM) (-μS) vM vS (-y) = -oliGaussAuxPlus γc μM μS vM vS y := by
    rw [oliGaussAuxMinus_eq_scaled (-μM) (-μS) hvM hvS (-y),
      oliGaussAuxPlus_eq_scaled μM μS hvM hvS y]
    have hz : (-y - (-μS - γc * (-μM))) / σY = -((y - (μS - γc * μM)) / σY) := by ring
    rw [hz, neg_neg]
    ring
  have hP_sm : StrictMono (oliGaussAuxPlus γc μM μS vM vS) := fun y₁ y₂ hlt ↦ by
    have := hsm_ref (neg_lt_neg hlt)
    rw [haux_sym y₁, haux_sym y₂] at this
    linarith
  have hrt : oliGaussAuxPlus γc μM μS vM vS
      (-Function.invFun (oliGaussAuxMinus γc (-μM) (-μS) vM vS) 0) = 0 := by
    have := haux_sym (-Function.invFun (oliGaussAuxMinus γc (-μM) (-μS) vM vS) 0)
    rw [neg_neg, hr_ref 0] at this
    linarith
  have hinv_eq : oliGaussAuxPlus γc μM μS vM vS
      (Function.invFun (oliGaussAuxPlus γc μM μS vM vS) 0) = 0 := Function.invFun_eq ⟨_, hrt⟩
  exact ⟨hinv_eq, hP_sm.injective (hinv_eq.trans hrt.symm)⟩

private lemma oliGaussAuxMinus_gap_ident {γc : ℝ} (hγc : 0 < γc) (μM μS : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0) (y : ℝ) :
    let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let g := condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let hM := oliGaussAuxMinus γc μM μS vM vS
    y - g y < hM y ∧
      (1 - deriv hM y) * (effCDF f y / f y) = hM y - (y - g y) ∧
      deriv hM y * (effCDF f y / f y) = effCDF f y / f y - (hM y - (y - g y)) := by
  intro f g hM
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
  let σY : ℝ := Real.sqrt vY
  let β : ℝ := (vS : ℝ) / vY
  let μY : ℝ := μS - γc * μM
  let z : ℝ := (y - μY) / σY
  have hvY_coe : (vY' : ℝ) = vY := rfl
  have hσY_pos : 0 < σY :=
    Real.sqrt_pos.mpr (hvY_coe ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY'))
  have hσY_eq : Real.sqrt (vY' : ℝ) = σY := rfl
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  change 0 < β ∧ β < 1 at hβ
  have hf_eq : f = gaussianPDFReal μY vY' := funext (effDensity_gaussian μM μS hvM hvS γc)
  have hg_eq : g y = (1 - β) * μY + γc * μM + β * y :=
    condMean_gaussian_eq_proj μM μS hvM hvS γc y
  have hF_rat : effCDF f y / f y = σY * millsRatio (-z) := by
    rw [hf_eq, effCDF_div_gaussianPDFReal μY hvY' y, hσY_eq]
  have hhM_sc : hM y = σY * (β / millsRatio (-z) + z - γc * μM / σY) :=
    oliGaussAuxMinus_eq_scaled μM μS hvM hvS y
  have hgap : hM y - (y - g y) = σY * β * ((millsRatio (-z))⁻¹ + z) := by
    rw [hhM_sc, hg_eq]
    dsimp only [z]
    field_simp [hσY_pos.ne']
    ring
  have hgap_pos : 0 < hM y - (y - g y) := by
    rw [hgap]
    have hm := millsRatio_pos (-z)
    have hlt := mul_millsRatio_lt_one (-z)
    have hinv : 0 < (millsRatio (-z))⁻¹ + z := by
      rw [inv_eq_one_div, div_add' _ _ _ hm.ne']
      exact div_pos (by linarith) hm
    exact mul_pos (mul_pos hσY_pos hβ.1) hinv
  have hhd := (oliGaussAuxMinus_deriv_props hγc μM μS hvM hvS).2.1 y
  have hd_eq : deriv hM y = 1 + β * logGaussianQSecondDeriv (-z) := hhd.deriv
  have hq_eq : β * logGaussianQSecondDeriv (-z) * (σY * millsRatio (-z)) =
      β * σY * (logGaussianQSecondDeriv (-z) * millsRatio (-z)) := by
    ring
  have hmul : deriv hM y * (effCDF f y / f y) = effCDF f y / f y - (hM y - (y - g y)) := by
    rw [hd_eq, hF_rat, hgap, add_mul, hq_eq, logGaussianQSecondDeriv_mul_millsRatio (-z)]
    ring
  exact ⟨sub_pos.mp hgap_pos, by linarith, hmul⟩

private lemma oliGaussAuxMinus_ode_ident {K : ℕ} (hK : 2 ≤ K) {γc : ℝ} (hγc : 0 < γc)
    (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let g := condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
    let hM := oliGaussAuxMinus γc μM μS vM vS
    let uM : ℝ → ℝ := fun n ↦ Function.invFun hM ((K : ℝ) * γc * n) - (K : ℝ) * γc * n
    Continuous uM ∧
      ∀ n : ℝ, 0 < odeNumA K γc 0 g n (uM n) ∧ 0 < odeDenMinus K γc 0 f g n (uM n) ∧
        HasDerivAt uM ((K : ℝ) * γc * odeNumA K γc 0 g n (uM n) /
          odeDenMinus K γc 0 f g n (uM n)) n ∧
        ((K : ℝ) - 1) * γc * odeNumA K γc 0 g n (uM n) /
          odeDenMinus K γc 0 f g n (uM n) < deriv uM n := by
  intro f g hM uM
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  change 0 < (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) ∧
    (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ)) < 1 at hβ
  obtain ⟨hM_cd, _, hM_bnd⟩ := oliGaussAuxMinus_deriv_props hγc μM μS hvM hvS
  obtain ⟨_, hM_right, _, hψ_cont, hψ_deriv⟩ :=
    invFun_global_props (sub_pos.mpr hβ.2) hM_cd fun y ↦ (hM_bnd y).1.le
  have huM_cont : Continuous uM :=
    (hψ_cont.comp (continuous_const.mul continuous_id)).sub (continuous_const.mul continuous_id)
  refine ⟨huM_cont, fun n ↦ ?_⟩
  let x := Function.invFun hM ((K : ℝ) * γc * n)
  have hx_eq : uM n + (K : ℝ) * γc * n = x := by dsimp only [uM, x]; ring
  have hhM_eq : hM x = (K : ℝ) * γc * n := hM_right _
  obtain ⟨hlt, h1sub, hmul⟩ := oliGaussAuxMinus_gap_ident hγc μM μS hvM hvS x
  have hA_eq : odeNumA K γc 0 g n (uM n) = hM x - (x - g x) := by
    rw [odeNumA_apply, zero_mul, zero_sub, hx_eq, hhM_eq]
    dsimp only [uM, x]; ring
  have hA_pos : 0 < odeNumA K γc 0 g n (uM n) := hA_eq ▸ sub_pos.mpr hlt
  have hB_eq : odeDenMinus K γc 0 f g n (uM n) = deriv hM x * (effCDF f x / f x) := by
    rw [odeDenMinus_def, hx_eq, hA_eq, hmul]
  have hf_eq : f = gaussianPDFReal (μS - γc * μM) vY' :=
    funext (effDensity_gaussian μM μS hvM hvS γc)
  have hF_pos : 0 < effCDF f x / f x := by
    rw [hf_eq, effCDF_div_gaussianPDFReal _ hvY' x]
    exact mul_pos (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY')))
      (millsRatio_pos _)
  have hd_pos : 0 < deriv hM x := (sub_pos.mpr hβ.2).trans (hM_bnd x).1
  have hB_pos : 0 < odeDenMinus K γc 0 f g n (uM n) := hB_eq ▸ mul_pos hd_pos hF_pos
  have huM_d : HasDerivAt uM ((K : ℝ) * γc * odeNumA K γc 0 g n (uM n) /
      odeDenMinus K γc 0 f g n (uM n)) n := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (K : ℝ) * γc * t) ((K : ℝ) * γc) n := by
      simpa using (hasDerivAt_id' n).const_mul ((K : ℝ) * γc)
    refine (((hψ_deriv ((K : ℝ) * γc * n)).comp n hlin).sub hlin).congr_deriv ?_
    change (deriv hM x)⁻¹ * ((K : ℝ) * γc) - (K : ℝ) * γc = _
    let r := effCDF f x / f x
    have hr_ne : r ≠ 0 := hF_pos.ne'
    have h1 : (1 - deriv hM x) * r = hM x - (x - g x) := h1sub
    have hB : odeDenMinus K γc 0 f g n (uM n) = deriv hM x * r := hB_eq
    have hA : odeNumA K γc 0 g n (uM n) = (1 - deriv hM x) * r := hA_eq.trans h1.symm
    rw [hB, hA]
    field_simp [hd_pos.ne', hr_ne]
  have hlt_d : ((K : ℝ) - 1) * γc * odeNumA K γc 0 g n (uM n) /
      odeDenMinus K γc 0 f g n (uM n) < deriv uM n := by
    rw [huM_d.deriv]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by
      have hK1 : (K : ℝ) - 1 < (K : ℝ) := by linarith
      exact mul_lt_mul_of_pos_right hK1 hγc) hA_pos) hB_pos
  exact ⟨hA_pos, hB_pos, huM_d, hlt_d⟩

private lemma oliGauss_odeSol_le_uMinus_Iio {K : ℕ} (hK : 2 ≤ K) {γc : ℝ} (hγc : 0 < γc)
    (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0) {p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc 0 (effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc)
      (condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc) p) :
    let hM := oliGaussAuxMinus γc μM μS vM vS
    let uM : ℝ → ℝ := fun n ↦ Function.invFun hM ((K : ℝ) * γc * n) - (K : ℝ) * γc * n
    (∀ n < 0, p n ≤ uM n) ∧
      ∃ p0M : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ p0M ≤ Function.invFun hM 0 := by
  intro hM uM
  let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
  let g := condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  let vY : ℝ := (vS : ℝ) + γc ^ 2 * (vM : ℝ)
  let σY : ℝ := Real.sqrt vY
  let β : ℝ := (vS : ℝ) / vY
  let μY : ℝ := μS - γc * μM
  have hvY_coe : (vY' : ℝ) = vY := rfl
  have hσY_pos : 0 < σY :=
    Real.sqrt_pos.mpr (hvY_coe ▸ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY'))
  have hσY_eq : Real.sqrt (vY' : ℝ) = σY := rfl
  have hβ := condMean_gaussian_slope_mem_Ioo hvM hvS hγc.ne'
  change 0 < β ∧ β < 1 at hβ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hf_eq : f = gaussianPDFReal μY vY' := funext (effDensity_gaussian μM μS hvM hvS γc)
  have hg_eq : g = fun y ↦ (1 - β) * μY + γc * μM + β * y :=
    funext (condMean_gaussian_eq_proj μM μS hvM hvS γc)
  have hf_pos (y : ℝ) : 0 < f y := hf_eq ▸ gaussianPDFReal_pos μY vY' y hvY'
  have hF_pos (y : ℝ) : 0 < effCDF f y :=
    hf_eq ▸ (effCDF_gaussianPDFReal_eq_gaussianQ μY hvY' y).symm ▸ gaussianQ_pos _
  have hFb_pos (y : ℝ) : 0 < effSurvival f y :=
    hf_eq ▸ (effSurvival_gaussianPDFReal μY hvY' y).symm ▸ gaussianQ_pos _
  obtain ⟨hM_est, _, p0M, _, hp0M, _, _⟩ :=
    odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp
  obtain ⟨huM_cont, huM_ode⟩ := oliGaussAuxMinus_ode_ident hK hγc μM μS hvM hvS
  obtain ⟨hM_cd, _, hM_bnd⟩ := oliGaussAuxMinus_deriv_props hγc μM μS hvM hvS
  obtain ⟨hM_sm, hM_right, _, _⟩ :=
    invFun_global_props h1β hM_cd fun y ↦ (hM_bnd y).1.le
  have hp_le : ∀ n < 0, p n ≤ uM n := by
    intro n₀ hn₀
    by_contra! hgt0
    let S : Set ℝ := {n : ℝ | n ≤ n₀ ∧ p n ≤ uM n}
    have hgt_all : ∀ n ≤ n₀, uM n < p n := by
      intro n hn
      by_contra! hle_n
      have hSne : S.Nonempty := ⟨n, hn, hle_n⟩
      have hSbdd : BddAbove S := ⟨n₀, fun _ hs ↦ hs.1⟩
      let n₁ := sSup S
      have hn₁_le : n₁ ≤ n₀ := csSup_le hSne fun _ hs ↦ hs.1
      have hn₁_neg : n₁ < 0 := hn₁_le.trans_lt hn₀
      have hdiff_cont : ∀ t < (0 : ℝ), ContinuousAt (fun s ↦ p s - uM s) t := fun t ht ↦
        (((isOligopolyODESol_iff.mp hp).2.1.continuousOn.continuousAt
          (isOpen_compl_singleton.mem_nhds ht.ne)).sub huM_cont.continuousAt)
      have hn₁_lt : n₁ < n₀ := by
        obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp (hdiff_cont n₀ hn₀)
          (p n₀ - uM n₀) (sub_pos.mpr hgt0)
        have hb : ∀ s ∈ S, s ≤ n₀ - δ₀ / 2 := fun s hs ↦ by
          by_contra! hgt_s
          have hs_dist : dist s n₀ < δ₀ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith, by linarith [hs.1]⟩
          have hlt_s := hball hs_dist
          rw [Real.dist_eq] at hlt_s
          have := (abs_lt.mp hlt_s).1
          linarith [hs.2]
        exact (csSup_le hSne hb).trans_lt (by linarith)
      have heq₁ : p n₁ = uM n₁ := by
        rcases lt_trichotomy (p n₁) (uM n₁) with hlt | heq | hgt
        · obtain ⟨δ₂, hδ₂, hball⟩ := Metric.continuousAt_iff.mp (hdiff_cont n₁ hn₁_neg)
            (uM n₁ - p n₁) (sub_pos.mpr hlt)
          let t := min n₀ (n₁ + δ₂ / 2)
          have hn₁_lt_t : n₁ < t := lt_min hn₁_lt (by linarith)
          have ht_dist : dist t n₁ < δ₂ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith, by dsimp [t]; linarith [min_le_right n₀ (n₁ + δ₂ / 2)]⟩
          have ht_S : t ∈ S := by
            refine ⟨min_le_left _ _, ?_⟩
            have := (abs_lt.mp (hball ht_dist)).2
            linarith
          exact absurd (le_csSup hSbdd ht_S) (not_le.mpr hn₁_lt_t)
        · exact heq
        · obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp (hdiff_cont n₁ hn₁_neg)
            (p n₁ - uM n₁) (sub_pos.mpr hgt)
          obtain ⟨s, hs_S, hs_gt⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self n₁ hδ₁)
          have hs_dist : dist s n₁ < δ₁ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith, by linarith [le_csSup hSbdd hs_S]⟩
          have := (abs_lt.mp (hball hs_dist)).1
          linarith [hs_S.2]
      have hpos_Ioc : ∀ t ∈ Set.Ioc n₁ n₀, uM t < p t := fun t ht ↦ by
        by_contra! hle_t
        exact absurd (le_csSup hSbdd ⟨ht.2, hle_t⟩) (not_le.mpr ht.1)
      have hp_d1 : HasDerivAt p (deriv p n₁) n₁ :=
        (((isOligopolyODESol_iff.mp hp).2.1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_compl_singleton.mem_nhds hn₁_neg.ne)).hasDerivAt
      have hu_d1 : HasDerivAt uM (deriv uM n₁) n₁ :=
        let h := (huM_ode n₁).2.2.1
        h.congr_deriv h.deriv.symm
      have hlim := ((hasDerivAt_iff_tendsto_slope.mp (hp_d1.sub hu_d1)).mono_left
        (nhdsWithin_mono n₁ (s := Ioi n₁) fun _ hx ↦ ne_of_gt hx))
      have hd_nn : 0 ≤ deriv p n₁ - deriv uM n₁ := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hn₁_lt] with t ht
        rw [slope_def_field]
        change 0 ≤ ((p t - uM t) - (p n₁ - uM n₁)) / (t - n₁)
        rw [heq₁, sub_self, sub_zero]
        exact div_nonneg (sub_nonneg.mpr (hpos_Ioc t ⟨ht.1, ht.2.le⟩).le) (sub_pos.mpr ht.1).le
      have hp_eq1 := (isOligopolyODESol_iff.mp hp).2.2.1 n₁ hn₁_neg
      rw [hp_eq1.2, heq₁] at hd_nn
      linarith [(huM_ode n₁).2.2.2]
    let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
    have hφM_sm : StrictMono φM := by
      rw [show φM = fun u ↦ effCDF f u / f u + (u - g u) from
        funext fun u ↦ by dsimp only [φM]; ring]
      refine strictMono_of_hasDerivAt_pos (f' := fun u ↦ deriv gaussianRatioPhi ((u - μY) / σY) +
        (1 - β)) (fun u ↦ ?_) (fun u ↦ ?_)
      · have hd1 : HasDerivAt (fun t ↦ effCDF f t / f t)
            (deriv gaussianRatioPhi ((u - μY) / σY)) u := by
          rw [hf_eq, deriv_gaussianRatioPhi]
          simpa only [hσY_eq] using hasDerivAt_effCDF_div_gaussianPDFReal μY hvY' u
        have hd2 : HasDerivAt (fun t ↦ t - g t) (1 - β) u := by
          rw [hg_eq]
          exact ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).const_mul β).const_add _)).congr_deriv
            (by ring)
        exact hd1.add hd2
      · linarith [deriv_gaussianRatioPhi_pos ((u - μY) / σY)]
    let wM : ℝ → ℝ := fun n ↦ μY + ((K : ℝ) * γc * n + γc * μM) / (1 - β) - (K : ℝ) * γc * n
    have hA_diff (n z : ℝ) : odeNumA K γc 0 g n z = (1 - β) * (wM n - z) := by
      rw [odeNumA_apply, hg_eq]
      dsimp only [wM]
      field_simp [h1β.ne']
      ring
    have hderiv_gt : ∀ n ≤ n₀, 0 < deriv uM n - deriv p n := fun n hn ↦ by
      have hn_neg : n < 0 := hn.trans_lt hn₀
      have hun := hgt_all n hn
      have hu_ode := huM_ode n
      have hp_ode := (isOligopolyODESol_iff.mp hp).2.2.1 n hn_neg
      have hAn_nn : 0 ≤ odeNumA K γc 0 g n (p n) := (hM_est n hn_neg).2.1
      have hAn_lt : odeNumA K γc 0 g n (p n) < odeNumA K γc 0 g n (uM n) := by
        rw [hA_diff n (p n), hA_diff n (uM n)]
        exact mul_lt_mul_of_pos_left (by linarith) h1β
      have hB_lt : odeDenMinus K γc 0 f g n (uM n) < odeDenMinus K γc 0 f g n (p n) := by
        have h1 : odeDenMinus K γc 0 f g n (uM n) =
            φM (uM n + (K : ℝ) * γc * n) - (K : ℝ) * γc * n := by
          rw [odeDenMinus_def, odeNumA_apply, zero_mul, zero_sub]; dsimp only [φM]; ring
        have h2 : odeDenMinus K γc 0 f g n (p n) =
            φM (p n + (K : ℝ) * γc * n) - (K : ℝ) * γc * n := by
          rw [odeDenMinus_def, odeNumA_apply, zero_mul, zero_sub]; dsimp only [φM]; ring
        rw [h1, h2]
        linarith [hφM_sm (by linarith : uM n + (K : ℝ) * γc * n < p n + (K : ℝ) * γc * n)]
      have hBp_pos : 0 < odeDenMinus K γc 0 f g n (p n) := hu_ode.2.1.trans hB_lt
      have hBu_pos : 0 < odeDenMinus K γc 0 f g n (uM n) := hu_ode.2.1
      have hAu_pos : 0 < odeNumA K γc 0 g n (uM n) := hu_ode.1
      rw [hp_ode.2, hu_ode.2.2.1.deriv, sub_pos, div_lt_div_iff₀ hBp_pos hBu_pos]
      dsimp only [f, g, uM] at hAn_nn hAn_lt hB_lt hBp_pos hBu_pos hAu_pos ⊢
      have hK_lt : ((K : ℝ) - 1) * γc < (K : ℝ) * γc := by linarith
      have hKc_pos : 0 < (K : ℝ) * γc := mul_pos (by positivity) hγc
      have hnum := mul_lt_mul' hK_lt.le hAn_lt hAn_nn hKc_pos
      exact (mul_lt_mul_of_pos_right hnum hBu_pos).trans
        (mul_lt_mul_of_pos_left hB_lt (mul_pos hKc_pos hAu_pos))
    have hmono_diff : StrictMonoOn (fun n ↦ uM n - p n) (Set.Iic n₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic n₀) ?_ fun n hn ↦ ?_
      · exact huM_cont.continuousOn.sub ((isOligopolyODESol_iff.mp hp).2.1.continuousOn.mono
          fun t ht ↦ ne_of_lt (ht.trans_lt hn₀))
      · have hn_le : n ≤ n₀ := (interior_subset hn : n ∈ Iic n₀)
        have hn_neg : n < 0 := hn_le.trans_lt hn₀
        have hp_d : HasDerivAt p (deriv p n) n :=
          (((isOligopolyODESol_iff.mp hp).2.1.differentiableOn one_ne_zero).differentiableAt
            (isOpen_compl_singleton.mem_nhds hn_neg.ne)).hasDerivAt
        have hu_d : HasDerivAt uM (deriv uM n) n :=
          let h := (huM_ode n).2.2.1
          h.congr_deriv h.deriv.symm
        change 0 < deriv (uM - p) n
        rw [(hu_d.sub hp_d).deriv]
        exact hderiv_gt n hn_le
    have hgap_lb : ∀ n ≤ n₀, p n₀ - uM n₀ ≤ wM n - uM n := fun n hn ↦ by
      have h1 : uM n - p n ≤ uM n₀ - p n₀ := hmono_diff.monotoneOn hn (mem_Iic.mpr le_rfl) hn
      have hp_le_w : p n ≤ wM n := by
        have h0 := (hM_est n (hn.trans_lt hn₀)).2.1
        rw [hA_diff] at h0
        linarith [nonneg_of_mul_nonneg_right h0 h1β]
      linarith
    have hw_sub_tendsto : Tendsto (fun n ↦ wM n - uM n) atBot (𝓝 0) := by
      let zw : ℝ → ℝ := fun n ↦ ((K : ℝ) * γc * n + γc * μM) / ((1 - β) * σY)
      have hzw_bot : Tendsto (fun n ↦ -zw n) atBot atTop := by
        have hlin : Tendsto (fun n ↦ -((K : ℝ) * γc) * n - γc * μM) atBot atTop := by
          have hKc : (0 : ℝ) < (K : ℝ) * γc := mul_pos (by positivity) hγc
          have ht := tendsto_neg_atBot_atTop.const_mul_atTop hKc
          have h1 : Tendsto (fun n : ℝ ↦ (K : ℝ) * γc * (-n) + -(γc * μM)) atBot atTop :=
            tendsto_atTop_add_const_right atBot (-(γc * μM)) ht
          exact h1.congr fun n ↦ by ring
        exact (hlin.atTop_div_const (mul_pos h1β hσY_pos)).congr fun n ↦ by
          dsimp only [zw]; ring
      have hmaj : Tendsto (fun n ↦ (β * σY / (1 - β)) * (-zw n)⁻¹) atBot (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hzw_bot)
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards with n
        let xw := wM n + (K : ℝ) * γc * n
        let xu := Function.invFun hM ((K : ℝ) * γc * n)
        have hxw_sub : xw - g xw = (K : ℝ) * γc * n := by
          rw [hg_eq]; dsimp only [xw, wM]; field_simp [h1β.ne']; ring
        have hxu_eq : hM xu = (K : ℝ) * γc * n := by
          dsimp only [xu, hM]
          exact hM_right _
        have hlt_hM : hM xu < hM xw := by
          rw [hxu_eq, ← hxw_sub]
          exact (oliGaussAuxMinus_gap_ident hγc μM μS hvM hvS xw).1
        have hxu_lt : xu < xw := hM_sm.lt_iff_lt.mp hlt_hM
        have hw_eq : wM n - uM n = xw - xu := by dsimp only [xw, xu, uM]; ring
        linarith
      · filter_upwards [hzw_bot.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
        let xw := wM n + (K : ℝ) * γc * n
        let xu := Function.invFun hM ((K : ℝ) * γc * n)
        have hxw_sub : xw - g xw = (K : ℝ) * γc * n := by
          rw [hg_eq]; dsimp only [xw, wM]; field_simp [h1β.ne']; ring
        have hxu_eq : hM xu = (K : ℝ) * γc * n := by
          dsimp only [xu, hM]
          exact hM_right _
        have hlt_hM : hM xu < hM xw := by
          rw [hxu_eq, ← hxw_sub]
          exact (oliGaussAuxMinus_gap_ident hγc μM μS hvM hvS xw).1
        have hmvt := mvt_lower_of_contDiff hM_cd (hM_sm.lt_iff_lt.mp hlt_hM).le
          fun c _ ↦ (hM_bnd c).1.le
        have hz_eq : (xw - μY) / σY = zw n := by
          dsimp only [xw, wM, zw]; field_simp [h1β.ne', hσY_pos.ne']; ring
        have hhM_diff : hM xw - hM xu = β * σY * ((millsRatio (-zw n))⁻¹ + zw n) := by
          have hM_xw := oliGaussAuxMinus_eq_scaled (γc := γc) μM μS hvM hvS xw
          change hM xw = _ at hM_xw
          rw [hxu_eq, ← hxw_sub, hM_xw, hz_eq, hxw_sub]
          have hxw_eq : (K : ℝ) * γc * n = σY * ((1 - β) * zw n - γc * μM / σY) := by
            dsimp only [zw]; field_simp [h1β.ne', hσY_pos.ne']; ring
          rw [hxw_eq]
          ring
        have hw_eq : wM n - uM n = xw - xu := by dsimp only [xw, xu, uM]; ring
        have hinv := (inv_millsRatio_sub_bounds hn).2
        rw [hw_eq]
        have h1 : xw - xu ≤ (hM xw - hM xu) / (1 - β) := (le_div_iff₀' h1β).mpr hmvt
        rw [hhM_diff] at h1
        have h2 : β * σY * ((millsRatio (-zw n))⁻¹ + zw n) / (1 - β) ≤
            β * σY / (1 - β) * (-zw n)⁻¹ := by
          have hc : 0 ≤ β * σY / (1 - β) := by positivity
          calc
            β * σY * ((millsRatio (-zw n))⁻¹ + zw n) / (1 - β) =
                (β * σY / (1 - β)) * ((millsRatio (-zw n))⁻¹ - (-zw n)) := by ring
            _ ≤ (β * σY / (1 - β)) * (-zw n)⁻¹ := mul_le_mul_of_nonneg_left hinv.le hc
        exact h1.trans h2
    have hle_zero : p n₀ - uM n₀ ≤ 0 :=
      ge_of_tendsto hw_sub_tendsto (eventually_atBot.mpr ⟨n₀, fun n hn ↦ hgap_lb n hn⟩)
    linarith
  have huM_tend : Tendsto uM (𝓝[<] 0) (𝓝 (Function.invFun hM 0)) := by
    have ht := (huM_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Iio 0))
    simpa only [uM, mul_zero, sub_zero] using ht
  exact ⟨hp_le, p0M, hp0M,
    le_of_tendsto_of_tendsto hp0M huM_tend (eventually_nhdsWithin_of_forall fun n hn ↦ hp_le n hn)⟩

/-- Half-line Glosten barrier comparison for Gaussian oligopoly ODE solutions:
`p_*(0-) ≤ h_-⁻¹(0)` and `h_+⁻¹(0) ≤ p_*(0+)` (`July26.tex:1342`). -/
theorem oliGauss_odeSol_bounds {K : ℕ} (hK : 2 ≤ K) {γc : ℝ} (hγc : 0 < γc)
    (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0) {p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc 0 (effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc)
      (condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc) p) :
    ∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
      p0M ≤ Function.invFun (oliGaussAuxMinus γc μM μS vM vS) 0 ∧
      Function.invFun (oliGaussAuxPlus γc μM μS vM vS) 0 ≤ p0P := by
  obtain ⟨_, p0M, hp0M, hp0M_le⟩ := oliGauss_odeSol_le_uMinus_Iio hK hγc μM μS hvM hvS hp
  let f := effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
  let g := condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc
  let fRef := effDensity (gaussianPDFReal (-μM) vM) (gaussianPDFReal (-μS) vS) γc
  let gRef := condMean (gaussianPDFReal (-μM) vM) (gaussianPDFReal (-μS) vS) γc
  let pRef : ℝ → ℝ := fun n ↦ -p (-n)
  let vY' : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  have hvY' : vY' ≠ 0 := effVariance_gaussian_ne_zero hvS γc
  have hf_eq : f = gaussianPDFReal (μS - γc * μM) vY' :=
    funext (effDensity_gaussian μM μS hvM hvS γc)
  have hfRef_eq : fRef = gaussianPDFReal (-μS - γc * (-μM)) vY' :=
    funext (effDensity_gaussian (-μM) (-μS) hvM hvS γc)
  have hf_sym (y : ℝ) : fRef (-y) = f y := by
    rw [hfRef_eq, hf_eq]
    have h1 := TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one
      (-μS - γc * (-μM)) vY' (-y)
    have h2 := TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one
      (μS - γc * μM) vY' y
    rw [h1, h2, show (-y - (-μS - γc * -μM)) / Real.sqrt (vY' : ℝ) =
        -((y - (μS - γc * μM)) / Real.sqrt (vY' : ℝ)) by ring,
      ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 ((y - (μS - γc * μM)) / Real.sqrt (vY' : ℝ))]
  have hF_sym (y : ℝ) : effCDF fRef (-y) = effSurvival f y := by
    rw [hfRef_eq, hf_eq, effCDF_gaussianPDFReal_eq_gaussianQ _ hvY',
      effSurvival_gaussianPDFReal _ hvY']
    congr 1; ring
  have hg_sym (y : ℝ) : gRef (-y) = -g y := by
    dsimp only [gRef, g]
    rw [condMean_gaussian_eq_proj (-μM) (-μS) hvM hvS γc,
      condMean_gaussian_eq_proj μM μS hvM hvS γc]
    ring
  have hpRef : IsOligopolyODESol K γc 0 fRef gRef pRef := by
    rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, hM, hP⟩
    have hpRef_cd : ContDiffOn ℝ 1 pRef ({0}ᶜ) :=
      (hcd.comp contDiff_neg.contDiffOn fun _ hx ↦ neg_ne_zero.mpr hx).neg
    refine isOligopolyODESol_iff.mpr
      ⟨fun a ha b hb hab ↦ ?_, hpRef_cd, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · exact neg_lt_neg (hsm (neg_ne_zero.mpr hb) (neg_ne_zero.mpr ha) (neg_lt_neg hab))
    · have hA : odeNumA K γc 0 gRef n (pRef n) = -odeNumA K γc 0 g (-n) (p (-n)) := by
        rw [odeNumA_apply, odeNumA_apply, zero_mul, zero_mul, zero_sub, zero_sub]
        dsimp only [pRef]
        rw [show -p (-n) + (K : ℝ) * γc * n = -(p (-n) + (K : ℝ) * γc * (-n)) by ring, hg_sym]
        ring
      have hB : odeDenMinus K γc 0 fRef gRef n (pRef n) =
          -odeDenPlus K γc 0 f g (-n) (p (-n)) := by
        rw [odeDenMinus_def, odeDenPlus_def, hA]
        dsimp only [pRef]
        rw [show -p (-n) + (K : ℝ) * γc * n = -(p (-n) + (K : ℝ) * γc * (-n)) by ring,
          hF_sym, hf_sym]
        ring
      have hd_ref : deriv pRef n = deriv p (-n) := by
        have hd_p : HasDerivAt p (deriv p (-n)) (-n) :=
          ((hcd.differentiableOn one_ne_zero).differentiableAt
            (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hn.ne))).hasDerivAt
        exact ((hd_p.comp n (hasDerivAt_id n).neg).fun_neg.congr_deriv (by ring)).deriv
      obtain ⟨hBne, hP_eq⟩ := hP (-n) (neg_pos.mpr hn)
      rw [hB, hA, hd_ref, hP_eq]
      exact ⟨neg_ne_zero.mpr hBne, by ring⟩
    · have hA : odeNumA K γc 0 gRef n (pRef n) = -odeNumA K γc 0 g (-n) (p (-n)) := by
        rw [odeNumA_apply, odeNumA_apply, zero_mul, zero_mul, zero_sub, zero_sub]
        dsimp only [pRef]
        rw [show -p (-n) + (K : ℝ) * γc * n = -(p (-n) + (K : ℝ) * γc * (-n)) by ring, hg_sym]
        ring
      have hFb_sym (y : ℝ) : effSurvival fRef (-y) = effCDF f y := by
        rw [hfRef_eq, hf_eq, effSurvival_gaussianPDFReal _ hvY',
          effCDF_gaussianPDFReal_eq_gaussianQ _ hvY']
        congr 1; ring
      have hB : odeDenPlus K γc 0 fRef gRef n (pRef n) =
          -odeDenMinus K γc 0 f g (-n) (p (-n)) := by
        rw [odeDenPlus_def, odeDenMinus_def, hA]
        dsimp only [pRef]
        rw [show -p (-n) + (K : ℝ) * γc * n = -(p (-n) + (K : ℝ) * γc * (-n)) by ring,
          hFb_sym, hf_sym]
        ring
      have hd_ref : deriv pRef n = deriv p (-n) := by
        have hd_p : HasDerivAt p (deriv p (-n)) (-n) :=
          ((hcd.differentiableOn one_ne_zero).differentiableAt
            (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hn.ne'))).hasDerivAt
        exact ((hd_p.comp n (hasDerivAt_id n).neg).fun_neg.congr_deriv (by ring)).deriv
      obtain ⟨hBne, hM_eq⟩ := hM (-n) (neg_lt_zero.mpr hn)
      rw [hB, hA, hd_ref, hM_eq]
      exact ⟨neg_ne_zero.mpr hBne, by ring⟩
  obtain ⟨_, p0M_ref, hp0M_ref, hp0M_ref_le⟩ :=
    oliGauss_odeSol_le_uMinus_Iio hK hγc (-μM) (-μS) hvM hvS hpRef
  have hp0P : Tendsto p (𝓝[>] 0) (𝓝 (-p0M_ref)) := by
    have hneg_t : Tendsto (fun n : ℝ ↦ -n) (𝓝[>] 0) (𝓝[<] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hx ↦ neg_lt_zero.mpr hx⟩
    have ht := (hp0M_ref.comp hneg_t).neg
    simpa only [Function.comp_apply, pRef, neg_neg] using ht
  have hinv_sym := (oliGaussAuxPlus_zero_invFun hγc μM μS hvM hvS).2
  exact ⟨p0M, -p0M_ref, hp0M, hp0P, hp0M_le, by rw [hinv_sym]; linarith⟩

end Remark220GaussianAux

end Papers.arxiv_2107_12094
