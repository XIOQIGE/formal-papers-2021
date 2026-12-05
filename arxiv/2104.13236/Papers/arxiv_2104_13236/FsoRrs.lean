module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Hamzeh Beyranvand, Mohammad
   Javad Emadi, "UAV-Assisted Underwater Sensor Networks using RF and Optical Wireless Links",
   arXiv:2104.13236 (v1), https://arxiv.org/abs/2104.13236, DOI:
   https://doi.org/10.1109/JLT.2021.3114163. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13236.FsoGeometry

import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# FSO Retro-Reflection (RRS) Channel and SNR Laws

This module formalizes under standard Lean axioms the exact single-path Birnbaum–Saunders channel
density, double-path squared uplink channel density, exact `2j`-th-power instantaneous SNR
densities, unified Gaussian SNR CDF (Eq. (26)), atmospheric path-loss antitonicity, and exact
printed-formula discrepancy proofs for Eqs. (24) and (25) under the free-space optical (FSO)
modulating retro-reflection strategy (RRS).

## Main declarations

* `Papers.arxiv_2104_13236.FsoLink.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure`,
  `Papers.arxiv_2104_13236.FsoLink.rrsDownChannelPDFReal`,
  `Papers.arxiv_2104_13236.FsoLink.rrsUpSquaredChannelPDFReal`,
  `Papers.arxiv_2104_13236.FsoLink.rrsUpSquaredChannelMeasure_eq_withDensity`: single-path
  Birnbaum–Saunders scaling Eq. (21) and double-path squared uplink density Eq. (22).
* `Papers.arxiv_2104_13236.FsoLink.rrsDownSnrPDFExact`,
  `Papers.arxiv_2104_13236.FsoLink.rrsUpSnrPDFExact`,
  `Papers.arxiv_2104_13236.FsoLink.rrsSnrMeasure_eq_withDensity`,
  `Papers.arxiv_2104_13236.FsoLink.cdf_rrsSnrMeasure_of_pos`,
  `Papers.arxiv_2104_13236.FsoLink.cdf_rrsSnrMeasure_lt_of_pathLoss_lt`: exact RRS SNR densities
  and unified Gaussian CDF Eq. (26), plus strict weather/path-loss antitonicity of outage CDFs.
* `Papers.arxiv_2104_13236.FsoLink.rrsDownSnrPDFPaper`,
  `Papers.arxiv_2104_13236.FsoLink.rrsUpSnrPDFPaper`,
  `Papers.arxiv_2104_13236.FsoLink.integral_rrsDownSnrPDFPaper_eq_of_pathLoss_eq`,
  `Papers.arxiv_2104_13236.FsoLink.integral_rrsUpSnrPDFPaper_eq`,
  `Papers.arxiv_2104_13236.FsoLink.exists_table3FsoLink_integral_rrsDownSnrPDFPaper_gt_one`,
  `Papers.arxiv_2104_13236.FsoLink.exists_table3FsoLink_integral_rrsUpSnrPDFPaper_gt_one`: exact
  scaling errors and normalization-violation witnesses for Eqs. (24) and (25).

## Source correspondence

* `Manuscript.tex` (`arXiv:2104.13236v1`):
  - Section 2-B, Eqs. (21)–(22), (24)–(26):
    `FsoLink.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure`,
    `FsoLink.rrsDownChannelPDFReal`, `FsoLink.rrsUpSquaredChannelPDFReal`,
    `FsoLink.rrsDownSnrPDFExact`, `FsoLink.rrsUpSnrPDFExact`, `FsoLink.cdf_rrsSnrMeasure_of_pos`,
    `FsoLink.cdf_rrsSnrMeasure_lt_of_pathLoss_lt`, `FsoLink.rrsDownSnrPDFPaper`,
    `FsoLink.rrsUpSnrPDFPaper`, `FsoLink.integral_rrsDownSnrPDFPaper_eq_of_pathLoss_eq`,
    `FsoLink.integral_rrsUpSnrPDFPaper_eq`,
    `FsoLink.exists_table3FsoLink_integral_rrsDownSnrPDFPaper_gt_one`,
    `FsoLink.exists_table3FsoLink_integral_rrsUpSnrPDFPaper_gt_one`.

## Formalization Notes

* **FSO RRS downlink and uplink SNR PDFs (Section 2-B, Eqs. (24)–(25))**:
  - Eq. (24) mixes `I_{l,1}` and `I_{l,2}` (under asymmetric attenuation) and drops the
    `1 / √(γ̃_{1,k} * γ̂_{1,k})` Jacobian factor, multiplying the exact density by
    `√(γ̃_{1,k} * γ̂_{1,k})`. Under symmetric attenuation `I_{l,1} = I_{l,2}`, its total integral
    equals `γ̃_{1,k} * I_{l,1} * β * (1 + α^2 / 2)` instead of `1`
    (`FsoLink.integral_rrsDownSnrPDFPaper_eq_of_pathLoss_eq`), strictly exceeding `1` at high
    power (`FsoLink.exists_table3FsoLink_integral_rrsDownSnrPDFPaper_gt_one`).
  - Eq. (25) writes `√(γ̃_{2,k})` in the numerator and `√γ` in the denominator instead of the
    exact Jacobian scaling, multiplying the exact RRS uplink SNR density by
    `γ̃_{2,k} * (γ / γ̃_{2,k})^(1/4)` (`FsoLink.rrsUpSnrPDFPaper_eq`). Its total Lebesgue
    integral equals `γ̃_{2,k} * I_{l,2} * β * (1 + α^2 / 2)` instead of `1`
    (`FsoLink.integral_rrsUpSnrPDFPaper_eq`), strictly exceeding `1` at high power
    (`FsoLink.exists_table3FsoLink_integral_rrsUpSnrPDFPaper_gt_one`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_13236

namespace FsoLink

/-! ### 1. RRS Single-Path and Squared-Uplink Channel Distributions -/

/-- Exact Birnbaum–Saunders scaling for the single-path RRS channel `I_j = I_{l,j} * I_{t,j} ~
BS(α, β * I_{l,j})`. -/
theorem rrsSinglePathMeasure_eq_birnbaumSaundersMeasure (f : FsoLink) (dir : LinkDirection) :
    f.rrsSinglePathMeasure dir =
      ProbabilityTheory.birnbaumSaundersMeasure f.alpha (f.beta * f.pathLoss dir) := by
  rw [rrsSinglePathMeasure_def, turbulenceMeasure_def,
    ProbabilityTheory.birnbaumSaundersMeasure_map_const_mul f.alpha_pos f.beta_pos
      (f.pathLoss_pos dir), mul_comm (f.pathLoss dir) f.beta]

/-- `rrsSinglePathMeasure` is a probability measure. -/
instance isProbabilityMeasure_rrsSinglePathMeasure (f : FsoLink) (dir : LinkDirection) :
    IsProbabilityMeasure (f.rrsSinglePathMeasure dir) := by
  rw [f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure dir]
  exact ProbabilityTheory.isProbabilityMeasure_birnbaumSaundersMeasure f.alpha_pos
    (mul_pos f.beta_pos (f.pathLoss_pos dir))

/-- `rrsSinglePathMeasure` has null singletons (is atomless). -/
instance nullSingletonClass_rrsSinglePathMeasure (f : FsoLink) (dir : LinkDirection) :
    NullSingletonClass (f.rrsSinglePathMeasure dir) := by
  rw [f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure dir]
  infer_instance

/-- Real-valued Lebesgue density of the RRS downlink single-path channel `I_1` (Eq. (21)). -/
def rrsDownChannelPDFReal (f : FsoLink) (x : ℝ) : ℝ :=
  if 0 < x then
    (1 / (2 * √(2 * π) * f.alpha * f.beta * f.pathLoss .downlink)) *
      ((f.beta * f.pathLoss .downlink / x) ^ ((1 : ℝ) / 2) +
        (f.beta * f.pathLoss .downlink / x) ^ ((3 : ℝ) / 2)) *
      Real.exp (-((x / (f.beta * f.pathLoss .downlink) +
        f.beta * f.pathLoss .downlink / x - 2) / (2 * f.alpha ^ 2)))
  else 0

theorem rrsDownChannelPDFReal_def (f : FsoLink) (x : ℝ) :
    f.rrsDownChannelPDFReal x =
      if 0 < x then
        (1 / (2 * √(2 * π) * f.alpha * f.beta * f.pathLoss .downlink)) *
          ((f.beta * f.pathLoss .downlink / x) ^ ((1 : ℝ) / 2) +
            (f.beta * f.pathLoss .downlink / x) ^ ((3 : ℝ) / 2)) *
          Real.exp (-((x / (f.beta * f.pathLoss .downlink) +
            f.beta * f.pathLoss .downlink / x - 2) / (2 * f.alpha ^ 2)))
      else 0 := by rfl

/-- Pointwise agreement between `f.rrsDownChannelPDFReal` and `birnbaumSaundersPDFReal`. -/
theorem rrsDownChannelPDFReal_eq_birnbaumSaundersPDFReal (f : FsoLink) (x : ℝ) :
    f.rrsDownChannelPDFReal x =
      ProbabilityTheory.birnbaumSaundersPDFReal f.alpha (f.beta * f.pathLoss .downlink) x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [rrsDownChannelPDFReal_def, ite_eq_right hx.not_gt,
      ProbabilityTheory.birnbaumSaundersPDFReal_of_nonpos hx]
  · rw [rrsDownChannelPDFReal_def, ite_eq_left hx,
      ProbabilityTheory.birnbaumSaundersPDFReal_of_pos f.alpha_pos
        (mul_pos f.beta_pos (f.pathLoss_pos .downlink)) hx, neg_div]
    ring_nf

/-- Presentation of `f.rrsSinglePathMeasure .downlink` via `f.rrsDownChannelPDFReal`. -/
theorem rrsSinglePathMeasure_downlink_eq_withDensity (f : FsoLink) :
    f.rrsSinglePathMeasure .downlink =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f.rrsDownChannelPDFReal x)) := by
  rw [f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure .downlink,
    ProbabilityTheory.birnbaumSaundersMeasure_def]
  congr 1; ext x
  rw [ProbabilityTheory.birnbaumSaundersPDF_def, f.rrsDownChannelPDFReal_eq_birnbaumSaundersPDFReal]

/-- Unit normalization of the RRS downlink channel density (Eq. (21)):
`∫ x, f.rrsDownChannelPDFReal x = 1`. -/
theorem integral_rrsDownChannelPDFReal (f : FsoLink) :
    ∫ x, f.rrsDownChannelPDFReal x = 1 := by
  simp_rw [f.rrsDownChannelPDFReal_eq_birnbaumSaundersPDFReal]
  exact ProbabilityTheory.integral_birnbaumSaundersPDFReal f.alpha_pos
    (mul_pos f.beta_pos (f.pathLoss_pos .downlink))

/-- Real-valued Lebesgue density of the reciprocal double-path squared RRS uplink channel
`I_2^2` (Eq. (22)). -/
def rrsUpSquaredChannelPDFReal (f : FsoLink) (x : ℝ) : ℝ :=
  if 0 < x then
    (x ^ (-(1 : ℝ) / 2) / (4 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink)) *
      ((f.beta * f.pathLoss .uplink / √x) ^ ((1 : ℝ) / 2) +
        (f.beta * f.pathLoss .uplink / √x) ^ ((3 : ℝ) / 2)) *
      Real.exp (-((√x / (f.beta * f.pathLoss .uplink) +
        f.beta * f.pathLoss .uplink / √x - 2) / (2 * f.alpha ^ 2)))
  else 0

theorem rrsUpSquaredChannelPDFReal_def (f : FsoLink) (x : ℝ) :
    f.rrsUpSquaredChannelPDFReal x =
      if 0 < x then
        (x ^ (-(1 : ℝ) / 2) / (4 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink)) *
          ((f.beta * f.pathLoss .uplink / √x) ^ ((1 : ℝ) / 2) +
            (f.beta * f.pathLoss .uplink / √x) ^ ((3 : ℝ) / 2)) *
          Real.exp (-((√x / (f.beta * f.pathLoss .uplink) +
            f.beta * f.pathLoss .uplink / √x - 2) / (2 * f.alpha ^ 2)))
      else 0 := by rfl

/-- Exact Jacobian match between `rrsUpSquaredChannelPDFReal` and the square pushforward density
of `birnbaumSaundersMeasure f.alpha (f.beta * f.pathLoss .uplink)`. -/
private lemma rrsUpSquaredChannelPDFReal_eq_pushforward (f : FsoLink) (x : ℝ) :
    f.rrsUpSquaredChannelPDFReal x =
      if 0 < x then
        ProbabilityTheory.birnbaumSaundersPDFReal f.alpha (f.beta * f.pathLoss .uplink)
          ((x / 1) ^ ((1 : ℝ) / 2)) *
          ((x / 1) ^ ((1 : ℝ) / 2) / (2 * x))
      else 0 := by
  by_cases hx : 0 < x
  · rw [rrsUpSquaredChannelPDFReal_def, ite_eq_left hx, ite_eq_left hx, div_one]
    have hsqrt : x ^ ((1 : ℝ) / 2) = √x := (Real.sqrt_eq_rpow x).symm
    rw [hsqrt]
    have hsq : 0 < √x := Real.sqrt_pos.mpr hx
    have hneg_pow : x ^ (-((1 : ℝ) / 2)) = (√x)⁻¹ := by
      rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    rw [ProbabilityTheory.birnbaumSaundersPDFReal_of_pos f.alpha_pos
      (mul_pos f.beta_pos (f.pathLoss_pos .uplink)) hsq, neg_div, hneg_pow]
    have hpi : (√(2 * π) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    suffices hpre :
        (√x)⁻¹ / (4 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink) =
          1 / (2 * √(2 * π) * f.alpha * (f.beta * f.pathLoss .uplink)) * (√x / (2 * x)) by
      rw [mul_right_comm _ (Real.exp _), hpre]
      congr 1
      · ring
      · congr 1
        ring
    field_simp [f.alpha_pos.ne', f.beta_pos.ne', (f.pathLoss_pos .uplink).ne', hsq.ne', hpi]
    rw [Real.sq_sqrt hx.le]
    ring
  · rw [rrsUpSquaredChannelPDFReal_def, ite_eq_right hx, ite_eq_right hx]

/-- Borel measurability of `FsoLink.rrsUpSquaredChannelPDFReal`. -/
@[fun_prop]
theorem measurable_rrsUpSquaredChannelPDFReal (f : FsoLink) :
    Measurable f.rrsUpSquaredChannelPDFReal := by
  rw [funext f.rrsUpSquaredChannelPDFReal_def]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

/-- Lebesgue density presentation of `f.rrsUpSquaredChannelMeasure` via Eq. (22). -/
theorem rrsUpSquaredChannelMeasure_eq_withDensity (f : FsoLink) :
    f.rrsUpSquaredChannelMeasure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f.rrsUpSquaredChannelPDFReal x)) := by
  rw [rrsUpSquaredChannelMeasure_def, f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure .uplink]
  have h1 : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ (1 : ℝ) * x ^ 2 := by ext x; ring
  rw [h1, ProbabilityTheory.map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity
    f.alpha (f.beta * f.pathLoss .uplink) zero_lt_one two_pos]
  congr 1; ext x
  simp_rw [f.rrsUpSquaredChannelPDFReal_eq_pushforward x, Nat.cast_ofNat]

/-- Unit normalization of the RRS double-path squared uplink channel density (Eq. (22)):
`∫ x, f.rrsUpSquaredChannelPDFReal x = 1`. -/
theorem integral_rrsUpSquaredChannelPDFReal (f : FsoLink) :
    ∫ x, f.rrsUpSquaredChannelPDFReal x = 1 := by
  have hprob : IsProbabilityMeasure f.rrsUpSquaredChannelMeasure := by
    rw [rrsUpSquaredChannelMeasure_def]; infer_instance
  have hnn : 0 ≤ᵐ[volume] f.rrsUpSquaredChannelPDFReal :=
    ae_of_all _ fun x ↦ by
      rw [f.rrsUpSquaredChannelPDFReal_eq_pushforward]
      split_ifs with hx
      · exact mul_nonneg (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _) (by positivity)
      · exact le_rfl
  have hint : Integrable f.rrsUpSquaredChannelPDFReal :=
    TauCeti.Probability.integrable_of_eq_withDensity f.rrsUpSquaredChannelMeasure_eq_withDensity
      f.measurable_rrsUpSquaredChannelPDFReal.aemeasurable hnn
  have h1 : f.rrsUpSquaredChannelMeasure.real Set.univ = 1 := probReal_univ
  rw [f.rrsUpSquaredChannelMeasure_eq_withDensity,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hnn) MeasurableSet.univ
      hint.aemeasurable.restrict, Measure.restrict_univ] at h1
  exact h1

/-! ### 2. Exact RRS Instantaneous SNR Densities, Gaussian CDF, and Outage Antitonicity -/

/-- `rrsSnrMeasure` is a probability measure. -/
instance isProbabilityMeasure_rrsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    IsProbabilityMeasure (f.rrsSnrMeasure dir) := by
  rw [rrsSnrMeasure_def]
  infer_instance

/-- Exact Lebesgue density of the instantaneous RRS downlink SNR
`γ̂_{1,k} = γ̃_{1,k} * I_1^2`. -/
def rrsDownSnrPDFExact (f : FsoLink) (γ : ℝ) : ℝ :=
  if 0 < γ then
    (1 / (4 * √(2 * π) * f.alpha * f.beta * f.pathLoss .downlink *
      √(f.rrsAvgSnr .downlink) * √γ)) *
      ((f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink) / √γ) ^ ((1 : ℝ) / 2) +
        (f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink) / √γ) ^ ((3 : ℝ) / 2)) *
      Real.exp (-((√γ / (f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink)) +
        f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink) / √γ - 2) / (2 * f.alpha ^ 2)))
  else 0

theorem rrsDownSnrPDFExact_def (f : FsoLink) (γ : ℝ) :
    f.rrsDownSnrPDFExact γ =
      if 0 < γ then
        (1 / (4 * √(2 * π) * f.alpha * f.beta * f.pathLoss .downlink *
          √(f.rrsAvgSnr .downlink) * √γ)) *
          ((f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink) / √γ) ^ ((1 : ℝ) / 2) +
            (f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink) / √γ) ^ ((3 : ℝ) / 2)) *
          Real.exp (-((√γ / (f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink)) +
            f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink) / √γ - 2) /
            (2 * f.alpha ^ 2)))
      else 0 := by rfl

/-- Exact Lebesgue density of the instantaneous RRS uplink SNR
`γ̂_{2,k} = γ̃_{2,k} * I_2^4`. -/
def rrsUpSnrPDFExact (f : FsoLink) (γ : ℝ) : ℝ :=
  if 0 < γ then
    ((γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) /
      (8 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink * γ)) *
      ((f.beta * f.pathLoss .uplink / (γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) +
        (f.beta * f.pathLoss .uplink / (γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)) *
      Real.exp (-(((γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) / (f.beta * f.pathLoss .uplink) +
        f.beta * f.pathLoss .uplink / (γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) - 2) /
        (2 * f.alpha ^ 2)))
  else 0

theorem rrsUpSnrPDFExact_def (f : FsoLink) (γ : ℝ) :
    f.rrsUpSnrPDFExact γ =
      if 0 < γ then
        ((γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) /
          (8 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink * γ)) *
          ((f.beta * f.pathLoss .uplink /
              (γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) +
            (f.beta * f.pathLoss .uplink /
              (γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)) *
          Real.exp (-(((γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) / (f.beta * f.pathLoss .uplink) +
            f.beta * f.pathLoss .uplink / (γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) - 2) /
            (2 * f.alpha ^ 2)))
      else 0 := by rfl

/-- Exact directional RRS instantaneous SNR density matching `f.rrsSnrMeasure dir`. -/
def rrsSnrPDFExact (f : FsoLink) : LinkDirection → ℝ → ℝ
  | .downlink => f.rrsDownSnrPDFExact
  | .uplink => f.rrsUpSnrPDFExact

theorem rrsSnrPDFExact_def (f : FsoLink) (dir : LinkDirection) (γ : ℝ) :
    f.rrsSnrPDFExact dir γ =
      match dir with
      | .downlink => f.rrsDownSnrPDFExact γ
      | .uplink => f.rrsUpSnrPDFExact γ := by
  cases dir <;> rfl

@[simp]
theorem rrsSnrPDFExact_downlink (f : FsoLink) :
    f.rrsSnrPDFExact .downlink = f.rrsDownSnrPDFExact := by rfl

@[simp]
theorem rrsSnrPDFExact_uplink (f : FsoLink) :
    f.rrsSnrPDFExact .uplink = f.rrsUpSnrPDFExact := by rfl

private lemma rrsDownSnrPDFExact_eq_pushforward (f : FsoLink) (γ : ℝ) :
    f.rrsDownSnrPDFExact γ =
      if 0 < γ then
        ProbabilityTheory.birnbaumSaundersPDFReal f.alpha (f.beta * f.pathLoss .downlink)
          ((γ / f.rrsAvgSnr .downlink) ^ ((1 : ℝ) / 2)) *
          ((γ / f.rrsAvgSnr .downlink) ^ ((1 : ℝ) / 2) / (2 * γ))
      else 0 := by
  by_cases hγ : 0 < γ
  · rw [rrsDownSnrPDFExact_def, ite_eq_left hγ, ite_eq_left hγ]
    set c := f.rrsAvgSnr .downlink
    have hc : 0 < c := f.rrsAvgSnr_pos .downlink
    have hpow : (γ / c) ^ ((1 : ℝ) / 2) = √γ / √c := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hγ.le]
    have hpos : 0 < (γ / c) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (div_pos hγ hc) _
    rw [ProbabilityTheory.birnbaumSaundersPDFReal_of_pos f.alpha_pos
      (mul_pos f.beta_pos (f.pathLoss_pos .downlink)) hpos, hpow, neg_div]
    have hsqγ : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    have hsqc : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hpi : (√(2 * π) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : f.beta * f.pathLoss .downlink / (√γ / √c) =
        f.beta * f.pathLoss .downlink * √c / √γ := by field_simp [hsqγ, hsqc]
    have h2 : √γ / √c / (f.beta * f.pathLoss .downlink) =
        √γ / (f.beta * f.pathLoss .downlink * √c) := by field_simp [hsqc]
    rw [h1, h2]
    suffices hpre :
        1 / (4 * √(2 * π) * f.alpha * f.beta * f.pathLoss .downlink * √c * √γ) =
          1 / (2 * √(2 * π) * f.alpha * (f.beta * f.pathLoss .downlink)) * (√γ / √c / (2 * γ)) by
      linear_combination
        ((f.beta * f.pathLoss .downlink * √c / √γ) ^ ((1 : ℝ) / 2) +
            (f.beta * f.pathLoss .downlink * √c / √γ) ^ ((3 : ℝ) / 2)) *
          Real.exp (-((√γ / (f.beta * f.pathLoss .downlink * √c) +
            f.beta * f.pathLoss .downlink * √c / √γ - 2) / (2 * f.alpha ^ 2))) * hpre
    field_simp [f.alpha_pos.ne', f.beta_pos.ne', (f.pathLoss_pos .downlink).ne',
      hsqγ, hsqc, hγ.ne', hpi]
    rw [Real.sq_sqrt hγ.le]
    ring
  · rw [rrsDownSnrPDFExact_def, ite_eq_right hγ, ite_eq_right hγ]

private lemma rrsUpSnrPDFExact_eq_pushforward (f : FsoLink) (γ : ℝ) :
    f.rrsUpSnrPDFExact γ =
      if 0 < γ then
        ProbabilityTheory.birnbaumSaundersPDFReal f.alpha (f.beta * f.pathLoss .uplink)
          ((γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4)) *
          ((γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) / (4 * γ))
      else 0 := by
  by_cases hγ : 0 < γ
  · rw [rrsUpSnrPDFExact_def, ite_eq_left hγ, ite_eq_left hγ]
    set c := f.rrsAvgSnr .uplink
    have hc : 0 < c := f.rrsAvgSnr_pos .uplink
    have hpos : 0 < (γ / c) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (div_pos hγ hc) _
    rw [ProbabilityTheory.birnbaumSaundersPDFReal_of_pos f.alpha_pos
      (mul_pos f.beta_pos (f.pathLoss_pos .uplink)) hpos, neg_div]
    have hpi : (√(2 * π) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    suffices hpre :
        (γ / c) ^ ((1 : ℝ) / 4) /
            (8 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink * γ) =
          1 / (2 * √(2 * π) * f.alpha * (f.beta * f.pathLoss .uplink)) *
            ((γ / c) ^ ((1 : ℝ) / 4) / (4 * γ)) by
      linear_combination
        ((f.beta * f.pathLoss .uplink / (γ / c) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) +
            (f.beta * f.pathLoss .uplink / (γ / c) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)) *
          Real.exp (-(((γ / c) ^ ((1 : ℝ) / 4) / (f.beta * f.pathLoss .uplink) +
            f.beta * f.pathLoss .uplink / (γ / c) ^ ((1 : ℝ) / 4) - 2) / (2 * f.alpha ^ 2))) *
          hpre
    field_simp [f.alpha_pos.ne', f.beta_pos.ne', (f.pathLoss_pos .uplink).ne', hγ.ne', hpi]
    norm_num
  · rw [rrsUpSnrPDFExact_def, ite_eq_right hγ, ite_eq_right hγ]

/-- Borel measurability of `FsoLink.rrsSnrPDFExact`. -/
@[fun_prop]
theorem measurable_rrsSnrPDFExact (f : FsoLink) (dir : LinkDirection) :
    Measurable (f.rrsSnrPDFExact dir) := by
  cases dir
  · rw [rrsSnrPDFExact_downlink, funext f.rrsDownSnrPDFExact_def]
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    fun_prop
  · rw [rrsSnrPDFExact_uplink, funext f.rrsUpSnrPDFExact_def]
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    fun_prop

/-- Lebesgue density presentation of `f.rrsSnrMeasure dir` via `f.rrsSnrPDFExact dir`. -/
theorem rrsSnrMeasure_eq_withDensity (f : FsoLink) (dir : LinkDirection) :
    f.rrsSnrMeasure dir =
      volume.withDensity (fun γ ↦ ENNReal.ofReal (f.rrsSnrPDFExact dir γ)) := by
  rw [rrsSnrMeasure_def, f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure dir]
  cases dir
  · simp only [LinkDirection.rrsSnrPower_downlink, rrsSnrPDFExact_downlink]
    rw [ProbabilityTheory.map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity
      f.alpha (f.beta * f.pathLoss .downlink) (f.rrsAvgSnr_pos .downlink) two_pos]
    congr 1; ext γ
    simp_rw [f.rrsDownSnrPDFExact_eq_pushforward γ, Nat.cast_ofNat]
  · simp only [LinkDirection.rrsSnrPower_uplink, rrsSnrPDFExact_uplink]
    rw [ProbabilityTheory.map_const_mul_pow_birnbaumSaundersMeasure_eq_withDensity
      f.alpha (f.beta * f.pathLoss .uplink) (f.rrsAvgSnr_pos .uplink) (by norm_num)]
    congr 1; ext γ
    simp_rw [f.rrsUpSnrPDFExact_eq_pushforward γ, Nat.cast_ofNat]

/-- Unit normalization of the exact RRS instantaneous SNR density:
`∫ γ, f.rrsSnrPDFExact dir γ = 1`. -/
theorem integral_rrsSnrPDFExact (f : FsoLink) (dir : LinkDirection) :
    ∫ γ, f.rrsSnrPDFExact dir γ = 1 := by
  have hnn : 0 ≤ᵐ[volume] f.rrsSnrPDFExact dir :=
    ae_of_all _ fun γ ↦ by
      cases dir
      · have hc := f.rrsAvgSnr_pos .downlink
        rw [rrsSnrPDFExact_downlink, f.rrsDownSnrPDFExact_eq_pushforward γ]
        split_ifs with hγ
        · exact mul_nonneg (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _)
            (div_nonneg (Real.rpow_nonneg (div_pos hγ hc).le _) (mul_pos two_pos hγ).le)
        · exact le_rfl
      · have hc := f.rrsAvgSnr_pos .uplink
        rw [rrsSnrPDFExact_uplink, f.rrsUpSnrPDFExact_eq_pushforward γ]
        split_ifs with hγ
        · exact mul_nonneg (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _)
            (div_nonneg (Real.rpow_nonneg (div_pos hγ hc).le _)
              (mul_pos (by norm_num) hγ).le)
        · exact le_rfl
  have hint : Integrable (f.rrsSnrPDFExact dir) :=
    TauCeti.Probability.integrable_of_eq_withDensity (f.rrsSnrMeasure_eq_withDensity dir)
      (f.measurable_rrsSnrPDFExact dir).aemeasurable hnn
  have h1 : (f.rrsSnrMeasure dir).real Set.univ = 1 := probReal_univ
  rw [f.rrsSnrMeasure_eq_withDensity dir, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_restrict_of_ae hnn) MeasurableSet.univ hint.aemeasurable.restrict,
    Measure.restrict_univ] at h1
  exact h1

/-- `rrsSnrMeasure` has null singletons (is atomless). -/
instance nullSingletonClass_rrsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    NullSingletonClass (f.rrsSnrMeasure dir) := by
  rw [f.rrsSnrMeasure_eq_withDensity dir]
  infer_instance

/-- `rrsSnrMeasure` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_rrsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    ∀ᵐ γ ∂f.rrsSnrMeasure dir, 0 < γ := by
  rw [rrsSnrMeasure_def]
  refine (ae_map_iff (by fun_prop) measurableSet_Ioi).mpr ?_
  rw [f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure dir]
  filter_upwards [ProbabilityTheory.ae_pos_birnbaumSaundersMeasure f.alpha
    (f.beta * f.pathLoss dir)] with x hx
  exact mul_pos (f.rrsAvgSnr_pos dir) (pow_pos hx _)

/-- `rrsSnrMeasure` assigns strictly positive (in fact unit) mass to `(0, ∞)`. -/
theorem rrsSnrMeasure_Ioi_zero_pos (f : FsoLink) (dir : LinkDirection) :
    0 < f.rrsSnrMeasure dir (Set.Ioi 0) := by
  have hcompl : f.rrsSnrMeasure dir (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    have hae := f.ae_pos_rrsSnrMeasure dir
    rw [ae_iff] at hae
    convert hae using 2
    ext γ; simp
  have huniv : f.rrsSnrMeasure dir Set.univ = 1 := measure_univ
  rw [← Set.union_compl_self (Set.Ioi (0 : ℝ)),
    measure_union disjoint_compl_right measurableSet_Ioi.compl, hcompl, add_zero] at huniv
  rw [huniv]
  exact zero_lt_one

/-- The identity random variable on `(ℝ, f.rrsSnrMeasure dir)` admits a Lebesgue PDF. -/
theorem hasPDF_rrsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    HasPDF (id : ℝ → ℝ) (f.rrsSnrMeasure dir) volume :=
  hasPDF_of_map_eq_withDensity aemeasurable_id _
    (f.measurable_rrsSnrPDFExact dir).ennreal_ofReal.aemeasurable
    (by rw [Measure.map_id, f.rrsSnrMeasure_eq_withDensity dir])

/-- Almost-everywhere Lebesgue PDF of `f.rrsSnrMeasure dir`. -/
theorem pdf_rrsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    pdf (id : ℝ → ℝ) (f.rrsSnrMeasure dir) volume =ᵐ[volume]
      fun γ ↦ ENNReal.ofReal (f.rrsSnrPDFExact dir γ) := by
  let _ : HasPDF (id : ℝ → ℝ) (f.rrsSnrMeasure dir) volume := f.hasPDF_rrsSnrMeasure dir
  exact (pdf.eq_of_map_eq_withDensity' _
    (f.measurable_rrsSnrPDFExact dir).ennreal_ofReal.aemeasurable).mp
    (by rw [Measure.map_id, f.rrsSnrMeasure_eq_withDensity dir])

/-- Global continuity of the cumulative distribution function of `f.rrsSnrMeasure dir`. -/
theorem continuous_cdf_rrsSnrMeasure (f : FsoLink) (dir : LinkDirection) :
    Continuous (cdf (f.rrsSnrMeasure dir)) :=
  Measure.continuous_cdf_of_noAtoms (f.rrsSnrMeasure dir)

/-- Closed-form unified Gaussian CDF (Eq. (26)) of the instantaneous RRS SNR `γ̂_{j,k}` on `(0, ∞)`
(`2j`-th root `2` on downlink, `4` on uplink). -/
theorem cdf_rrsSnrMeasure_of_pos (f : FsoLink) (dir : LinkDirection) {γ : ℝ} (hγ : 0 < γ) :
    cdf (f.rrsSnrMeasure dir) γ =
      cdf (gaussianReal 0 1)
        ((√((γ / f.rrsAvgSnr dir) ^ ((1 : ℝ) / dir.rrsSnrPower) / (f.beta * f.pathLoss dir)) -
          √(f.beta * f.pathLoss dir / (γ / f.rrsAvgSnr dir) ^ ((1 : ℝ) / dir.rrsSnrPower))) /
          f.alpha) := by
  rw [rrsSnrMeasure_def, f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure dir,
    ProbabilityTheory.cdf_map_const_mul_pow_birnbaumSaundersMeasure f.alpha_pos
      (mul_pos f.beta_pos (f.pathLoss_pos dir)) (f.rrsAvgSnr_pos dir) dir.rrsSnrPower_pos γ,
    ite_eq_left hγ]

/-- On `(-∞, 0]`, the CDF of `f.rrsSnrMeasure dir` vanishes. -/
theorem cdf_rrsSnrMeasure_of_nonpos (f : FsoLink) (dir : LinkDirection) {γ : ℝ} (hγ : γ ≤ 0) :
    cdf (f.rrsSnrMeasure dir) γ = 0 := by
  rw [rrsSnrMeasure_def, f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure dir,
    ProbabilityTheory.cdf_map_const_mul_pow_birnbaumSaundersMeasure f.alpha_pos
      (mul_pos f.beta_pos (f.pathLoss_pos dir)) (f.rrsAvgSnr_pos dir) dir.rrsSnrPower_pos γ,
    ite_eq_right hγ.not_gt]

/-- Unified closed-form RRS SNR CDF over all of `ℝ` (Eq. (26)). -/
theorem cdf_rrsSnrMeasure_eq (f : FsoLink) (dir : LinkDirection) (γ : ℝ) :
    cdf (f.rrsSnrMeasure dir) γ =
      if 0 < γ then
        cdf (gaussianReal 0 1)
          ((√((γ / f.rrsAvgSnr dir) ^ ((1 : ℝ) / dir.rrsSnrPower) / (f.beta * f.pathLoss dir)) -
            √(f.beta * f.pathLoss dir / (γ / f.rrsAvgSnr dir) ^ ((1 : ℝ) / dir.rrsSnrPower))) /
            f.alpha)
      else 0 := by
  by_cases hγ : 0 < γ
  · rw [ite_eq_left hγ, f.cdf_rrsSnrMeasure_of_pos dir hγ]
  · rw [ite_eq_right hγ, f.cdf_rrsSnrMeasure_of_nonpos dir (not_lt.mp hγ)]

/-- Strict atmospheric path-loss antitonicity of the RRS SNR CDF: smaller path-loss gain
`I_{l,j}` (harsher weather or longer link) strictly increases outage probability
`cdf (rrsSnrMeasure)` at every positive SNR threshold `γ > 0`. -/
theorem cdf_rrsSnrMeasure_lt_of_pathLoss_lt (f₁ f₂ : FsoLink) (dir : LinkDirection)
    (hα : f₁.alpha = f₂.alpha) (hβ : f₁.beta = f₂.beta)
    (hsnr : f₁.rrsAvgSnr dir = f₂.rrsAvgSnr dir)
    (hpl : f₂.pathLoss dir < f₁.pathLoss dir) {γ : ℝ} (hγ : 0 < γ) :
    cdf (f₁.rrsSnrMeasure dir) γ < cdf (f₂.rrsSnrMeasure dir) γ := by
  rw [f₁.cdf_rrsSnrMeasure_of_pos dir hγ, f₂.cdf_rrsSnrMeasure_of_pos dir hγ]
  set r := (γ / f₁.rrsAvgSnr dir) ^ ((1 : ℝ) / dir.rrsSnrPower)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hγ (f₁.rrsAvgSnr_pos dir)) _
  have hr2 : (γ / f₂.rrsAvgSnr dir) ^ ((1 : ℝ) / dir.rrsSnrPower) = r := by rw [← hsnr]
  rw [hr2, ← hα, ← hβ]
  set l₁ := f₁.beta * f₁.pathLoss dir
  set l₂ := f₁.beta * f₂.pathLoss dir
  have hl₁ : 0 < l₁ := mul_pos f₁.beta_pos (f₁.pathLoss_pos dir)
  have hl₂ : 0 < l₂ := mul_pos f₁.beta_pos (f₂.pathLoss_pos dir)
  have hl₂_lt : l₂ < l₁ := mul_lt_mul_of_pos_left hpl f₁.beta_pos
  have hterm1 : √(r / l₁) < √(r / l₂) :=
    Real.sqrt_lt_sqrt (div_nonneg hr.le hl₁.le) (div_lt_div_of_pos_left hr hl₂ hl₂_lt)
  have hterm2 : √(l₂ / r) < √(l₁ / r) :=
    Real.sqrt_lt_sqrt (div_nonneg hl₂.le hr.le) (div_lt_div_of_pos_right hl₂_lt hr)
  have harg : (√(r / l₁) - √(l₁ / r)) / f₁.alpha < (√(r / l₂) - √(l₂ / r)) / f₁.alpha :=
    div_lt_div_of_pos_right (by linarith) f₁.alpha_pos
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal (0 : ℝ) one_ne_zero) harg

/-! ### 3. Printed RRS SNR PDF Formulas (Eqs. (24) and (25)) and Scaling Discrepancies -/

/-- Printed RRS downlink SNR density from Eq. (24), which mixes `I_{l,1}` and `I_{l,2}` and omits
the `1 / (√(γ̃_{1,k}) * √γ)` factor from the `(1/2) / √(γ̃_{1,k} * γ)` Jacobian. -/
def rrsDownSnrPDFPaper (f : FsoLink) (γ : ℝ) : ℝ :=
  if 0 < γ then
    (1 / (4 * √(2 * π) * f.alpha * f.beta * f.pathLoss .downlink)) *
      ((f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink) / √γ) ^ ((1 : ℝ) / 2) +
        (f.beta * f.pathLoss .uplink * √(f.rrsAvgSnr .downlink) / √γ) ^ ((3 : ℝ) / 2)) *
      Real.exp (-((√γ / (f.beta * f.pathLoss .uplink * √(f.rrsAvgSnr .downlink)) +
        f.beta * f.pathLoss .uplink * √(f.rrsAvgSnr .downlink) / √γ - 2) / (2 * f.alpha ^ 2)))
  else 0

theorem rrsDownSnrPDFPaper_def (f : FsoLink) (γ : ℝ) :
    f.rrsDownSnrPDFPaper γ =
      if 0 < γ then
        (1 / (4 * √(2 * π) * f.alpha * f.beta * f.pathLoss .downlink)) *
          ((f.beta * f.pathLoss .downlink * √(f.rrsAvgSnr .downlink) / √γ) ^ ((1 : ℝ) / 2) +
            (f.beta * f.pathLoss .uplink * √(f.rrsAvgSnr .downlink) / √γ) ^ ((3 : ℝ) / 2)) *
          Real.exp (-((√γ / (f.beta * f.pathLoss .uplink * √(f.rrsAvgSnr .downlink)) +
            f.beta * f.pathLoss .uplink * √(f.rrsAvgSnr .downlink) / √γ - 2) /
            (2 * f.alpha ^ 2)))
      else 0 := by rfl

/-- Scaling identity for Eq. (24) under symmetric attenuation `I_{l,1} = I_{l,2}`:
`f.rrsDownSnrPDFPaper γ = √(f.rrsAvgSnr .downlink) * √γ * f.rrsDownSnrPDFExact γ` for `0 < γ`. -/
theorem rrsDownSnrPDFPaper_eq_of_pathLoss_eq (f : FsoLink)
    (hpl : f.pathLoss .uplink = f.pathLoss .downlink) {γ : ℝ} (hγ : 0 < γ) :
    f.rrsDownSnrPDFPaper γ =
      √(f.rrsAvgSnr .downlink) * √γ * f.rrsDownSnrPDFExact γ := by
  rw [rrsDownSnrPDFPaper_def, rrsDownSnrPDFExact_def, ite_eq_left hγ, ite_eq_left hγ, hpl]
  have hsqγ : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsqc : √(f.rrsAvgSnr .downlink) ≠ 0 :=
    (Real.sqrt_pos.mpr (f.rrsAvgSnr_pos .downlink)).ne'
  have hpi : (√(2 * π) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [f.alpha_pos.ne', f.beta_pos.ne', (f.pathLoss_pos .downlink).ne',
    hsqγ, hsqc, hpi]

/-- Exact Lebesgue integral of `f.rrsDownSnrPDFPaper` under symmetric atmospheric attenuation
`I_{l,1} = I_{l,2}`: it equals
`f.rrsAvgSnr .downlink * f.beta * f.pathLoss .downlink * (1 + f.alpha ^ 2 / 2)` instead of `1`. -/
theorem integral_rrsDownSnrPDFPaper_eq_of_pathLoss_eq (f : FsoLink)
    (hpl : f.pathLoss .uplink = f.pathLoss .downlink) :
    ∫ γ, f.rrsDownSnrPDFPaper γ =
      f.rrsAvgSnr .downlink * (f.beta * f.pathLoss .downlink * (1 + f.alpha ^ 2 / 2)) := by
  have hc : 0 < f.rrsAvgSnr .downlink := f.rrsAvgSnr_pos .downlink
  have hβl : 0 < f.beta * f.pathLoss .downlink := mul_pos f.beta_pos (f.pathLoss_pos .downlink)
  let μ := ProbabilityTheory.birnbaumSaundersMeasure f.alpha (f.beta * f.pathLoss .downlink)
  have _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_birnbaumSaundersMeasure f.alpha_pos hβl
  have hpush : ∫ γ, f.rrsDownSnrPDFPaper γ =
      f.rrsAvgSnr .downlink * ∫ x, x ∂μ := by
    have hae_pos : ∀ᵐ x ∂μ, 0 < x :=
      ProbabilityTheory.ae_pos_birnbaumSaundersMeasure f.alpha (f.beta * f.pathLoss .downlink)
    have hpush_id : ∫ x, x ∂μ =
        ∫ y, (y / f.rrsAvgSnr .downlink) ^ ((1 : ℝ) / 2)
          ∂(μ.map (fun x ↦ f.rrsAvgSnr .downlink * x ^ 2)) := by
      rw [integral_map (by fun_prop)]
      · refine integral_congr_ae ?_
        filter_upwards [hae_pos] with x hx
        rw [mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
        norm_num
      · exact AEMeasurable.aestronglyMeasurable (by fun_prop)
    have hmap_eq : μ.map (fun x ↦ f.rrsAvgSnr .downlink * x ^ 2) = f.rrsSnrMeasure .downlink := by
      rw [rrsSnrMeasure_def, f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure .downlink,
        LinkDirection.rrsSnrPower_downlink]
    rw [hpush_id, hmap_eq]
    have hdens : ∫ y, (y / f.rrsAvgSnr .downlink) ^ ((1 : ℝ) / 2) ∂f.rrsSnrMeasure .downlink =
        ∫ y, ((y / f.rrsAvgSnr .downlink) ^ ((1 : ℝ) / 2) * f.rrsDownSnrPDFExact y) := by
      rw [f.rrsSnrMeasure_eq_withDensity .downlink,
        TauCeti.Probability.integral_withDensity_ofReal]
      · simp_rw [rrsSnrPDFExact_downlink, smul_eq_mul, mul_comm (f.rrsDownSnrPDFExact _)]
      · exact (f.measurable_rrsSnrPDFExact .downlink).aemeasurable
      · refine ae_of_all _ fun y ↦ ?_
        rw [rrsSnrPDFExact_downlink, f.rrsDownSnrPDFExact_eq_pushforward y]
        split_ifs with hy
        · exact mul_nonneg (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _) (by positivity)
        · exact le_rfl
    have heq_fn : ∫ γ, f.rrsDownSnrPDFPaper γ =
        f.rrsAvgSnr .downlink *
          ∫ y, (y / f.rrsAvgSnr .downlink) ^ ((1 : ℝ) / 2) * f.rrsDownSnrPDFExact y := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ γ : ℝ ∂volume, γ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with γ hγ_ne
      rcases lt_or_gt_of_ne hγ_ne with hγ | hγ
      · rw [rrsDownSnrPDFPaper_def, ite_eq_right hγ.not_gt,
          f.rrsDownSnrPDFExact_def, ite_eq_right hγ.not_gt, mul_zero, mul_zero]
      · rw [f.rrsDownSnrPDFPaper_eq_of_pathLoss_eq hpl hγ, ← Real.sqrt_eq_rpow,
          Real.sqrt_div hγ.le]
        have hsqc : √(f.rrsAvgSnr .downlink) ^ 2 = f.rrsAvgSnr .downlink := Real.sq_sqrt hc.le
        have hsqc_ne : √(f.rrsAvgSnr .downlink) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
        field_simp [hc.ne', hsqc_ne]
        rw [hsqc]
        ring
    rw [heq_fn, hdens]
  rw [hpush, ProbabilityTheory.integral_id_birnbaumSaundersMeasure f.alpha_pos hβl]

/-- Counterexample showing `∫ γ, rrsDownSnrPDFPaper γ > 1` on `table3FsoLink`. -/
theorem exists_table3FsoLink_integral_rrsDownSnrPDFPaper_gt_one (w : WeatherRegime) :
    ∃ (P : ℝ) (hP : 0 < P), 1 < ∫ γ, (table3FsoLink w P hP).rrsDownSnrPDFPaper γ := by
  set f₁ := table3FsoLink w 1 one_pos
  set m := f₁.beta * f₁.pathLoss .downlink * (1 + f₁.alpha ^ 2 / 2)
  have hm : 0 < m := mul_pos (mul_pos f₁.beta_pos (f₁.pathLoss_pos .downlink)) (by positivity)
  refine ⟨2 / m, div_pos two_pos hm, ?_⟩
  set f := table3FsoLink w (2 / m) (div_pos two_pos hm)
  have hpl : f.pathLoss .uplink = f.pathLoss .downlink := by
    simp [f, FsoLink.pathLoss_def, table3FsoLink_def]
  rw [f.integral_rrsDownSnrPDFPaper_eq_of_pathLoss_eq hpl]
  have hsnr : f.rrsAvgSnr .downlink = 2 / m := by
    simp [f, FsoLink.rrsAvgSnr_downlink, table3FsoLink_def]
  have hm_eq : f.beta * f.pathLoss .downlink * (1 + f.alpha ^ 2 / 2) = m := by
    simp [f, f₁, m, FsoLink.pathLoss_def, table3FsoLink_def]
  rw [hsnr, hm_eq, div_mul_cancel₀ 2 hm.ne']
  norm_num

/-- Printed RRS uplink SNR density from Eq. (25), which writes `√(γ̃_{2,k})` in the leading
numerator instead of the denominator (`1 / γ̃_{2,k}` Jacobian omission). -/
def rrsUpSnrPDFPaper (f : FsoLink) (γ : ℝ) : ℝ :=
  if 0 < γ then
    (√(f.rrsAvgSnr .uplink) /
      (8 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink * √γ)) *
      ((f.beta * f.pathLoss .uplink * (f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) /
          γ ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) +
        (f.beta * f.pathLoss .uplink * (f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) /
          γ ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)) *
      Real.exp (-((γ ^ ((1 : ℝ) / 4) /
          (f.beta * f.pathLoss .uplink * (f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4)) +
        f.beta * f.pathLoss .uplink * (f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) /
          γ ^ ((1 : ℝ) / 4) - 2) / (2 * f.alpha ^ 2)))
  else 0

theorem rrsUpSnrPDFPaper_def (f : FsoLink) (γ : ℝ) :
    f.rrsUpSnrPDFPaper γ =
      if 0 < γ then
        (√(f.rrsAvgSnr .uplink) /
          (8 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink * √γ)) *
          ((f.beta * f.pathLoss .uplink * (f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) /
              γ ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) +
            (f.beta * f.pathLoss .uplink * (f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) /
              γ ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)) *
          Real.exp (-((γ ^ ((1 : ℝ) / 4) /
              (f.beta * f.pathLoss .uplink * (f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4)) +
            f.beta * f.pathLoss .uplink * (f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) /
              γ ^ ((1 : ℝ) / 4) - 2) / (2 * f.alpha ^ 2)))
      else 0 := by rfl

/-- Exact scaling discrepancy for Eq. (25): for every `γ > 0`,
`f.rrsUpSnrPDFPaper γ = f.rrsAvgSnr .uplink * (γ / f.rrsAvgSnr .uplink) ^ (1 / 4) *`
`f.rrsUpSnrPDFExact γ`. -/
theorem rrsUpSnrPDFPaper_eq (f : FsoLink) {γ : ℝ} (hγ : 0 < γ) :
    f.rrsUpSnrPDFPaper γ =
      f.rrsAvgSnr .uplink * (γ / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) *
        f.rrsUpSnrPDFExact γ := by
  rw [rrsUpSnrPDFPaper_def, rrsUpSnrPDFExact_def, ite_eq_left hγ, ite_eq_left hγ]
  set c := f.rrsAvgSnr .uplink
  have hc : 0 < c := f.rrsAvgSnr_pos .uplink
  have hpow : (γ / c) ^ ((1 : ℝ) / 4) = γ ^ ((1 : ℝ) / 4) / c ^ ((1 : ℝ) / 4) :=
    Real.div_rpow hγ.le hc.le _
  have h1 : f.beta * f.pathLoss .uplink / (γ / c) ^ ((1 : ℝ) / 4) =
      f.beta * f.pathLoss .uplink * c ^ ((1 : ℝ) / 4) / γ ^ ((1 : ℝ) / 4) := by
    rw [hpow]; field_simp [(Real.rpow_pos_of_pos hc _).ne']
  have h2 : (γ / c) ^ ((1 : ℝ) / 4) / (f.beta * f.pathLoss .uplink) =
      γ ^ ((1 : ℝ) / 4) / (f.beta * f.pathLoss .uplink * c ^ ((1 : ℝ) / 4)) := by
    rw [hpow]; field_simp [(Real.rpow_pos_of_pos hc _).ne', (f.pathLoss_pos .uplink).ne',
      f.beta_pos.ne']
  rw [h1, h2]
  have h4c : (c ^ ((1 : ℝ) / 4)) ^ 2 = √c := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc.le, Real.sqrt_eq_rpow]
    norm_num
  have h4γ : (γ ^ ((1 : ℝ) / 4)) ^ 2 = √γ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hγ.le, Real.sqrt_eq_rpow]
    norm_num
  have hsq : √c * (c ^ ((1 : ℝ) / 4)) ^ 2 * γ = √γ * c * (γ ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [h4c, h4γ]
    calc √c * √c * γ = c * γ := by rw [Real.mul_self_sqrt hc.le]
      _ = c * (√γ * √γ) := by rw [Real.mul_self_sqrt hγ.le]
      _ = √γ * c * √γ := by ring
  have hpi : (√(2 * π) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc4 : c ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hγ4 : γ ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hγ _).ne'
  have hsqγ : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  suffices hpre :
      √c / (8 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink * √γ) =
        c * (γ / c) ^ ((1 : ℝ) / 4) *
          ((γ / c) ^ ((1 : ℝ) / 4) /
            (8 * √(2 * π) * f.alpha * f.beta * f.pathLoss .uplink * γ)) by
    linear_combination
      ((f.beta * f.pathLoss .uplink * c ^ ((1 : ℝ) / 4) / γ ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) +
          (f.beta * f.pathLoss .uplink * c ^ ((1 : ℝ) / 4) / γ ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2)) *
        Real.exp (-((γ ^ ((1 : ℝ) / 4) / (f.beta * f.pathLoss .uplink * c ^ ((1 : ℝ) / 4)) +
          f.beta * f.pathLoss .uplink * c ^ ((1 : ℝ) / 4) / γ ^ ((1 : ℝ) / 4) - 2) /
          (2 * f.alpha ^ 2))) *
        hpre
  rw [hpow]
  field_simp [f.alpha_pos.ne', f.beta_pos.ne', (f.pathLoss_pos .uplink).ne', hc.ne', hγ.ne',
    hc4, hγ4, hsqγ, hpi]
  exact hsq

/-- Exact Lebesgue integral of `f.rrsUpSnrPDFPaper`: it equals
`f.rrsAvgSnr .uplink * f.beta * f.pathLoss .uplink * (1 + f.alpha ^ 2 / 2)` instead of `1`. -/
theorem integral_rrsUpSnrPDFPaper_eq (f : FsoLink) :
    ∫ γ, f.rrsUpSnrPDFPaper γ =
      f.rrsAvgSnr .uplink * (f.beta * f.pathLoss .uplink * (1 + f.alpha ^ 2 / 2)) := by
  have hc : 0 < f.rrsAvgSnr .uplink := f.rrsAvgSnr_pos .uplink
  have hβl : 0 < f.beta * f.pathLoss .uplink := mul_pos f.beta_pos (f.pathLoss_pos .uplink)
  let μ := ProbabilityTheory.birnbaumSaundersMeasure f.alpha (f.beta * f.pathLoss .uplink)
  have _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_birnbaumSaundersMeasure f.alpha_pos hβl
  have hpush : ∫ γ, f.rrsUpSnrPDFPaper γ =
      f.rrsAvgSnr .uplink * ∫ x, x ∂μ := by
    have hae_pos : ∀ᵐ x ∂μ, 0 < x :=
      ProbabilityTheory.ae_pos_birnbaumSaundersMeasure f.alpha (f.beta * f.pathLoss .uplink)
    have hpush_id : ∫ x, x ∂μ =
        ∫ y, (y / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4)
          ∂(μ.map (fun x ↦ f.rrsAvgSnr .uplink * x ^ 4)) := by
      rw [integral_map (by fun_prop)]
      · refine integral_congr_ae ?_
        filter_upwards [hae_pos] with x hx
        rw [mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]
        norm_num
      · exact AEMeasurable.aestronglyMeasurable (by fun_prop)
    have hmap_eq : μ.map (fun x ↦ f.rrsAvgSnr .uplink * x ^ 4) = f.rrsSnrMeasure .uplink := by
      rw [rrsSnrMeasure_def, f.rrsSinglePathMeasure_eq_birnbaumSaundersMeasure .uplink,
        LinkDirection.rrsSnrPower_uplink]
    rw [hpush_id, hmap_eq]
    have hdens : ∫ y, (y / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) ∂f.rrsSnrMeasure .uplink =
        ∫ y, ((y / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) * f.rrsUpSnrPDFExact y) := by
      rw [f.rrsSnrMeasure_eq_withDensity .uplink,
        TauCeti.Probability.integral_withDensity_ofReal]
      · simp_rw [rrsSnrPDFExact_uplink, smul_eq_mul, mul_comm (f.rrsUpSnrPDFExact _)]
      · exact (f.measurable_rrsSnrPDFExact .uplink).aemeasurable
      · refine ae_of_all _ fun y ↦ ?_
        rw [rrsSnrPDFExact_uplink, f.rrsUpSnrPDFExact_eq_pushforward y]
        split_ifs with hy
        · exact mul_nonneg (ProbabilityTheory.birnbaumSaundersPDFReal_nonneg _ _ _) (by positivity)
        · exact le_rfl
    have heq_fn : ∫ γ, f.rrsUpSnrPDFPaper γ =
        f.rrsAvgSnr .uplink *
          ∫ y, (y / f.rrsAvgSnr .uplink) ^ ((1 : ℝ) / 4) * f.rrsUpSnrPDFExact y := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ γ : ℝ ∂volume, γ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with γ hγ_ne
      rcases lt_or_gt_of_ne hγ_ne with hγ | hγ
      · rw [rrsUpSnrPDFPaper_def, ite_eq_right hγ.not_gt,
          f.rrsUpSnrPDFExact_def, ite_eq_right hγ.not_gt, mul_zero, mul_zero]
      · rw [f.rrsUpSnrPDFPaper_eq hγ, mul_assoc]
    rw [heq_fn, hdens]
  rw [hpush, ProbabilityTheory.integral_id_birnbaumSaundersMeasure f.alpha_pos hβl]

/-- Counterexample showing `∫ γ, rrsUpSnrPDFPaper γ > 1` on `table3FsoLink`. -/
theorem exists_table3FsoLink_integral_rrsUpSnrPDFPaper_gt_one (w : WeatherRegime) :
    ∃ (P : ℝ) (hP : 0 < P), 1 < ∫ γ, (table3FsoLink w P hP).rrsUpSnrPDFPaper γ := by
  set f₁ := table3FsoLink w 1 one_pos
  set m := f₁.beta * f₁.pathLoss .uplink * (1 + f₁.alpha ^ 2 / 2)
  have hm : 0 < m := mul_pos (mul_pos f₁.beta_pos (f₁.pathLoss_pos .uplink)) (by positivity)
  refine ⟨8 / m, div_pos (by norm_num) hm, ?_⟩
  set f := table3FsoLink w (8 / m) (div_pos (by norm_num) hm)
  rw [f.integral_rrsUpSnrPDFPaper_eq]
  have hsnr : f.rrsAvgSnr .uplink = (1 / 4) * (8 / m) := by
    simp only [f, FsoLink.rrsAvgSnr_uplink, table3FsoLink_def]
    norm_num
  have hm_eq : f.beta * f.pathLoss .uplink * (1 + f.alpha ^ 2 / 2) = m := by
    simp [f, f₁, m, FsoLink.pathLoss_def, table3FsoLink_def]
  rw [hsnr, hm_eq, show (1 / 4 : ℝ) * (8 / m) * m = 2 * (m / m) by ring, div_self hm.ne',
    mul_one]
  norm_num

end FsoLink

end Papers.arxiv_2104_13236

end

