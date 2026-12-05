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

public import PaperLib.Probability.Distributions.BirnbaumSaunders
public import PaperLib.Probability.Distributions.LogNormalPower
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2104_13236.ChannelModels

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# FSO Link Parameters, Pointing Geometry, Signal Equations, and Triple-Hop Topology

This module formalizes under standard Lean axioms the physical parameters, atmospheric path-loss
ordering, Gaussian beam-waist and circular-aperture pointing geometry, direct-transmission (DTS)
and retro-reflection (RRS) multi-sensor signal models, core FSO channel and SNR probability
measures, and the composite triple-hop UWOC–FSO–RF link tuple for a UAV-assisted underwater sensor
network (UWSN).

## Main declarations

* `Papers.arxiv_2104_13236.FsoLink`, `Papers.arxiv_2104_13236.table3FsoLink`: FSO link-budget
  and pointing-geometry parameters, Beer–Lambert atmospheric path loss, detector ratio, equivalent
  beam waist, pointing jitter ratio, Birnbaum–Saunders turbulence measure, bounded power-law
  pointing measure, DTS/RRS channel and SNR probability measures, and unified `FsoLink.snrMeasure`.
* `Papers.arxiv_2104_13236.FsoLink.dtsReceivedSignal`,
  `Papers.arxiv_2104_13236.FsoLink.dtsInstantaneousSnr`,
  `Papers.arxiv_2104_13236.FsoLink.rrsReceivedUpSignal`,
  `Papers.arxiv_2104_13236.FsoLink.rrsInstantaneousUpSnr`: multi-channel WDM FSO received signal
  vectors, diagonal MRR OOK modulation matrix action, and active-symbol instantaneous SNR formulas.
* `Papers.arxiv_2104_13236.table3FsoLink_pathLoss_foggy_lt_snowy`,
  `Papers.arxiv_2104_13236.table3FsoLink_pathLoss_snowy_lt_clear`,
  `Papers.arxiv_2104_13236.FsoLink.beamWaist_sq_lt_eqBeamWaistSq`,
  `Papers.arxiv_2104_13236.table3FsoLink_pointingRatio_sq_ge`,
  `Papers.arxiv_2104_13236.eight_div_three_lt_table3FsoLink_pointingRatio_sq`,
  `Papers.arxiv_2104_13236.radialAlignment_mem_Icc_iff`: weather attenuation ordering, Gaussian
  equivalent beam-waist strict inequality, benchmark pointing-ratio bounds, and detector radial
  alignment interval characterization.
* `Papers.arxiv_2104_13236.TripleHopLink`, `Papers.arxiv_2104_13236.table3TripleHopLink`:
  end-to-end UWOC–FSO–RF link tuple and benchmark instantiation.

## Source correspondence

* `Manuscript.tex` (`arXiv:2104.13236v1`):
  - Section 2-B, Eqs. (11)–(14), (16)–(17), (20), (23), Table 1, and
    Section 4 Footnote 3: `FsoLink`, `table3FsoLink`, `FsoLink.attenuation`, `FsoLink.pathLoss`,
    `FsoLink.detectorParam`, `FsoLink.pointingFraction`, `FsoLink.eqBeamWaistSq`,
    `FsoLink.pointingRatio`, `FsoLink.dtsGamma0`, `FsoLink.dtsAvgSnr`, `FsoLink.rrsAvgSnr`,
    `FsoLink.dtsReceivedSignal`, `FsoLink.dtsInstantaneousSnr`, `FsoLink.rrsReceivedUpSignal`,
    `FsoLink.rrsInstantaneousUpSnr`, `FsoLink.turbulenceMeasure`, `FsoLink.pointingMeasure`,
    `FsoLink.dtsChannelMeasure`, `FsoLink.dtsSnrMeasure`, `FsoLink.rrsSinglePathMeasure`,
    `FsoLink.rrsUpSquaredChannelMeasure`, `FsoLink.rrsSnrMeasure`, `FsoLink.snrMeasure`,
    `table3FsoLink_pathLoss_foggy_lt_snowy`, `table3FsoLink_pathLoss_snowy_lt_clear`,
    `FsoLink.beamWaist_sq_lt_eqBeamWaistSq`, `FsoLink.beamWaist_sq_le_eqBeamWaistSq`,
    `table3FsoLink_pointingRatio_sq_ge`, `eight_div_three_lt_table3FsoLink_pointingRatio_sq`,
    `radialAlignment_mem_Icc_iff`.
  - Section 2, Fig. 1, and Table 1: `TripleHopLink`, `table3TripleHopLink`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_13236

/-! ### 1. FSO Link Parameters, Signal Models, and Core Measures -/

/-- Physical, atmospheric, and pointing-geometry parameters of the full-duplex AUV--UAV free-space
optical (FSO) relay link. -/
structure FsoLink where
  /-- Downlink atmospheric attenuation coefficient `α_{au,1}` (in nepers per kilometer). -/
  attenuationDown : ℝ
  /-- Uplink atmospheric attenuation coefficient `α_{au,2}` (in nepers per kilometer). -/
  attenuationUp : ℝ
  /-- Average AUV--UAV link distance `d_{au}` (in kilometers). -/
  distance : ℝ
  /-- Birnbaum–Saunders turbulence shape parameter `α`. -/
  alpha : ℝ
  /-- Birnbaum–Saunders turbulence scale parameter `β`. -/
  beta : ℝ
  /-- Gaussian FSO beam waist `w_z` at propagation distance `z`. -/
  beamWaist : ℝ
  /-- Receiver circular detector aperture radius `r_a`. -/
  apertureRadius : ℝ
  /-- Alignment-based radial distance `r_s` at the detector. -/
  radialDistance : ℝ
  /-- Pointing jitter displacement standard deviation `σ_s`. -/
  pointingJitterStd : ℝ
  /-- Downlink optical-to-electrical conversion coefficient `μ_1`. -/
  oeConversionDown : ℝ
  /-- Uplink optical-to-electrical conversion coefficient `μ_2`. -/
  oeConversionUp : ℝ
  /-- Downlink active OOK optical transmit power `P̂_1`. -/
  txPowerDown : ℝ
  /-- Uplink active OOK optical transmit power `P̂_2`. -/
  txPowerUp : ℝ
  /-- Downlink additive Gaussian noise variance `Φ_1^2`. -/
  noiseVarDown : ℝ
  /-- Uplink additive Gaussian noise variance `Φ_2^2`. -/
  noiseVarUp : ℝ
  /-- Corner-cube retro-reflector (CCR) reflection factor `R`. -/
  ccrReflection : ℝ
  /-- Positivity of downlink attenuation. -/
  attenuationDown_pos : 0 < attenuationDown
  /-- Positivity of uplink attenuation. -/
  attenuationUp_pos : 0 < attenuationUp
  /-- Positivity of AUV--UAV distance. -/
  distance_pos : 0 < distance
  /-- Positivity of Birnbaum–Saunders shape parameter. -/
  alpha_pos : 0 < alpha
  /-- Positivity of Birnbaum–Saunders scale parameter. -/
  beta_pos : 0 < beta
  /-- Positivity of FSO beam waist. -/
  beamWaist_pos : 0 < beamWaist
  /-- Positivity of detector aperture radius. -/
  apertureRadius_pos : 0 < apertureRadius
  /-- Positivity of detector radial distance. -/
  radialDistance_pos : 0 < radialDistance
  /-- Positivity of pointing jitter standard deviation. -/
  pointingJitterStd_pos : 0 < pointingJitterStd
  /-- Positivity of downlink O/E conversion coefficient. -/
  oeConversionDown_pos : 0 < oeConversionDown
  /-- Positivity of uplink O/E conversion coefficient. -/
  oeConversionUp_pos : 0 < oeConversionUp
  /-- Positivity of downlink transmit power. -/
  txPowerDown_pos : 0 < txPowerDown
  /-- Positivity of uplink transmit power. -/
  txPowerUp_pos : 0 < txPowerUp
  /-- Positivity of downlink noise variance. -/
  noiseVarDown_pos : 0 < noiseVarDown
  /-- Positivity of uplink noise variance. -/
  noiseVarUp_pos : 0 < noiseVarUp
  /-- Positivity of CCR reflection factor. -/
  ccrReflection_pos : 0 < ccrReflection

/-- Benchmark AUV--UAV FSO link parameters under weather regime `w` and normalized transmit power
`P > 0`. -/
def table3FsoLink (w : WeatherRegime) (P : ℝ) (hP : 0 < P) : FsoLink where
  attenuationDown := dbPerKmToNpPerKm w.attenuationDbPerKm
  attenuationUp := dbPerKmToNpPerKm w.attenuationDbPerKm
  distance := 3 / 2
  alpha := 6866 / 10000
  beta := 8093 / 10000
  beamWaist := 5 / 4
  apertureRadius := 1 / 5
  radialDistance := 21 / 20
  pointingJitterStd := 3 / 10
  oeConversionDown := 1
  oeConversionUp := 1
  txPowerDown := P
  txPowerUp := P
  noiseVarDown := 1
  noiseVarUp := 1
  ccrReflection := 1 / 2
  attenuationDown_pos := dbPerKmToNpPerKm_pos w.attenuationDbPerKm_pos
  attenuationUp_pos := dbPerKmToNpPerKm_pos w.attenuationDbPerKm_pos
  distance_pos := by norm_num
  alpha_pos := by norm_num
  beta_pos := by norm_num
  beamWaist_pos := by norm_num
  apertureRadius_pos := by norm_num
  radialDistance_pos := by norm_num
  pointingJitterStd_pos := by norm_num
  oeConversionDown_pos := by norm_num
  oeConversionUp_pos := by norm_num
  txPowerDown_pos := hP
  txPowerUp_pos := hP
  noiseVarDown_pos := by norm_num
  noiseVarUp_pos := by norm_num
  ccrReflection_pos := by norm_num

/-- Unfolding structure literal for `table3FsoLink`. -/
theorem table3FsoLink_def (w : WeatherRegime) (P : ℝ) (hP : 0 < P) :
    table3FsoLink w P hP =
      { attenuationDown := dbPerKmToNpPerKm w.attenuationDbPerKm
        attenuationUp := dbPerKmToNpPerKm w.attenuationDbPerKm
        distance := 3 / 2
        alpha := 6866 / 10000
        beta := 8093 / 10000
        beamWaist := 5 / 4
        apertureRadius := 1 / 5
        radialDistance := 21 / 20
        pointingJitterStd := 3 / 10
        oeConversionDown := 1
        oeConversionUp := 1
        txPowerDown := P
        txPowerUp := P
        noiseVarDown := 1
        noiseVarUp := 1
        ccrReflection := 1 / 2
        attenuationDown_pos := dbPerKmToNpPerKm_pos w.attenuationDbPerKm_pos
        attenuationUp_pos := dbPerKmToNpPerKm_pos w.attenuationDbPerKm_pos
        distance_pos := by norm_num
        alpha_pos := by norm_num
        beta_pos := by norm_num
        beamWaist_pos := by norm_num
        apertureRadius_pos := by norm_num
        radialDistance_pos := by norm_num
        pointingJitterStd_pos := by norm_num
        oeConversionDown_pos := by norm_num
        oeConversionUp_pos := by norm_num
        txPowerDown_pos := hP
        txPowerUp_pos := hP
        noiseVarDown_pos := by norm_num
        noiseVarUp_pos := by norm_num
        ccrReflection_pos := by norm_num } := by rfl

namespace FsoLink

/-- Directional atmospheric attenuation coefficient `α_{au,j}`. -/
def attenuation (f : FsoLink) : LinkDirection → ℝ
  | .downlink => f.attenuationDown
  | .uplink => f.attenuationUp

theorem attenuation_def (f : FsoLink) (dir : LinkDirection) :
    f.attenuation dir =
      match dir with
      | .downlink => f.attenuationDown
      | .uplink => f.attenuationUp := by
  cases dir <;> rfl

@[simp]
theorem attenuation_downlink (f : FsoLink) : f.attenuation .downlink = f.attenuationDown := by rfl

@[simp]
theorem attenuation_uplink (f : FsoLink) : f.attenuation .uplink = f.attenuationUp := by rfl

/-- Directional atmospheric attenuation is strictly positive. -/
theorem attenuation_pos (f : FsoLink) (dir : LinkDirection) : 0 < f.attenuation dir := by
  cases dir <;> simp [f.attenuationDown_pos, f.attenuationUp_pos]

/-- Directional optical-to-electrical conversion coefficient `μ_j`. -/
def oeConversion (f : FsoLink) : LinkDirection → ℝ
  | .downlink => f.oeConversionDown
  | .uplink => f.oeConversionUp

@[simp]
theorem oeConversion_downlink (f : FsoLink) : f.oeConversion .downlink = f.oeConversionDown := by
  rfl

@[simp]
theorem oeConversion_uplink (f : FsoLink) : f.oeConversion .uplink = f.oeConversionUp := by rfl

/-- Directional O/E conversion coefficient is strictly positive. -/
theorem oeConversion_pos (f : FsoLink) (dir : LinkDirection) : 0 < f.oeConversion dir := by
  cases dir <;> simp [f.oeConversionDown_pos, f.oeConversionUp_pos]

/-- Directional active OOK transmit power `P̂_j`. -/
def txPower (f : FsoLink) : LinkDirection → ℝ
  | .downlink => f.txPowerDown
  | .uplink => f.txPowerUp

@[simp]
theorem txPower_downlink (f : FsoLink) : f.txPower .downlink = f.txPowerDown := by rfl

@[simp]
theorem txPower_uplink (f : FsoLink) : f.txPower .uplink = f.txPowerUp := by rfl

/-- Directional transmit power is strictly positive. -/
theorem txPower_pos (f : FsoLink) (dir : LinkDirection) : 0 < f.txPower dir := by
  cases dir <;> simp [f.txPowerDown_pos, f.txPowerUp_pos]

/-- Directional additive Gaussian noise variance `Φ_j^2`. -/
def noiseVar (f : FsoLink) : LinkDirection → ℝ
  | .downlink => f.noiseVarDown
  | .uplink => f.noiseVarUp

@[simp]
theorem noiseVar_downlink (f : FsoLink) : f.noiseVar .downlink = f.noiseVarDown := by rfl

@[simp]
theorem noiseVar_uplink (f : FsoLink) : f.noiseVar .uplink = f.noiseVarUp := by rfl

/-- Directional noise variance is strictly positive. -/
theorem noiseVar_pos (f : FsoLink) (dir : LinkDirection) : 0 < f.noiseVar dir := by
  cases dir <;> simp [f.noiseVarDown_pos, f.noiseVarUp_pos]

/-- Beer–Lambert atmospheric path-loss factor `I_{l,j} = exp (-α_{au,j} * d_{au})`. -/
def pathLoss (f : FsoLink) (dir : LinkDirection) : ℝ :=
  Real.exp (-f.attenuation dir * f.distance)

theorem pathLoss_def (f : FsoLink) (dir : LinkDirection) :
    f.pathLoss dir = Real.exp (-f.attenuation dir * f.distance) := by rfl

/-- Atmospheric path loss is strictly positive. -/
theorem pathLoss_pos (f : FsoLink) (dir : LinkDirection) : 0 < f.pathLoss dir := by
  rw [pathLoss_def]
  exact Real.exp_pos _

/-- Dimensionless detector-to-beam ratio `ν = √(π / 2) * r_s / w_z`. -/
def detectorParam (f : FsoLink) : ℝ :=
  √(π / 2) * f.radialDistance / f.beamWaist

theorem detectorParam_def (f : FsoLink) :
    f.detectorParam = √(π / 2) * f.radialDistance / f.beamWaist := by rfl

/-- `detectorParam` is strictly positive. -/
theorem detectorParam_pos (f : FsoLink) : 0 < f.detectorParam := by
  rw [detectorParam_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (half_pos Real.pi_pos)) f.radialDistance_pos)
    f.beamWaist_pos

/-- Maximum collected power fraction `I_0 = erf(ν)^2` at zero radial displacement. -/
def pointingFraction (f : FsoLink) : ℝ :=
  TauCeti.Real.erf f.detectorParam ^ 2

theorem pointingFraction_def (f : FsoLink) :
    f.pointingFraction = TauCeti.Real.erf f.detectorParam ^ 2 := by rfl

/-- `pointingFraction` is strictly positive. -/
theorem pointingFraction_pos (f : FsoLink) : 0 < f.pointingFraction := by
  rw [pointingFraction_def]
  exact sq_pos_of_pos (TauCeti.Real.erf_pos f.detectorParam_pos)

/-- `pointingFraction` is strictly less than `1`. -/
theorem pointingFraction_lt_one (f : FsoLink) : f.pointingFraction < 1 := by
  rw [pointingFraction_def]
  have h0 : 0 ≤ TauCeti.Real.erf f.detectorParam :=
    TauCeti.Real.erf_nonneg f.detectorParam_pos.le
  have h1 : TauCeti.Real.erf f.detectorParam < 1 := TauCeti.Real.erf_lt_one _
  nlinarith

/-- Squared equivalent Gaussian beam waist
`w_{z,eq}^2 = w_z^2 * √(π / 4) * erf(ν) / ν * exp(ν^2)`. -/
def eqBeamWaistSq (f : FsoLink) : ℝ :=
  f.beamWaist ^ 2 * √(π / 4) * TauCeti.Real.erf f.detectorParam / f.detectorParam *
    Real.exp (f.detectorParam ^ 2)

theorem eqBeamWaistSq_def (f : FsoLink) :
    f.eqBeamWaistSq =
      f.beamWaist ^ 2 * √(π / 4) * TauCeti.Real.erf f.detectorParam / f.detectorParam *
        Real.exp (f.detectorParam ^ 2) := by rfl

/-- `eqBeamWaistSq` is strictly positive. -/
theorem eqBeamWaistSq_pos (f : FsoLink) : 0 < f.eqBeamWaistSq := by
  rw [eqBeamWaistSq_def]
  have hbw : 0 < f.beamWaist ^ 2 := sq_pos_of_pos f.beamWaist_pos
  have hpi : 0 < √(π / 4) := Real.sqrt_pos.mpr (div_pos Real.pi_pos (by norm_num))
  have herf : 0 < TauCeti.Real.erf f.detectorParam := TauCeti.Real.erf_pos f.detectorParam_pos
  exact mul_pos (div_pos (mul_pos (mul_pos hbw hpi) herf) f.detectorParam_pos) (Real.exp_pos _)

/-- Pointing-error displacement ratio `ζ = √(w_{z,eq}^2) / (2 * σ_s)`. -/
def pointingRatio (f : FsoLink) : ℝ :=
  √f.eqBeamWaistSq / (2 * f.pointingJitterStd)

theorem pointingRatio_def (f : FsoLink) :
    f.pointingRatio = √f.eqBeamWaistSq / (2 * f.pointingJitterStd) := by rfl

/-- `pointingRatio` is strictly positive. -/
theorem pointingRatio_pos (f : FsoLink) : 0 < f.pointingRatio := by
  rw [pointingRatio_def]
  exact div_pos (Real.sqrt_pos.mpr f.eqBeamWaistSq_pos) (mul_pos two_pos f.pointingJitterStd_pos)

/-- Squared pointing-error ratio `ζ^2 = w_{z,eq}^2 / (4 * σ_s^2)`. -/
theorem pointingRatio_sq (f : FsoLink) :
    f.pointingRatio ^ 2 = f.eqBeamWaistSq / (4 * f.pointingJitterStd ^ 2) := by
  rw [pointingRatio_def, div_pow, Real.sq_sqrt f.eqBeamWaistSq_pos.le]
  ring

/-- Auxiliary DTS scale factor `γ_{0,j} = 2 * α^2 * β * I_0 * I_{l,j}`. -/
def dtsGamma0 (f : FsoLink) (dir : LinkDirection) : ℝ :=
  2 * f.alpha ^ 2 * f.beta * f.pointingFraction * f.pathLoss dir

theorem dtsGamma0_def (f : FsoLink) (dir : LinkDirection) :
    f.dtsGamma0 dir = 2 * f.alpha ^ 2 * f.beta * f.pointingFraction * f.pathLoss dir := by rfl

/-- `dtsGamma0` is strictly positive. -/
theorem dtsGamma0_pos (f : FsoLink) (dir : LinkDirection) : 0 < f.dtsGamma0 dir := by
  rw [dtsGamma0_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos f.alpha_pos)) f.beta_pos)
    f.pointingFraction_pos) (f.pathLoss_pos dir)

/-- Active-symbol electrical SNR scaling factor `γ̃_{j,k} = μ_j^2 * P̂_j / Φ_j^2` under DTS. -/
def dtsAvgSnr (f : FsoLink) : LinkDirection → ℝ
  | .downlink => f.oeConversionDown ^ 2 * f.txPowerDown / f.noiseVarDown
  | .uplink => f.oeConversionUp ^ 2 * f.txPowerUp / f.noiseVarUp

theorem dtsAvgSnr_def (f : FsoLink) (dir : LinkDirection) :
    f.dtsAvgSnr dir =
      match dir with
      | .downlink => f.oeConversionDown ^ 2 * f.txPowerDown / f.noiseVarDown
      | .uplink => f.oeConversionUp ^ 2 * f.txPowerUp / f.noiseVarUp := by
  cases dir <;> rfl

@[simp]
theorem dtsAvgSnr_downlink (f : FsoLink) :
    f.dtsAvgSnr .downlink = f.oeConversionDown ^ 2 * f.txPowerDown / f.noiseVarDown := by rfl

@[simp]
theorem dtsAvgSnr_uplink (f : FsoLink) :
    f.dtsAvgSnr .uplink = f.oeConversionUp ^ 2 * f.txPowerUp / f.noiseVarUp := by rfl

/-- `dtsAvgSnr` is strictly positive in both link directions. -/
theorem dtsAvgSnr_pos (f : FsoLink) (dir : LinkDirection) : 0 < f.dtsAvgSnr dir := by
  cases dir
  · rw [dtsAvgSnr_downlink]
    exact div_pos (mul_pos (sq_pos_of_pos f.oeConversionDown_pos) f.txPowerDown_pos)
      f.noiseVarDown_pos
  · rw [dtsAvgSnr_uplink]
    exact div_pos (mul_pos (sq_pos_of_pos f.oeConversionUp_pos) f.txPowerUp_pos) f.noiseVarUp_pos

/-- Received `K`-channel WDM signal vector `r̂_j = μ_j * I_j • ŝ_j + w_j` under DTS. -/
def dtsReceivedSignal {K : ℕ} (f : FsoLink) (dir : LinkDirection) (channelGain : ℝ)
    (symbols noise : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ f.oeConversion dir * channelGain * symbols k + noise k

@[simp]
theorem dtsReceivedSignal_apply {K : ℕ} (f : FsoLink) (dir : LinkDirection) (channelGain : ℝ)
    (symbols noise : Fin K → ℝ) (k : Fin K) :
    f.dtsReceivedSignal dir channelGain symbols noise k =
      f.oeConversion dir * channelGain * symbols k + noise k := by rfl

/-- Per-channel instantaneous electrical SNR `(μ_j * I_j * ŝ_{j,k})^2 / Φ_j^2` under DTS. -/
def dtsInstantaneousSnr (f : FsoLink) (dir : LinkDirection) (channelGain symbol : ℝ) : ℝ :=
  (f.oeConversion dir * channelGain * symbol) ^ 2 / f.noiseVar dir

theorem dtsInstantaneousSnr_def (f : FsoLink) (dir : LinkDirection) (channelGain symbol : ℝ) :
    f.dtsInstantaneousSnr dir channelGain symbol =
      (f.oeConversion dir * channelGain * symbol) ^ 2 / f.noiseVar dir := by rfl

/-- For an active OOK symbol `ookSymbol (f.txPower dir) true`, `dtsInstantaneousSnr` equals
`f.dtsAvgSnr dir * channelGain ^ 2`. -/
theorem dtsInstantaneousSnr_active (f : FsoLink) (dir : LinkDirection) (channelGain : ℝ) :
    f.dtsInstantaneousSnr dir channelGain (ookSymbol (f.txPower dir) true) =
      f.dtsAvgSnr dir * channelGain ^ 2 := by
  rw [dtsInstantaneousSnr_def, ookSymbol_true]
  cases dir
  · simp only [oeConversion_downlink, txPower_downlink, noiseVar_downlink, dtsAvgSnr_downlink,
      mul_pow]
    rw [Real.sq_sqrt f.txPowerDown_pos.le]
    ring
  · simp only [oeConversion_uplink, txPower_uplink, noiseVar_uplink, dtsAvgSnr_uplink, mul_pow]
    rw [Real.sq_sqrt f.txPowerUp_pos.le]
    ring

/-- Active-symbol electrical SNR scaling factor `γ̃_{j,k}` under RRS (`μ_1^2 * P̂_1 / Φ_1^2` on
downlink and `R^2 * μ_2^2 * P̂_2 / Φ_2^2` on double-path retro-reflected uplink). -/
def rrsAvgSnr (f : FsoLink) : LinkDirection → ℝ
  | .downlink => f.oeConversionDown ^ 2 * f.txPowerDown / f.noiseVarDown
  | .uplink => f.ccrReflection ^ 2 * f.oeConversionUp ^ 2 * f.txPowerUp / f.noiseVarUp

theorem rrsAvgSnr_def (f : FsoLink) (dir : LinkDirection) :
    f.rrsAvgSnr dir =
      match dir with
      | .downlink => f.oeConversionDown ^ 2 * f.txPowerDown / f.noiseVarDown
      | .uplink =>
          f.ccrReflection ^ 2 * f.oeConversionUp ^ 2 * f.txPowerUp / f.noiseVarUp := by
  cases dir <;> rfl

@[simp]
theorem rrsAvgSnr_downlink (f : FsoLink) :
    f.rrsAvgSnr .downlink = f.oeConversionDown ^ 2 * f.txPowerDown / f.noiseVarDown := by rfl

@[simp]
theorem rrsAvgSnr_uplink (f : FsoLink) :
    f.rrsAvgSnr .uplink =
      f.ccrReflection ^ 2 * f.oeConversionUp ^ 2 * f.txPowerUp / f.noiseVarUp := by rfl

/-- `rrsAvgSnr` is strictly positive in both link directions. -/
theorem rrsAvgSnr_pos (f : FsoLink) (dir : LinkDirection) : 0 < f.rrsAvgSnr dir := by
  cases dir
  · rw [rrsAvgSnr_downlink]
    exact div_pos (mul_pos (sq_pos_of_pos f.oeConversionDown_pos) f.txPowerDown_pos)
      f.noiseVarDown_pos
  · rw [rrsAvgSnr_uplink]
    exact div_pos
      (mul_pos (mul_pos (sq_pos_of_pos f.ccrReflection_pos) (sq_pos_of_pos f.oeConversionUp_pos))
        f.txPowerUp_pos) f.noiseVarUp_pos

/-- Received `K`-channel WDM uplink signal vector
`r̂_2 = R * μ_2 * I_2^2 • (diag(x_m) *ᵥ ŝ_1) + w_2` at the UAV photodiode under RRS. -/
def rrsReceivedUpSignal {K : ℕ} (f : FsoLink) (singlePathGain : ℝ)
    (mrrBits : Fin K → ℝ) (carrierSymbols noise : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦
    f.ccrReflection * f.oeConversionUp * singlePathGain ^ 2 *
      Matrix.mulVec (Matrix.diagonal mrrBits) carrierSymbols k + noise k

@[simp]
theorem rrsReceivedUpSignal_apply {K : ℕ} (f : FsoLink) (singlePathGain : ℝ)
    (mrrBits : Fin K → ℝ) (carrierSymbols noise : Fin K → ℝ) (k : Fin K) :
    f.rrsReceivedUpSignal singlePathGain mrrBits carrierSymbols noise k =
      f.ccrReflection * f.oeConversionUp * singlePathGain ^ 2 *
        (mrrBits k * carrierSymbols k) + noise k := by
  simp [rrsReceivedUpSignal, Matrix.mulVec_diagonal]

/-- Per-channel RRS uplink electrical SNR `R^2 * μ_2^2 * I_2^4 * x_{m,k}^2 * ŝ_{2,k}^2 / Φ_2^2`. -/
def rrsInstantaneousUpSnr (f : FsoLink) (singlePathGain mrrBit symbol : ℝ) : ℝ :=
  f.ccrReflection ^ 2 * f.oeConversionUp ^ 2 * singlePathGain ^ 4 * mrrBit ^ 2 * symbol ^ 2 /
    f.noiseVarUp

theorem rrsInstantaneousUpSnr_def (f : FsoLink) (singlePathGain mrrBit symbol : ℝ) :
    f.rrsInstantaneousUpSnr singlePathGain mrrBit symbol =
      f.ccrReflection ^ 2 * f.oeConversionUp ^ 2 * singlePathGain ^ 4 * mrrBit ^ 2 *
        symbol ^ 2 / f.noiseVarUp := by rfl

/-- For active MRR bit `x_{m,k} = 1` and active OOK symbol `ookSymbol f.txPowerUp true`,
`rrsInstantaneousUpSnr` equals `f.rrsAvgSnr .uplink * singlePathGain ^ 4`. -/
theorem rrsInstantaneousUpSnr_active (f : FsoLink) (singlePathGain : ℝ) :
    f.rrsInstantaneousUpSnr singlePathGain 1 (ookSymbol f.txPowerUp true) =
      f.rrsAvgSnr .uplink * singlePathGain ^ 4 := by
  rw [rrsInstantaneousUpSnr_def, ookSymbol_true, Real.sq_sqrt f.txPowerUp_pos.le,
    rrsAvgSnr_uplink]
  ring

/-- Birnbaum–Saunders atmospheric turbulence measure `I_{t,j} ~ BS(α, β)`. -/
def turbulenceMeasure (f : FsoLink) : Measure ℝ :=
  ProbabilityTheory.birnbaumSaundersMeasure f.alpha f.beta

theorem turbulenceMeasure_def (f : FsoLink) :
    f.turbulenceMeasure = ProbabilityTheory.birnbaumSaundersMeasure f.alpha f.beta := by rfl

instance isProbabilityMeasure_turbulenceMeasure (f : FsoLink) :
    IsProbabilityMeasure f.turbulenceMeasure := by
  rw [turbulenceMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_birnbaumSaundersMeasure f.alpha_pos f.beta_pos

/-- Bounded power-law pointing-error measure `I_{p,j}` on `(0, I_0)` with shape `ζ^2`. -/
def pointingMeasure (f : FsoLink) : Measure ℝ :=
  ProbabilityTheory.boundedPowerMeasure (f.pointingRatio ^ 2) f.pointingFraction

theorem pointingMeasure_def (f : FsoLink) :
    f.pointingMeasure =
      ProbabilityTheory.boundedPowerMeasure (f.pointingRatio ^ 2) f.pointingFraction := by rfl

instance isProbabilityMeasure_pointingMeasure (f : FsoLink) :
    IsProbabilityMeasure f.pointingMeasure := by
  rw [pointingMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_boundedPowerMeasure
    (sq_pos_of_pos f.pointingRatio_pos) f.pointingFraction_pos

/-- Composite DTS FSO channel measure `I_j = I_{l,j} * I_{t,j} * I_{p,j}` for independent
turbulence and pointing error. -/
def dtsChannelMeasure (f : FsoLink) (dir : LinkDirection) : Measure ℝ :=
  (f.turbulenceMeasure.prod f.pointingMeasure).map (fun p ↦ f.pathLoss dir * p.1 * p.2)

theorem dtsChannelMeasure_def (f : FsoLink) (dir : LinkDirection) :
    f.dtsChannelMeasure dir =
      (f.turbulenceMeasure.prod f.pointingMeasure).map (fun p ↦ f.pathLoss dir * p.1 * p.2) := by
  rfl

/-- Instantaneous DTS SNR measure `γ̂_{j,k} = γ̃_{j,k} * I_j^2`. -/
def dtsSnrMeasure (f : FsoLink) (dir : LinkDirection) : Measure ℝ :=
  (f.dtsChannelMeasure dir).map (fun x ↦ f.dtsAvgSnr dir * x ^ 2)

theorem dtsSnrMeasure_def (f : FsoLink) (dir : LinkDirection) :
    f.dtsSnrMeasure dir = (f.dtsChannelMeasure dir).map (fun x ↦ f.dtsAvgSnr dir * x ^ 2) := by
  rfl

/-- Single-path RRS FSO channel measure `I_j = I_{l,j} * I_{t,j}` with negligible pointing error. -/
def rrsSinglePathMeasure (f : FsoLink) (dir : LinkDirection) : Measure ℝ :=
  f.turbulenceMeasure.map (fun t ↦ f.pathLoss dir * t)

theorem rrsSinglePathMeasure_def (f : FsoLink) (dir : LinkDirection) :
    f.rrsSinglePathMeasure dir = f.turbulenceMeasure.map (fun t ↦ f.pathLoss dir * t) := by rfl

/-- Reciprocal round-trip RRS uplink squared channel measure `I_2^2`. -/
def rrsUpSquaredChannelMeasure (f : FsoLink) : Measure ℝ :=
  (f.rrsSinglePathMeasure .uplink).map (fun x ↦ x ^ 2)

theorem rrsUpSquaredChannelMeasure_def (f : FsoLink) :
    f.rrsUpSquaredChannelMeasure = (f.rrsSinglePathMeasure .uplink).map (fun x ↦ x ^ 2) := by rfl

/-- Instantaneous RRS SNR measure `γ̂_{j,k} = γ̃_{j,k} * I_j^(2j)`
(`2` on downlink, `4` on uplink). -/
def rrsSnrMeasure (f : FsoLink) (dir : LinkDirection) : Measure ℝ :=
  (f.rrsSinglePathMeasure dir).map (fun x ↦ f.rrsAvgSnr dir * x ^ dir.rrsSnrPower)

theorem rrsSnrMeasure_def (f : FsoLink) (dir : LinkDirection) :
    f.rrsSnrMeasure dir =
      (f.rrsSinglePathMeasure dir).map (fun x ↦ f.rrsAvgSnr dir * x ^ dir.rrsSnrPower) := by rfl

/-- Unified instantaneous FSO SNR measure indexed by `FsoScheme` and `LinkDirection`. -/
def snrMeasure (f : FsoLink) : FsoScheme → LinkDirection → Measure ℝ
  | .dts, dir => f.dtsSnrMeasure dir
  | .rrs, dir => f.rrsSnrMeasure dir

theorem snrMeasure_def (f : FsoLink) (scheme : FsoScheme) (dir : LinkDirection) :
    f.snrMeasure scheme dir =
      match scheme with
      | .dts => f.dtsSnrMeasure dir
      | .rrs => f.rrsSnrMeasure dir := by
  cases scheme <;> rfl

@[simp]
theorem snrMeasure_dts (f : FsoLink) (dir : LinkDirection) :
    f.snrMeasure .dts dir = f.dtsSnrMeasure dir := by rfl

@[simp]
theorem snrMeasure_rrs (f : FsoLink) (dir : LinkDirection) :
    f.snrMeasure .rrs dir = f.rrsSnrMeasure dir := by rfl

end FsoLink

/-! ### 2. Weather Attenuation Ordering and Pointing Geometry -/

/-- Foggy air yields strictly smaller atmospheric path-loss gain than snowy air on
`table3FsoLink`. -/
theorem table3FsoLink_pathLoss_foggy_lt_snowy {P : ℝ} (hP : 0 < P) (dir : LinkDirection) :
    (table3FsoLink .foggy P hP).pathLoss dir < (table3FsoLink .snowy P hP).pathLoss dir := by
  have hlt := dbPerKmToNpPerKm_strictMono WeatherRegime.attenuationDbPerKm_snowy_lt_foggy
  rw [FsoLink.pathLoss_def, FsoLink.pathLoss_def]
  cases dir <;>
    · simp only [table3FsoLink_def, FsoLink.attenuation_downlink, FsoLink.attenuation_uplink]
      exact Real.exp_lt_exp.mpr (by linarith)

/-- Snowy air yields strictly smaller atmospheric path-loss gain than clear air on
`table3FsoLink`. -/
theorem table3FsoLink_pathLoss_snowy_lt_clear {P : ℝ} (hP : 0 < P) (dir : LinkDirection) :
    (table3FsoLink .snowy P hP).pathLoss dir < (table3FsoLink .clear P hP).pathLoss dir := by
  have hlt := dbPerKmToNpPerKm_strictMono WeatherRegime.attenuationDbPerKm_clear_lt_snowy
  rw [FsoLink.pathLoss_def, FsoLink.pathLoss_def]
  cases dir <;>
    · simp only [table3FsoLink_def, FsoLink.attenuation_downlink, FsoLink.attenuation_uplink]
      exact Real.exp_lt_exp.mpr (by linarith)

namespace FsoLink

/-- Strict Gaussian equivalent beam-waist inequality `w_z^2 < w_{z,eq}^2`. -/
theorem beamWaist_sq_lt_eqBeamWaistSq (f : FsoLink) : f.beamWaist ^ 2 < f.eqBeamWaistSq := by
  set ν := f.detectorParam
  have hν : 0 < ν := f.detectorParam_pos
  have hpi_ne : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt : √(π / 4) = √π / 2 := by
    rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have herf : √(π / 4) * TauCeti.Real.erf ν = ∫ t in (0 : ℝ)..ν, Real.exp (-t ^ 2) := by
    rw [hsqrt, TauCeti.Real.erf_def, ← mul_assoc, div_mul_div_cancel₀' hpi_ne,
      div_self two_ne_zero, one_mul]
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by fun_prop
  have hleft : (ν / 2) * Real.exp (-ν ^ 2) < ∫ t in (0 : ℝ)..(ν / 2), Real.exp (-t ^ 2) := by
    have hmono : ∫ t in (0 : ℝ)..(ν / 2), Real.exp (-(ν / 2) ^ 2) ≤
        ∫ t in (0 : ℝ)..(ν / 2), Real.exp (-t ^ 2) :=
      intervalIntegral.integral_mono_on (half_pos hν).le intervalIntegrable_const
        (hcont.intervalIntegrable _ _) fun t ht ↦
          Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hexp_lt : Real.exp (-ν ^ 2) < Real.exp (-(ν / 2) ^ 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact (mul_lt_mul_of_pos_left hexp_lt (half_pos hν)).trans_le hmono
  have hright : (ν / 2) * Real.exp (-ν ^ 2) ≤ ∫ t in (ν / 2)..ν, Real.exp (-t ^ 2) := by
    have hmono : ∫ t in (ν / 2)..ν, Real.exp (-ν ^ 2) ≤
        ∫ t in (ν / 2)..ν, Real.exp (-t ^ 2) :=
      intervalIntegral.integral_mono_on (half_lt_self hν).le intervalIntegrable_const
        (hcont.intervalIntegrable _ _) fun t ht ↦
          Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, hν])
    rw [intervalIntegral.integral_const, show ν - ν / 2 = ν / 2 by ring, smul_eq_mul] at hmono
    exact hmono
  have hsum : ν * Real.exp (-ν ^ 2) < ∫ t in (0 : ℝ)..ν, Real.exp (-t ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (ν / 2))
      (hcont.intervalIntegrable (ν / 2) ν)]
    linarith
  have hdiv : Real.exp (-ν ^ 2) < (∫ t in (0 : ℝ)..ν, Real.exp (-t ^ 2)) / ν := by
    rw [lt_div_iff₀ hν, mul_comm]
    exact hsum
  have hratio : 1 < (∫ t in (0 : ℝ)..ν, Real.exp (-t ^ 2)) / ν * Real.exp (ν ^ 2) := by
    have hmul := mul_lt_mul_of_pos_right hdiv (Real.exp_pos (ν ^ 2))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  rw [eqBeamWaistSq_def, show f.beamWaist ^ 2 * √(π / 4) * TauCeti.Real.erf ν / ν *
    Real.exp (ν ^ 2) = f.beamWaist ^ 2 * ((√(π / 4) * TauCeti.Real.erf ν) / ν *
    Real.exp (ν ^ 2)) by ring, herf]
  exact lt_mul_of_one_lt_right (sq_pos_of_pos f.beamWaist_pos) hratio

/-- Equivalent Gaussian beam-waist lower bound `w_z^2 ≤ w_{z,eq}^2`. -/
theorem beamWaist_sq_le_eqBeamWaistSq (f : FsoLink) : f.beamWaist ^ 2 ≤ f.eqBeamWaistSq :=
  f.beamWaist_sq_lt_eqBeamWaistSq.le

end FsoLink

/-- On `table3FsoLink`, the squared pointing-error ratio satisfies `625 / 144 ≤ ζ^2`. -/
theorem table3FsoLink_pointingRatio_sq_ge (w : WeatherRegime) (P : ℝ) (hP : 0 < P) :
    (625 : ℝ) / 144 ≤ (table3FsoLink w P hP).pointingRatio ^ 2 := by
  have hbw := (table3FsoLink w P hP).beamWaist_sq_le_eqBeamWaistSq
  rw [FsoLink.pointingRatio_sq]
  have h1 : (table3FsoLink w P hP).beamWaist = 5 / 4 := by rw [table3FsoLink_def]
  have h2 : (table3FsoLink w P hP).pointingJitterStd = 3 / 10 := by rw [table3FsoLink_def]
  rw [h1] at hbw
  rw [h2]
  have hnum : ((5 : ℝ) / 4) ^ 2 / (4 * ((3 : ℝ) / 10) ^ 2) = 625 / 144 := by norm_num
  have hpos : (0 : ℝ) < 4 * ((3 : ℝ) / 10) ^ 2 := by norm_num
  rw [← hnum]
  exact div_le_div_of_nonneg_right hbw hpos.le

/-- On `table3FsoLink`, the squared pointing-error ratio strictly exceeds `8 / 3`. -/
theorem eight_div_three_lt_table3FsoLink_pointingRatio_sq (w : WeatherRegime) (P : ℝ)
    (hP : 0 < P) : (8 : ℝ) / 3 < (table3FsoLink w P hP).pointingRatio ^ 2 :=
  lt_of_lt_of_le (by norm_num : (8 : ℝ) / 3 < 625 / 144)
    (table3FsoLink_pointingRatio_sq_ge w P hP)

/-- Radial alignment bound equivalence: for `0 < w_z`, normalized detector offset `r_s / w_z` lies
in `[1 - r_a / w_z, 1 + r_a / w_z]` if and only if `|r_s - w_z| ≤ r_a`. -/
theorem radialAlignment_mem_Icc_iff {w_z r_a r_s : ℝ} (hw : 0 < w_z) :
    r_s / w_z ∈ Set.Icc (1 - r_a / w_z) (1 + r_a / w_z) ↔ |r_s - w_z| ≤ r_a := by
  rw [Set.mem_Icc, abs_le]
  have hleft : 1 - r_a / w_z ≤ r_s / w_z ↔ -r_a ≤ r_s - w_z := by
    rw [show 1 - r_a / w_z = (w_z - r_a) / w_z by field_simp [hw.ne'],
      div_le_div_iff_of_pos_right hw]
    constructor <;> intro h <;> linarith
  have hright : r_s / w_z ≤ 1 + r_a / w_z ↔ r_s - w_z ≤ r_a := by
    rw [show 1 + r_a / w_z = (w_z + r_a) / w_z by field_simp [hw.ne'],
      div_le_div_iff_of_pos_right hw]
    constructor <;> intro h <;> linarith
  rw [hleft, hright]

/-! ### 3. Composite Triple-Hop UWOC–FSO–RF Link Tuple -/

/-- Composite triple-hop link tuple pairing an SN–AUV UWOC link, an AUV–UAV FSO link, and a
UAV–AP RF link. -/
structure TripleHopLink where
  /-- First-hop underwater optical wireless link (SN–AUV). -/
  uwoc : UwocLink
  /-- Second-hop free-space optical link (AUV–UAV). -/
  fso : FsoLink
  /-- Third-hop radio-frequency link (UAV–AP). -/
  rf : RfLink

/-- Benchmark triple-hop UWOC–FSO–RF link tuple under weather regime `w` and common normalized
transmit power `P > 0`. -/
def table3TripleHopLink (w : WeatherRegime) (P : ℝ) (hP : 0 < P) : TripleHopLink where
  uwoc := table3UwocLink P hP
  fso := table3FsoLink w P hP
  rf := table3RfLink P hP

theorem table3TripleHopLink_def (w : WeatherRegime) (P : ℝ) (hP : 0 < P) :
    table3TripleHopLink w P hP =
      { uwoc := table3UwocLink P hP
        fso := table3FsoLink w P hP
        rf := table3RfLink P hP } := by rfl

end Papers.arxiv_2104_13236

end
