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

public import PaperLib.Probability.Distributions.LogNormalPower
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2104_13236.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.Nakagami.Basic

import TauCeti.Probability.Cdf

/-!
# UWOC and RF Channel and SNR Probability Laws

This module formalizes under standard Lean axioms the underwater optical wireless communication
(UWOC) and radio-frequency (RF) channel and signal-to-noise ratio (SNR) probability laws for a
triple-hop UAV-assisted underwater sensor network (UWSN) on `Measure ℝ`, with exact Lebesgue
densities, cumulative distribution functions, and counterexamples to the printed UWOC formulas.

## Main declarations

* `Papers.arxiv_2104_13236.UwocLink`, `Papers.arxiv_2104_13236.table3UwocLink`: UWOC link
  parameters, turbulence and pointing laws, product channel and quadratic SNR laws, repaired
  densities and CDF (`UwocLink.snrCDFExact`), and counterexamples for
  `UwocLink.uwocChannelPDFPaper`, `UwocLink.uwocSnrPDFPaper`, and `UwocLink.uwocSnrCDFPaper`.
* `Papers.arxiv_2104_13236.rfPathLossMeanDb`, `Papers.arxiv_2104_13236.RfLink`,
  `Papers.arxiv_2104_13236.table3RfLink`: RF path loss with Gaussian shadowing in dB,
  Nakagami-`m` fading, Gamma SNR identification (`RfLink.snrMeasure_eq_gammaMeasure`), exact
  density, and regularized/lower incomplete Gamma CDFs.

## Source correspondence

* `Manuscript.tex` (`arXiv:2104.13236v1`):
  - Section 2-A, Eqs. (1)–(10) (`\label{Eq:Eq1}`–`\label{Eq:Eq10}`), Table 1:
    `UwocLink`, `table3UwocLink`, `UwocLink.pathLoss`, `UwocLink.waveNumber`,
    `UwocLink.logAmpVariance`, `UwocLink.logAmpMean`, `UwocLink.avgSnr`, `UwocLink.phi`,
    `UwocLink.phiPrime`, `UwocLink.theta`, `UwocLink.turbulenceMeasure`,
    `UwocLink.pointingMeasure`, `UwocLink.channelMeasure`, `UwocLink.snrMeasure`,
    `UwocLink.channelPDFReal`, `UwocLink.snrPDFReal`, `UwocLink.snrCDFExact`,
    `UwocLink.cdf_snrMeasure_eq`, `UwocLink.uwocChannelPDFPaper`, `UwocLink.uwocSnrPDFPaper`,
    `UwocLink.uwocSnrCDFPaper`.
  - Section 2-C, Eqs. (27)–(31) (`\label{Eq:Eq27}`–`\label{Eq:Eq31}`), Table 1:
    `rfPathLossMeanDb`, `RfLink`, `table3RfLink`,
    `RfLink.largeScaleDbMeasure`, `RfLink.smallScaleMeasure`, `RfLink.channelMeasure`,
    `RfLink.snrMeasure`, `RfLink.smallScalePDFReal`, `RfLink.snrMeasure_eq_gammaMeasure`,
    `RfLink.snrPDFReal`, `RfLink.cdf_snrMeasure_eq_regularizedGamma`, `RfLink.cdf_snrMeasure_eq`.

## Formalization Notes

* **UWOC channel/SNR PDFs and SNR CDF (Section 2-A, Eqs. (6), (9), (10))**: Eq. (6) writes
  `\varphi_k'` for `\exp(\varphi_k')` (`UwocLink.integral_uwocChannelPDFPaper_lt_one`); Eq. (9)
  also omits `1 / \bar{\gamma}_k`
  (`UwocLink.exists_table3UwocLink_integral_uwocSnrPDFPaper_gt_one`); Eq. (10) writes
  `\bar{\gamma}_k \varphi_k' / 2` for `\exp(\varphi_k') / 2`
  (`UwocLink.table3UwocLink_uwocSnrCDFPaper_lt_one`,
  `UwocLink.exists_table3UwocLink_uwocSnrCDFPaper_gt_one`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability TauCeti.Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_13236

private lemma measure_Ioi_zero_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, 0 < x) : 0 < μ (Ioi 0) := by
  have hc : μ (Ioi (0 : ℝ))ᶜ = 0 := by convert ae_iff.mp h using 2; ext x; simp
  rw [prob_compl_eq_zero_iff measurableSet_Ioi] at hc; simp [hc]

private lemma integral_logNormalPowerPDFReal_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) : ∫ z, logNormalPowerPDFReal m v a c z = 1 := by
  have _ := isProbabilityMeasure_logNormalPowerMeasure m hv ha hc
  have h := integral_logNormalPowerMeasure_eq m v a c (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h; exact h.symm

/-! ### 1. UWOC Channel Model and SNR Statistics -/

/-- Physical and link-budget parameters of an underwater optical wireless communication (UWOC)
link between an underwater sensor node and the autonomous underwater vehicle (AUV) relay. -/
structure UwocLink where
  /-- Water extinction coefficient `α_{a,k}` in inverse distance units. -/ extinction : ℝ
  /-- Average UWOC propagation distance `d_{a,k}`. -/ distance : ℝ
  /-- Index of refraction structure parameter `C_n^2`. -/ refractionIndexCn2 : ℝ
  /-- Optical carrier wavelength `λ_k`. -/ wavelength : ℝ
  /-- Pointing-error collection fraction `h_0`. -/ pointingGain : ℝ
  /-- Pointing jitter ratio `ξ`. -/ pointingJitterRatio : ℝ
  /-- Optical-to-electrical conversion factor `η_k`. -/ oeConversion : ℝ
  /-- Maximum optical transmit power `P`. -/ txPower : ℝ
  /-- Additive Gaussian noise variance `δ_k^2`. -/ noiseVariance : ℝ
  /-- Positivity of water extinction coefficient. -/ extinction_pos : 0 < extinction
  /-- Positivity of UWOC propagation distance. -/ distance_pos : 0 < distance
  /-- Positivity of refraction index parameter. -/ refractionIndexCn2_pos : 0 < refractionIndexCn2
  /-- Positivity of optical carrier wavelength. -/ wavelength_pos : 0 < wavelength
  /-- Positivity of pointing collection fraction. -/ pointingGain_pos : 0 < pointingGain
  /-- Positivity of pointing jitter ratio. -/ pointingJitterRatio_pos : 0 < pointingJitterRatio
  /-- Positivity of O/E conversion factor. -/ oeConversion_pos : 0 < oeConversion
  /-- Positivity of optical transmit power. -/ txPower_pos : 0 < txPower
  /-- Positivity of additive noise variance. -/ noiseVariance_pos : 0 < noiseVariance

/-- Representative clear-water UWOC link configuration at `150` m range and `532` nm wavelength
with optical transmit power `P`. -/
def table3UwocLink (P : ℝ) (hP : 0 < P) : UwocLink :=
  { extinction := dbPerKmToNpPerKm (2179 / 100) / 1000, distance := 150
    refractionIndexCn2 := (10 : ℝ) ^ (-15 : ℤ), wavelength := 532 * (10 : ℝ) ^ (-9 : ℤ)
    pointingGain := 764 / 10000, pointingJitterRatio := 235 / 100, oeConversion := 1
    txPower := P, noiseVariance := 1, txPower_pos := hP
    extinction_pos := div_pos (dbPerKmToNpPerKm_pos (by norm_num)) (by norm_num)
    distance_pos := by norm_num, refractionIndexCn2_pos := zpow_pos (by norm_num) _
    wavelength_pos := mul_pos (by norm_num) (zpow_pos (by norm_num) _)
    pointingGain_pos := by norm_num, pointingJitterRatio_pos := by norm_num
    oeConversion_pos := by norm_num, noiseVariance_pos := by norm_num }

/-- Unfolding structure literal for `table3UwocLink`. -/
theorem table3UwocLink_def (P : ℝ) (hP : 0 < P) :
    table3UwocLink P hP =
      { extinction := dbPerKmToNpPerKm (2179 / 100) / 1000, distance := 150
        refractionIndexCn2 := (10 : ℝ) ^ (-15 : ℤ), wavelength := 532 * (10 : ℝ) ^ (-9 : ℤ)
        pointingGain := 764 / 10000, pointingJitterRatio := 235 / 100, oeConversion := 1
        txPower := P, noiseVariance := 1, txPower_pos := hP
        extinction_pos := div_pos (dbPerKmToNpPerKm_pos (by norm_num)) (by norm_num)
        distance_pos := by norm_num, refractionIndexCn2_pos := zpow_pos (by norm_num) _
        wavelength_pos := mul_pos (by norm_num) (zpow_pos (by norm_num) _)
        pointingGain_pos := by norm_num, pointingJitterRatio_pos := by norm_num
        oeConversion_pos := by norm_num, noiseVariance_pos := by norm_num } := by rfl

namespace UwocLink

/-- Beer–Lambert oceanic path loss `h_{l,k} = exp (-α_{a,k} * d_{a,k})`. -/
def pathLoss (u : UwocLink) : ℝ := exp (-u.extinction * u.distance)
/-- Unfolding formula for `UwocLink.pathLoss`. -/
theorem pathLoss_def (u : UwocLink) : u.pathLoss = exp (-u.extinction * u.distance) := by rfl
/-- Positivity of UWOC oceanic path loss. -/
theorem pathLoss_pos (u : UwocLink) : 0 < u.pathLoss := by rw [pathLoss_def]; exact exp_pos _
/-- Optical wave number `k_k = 2 * π / λ_k`. -/
def waveNumber (u : UwocLink) : ℝ := 2 * π / u.wavelength
/-- Unfolding formula for `UwocLink.waveNumber`. -/
theorem waveNumber_def (u : UwocLink) : u.waveNumber = 2 * π / u.wavelength := by rfl
/-- Positivity of UWOC optical wave number. -/
theorem waveNumber_pos (u : UwocLink) : 0 < u.waveNumber := by
  rw [waveNumber_def]; exact div_pos (mul_pos two_pos pi_pos) u.wavelength_pos
/-- Plane-wave log-amplitude variance `0.307 * C_n^2 * k_k^(7/6) * d_{a,k}^(11/6)`. -/
def logAmpVariance (u : UwocLink) : ℝ :=
  (307 / 1000 : ℝ) * u.refractionIndexCn2 * u.waveNumber ^ ((7 : ℝ) / 6) *
    u.distance ^ ((11 : ℝ) / 6)
/-- Unfolding formula for `UwocLink.logAmpVariance`. -/
theorem logAmpVariance_def (u : UwocLink) : u.logAmpVariance =
    (307 / 1000 : ℝ) * u.refractionIndexCn2 * u.waveNumber ^ ((7 : ℝ) / 6) *
      u.distance ^ ((11 : ℝ) / 6) := by rfl
/-- Positivity of UWOC log-amplitude variance. -/
theorem logAmpVariance_pos (u : UwocLink) : 0 < u.logAmpVariance := by
  rw [logAmpVariance_def]
  exact mul_pos (mul_pos (mul_pos (by norm_num) u.refractionIndexCn2_pos)
    (rpow_pos_of_pos u.waveNumber_pos _)) (rpow_pos_of_pos u.distance_pos _)
/-- Log-amplitude mean `μ_{x_k} = -σ_{x_k}^2` normalized for unit turbulence expectation. -/
def logAmpMean (u : UwocLink) : ℝ := -u.logAmpVariance
/-- Unfolding formula for `UwocLink.logAmpMean`. -/
theorem logAmpMean_def (u : UwocLink) : u.logAmpMean = -u.logAmpVariance := by rfl
/-- Active-symbol UWOC average SNR `γ̄_k = η_k^2 * P / δ_k^2`. -/
def avgSnr (u : UwocLink) : ℝ := u.oeConversion ^ 2 * u.txPower / u.noiseVariance
/-- Unfolding formula for `UwocLink.avgSnr`. -/
theorem avgSnr_def (u : UwocLink) :
    u.avgSnr = u.oeConversion ^ 2 * u.txPower / u.noiseVariance := by rfl
/-- Positivity of UWOC active-symbol average SNR. -/
theorem avgSnr_pos (u : UwocLink) : 0 < u.avgSnr := by
  rw [avgSnr_def]
  exact div_pos (mul_pos (sq_pos_of_pos u.oeConversion_pos) u.txPower_pos) u.noiseVariance_pos
/-- Auxiliary UWOC turbulence-pointing parameter `φ_k = 2 * σ_{x_k}^2 * (1 + 2 * ξ^2)`. -/
def phi (u : UwocLink) : ℝ := 2 * u.logAmpVariance * (1 + 2 * u.pointingJitterRatio ^ 2)
/-- Unfolding formula for `UwocLink.phi`. -/
theorem phi_def (u : UwocLink) :
    u.phi = 2 * u.logAmpVariance * (1 + 2 * u.pointingJitterRatio ^ 2) := by rfl
/-- Positivity of `UwocLink.phi`. -/
theorem phi_pos (u : UwocLink) : 0 < u.phi := by
  rw [phi_def]; exact mul_pos (mul_pos two_pos u.logAmpVariance_pos) (by positivity)
/-- Auxiliary UWOC exponent `φ_k' = 2 * σ_{x_k}^2 * ξ^2 * (1 + ξ^2)`. -/
def phiPrime (u : UwocLink) : ℝ :=
  2 * u.logAmpVariance * u.pointingJitterRatio ^ 2 * (1 + u.pointingJitterRatio ^ 2)
/-- Unfolding formula for `UwocLink.phiPrime`. -/
theorem phiPrime_def (u : UwocLink) : u.phiPrime =
    2 * u.logAmpVariance * u.pointingJitterRatio ^ 2 * (1 + u.pointingJitterRatio ^ 2) := by rfl
/-- Positivity of `UwocLink.phiPrime`. -/
theorem phiPrime_pos (u : UwocLink) : 0 < u.phiPrime := by
  rw [phiPrime_def]; exact mul_pos (mul_pos (mul_pos two_pos u.logAmpVariance_pos)
    (sq_pos_of_pos u.pointingJitterRatio_pos)) (by positivity)
/-- Logarithmic SNR argument `Θ_k(γ) = log (√γ / (h_0 * h_{l,k} * √γ̄_k)) + φ_k`. -/
def theta (u : UwocLink) (γ : ℝ) : ℝ :=
  log (√γ / (u.pointingGain * u.pathLoss * √u.avgSnr)) + u.phi
/-- Unfolding formula for `UwocLink.theta`. -/
theorem theta_def (u : UwocLink) (γ : ℝ) :
    u.theta γ = log (√γ / (u.pointingGain * u.pathLoss * √u.avgSnr)) + u.phi := by rfl

/-- Nonnegative-real packaging of `4 * σ_{x_k}^2` for `logNormalMeasure`. -/
def turbulenceVarNNReal (u : UwocLink) : ℝ≥0 :=
  ⟨4 * u.logAmpVariance, mul_nonneg (by norm_num) u.logAmpVariance_pos.le⟩
/-- Unfolding formula for `UwocLink.turbulenceVarNNReal`. -/
theorem turbulenceVarNNReal_def (u : UwocLink) : u.turbulenceVarNNReal =
    ⟨4 * u.logAmpVariance, mul_nonneg (by norm_num) u.logAmpVariance_pos.le⟩ := by rfl
/-- Coercion of `u.turbulenceVarNNReal` to `ℝ`. -/
@[simp] theorem coe_turbulenceVarNNReal (u : UwocLink) :
    (u.turbulenceVarNNReal : ℝ) = 4 * u.logAmpVariance := by rfl
/-- Strict positivity of `u.turbulenceVarNNReal`. -/
theorem turbulenceVarNNReal_pos (u : UwocLink) : 0 < u.turbulenceVarNNReal := by
  rw [← NNReal.coe_pos, coe_turbulenceVarNNReal]; linarith [u.logAmpVariance_pos]
/-- Nonvanishing of `u.turbulenceVarNNReal`. -/
theorem turbulenceVarNNReal_ne_zero (u : UwocLink) : u.turbulenceVarNNReal ≠ 0 := by
  exact u.turbulenceVarNNReal_pos.ne'

/-- Log-normal oceanic turbulence fading measure `h_{t,k}`. -/
def turbulenceMeasure (u : UwocLink) : Measure ℝ :=
  logNormalMeasure (2 * u.logAmpMean) u.turbulenceVarNNReal
/-- Unfolding formula for `UwocLink.turbulenceMeasure`. -/
theorem turbulenceMeasure_def (u : UwocLink) :
    u.turbulenceMeasure = logNormalMeasure (2 * u.logAmpMean) u.turbulenceVarNNReal := by rfl
instance isProbabilityMeasure_turbulenceMeasure (u : UwocLink) :
    IsProbabilityMeasure u.turbulenceMeasure := by
  rw [turbulenceMeasure_def]; exact isProbabilityMeasure_logNormalMeasure _ _
/-- Bounded power-law oceanic pointing-error measure `h_{p,k}` on `(0, h_0)`. -/
def pointingMeasure (u : UwocLink) : Measure ℝ :=
  boundedPowerMeasure (u.pointingJitterRatio ^ 2) u.pointingGain
/-- Unfolding formula for `UwocLink.pointingMeasure`. -/
theorem pointingMeasure_def (u : UwocLink) :
    u.pointingMeasure = boundedPowerMeasure (u.pointingJitterRatio ^ 2) u.pointingGain := by rfl
instance isProbabilityMeasure_pointingMeasure (u : UwocLink) :
    IsProbabilityMeasure u.pointingMeasure := by
  rw [pointingMeasure_def]; exact isProbabilityMeasure_boundedPowerMeasure
    (sq_pos_of_pos u.pointingJitterRatio_pos) u.pointingGain_pos
/-- Composite UWOC fading channel measure `h_k = h_{l,k} * h_{t,k} * h_{p,k}`. -/
def channelMeasure (u : UwocLink) : Measure ℝ :=
  (u.turbulenceMeasure.prod u.pointingMeasure).map (fun p ↦ u.pathLoss * p.1 * p.2)
/-- Unfolding formula for `UwocLink.channelMeasure`. -/
theorem channelMeasure_def (u : UwocLink) : u.channelMeasure =
    (u.turbulenceMeasure.prod u.pointingMeasure).map (fun p ↦ u.pathLoss * p.1 * p.2) := by rfl
/-- Instantaneous UWOC SNR measure `γ_k = γ̄_k * h_k^2`. -/
def snrMeasure (u : UwocLink) : Measure ℝ := u.channelMeasure.map (fun h ↦ u.avgSnr * h ^ 2)
/-- Unfolding formula for `UwocLink.snrMeasure`. -/
theorem snrMeasure_def (u : UwocLink) :
    u.snrMeasure = u.channelMeasure.map (fun h ↦ u.avgSnr * h ^ 2) := by rfl

/-- Unit-mean normalization of the UWOC log-normal turbulence factor. -/
theorem integral_id_turbulenceMeasure (u : UwocLink) : ∫ t, t ∂u.turbulenceMeasure = 1 := by
  rw [turbulenceMeasure_def, integral_id_logNormalMeasure, coe_turbulenceVarNNReal, logAmpMean_def,
    show 2 * -u.logAmpVariance + 4 * u.logAmpVariance / 2 = 0 by ring, exp_zero]
/-- Real-valued Lebesgue density of the UWOC log-normal turbulence factor `h_{t,k}`. -/
def turbulencePDFReal (u : UwocLink) (t : ℝ) : ℝ :=
  if 0 < t then (1 / (2 * t * √(2 * π * u.logAmpVariance))) *
    exp (-((log t - 2 * u.logAmpMean) ^ 2) / (8 * u.logAmpVariance)) else 0
/-- Pointwise agreement between `u.turbulencePDFReal` and `logNormalPDFReal`. -/
theorem turbulencePDFReal_eq_logNormalPDFReal (u : UwocLink) (t : ℝ) :
    u.turbulencePDFReal t = logNormalPDFReal (2 * u.logAmpMean) u.turbulenceVarNNReal t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [turbulencePDFReal, ite_eq_right ht.not_gt, logNormalPDFReal_of_nonpos ht]
  · rw [turbulencePDFReal, ite_eq_left ht, logNormalPDFReal_of_pos ht, coe_turbulenceVarNNReal,
      show √(2 * π * (4 * u.logAmpVariance)) = 2 * √(2 * π * u.logAmpVariance) by
        rw [show (2 : ℝ) * π * (4 * u.logAmpVariance) =
          2 ^ 2 * (2 * π * u.logAmpVariance) by ring, sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two],
      show (t * (2 * √(2 * π * u.logAmpVariance)))⁻¹ =
        1 / (2 * t * √(2 * π * u.logAmpVariance)) by ring,
      show -(log t - 2 * u.logAmpMean) ^ 2 / (2 * (4 * u.logAmpVariance)) =
        -((log t - 2 * u.logAmpMean) ^ 2) / (8 * u.logAmpVariance) by ring]

private lemma boundedPowerMeasure_map_const_mul {a u₀ c : ℝ} (ha : 0 < a) (hu : 0 < u₀)
    (hc : 0 < c) : (boundedPowerMeasure a u₀).map (c * ·) = boundedPowerMeasure a (c * u₀) := by
  rw [boundedPowerMeasure_eq_map_kumaraswamyMeasure ha hu,
    boundedPowerMeasure_eq_map_kumaraswamyMeasure ha (mul_pos hc hu),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext t; simp only [Function.comp_apply]; ring

/-- Identification of `u.channelMeasure` with `logNormalPowerMeasure`. -/
theorem channelMeasure_eq_logNormalPowerMeasure (u : UwocLink) :
    u.channelMeasure = logNormalPowerMeasure (-2 * u.logAmpVariance) u.turbulenceVarNNReal
      (u.pointingJitterRatio ^ 2) (u.pointingGain * u.pathLoss) := by
  have ha : 0 < u.pointingJitterRatio ^ 2 := sq_pos_of_pos u.pointingJitterRatio_pos
  have hmap : (u.turbulenceMeasure.prod u.pointingMeasure).map (fun p ↦ u.pathLoss * p.1 * p.2) =
      (u.turbulenceMeasure.prod (u.pointingMeasure.map (u.pathLoss * ·))).map
        (fun p ↦ p.1 * p.2) := by
    conv_rhs => rw [← Measure.map_id (μ := u.turbulenceMeasure)]
    rw [Measure.map_prod_map _ _ measurable_id (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext p; simp [mul_assoc, mul_left_comm]
  rw [channelMeasure_def, hmap, pointingMeasure_def,
    boundedPowerMeasure_map_const_mul ha u.pointingGain_pos u.pathLoss_pos, turbulenceMeasure_def,
    show 2 * u.logAmpMean = -2 * u.logAmpVariance by rw [logAmpMean_def]; ring,
    mul_comm u.pathLoss u.pointingGain]
  exact map_prod_logNormalPowerMeasure _ u.turbulenceVarNNReal_ne_zero ha
    (mul_pos u.pointingGain_pos u.pathLoss_pos)

instance isProbabilityMeasure_channelMeasure (u : UwocLink) :
    IsProbabilityMeasure u.channelMeasure := by
  rw [u.channelMeasure_eq_logNormalPowerMeasure]
  exact isProbabilityMeasure_logNormalPowerMeasure _ u.turbulenceVarNNReal_ne_zero
    (sq_pos_of_pos u.pointingJitterRatio_pos) (mul_pos u.pointingGain_pos u.pathLoss_pos)
instance nullSingletonClass_channelMeasure (u : UwocLink) :
    NullSingletonClass u.channelMeasure := by
  rw [u.channelMeasure_eq_logNormalPowerMeasure]; infer_instance

/-- Exact repaired real-valued Lebesgue density of the composite UWOC channel `h_k`. -/
def channelPDFReal (u : UwocLink) (h : ℝ) : ℝ :=
  if 0 < h then (u.pointingJitterRatio ^ 2 * h ^ (u.pointingJitterRatio ^ 2 - 1) /
      (2 * (u.pointingGain * u.pathLoss) ^ (u.pointingJitterRatio ^ 2))) *
    erfc ((log (h / (u.pointingGain * u.pathLoss)) + u.phi) / √(8 * u.logAmpVariance)) *
    exp u.phiPrime else 0
/-- Pointwise agreement between `u.channelPDFReal` and `logNormalPowerPDFReal`. -/
theorem channelPDFReal_eq_logNormalPowerPDFReal (u : UwocLink) (h : ℝ) :
    u.channelPDFReal h = logNormalPowerPDFReal (-2 * u.logAmpVariance) u.turbulenceVarNNReal
      (u.pointingJitterRatio ^ 2) (u.pointingGain * u.pathLoss) h := by
  have ha : 0 < u.pointingJitterRatio ^ 2 := sq_pos_of_pos u.pointingJitterRatio_pos
  have hc : 0 < u.pointingGain * u.pathLoss := mul_pos u.pointingGain_pos u.pathLoss_pos
  rcases le_or_gt h 0 with hh | hh
  · rw [channelPDFReal, ite_eq_right hh.not_gt, logNormalPowerPDFReal_of_nonpos _ _ _ _ hh]
  · rw [channelPDFReal, ite_eq_left hh,
      logNormalPowerPDFReal_of_pos _ u.turbulenceVarNNReal_ne_zero ha hc hh,
      coe_turbulenceVarNNReal,
      show (u.pointingJitterRatio ^ 2) ^ 2 * (4 * u.logAmpVariance) / 2 -
        u.pointingJitterRatio ^ 2 * (-2 * u.logAmpVariance) = u.phiPrime by
        rw [phiPrime_def]; ring,
      show log (h / (u.pointingGain * u.pathLoss)) - (-2 * u.logAmpVariance) +
        u.pointingJitterRatio ^ 2 * (4 * u.logAmpVariance) =
        log (h / (u.pointingGain * u.pathLoss)) + u.phi by rw [phi_def]; ring,
      show √(2 * (4 * u.logAmpVariance)) = √(8 * u.logAmpVariance) by congr 1; ring]; ring
/-- Presentation of `u.channelMeasure` as Lebesgue measure weighted by `u.channelPDFReal`. -/
theorem channelMeasure_eq_withDensity (u : UwocLink) :
    u.channelMeasure = volume.withDensity (fun h ↦ ENNReal.ofReal (u.channelPDFReal h)) := by
  rw [u.channelMeasure_eq_logNormalPowerMeasure, logNormalPowerMeasure_def]; congr 1; ext h
  rw [logNormalPowerPDF_eq_ofReal, u.channelPDFReal_eq_logNormalPowerPDFReal]
/-- The identity random variable under `u.channelMeasure` admits a Lebesgue density. -/
theorem hasPDF_channelMeasure (u : UwocLink) : HasPDF (id : ℝ → ℝ) u.channelMeasure volume := by
  rw [u.channelMeasure_eq_logNormalPowerMeasure]; exact hasPDF_logNormalPowerMeasure _ _ _ _
/-- Almost-everywhere agreement of the Lebesgue density of `u.channelMeasure`. -/
theorem pdf_channelMeasure (u : UwocLink) :
    pdf (id : ℝ → ℝ) u.channelMeasure volume =ᵐ[volume]
      fun h ↦ ENNReal.ofReal (u.channelPDFReal h) := by
  rw [u.channelMeasure_eq_logNormalPowerMeasure]
  refine (pdf_logNormalPowerMeasure (-2 * u.logAmpVariance) u.turbulenceVarNNReal
    (u.pointingJitterRatio ^ 2) (u.pointingGain * u.pathLoss)).mono fun h hh ↦ ?_
  dsimp only; rw [hh, logNormalPowerPDF_eq_ofReal, u.channelPDFReal_eq_logNormalPowerPDFReal]
/-- Unit Lebesgue integral of the repaired UWOC composite channel density `u.channelPDFReal`. -/
theorem integral_channelPDFReal (u : UwocLink) : ∫ h, u.channelPDFReal h = 1 := by
  simp_rw [u.channelPDFReal_eq_logNormalPowerPDFReal]
  exact integral_logNormalPowerPDFReal_one _ u.turbulenceVarNNReal_ne_zero
    (sq_pos_of_pos u.pointingJitterRatio_pos) (mul_pos u.pointingGain_pos u.pathLoss_pos)

/-- Identification of `u.snrMeasure` with a scaled `logNormalPowerMeasure`. -/
theorem snrMeasure_eq_logNormalPowerMeasure (u : UwocLink) :
    u.snrMeasure = logNormalPowerMeasure (2 * (-2 * u.logAmpVariance))
      (4 * u.turbulenceVarNNReal) (u.pointingJitterRatio ^ 2 / 2)
      (u.avgSnr * (u.pointingGain * u.pathLoss) ^ 2) := by
  rw [snrMeasure_def, u.channelMeasure_eq_logNormalPowerMeasure]
  exact map_const_mul_sq_logNormalPowerMeasure _ _ _
    (mul_pos u.pointingGain_pos u.pathLoss_pos) u.avgSnr_pos
instance isProbabilityMeasure_snrMeasure (u : UwocLink) :
    IsProbabilityMeasure u.snrMeasure := by
  rw [u.snrMeasure_eq_logNormalPowerMeasure]; exact isProbabilityMeasure_logNormalPowerMeasure _
    (mul_ne_zero (by norm_num) u.turbulenceVarNNReal_ne_zero)
    (half_pos (sq_pos_of_pos u.pointingJitterRatio_pos))
    (mul_pos u.avgSnr_pos (sq_pos_of_pos (mul_pos u.pointingGain_pos u.pathLoss_pos)))
instance nullSingletonClass_snrMeasure (u : UwocLink) : NullSingletonClass u.snrMeasure := by
  rw [u.snrMeasure_eq_logNormalPowerMeasure]; infer_instance
/-- `u.snrMeasure` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_snrMeasure (u : UwocLink) : ∀ᵐ γ ∂u.snrMeasure, 0 < γ := by
  rw [u.snrMeasure_eq_logNormalPowerMeasure]; exact ae_pos_logNormalPowerMeasure _ _ _ _
/-- `u.snrMeasure` assigns strictly positive mass to `(0, ∞)`. -/
theorem snrMeasure_Ioi_zero_pos (u : UwocLink) : 0 < u.snrMeasure (Ioi 0) := by
  exact measure_Ioi_zero_pos u.ae_pos_snrMeasure

/-- Exact repaired real-valued Lebesgue density of the UWOC instantaneous SNR `γ_k`. -/
def snrPDFReal (u : UwocLink) (γ : ℝ) : ℝ :=
  if 0 < γ then
    (u.pointingJitterRatio ^ 2 * (γ / u.avgSnr) ^ (u.pointingJitterRatio ^ 2 / 2 - 1) /
      (4 * u.avgSnr * (u.pointingGain * u.pathLoss) ^ (u.pointingJitterRatio ^ 2))) *
      erfc (u.theta γ / √(8 * u.logAmpVariance)) * exp u.phiPrime else 0

private lemma log_div_mul_sq_div_two {γ γ₀ : ℝ} (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (c : ℝ) :
    log (γ / (γ₀ * c ^ 2)) / 2 = log (√γ / (c * √γ₀)) := by
  rw [show γ / (γ₀ * c ^ 2) = (√γ / (c * √γ₀)) ^ 2 by
    rw [div_pow, mul_pow, sq_sqrt hγ.le, sq_sqrt hγ₀.le]; ring, log_pow]; ring

private lemma snrPDFReal_eq_logNormalPowerPDFReal (u : UwocLink) (γ : ℝ) :
    u.snrPDFReal γ = logNormalPowerPDFReal (2 * (-2 * u.logAmpVariance))
      (4 * u.turbulenceVarNNReal) (u.pointingJitterRatio ^ 2 / 2)
      (u.avgSnr * (u.pointingGain * u.pathLoss) ^ 2) γ := by
  set a := u.pointingJitterRatio ^ 2; set c := u.pointingGain * u.pathLoss
  set σ2 := u.logAmpVariance
  have hv4 : (4 : ℝ≥0) * u.turbulenceVarNNReal ≠ 0 :=
    mul_ne_zero (by norm_num) u.turbulenceVarNNReal_ne_zero
  have ha2 : 0 < a / 2 := half_pos (sq_pos_of_pos u.pointingJitterRatio_pos)
  have hc : 0 < c := mul_pos u.pointingGain_pos u.pathLoss_pos
  have hγ₀ : 0 < u.avgSnr := u.avgSnr_pos
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [snrPDFReal, ite_eq_right hγ.not_gt, logNormalPowerPDFReal_of_nonpos _ _ _ _ hγ]
  · rw [snrPDFReal, ite_eq_left hγ,
      logNormalPowerPDFReal_of_pos _ hv4 ha2 (mul_pos hγ₀ (sq_pos_of_pos hc)) hγ]
    have h4v : (((4 : ℝ≥0) * u.turbulenceVarNNReal : ℝ≥0) : ℝ) = 16 * σ2 := by
      push_cast; rw [coe_turbulenceVarNNReal]; ring
    have hsqrt : √(2 * (((4 : ℝ≥0) * u.turbulenceVarNNReal : ℝ≥0) : ℝ)) = 2 * √(8 * σ2) := by
      rw [h4v, show (2 : ℝ) * (16 * σ2) = 2 ^ 2 * (8 * σ2) by ring,
        sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two]
    have harg : (log (γ / (u.avgSnr * c ^ 2)) - 2 * (-2 * σ2) +
        a / 2 * (((4 : ℝ≥0) * u.turbulenceVarNNReal : ℝ≥0) : ℝ)) / (2 * √(8 * σ2)) =
        u.theta γ / √(8 * σ2) := by
      rw [h4v, ← div_div, show (log (γ / (u.avgSnr * c ^ 2)) - 2 * (-2 * σ2) +
        a / 2 * (16 * σ2)) / 2 = log (γ / (u.avgSnr * c ^ 2)) / 2 + u.phi by
        dsimp [a, σ2]; rw [phi_def]; ring, log_div_mul_sq_div_two hγ hγ₀ c, theta_def]
    have hpref : a * (γ / u.avgSnr) ^ (a / 2 - 1) / (4 * u.avgSnr * c ^ a) =
        a / 2 * γ ^ (a / 2 - 1) / (2 * (u.avgSnr * c ^ 2) ^ (a / 2)) := by
      rw [div_rpow hγ.le hγ₀.le (a / 2 - 1), mul_rpow hγ₀.le (sq_nonneg c),
        ← rpow_natCast c 2, ← rpow_mul hc.le, show ((2 : ℕ) : ℝ) * (a / 2) = a by norm_num; ring,
        show a / 2 - 1 = a / 2 + -1 by ring, rpow_add hγ₀, rpow_neg_one]
      field_simp [hγ₀.ne', (rpow_pos_of_pos hγ₀ (a / 2)).ne', (rpow_pos_of_pos hc a).ne']; ring
    rw [hsqrt, harg, hpref, show (a / 2) ^ 2 * (((4 : ℝ≥0) * u.turbulenceVarNNReal : ℝ≥0) : ℝ) / 2 -
      a / 2 * (2 * (-2 * σ2)) = u.phiPrime by rw [h4v]; dsimp [a, σ2]; rw [phiPrime_def]; ring]
    ring

/-- Presentation of `u.snrMeasure` as Lebesgue measure weighted by `u.snrPDFReal`. -/
theorem snrMeasure_eq_withDensity (u : UwocLink) :
    u.snrMeasure = volume.withDensity (fun γ ↦ ENNReal.ofReal (u.snrPDFReal γ)) := by
  rw [u.snrMeasure_eq_logNormalPowerMeasure, logNormalPowerMeasure_def]; congr 1; ext γ
  rw [logNormalPowerPDF_eq_ofReal, u.snrPDFReal_eq_logNormalPowerPDFReal]
/-- The identity random variable under `u.snrMeasure` admits a Lebesgue density. -/
theorem hasPDF_snrMeasure (u : UwocLink) : HasPDF (id : ℝ → ℝ) u.snrMeasure volume := by
  rw [u.snrMeasure_eq_logNormalPowerMeasure]; exact hasPDF_logNormalPowerMeasure _ _ _ _
/-- Almost-everywhere agreement of the Lebesgue density of `u.snrMeasure`. -/
theorem pdf_snrMeasure (u : UwocLink) :
    pdf (id : ℝ → ℝ) u.snrMeasure volume =ᵐ[volume]
      fun γ ↦ ENNReal.ofReal (u.snrPDFReal γ) := by
  rw [u.snrMeasure_eq_logNormalPowerMeasure]
  refine (pdf_logNormalPowerMeasure (2 * (-2 * u.logAmpVariance)) (4 * u.turbulenceVarNNReal)
    (u.pointingJitterRatio ^ 2 / 2) (u.avgSnr * (u.pointingGain * u.pathLoss) ^ 2)).mono
    fun γ hγ ↦ ?_
  dsimp only; rw [hγ, logNormalPowerPDF_eq_ofReal, u.snrPDFReal_eq_logNormalPowerPDFReal]
/-- Unit Lebesgue integral of the repaired UWOC instantaneous SNR density `u.snrPDFReal`. -/
theorem integral_snrPDFReal (u : UwocLink) : ∫ γ, u.snrPDFReal γ = 1 := by
  simp_rw [u.snrPDFReal_eq_logNormalPowerPDFReal]
  exact integral_logNormalPowerPDFReal_one _
    (mul_ne_zero (by norm_num) u.turbulenceVarNNReal_ne_zero)
    (half_pos (sq_pos_of_pos u.pointingJitterRatio_pos))
    (mul_pos u.avgSnr_pos (sq_pos_of_pos (mul_pos u.pointingGain_pos u.pathLoss_pos)))

/-- Exact repaired closed-form CDF of the UWOC instantaneous SNR. -/
def snrCDFExact (u : UwocLink) (γ : ℝ) : ℝ :=
  if 0 < γ then (exp u.phiPrime / 2) *
    (erfc (u.theta γ / √(8 * u.logAmpVariance)) * exp (u.theta γ * u.pointingJitterRatio ^ 2) +
    erfc ((4 * u.logAmpVariance * u.pointingJitterRatio ^ 2 - u.theta γ) /
      √(8 * u.logAmpVariance)) * exp (2 * u.logAmpVariance * u.pointingJitterRatio ^ 4)) *
    exp (-u.phi * u.pointingJitterRatio ^ 2) else 0
/-- Unfolding formula for `UwocLink.snrCDFExact`. -/
theorem snrCDFExact_def (u : UwocLink) (γ : ℝ) :
    u.snrCDFExact γ = if 0 < γ then (exp u.phiPrime / 2) *
      (erfc (u.theta γ / √(8 * u.logAmpVariance)) *
        exp (u.theta γ * u.pointingJitterRatio ^ 2) +
      erfc ((4 * u.logAmpVariance * u.pointingJitterRatio ^ 2 - u.theta γ) /
        √(8 * u.logAmpVariance)) * exp (2 * u.logAmpVariance * u.pointingJitterRatio ^ 4)) *
      exp (-u.phi * u.pointingJitterRatio ^ 2) else 0 := by rfl

/-- Exact closed-form evaluation of `cdf u.snrMeasure` via `u.snrCDFExact`. -/
theorem cdf_snrMeasure_eq (u : UwocLink) (γ : ℝ) : cdf u.snrMeasure γ = u.snrCDFExact γ := by
  set a := u.pointingJitterRatio ^ 2; set c := u.pointingGain * u.pathLoss
  set σ2 := u.logAmpVariance
  have ha : 0 < a := sq_pos_of_pos u.pointingJitterRatio_pos
  have hc : 0 < c := mul_pos u.pointingGain_pos u.pathLoss_pos
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [snrCDFExact_def, ite_eq_right hγ.not_gt, u.snrMeasure_eq_logNormalPowerMeasure]
    exact cdf_logNormalPowerMeasure_of_nonpos _
      (mul_ne_zero (by norm_num) u.turbulenceVarNNReal_ne_zero) (half_pos ha)
      (mul_pos u.avgSnr_pos (sq_pos_of_pos hc)) hγ
  · rw [snrCDFExact_def, ite_eq_left hγ, snrMeasure_def, u.channelMeasure_eq_logNormalPowerMeasure,
      show -2 * σ2 = -((u.turbulenceVarNNReal : ℝ) / 2) by
        dsimp [σ2]; rw [coe_turbulenceVarNNReal]; ring,
      cdf_map_const_mul_sq_logNormalPowerMeasure_neg_half_var u.turbulenceVarNNReal_ne_zero ha hc
        u.avgSnr_pos hγ, coe_turbulenceVarNNReal]
    set L := log (√γ / (c * √u.avgSnr))
    have hlog : log (γ / (u.avgSnr * c ^ 2)) / 2 = L := log_div_mul_sq_div_two hγ u.avgSnr_pos c
    have hrpow : (γ / (u.avgSnr * c ^ 2)) ^ (a / 2) =
        exp (u.theta γ * a) * exp (-u.phi * a) := by
      rw [rpow_def_of_pos (div_pos hγ (mul_pos u.avgSnr_pos (sq_pos_of_pos hc))), ← exp_add,
        theta_def, show log (γ / (u.avgSnr * c ^ 2)) * (a / 2) =
          (log (γ / (u.avgSnr * c ^ 2)) / 2) * a by ring, hlog]; congr 1; ring
    have hexp0 : (exp u.phiPrime / 2) * exp (2 * σ2 * u.pointingJitterRatio ^ 4) *
        exp (-u.phi * a) = 1 / 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add,
        show u.phiPrime + 2 * σ2 * u.pointingJitterRatio ^ 4 + -u.phi * a = 0 by
          dsimp [a, σ2]; rw [phiPrime_def, phi_def]; ring, exp_zero]
    have hgauss : cdf (gaussianReal 0 1) ((L + 4 * σ2 / 2) / √(4 * σ2)) =
        erfc ((4 * σ2 * a - u.theta γ) / √(8 * σ2)) / 2 := by
      rw [cdf_gaussianReal_zero_one, div_div,
        ← sqrt_mul (mul_nonneg (by norm_num) u.logAmpVariance_pos.le),
        show 1 + erf ((L + 4 * σ2 / 2) / √(4 * σ2 * 2)) =
          erfc (-((L + 4 * σ2 / 2) / √(4 * σ2 * 2))) by rw [erfc_def, erf_neg, sub_neg_eq_add]]
      congr 2; dsimp [a, L, c, σ2]
      rw [show 4 * u.logAmpVariance * 2 = 8 * u.logAmpVariance by ring, theta_def, phi_def]; ring
    rw [hlog, hrpow, hgauss, show a * (a + 1) * (4 * σ2) / 2 = u.phiPrime by
        dsimp [a, σ2]; rw [phiPrime_def]; ring,
      show √(2 * (4 * σ2)) = √(8 * σ2) by congr 1; ring,
      show L + (a + 1 / 2) * (4 * σ2) = u.theta γ by
        dsimp [a, L, c, σ2]; rw [theta_def, phi_def]; ring]
    linear_combination -erfc ((4 * σ2 * a - u.theta γ) / √(8 * σ2)) * hexp0

/-! #### Printed UWOC Formulas and Counterexamples -/

private lemma exp_neg_mul_exp (x : ℝ) : exp (-x) * exp x = 1 := by
  rw [← exp_add, neg_add_cancel, exp_zero]
private lemma mul_exp_neg_lt_one (x : ℝ) : x * exp (-x) < 1 := by
  calc x * exp (-x) < exp x * exp (-x) :=
        mul_lt_mul_of_pos_right ((lt_add_one x).trans_le (add_one_le_exp x)) (exp_pos _)
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- Printed UWOC composite channel density writing `u.phiPrime` in place of `exp u.phiPrime`. -/
def uwocChannelPDFPaper (u : UwocLink) (h : ℝ) : ℝ :=
  if 0 < h then (u.pointingJitterRatio ^ 2 * h ^ (u.pointingJitterRatio ^ 2 - 1) /
      (2 * (u.pointingGain * u.pathLoss) ^ (u.pointingJitterRatio ^ 2))) *
    erfc ((log (h / (u.pointingGain * u.pathLoss)) + u.phi) / √(8 * u.logAmpVariance)) *
    u.phiPrime else 0
/-- Constant-factor discrepancy between `u.uwocChannelPDFPaper` and `u.channelPDFReal`. -/
theorem uwocChannelPDFPaper_eq_mul (u : UwocLink) (h : ℝ) :
    u.uwocChannelPDFPaper h = u.phiPrime * exp (-u.phiPrime) * u.channelPDFReal h := by
  rw [uwocChannelPDFPaper, channelPDFReal]; split_ifs with hh
  · suffices ∀ a : ℝ, a * u.phiPrime =
        u.phiPrime * exp (-u.phiPrime) * (a * exp u.phiPrime) from this _
    intro a; linear_combination -a * u.phiPrime * exp_neg_mul_exp u.phiPrime
  · ring
/-- Total integral of `u.uwocChannelPDFPaper` is strictly less than `1` for every `UwocLink`. -/
theorem integral_uwocChannelPDFPaper_lt_one (u : UwocLink) :
    ∫ h, u.uwocChannelPDFPaper h < 1 := by
  simp_rw [u.uwocChannelPDFPaper_eq_mul, integral_const_mul, u.integral_channelPDFReal, mul_one]
  exact mul_exp_neg_lt_one u.phiPrime

/-- Printed UWOC instantaneous SNR density omitting `1 / u.avgSnr` and writing `u.phiPrime` in
place of `exp u.phiPrime`. -/
def uwocSnrPDFPaper (u : UwocLink) (γ : ℝ) : ℝ :=
  if 0 < γ then
    (u.pointingJitterRatio ^ 2 * (γ / u.avgSnr) ^ (u.pointingJitterRatio ^ 2 / 2 - 1) /
      (4 * (u.pointingGain * u.pathLoss) ^ (u.pointingJitterRatio ^ 2))) *
      erfc (u.theta γ / √(8 * u.logAmpVariance)) * u.phiPrime else 0
/-- Constant-factor discrepancy between `u.uwocSnrPDFPaper` and `u.snrPDFReal`. -/
theorem uwocSnrPDFPaper_eq_mul (u : UwocLink) (γ : ℝ) :
    u.uwocSnrPDFPaper γ = u.avgSnr * u.phiPrime * exp (-u.phiPrime) * u.snrPDFReal γ := by
  rw [uwocSnrPDFPaper, snrPDFReal]; split_ifs with hγ
  · suffices ∀ a d e : ℝ, (a / (4 * d)) * e * u.phiPrime = u.avgSnr * u.phiPrime *
        exp (-u.phiPrime) * ((a / (4 * u.avgSnr * d)) * e * exp u.phiPrime) from this _ _ _
    intro a d e; rcases eq_or_ne d 0 with rfl | hd
    · simp
    · field_simp [u.avgSnr_pos.ne', hd]
      linear_combination -a * e * u.phiPrime * exp_neg_mul_exp u.phiPrime
  · ring
/-- Total Lebesgue integral of `u.uwocSnrPDFPaper`. -/
theorem integral_uwocSnrPDFPaper_eq (u : UwocLink) :
    ∫ γ, u.uwocSnrPDFPaper γ = u.avgSnr * u.phiPrime * exp (-u.phiPrime) := by
  simp_rw [u.uwocSnrPDFPaper_eq_mul, integral_const_mul, u.integral_snrPDFReal, mul_one]

private lemma table3UwocLink_avgSnr (P : ℝ) (hP : 0 < P) :
    (table3UwocLink P hP).avgSnr = P := by simp [avgSnr_def, table3UwocLink]
private lemma table3UwocLink_phiPrime (P : ℝ) (hP : 0 < P) :
    (table3UwocLink P hP).phiPrime = (table3UwocLink 1 one_pos).phiPrime := by
  simp only [phiPrime_def, logAmpVariance_def, waveNumber_def, table3UwocLink]
/-- Counterexample showing `∫ γ, uwocSnrPDFPaper γ > 1` on `table3UwocLink`. -/
theorem exists_table3UwocLink_integral_uwocSnrPDFPaper_gt_one :
    ∃ (P : ℝ) (hP : 0 < P), 1 < ∫ γ, (table3UwocLink P hP).uwocSnrPDFPaper γ := by
  set u₁ := table3UwocLink 1 one_pos; set c := u₁.phiPrime * exp (-u₁.phiPrime)
  have hc : 0 < c := mul_pos u₁.phiPrime_pos (exp_pos _)
  refine ⟨2 / c, div_pos two_pos hc, ?_⟩
  rw [(table3UwocLink (2 / c) (div_pos two_pos hc)).integral_uwocSnrPDFPaper_eq,
    table3UwocLink_avgSnr, table3UwocLink_phiPrime,
    show 2 / c * u₁.phiPrime * exp (-u₁.phiPrime) = 2 / c * c by ring, div_mul_cancel₀ 2 hc.ne']
  norm_num

/-- Printed UWOC instantaneous SNR CDF writing `u.avgSnr * u.phiPrime / 2` in place of
`exp u.phiPrime / 2`. -/
def uwocSnrCDFPaper (u : UwocLink) (γ : ℝ) : ℝ :=
  if 0 < γ then (u.avgSnr * u.phiPrime / 2) *
    (erfc (u.theta γ / √(8 * u.logAmpVariance)) * exp (u.theta γ * u.pointingJitterRatio ^ 2) +
    erfc ((4 * u.logAmpVariance * u.pointingJitterRatio ^ 2 - u.theta γ) /
      √(8 * u.logAmpVariance)) * exp (2 * u.logAmpVariance * u.pointingJitterRatio ^ 4)) *
    exp (-u.phi * u.pointingJitterRatio ^ 2) else 0
/-- Constant-factor discrepancy between `u.uwocSnrCDFPaper` and `cdf u.snrMeasure`. -/
theorem uwocSnrCDFPaper_eq_mul (u : UwocLink) (γ : ℝ) :
    u.uwocSnrCDFPaper γ = u.avgSnr * u.phiPrime * exp (-u.phiPrime) * cdf u.snrMeasure γ := by
  rw [u.cdf_snrMeasure_eq, uwocSnrCDFPaper, snrCDFExact_def]; split_ifs with hγ
  · suffices ∀ s e : ℝ, u.avgSnr * u.phiPrime / 2 * s * e =
        u.avgSnr * u.phiPrime * exp (-u.phiPrime) * (exp u.phiPrime / 2 * s * e) from this _ _
    intro s e
    linear_combination -(u.avgSnr * u.phiPrime * s * e / 2) * exp_neg_mul_exp u.phiPrime
  · ring
/-- Uniform upper bound on `(table3UwocLink 1 one_pos).uwocSnrCDFPaper` at unit power. -/
theorem table3UwocLink_uwocSnrCDFPaper_lt_one_bound (γ : ℝ) :
    (table3UwocLink 1 one_pos).uwocSnrCDFPaper γ ≤
      (table3UwocLink 1 one_pos).phiPrime * exp (-(table3UwocLink 1 one_pos).phiPrime) := by
  set u := table3UwocLink 1 one_pos
  rw [u.uwocSnrCDFPaper_eq_mul, table3UwocLink_avgSnr, one_mul]
  exact mul_le_of_le_one_right (mul_nonneg u.phiPrime_pos.le (exp_nonneg _))
    (cdf_le_one u.snrMeasure γ)
/-- At unit transmit power, `(table3UwocLink 1 one_pos).uwocSnrCDFPaper γ < 1` for all `γ`. -/
theorem table3UwocLink_uwocSnrCDFPaper_lt_one (γ : ℝ) :
    (table3UwocLink 1 one_pos).uwocSnrCDFPaper γ < 1 := by
  exact (table3UwocLink_uwocSnrCDFPaper_lt_one_bound γ).trans_lt (mul_exp_neg_lt_one _)
/-- Counterexample showing `uwocSnrCDFPaper γ > 1` on `table3UwocLink` at high power. -/
theorem exists_table3UwocLink_uwocSnrCDFPaper_gt_one :
    ∃ (P : ℝ) (hP : 0 < P) (γ : ℝ), 0 < γ ∧ 1 < (table3UwocLink P hP).uwocSnrCDFPaper γ := by
  set u₁ := table3UwocLink 1 one_pos; set c := u₁.phiPrime * exp (-u₁.phiPrime)
  have hc : 0 < c := mul_pos u₁.phiPrime_pos (exp_pos _)
  set P := 2 / c; have hP : 0 < P := div_pos two_pos hc; set u := table3UwocLink P hP
  have htend : ∀ᶠ γ in atTop, (3 / 4 : ℝ) < cdf u.snrMeasure γ :=
    (tendsto_cdf_atTop u.snrMeasure).eventually (Ioi_mem_nhds (by norm_num))
  rcases ((eventually_gt_atTop (0 : ℝ)).and htend).exists with ⟨γ, hγ_pos, hcdf⟩
  refine ⟨P, hP, γ, hγ_pos, ?_⟩
  have hval : u.uwocSnrCDFPaper γ = 2 * cdf u.snrMeasure γ := by
    rw [u.uwocSnrCDFPaper_eq_mul, table3UwocLink_avgSnr, table3UwocLink_phiPrime,
      show P * u₁.phiPrime * exp (-u₁.phiPrime) = P * c by ring, div_mul_cancel₀ 2 hc.ne']
  linarith

end UwocLink

/-! ### 2. RF Channel Model and SNR Statistics -/

/-- Mean RF path loss in dB `-20 * log₁₀(40 * π / 3 * f) - 27 * log₁₀(d_{ut})`. -/
def rfPathLossMeanDb (freqGhz distM : ℝ) : ℝ :=
  -20 * logb 10 (40 * π / 3 * freqGhz) - 27 * logb 10 distM
/-- Unfolding formula for `rfPathLossMeanDb`. -/
theorem rfPathLossMeanDb_def (freqGhz distM : ℝ) :
    rfPathLossMeanDb freqGhz distM =
      -20 * logb 10 (40 * π / 3 * freqGhz) - 27 * logb 10 distM := by rfl

/-- Physical and link-budget parameters of the radio-frequency (RF) link between the unmanned
aerial vehicle (UAV) relay and the terrestrial access point (AP). -/
structure RfLink where
  /-- RF carrier frequency `f` in GHz. -/ frequencyGhz : ℝ
  /-- Average UAV-to-AP propagation distance `d_{ut}` in meters. -/ distanceM : ℝ
  /-- Log-normal shadowing standard deviation `σ_{sh}` in dB. -/ shadowingStdDb : ℝ
  /-- Linear large-scale channel power gain `G_l`. -/ largeScaleGain : ℝ
  /-- Nakagami small-scale fading shape parameter `m`. -/ fadingM : ℝ
  /-- Maximum RF transmit power `P`. -/ txPower : ℝ
  /-- Complex additive Gaussian noise variance `Λ^2`. -/ noiseVariance : ℝ
  /-- Positivity of RF carrier frequency. -/ frequencyGhz_pos : 0 < frequencyGhz
  /-- Positivity of UAV-to-AP distance. -/ distanceM_pos : 0 < distanceM
  /-- Positivity of shadowing standard deviation. -/ shadowingStdDb_pos : 0 < shadowingStdDb
  /-- Positivity of linear large-scale channel gain. -/ largeScaleGain_pos : 0 < largeScaleGain
  /-- Nakagami fading lower bound `1 / 2 ≤ m`. -/ fadingM_ge_half : 1 / 2 ≤ fadingM
  /-- Positivity of RF transmit power. -/ txPower_pos : 0 < txPower
  /-- Positivity of RF noise variance. -/ noiseVariance_pos : 0 < noiseVariance

/-- Representative RF link configuration at `2` GHz, `20` km range, and `m = 1 / 2` Nakagami
fading with transmit power `P`. -/
def table3RfLink (P : ℝ) (hP : 0 < P) : RfLink :=
  { frequencyGhz := 2, distanceM := 20000, shadowingStdDb := 8, fadingM := 1 / 2
    largeScaleGain := dbToLinear (rfPathLossMeanDb 2 20000), txPower := P, noiseVariance := 1
    frequencyGhz_pos := by norm_num, distanceM_pos := by norm_num
    shadowingStdDb_pos := by norm_num, largeScaleGain_pos := dbToLinear_pos _
    fadingM_ge_half := le_rfl, txPower_pos := hP, noiseVariance_pos := by norm_num }

/-- Unfolding structure literal for `table3RfLink`. -/
theorem table3RfLink_def (P : ℝ) (hP : 0 < P) :
    table3RfLink P hP =
      { frequencyGhz := 2, distanceM := 20000, shadowingStdDb := 8, fadingM := 1 / 2
        largeScaleGain := dbToLinear (rfPathLossMeanDb 2 20000), txPower := P, noiseVariance := 1
        frequencyGhz_pos := by norm_num, distanceM_pos := by norm_num
        shadowingStdDb_pos := by norm_num, largeScaleGain_pos := dbToLinear_pos _
        fadingM_ge_half := le_rfl, txPower_pos := hP, noiseVariance_pos := by norm_num } := by rfl

namespace RfLink

/-- Strict positivity of the Nakagami fading parameter `m` from `1 / 2 ≤ m`. -/
theorem fadingM_pos (r : RfLink) : 0 < r.fadingM := by linarith [r.fadingM_ge_half]
/-- Active-symbol RF average SNR `γ̃_k = P / Λ^2`. -/
def avgSnr (r : RfLink) : ℝ := r.txPower / r.noiseVariance
/-- Unfolding formula for `RfLink.avgSnr`. -/
theorem avgSnr_def (r : RfLink) : r.avgSnr = r.txPower / r.noiseVariance := by rfl
/-- Positivity of RF active-symbol average SNR. -/
theorem avgSnr_pos (r : RfLink) : 0 < r.avgSnr := by
  rw [avgSnr_def]; exact div_pos r.txPower_pos r.noiseVariance_pos
/-- Gamma rate parameter `m / (γ̃_k * G_l)` of the RF instantaneous SNR distribution. -/
def snrRate (r : RfLink) : ℝ := r.fadingM / (r.avgSnr * r.largeScaleGain)
/-- Unfolding formula for `RfLink.snrRate`. -/
theorem snrRate_def (r : RfLink) :
    r.snrRate = r.fadingM / (r.avgSnr * r.largeScaleGain) := by rfl
/-- Positivity of `RfLink.snrRate`. -/
theorem snrRate_pos (r : RfLink) : 0 < r.snrRate := by
  rw [snrRate_def]; exact div_pos r.fadingM_pos (mul_pos r.avgSnr_pos r.largeScaleGain_pos)

/-- Gaussian law of the RF large-scale fading in dB with mean `rfPathLossMeanDb` and variance
`σ_{sh}^2`. -/
def largeScaleDbMeasure (r : RfLink) : Measure ℝ :=
  gaussianReal (rfPathLossMeanDb r.frequencyGhz r.distanceM) ⟨r.shadowingStdDb ^ 2, sq_nonneg _⟩
/-- Unfolding formula for `RfLink.largeScaleDbMeasure`. -/
theorem largeScaleDbMeasure_def (r : RfLink) : r.largeScaleDbMeasure =
    gaussianReal (rfPathLossMeanDb r.frequencyGhz r.distanceM)
      ⟨r.shadowingStdDb ^ 2, sq_nonneg _⟩ := by rfl
instance isProbabilityMeasure_largeScaleDbMeasure (r : RfLink) :
    IsProbabilityMeasure r.largeScaleDbMeasure := by
  rw [largeScaleDbMeasure_def]; exact instIsProbabilityMeasureGaussianReal _ _
/-- Unit-power (`Ω = 1`) Nakagami-`m` small-scale RF fading measure `G_s`. -/
def smallScaleMeasure (r : RfLink) : Measure ℝ := nakagamiMeasure r.fadingM 1
/-- Unfolding formula for `RfLink.smallScaleMeasure`. -/
theorem smallScaleMeasure_def (r : RfLink) :
    r.smallScaleMeasure = nakagamiMeasure r.fadingM 1 := by rfl
instance isProbabilityMeasure_smallScaleMeasure (r : RfLink) :
    IsProbabilityMeasure r.smallScaleMeasure := by
  rw [smallScaleMeasure_def]; exact isProbabilityMeasure_nakagamiMeasure r.fadingM_pos one_pos
/-- Composite RF channel amplitude measure `G = G_l^(1/2) * G_s`. -/
def channelMeasure (r : RfLink) : Measure ℝ :=
  r.smallScaleMeasure.map (fun gs ↦ √r.largeScaleGain * gs)
/-- Unfolding formula for `RfLink.channelMeasure`. -/
theorem channelMeasure_def (r : RfLink) :
    r.channelMeasure = r.smallScaleMeasure.map (fun gs ↦ √r.largeScaleGain * gs) := by rfl
/-- Instantaneous RF SNR measure `γ_k = γ̃_k * G^2`. -/
def snrMeasure (r : RfLink) : Measure ℝ := r.channelMeasure.map (fun g ↦ r.avgSnr * g ^ 2)
/-- Unfolding formula for `RfLink.snrMeasure`. -/
theorem snrMeasure_def (r : RfLink) :
    r.snrMeasure = r.channelMeasure.map (fun g ↦ r.avgSnr * g ^ 2) := by rfl

/-- Real-valued Lebesgue density of the unit-power Nakagami-`m` small-scale fading `G_s`. -/
def smallScalePDFReal (r : RfLink) (x : ℝ) : ℝ :=
  if 0 < x then 2 * r.fadingM ^ r.fadingM * x ^ (2 * r.fadingM - 1) / Real.Gamma r.fadingM *
    exp (-(r.fadingM * x ^ 2)) else 0
/-- Pointwise agreement between `r.smallScalePDFReal` and `nakagamiPDFReal`. -/
theorem smallScalePDFReal_eq_nakagamiPDFReal (r : RfLink) (x : ℝ) :
    r.smallScalePDFReal x = nakagamiPDFReal r.fadingM 1 x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [smallScalePDFReal, ite_eq_right hx.not_gt, nakagamiPDFReal_of_nonpos hx]
  · rw [smallScalePDFReal, ite_eq_left hx, nakagamiPDFReal_of_pos r.fadingM_pos one_pos hx,
      div_one]; ring
/-- Unit second moment `𝔼[G_s^2] = 1` of the small-scale Nakagami-`m` fading measure. -/
theorem integral_sq_smallScaleMeasure (r : RfLink) : ∫ x, x ^ 2 ∂r.smallScaleMeasure = 1 := by
  calc ∫ x, x ^ 2 ∂r.smallScaleMeasure
      = ∫ y, y ∂(nakagamiMeasure r.fadingM 1).map (fun x ↦ x ^ 2) := by
        rw [smallScaleMeasure_def, integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ y, y ∂gammaMeasure r.fadingM (r.fadingM / 1) := by
        rw [nakagamiMeasure_map_sq r.fadingM_pos one_pos]
    _ = 1 := by
        rw [div_one, integral_id_gammaMeasure r.fadingM_pos r.fadingM_pos,
          div_self r.fadingM_pos.ne']

/-- Exact identification of the RF instantaneous SNR measure with a Gamma distribution. -/
theorem snrMeasure_eq_gammaMeasure (r : RfLink) :
    r.snrMeasure = gammaMeasure r.fadingM r.snrRate := by
  have hchan : r.channelMeasure = nakagamiMeasure r.fadingM r.largeScaleGain := by
    rw [channelMeasure_def, smallScaleMeasure_def,
      nakagamiMeasure_map_const_mul (sqrt_pos.mpr r.largeScaleGain_pos),
      sq_sqrt r.largeScaleGain_pos.le, mul_one]
  have hcomp : (fun g : ℝ ↦ r.avgSnr * g ^ 2) = (r.avgSnr * ·) ∘ (fun g : ℝ ↦ g ^ 2) := by rfl
  rw [snrMeasure_def, hchan, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    nakagamiMeasure_map_sq r.fadingM_pos r.largeScaleGain_pos,
    gammaMeasure_map_const_mul r.avgSnr_pos, div_div, mul_comm r.largeScaleGain r.avgSnr,
    ← snrRate_def]
instance isProbabilityMeasure_snrMeasure (r : RfLink) : IsProbabilityMeasure r.snrMeasure := by
  rw [r.snrMeasure_eq_gammaMeasure]
  exact isProbabilityMeasure_gammaMeasure r.fadingM_pos r.snrRate_pos
instance nullSingletonClass_snrMeasure (r : RfLink) : NullSingletonClass r.snrMeasure := by
  rw [r.snrMeasure_eq_gammaMeasure]; infer_instance
/-- `r.snrMeasure` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_snrMeasure (r : RfLink) : ∀ᵐ γ ∂r.snrMeasure, 0 < γ := by
  rw [r.snrMeasure_eq_gammaMeasure]; exact ae_pos_gammaMeasure _ _
/-- `r.snrMeasure` assigns strictly positive mass to `(0, ∞)`. -/
theorem snrMeasure_Ioi_zero_pos (r : RfLink) : 0 < r.snrMeasure (Ioi 0) := by
  exact measure_Ioi_zero_pos r.ae_pos_snrMeasure

/-- Real-valued Lebesgue density of the RF instantaneous SNR `γ_k` on `(0, ∞)`. -/
def snrPDFReal (r : RfLink) (γ : ℝ) : ℝ :=
  if 0 < γ then r.fadingM ^ r.fadingM * γ ^ (r.fadingM - 1) /
      (Real.Gamma r.fadingM * r.avgSnr ^ r.fadingM * r.largeScaleGain ^ r.fadingM) *
    exp (-(r.fadingM * γ / (r.avgSnr * r.largeScaleGain))) else 0
/-- On `(0, ∞)`, `r.snrPDFReal` agrees pointwise with `gammaPDFReal`. -/
theorem snrPDFReal_eq_gammaPDFReal_of_pos (r : RfLink) {γ : ℝ} (hγ : 0 < γ) :
    r.snrPDFReal γ = gammaPDFReal r.fadingM r.snrRate γ := by
  rw [snrPDFReal, ite_eq_left hγ, gammaPDFReal_of_nonneg hγ.le, snrRate_def,
    div_rpow r.fadingM_pos.le (mul_pos r.avgSnr_pos r.largeScaleGain_pos).le,
    mul_rpow r.avgSnr_pos.le r.largeScaleGain_pos.le,
    show r.fadingM / (r.avgSnr * r.largeScaleGain) * γ =
      r.fadingM * γ / (r.avgSnr * r.largeScaleGain) by ring]; ring
/-- Almost-everywhere agreement between `r.snrPDFReal` and `gammaPDFReal`. -/
theorem snrPDFReal_eq_gammaPDFReal_ae (r : RfLink) :
    r.snrPDFReal =ᵐ[volume] gammaPDFReal r.fadingM r.snrRate := by
  have hne : ∀ᵐ γ : ℝ ∂volume, γ ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with γ hγ
  rcases lt_or_gt_of_ne hγ with hlt | hgt
  · rw [snrPDFReal, ite_eq_right hlt.not_gt, gammaPDFReal, ite_eq_right hlt.not_ge]
  · exact r.snrPDFReal_eq_gammaPDFReal_of_pos hgt
/-- Presentation of `r.snrMeasure` as Lebesgue measure weighted by `r.snrPDFReal`. -/
theorem snrMeasure_eq_withDensity (r : RfLink) :
    r.snrMeasure = volume.withDensity (fun γ ↦ ENNReal.ofReal (r.snrPDFReal γ)) := by
  rw [r.snrMeasure_eq_gammaMeasure, gammaMeasure_eq_withDensity_ofReal]
  exact withDensity_congr_ae (r.snrPDFReal_eq_gammaPDFReal_ae.symm.fun_comp ENNReal.ofReal)
/-- The identity random variable under `r.snrMeasure` admits a Lebesgue density. -/
theorem hasPDF_snrMeasure (r : RfLink) : HasPDF (id : ℝ → ℝ) r.snrMeasure volume := by
  exact hasPDF_of_hasLaw_gammaMeasure
    ⟨measurable_id.aemeasurable, by rw [Measure.map_id, r.snrMeasure_eq_gammaMeasure]⟩
/-- Almost-everywhere agreement of the Lebesgue density of `r.snrMeasure`. -/
theorem pdf_snrMeasure (r : RfLink) :
    pdf (id : ℝ → ℝ) r.snrMeasure volume =ᵐ[volume]
      fun γ ↦ ENNReal.ofReal (r.snrPDFReal γ) := by
  have hpdf := pdf_eq_gammaPDF_of_hasLaw_gammaMeasure
    (X := (id : ℝ → ℝ)) (a := r.fadingM) (r := r.snrRate) (P := r.snrMeasure)
    ⟨measurable_id.aemeasurable, by rw [Measure.map_id, r.snrMeasure_eq_gammaMeasure]⟩
  filter_upwards [hpdf, r.snrPDFReal_eq_gammaPDFReal_ae] with γ h1 h2; rw [h1, h2, gammaPDF]

/-- Closed-form RF SNR cumulative distribution function via `regularizedGamma`. -/
theorem cdf_snrMeasure_eq_regularizedGamma (r : RfLink) (γ : ℝ) :
    cdf r.snrMeasure γ = regularizedGamma r.fadingM (r.snrRate * γ) := by
  rw [r.snrMeasure_eq_gammaMeasure, cdf_gammaMeasure_eq r.fadingM_pos r.snrRate_pos]
/-- Closed-form RF SNR cumulative distribution function via `lowerIncompleteGamma`. -/
theorem cdf_snrMeasure_eq (r : RfLink) (γ : ℝ) :
    cdf r.snrMeasure γ = lowerIncompleteGamma r.fadingM
      (r.fadingM * γ / (r.avgSnr * r.largeScaleGain)) / Real.Gamma r.fadingM := by
  rw [r.cdf_snrMeasure_eq_regularizedGamma, regularizedGamma_eq_div, snrRate_def,
    div_mul_eq_mul_div]

end RfLink

end Papers.arxiv_2104_13236
