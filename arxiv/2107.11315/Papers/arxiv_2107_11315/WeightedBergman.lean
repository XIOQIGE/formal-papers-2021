/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Llinares, "Norms of inclusions
   between some spaces of analytic functions", arXiv:2107.11315,
   https://arxiv.org/abs/2107.11315, DOI: https://doi.org/10.1007/s43037-021-00161-7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.Complex.WeightedBanach.AreaMeasure
public import PaperLib.Analysis.Complex.WeightedBanach.Bergman
public import PaperLib.Analysis.Complex.WeightedBanach.BergmanCore
public import PaperLib.Analysis.Complex.WeightedBanach.MoebiusKernels
public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import PaperLib.Analysis.SpecialFunctions.ZeroBalancedHypergeometric

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Standard Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$ ($0 < p < \infty$, $\alpha > -1$)

Formalizes the shared measure, integral $p$-mean, Euler Beta, Möbius derivative, and weighted
Bergman APIs built directly on the canonical `PaperLib` carriers
`Complex.normalizedWeightedDiskAreaMeasure`, `Complex.diskIntegralMeanLp`,
`Complex.NormalizedWeightedBergmanSpace`, `Real.eulerBeta`, and `Complex.diskMoebius`, together
with sharp interior point-evaluation estimates and extremal characterization in $A_\alpha^p$
(Lemma A).

## Main declarations

* `Papers.arxiv_2107_11315.normalizedWeightedDiskAreaMeasure_eq_smul`,
  `Papers.arxiv_2107_11315.ae_mem_ball_normalizedWeightedDiskAreaMeasure`,
  `Papers.arxiv_2107_11315.normalizedWeightedDiskAreaMeasure_real_univ`,
  `Papers.arxiv_2107_11315.integral_normalizedWeightedDiskAreaMeasure_eq`,
  `Papers.arxiv_2107_11315.integrable_normalizedWeightedDiskAreaMeasure_iff`,
  `Papers.arxiv_2107_11315.ae_ball_of_ae_normalizedWeightedDiskAreaMeasure`,
  `Papers.arxiv_2107_11315.normalizedWeightedDiskAreaMeasure_ball_pos`
  (plus `aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn`):
  bridge between `Complex.normalizedWeightedDiskAreaMeasure` and `Complex.weightedDiskAreaMeasure`.
* `Papers.arxiv_2107_11315.diskIntegralMeanLp_eq_radialMean_rpow`,
  `Papers.arxiv_2107_11315.diskIntegralMeanLp_rpow_eq`,
  `Papers.arxiv_2107_11315.diskIntegralMeanLp_eq_intervalIntegral`,
  `Papers.arxiv_2107_11315.diskIntegralMeanLp_mono`:
  bridge between `Complex.diskIntegralMeanLp` and `Complex.DiskHardySpace.radialMean`, including
  radial monotonicity for holomorphic functions.
* `Papers.arxiv_2107_11315.lintegral_guardedEnormRpow_lt_top_of_integrable`,
  `Papers.arxiv_2107_11315.integrable_norm_rpow_of_normalizedBergman`,
  `Papers.arxiv_2107_11315.norm_normalizedBergman_rpow_eq_integral`,
  `Papers.arxiv_2107_11315.norm_normalizedBergman_rpow_eq_radial_integral`,
  `Papers.arxiv_2107_11315.norm_normalizedBergman_monomial_zero`,
  `Papers.arxiv_2107_11315.normalizedBergmanConst`,
  `Papers.arxiv_2107_11315.normalizedBergmanConst_apply_of_mem`,
  `Papers.arxiv_2107_11315.norm_normalizedBergmanConst`,
  `Papers.arxiv_2107_11315.norm_normalizedBergman_le_of_forall_norm_le`,
  `Papers.arxiv_2107_11315.integrable_norm_rpow_of_le_exponent`,
  `Papers.arxiv_2107_11315.norm_le_norm_of_le_exponent`,
  `Papers.arxiv_2107_11315.norm_normalizedBergman_eq_mul_diskWeightedBergmanNorm`:
  integration, radial Fubini, exponent monotonicity, and norm scaling API on
  `Complex.NormalizedWeightedBergmanSpace p α`.
* `Papers.arxiv_2107_11315.eulerBeta_eq_integral`,
  `Papers.arxiv_2107_11315.eulerBeta_half_one`,
  `Papers.arxiv_2107_11315.two_div_eulerBeta_half_add_one_strictMono`,
  `Papers.arxiv_2107_11315.one_le_two_div_eulerBeta_half_add_one`:
  integral representation, half-unit value, and monotonicity of $2 / B(\tfrac{1}{2}, \alpha + 1)$
  for `Real.eulerBeta`.
* `Papers.arxiv_2107_11315.deriv_diskMoebius`:
  exact `deriv` specialization of `Complex.hasDerivAt_diskMoebius` on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2107_11315.bergmanPointwiseKernel`,
  `Papers.arxiv_2107_11315.bergmanPointwiseKernel_apply_of_mem`,
  `Papers.arxiv_2107_11315.norm_bergmanPointwiseKernel`,
  `Papers.arxiv_2107_11315.bergman_pointwise_bound`,
  `Papers.arxiv_2107_11315.bergman_pointwise_eq_iff`:
  reproducing-type extremal kernels $k_\zeta(z) = (1 - \bar\zeta z)^{-2(\alpha + 2)/p}$, exact
  norms, sharp pointwise bound
  $|g(\zeta)| \le (1 - |\zeta|^2)^{-(\alpha + 2)/p} \|g\|_{A_\alpha^p}$,
  and classification of extremal functions in `Complex.NormalizedWeightedBergmanSpace p α`
  for all $0 < p < \infty$ and $\alpha > -1$.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`):
  - Introduction definitions and notation (Section 1, Introduction):
    uses canonical `Complex.normalizedWeightedDiskAreaMeasure`, `Complex.diskIntegralMeanLp`,
    `Complex.NormalizedWeightedBergmanSpace`, `Complex.diskMoebius`, and `Real.eulerBeta`.
  - Pointwise estimates in $A_\alpha^p$ (Section 2, Lemma A):
    `bergmanPointwiseKernel`, `bergman_pointwise_bound`, `bergman_pointwise_eq_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Papers.arxiv_2107_11315

/-! ### 1. Normalized Weighted Area Probability Measure Bridge -/

section NormalizedWeightedDiskAreaMeasure

/-- For `-1 < α`, `Complex.normalizedWeightedDiskAreaMeasure α` coincides with
`ENNReal.ofReal (α + 1) • Complex.weightedDiskAreaMeasure α`. -/
theorem normalizedWeightedDiskAreaMeasure_eq_smul {α : ℝ} (hα : -1 < α) :
    Complex.normalizedWeightedDiskAreaMeasure α =
      ENNReal.ofReal (α + 1) • Complex.weightedDiskAreaMeasure α := by
  have hα1 : 0 < α + 1 := by linarith
  have hpi : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  have hmeas_w : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  ext s hs
  rw [Complex.normalizedWeightedDiskAreaMeasure_def, withDensity_apply _ hs, smul_apply,
    smul_eq_mul, Complex.weightedDiskAreaMeasure_def, withDensity_apply _ hs,
    Complex.diskAreaMeasure_def, setLIntegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator hs, Measure.restrict_restrict hs,
    ← lintegral_indicator (hs.inter isOpen_ball.measurableSet), ← mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal (α + 1) * ENNReal.ofReal Real.pi⁻¹) _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun z ↦ ?_
  by_cases hzs : z ∈ s <;> by_cases hzb : z ∈ ball (0 : ℂ) 1
  · have hz1 : 0 ≤ (1 - ‖z‖ ^ 2) ^ α :=
      Real.rpow_nonneg (by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hzb]) _
    rw [indicator_of_mem hzs, Complex.normalizedWeightedDiskAreaDensity_of_mem α hzb,
      indicator_of_mem (And.intro hzs hzb), div_eq_mul_inv,
      ENNReal.ofReal_mul (mul_nonneg hα1.le hpi.le), ENNReal.ofReal_mul hα1.le]
  · simp [hzs, hzb]
  · simp [hzs, hzb]
  · simp [hzs, hzb]

/-- `Complex.normalizedWeightedDiskAreaMeasure α` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_normalizedWeightedDiskAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂Complex.normalizedWeightedDiskAreaMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff]
  change (Complex.normalizedWeightedDiskAreaMeasure α) (ball (0 : ℂ) 1)ᶜ = 0
  rw [Complex.normalizedWeightedDiskAreaMeasure_def,
    withDensity_apply _ isOpen_ball.measurableSet.compl,
    setLIntegral_eq_zero_iff' isOpen_ball.measurableSet.compl
      (Complex.measurable_normalizedWeightedDiskAreaDensity α).aemeasurable]
  exact Eventually.of_forall fun z hz ↦ Complex.normalizedWeightedDiskAreaDensity_of_notMem α hz

/-- Real total mass `(Complex.normalizedWeightedDiskAreaMeasure α).real univ = 1` for `-1 < α`. -/
theorem normalizedWeightedDiskAreaMeasure_real_univ (α : ℝ) [Fact (-1 < α)] :
    (Complex.normalizedWeightedDiskAreaMeasure α).real univ = 1 := by
  rw [Measure.real, Complex.normalizedWeightedDiskAreaMeasure_univ Fact.out, ENNReal.toReal_one]

/-- Bochner integration against `Complex.normalizedWeightedDiskAreaMeasure α` equals `(α + 1)`
times Bochner integration against `Complex.weightedDiskAreaMeasure α` for `-1 < α`. -/
theorem integral_normalizedWeightedDiskAreaMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα : -1 < α) (g : ℂ → E) :
    ∫ z, g z ∂Complex.normalizedWeightedDiskAreaMeasure α =
      (α + 1) • ∫ z, g z ∂Complex.weightedDiskAreaMeasure α := by
  rw [normalizedWeightedDiskAreaMeasure_eq_smul hα, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith)]

/-- Integrability against `Complex.normalizedWeightedDiskAreaMeasure α` is equivalent to
integrability against `Complex.weightedDiskAreaMeasure α` for `-1 < α`. -/
theorem integrable_normalizedWeightedDiskAreaMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα : -1 < α) {g : ℂ → E} :
    Integrable g (Complex.normalizedWeightedDiskAreaMeasure α) ↔
      Integrable g (Complex.weightedDiskAreaMeasure α) := by
  have hne : ENNReal.ofReal (α + 1) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [normalizedWeightedDiskAreaMeasure_eq_smul hα,
    integrable_smul_measure hne ENNReal.ofReal_ne_top]

/-- Any function continuous on `Metric.ball (0 : ℂ) 1` is `AEStronglyMeasurable` with respect to
`Complex.normalizedWeightedDiskAreaMeasure α`. -/
theorem aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] {α : ℝ} {g : ℂ → E}
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable g (Complex.normalizedWeightedDiskAreaMeasure α) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_ball_normalizedWeightedDiskAreaMeasure α)]
  exact hg.aestronglyMeasurable isOpen_ball.measurableSet

/-- An a.e. property for `Complex.normalizedWeightedDiskAreaMeasure α` (`-1 < α`) holds a.e.
with respect to Lebesgue measure restricted to `Metric.ball (0 : ℂ) 1`. -/
theorem ae_ball_of_ae_normalizedWeightedDiskAreaMeasure {α : ℝ} (hα : -1 < α) {P : ℂ → Prop}
    (hP : ∀ᵐ z ∂Complex.normalizedWeightedDiskAreaMeasure α, P z) :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), P z := by
  have hae_w : ∀ᵐ z ∂Complex.weightedDiskAreaMeasure α, P z := by
    rw [ae_iff] at hP ⊢
    rw [normalizedWeightedDiskAreaMeasure_eq_smul hα, smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right (ENNReal.ofReal_pos.mpr (by linarith)).ne'] at hP
    exact hP
  have hae_d : ∀ᵐ z ∂Complex.diskAreaMeasure, P z := by
    rw [Complex.weightedDiskAreaMeasure_def] at hae_w
    filter_upwards [(ae_withDensity_iff
      (((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal)).mp
        hae_w, Complex.ae_mem_ball_diskAreaMeasure] with z hz hzB
    change ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) ≠ 0 → P z at hz
    exact hz (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
      (by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hzB]) α)).ne'
  rw [ae_iff, Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero] at hae_d
  exact ae_iff.mpr (hae_d.resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne')

/-- Any open ball `ball z₀ δ ⊆ ball 0 1` (`δ > 0`) has positive real measure under
`Complex.normalizedWeightedDiskAreaMeasure α` (`-1 < α`). -/
theorem normalizedWeightedDiskAreaMeasure_ball_pos {α : ℝ} (hα : -1 < α) {z₀ : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hsub : ball z₀ δ ⊆ ball (0 : ℂ) 1) :
    0 < (Complex.normalizedWeightedDiskAreaMeasure α).real (ball z₀ δ) := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ ?_
  have hae : ∀ᵐ z ∂Complex.normalizedWeightedDiskAreaMeasure α, z ∉ ball z₀ δ := by
    rw [ae_iff]; convert (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0.symm using 2
    ext x; simp
  have hae' := ae_ball_of_ae_normalizedWeightedDiskAreaMeasure hα hae; rw [ae_iff] at hae'
  have hres : volume.restrict (ball (0 : ℂ) 1) (ball z₀ δ) = 0 := by
    convert hae' using 2; ext x; simp
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hsub] at hres
  exact (Metric.measure_ball_pos volume z₀ hδ).ne' hres

end NormalizedWeightedDiskAreaMeasure

/-! ### 2. Integral $p$-Means Bridge for `Complex.diskIntegralMeanLp` -/

section DiskIntegralMeanLpBridge

/-- `Complex.diskIntegralMeanLp p r f` equals
`(Complex.DiskHardySpace.radialMean p f r) ^ (1 / p)`. -/
theorem diskIntegralMeanLp_eq_radialMean_rpow (p r : ℝ) (f : ℂ → ℂ) :
    Complex.diskIntegralMeanLp p r f = (Complex.DiskHardySpace.radialMean p f r) ^ (1 / p) := by
  rw [Complex.diskIntegralMeanLp_def, Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [mul_comm Complex.I (θ : ℂ)]

/-- Raising `Complex.diskIntegralMeanLp p r f` to the `p`-th power recovers
`Complex.DiskHardySpace.radialMean p f r` whenever `p ≠ 0`. -/
theorem diskIntegralMeanLp_rpow_eq {p : ℝ} (hp : p ≠ 0) (r : ℝ) (f : ℂ → ℂ) :
    Complex.diskIntegralMeanLp p r f ^ p = Complex.DiskHardySpace.radialMean p f r := by
  rw [diskIntegralMeanLp_eq_radialMean_rpow,
    ← Real.rpow_mul (Complex.DiskHardySpace.radialMean_nonneg p f r),
    one_div_mul_cancel hp, Real.rpow_one]

/-- Interval-integral formula for `Complex.diskIntegralMeanLp p r f`:
`((2 * Real.pi)⁻¹ * ∫ θ in 0..2π, ‖f (r * exp (I * θ))‖ ^ p) ^ (1 / p)`. -/
theorem diskIntegralMeanLp_eq_intervalIntegral (p r : ℝ) (f : ℂ → ℂ) :
    Complex.diskIntegralMeanLp p r f =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ p) ^ (1 / p) := by
  rw [diskIntegralMeanLp_eq_radialMean_rpow, Complex.DiskHardySpace.radialMean_eq_intervalIntegral]

/-- Monotonicity of `Complex.diskIntegralMeanLp p r f` in `r ∈ [0, 1)` for holomorphic `f` on
`Metric.ball (0 : ℂ) 1` and any `0 < p`. -/
theorem diskIntegralMeanLp_mono {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    Complex.diskIntegralMeanLp p r₁ f ≤ Complex.diskIntegralMeanLp p r₂ f := by
  rw [diskIntegralMeanLp_eq_radialMean_rpow, diskIntegralMeanLp_eq_radialMean_rpow]
  exact Real.rpow_le_rpow (Complex.DiskHardySpace.radialMean_nonneg p f r₁)
    (Complex.DiskHardySpace.radialMean_mono hp hf hr₁ hr₁₂ hr₂)
    (one_div_nonneg.mpr hp.le)

end DiskIntegralMeanLpBridge

/-! ### 3. Weighted Bergman Space $A_\alpha^p$ Helper API -/

section NormalizedBergmanAPI

/-- Finiteness of `∫⁻ z in ball 0 1, Complex.guardedEnormRpow p (f z) ∂dA_α` from `Integrable`. -/
theorem lintegral_guardedEnormRpow_lt_top_of_integrable {p α : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hint : Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.normalizedWeightedDiskAreaMeasure α)) :
    ∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow p (f z)
      ∂Complex.normalizedWeightedDiskAreaMeasure α < ⊤ := by
  have hle :
      (∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow p (f z)
          ∂Complex.normalizedWeightedDiskAreaMeasure α) ≤
        ∫⁻ z, ‖‖f z‖ ^ p‖ₑ ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z ↦ ?_)
    rw [Complex.guardedEnormRpow_of_pos hp, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact hle.trans_lt hint.2

/-- Every `f : Complex.NormalizedWeightedBergmanSpace p α` (`0 < p`) has integrable `‖f z‖ ^ p`
against `Complex.normalizedWeightedDiskAreaMeasure α`. -/
theorem integrable_norm_rpow_of_normalizedBergman {p α : ℝ} (hp : 0 < p)
    (f : Complex.NormalizedWeightedBergmanSpace p α) :
    Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.normalizedWeightedDiskAreaMeasure α) := by
  refine ⟨(f.measurable.norm.pow_const p).aestronglyMeasurable, ?_⟩
  have heq : (fun z : ℂ ↦ ‖‖f z‖ ^ p‖ₑ) = fun z : ℂ ↦ Complex.guardedEnormRpow p (f z) := by
    ext z
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      Complex.guardedEnormRpow_of_pos hp, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [HasFiniteIntegral, heq]
  exact f.lintegral_lt_top

/-- The `p`-th power of `‖f‖` on `Complex.NormalizedWeightedBergmanSpace p α` equals the Bochner
integral of `‖f z‖ ^ p` against `Complex.normalizedWeightedDiskAreaMeasure α` for `0 < p`. -/
theorem norm_normalizedBergman_rpow_eq_integral {p α : ℝ} (hp : 0 < p)
    (f : Complex.NormalizedWeightedBergmanSpace p α) :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α := by
  have hint := integrable_norm_rpow_of_normalizedBergman hp f
  have hnn : 0 ≤ ∫ z, ‖f z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have heq_enn : ENNReal.ofReal (‖f‖ ^ p) =
      ENNReal.ofReal (∫ z, ‖f z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      ← f.lintegral_enorm_rpow_eq_ofReal_norm_rpow hp]
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  exact (ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg f.norm_nonneg p) hnn).mp heq_enn

private lemma circleAverage_norm_rpow_eq_radialMean (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = Complex.DiskHardySpace.radialMean p f r := by
  rw [Real.circleAverage_def, Complex.DiskHardySpace.radialMean_eq_intervalIntegral, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [circleMap_zero, mul_comm (θ : ℂ) Complex.I]

/-- Radial Fubini representation of `‖f‖ ^ p` on `Complex.NormalizedWeightedBergmanSpace p α`
for `0 < p` and `-1 < α`. -/
theorem norm_normalizedBergman_rpow_eq_radial_integral {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.NormalizedWeightedBergmanSpace p α) :
    ‖f‖ ^ p =
      (α + 1) *
        ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ p := by
  rw [norm_normalizedBergman_rpow_eq_integral hp f,
    integral_normalizedWeightedDiskAreaMeasure_eq hα, smul_eq_mul,
    Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
      ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
        (integrable_norm_rpow_of_normalizedBergman hp f))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [circleAverage_norm_rpow_eq_radialMean, diskIntegralMeanLp_rpow_eq hp.ne']

/-- Exact norm of the constant monomial `Complex.NormalizedWeightedBergmanSpace.monomial p α hα 0`
for `0 < p` and `-1 < α`. -/
theorem norm_normalizedBergman_monomial_zero {p α : ℝ} (hp : 0 < p) (hα : -1 < α) :
    ‖Complex.NormalizedWeightedBergmanSpace.monomial p α hα 0‖ = 1 := by
  have h1 : ‖Complex.NormalizedWeightedBergmanSpace.monomial p α hα 0‖ ^ p = 1 := by
    rw [norm_normalizedBergman_rpow_eq_integral hp]
    have hae :
        (fun z ↦ ‖Complex.NormalizedWeightedBergmanSpace.monomial p α hα 0 z‖ ^ p) =ᵐ[
          Complex.normalizedWeightedDiskAreaMeasure α] fun _ ↦ (1 : ℝ) :=
      (ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
        simp [Complex.NormalizedWeightedBergmanSpace.monomial_apply_of_mem p α hα 0 hz]
    let _ : Fact (-1 < α) := ⟨hα⟩
    rw [integral_congr_ae hae, integral_const, normalizedWeightedDiskAreaMeasure_real_univ,
      smul_eq_mul, mul_one]
  exact Real.rpow_left_injOn hp.ne'
    (Complex.NormalizedWeightedBergmanSpace.norm_nonneg _) zero_le_one
    (by simpa [Real.one_rpow] using h1)

/-- Constant function `z ↦ c` on `Metric.ball (0 : ℂ) 1` inside
`Complex.NormalizedWeightedBergmanSpace p α`. -/
def normalizedBergmanConst {p α : ℝ} (hα : -1 < α) (c : ℂ) :
    Complex.NormalizedWeightedBergmanSpace p α :=
  c • Complex.NormalizedWeightedBergmanSpace.monomial p α hα 0

/-- On `Metric.ball (0 : ℂ) 1`, `normalizedBergmanConst hα c` evaluates to `c`. -/
@[simp]
theorem normalizedBergmanConst_apply_of_mem {p α : ℝ} (hα : -1 < α) (c : ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (normalizedBergmanConst (p := p) hα c) z = c := by
  rw [normalizedBergmanConst, Complex.NormalizedWeightedBergmanSpace.smul_apply,
    Complex.NormalizedWeightedBergmanSpace.monomial_apply_of_mem p α hα 0 hz, pow_zero, mul_one]

/-- Exact norm of `normalizedBergmanConst hα c`: `‖normalizedBergmanConst hα c‖ = ‖c‖`. -/
theorem norm_normalizedBergmanConst {p α : ℝ} (hp : 0 < p) (hα : -1 < α) (c : ℂ) :
    ‖normalizedBergmanConst (p := p) hα c‖ = ‖c‖ := by
  rw [normalizedBergmanConst, Complex.NormalizedWeightedBergmanSpace.norm_smul,
    norm_normalizedBergman_monomial_zero hp hα, mul_one]

/-- Uniform bound on `Metric.ball (0 : ℂ) 1` implies `‖f‖ ≤ C` in
`Complex.NormalizedWeightedBergmanSpace p α` for `0 < p` and `-1 < α`. -/
theorem norm_normalizedBergman_le_of_forall_norm_le {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.NormalizedWeightedBergmanSpace p α) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) : ‖f‖ ≤ C := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hle : ∫ z, ‖f z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α ≤ C ^ p := by
    calc ∫ z, ‖f z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α
        ≤ ∫ _z, C ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α :=
          integral_mono_ae (integrable_norm_rpow_of_normalizedBergman hp f)
            (integrable_const _) ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono
              fun z hz ↦ Real.rpow_le_rpow (norm_nonneg _) (h z hz) hp.le)
      _ = C ^ p := by simp
  have hpow : ‖f‖ ^ p ≤ C ^ p := by
    rwa [norm_normalizedBergman_rpow_eq_integral hp f]
  exact (Real.rpow_le_rpow_iff f.norm_nonneg hC hp).mp hpow

/-- Monotonicity of integrability in the exponent on `Complex.NormalizedWeightedBergmanSpace`:
for `0 < p₁ ≤ p₂` and `-1 < α`, every `f : Complex.NormalizedWeightedBergmanSpace p₂ α` has
`‖f z‖ ^ p₁` integrable against `Complex.normalizedWeightedDiskAreaMeasure α`. -/
theorem integrable_norm_rpow_of_le_exponent {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hα : -1 < α) (f : Complex.NormalizedWeightedBergmanSpace p₂ α) :
    Integrable (fun z ↦ ‖f z‖ ^ p₁) (Complex.normalizedWeightedDiskAreaMeasure α) := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hp₂ : 0 < p₂ := hp₁.trans_le hp₁₂
  set q : ℝ := p₂ / p₁
  have hq1 : 1 ≤ q := (one_le_div hp₁).mpr hp₁₂
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  set g : ℂ → ℝ := fun z ↦ ‖f z‖ ^ p₁
  have hg_nn : ∀ z : ℂ, 0 ≤ g z := fun z ↦ Real.rpow_nonneg (norm_nonneg _) p₁
  have hg_meas : AEStronglyMeasurable g (Complex.normalizedWeightedDiskAreaMeasure α) :=
    (f.measurable.norm.pow_const p₁).aestronglyMeasurable
  have hf₂_int := integrable_norm_rpow_of_normalizedBergman hp₂ f
  have hg_rpow_int :
      Integrable (fun z ↦ ‖g z‖ ^ (ENNReal.ofReal q).toReal)
        (Complex.normalizedWeightedDiskAreaMeasure α) := by
    rw [ENNReal.toReal_ofReal hq0.le]
    refine hf₂_int.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    rw [Real.norm_of_nonneg (hg_nn z), ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ p₂ hp₁.ne']
  have hg_memLp : MemLp g (ENNReal.ofReal q) (Complex.normalizedWeightedDiskAreaMeasure α) :=
    (integrable_norm_rpow_iff hg_meas (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top).mp hg_rpow_int
  have hq1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  exact memLp_one_iff_integrable.mp (hg_memLp.mono_exponent hq1')

/-- Monotonicity of weighted Bergman norms in the exponent: for `0 < p₁ ≤ p₂`, `-1 < α`, and
functions `f₁ : Complex.NormalizedWeightedBergmanSpace p₁ α`,
`f₂ : Complex.NormalizedWeightedBergmanSpace p₂ α` agreeing on `Metric.ball (0 : ℂ) 1`, one has
`‖f₁‖ ≤ ‖f₂‖`. -/
theorem norm_le_norm_of_le_exponent {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hα : -1 < α) (f₁ : Complex.NormalizedWeightedBergmanSpace p₁ α)
    (f₂ : Complex.NormalizedWeightedBergmanSpace p₂ α)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, f₁ z = f₂ z) : ‖f₁‖ ≤ ‖f₂‖ := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hp₂ : 0 < p₂ := hp₁.trans_le hp₁₂
  set q : ℝ := p₂ / p₁
  have hq1 : 1 ≤ q := (one_le_div hp₁).mpr hp₁₂
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  set g : ℂ → ℝ := fun z ↦ ‖f₂ z‖ ^ p₁
  have hg_nn : ∀ z : ℂ, 0 ≤ g z := fun z ↦ Real.rpow_nonneg (norm_nonneg _) p₁
  have hg_int : Integrable g (Complex.normalizedWeightedDiskAreaMeasure α) :=
    integrable_norm_rpow_of_le_exponent hp₁ hp₁₂ hα f₂
  have hf₂_int := integrable_norm_rpow_of_normalizedBergman hp₂ f₂
  have hgp_int :
      Integrable (fun z ↦ g z ^ q) (Complex.normalizedWeightedDiskAreaMeasure α) := by
    refine hf₂_int.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p₂ hp₁.ne']
  have hjensen :
      (∫ z, g z ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ q ≤
        ∫ z, ‖f₂ z‖ ^ p₂ ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    have hj := (convexOn_rpow hq1).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
      (Eventually.of_forall hg_nn) hg_int hgp_int
    refine hj.trans_eq (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
    dsimp only [g]
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p₂ hp₁.ne']
  have hf₁_eq : ∫ z, ‖f₁ z‖ ^ p₁ ∂Complex.normalizedWeightedDiskAreaMeasure α =
      ∫ z, g z ∂Complex.normalizedWeightedDiskAreaMeasure α :=
    integral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun z hz ↦ by
      dsimp only [g]; rw [heq z hz])
  calc ‖f₁‖
      = (‖f₁‖ ^ p₁) ^ (1 / p₁) := by
          rw [← Real.rpow_mul f₁.norm_nonneg, mul_one_div_cancel hp₁.ne', Real.rpow_one]
    _ = ((∫ z, g z ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ q) ^ (1 / p₂) := by
          rw [norm_normalizedBergman_rpow_eq_integral hp₁ f₁, hf₁_eq,
            ← Real.rpow_mul (integral_nonneg hg_nn)]
          congr 1; dsimp only [q]; field_simp [hp₁.ne', hp₂.ne']
    _ ≤ (∫ z, ‖f₂ z‖ ^ p₂ ∂Complex.normalizedWeightedDiskAreaMeasure α) ^ (1 / p₂) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg hg_nn) q) hjensen
            (one_div_nonneg.mpr hp₂.le)
    _ = ‖f₂‖ := by
          rw [← norm_normalizedBergman_rpow_eq_integral hp₂ f₂,
            ← Real.rpow_mul f₂.norm_nonneg, mul_one_div_cancel hp₂.ne', Real.rpow_one]

/-- Norm bridge between `Complex.NormalizedWeightedBergmanSpace p α` and
`Complex.DiskWeightedBergmanSpace p α` when `1 ≤ p` and `-1 < α`. -/
theorem norm_normalizedBergman_eq_mul_diskWeightedBergmanNorm {p α : ℝ}
    (g : Complex.NormalizedWeightedBergmanSpace p α) (f : Complex.DiskWeightedBergmanSpace p α)
    [Fact (1 ≤ p)] [Fact (-1 < α)] (heq : ∀ z ∈ ball (0 : ℂ) 1, g z = f z) :
    ‖g‖ = (α + 1) ^ (1 / p) * ‖f‖ := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hα : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := by linarith
  have hae_w :
      (fun z ↦ ‖g z‖ ^ p) =ᵐ[Complex.weightedDiskAreaMeasure α] fun z ↦ ‖f z‖ ^ p := by
    filter_upwards [Complex.ae_mem_ball_weightedDiskAreaMeasure α] with z hz
    rw [heq z hz]
  have hpow : ‖g‖ ^ p = ((α + 1) ^ (1 / p) * ‖f‖) ^ p := by
    rw [norm_normalizedBergman_rpow_eq_integral hp g,
      integral_normalizedWeightedDiskAreaMeasure_eq hα, smul_eq_mul, integral_congr_ae hae_w,
      ← f.norm_rpow_eq_integral, Real.mul_rpow (Real.rpow_nonneg hα1.le _) (norm_nonneg f),
      ← Real.rpow_mul hα1.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  exact Real.rpow_left_injOn hp.ne' g.norm_nonneg
    (mul_nonneg (Real.rpow_nonneg hα1.le _) (norm_nonneg f)) hpow

end NormalizedBergmanAPI

/-! ### 4. Euler Beta Function `Real.eulerBeta` Identities -/

section EulerBeta

/-- Integral representation of `Real.eulerBeta` on `Set.Ioo (0 : ℝ) 1` for `0 < x` and `0 < y`. -/
theorem eulerBeta_eq_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.eulerBeta x y = ∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
  let u : ℂ := (x : ℂ)
  let v : ℂ := (y : ℂ)
  have hu : 0 < u.re := by simpa [u] using hx
  have hv : 0 < v.re := by simpa [v] using hy
  have hbeta_re :
      (Complex.betaIntegral u v).re =
        ∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
    rw [Complex.betaIntegral, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm (Complex.betaIntegral_convergent hu hv),
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, ht1⟩ ↦ ?_
    have hu1 : u - 1 = ((x - 1 : ℝ) : ℂ) := by simp [u]
    have hv1 : v - 1 = ((y - 1 : ℝ) : ℂ) := by simp [v]
    rw [hu1, hv1, ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (sub_pos.mpr ht1).le, ← Complex.ofReal_mul, Complex.reCLM_apply,
      Complex.ofReal_re]
  rw [← hbeta_re]
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  have huv_pos : 0 < x + y := add_pos hx hy
  have huv_eq : u + v = ((x + y : ℝ) : ℂ) := by simp [u, v]
  have hGc_uv : Complex.Gamma (u + v) ≠ 0 := by
    rw [huv_eq, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos huv_pos).ne'
  have hbeta_eq : Complex.betaIntegral u v =
      Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v) := by
    field_simp [hGc_uv]; rw [mul_comm (Complex.betaIntegral u v)]; exact hgamma.symm
  rw [hbeta_eq, huv_eq, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Real.eulerBeta_def]
  norm_cast

/-- Exact value `Real.eulerBeta (1 / 2) 1 = 2`. -/
theorem eulerBeta_half_one : Real.eulerBeta (1 / 2) 1 = 2 := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  rw [Real.eulerBeta_def, Real.Gamma_one, Real.Gamma_add_one hh.ne', mul_one]
  have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hh).ne'
  field_simp [hG]

private lemma integrableOn_eulerBeta_integrand {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)) (Ioo (0 : ℝ) 1) volume := by
  have hu : 0 < (x : ℂ).re := by simpa using hx
  have hv : 0 < (y : ℂ).re := by simpa using hy
  have hint := IntegrableOn.mono_set
    (Complex.reCLM.integrable_comp (Complex.betaIntegral_convergent hu hv).1) Ioo_subset_Ioc_self
  refine hint.congr_fun (fun t ⟨ht0, ht1⟩ ↦ ?_) measurableSet_Ioo
  have hu1 : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by simp
  have hv1 : (y : ℂ) - 1 = ((y - 1 : ℝ) : ℂ) := by simp
  dsimp only [Function.comp_apply]
  rw [hu1, hv1, ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow (sub_pos.mpr ht1).le, ← Complex.ofReal_mul, Complex.reCLM_apply,
    Complex.ofReal_re]

/-- Strict monotonicity of $\alpha \mapsto 2 / B(\tfrac{1}{2}, \alpha + 1)$ on $(-1, \infty)$. -/
theorem two_div_eulerBeta_half_add_one_strictMono :
    StrictMonoOn (fun α ↦ 2 / Real.eulerBeta (1 / 2) (α + 1)) (Ioi (-1 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hy₁ : 0 < α₁ + 1 := by linarith [mem_Ioi.mp hα₁]
  have hy₂ : 0 < α₂ + 1 := by linarith [mem_Ioi.mp hα₂]
  have hf₁ := integrableOn_eulerBeta_integrand hh hy₁
  have hf₂ := integrableOn_eulerBeta_integrand hh hy₂
  have hdiff_pos : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (α₁ + 1 - 1) -
        t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (α₂ + 1 - 1) := by
    intro t ⟨ht0, ht1⟩
    refine sub_pos.mpr (mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos ht0 _))
    exact Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr ht1) (sub_lt_self 1 ht0) (by linarith)
  have hint_pos :
      0 < ∫ t in Ioo (0 : ℝ) 1,
        (t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (α₁ + 1 - 1) -
          t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (α₂ + 1 - 1)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hdiff_pos t ht).le) (hf₁.sub hf₂)]
    have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun t ↦
          t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (α₁ + 1 - 1) -
            t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (α₂ + 1 - 1)) ∩ Ioo 0 1 :=
      fun t ht ↦ ⟨(hdiff_pos t ht).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [integral_sub hf₁ hf₂, ← eulerBeta_eq_integral hh hy₁, ← eulerBeta_eq_integral hh hy₂,
    sub_pos] at hint_pos
  exact div_lt_div_of_pos_left two_pos (Real.eulerBeta_pos hh hy₂) hint_pos

/-- For every `0 ≤ α`, `1 ≤ 2 / Real.eulerBeta (1 / 2) (α + 1)`. -/
theorem one_le_two_div_eulerBeta_half_add_one {α : ℝ} (hα : 0 ≤ α) :
    1 ≤ 2 / Real.eulerBeta (1 / 2) (α + 1) := by
  have h0 : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  have hα_mem : α ∈ Ioi (-1 : ℝ) := by rw [mem_Ioi]; linarith
  have hval0 : 2 / Real.eulerBeta (1 / 2) (0 + 1) = 1 := by
    rw [zero_add, eulerBeta_half_one]; norm_num
  rcases hα.eq_or_lt with rfl | hpos
  · exact hval0.ge
  · calc (1 : ℝ) = 2 / Real.eulerBeta (1 / 2) (0 + 1) := hval0.symm
      _ ≤ 2 / Real.eulerBeta (1 / 2) (α + 1) :=
          (two_div_eulerBeta_half_add_one_strictMono h0 hα_mem hpos).le

end EulerBeta

/-! ### 5. Derivative Specialization for `Complex.diskMoebius` -/

section DiskMoebiusDeriv

/-- Complex derivative of `Complex.diskMoebius a` on `Metric.ball (0 : ℂ) 1`:
`deriv (Complex.diskMoebius a) z = -((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) ^ 2`. -/
theorem deriv_diskMoebius {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (Complex.diskMoebius a) z = -((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) ^ 2 :=
  (Complex.hasDerivAt_diskMoebius (Complex.one_sub_star_mul_ne_zero_of_mem_ball ha hz)).deriv

end DiskMoebiusDeriv

/-! ### 6. Reproducing Kernels $k_\zeta$ and Sharp Pointwise Estimates -/

section PointwiseEstimates

/-- The extremal reproducing kernel $k_\zeta(z) = (1 - \bar\zeta z)^{-2(\alpha + 2)/p}$ on
`Metric.ball (0 : ℂ) 1` inside `Complex.NormalizedWeightedBergmanSpace p α` for `0 < p`,
`-1 < α`, and `ζ ∈ Metric.ball (0 : ℂ) 1`. -/
def bergmanPointwiseKernel {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    Complex.NormalizedWeightedBergmanSpace p α :=
  (((1 - ‖ζ‖ ^ 2 : ℝ) ^ (-((α + 2) / p)) : ℝ) : ℂ) •
    Complex.NormalizedWeightedBergmanSpace.kernelMoebiusPow hp hα 0 hζ

/-- Evaluation of `bergmanPointwiseKernel` on `Metric.ball (0 : ℂ) 1`:
`bergmanPointwiseKernel hp hα hζ z = (1 - star ζ * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ)`. -/
@[simp]
theorem bergmanPointwiseKernel_apply_of_mem {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanPointwiseKernel hp hα hζ z =
      (1 - star ζ * z) ^ ((-(2 * (α + 2) / p) : ℝ) : ℂ) := by
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  rw [bergmanPointwiseKernel, Complex.NormalizedWeightedBergmanSpace.smul_apply,
    Complex.NormalizedWeightedBergmanSpace.kernelMoebiusPow_apply_of_mem hp hα 0 hζ hz,
    Complex.diskKernelMoebiusPow_def, pow_zero, mul_one,
    Complex.diskKernelPower_eq_ofReal_mul_cpow ((α + 2) / p) hζ hz, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add h1ζ, neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]
  congr 2; ring

private lemma ofReal_div_cpow {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) (s : ℂ) :
    ((a : ℂ) / w) ^ s = (a : ℂ) ^ s / w ^ s := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : w.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl hw.le)).ne
  rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne (inv_ne_zero hw_ne)),
    Complex.log_ofReal_mul ha (inv_ne_zero hw_ne), add_mul, Complex.exp_add,
    Complex.ofReal_log ha.le, ← Complex.cpow_def_of_ne_zero ha_ne,
    ← Complex.cpow_def_of_ne_zero (inv_ne_zero hw_ne), Complex.inv_cpow w s harg, div_eq_mul_inv]

private lemma one_sub_norm_sq_rpow_diskMoebius (α : ℝ) {ζ w : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖Complex.diskMoebius ζ w‖ ^ 2) ^ α =
      (1 - ‖ζ‖ ^ 2) ^ α * (1 - ‖w‖ ^ 2) ^ α * ‖1 - star ζ * w‖ ^ (-(2 * α)) := by
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
  have hden := Complex.one_sub_star_mul_ne_zero_of_mem_ball hζ hw
  have hden_pos : 0 < ‖1 - star ζ * w‖ := norm_pos_iff.mpr hden
  have hden_sq_pos : 0 < ‖1 - star ζ * w‖ ^ 2 := sq_pos_of_pos hden_pos
  rw [Complex.one_sub_norm_diskMoebius_sq hden,
    Real.div_rpow (mul_nonneg h1ζ.le h1w.le) hden_sq_pos.le,
    Real.mul_rpow h1ζ.le h1w.le, div_eq_mul_inv, ← Real.rpow_neg hden_sq_pos.le,
    ← Real.rpow_natCast ‖1 - star ζ * w‖ 2, ← Real.rpow_mul hden_pos.le]
  congr 1; congr 1; ring

private lemma norm_deriv_sq_diskMoebius {ζ w : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖deriv (Complex.diskMoebius ζ) w‖ ^ 2 =
      (1 - ‖ζ‖ ^ 2) ^ (2 : ℝ) * ‖1 - star ζ * w‖ ^ (-(4 : ℝ)) := by
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hden_pos : 0 < ‖1 - star ζ * w‖ :=
    norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero_of_mem_ball hζ hw)
  have hden_sq_pos : 0 < ‖1 - star ζ * w‖ ^ 2 := sq_pos_of_pos hden_pos
  rw [deriv_diskMoebius hζ hw, norm_div, norm_neg, Complex.norm_of_nonneg h1ζ.le, norm_pow,
    div_pow, div_eq_mul_inv, ← Real.rpow_natCast (1 - ‖ζ‖ ^ 2) 2,
    ← Real.rpow_natCast (‖1 - star ζ * w‖ ^ 2) 2, ← Real.rpow_neg hden_sq_pos.le,
    ← Real.rpow_natCast ‖1 - star ζ * w‖ 2, ← Real.rpow_mul hden_pos.le]
  norm_cast

private lemma kernel_pullback_integrand_eq {p α : ℝ} (hp : 0 < p) (hα : -1 < α) {ζ w : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖bergmanPointwiseKernel hp hα hζ (Complex.diskMoebius ζ w)‖ ^ p *
        (1 - ‖Complex.diskMoebius ζ w‖ ^ 2) ^ α * ‖deriv (Complex.diskMoebius ζ) w‖ ^ 2 =
      (1 - ‖ζ‖ ^ 2) ^ (-(α + 2)) * (1 - ‖w‖ ^ 2) ^ α := by
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hden := Complex.one_sub_star_mul_ne_zero_of_mem_ball hζ hw
  have hden_pos : 0 < ‖1 - star ζ * w‖ := norm_pos_iff.mpr hden
  have hφw : Complex.diskMoebius ζ w ∈ ball (0 : ℂ) 1 := Complex.mapsTo_ball_diskMoebius hζ hw
  have h1_phi_ne : 1 - star ζ * Complex.diskMoebius ζ w ≠ 0 :=
    Complex.one_sub_star_mul_ne_zero_of_mem_ball hζ hφw
  have hnorm_1_phi : ‖1 - star ζ * Complex.diskMoebius ζ w‖ =
      (1 - ‖ζ‖ ^ 2) / ‖1 - star ζ * w‖ := by
    rw [Complex.one_sub_star_mul_diskMoebius hden, norm_div, Complex.norm_of_nonneg h1ζ.le]
  have hk_rpow : ‖bergmanPointwiseKernel hp hα hζ (Complex.diskMoebius ζ w)‖ ^ p =
      (1 - ‖ζ‖ ^ 2) ^ (-(2 * (α + 2))) * ‖1 - star ζ * w‖ ^ (2 * (α + 2)) := by
    rw [bergmanPointwiseKernel_apply_of_mem hp hα hζ hφw, Complex.norm_cpow_of_ne_zero h1_phi_ne]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    rw [hnorm_1_phi, ← Real.rpow_mul (div_nonneg h1ζ.le hden_pos.le), neg_mul,
      div_mul_cancel₀ (2 * (α + 2)) hp.ne', Real.div_rpow h1ζ.le hden_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hden_pos.le, neg_neg]
  rw [hk_rpow, one_sub_norm_sq_rpow_diskMoebius α hζ hw, norm_deriv_sq_diskMoebius hζ hw]
  have hζ_comb : (1 - ‖ζ‖ ^ 2) ^ (-(2 * (α + 2))) * (1 - ‖ζ‖ ^ 2) ^ α *
      (1 - ‖ζ‖ ^ 2) ^ (2 : ℝ) = (1 - ‖ζ‖ ^ 2) ^ (-(α + 2)) := by
    rw [← Real.rpow_add h1ζ, ← Real.rpow_add h1ζ]; congr 1; ring
  have hden_comb : ‖1 - star ζ * w‖ ^ (2 * (α + 2)) * ‖1 - star ζ * w‖ ^ (-(2 * α)) *
      ‖1 - star ζ * w‖ ^ (-(4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hden_pos, ← Real.rpow_add hden_pos,
      show 2 * (α + 2) + -(2 * α) + -(4 : ℝ) = 0 by ring, Real.rpow_zero]
  calc (1 - ‖ζ‖ ^ 2) ^ (-(2 * (α + 2))) * ‖1 - star ζ * w‖ ^ (2 * (α + 2)) *
        ((1 - ‖ζ‖ ^ 2) ^ α * (1 - ‖w‖ ^ 2) ^ α * ‖1 - star ζ * w‖ ^ (-(2 * α))) *
        ((1 - ‖ζ‖ ^ 2) ^ (2 : ℝ) * ‖1 - star ζ * w‖ ^ (-(4 : ℝ)))
      = ((1 - ‖ζ‖ ^ 2) ^ (-(2 * (α + 2))) * (1 - ‖ζ‖ ^ 2) ^ α * (1 - ‖ζ‖ ^ 2) ^ (2 : ℝ)) *
          (‖1 - star ζ * w‖ ^ (2 * (α + 2)) * ‖1 - star ζ * w‖ ^ (-(2 * α)) *
            ‖1 - star ζ * w‖ ^ (-(4 : ℝ))) * (1 - ‖w‖ ^ 2) ^ α := by ring
    _ = (1 - ‖ζ‖ ^ 2) ^ (-(α + 2)) * 1 * (1 - ‖w‖ ^ 2) ^ α := by rw [hζ_comb, hden_comb]
    _ = (1 - ‖ζ‖ ^ 2) ^ (-(α + 2)) * (1 - ‖w‖ ^ 2) ^ α := by ring

private lemma kernel_integral {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ∫ z, ‖bergmanPointwiseKernel hp hα hζ z‖ ^ p
        ∂Complex.normalizedWeightedDiskAreaMeasure α =
      (1 - ‖ζ‖ ^ 2) ^ (-(α + 2)) := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hα1 : 0 < α + 1 := by linarith
  let φ := Complex.diskMoebius ζ
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := Complex.differentiableOn_diskMoebius hζ
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := Complex.bijOn_ball_diskMoebius hζ
  let H : ℂ → ℝ := fun u ↦ ‖bergmanPointwiseKernel hp hα hζ u‖ ^ p * (1 - ‖u‖ ^ 2) ^ α
  have hH_eq : ∫ u, H u ∂Complex.diskAreaMeasure = (1 - ‖ζ‖ ^ 2) ^ (-(α + 2)) * (α + 1)⁻¹ := by
    rw [Complex.integral_diskAreaMeasure_eq, smul_eq_mul, ← hφ_bij.image_eq,
      TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
        (fun w hw ↦ hφ_diff.differentiableAt (isOpen_ball.mem_nhds hw))
        isOpen_ball.measurableSet hφ_bij.injOn H]
    calc Real.pi⁻¹ * ∫ w in ball (0 : ℂ) 1, ‖deriv φ w‖ ^ 2 • H (φ w)
        = ∫ w, H (φ w) * ‖deriv φ w‖ ^ 2 ∂Complex.diskAreaMeasure := by
          rw [Complex.integral_diskAreaMeasure_eq, smul_eq_mul]
          congr 1
          exact setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ by
            rw [smul_eq_mul, mul_comm]
      _ = ∫ w, (1 - ‖ζ‖ ^ 2) ^ (-(α + 2)) * (1 - ‖w‖ ^ 2) ^ α ∂Complex.diskAreaMeasure :=
          integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦
            kernel_pullback_integrand_eq hp hα hζ hw)
      _ = (1 - ‖ζ‖ ^ 2) ^ (-(α + 2)) * (α + 1)⁻¹ := by
          rw [integral_const_mul, Complex.integral_one_sub_norm_sq_rpow_diskAreaMeasure α]
  rw [integral_normalizedWeightedDiskAreaMeasure_eq hα, smul_eq_mul,
    Complex.integral_weightedDiskAreaMeasure_eq]
  have hw_eq : ∫ z, ((1 - ‖z‖ ^ 2) ^ α) • ‖bergmanPointwiseKernel hp hα hζ z‖ ^ p
      ∂Complex.diskAreaMeasure = ∫ u, H u ∂Complex.diskAreaMeasure :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by simp [H, smul_eq_mul, mul_comm])
  rw [hw_eq, hH_eq]
  field_simp [hα1.ne']

/-- Exact weighted Bergman norm of `bergmanPointwiseKernel hp hα hζ`:
`‖bergmanPointwiseKernel hp hα hζ‖ = (1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p))`. -/
theorem norm_bergmanPointwiseKernel {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖bergmanPointwiseKernel hp hα hζ‖ = (1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) := by
  have h1ζ : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hpow : ‖bergmanPointwiseKernel hp hα hζ‖ ^ p =
      ((1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p))) ^ p := by
    rw [norm_normalizedBergman_rpow_eq_integral hp, kernel_integral hp hα hζ,
      ← Real.rpow_mul h1ζ, neg_mul, div_mul_cancel₀ (α + 2) hp.ne']
  exact Real.rpow_left_injOn hp.ne'
    (Complex.NormalizedWeightedBergmanSpace.norm_nonneg _)
    (Real.rpow_nonneg h1ζ _) hpow

private lemma radial_weight_const_integral {α : ℝ} (hα : -1 < α) (c : ℝ) :
    (α + 1) * ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * c = c := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hconst_int : Integrable (fun _ : ℂ ↦ c) (Complex.normalizedWeightedDiskAreaMeasure α) :=
    integrable_const _
  have h1 := integral_normalizedWeightedDiskAreaMeasure_eq hα (fun _ : ℂ ↦ c)
  rw [integral_const, normalizedWeightedDiskAreaMeasure_real_univ, one_smul,
    Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real
      ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp hconst_int), smul_eq_mul] at h1
  refine Eq.trans ?_ h1.symm
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [Real.circleAverage_const]

private lemma norm_apply_zero_le_normalizedBergman {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.NormalizedWeightedBergmanSpace p α) : ‖f 0‖ ≤ ‖f‖ := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hα1 : 0 < α + 1 := by linarith
  have hrad0 : Complex.DiskHardySpace.radialMean p f 0 = ‖f 0‖ ^ p := by
    simp [Complex.DiskHardySpace.radialMean_def]
  have hmono : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖f 0‖ ^ p ≤ Complex.diskIntegralMeanLp p r f ^ p := fun r hr ↦ by
    rw [diskIntegralMeanLp_rpow_eq hp.ne', ← hrad0]
    exact Complex.DiskHardySpace.radialMean_mono hp f.differentiableOn le_rfl hr.1.le hr.2
  have hconst_int : Integrable (fun _ : ℂ ↦ ‖f 0‖ ^ p)
      (Complex.normalizedWeightedDiskAreaMeasure α) := integrable_const _
  have hint_const_Ioo : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * ‖f 0‖ ^ p)
      (Ioo (0 : ℝ) 1) volume := by
    refine (Complex.integrableOn_radial_circleAverage_weighted
      ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp hconst_int)).congr_fun
      (fun _ _ ↦ ?_) measurableSet_Ioo
    dsimp only; rw [Real.circleAverage_const]
  have hint_f_Ioo : IntegrableOn
      (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ p)
      (Ioo (0 : ℝ) 1) volume := by
    refine (Complex.integrableOn_radial_circleAverage_weighted
      ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
        (integrable_norm_rpow_of_normalizedBergman hp f))).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only; rw [circleAverage_norm_rpow_eq_radialMean, diskIntegralMeanLp_rpow_eq hp.ne']
  have hpow : ‖f 0‖ ^ p ≤ ‖f‖ ^ p := by
    rw [← radial_weight_const_integral hα (‖f 0‖ ^ p),
      norm_normalizedBergman_rpow_eq_radial_integral hp hα f]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hint_const_Ioo hint_f_Ioo measurableSet_Ioo fun r hr ↦ ?_) hα1.le
    exact mul_le_mul_of_nonneg_left (hmono r hr)
      (mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α))
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) f.norm_nonneg hp).mp hpow

private lemma exists_circleMap_zero_eq (z : ℂ) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi), circleMap 0 ‖z‖ θ = z := by
  set θ₀ : ℝ := Complex.arg z
  have hlo : -Real.pi < θ₀ := Complex.neg_pi_lt_arg z
  have hhi : θ₀ ≤ Real.pi := Complex.arg_le_pi z
  by_cases h0 : 0 ≤ θ₀
  · refine ⟨θ₀, ⟨h0, hhi.trans (by linarith [Real.pi_pos])⟩, ?_⟩
    rw [circleMap_zero]
    exact Complex.norm_mul_exp_arg_mul_I z
  · push Not at h0
    refine ⟨θ₀ + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    rw [circleMap_zero, Complex.ofReal_add, add_mul, Complex.exp_add,
      show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
    exact Complex.norm_mul_exp_arg_mul_I z

private lemma eq_const_of_circleAverage_norm_sq_eq {H : ℂ → ℂ} {r₀ : ℝ}
    (hH : DifferentiableOn ℂ H (ball (0 : ℂ) r₀))
    (havg : ∀ ρ ∈ Ioo (0 : ℝ) r₀, Real.circleAverage (fun z ↦ ‖H z‖ ^ 2) 0 ρ = ‖H 0‖ ^ 2) :
    ∀ z ∈ ball (0 : ℂ) r₀, H z = H 0 := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rfl
  set ρ : ℝ := ‖z‖
  have hρ0 : 0 < ρ := norm_pos_iff.mpr hz0
  have hρ1 : ρ < r₀ := mem_ball_zero_iff.mp hz
  have hd_cl : DiffContOnCl ℂ H (ball (0 : ℂ) |ρ|) := by
    rw [abs_of_pos hρ0]
    exact ⟨hH.mono (ball_subset_ball hρ1.le),
      hH.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
  have hmvp : Real.circleAverage H 0 ρ = H 0 := hd_cl.circleAverage
  have hsph_sub : sphere (0 : ℂ) |ρ| ⊆ ball (0 : ℂ) r₀ := by
    rw [abs_of_pos hρ0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)
  have hcont_H : Continuous (fun θ : ℝ ↦ H (circleMap 0 ρ θ)) :=
    (hH.continuousOn.mono hsph_sub).comp_continuous (continuous_circleMap 0 ρ)
      fun θ ↦ circleMap_mem_sphere' 0 ρ θ
  have hint_sq :
      IntervalIntegrable (fun θ : ℝ ↦ ‖H (circleMap 0 ρ θ)‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hcont_H.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hint_re : IntervalIntegrable
      (fun θ : ℝ ↦ 2 * (H (circleMap 0 ρ θ) * star (H 0)).re) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_re.comp
      (hcont_H.mul continuous_const))).intervalIntegrable 0 (2 * Real.pi)
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ ‖H 0‖ ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hdiff_sq : ∀ θ : ℝ, ‖H (circleMap 0 ρ θ) - H 0‖ ^ 2 =
      ‖H (circleMap 0 ρ θ)‖ ^ 2 - 2 * (H (circleMap 0 ρ θ) * star (H 0)).re + ‖H 0‖ ^ 2 := by
    intro θ
    have h := Complex.normSq_sub (H (circleMap 0 ρ θ)) (H 0)
    simp only [Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at h ⊢
    linarith
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 ρ θ) - H 0‖ ^ 2 = 0 := by
    simp_rw [hdiff_sq]
    rw [intervalIntegral.integral_add (hint_sq.sub hint_re) hint_c,
      intervalIntegral.integral_sub hint_sq hint_re, intervalIntegral.integral_const_mul]
    have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (H (circleMap 0 ρ θ) * star (H 0)).re =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), H (circleMap 0 ρ θ)) * star (H 0)).re := by
      have h1 := Complex.reCLM.intervalIntegral_comp_comm
        ((hcont_H.mul (continuous_const (y := star (H 0)))).intervalIntegrable
          0 (2 * Real.pi) (μ := volume))
      change ∫ θ in (0 : ℝ)..(2 * Real.pi), (H (circleMap 0 ρ θ) * star (H 0)).re =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), H (circleMap 0 ρ θ) * star (H 0)).re at h1
      rw [h1, intervalIntegral.integral_mul_const]
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖H (circleMap 0 ρ θ)‖ ^ 2 =
        (2 * Real.pi) * ‖H 0‖ ^ 2 := by
      have h := havg ρ ⟨hρ0, hρ1⟩
      rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at h
      exact h
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), H (circleMap 0 ρ θ) = (2 * Real.pi) • H 0 := by
      have h := hmvp
      rw [Real.circleAverage_def, inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at h
      exact h
    rw [h1, hre_int, h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Complex.real_smul, Complex.star_def,
      show (↑(2 * Real.pi) : ℂ) * H 0 * (starRingEnd ℂ) (H 0) =
        ↑(2 * Real.pi) * (H 0 * (starRingEnd ℂ) (H 0)) by ring,
      Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hcont_diff : ContinuousOn (fun θ : ℝ ↦ ‖H (circleMap 0 ρ θ) - H 0‖ ^ 2)
      (Icc 0 (2 * Real.pi)) :=
    ((hcont_H.sub continuous_const).norm.pow 2).continuousOn
  have hae_Ioo : (fun θ : ℝ ↦ ‖H (circleMap 0 ρ θ) - H 0‖ ^ 2) =ᵐ[volume.restrict
      (Ioo 0 (2 * Real.pi))] 0 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)] at hint0
    exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hcont_diff.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)).mp hint0
  have hIoo_zero : EqOn (fun θ : ℝ ↦ ‖H (circleMap 0 ρ θ) - H 0‖ ^ 2) 0 (Ioo 0 (2 * Real.pi)) :=
    Measure.eqOn_open_of_ae_eq hae_Ioo isOpen_Ioo (hcont_diff.mono Ioo_subset_Icc_self)
      continuousOn_const
  have hIcc_zero : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖H (circleMap 0 ρ θ) - H 0‖ ^ 2 = 0 := by
    have hcl : IsClosed {θ : ℝ | ‖H (circleMap 0 ρ θ) - H 0‖ ^ 2 = 0} :=
      isClosed_eq ((hcont_H.sub continuous_const).norm.pow 2) continuous_const
    intro θ hθ
    rw [← closure_Ioo Real.two_pi_pos.ne] at hθ
    exact hcl.closure_subset_iff.mpr hIoo_zero hθ
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_circleMap_zero_eq z
  have h0_sq := hIcc_zero θ hθ_mem
  rw [hθ_eq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0_sq
  exact h0_sq

private lemma norm_apply_zero_eq_iff {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.NormalizedWeightedBergmanSpace p α) :
    ‖f 0‖ = ‖f‖ ↔ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hf0 : f 0 = 0
    · rw [hf0, norm_zero] at heq
      have hfz : f = 0 := (Complex.NormalizedWeightedBergmanSpace.norm_eq_zero hp hα).mp heq.symm
      exact ⟨0, fun z _ ↦ by simp [hfz]⟩
    · refine ⟨f 0, ?_⟩
      have hα1 : 0 < α + 1 := by linarith
      have hrad0 : Complex.DiskHardySpace.radialMean p f 0 = ‖f 0‖ ^ p := by
        simp [Complex.DiskHardySpace.radialMean_def]
      have hmono : ∀ r ∈ Ioo (0 : ℝ) 1,
          ‖f 0‖ ^ p ≤ Complex.diskIntegralMeanLp p r f ^ p := fun r hr ↦ by
        rw [diskIntegralMeanLp_rpow_eq hp.ne', ← hrad0]
        exact Complex.DiskHardySpace.radialMean_mono hp f.differentiableOn le_rfl hr.1.le hr.2
      have hconst_int : Integrable (fun _ : ℂ ↦ ‖f 0‖ ^ p)
          (Complex.normalizedWeightedDiskAreaMeasure α) := integrable_const _
      have hint_const_Ioo : IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * ‖f 0‖ ^ p)
          (Ioo (0 : ℝ) 1) volume := by
        refine (Complex.integrableOn_radial_circleAverage_weighted
          ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp hconst_int)).congr_fun
          (fun _ _ ↦ ?_) measurableSet_Ioo
        dsimp only; rw [Real.circleAverage_const]
      have hint_f_Ioo : IntegrableOn
          (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ p)
          (Ioo (0 : ℝ) 1) volume := by
        refine (Complex.integrableOn_radial_circleAverage_weighted
          ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
            (integrable_norm_rpow_of_normalizedBergman hp f))).congr_fun
          (fun r _ ↦ ?_) measurableSet_Ioo
        dsimp only; rw [circleAverage_norm_rpow_eq_radialMean, diskIntegralMeanLp_rpow_eq hp.ne']
      have hint_eq : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * ‖f 0‖ ^ p =
          ∫ r in Ioo (0 : ℝ) 1,
            2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ p := by
        have h2 :
            (α + 1) * ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * ‖f 0‖ ^ p =
              (α + 1) * ∫ r in Ioo (0 : ℝ) 1,
                2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ p := by
          calc (α + 1) * ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α * ‖f 0‖ ^ p
              = ‖f 0‖ ^ p := radial_weight_const_integral hα (‖f 0‖ ^ p)
            _ = ‖f‖ ^ p := by rw [heq]
            _ = (α + 1) * ∫ r in Ioo (0 : ℝ) 1,
                  2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ p :=
                norm_normalizedBergman_rpow_eq_radial_integral hp hα f
        exact mul_left_cancel₀ hα1.ne' h2
      have hae_r : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1),
          2 * r * (1 - r ^ 2) ^ α * ‖f 0‖ ^ p =
            2 * r * (1 - r ^ 2) ^ α * Complex.diskIntegralMeanLp p r f ^ p :=
        (integral_eq_iff_of_ae_le hint_const_Ioo hint_f_Ioo
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
            mul_le_mul_of_nonneg_left (hmono r hr)
              (mul_nonneg (by linarith [hr.1])
                (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α)))).mp hint_eq
      have hrad_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r = ‖f 0‖ ^ p := by
        intro r hr
        have hne_zero : volume.restrict (Ioo r 1) ≠ 0 := fun h0 ↦ by
          have h1 := DFunLike.congr_fun h0 univ
          rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h1
          exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr.2)).ne' h1
        have hne_bot : (ae (volume.restrict (Ioo r 1))).NeBot := ae_neBot.mpr hne_zero
        have hae_sub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hr.1.le) hae_r
        obtain ⟨r', heq', hr'⟩ := (hae_sub.and (ae_restrict_mem measurableSet_Ioo)).exists
        have hr'_mem : r' ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hr'.1, hr'.2⟩
        have hw_pos : 0 < 2 * r' * (1 - r' ^ 2) ^ α :=
          mul_pos (by linarith [hr'_mem.1])
            (Real.rpow_pos_of_pos (by nlinarith [hr'_mem.1, hr'_mem.2]) α)
        have hm_eq : Complex.diskIntegralMeanLp p r' f ^ p = ‖f 0‖ ^ p :=
          (mul_left_cancel₀ hw_pos.ne' heq').symm
        rw [diskIntegralMeanLp_rpow_eq hp.ne'] at hm_eq
        rw [circleAverage_norm_rpow_eq_radialMean]
        refine le_antisymm ?_ ?_
        · exact (Complex.DiskHardySpace.radialMean_mono hp f.differentiableOn
            hr.1.le hr'.1.le hr'.2).trans_eq hm_eq
        · rw [← hrad0]
          exact Complex.DiskHardySpace.radialMean_mono hp f.differentiableOn le_rfl hr.1.le hr.2
      have hcont0 : ContinuousAt (fun z ↦ f z / f 0) 0 :=
        (f.differentiableOn.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).div_const (f 0)
      have hnhds : ∀ᶠ z in 𝓝 (0 : ℂ), f z / f 0 ∈ Complex.slitPlane :=
        hcont0.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by simp [hf0]))
      obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
      set r₀ : ℝ := min δ (1 / 2)
      have hr₀_pos : 0 < r₀ := lt_min hδ0 (by norm_num)
      have hr₀_lt1 : r₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hslit : ∀ z ∈ ball (0 : ℂ) r₀, f z / f 0 ∈ Complex.slitPlane := fun z hz ↦
        hδ (Metric.mem_ball.mp (ball_subset_ball (min_le_left _ _) hz))
      let H : ℂ → ℂ := fun z ↦ (f z / f 0) ^ (((p / 2 : ℝ) : ℂ))
      have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) r₀) := fun z hz ↦
        (((f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds
          (ball_subset_ball hr₀_lt1.le hz))).div_const (f 0)).cpow_const
          (hslit z hz)).differentiableWithinAt
      have hH_norm_sq : ∀ z ∈ ball (0 : ℂ) r₀, ‖H z‖ ^ 2 = ‖f z‖ ^ p / ‖f 0‖ ^ p := fun z hz ↦ by
        have hne_z : f z / f 0 ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
        dsimp only [H]
        rw [Complex.norm_cpow_of_ne_zero hne_z]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
        rw [← Real.rpow_natCast (‖f z / f 0‖ ^ (p / 2)) 2, ← Real.rpow_mul (norm_nonneg _),
          show p / 2 * (2 : ℕ) = p by push_cast; ring, norm_div,
          Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
      have hH0_sq : ‖H 0‖ ^ 2 = 1 := by
        rw [hH_norm_sq 0 (mem_ball_self hr₀_pos),
          div_self (Real.rpow_pos_of_pos (norm_pos_iff.mpr hf0) p).ne']
      have hH_avg : ∀ ρ ∈ Ioo (0 : ℝ) r₀,
          Real.circleAverage (fun z ↦ ‖H z‖ ^ 2) 0 ρ = ‖H 0‖ ^ 2 := fun ρ hρ ↦ by
        have hcongr : Real.circleAverage (fun z ↦ ‖H z‖ ^ 2) 0 ρ =
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p / ‖f 0‖ ^ p) 0 ρ :=
          Real.circleAverage_congr_sphere fun w hw ↦ by
            have hwn : ‖w‖ = ρ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ.1] using hw
            exact hH_norm_sq w (by rw [mem_ball_zero_iff, hwn]; exact hρ.2)
        rw [hcongr, hH0_sq, Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_div,
          ← mul_div_assoc, ← smul_eq_mul]
        change Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ / ‖f 0‖ ^ p = 1
        rw [hrad_eq ρ ⟨hρ.1, hρ.2.trans hr₀_lt1⟩,
          div_self (Real.rpow_pos_of_pos (norm_pos_iff.mpr hf0) p).ne']
      have hH_const := eq_const_of_circleAverage_norm_sq_eq hH_diff hH_avg
      have hnorm_eq_r₀ : ∀ z ∈ ball (0 : ℂ) r₀, ‖f z‖ = ‖f 0‖ := fun z hz ↦ by
        have h1 : ‖f z‖ ^ p / ‖f 0‖ ^ p = 1 := by
          rw [← hH_norm_sq z hz, hH_const z hz, hH0_sq]
        have h2 : ‖f z‖ ^ p = ‖f 0‖ ^ p :=
          (div_eq_one_iff_eq (Real.rpow_pos_of_pos (norm_pos_iff.mpr hf0) p).ne').mp h1
        exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) h2
      have hconst_r₀ : ∀ z ∈ ball (0 : ℂ) r₀, f z = f 0 :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) r₀).isPreconnected
          isOpen_ball (f.differentiableOn.mono (ball_subset_ball hr₀_lt1.le))
          (mem_ball_self hr₀_pos) fun z hz ↦ (hnorm_eq_r₀ z hz).le
      exact (f.differentiableOn.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one)
        (Eventually.frequently (by
          rw [Filter.eventually_iff_exists_mem]
          exact ⟨ball (0 : ℂ) r₀,
            nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)), hconst_r₀⟩))
  · rintro ⟨c, hc⟩
    have hf_eq : f = normalizedBergmanConst (p := p) hα c :=
      Complex.NormalizedWeightedBergmanSpace.ext fun z hz ↦ by
        rw [hc z hz, normalizedBergmanConst_apply_of_mem hα c hz]
    rw [hf_eq, normalizedBergmanConst_apply_of_mem hα c (mem_ball_self zero_lt_one),
      norm_normalizedBergmanConst hp hα c]

private lemma pullback_normalizedBergman_and_norm {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (g : Complex.NormalizedWeightedBergmanSpace p α) :
    ∃ f : Complex.NormalizedWeightedBergmanSpace p α,
      (∀ w ∈ ball (0 : ℂ) 1,
        f w = g (Complex.diskMoebius ζ w) *
          (((1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
            bergmanPointwiseKernel hp hα hζ w) ∧
      ‖f‖ = ‖g‖ := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  let φ := Complex.diskMoebius ζ
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := Complex.differentiableOn_diskMoebius hζ
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := Complex.mapsTo_ball_diskMoebius hζ
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := Complex.bijOn_ball_diskMoebius hζ
  let c : ℝ := (1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos h1ζ _
  let k := bergmanPointwiseKernel hp hα hζ
  let f₀ : ℂ → ℂ := fun w ↦ g (φ w) * (c : ℂ) * k w
  have hf₀_diff : DifferentiableOn ℂ f₀ (ball (0 : ℂ) 1) :=
    ((g.differentiableOn.comp hφ_diff hφ_maps).mul (differentiableOn_const _)).mul
      k.differentiableOn
  let H : ℂ → ℝ := fun u ↦ ‖g u‖ ^ p * (1 - ‖u‖ ^ 2) ^ α
  have hpt : ∀ w ∈ ball (0 : ℂ) 1,
      ‖f₀ w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α = H (φ w) * ‖deriv φ w‖ ^ 2 := fun w hw ↦ by
    have hden_ne : 1 - star ζ * w ≠ 0 := Complex.one_sub_star_mul_ne_zero_of_mem_ball hζ hw
    have hden_pos : 0 < ‖1 - star ζ * w‖ := norm_pos_iff.mpr hden_ne
    have hfw : ‖f₀ w‖ ^ p =
        ‖g (φ w)‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (α + 2) *
          ‖1 - star ζ * w‖ ^ (-(2 * (α + 2))) := by
      dsimp only [f₀, k]
      rw [bergmanPointwiseKernel_apply_of_mem hp hα hζ hw, norm_mul, norm_mul,
        Complex.norm_of_nonneg hc_pos.le, Complex.norm_cpow_of_ne_zero hden_ne]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
      rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) hc_pos.le) (Real.rpow_nonneg hden_pos.le _),
        Real.mul_rpow (norm_nonneg _) hc_pos.le, ← Real.rpow_mul h1ζ.le,
        div_mul_cancel₀ (α + 2) hp.ne', ← Real.rpow_mul hden_pos.le, neg_mul,
        div_mul_cancel₀ (2 * (α + 2)) hp.ne']
    dsimp only [H]
    rw [hfw, one_sub_norm_sq_rpow_diskMoebius α hζ hw, norm_deriv_sq_diskMoebius hζ hw]
    have hζ_comb : (1 - ‖ζ‖ ^ 2) ^ (α + 2) =
        (1 - ‖ζ‖ ^ 2) ^ α * (1 - ‖ζ‖ ^ 2) ^ (2 : ℝ) := Real.rpow_add h1ζ α 2
    have hden_comb : ‖1 - star ζ * w‖ ^ (-(2 * (α + 2))) =
        ‖1 - star ζ * w‖ ^ (-(2 * α)) * ‖1 - star ζ * w‖ ^ (-(4 : ℝ)) := by
      rw [← Real.rpow_add hden_pos]; congr 1; ring
    rw [hζ_comb, hden_comb]; ring
  have hH_int : Integrable H Complex.diskAreaMeasure := by
    have hg_d := Complex.integrable_weightedDiskAreaMeasure_iff.mp
      ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
        (integrable_norm_rpow_of_normalizedBergman hp g))
    exact hg_d.congr (Eventually.of_forall fun u ↦ by simp [H, smul_eq_mul, mul_comm])
  have hpull_int : Integrable (fun w ↦ H (φ w) * ‖deriv φ w‖ ^ 2) Complex.diskAreaMeasure := by
    rw [Complex.integrable_diskAreaMeasure_iff] at hH_int ⊢
    have himg := hH_int.mono_set hφ_maps.image_subset
    rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w hw ↦ hφ_diff.differentiableAt (isOpen_ball.mem_nhds hw))
      isOpen_ball.measurableSet hφ_bij.injOn] at himg
    exact himg.congr_fun (fun w _ ↦ by simp [smul_eq_mul, mul_comm]) isOpen_ball.measurableSet
  have hf₀_int : Integrable (fun w ↦ ‖f₀ w‖ ^ p) (Complex.normalizedWeightedDiskAreaMeasure α) := by
    rw [integrable_normalizedWeightedDiskAreaMeasure_iff hα,
      Complex.integrable_weightedDiskAreaMeasure_iff]
    exact (hpull_int.congr (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦
      (hpt w hw).symm)).congr (Eventually.of_forall fun w ↦ by simp [smul_eq_mul, mul_comm])
  have hl : ∫⁻ w in ball (0 : ℂ) 1, Complex.guardedEnormRpow p (f₀ w)
      ∂Complex.normalizedWeightedDiskAreaMeasure α < ⊤ :=
    lintegral_guardedEnormRpow_lt_top_of_integrable hp hf₀_int
  let f : Complex.NormalizedWeightedBergmanSpace p α :=
    Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn p α f₀ hf₀_diff hl
  have hf_mem : ∀ w ∈ ball (0 : ℂ) 1, f w = f₀ w := fun w hw ↦
    Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α f₀ hf₀_diff hl hw
  have hint_eq : ∫ w, ‖f w‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α =
      ∫ u, ‖g u‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α := by
    calc ∫ w, ‖f w‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α
        = ∫ w, ‖f₀ w‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α :=
          integral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun w hw ↦ by
            dsimp only; rw [hf_mem w hw])
      _ = (α + 1) * ∫ w, ((1 - ‖w‖ ^ 2) ^ α) • ‖f₀ w‖ ^ p ∂Complex.diskAreaMeasure := by
          rw [integral_normalizedWeightedDiskAreaMeasure_eq hα, smul_eq_mul,
            Complex.integral_weightedDiskAreaMeasure_eq]
      _ = (α + 1) * ∫ w, H (φ w) * ‖deriv φ w‖ ^ 2 ∂Complex.diskAreaMeasure := by
          congr 1
          exact integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
            dsimp only; rw [smul_eq_mul, mul_comm, hpt w hw])
      _ = (α + 1) * ∫ u, H u ∂Complex.diskAreaMeasure := by
          congr 1
          rw [Complex.integral_diskAreaMeasure_eq, Complex.integral_diskAreaMeasure_eq,
            smul_eq_mul, smul_eq_mul]
          congr 1
          conv_rhs => rw [← hφ_bij.image_eq]
          rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
            (fun w hw ↦ hφ_diff.differentiableAt (isOpen_ball.mem_nhds hw))
            isOpen_ball.measurableSet hφ_bij.injOn H]
          exact setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ by
            rw [smul_eq_mul, mul_comm]
      _ = (α + 1) * ∫ u, ((1 - ‖u‖ ^ 2) ^ α) • ‖g u‖ ^ p ∂Complex.diskAreaMeasure := by
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [H, smul_eq_mul, mul_comm])
      _ = ∫ u, ‖g u‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α := by
          rw [integral_normalizedWeightedDiskAreaMeasure_eq hα, smul_eq_mul,
            Complex.integral_weightedDiskAreaMeasure_eq]
  have hnorm_pow : ‖f‖ ^ p = ‖g‖ ^ p := by
    rw [norm_normalizedBergman_rpow_eq_integral hp f,
      norm_normalizedBergman_rpow_eq_integral hp g, hint_eq]
  exact ⟨f, hf_mem, Real.rpow_left_injOn hp.ne' f.norm_nonneg g.norm_nonneg hnorm_pow⟩

/-- **Sharp interior point-evaluation bound in $A_\alpha^p(\mathbb{D})$**: for every `0 < p`,
`-1 < α`, `ζ ∈ Metric.ball (0 : ℂ) 1`, and `g : Complex.NormalizedWeightedBergmanSpace p α`,
`‖g ζ‖ ≤ ‖g‖ / (1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p)`. -/
theorem bergman_pointwise_bound {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (g : Complex.NormalizedWeightedBergmanSpace p α) :
    ‖g ζ‖ ≤ ‖g‖ / (1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) := by
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hc_pos : 0 < (1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) := Real.rpow_pos_of_pos h1ζ _
  obtain ⟨f, hf_eq, hfnorm⟩ := pullback_normalizedBergman_and_norm hp hα hζ g
  have h0 := norm_apply_zero_le_normalizedBergman hp hα f
  rw [hfnorm, hf_eq 0 (mem_ball_self zero_lt_one), Complex.diskMoebius_apply_zero,
    bergmanPointwiseKernel_apply_of_mem hp hα hζ (mem_ball_self zero_lt_one)] at h0
  simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one, norm_mul,
    Complex.norm_of_nonneg hc_pos.le] at h0
  exact (le_div_iff₀ hc_pos).mpr h0

/-- **Extremal characterization for point evaluation in $A_\alpha^p(\mathbb{D})$**: for every
`0 < p`, `-1 < α`, `ζ ∈ Metric.ball (0 : ℂ) 1`, and
`g : Complex.NormalizedWeightedBergmanSpace p α`, equality
`‖g ζ‖ = ‖g‖ / (1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p)` holds if and only if
`∃ c : ℂ, g = c • bergmanPointwiseKernel hp hα hζ`. -/
theorem bergman_pointwise_eq_iff {p α : ℝ} (hp : 0 < p) (hα : -1 < α)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (g : Complex.NormalizedWeightedBergmanSpace p α) :
    ‖g ζ‖ = ‖g‖ / (1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) ↔
      ∃ c : ℂ, g = c • bergmanPointwiseKernel hp hα hζ := by
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hc_pos : 0 < (1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) := Real.rpow_pos_of_pos h1ζ _
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨f, hf_eq, hfnorm⟩ := pullback_normalizedBergman_and_norm hp hα hζ g
    have hf0 : ‖f 0‖ = ‖f‖ := by
      rw [hfnorm, hf_eq 0 (mem_ball_self zero_lt_one), Complex.diskMoebius_apply_zero,
        bergmanPointwiseKernel_apply_of_mem hp hα hζ (mem_ball_self zero_lt_one)]
      simp only [mul_zero, sub_zero, Complex.one_cpow, mul_one, norm_mul,
        Complex.norm_of_nonneg hc_pos.le]
      exact (eq_div_iff hc_pos.ne').mp heq
    obtain ⟨c₀, hc₀⟩ := (norm_apply_zero_eq_iff hp hα f).mp hf0
    refine ⟨c₀ * (((1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ),
      Complex.NormalizedWeightedBergmanSpace.ext fun z hz ↦ ?_⟩
    rw [Complex.NormalizedWeightedBergmanSpace.smul_apply]
    have hφz : Complex.diskMoebius ζ z ∈ ball (0 : ℂ) 1 := Complex.mapsTo_ball_diskMoebius hζ hz
    have hrel := hc₀ (Complex.diskMoebius ζ z) hφz
    rw [hf_eq (Complex.diskMoebius ζ z) hφz, Complex.diskMoebius_invol hζ hz] at hrel
    have hden_z : 1 - star ζ * z ≠ 0 := Complex.one_sub_star_mul_ne_zero_of_mem_ball hζ hz
    have hden_φz : 1 - star ζ * Complex.diskMoebius ζ z ≠ 0 :=
      Complex.one_sub_star_mul_ne_zero_of_mem_ball hζ hφz
    have hre_pos : 0 < (1 - star ζ * z).re := by
      have hltζ : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      have hltz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hre : (star ζ * z).re ≤ ‖star ζ * z‖ := Complex.re_le_norm (star ζ * z)
      rw [norm_mul, norm_star] at hre
      rw [Complex.sub_re, Complex.one_re]
      nlinarith [norm_nonneg ζ, norm_nonneg z]
    have hcpow_inv :
        bergmanPointwiseKernel hp hα hζ (Complex.diskMoebius ζ z) *
          (1 - star ζ * Complex.diskMoebius ζ z) ^ (((2 * (α + 2) / p : ℝ) : ℂ)) = 1 := by
      rw [bergmanPointwiseKernel_apply_of_mem hp hα hζ hφz, ← Complex.cpow_add _ _ hden_φz]
      norm_cast
      simp
    have hcpow_id :
        (1 - star ζ * Complex.diskMoebius ζ z) ^ (((2 * (α + 2) / p : ℝ) : ℂ)) =
          (((1 - ‖ζ‖ ^ 2) ^ (2 * (α + 2) / p) : ℝ) : ℂ) *
            bergmanPointwiseKernel hp hα hζ z := by
      rw [Complex.one_sub_star_mul_diskMoebius hden_z,
        ofReal_div_cpow h1ζ hre_pos, ← Complex.ofReal_cpow h1ζ.le,
        bergmanPointwiseKernel_apply_of_mem hp hα hζ hz, div_eq_mul_inv, ← Complex.cpow_neg]
      norm_cast
    have hc_prod :
        (((1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
          (((1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add h1ζ, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    have hc_prod2 :
        (((1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) : ℝ) : ℂ) *
          (((1 - ‖ζ‖ ^ 2) ^ (2 * (α + 2) / p) : ℝ) : ℂ) =
          (((1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add h1ζ]
      congr 2; ring
    calc g z = (g z * (((1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
            bergmanPointwiseKernel hp hα hζ (Complex.diskMoebius ζ z)) *
            (1 - star ζ * Complex.diskMoebius ζ z) ^ (((2 * (α + 2) / p : ℝ) : ℂ)) *
            (((1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) : ℝ) : ℂ) := by
          rw [mul_assoc (g z * _), hcpow_inv, mul_one, mul_assoc, hc_prod, mul_one]
      _ = c₀ * (1 - star ζ * Complex.diskMoebius ζ z) ^ (((2 * (α + 2) / p : ℝ) : ℂ)) *
            (((1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) : ℝ) : ℂ) := by rw [hrel]
      _ = c₀ * ((((1 - ‖ζ‖ ^ 2) ^ (2 * (α + 2) / p) : ℝ) : ℂ) *
            bergmanPointwiseKernel hp hα hζ z) *
            (((1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) : ℝ) : ℂ) := by rw [hcpow_id]
      _ = c₀ * (((1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
            bergmanPointwiseKernel hp hα hζ z := by
          calc c₀ * ((((1 - ‖ζ‖ ^ 2) ^ (2 * (α + 2) / p) : ℝ) : ℂ) *
                  bergmanPointwiseKernel hp hα hζ z) *
                  (((1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) : ℝ) : ℂ)
              = c₀ * ((((1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) : ℝ) : ℂ) *
                  (((1 - ‖ζ‖ ^ 2) ^ (2 * (α + 2) / p) : ℝ) : ℂ)) *
                  bergmanPointwiseKernel hp hα hζ z := by ring
            _ = c₀ * (((1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) : ℝ) : ℂ) *
                  bergmanPointwiseKernel hp hα hζ z := by rw [hc_prod2]
  · rintro ⟨c, rfl⟩
    have hstar : 1 - star ζ * ζ = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub]
    have hkern_norm : ‖bergmanPointwiseKernel hp hα hζ ζ‖ =
        (1 - ‖ζ‖ ^ 2) ^ (-((α + 2) / p)) / (1 - ‖ζ‖ ^ 2) ^ ((α + 2) / p) := by
      rw [bergmanPointwiseKernel_apply_of_mem hp hα hζ hζ, hstar, ← Complex.ofReal_cpow h1ζ.le,
        Complex.norm_of_nonneg (Real.rpow_nonneg h1ζ.le _), ← Real.rpow_sub h1ζ]
      congr 1; ring
    rw [Complex.NormalizedWeightedBergmanSpace.smul_apply,
      Complex.NormalizedWeightedBergmanSpace.norm_smul, norm_bergmanPointwiseKernel hp hα hζ,
      norm_mul, hkern_norm]
    ring

end PointwiseEstimates

end Papers.arxiv_2107_11315
