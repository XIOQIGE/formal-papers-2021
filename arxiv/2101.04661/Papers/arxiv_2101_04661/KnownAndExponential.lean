module

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2101_04661.Method
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Known Unit-Interval Distributions and Exponential Conditional Convolutions (`arXiv:2101.04661v1`)

This module formalizes the classical uniform and beta conditional convolution benchmarks from
Section 1 and Section 3.1 together with the two exponential-based unit-interval families
(Distributions 1 and 2) from Section 3.2 of Aniket Biswas and Subrata Chakraborty,
*A new method for constructing continuous distributions on the unit interval*
(`arXiv:2101.04661v1`).

## Main declarations

* `expSameJointPDF`, `convSumPDF_expSame_one`, `condUnitPDF_expSame_of_mem_Ioo`,
  `condUnitMeasure_expSame`, `condUnitMeasure_expSame_Iic_half`, `condDistrib_expSame_ae_eq`:
  independent identically distributed `Exp(θ)` pair, unit uniform conditional law, half-interval
  arrival probability `1 / 2`, and regular conditional distribution `Uniform(0, z)` given
  `X + Y = z`.
* `gammaSameRateJointPDF`, `hasLaw_add_gammaSameRate`, `convSumPDF_gammaSameRate`,
  `convSumPDF_gammaSameRate_one`, `condUnitPDF_gammaSameRate_of_mem_Ioo`,
  `condUnitPDF_gammaSameRate_eq_gamma_ratio`, `condUnitMeasure_gammaSameRate`,
  `condDistrib_gammaSameRate_ae_eq`: independent common-rate gamma pair recovering `Beta(β₁, β₂)`
  on `(0, 1)` and rescaled beta conditional laws given `X + Y = z`.
* `expIndepJointPDF`, `convSumPDF_expIndep_one`, `convSumPDF_expIndep_one_pos`, `dist1CorePDF`,
  `dist1PDFReal`, `dist1PDF`, `dist1Measure`, `condUnitMeasure_expIndep`,
  `surjective_exp_rate_sub`, `strictMonoOn_dist1CorePDF_of_neg`,
  `strictAntiOn_dist1CorePDF_of_pos`: Distribution 1 (doubly-signed truncated exponential law on
  `(0, 1)` for `δ = θ₁ - θ₂ ∈ ℝ`), its monotonicity and endpoint modes, and formalization notes
  (`paper_expIndep_convSumPDF_neg`, `convSumPDF_expIndep_two_one_ne_paper`) on the numerator sign
  in the intermediate sum-density display.
* `fgmExpJointPDF`, `fgmExpJointMeasure`, `convSumPDF_fgmExp_one`, `convSumPDF_fgmExp_one_pos`,
  `dist2PDFReal`, `dist2PDF`, `dist2Measure`, `condUnitMeasure_fgmExp`,
  `dist2Measure_zero_right`, `dist2PDFReal_one_sub`, `map_one_sub_dist2Measure`: Distribution 2
  (Farlie–Gumbel–Morgenstern bivariate exponential conditional convolution on `(0, 1)`), strict
  positivity of `f_Z(1)` across all `0 < θ` and `α ∈ [-1, 1]`, uniform reduction at `α = 0`, and
  reflection symmetry about `1 / 2`.

## Source correspondence

* Section 1 (`Version_1.tex`, line 55) & Section 3.1 (`Version_1.tex`, lines 93–99):
  `expSameJointPDF`, `convSumPDF_expSame_one`, `condUnitPDF_expSame_of_mem_Ioo`,
  `condUnitMeasure_expSame`, `condUnitMeasure_expSame_Iic_half`, `condDistrib_expSame_ae_eq`,
  `gammaSameRateJointPDF`, `hasLaw_add_gammaSameRate`, `convSumPDF_gammaSameRate`,
  `convSumPDF_gammaSameRate_one`, `condUnitPDF_gammaSameRate_of_mem_Ioo`,
  `condUnitPDF_gammaSameRate_eq_gamma_ratio`, `condUnitMeasure_gammaSameRate`,
  `condDistrib_gammaSameRate_ae_eq`.
* Section 3.2, Distribution 1 (`Version_1.tex`, lines 103–118; unlabelled sum-density display and
  `\label{eq:d1}`): `expIndepJointPDF`, `convSumPDF_expIndep_one`,
  `convSumPDF_expIndep_one_pos`, `paper_expIndep_convSumPDF_neg`,
  `convSumPDF_expIndep_two_one_ne_paper`, `dist1CorePDF`, `dist1PDFReal`, `dist1PDF`,
  `dist1Measure`, `isProbabilityMeasure_dist1Measure`, `dist1Measure_zero`,
  `condUnitPDF_expIndep`, `condUnitMeasure_expIndep`, `surjective_exp_rate_sub`,
  `strictMonoOn_dist1CorePDF_of_neg`, `isMaxOn_dist1CorePDF_one_of_neg`,
  `strictAntiOn_dist1CorePDF_of_pos`, `isMaxOn_dist1CorePDF_zero_of_pos`.
* Section 3.2, Distribution 2 (`Version_1.tex`, lines 127–140; `\label{eq:fgmd2}`, unlabelled
  sum-density display, and `\label{eq:d2}`): `fgmExpJointPDF`, `fgmExpJointPDF_of_pos`,
  `fgmExpJointMeasure`, `isProbabilityMeasure_fgmExpJointMeasure`, `convSumPDF_fgmExp_one`,
  `convSumPDF_fgmExp_one_pos`, `dist2PDFReal`, `dist2PDF`, `dist2Measure`,
  `isProbabilityMeasure_dist2Measure`, `condUnitPDF_fgmExp`, `condUnitMeasure_fgmExp`,
  `dist2Measure_zero_right`, `dist2PDFReal_one_sub`, `map_one_sub_dist2Measure`.

## Formalization notes

In Section 3.2 (Distribution 1, `Version_1.tex`, lines 104–109, `arXiv:2101.04661v1`), for
independent `X ~ Exp(θ₁)` and `Y ~ Exp(θ₂)` with `θ₁ ≠ θ₂`, evaluating
`∫_0^1 θ₁ exp(-θ₁ (1 - y)) θ₂ exp(-θ₂ y) dy` gives
`θ₁ θ₂ (exp(-θ₂) - exp(-θ₁)) / (θ₁ - θ₂) > 0` (`convSumPDF_expIndep_one`,
`convSumPDF_expIndep_one_pos`). The unlabelled intermediate display prints the numerator with
reversed order `exp(-θ₁) - exp(-θ₂)`, making the printed ratio strictly negative for all
`0 < θ₁`, `0 < θ₂` with `θ₁ ≠ θ₂` (`paper_expIndep_convSumPDF_neg`,
`convSumPDF_expIndep_two_one_ne_paper`). The subsequent unit-interval conditional density in
`\label{eq:d1}` (`δ exp(-δ u) / (1 - exp(-δ))` for `δ = θ₁ - θ₂ ≠ 0`) is unaffected and exact
(`condUnitPDF_expIndep`).
-/

public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2101_04661

/-! ### Private Helpers for Exponential and Uniform Densities -/

private lemma exponentialPDFReal_of_nonneg {θ x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal θ x = θ * Real.exp (-(θ * x)) := by
  rw [exponentialPDFReal, TauCeti.Probability.gammaPDFReal_of_nonneg hx, Real.rpow_one,
    Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma withDensity_indicator_Ioo_one :
    volume.withDensity (fun u : ℝ ↦ ENNReal.ofReal (if u ∈ Set.Ioo (0 : ℝ) 1 then (1 : ℝ) else 0)) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 1] with u hu1
  rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
  congr 1
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · have huoc : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
    rw [ite_eq_left hu, TauCeti.Probability.uniformPDFReal_of_mem huoc]
    norm_num
  · have huoc : u ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hu ⟨h.1, lt_of_le_of_ne h.2 hu1⟩
    rw [ite_eq_right hu, TauCeti.Probability.uniformPDFReal_of_notMem huoc]

/-! ### Section 1 & Section 3.1: Known Unit-Interval Distributions -/

section KnownDistributions

/-- Joint probability density function of two independent `Exp(θ)` random variables on `ℝ × ℝ`. -/
def expSameJointPDF (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  exponentialPDFReal θ p.1 * exponentialPDFReal θ p.2

/-- Definitional unfolding of `expSameJointPDF`. -/
theorem expSameJointPDF_def (θ : ℝ) (p : ℝ × ℝ) :
    expSameJointPDF θ p = exponentialPDFReal θ p.1 * exponentialPDFReal θ p.2 := (rfl)

/-- For two independent `Exp(θ)` random variables, the convolution sum density at `z = 1` equals
`θ ^ 2 * exp(-θ)`. -/
theorem convSumPDF_expSame_one (θ : ℝ) :
    convSumPDF (expSameJointPDF θ) 1 = θ ^ 2 * Real.exp (-θ) := by
  rw [show expSameJointPDF θ = fun p ↦ exponentialPDFReal θ p.1 * exponentialPDFReal θ p.2 from
    funext (expSameJointPDF_def θ), convSumPDF_prod _ _ zero_lt_one]
  have hcongr : ∫ y in (0 : ℝ)..1, exponentialPDFReal θ (1 - y) * exponentialPDFReal θ y =
      ∫ _ in (0 : ℝ)..1, θ ^ 2 * Real.exp (-θ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hy
    rw [exponentialPDFReal_of_nonneg (sub_nonneg.mpr hy.2), exponentialPDFReal_of_nonneg hy.1.le]
    calc (θ * Real.exp (-(θ * (1 - y)))) * (θ * Real.exp (-(θ * y)))
        = θ ^ 2 * (Real.exp (-(θ * (1 - y))) * Real.exp (-(θ * y))) := by ring
      _ = θ ^ 2 * Real.exp (-θ) := by rw [← Real.exp_add]; congr 2; ring
  rw [hcongr, intervalIntegral.integral_const]
  simp

/-- For `0 < θ`, the unit conditional convolution density of two independent `Exp(θ)` random
variables equals `1` throughout `(0, 1)`. -/
theorem condUnitPDF_expSame_of_mem_Ioo {θ u : ℝ} (hθ : 0 < θ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    condUnitPDF (expSameJointPDF θ) u = 1 := by
  rw [condUnitPDF_of_mem_Ioo _ hu, expSameJointPDF_def, convSumPDF_expSame_one,
    exponentialPDFReal_of_nonneg hu.1.le, exponentialPDFReal_of_nonneg (sub_nonneg.mpr hu.2.le)]
  have hnum : (θ * Real.exp (-(θ * u))) * (θ * Real.exp (-(θ * (1 - u)))) =
      θ ^ 2 * Real.exp (-θ) := by
    calc (θ * Real.exp (-(θ * u))) * (θ * Real.exp (-(θ * (1 - u))))
        = θ ^ 2 * (Real.exp (-(θ * u)) * Real.exp (-(θ * (1 - u)))) := by ring
      _ = θ ^ 2 * Real.exp (-θ) := by rw [← Real.exp_add]; congr 2; ring
  have hpos : 0 < θ ^ 2 * Real.exp (-θ) := by positivity
  rw [hnum, div_self hpos.ne']

/-- For `0 < θ`, conditioning two independent `Exp(θ)` random variables on `X + Y = 1` recovers
the standard uniform distribution `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem condUnitMeasure_expSame {θ : ℝ} (hθ : 0 < θ) :
    condUnitMeasure (expSameJointPDF θ) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [condUnitMeasure_def, ← withDensity_indicator_Ioo_one]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [condUnitPDF_expSame_of_mem_Ioo hθ hu, ite_eq_left hu]
  · rw [condUnitPDF_of_notMem_Ioo _ hu, ite_eq_right hu]

/-- Under the conditional law of `X` given `X + Y = 1` for independent `Exp(θ)` inter-arrival
times (`0 < θ`), the probability of `{u ≤ 1 / 2}` is `1 / 2`. -/
theorem condUnitMeasure_expSame_Iic_half {θ : ℝ} (hθ : 0 < θ) :
    condUnitMeasure (expSameJointPDF θ) (Set.Iic (1 / 2)) = 1 / 2 := by
  rw [condUnitMeasure_expSame hθ, TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Iic (1 / 2 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 (1 / 2) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
  rw [hinter, Real.volume_Ioc]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Joint probability density function of independent `Gamma(β₁, α)` and `Gamma(β₂, α)` random
variables sharing rate parameter `α` and having shape parameters `β₁` and `β₂`. -/
def gammaSameRateJointPDF (α β₁ β₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  gammaPDFReal β₁ α p.1 * gammaPDFReal β₂ α p.2

/-- Definitional unfolding of `gammaSameRateJointPDF`. -/
theorem gammaSameRateJointPDF_def (α β₁ β₂ : ℝ) (p : ℝ × ℝ) :
    gammaSameRateJointPDF α β₁ β₂ p = gammaPDFReal β₁ α p.1 * gammaPDFReal β₂ α p.2 := (rfl)

/-- If `X ~ Gamma(β₁, α)` and `Y ~ Gamma(β₂, α)` are independent (`0 < α`, `0 < β₁`, `0 < β₂`),
then their sum `X + Y` has law `Gamma(β₁ + β₂, α)`. -/
theorem hasLaw_add_gammaSameRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hind : IndepFun X Y P)
    (hX : HasLaw X (gammaMeasure β₁ α) P) (hY : HasLaw Y (gammaMeasure β₂ α) P) :
    HasLaw (fun ω ↦ X ω + Y ω) (gammaMeasure (β₁ + β₂) α) P := by
  have : IsProbabilityMeasure (gammaMeasure β₁ α) := isProbabilityMeasure_gammaMeasure hβ₁ hα
  have : IsProbabilityMeasure (gammaMeasure β₂ α) := isProbabilityMeasure_gammaMeasure hβ₂ hα
  have hadd := hind.hasLaw_add hX hY
  rwa [Pi.add_def, TauCeti.Probability.gammaMeasure_conv_gammaMeasure hβ₁ hβ₂ hα] at hadd

/-- For `0 < α`, `0 < β₁`, `0 < β₂`, and `0 < z`, the convolution sum density of independent
`Gamma(β₁, α)` and `Gamma(β₂, α)` random variables equals `gammaPDFReal (β₁ + β₂) α z`. -/
theorem convSumPDF_gammaSameRate {α β₁ β₂ z : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hz : 0 < z) :
    convSumPDF (gammaSameRateJointPDF α β₁ β₂) z = gammaPDFReal (β₁ + β₂) α z := by
  rw [show gammaSameRateJointPDF α β₁ β₂ = fun p ↦ gammaPDFReal β₁ α p.1 * gammaPDFReal β₂ α p.2
    from funext (gammaSameRateJointPDF_def α β₁ β₂), convSumPDF_prod _ _ hz,
    TauCeti.Probability.gammaPDFReal_of_nonneg hz.le]
  have hsub := intervalIntegral.integral_comp_mul_right
    (a := (0 : ℝ)) (b := 1) (c := z)
    (fun y ↦ gammaPDFReal β₁ α (z - y) * gammaPDFReal β₂ α y) hz.ne'
  rw [zero_mul, one_mul, smul_eq_mul] at hsub
  have hscale : ∫ y in (0 : ℝ)..z, gammaPDFReal β₁ α (z - y) * gammaPDFReal β₂ α y =
      z * ∫ t in (0 : ℝ)..1, gammaPDFReal β₁ α (z - t * z) * gammaPDFReal β₂ α (t * z) := by
    calc ∫ y in (0 : ℝ)..z, gammaPDFReal β₁ α (z - y) * gammaPDFReal β₂ α y
        = z * (z⁻¹ * ∫ y in (0 : ℝ)..z, gammaPDFReal β₁ α (z - y) * gammaPDFReal β₂ α y) := by
          rw [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
      _ = z * ∫ t in (0 : ℝ)..1, gammaPDFReal β₁ α (z - t * z) * gammaPDFReal β₂ α (t * z) := by
          rw [hsub]
  rw [hscale]
  have hcongr : ∫ t in (0 : ℝ)..1, gammaPDFReal β₁ α (z - t * z) * gammaPDFReal β₂ α (t * z) =
      ∫ t in (0 : ℝ)..1,
        (α ^ (β₁ + β₂) / (Real.Gamma β₁ * Real.Gamma β₂) *
          z ^ (β₁ + β₂ - 2) * Real.exp (-(α * z))) *
          (t ^ (β₂ - 1) * (1 - t) ^ (β₁ - 1)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with t ht1 ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    have hzt : z - t * z = (1 - t) * z := by ring
    rw [hzt, TauCeti.Probability.gammaPDFReal_of_nonneg (mul_pos h1t hz).le,
      TauCeti.Probability.gammaPDFReal_of_nonneg (mul_pos ht0 hz).le,
      Real.mul_rpow h1t.le hz.le, Real.mul_rpow ht0.le hz.le]
    have hzpow : z ^ (β₁ - 1) * z ^ (β₂ - 1) = z ^ (β₁ + β₂ - 2) := by
      rw [← Real.rpow_add hz]; congr 1; ring
    have hexp : Real.exp (-(α * ((1 - t) * z))) * Real.exp (-(α * (t * z))) =
        Real.exp (-(α * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc α ^ β₁ / Real.Gamma β₁ * ((1 - t) ^ (β₁ - 1) * z ^ (β₁ - 1)) *
            Real.exp (-(α * ((1 - t) * z))) *
            (α ^ β₂ / Real.Gamma β₂ * (t ^ (β₂ - 1) * z ^ (β₂ - 1)) *
              Real.exp (-(α * (t * z))))
        = (α ^ β₁ * α ^ β₂) / (Real.Gamma β₁ * Real.Gamma β₂) *
            (z ^ (β₁ - 1) * z ^ (β₂ - 1)) *
            (Real.exp (-(α * ((1 - t) * z))) * Real.exp (-(α * (t * z)))) *
            (t ^ (β₂ - 1) * (1 - t) ^ (β₁ - 1)) := by ring
      _ = (α ^ (β₁ + β₂) / (Real.Gamma β₁ * Real.Gamma β₂) *
            z ^ (β₁ + β₂ - 2) * Real.exp (-(α * z))) *
            (t ^ (β₂ - 1) * (1 - t) ^ (β₁ - 1)) := by rw [← Real.rpow_add hα, hzpow, hexp]
  rw [hcongr, intervalIntegral.integral_const_mul, TauCeti.integral_rpow_mul_one_sub_rpow hβ₂ hβ₁,
    ProbabilityTheory.beta, add_comm β₂ β₁]
  have hzz : z * z ^ (β₁ + β₂ - 2) = z ^ (β₁ + β₂ - 1) := by
    calc z * z ^ (β₁ + β₂ - 2)
        = z ^ (1 : ℝ) * z ^ (β₁ + β₂ - 2) := by rw [Real.rpow_one]
      _ = z ^ (1 + (β₁ + β₂ - 2)) := (Real.rpow_add hz 1 _).symm
      _ = z ^ (β₁ + β₂ - 1) := by congr 1; ring
  have hG1 : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁).ne'
  have hG2 : Real.Gamma β₂ ≠ 0 := (Real.Gamma_pos_of_pos hβ₂).ne'
  have hG12 : Real.Gamma (β₁ + β₂) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hβ₁ hβ₂)).ne'
  calc z * (α ^ (β₁ + β₂) / (Real.Gamma β₁ * Real.Gamma β₂) * z ^ (β₁ + β₂ - 2) *
          Real.exp (-(α * z)) * (Real.Gamma β₂ * Real.Gamma β₁ / Real.Gamma (β₁ + β₂)))
      = α ^ (β₁ + β₂) / (Real.Gamma β₁ * Real.Gamma β₂) * (z * z ^ (β₁ + β₂ - 2)) *
          Real.exp (-(α * z)) * (Real.Gamma β₁ * Real.Gamma β₂ / Real.Gamma (β₁ + β₂)) := by ring
    _ = α ^ (β₁ + β₂) / Real.Gamma (β₁ + β₂) * z ^ (β₁ + β₂ - 1) * Real.exp (-(α * z)) := by
      rw [hzz]; field_simp

/-- At `z = 1`, the convolution sum density of independent `Gamma(β₁, α)` and `Gamma(β₂, α)`
random variables equals `α ^ (β₁ + β₂) * exp(-α) / Γ(β₁ + β₂)`. -/
theorem convSumPDF_gammaSameRate_one {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    convSumPDF (gammaSameRateJointPDF α β₁ β₂) 1 =
      α ^ (β₁ + β₂) * Real.exp (-α) / Real.Gamma (β₁ + β₂) := by
  rw [convSumPDF_gammaSameRate hα hβ₁ hβ₂ zero_lt_one,
    TauCeti.Probability.gammaPDFReal_of_nonneg zero_le_one, Real.one_rpow, mul_one, mul_one]
  ring

/-- For `0 < α`, `0 < β₁`, `0 < β₂`, and `u ∈ (0, 1)`, the unit conditional convolution density of
independent `Gamma(β₁, α)` and `Gamma(β₂, α)` random variables equals
`Γ(β₁ + β₂) * u ^ (β₁ - 1) * (1 - u) ^ (β₂ - 1) / (Γ(β₁) * Γ(β₂))`. -/
theorem condUnitPDF_gammaSameRate_eq_gamma_ratio {α β₁ β₂ u : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    condUnitPDF (gammaSameRateJointPDF α β₁ β₂) u =
      Real.Gamma (β₁ + β₂) * u ^ (β₁ - 1) * (1 - u) ^ (β₂ - 1) /
        (Real.Gamma β₁ * Real.Gamma β₂) := by
  rw [condUnitPDF_of_mem_Ioo _ hu, gammaSameRateJointPDF_def,
    convSumPDF_gammaSameRate_one hα hβ₁ hβ₂, TauCeti.Probability.gammaPDFReal_of_nonneg hu.1.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg (sub_nonneg.mpr hu.2.le)]
  have hexp : Real.exp (-(α * u)) * Real.exp (-(α * (1 - u))) = Real.exp (-α) := by
    rw [← Real.exp_add]; congr 1; ring
  have hαpow : α ^ β₁ * α ^ β₂ = α ^ (β₁ + β₂) := (Real.rpow_add hα β₁ β₂).symm
  have hαne : α ^ (β₁ + β₂) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have hexpne : Real.exp (-α) ≠ 0 := (Real.exp_pos _).ne'
  have hG1 : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁).ne'
  have hG2 : Real.Gamma β₂ ≠ 0 := (Real.Gamma_pos_of_pos hβ₂).ne'
  have hG12 : Real.Gamma (β₁ + β₂) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hβ₁ hβ₂)).ne'
  calc α ^ β₁ / Real.Gamma β₁ * u ^ (β₁ - 1) * Real.exp (-(α * u)) *
          (α ^ β₂ / Real.Gamma β₂ * (1 - u) ^ (β₂ - 1) * Real.exp (-(α * (1 - u)))) /
          (α ^ (β₁ + β₂) * Real.exp (-α) / Real.Gamma (β₁ + β₂))
      = ((α ^ β₁ * α ^ β₂) * (Real.exp (-(α * u)) * Real.exp (-(α * (1 - u)))) *
          u ^ (β₁ - 1) * (1 - u) ^ (β₂ - 1) / (Real.Gamma β₁ * Real.Gamma β₂)) /
          (α ^ (β₁ + β₂) * Real.exp (-α) / Real.Gamma (β₁ + β₂)) := by ring
    _ = Real.Gamma (β₁ + β₂) * u ^ (β₁ - 1) * (1 - u) ^ (β₂ - 1) /
          (Real.Gamma β₁ * Real.Gamma β₂) := by
      rw [hαpow, hexp]; field_simp

/-- For `0 < α`, `0 < β₁`, `0 < β₂`, and `u ∈ (0, 1)`, the unit conditional convolution density of
independent `Gamma(β₁, α)` and `Gamma(β₂, α)` random variables coincides with
`betaPDFReal β₁ β₂ u`. -/
theorem condUnitPDF_gammaSameRate_of_mem_Ioo {α β₁ β₂ u : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    condUnitPDF (gammaSameRateJointPDF α β₁ β₂) u = betaPDFReal β₁ β₂ u := by
  rw [condUnitPDF_gammaSameRate_eq_gamma_ratio hα hβ₁ hβ₂ hu, betaPDFReal,
    ite_eq_left ⟨hu.1, hu.2⟩, ProbabilityTheory.beta]
  have hG1 : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁).ne'
  have hG2 : Real.Gamma β₂ ≠ 0 := (Real.Gamma_pos_of_pos hβ₂).ne'
  have hG12 : Real.Gamma (β₁ + β₂) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hβ₁ hβ₂)).ne'
  field_simp

/-- For `0 < α`, `0 < β₁`, and `0 < β₂`, conditioning independent `Gamma(β₁, α)` and `Gamma(β₂, α)`
random variables on `X + Y = 1` recovers `betaMeasure β₁ β₂`. -/
theorem condUnitMeasure_gammaSameRate {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    condUnitMeasure (gammaSameRateJointPDF α β₁ β₂) = betaMeasure β₁ β₂ := by
  rw [condUnitMeasure_def, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [condUnitPDF_gammaSameRate_of_mem_Ioo hα hβ₁ hβ₂ hu]
  · rw [condUnitPDF_of_notMem_Ioo _ hu, betaPDFReal, ite_eq_right (show ¬(0 < u ∧ u < 1) from hu)]

/-- Regular conditional distribution of `X` given `X + Y` for independent `X ~ Gamma(β₁, α)` and
`Y ~ Gamma(β₂, α)` (`0 < α`, `0 < β₁`, `0 < β₂`): for almost every sum realization `z`, the
conditional law of `X` is the rescaled beta measure `(betaMeasure β₁ β₂).map (fun u ↦ z * u)`. -/
theorem condDistrib_gammaSameRate_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hind : IndepFun X Y P) (hX : HasLaw X (gammaMeasure β₁ α) P)
    (hY : HasLaw Y (gammaMeasure β₂ α) P) :
    ∀ᵐ z ∂P.map (fun ω ↦ X ω + Y ω),
      condDistrib X (fun ω ↦ X ω + Y ω) P z = (betaMeasure β₁ β₂).map (fun u ↦ z * u) := by
  have : IsProbabilityMeasure (gammaMeasure β₁ α) := isProbabilityMeasure_gammaMeasure hβ₁ hα
  have : IsProbabilityMeasure (gammaMeasure β₂ α) := isProbabilityMeasure_gammaMeasure hβ₂ hα
  have : IsProbabilityMeasure (betaMeasure β₁ β₂) := isProbabilityMeasureBeta hβ₁ hβ₂
  have : IsProbabilityMeasure (gammaMeasure (β₁ + β₂) α) :=
    isProbabilityMeasure_gammaMeasure (add_pos hβ₁ hβ₂) hα
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let κ : Kernel ℝ ℝ :=
    (Kernel.id ×ₖ Kernel.const ℝ (betaMeasure β₁ β₂)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
  have hmul : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  have hκ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hmul
  have hκ_apply : ∀ z : ℝ, κ z = (betaMeasure β₁ β₂).map (fun u ↦ z * u) := fun z ↦ by
    ext s hs
    rw [Kernel.map_apply' _ hmul z hs, Kernel.prod_apply' _ _ z (hmul hs), Kernel.id_apply,
      Kernel.const_apply, lintegral_dirac, Measure.map_apply (measurable_const_mul z) hs]
    rfl
  have hdiv := TauCeti.Probability.hasLaw_div_add_prod_gammaMeasure_of_indepFun
    hβ₁ hβ₂ hα hind hX hY
  have hsum := hasLaw_add_gammaSameRate hα hβ₁ hβ₂ hind hX hY
  have haeX : ∀ᵐ ω ∂P, 0 < X ω :=
    (hX.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_gammaMeasure β₁ α)
  have haeY : ∀ᵐ ω ∂P, 0 < Y ω :=
    (hY.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_gammaMeasure β₂ α)
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, p.2 * p.1)
  have hT : Measurable T := measurable_snd.prodMk (measurable_snd.mul measurable_fst)
  have hmap_lhs : (P.map (fun ω ↦ (X ω / (X ω + Y ω), X ω + Y ω))).map T =
      P.map (fun ω ↦ (X ω + Y ω, X ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hdiv.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [haeX, haeY] with ω hXpos hYpos
    have hZne : X ω + Y ω ≠ 0 := (add_pos hXpos hYpos).ne'
    dsimp [T, Function.comp_def]
    rw [mul_div_cancel₀ _ hZne]
  have hcomp : P.map (fun ω ↦ (X ω + Y ω, X ω)) = (P.map (fun ω ↦ X ω + Y ω)) ⊗ₘ κ := by
    rw [← hmap_lhs, hdiv.map_eq, hsum.map_eq]
    ext A hA
    rw [Measure.map_apply hT hA, Measure.compProd_apply hA, Measure.prod_apply_symm (hT hA)]
    refine lintegral_congr fun z ↦ ?_
    rw [hκ_apply z, Measure.map_apply (measurable_const_mul z) (measurable_prodMk_left hA)]
    rfl
  have hZ_meas : AEMeasurable (fun ω ↦ X ω + Y ω) P := by
    simpa only [Pi.add_def] using hX.aemeasurable.add hY.aemeasurable
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZ_meas hX.aemeasurable hcomp] with z hz
  rw [hz, hκ_apply z]

/-- Regular conditional distribution of `X` given `X + Y` for independent `Exp(θ)` random variables
(`0 < θ`): for almost every sum realization `z`, `X` is conditionally uniform on `(0, z)`. -/
theorem condDistrib_expSame_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {θ : ℝ} (hθ : 0 < θ) (hind : IndepFun X Y P)
    (hX : HasLaw X (expMeasure θ) P) (hY : HasLaw Y (expMeasure θ) P) :
    ∀ᵐ z ∂P.map (fun ω ↦ X ω + Y ω),
      condDistrib X (fun ω ↦ X ω + Y ω) P z = TauCeti.Probability.uniformMeasure 0 z := by
  have hX' : HasLaw X (gammaMeasure 1 θ) P := hX
  have hY' : HasLaw Y (gammaMeasure 1 θ) P := hY
  have hsum := hasLaw_add_gammaSameRate hθ zero_lt_one zero_lt_one hind hX' hY'
  have hae_pos : ∀ᵐ z ∂P.map (fun ω ↦ X ω + Y ω), 0 < z := by
    rw [hsum.map_eq]
    exact TauCeti.Probability.ae_pos_gammaMeasure (1 + 1) θ
  filter_upwards [condDistrib_gammaSameRate_ae_eq hθ zero_lt_one zero_lt_one hind hX' hY',
    hae_pos] with z hz hzpos
  rw [hz, TauCeti.Probability.betaMeasure_one_one]
  simpa only [zero_add, sub_zero] using TauCeti.Probability.map_uniformMeasure_affine hzpos

end KnownDistributions

/-! ### Section 3.2, Distribution 1: Independent Exponentials with Distinct Rates -/

section Distribution1

/-- Joint probability density function of independent `Exp(θ₁)` and `Exp(θ₂)` random variables on
`ℝ × ℝ`. -/
def expIndepJointPDF (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  exponentialPDFReal θ₁ p.1 * exponentialPDFReal θ₂ p.2

/-- Definitional unfolding of `expIndepJointPDF`. -/
theorem expIndepJointPDF_def (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    expIndepJointPDF θ₁ θ₂ p = exponentialPDFReal θ₁ p.1 * exponentialPDFReal θ₂ p.2 := (rfl)

/-- Closed-form convolution sum density at `z = 1` for independent `Exp(θ₁)` and `Exp(θ₂)` random
variables: `θ₁ ^ 2 * exp(-θ₁)` when `θ₁ = θ₂`, and
`θ₁ * θ₂ * (exp(-θ₂) - exp(-θ₁)) / (θ₁ - θ₂)` when `θ₁ ≠ θ₂`. -/
theorem convSumPDF_expIndep_one (θ₁ θ₂ : ℝ) :
    convSumPDF (expIndepJointPDF θ₁ θ₂) 1 =
      if θ₁ = θ₂ then θ₁ ^ 2 * Real.exp (-θ₁)
      else θ₁ * θ₂ * (Real.exp (-θ₂) - Real.exp (-θ₁)) / (θ₁ - θ₂) := by
  split_ifs with h
  · subst h
    have heq : expIndepJointPDF θ₁ θ₁ = expSameJointPDF θ₁ := funext fun _ ↦ rfl
    rw [heq, convSumPDF_expSame_one]
  · rw [show expIndepJointPDF θ₁ θ₂ = fun p ↦ exponentialPDFReal θ₁ p.1 * exponentialPDFReal θ₂ p.2
      from funext (expIndepJointPDF_def θ₁ θ₂), convSumPDF_prod _ _ zero_lt_one]
    have hd : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr h
    have hcongr : ∫ y in (0 : ℝ)..1, exponentialPDFReal θ₁ (1 - y) * exponentialPDFReal θ₂ y =
        ∫ y in (0 : ℝ)..1, θ₁ * θ₂ * Real.exp (-θ₁) * Real.exp ((θ₁ - θ₂) * y) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      rw [exponentialPDFReal_of_nonneg (sub_nonneg.mpr hy.2), exponentialPDFReal_of_nonneg hy.1.le]
      calc (θ₁ * Real.exp (-(θ₁ * (1 - y)))) * (θ₂ * Real.exp (-(θ₂ * y)))
          = θ₁ * θ₂ * (Real.exp (-(θ₁ * (1 - y))) * Real.exp (-(θ₂ * y))) := by ring
        _ = θ₁ * θ₂ * Real.exp (-θ₁ + (θ₁ - θ₂) * y) := by rw [← Real.exp_add]; congr 2; ring
        _ = θ₁ * θ₂ * Real.exp (-θ₁) * Real.exp ((θ₁ - θ₂) * y) := by rw [Real.exp_add]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun y ↦ Real.exp ((θ₁ - θ₂) * y) / (θ₁ - θ₂)
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp ((θ₁ - θ₂) * y)) y :=
      fun y _ ↦ by
        convert (((hasDerivAt_id' y).const_mul (θ₁ - θ₂)).exp).div_const (θ₁ - θ₂) using 1
        field_simp
    have hint : IntervalIntegrable (fun y ↦ Real.exp ((θ₁ - θ₂) * y)) volume 0 1 :=
      (by fun_prop : Continuous fun y ↦ Real.exp ((θ₁ - θ₂) * y)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    rw [mul_one, mul_zero, Real.exp_zero]
    have hexp : Real.exp (-θ₁) * Real.exp (θ₁ - θ₂) = Real.exp (-θ₂) := by
      rw [← Real.exp_add]; congr 1; ring
    calc θ₁ * θ₂ * Real.exp (-θ₁) *
            (Real.exp (θ₁ - θ₂) / (θ₁ - θ₂) - 1 / (θ₁ - θ₂))
        = θ₁ * θ₂ * (Real.exp (-θ₁) * Real.exp (θ₁ - θ₂) - Real.exp (-θ₁)) / (θ₁ - θ₂) := by ring
      _ = θ₁ * θ₂ * (Real.exp (-θ₂) - Real.exp (-θ₁)) / (θ₁ - θ₂) := by rw [hexp]

/-- For `0 < θ₁` and `0 < θ₂`, the convolution sum density `convSumPDF (expIndepJointPDF θ₁ θ₂) 1`
is strictly positive. -/
theorem convSumPDF_expIndep_one_pos {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 < convSumPDF (expIndepJointPDF θ₁ θ₂) 1 := by
  rw [convSumPDF_expIndep_one]
  split_ifs with h
  · positivity
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hexp : Real.exp (-θ₂) < Real.exp (-θ₁) := Real.exp_lt_exp.mpr (by linarith)
      exact div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (mul_pos hθ₁ hθ₂) (sub_neg.mpr hexp)) (sub_neg.mpr hlt)
    · have hexp : Real.exp (-θ₁) < Real.exp (-θ₂) := Real.exp_lt_exp.mpr (by linarith)
      exact div_pos
        (mul_pos (mul_pos hθ₁ hθ₂) (sub_pos.mpr hexp)) (sub_pos.mpr hgt)

/-- Statement-discrepancy witness for the `θ₁ ≠ θ₂` branch of the intermediate sum-density display
in Section 3.2 (Distribution 1): for all `0 < θ₁`, `0 < θ₂` with `θ₁ ≠ θ₂`, the printed quotient
`θ₁ * θ₂ * (exp(-θ₁) - exp(-θ₂)) / (θ₁ - θ₂)` is strictly negative. -/
theorem paper_expIndep_convSumPDF_neg {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hne : θ₁ ≠ θ₂) :
    θ₁ * θ₂ * (Real.exp (-θ₁) - Real.exp (-θ₂)) / (θ₁ - θ₂) < 0 := by
  have hpos := convSumPDF_expIndep_one_pos hθ₁ hθ₂
  rw [convSumPDF_expIndep_one, ite_eq_right hne] at hpos
  linarith [show θ₁ * θ₂ * (Real.exp (-θ₁) - Real.exp (-θ₂)) / (θ₁ - θ₂) =
    -(θ₁ * θ₂ * (Real.exp (-θ₂) - Real.exp (-θ₁)) / (θ₁ - θ₂)) by ring]

/-- Concrete standing-assumption-compliant witness (`θ₁ = 2`, `θ₂ = 1`) showing that
`convSumPDF (expIndepJointPDF 2 1) 1` differs from the `θ₁ ≠ θ₂` branch printed in the
intermediate sum-density display of Section 3.2 (Distribution 1). -/
theorem convSumPDF_expIndep_two_one_ne_paper :
    convSumPDF (expIndepJointPDF 2 1) 1 ≠
      (2 : ℝ) * 1 * (Real.exp (-2) - Real.exp (-1)) / (2 - 1) := by
  have hpos := convSumPDF_expIndep_one_pos zero_lt_two zero_lt_one
  have hneg := paper_expIndep_convSumPDF_neg zero_lt_two zero_lt_one (by norm_num)
  linarith

/-- Smooth closed-form expression `δ * exp(-δ * u) / (1 - exp(-δ))` (for `δ ≠ 0`, and `1` for
`δ = 0`) extending the Distribution 1 density formula across `[0, 1]`. -/
def dist1CorePDF (δ u : ℝ) : ℝ :=
  if δ = 0 then 1 else δ * Real.exp (-δ * u) / (1 - Real.exp (-δ))

/-- Definitional unfolding of `dist1CorePDF`. -/
theorem dist1CorePDF_def (δ u : ℝ) :
    dist1CorePDF δ u =
      if δ = 0 then 1 else δ * Real.exp (-δ * u) / (1 - Real.exp (-δ)) := (rfl)

/-- At `δ = 0`, `dist1CorePDF 0 u` evaluates to `1`. -/
@[simp, grind =] theorem dist1CorePDF_zero (u : ℝ) : dist1CorePDF 0 u = 1 := by
  simp [dist1CorePDF_def]

private lemma div_one_sub_exp_neg_pos {δ : ℝ} (hδ : δ ≠ 0) :
    0 < δ / (1 - Real.exp (-δ)) := by
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have hexp : 1 < Real.exp (-δ) := Real.one_lt_exp_iff.mpr (by linarith)
    exact div_pos_of_neg_of_neg hneg (sub_neg.mpr hexp)
  · have hexp : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_pos hpos (sub_pos.mpr hexp)

/-- Real-valued probability density function of Distribution 1 (`\label{eq:d1}`) on `(0, 1)`,
extended by `0` outside `(0, 1)`. -/
def dist1PDFReal (δ u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then dist1CorePDF δ u else 0

/-- Definitional unfolding of `dist1PDFReal`. -/
theorem dist1PDFReal_def (δ u : ℝ) :
    dist1PDFReal δ u = if u ∈ Set.Ioo (0 : ℝ) 1 then dist1CorePDF δ u else 0 := (rfl)

/-- `dist1PDFReal` vanishes outside `Set.Ioo 0 1`. -/
@[simp, grind =] theorem dist1PDFReal_of_notMem_Ioo {δ u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    dist1PDFReal δ u = 0 := by
  rw [dist1PDFReal_def, ite_eq_right hu]

/-- Evaluation of `dist1PDFReal` on `Set.Ioo 0 1`. -/
theorem dist1PDFReal_of_mem_Ioo {δ u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    dist1PDFReal δ u = dist1CorePDF δ u := by
  rw [dist1PDFReal_def, ite_eq_left hu]

/-- `ℝ≥0∞`-valued probability density function of Distribution 1. -/
def dist1PDF (δ u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (dist1PDFReal δ u)

/-- Definitional unfolding of `dist1PDF`. -/
theorem dist1PDF_def (δ u : ℝ) : dist1PDF δ u = ENNReal.ofReal (dist1PDFReal δ u) := (rfl)

/-- Probability measure on `ℝ` supported on `(0, 1)` for Distribution 1 with real parameter
`δ ∈ ℝ`. -/
def dist1Measure (δ : ℝ) : Measure ℝ := volume.withDensity (dist1PDF δ)

/-- Definitional unfolding of `dist1Measure`. -/
theorem dist1Measure_def (δ : ℝ) : dist1Measure δ = volume.withDensity (dist1PDF δ) := (rfl)

/-- For `0 < θ₁` and `0 < θ₂`, the unit conditional convolution density of independent `Exp(θ₁)`
and `Exp(θ₂)` random variables equals `dist1PDFReal (θ₁ - θ₂)` (`\label{eq:d1}`). -/
theorem condUnitPDF_expIndep {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    condUnitPDF (expIndepJointPDF θ₁ θ₂) = dist1PDFReal (θ₁ - θ₂) := by
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [dist1PDFReal_of_mem_Ioo hu]
    by_cases h : θ₁ = θ₂
    · subst h
      have heq : expIndepJointPDF θ₁ θ₁ = expSameJointPDF θ₁ := funext fun _ ↦ rfl
      rw [heq, sub_self, dist1CorePDF_zero, condUnitPDF_expSame_of_mem_Ioo hθ₁ hu]
    · have hd : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr h
      rw [condUnitPDF_of_mem_Ioo _ hu, expIndepJointPDF_def, convSumPDF_expIndep_one,
        ite_eq_right h, dist1CorePDF_def, ite_eq_right hd, exponentialPDFReal_of_nonneg hu.1.le,
        exponentialPDFReal_of_nonneg (sub_nonneg.mpr hu.2.le)]
      have hnum : (θ₁ * Real.exp (-(θ₁ * u))) * (θ₂ * Real.exp (-(θ₂ * (1 - u)))) =
          θ₁ * θ₂ * Real.exp (-θ₂) * Real.exp (-(θ₁ - θ₂) * u) := by
        calc (θ₁ * Real.exp (-(θ₁ * u))) * (θ₂ * Real.exp (-(θ₂ * (1 - u))))
            = θ₁ * θ₂ * (Real.exp (-(θ₁ * u)) * Real.exp (-(θ₂ * (1 - u)))) := by ring
          _ = θ₁ * θ₂ * Real.exp (-θ₂ + -(θ₁ - θ₂) * u) := by rw [← Real.exp_add]; congr 2; ring
          _ = θ₁ * θ₂ * Real.exp (-θ₂) * Real.exp (-(θ₁ - θ₂) * u) := by rw [Real.exp_add]; ring
      have hden : Real.exp (-θ₂) - Real.exp (-θ₁) =
          Real.exp (-θ₂) * (1 - Real.exp (-(θ₁ - θ₂))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      have hsubne : 1 - Real.exp (-(θ₁ - θ₂)) ≠ 0 := by
        intro h0
        have := div_one_sub_exp_neg_pos hd
        rw [h0, div_zero] at this
        exact lt_irrefl 0 this
      have hexpne : Real.exp (-θ₂) ≠ 0 := (Real.exp_pos _).ne'
      rw [hnum, hden]
      field_simp [hθ₁.ne', hθ₂.ne']
  · rw [condUnitPDF_of_notMem_Ioo _ hu, dist1PDFReal_of_notMem_Ioo hu]

/-- For `0 < θ₁` and `0 < θ₂`, conditioning independent `Exp(θ₁)` and `Exp(θ₂)` random variables on
`X + Y = 1` yields `dist1Measure (θ₁ - θ₂)`. -/
theorem condUnitMeasure_expIndep {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    condUnitMeasure (expIndepJointPDF θ₁ θ₂) = dist1Measure (θ₁ - θ₂) := by
  rw [condUnitMeasure_def, dist1Measure_def, condUnitPDF_expIndep hθ₁ hθ₂]
  rfl

/-- Every real parameter `δ : ℝ` in Distribution 1 arises as the difference `θ₁ - θ₂` of two
strictly positive exponential rate parameters `(θ₁, θ₂) ∈ (0, ∞) × (0, ∞)`. -/
theorem surjective_exp_rate_sub :
    Function.Surjective (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ (p.1 : ℝ) - p.2) := by
  intro δ
  let θ₂ : ℝ := max 1 (1 - δ)
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 - δ))
  have hθ₁ : 0 < θ₂ + δ := by
    have h1 : 1 - δ ≤ θ₂ := le_max_right 1 (1 - δ)
    linarith
  exact ⟨(⟨θ₂ + δ, hθ₁⟩, ⟨θ₂, hθ₂⟩), by dsimp; ring⟩

/-- For every `δ : ℝ`, `dist1Measure δ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dist1Measure (δ : ℝ) : IsProbabilityMeasure (dist1Measure δ) := by
  obtain ⟨⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩, rfl⟩ := surjective_exp_rate_sub δ
  dsimp only
  rw [← condUnitMeasure_expIndep hθ₁ hθ₂]
  exact isProbabilityMeasure_condUnitMeasure
    (fun u _ ↦ mul_nonneg (exponentialPDFReal_nonneg hθ₁ u)
      (exponentialPDFReal_nonneg hθ₂ (1 - u)))
    (convSumPDF_expIndep_one_pos hθ₁ hθ₂)

/-- At `δ = 0`, `dist1Measure 0` reduces to `TauCeti.Probability.uniformMeasure 0 1`. -/
@[simp] theorem dist1Measure_zero : dist1Measure 0 = TauCeti.Probability.uniformMeasure 0 1 := by
  have h := condUnitMeasure_expIndep zero_lt_one zero_lt_one
  have heq : expIndepJointPDF 1 1 = expSameJointPDF 1 := funext fun _ ↦ rfl
  rw [sub_self, heq, condUnitMeasure_expSame zero_lt_one] at h
  exact h.symm

/-- For `δ < 0`, `dist1CorePDF δ` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_dist1CorePDF_of_neg {δ : ℝ} (hδ : δ < 0) :
    StrictMonoOn (dist1CorePDF δ) (Set.Icc 0 1) := by
  intro u _ v _ huv
  rw [dist1CorePDF_def, dist1CorePDF_def, ite_eq_right hδ.ne, ite_eq_right hδ.ne,
    mul_div_right_comm, mul_div_right_comm]
  have hcoef := div_one_sub_exp_neg_pos hδ.ne
  have hexp : Real.exp (-δ * u) < Real.exp (-δ * v) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left huv (neg_pos.mpr hδ))
  exact mul_lt_mul_of_pos_left hexp hcoef

/-- For `δ < 0`, `dist1CorePDF δ` attains its maximum over `[0, 1]` at the right endpoint `1`. -/
theorem isMaxOn_dist1CorePDF_one_of_neg {δ : ℝ} (hδ : δ < 0) :
    IsMaxOn (dist1CorePDF δ) (Set.Icc 0 1) 1 := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · exact le_rfl
  · exact (strictMonoOn_dist1CorePDF_of_neg hδ hu ⟨zero_le_one, le_rfl⟩ hlt).le

/-- For `0 < δ`, `dist1CorePDF δ` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_dist1CorePDF_of_pos {δ : ℝ} (hδ : 0 < δ) :
    StrictAntiOn (dist1CorePDF δ) (Set.Icc 0 1) := by
  intro u _ v _ huv
  rw [dist1CorePDF_def, dist1CorePDF_def, ite_eq_right hδ.ne', ite_eq_right hδ.ne',
    mul_div_right_comm, mul_div_right_comm]
  have hcoef := div_one_sub_exp_neg_pos hδ.ne'
  have hexp : Real.exp (-δ * v) < Real.exp (-δ * u) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  exact mul_lt_mul_of_pos_left hexp hcoef

/-- For `0 < δ`, `dist1CorePDF δ` attains its maximum over `[0, 1]` at the left endpoint `0`. -/
theorem isMaxOn_dist1CorePDF_zero_of_pos {δ : ℝ} (hδ : 0 < δ) :
    IsMaxOn (dist1CorePDF δ) (Set.Icc 0 1) 0 := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · exact le_rfl
  · exact (strictAntiOn_dist1CorePDF_of_pos hδ ⟨le_rfl, zero_le_one⟩ hu hgt).le

end Distribution1

/-! ### Section 3.2, Distribution 2: FGM Bivariate Exponential Conditional Convolution -/

section Distribution2

/-- Farlie–Gumbel–Morgenstern bivariate exponential probability density function with common
marginal rate `θ` and dependence parameter `α`. -/
def fgmExpJointPDF (θ α : ℝ) (p : ℝ × ℝ) : ℝ :=
  fgmJointPDF (exponentialPDFReal θ) (cdf (expMeasure θ))
    (exponentialPDFReal θ) (cdf (expMeasure θ)) α p

/-- Definitional unfolding of `fgmExpJointPDF`. -/
theorem fgmExpJointPDF_def (θ α : ℝ) (p : ℝ × ℝ) :
    fgmExpJointPDF θ α p =
      fgmJointPDF (exponentialPDFReal θ) (cdf (expMeasure θ))
        (exponentialPDFReal θ) (cdf (expMeasure θ)) α p := (rfl)

/-- Closed-form evaluation of `fgmExpJointPDF θ α (x, y)` on the positive quadrant (`0 < θ`,
`0 < x`, `0 < y`), matching `\label{eq:fgmd2}`. -/
theorem fgmExpJointPDF_of_pos {θ α x y : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) :
    fgmExpJointPDF θ α (x, y) =
      θ ^ 2 * Real.exp (-θ * (x + y)) *
        (1 + α * (1 - 2 * Real.exp (-θ * x)) * (1 - 2 * Real.exp (-θ * y))) := by
  rw [fgmExpJointPDF_def, fgmJointPDF_def, exponentialPDFReal_of_nonneg hx.le,
    exponentialPDFReal_of_nonneg hy.le, cdf_expMeasure_eq hθ x, cdf_expMeasure_eq hθ y,
    ite_eq_left hx.le, ite_eq_left hy.le]
  have hexp : Real.exp (-(θ * x)) * Real.exp (-(θ * y)) = Real.exp (-θ * (x + y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hx' : -(θ * x) = -θ * x := by ring
  have hy' : -(θ * y) = -θ * y := by ring
  calc θ * Real.exp (-(θ * x)) * (θ * Real.exp (-(θ * y))) *
          (1 + α * (2 * (1 - Real.exp (-(θ * x))) - 1) *
            (2 * (1 - Real.exp (-(θ * y))) - 1))
      = θ ^ 2 * (Real.exp (-(θ * x)) * Real.exp (-(θ * y))) *
          (1 + α * (1 - 2 * Real.exp (-(θ * x))) * (1 - 2 * Real.exp (-(θ * y)))) := by ring
    _ = θ ^ 2 * Real.exp (-θ * (x + y)) *
          (1 + α * (1 - 2 * Real.exp (-θ * x)) * (1 - 2 * Real.exp (-θ * y))) := by
      rw [hexp, hx', hy']

/-- Farlie–Gumbel–Morgenstern bivariate exponential measure on `ℝ × ℝ` with marginal rate `θ` and
dependence parameter `α`. -/
def fgmExpJointMeasure (θ α : ℝ) : Measure (ℝ × ℝ) :=
  fgmJointMeasure (expMeasure θ) (expMeasure θ) (exponentialPDFReal θ) (exponentialPDFReal θ) α

/-- Definitional unfolding of `fgmExpJointMeasure`. -/
theorem fgmExpJointMeasure_def (θ α : ℝ) :
    fgmExpJointMeasure θ α =
      fgmJointMeasure (expMeasure θ) (expMeasure θ)
        (exponentialPDFReal θ) (exponentialPDFReal θ) α := (rfl)

/-- For `0 < θ` and `α ∈ [-1, 1]`, `fgmExpJointMeasure θ α` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_fgmExpJointMeasure {θ α : ℝ} (hθ : 0 < θ)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (fgmExpJointMeasure θ α) := by
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  rw [fgmExpJointMeasure_def]
  exact isProbabilityMeasure_fgmJointMeasure (TauCeti.Probability.expMeasure_eq_withDensity θ)
    (TauCeti.Probability.expMeasure_eq_withDensity θ) (measurable_exponentialPDFReal θ)
    (measurable_exponentialPDFReal θ) (exponentialPDFReal_nonneg hθ)
    (exponentialPDFReal_nonneg hθ) hα

/-- Exact closed-form evaluation of `convSumPDF (fgmExpJointPDF θ α) 1` for `0 < θ`:
`θ ^ 2 * exp(-θ) * (1 + α * (1 + 4 * exp(-θ) - 4 / θ + 4 * exp(-θ) / θ))`. -/
theorem convSumPDF_fgmExp_one {θ α : ℝ} (hθ : 0 < θ) :
    convSumPDF (fgmExpJointPDF θ α) 1 =
      θ ^ 2 * Real.exp (-θ) *
        (1 + α * (1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ)) := by
  rw [convSumPDF_of_pos _ zero_lt_one]
  have hcongr : ∫ y in (0 : ℝ)..1, fgmExpJointPDF θ α (1 - y, y) =
      ∫ y in (0 : ℝ)..1,
        θ ^ 2 * Real.exp (-θ) *
          ((1 + α * (1 + 4 * Real.exp (-θ))) -
            2 * α * Real.exp (-θ * (1 - y)) - 2 * α * Real.exp (-θ * y)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with y hy1 hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := sub_pos.mpr (lt_of_le_of_ne hy.2 hy1)
    rw [fgmExpJointPDF_of_pos hθ h1y hy0]
    have hsum : 1 - y + y = 1 := sub_add_cancel 1 y
    have hprod : Real.exp (-θ * (1 - y)) * Real.exp (-θ * y) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsum, mul_one]
    linear_combination 4 * θ ^ 2 * Real.exp (-θ) * α * hprod
  rw [hcongr, intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun y ↦
    (1 + α * (1 + 4 * Real.exp (-θ))) * y -
      2 * α / θ * Real.exp (-θ * (1 - y)) + 2 * α / θ * Real.exp (-θ * y)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G
        ((1 + α * (1 + 4 * Real.exp (-θ))) -
          2 * α * Real.exp (-θ * (1 - y)) - 2 * α * Real.exp (-θ * y)) y := fun y _ ↦ by
    have hd1 : HasDerivAt (fun s ↦ (1 + α * (1 + 4 * Real.exp (-θ))) * s)
        (1 + α * (1 + 4 * Real.exp (-θ))) y := by
      simpa using (hasDerivAt_id' y).const_mul (1 + α * (1 + 4 * Real.exp (-θ)))
    have hd2 : HasDerivAt (fun s ↦ 2 * α / θ * Real.exp (-θ * (1 - s)))
        (2 * α * Real.exp (-θ * (1 - y))) y := by
      have hlin : HasDerivAt (fun s ↦ -θ * (1 - s)) θ y := by
        convert ((hasDerivAt_id' y).const_sub 1).const_mul (-θ) using 1; ring
      convert (hlin.exp).const_mul (2 * α / θ) using 1
      field_simp
    have hd3 : HasDerivAt (fun s ↦ 2 * α / θ * Real.exp (-θ * s))
        (-(2 * α * Real.exp (-θ * y))) y := by
      have hlin : HasDerivAt (fun s ↦ -θ * s) (-θ) y := by
        simpa using (hasDerivAt_id' y).const_mul (-θ)
      convert (hlin.exp).const_mul (2 * α / θ) using 1
      field_simp
    exact (hd1.sub hd2).add hd3
  have hint : IntervalIntegrable
      (fun y ↦ (1 + α * (1 + 4 * Real.exp (-θ))) -
        2 * α * Real.exp (-θ * (1 - y)) - 2 * α * Real.exp (-θ * y)) volume 0 1 :=
    (by fun_prop : Continuous fun y ↦ (1 + α * (1 + 4 * Real.exp (-θ))) -
      2 * α * Real.exp (-θ * (1 - y)) - 2 * α * Real.exp (-θ * y)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  simp only [mul_one, mul_zero, sub_self, Real.exp_zero, sub_zero]
  field_simp
  ring

private lemma abs_fgmExp_convFactor_lt_one {θ : ℝ} (hθ : 0 < θ) :
    |1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ| < 1 := by
  have h1 : (θ + 1) * Real.exp (-θ) < 1 := by
    have hlt : θ + 1 < Real.exp θ := Real.add_one_lt_exp hθ.ne'
    calc (θ + 1) * Real.exp (-θ) < Real.exp θ * Real.exp (-θ) :=
          mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hupper : 1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ < 1 := by
    have hdiff : 1 - (1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ) =
        4 * (1 - (θ + 1) * Real.exp (-θ)) / θ := by field_simp; ring
    linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.mpr h1)) hθ]
  let h : ℝ → ℝ := fun t ↦ (t - 2) + (t + 2) * Real.exp (-t)
  have hderiv : ∀ t, HasDerivAt h (1 - (t + 1) * Real.exp (-t)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ s - 2) 1 t := (hasDerivAt_id' t).sub_const 2
    have hd2 : HasDerivAt (fun s ↦ s + 2) 1 t := (hasDerivAt_id' t).add_const 2
    have hd3 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    convert hd1.add (hd2.mul hd3) using 1
    ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have ht_lt : (t + 1) * Real.exp (-t) < 1 := by
      calc (t + 1) * Real.exp (-t) < Real.exp t * Real.exp (-t) :=
            mul_lt_mul_of_pos_right (Real.add_one_lt_exp ht.ne') (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hh_pos : 0 < h θ := by
    have hh0 : h 0 = 0 := by simp [h]
    rw [← hh0]
    exact hmono (Set.mem_Ici.mpr le_rfl) hθ.le hθ
  have hlower : -1 < 1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ := by
    have hsum : (1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ) - (-1) =
        (2 * h θ + 2 * θ * Real.exp (-θ)) / θ := by
      dsimp [h]; field_simp; ring
    have hexp_pos : 0 < θ * Real.exp (-θ) := by positivity
    linarith [div_pos (by linarith : 0 < 2 * h θ + 2 * θ * Real.exp (-θ)) hθ]
  exact abs_lt.mpr ⟨hlower, hupper⟩

private lemma fgmExp_denom_pos {θ α : ℝ} (hθ : 0 < θ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 + α * (1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ) := by
  have hprod : |α * (1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ)| < 1 := by
    rw [abs_mul]
    calc |α| * |1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ|
        ≤ 1 * |1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ| :=
          mul_le_mul_of_nonneg_right (abs_le.mpr hα) (abs_nonneg _)
      _ < 1 := by rw [one_mul]; exact abs_fgmExp_convFactor_lt_one hθ
  linarith [(abs_lt.mp hprod).1]

/-- For every `0 < θ` and `α ∈ [-1, 1]`, the sum density `convSumPDF (fgmExpJointPDF θ α) 1` is
strictly positive. -/
theorem convSumPDF_fgmExp_one_pos {θ α : ℝ} (hθ : 0 < θ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    0 < convSumPDF (fgmExpJointPDF θ α) 1 := by
  rw [convSumPDF_fgmExp_one hθ]
  exact mul_pos (by positivity) (fgmExp_denom_pos hθ hα)

/-- Real-valued probability density function of Distribution 2 (`\label{eq:d2}`) on `(0, 1)`,
extended by `0` outside `(0, 1)`. -/
def dist2PDFReal (θ α u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then
    (1 + α * (1 - 2 * Real.exp (-θ * u)) * (1 - 2 * Real.exp (-θ * (1 - u)))) /
      (1 + α * (1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ))
  else 0

/-- Definitional unfolding of `dist2PDFReal`. -/
theorem dist2PDFReal_def (θ α u : ℝ) :
    dist2PDFReal θ α u =
      if u ∈ Set.Ioo (0 : ℝ) 1 then
        (1 + α * (1 - 2 * Real.exp (-θ * u)) * (1 - 2 * Real.exp (-θ * (1 - u)))) /
          (1 + α * (1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ))
      else 0 := (rfl)

/-- `dist2PDFReal` vanishes outside `Set.Ioo 0 1`. -/
@[simp, grind =] theorem dist2PDFReal_of_notMem_Ioo {θ α u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    dist2PDFReal θ α u = 0 := by
  rw [dist2PDFReal_def, ite_eq_right hu]

/-- Evaluation of `dist2PDFReal` on `Set.Ioo 0 1`. -/
theorem dist2PDFReal_of_mem_Ioo {θ α u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    dist2PDFReal θ α u =
      (1 + α * (1 - 2 * Real.exp (-θ * u)) * (1 - 2 * Real.exp (-θ * (1 - u)))) /
        (1 + α * (1 + 4 * Real.exp (-θ) - 4 / θ + 4 * Real.exp (-θ) / θ)) := by
  rw [dist2PDFReal_def, ite_eq_left hu]

/-- `ℝ≥0∞`-valued probability density function of Distribution 2. -/
def dist2PDF (θ α u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (dist2PDFReal θ α u)

/-- Definitional unfolding of `dist2PDF`. -/
theorem dist2PDF_def (θ α u : ℝ) : dist2PDF θ α u = ENNReal.ofReal (dist2PDFReal θ α u) := (rfl)

/-- Probability measure on `ℝ` supported on `(0, 1)` for Distribution 2 with parameters `θ` and
`α`. -/
def dist2Measure (θ α : ℝ) : Measure ℝ := volume.withDensity (dist2PDF θ α)

/-- Definitional unfolding of `dist2Measure`. -/
theorem dist2Measure_def (θ α : ℝ) : dist2Measure θ α = volume.withDensity (dist2PDF θ α) := (rfl)

/-- For `0 < θ`, the unit conditional convolution density of `fgmExpJointPDF θ α` equals
`dist2PDFReal θ α` (`\label{eq:d2}`). -/
theorem condUnitPDF_fgmExp {θ α : ℝ} (hθ : 0 < θ) :
    condUnitPDF (fgmExpJointPDF θ α) = dist2PDFReal θ α := by
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [condUnitPDF_of_mem_Ioo _ hu, dist2PDFReal_of_mem_Ioo hu,
      fgmExpJointPDF_of_pos hθ hu.1 (sub_pos.mpr hu.2), convSumPDF_fgmExp_one hθ,
      add_sub_cancel, mul_one]
    have hpos : θ ^ 2 * Real.exp (-θ) ≠ 0 := by positivity
    exact mul_div_mul_left _ _ hpos
  · rw [condUnitPDF_of_notMem_Ioo _ hu, dist2PDFReal_of_notMem_Ioo hu]

/-- For `0 < θ`, conditioning `fgmExpJointPDF θ α` on `X + Y = 1` yields `dist2Measure θ α`. -/
theorem condUnitMeasure_fgmExp {θ α : ℝ} (hθ : 0 < θ) :
    condUnitMeasure (fgmExpJointPDF θ α) = dist2Measure θ α := by
  rw [condUnitMeasure_def, dist2Measure_def, condUnitPDF_fgmExp hθ]
  rfl

/-- For `0 < θ` and `α ∈ [-1, 1]`, `dist2Measure θ α` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dist2Measure {θ α : ℝ} (hθ : 0 < θ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (dist2Measure θ α) := by
  rw [← condUnitMeasure_fgmExp hθ]
  exact isProbabilityMeasure_condUnitMeasure
    (fun u _ ↦ fgmJointPDF_nonneg (expMeasure θ) (expMeasure θ)
      (exponentialPDFReal_nonneg hθ) (exponentialPDFReal_nonneg hθ) hα (u, 1 - u))
    (convSumPDF_fgmExp_one_pos hθ hα)

/-- At `α = 0`, `dist2Measure θ 0` reduces to `TauCeti.Probability.uniformMeasure 0 1`. -/
@[simp] theorem dist2Measure_zero_right (θ : ℝ) :
    dist2Measure θ 0 = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [dist2Measure_def, ← withDensity_indicator_Ioo_one]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  rw [dist2PDF_def, dist2PDFReal_def]
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hu]

/-- Reflection symmetry of `dist2PDFReal θ α` about `1 / 2`: `dist2PDFReal θ α (1 - u) =
dist2PDFReal θ α u`. -/
theorem dist2PDFReal_one_sub (θ α u : ℝ) :
    dist2PDFReal θ α (1 - u) = dist2PDFReal θ α u := by
  have hmem : 1 - u ∈ Set.Ioo (0 : ℝ) 1 ↔ u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
     fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [dist2PDFReal_of_mem_Ioo (hmem.mpr hu), dist2PDFReal_of_mem_Ioo hu, sub_sub_cancel]
    ring
  · rw [dist2PDFReal_of_notMem_Ioo (mt hmem.mp hu), dist2PDFReal_of_notMem_Ioo hu]

/-- Reflection symmetry of `dist2Measure θ α` about `1 / 2`: pushing `dist2Measure θ α` forward
along `u ↦ 1 - u` leaves it invariant. -/
theorem map_one_sub_dist2Measure (θ α : ℝ) :
    (dist2Measure θ α).map (fun u ↦ 1 - u) = dist2Measure θ α := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun u ↦ 1 - u
      invFun := fun v ↦ 1 - v
      left_inv := fun u ↦ by ring
      right_inv := fun v ↦ by ring
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have he : MeasurePreserving e (volume : Measure ℝ) volume :=
    volume.measurePreserving_sub_left 1
  change (dist2Measure θ α).map e = dist2Measure θ α
  ext s hs
  rw [Measure.map_apply e.measurable hs, dist2Measure_def, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    ← he.lintegral_comp_emb e.measurableEmbedding]
  congr 1 with u
  have heu : e u ∈ e ⁻¹' s ↔ u ∈ s := by
    change 1 - (1 - u) ∈ s ↔ u ∈ s
    rw [sub_sub_cancel]
  by_cases hu : u ∈ s
  · rw [Set.indicator_of_mem (heu.mpr hu), Set.indicator_of_mem hu]
    change dist2PDF θ α (1 - u) = dist2PDF θ α u
    rw [dist2PDF_def, dist2PDF_def, dist2PDFReal_one_sub]
  · rw [Set.indicator_of_notMem (mt heu.mp hu), Set.indicator_of_notMem hu]

end Distribution2

end Papers.arxiv_2101_04661
