module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2101_04661.LCGDistribution
public import Papers.arxiv_2101_04661.Method
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Lindley and Gamma Conditional Convolutions on the Unit Interval (`arXiv:2101.04661v1`)

This module formalizes Distributions 3 through 8 from Section 3.2 of Aniket Biswas and Subrata
Chakraborty, *A new method for constructing continuous distributions on the unit interval*
(`arXiv:2101.04661v1`), together with the derivation connecting Distribution 8 to the
Lindley–Gamma conditional convolution distribution `lcgMeasure`.

## Main declarations

* `lindleySameJointPDF`, `convSumPDF_lindleySame_one`, `dist3PDFReal`, `dist3PDF`,
  `dist3Measure`, `condUnitPDF_lindleySame`, `condUnitMeasure_lindleySame`,
  `isProbabilityMeasure_dist3Measure`, `dist3PDFReal_one_sub`, `map_one_sub_dist3Measure`:
  Distribution 3 (parameter-free symmetric quadratic density `(6 / 13)(2 - u)(1 + u)` on `(0, 1)`
  from i.i.d. `Lindley(θ)` variables).
* `lindleyIndepJointPDF`, `convSumPDF_lindleyIndep_one`, `dist4CorePDF`, `dist4PDFReal`,
  `dist4PDF`, `dist4Measure`, `condUnitPDF_lindleyIndep`, `condUnitMeasure_lindleyIndep`,
  `isProbabilityMeasure_dist4Measure`, `dist4Measure_zero`: Distribution 4 (one-parameter extension
  on `(0, 1)` for `δ = θ₁ - θ₂ ∈ ℝ` from independent `Lindley(θ₁)` and `Lindley(θ₂)` variables).
* `expLindleySameJointPDF`, `convSumPDF_expLindleySame_one`, `dist5CorePDF`, `dist5PDFReal`,
  `dist5PDF`, `dist5Measure`, `condUnitPDF_expLindleySame`, `condUnitMeasure_expLindleySame`,
  `isProbabilityMeasure_dist5Measure`, `strictAntiOn_dist5CorePDF`: Distribution 5 (parameter-free
  linear density `(2 / 3)(2 - u)` decreasing from `4 / 3` to `2 / 3` on `(0, 1)`).
* `expLindleyIndepJointPDF`, `convSumPDF_expLindleyIndep_one`, `dist6CorePDF`, `dist6PDFReal`,
  `dist6PDF`, `dist6Measure`, `condUnitPDF_expLindleyIndep`, `condUnitMeasure_expLindleyIndep`,
  `isProbabilityMeasure_dist6Measure`, `dist6Measure_zero`: Distribution 6 (one-parameter family on
  `(0, 1)` for `δ = θ₁ - θ₂ ∈ ℝ` from independent `Exp(θ₁)` and `Lindley(θ₂)` variables).
* `expGammaJointPDF`, `convSumPDF_expGamma_one_eq_integral`, `convSumPDF_expGamma_one_of_eq`,
  `convSumPDF_expGamma_one_of_lt`, `dist7CorePDF`, `dist7PDFReal`, `dist7PDF`, `dist7Measure`,
  `condUnitPDF_expGamma`, `condUnitMeasure_expGamma`, `isProbabilityMeasure_dist7Measure`,
  `paper_dist7_printed_integral_ne_one`: Distribution 7 (two-parameter exponential–gamma family on
  `(0, 1)` with repaired negative exponent `exp(-δ (1 - u))` and normalization witness).
* `lindleyGammaJointPDF`, `convSumPDF_lindleyGamma_one`, `condUnitPDF_lindleyGamma`,
  `condUnitMeasure_lindleyGamma`: Distribution 8 (`Lindley(θ)` with `Gamma(β, θ)` recovering
  `lcgPDFReal β` and `lcgMeasure β`).

## Source correspondence

* Section 3.2, Distribution 3 (`Version_1.tex`, lines 149–157; `\label{eq:LLZ}`, `\label{eq:LLU}`):
  `lindleySameJointPDF`, `convSumPDF_lindleySame_one`, `convSumPDF_lindleySame_one_pos`,
  `dist3PDFReal`, `dist3PDF`, `dist3Measure`, `condUnitPDF_lindleySame`,
  `condUnitMeasure_lindleySame`, `isProbabilityMeasure_dist3Measure`, `dist3PDFReal_one_sub`,
  `map_one_sub_dist3Measure`.
* Section 3.2, Distribution 4 (`Version_1.tex`, lines 167–174; `\label{eq:LLU2}`):
  `lindleyIndepJointPDF`, `convSumPDF_lindleyIndep_one`, `convSumPDF_lindleyIndep_one_pos`,
  `dist4CorePDF`, `dist4PDFReal`, `dist4PDF`, `dist4Measure`, `condUnitPDF_lindleyIndep`,
  `condUnitMeasure_lindleyIndep`, `isProbabilityMeasure_dist4Measure`, `dist4Measure_zero`.
* Section 3.2, Distribution 5 (`Version_1.tex`, lines 184–189; `\label{eq:EL1}`):
  `expLindleySameJointPDF`, `convSumPDF_expLindleySame_one`, `convSumPDF_expLindleySame_one_pos`,
  `dist5CorePDF`, `dist5PDFReal`, `dist5PDF`, `dist5Measure`, `condUnitPDF_expLindleySame`,
  `condUnitMeasure_expLindleySame`, `isProbabilityMeasure_dist5Measure`,
  `strictAntiOn_dist5CorePDF`, `dist5CorePDF_zero`, `dist5CorePDF_one`.
* Section 3.2, Distribution 6 (`Version_1.tex`, lines 198–205; `\label{EL2}`):
  `expLindleyIndepJointPDF`, `convSumPDF_expLindleyIndep_one`, `convSumPDF_expLindleyIndep_one_pos`,
  `dist6CorePDF`, `dist6PDFReal`, `dist6PDF`, `dist6Measure`, `condUnitPDF_expLindleyIndep`,
  `condUnitMeasure_expLindleyIndep`, `isProbabilityMeasure_dist6Measure`, `dist6Measure_zero`.
* Section 3.2, Distribution 7 (`Version_1.tex`, lines 215–230; `\label{eq:egz}`, `\label{eq:egu}`):
  `expGammaJointPDF`, `convSumPDF_expGamma_one_eq_integral`, `convSumPDF_expGamma_one_pos`,
  `convSumPDF_expGamma_one_of_eq`, `convSumPDF_expGamma_one_of_lt`, `dist7CorePDF`, `dist7PDFReal`,
  `dist7PDF`, `dist7Measure`, `condUnitPDF_expGamma`, `condUnitMeasure_expGamma`,
  `isProbabilityMeasure_dist7Measure`, `paper_dist7_printed_integral_ne_one`.
* Section 3.2, Distribution 8 (`Version_1.tex`, lines 240–245; `\label{eq:flg}`):
  `lindleyGammaJointPDF`, `convSumPDF_lindleyGamma_one`, `convSumPDF_lindleyGamma_one_pos`,
  `condUnitPDF_lindleyGamma`, `condUnitMeasure_lindleyGamma`.

## Formalization notes

In Section 3.2 (Distribution 7, `Version_1.tex`, lines 216–228, `arXiv:2101.04661v1`), for
independent `X ~ Exp(θ)` and `Y ~ Gamma(β, α)` with `δ = α - θ`:
1. `\label{eq:egz}` prints `Γ(α - θ)` in place of the two-argument upper incomplete gamma
   function `Γ(β, α - θ)` (defined in line 222 and used in `\label{eq:egu}`), and the substitution
   `v = δ y` requires `δ = α - θ > 0` (`α > θ`).
2. `\label{eq:egu}` prints `exp(δ(1 - u))` with a positive sign in the exponent instead of
   `exp(-δ(1 - u))` (from `exp(-θ u) exp(-α(1 - u)) / exp(-θ) = exp(-δ(1 - u))`). With positive
   sign in the exponent, the printed density fails to integrate to `1` for `δ > 0` (witnessed at
   `β = 1, δ = 1` in `paper_dist7_printed_integral_ne_one`), whereas `dist7PDFReal` with
   `exp(-δ(1 - u))` (and general integral normalization across all `δ ∈ ℝ`) defines a valid
   probability density matching `condUnitPDF (expGammaJointPDF θ α β)`.
-/

public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2101_04661

/-! ### Private Helpers -/

private lemma exponentialPDFReal_of_nonneg' {θ x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal θ x = θ * Real.exp (-(θ * x)) := by
  rw [exponentialPDFReal, TauCeti.Probability.gammaPDFReal_of_nonneg hx, Real.rpow_one,
    Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma setIntegral_Ioo_pos_of_continuousOn {g : ℝ → ℝ}
    (hpos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < g u) (hint : IntervalIntegrable g volume 0 1) :
    0 < ∫ u in (0 : ℝ)..1, g u := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hintOn : IntegrableOn g (Set.Ioo 0 1) volume :=
    hint.1.mono_set Ioo_subset_Ioc_self
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hintOn).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using (hpos u hu).le
  · have hsup : Function.support g ∩ Set.Ioo 0 1 = Set.Ioo 0 1 :=
      Set.ext fun u ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos u h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioo]; norm_num

private lemma surjective_rate_sub :
    Function.Surjective (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ (p.1 : ℝ) - p.2) := by
  intro δ
  let θ₂ : ℝ := max 1 (1 - δ)
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 - δ))
  have hθ₁ : 0 < θ₂ + δ := by
    have h1 : 1 - δ ≤ θ₂ := le_max_right 1 (1 - δ)
    linarith
  exact ⟨(⟨θ₂ + δ, hθ₁⟩, ⟨θ₂, hθ₂⟩), by dsimp; ring⟩

/-! ### Section 3.2, Distribution 3: I.I.D. Lindley Random Variables -/

section Distribution3

/-- Joint probability density function of two independent `Lindley(θ)` random variables on
`ℝ × ℝ`. -/
def lindleySameJointPDF (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  lindleyPDFReal θ p.1 * lindleyPDFReal θ p.2

/-- Definitional unfolding of `lindleySameJointPDF`. -/
theorem lindleySameJointPDF_def (θ : ℝ) (p : ℝ × ℝ) :
    lindleySameJointPDF θ p = lindleyPDFReal θ p.1 * lindleyPDFReal θ p.2 := (rfl)

/-- Convolution sum density at `z = 1` for two independent `Lindley(θ)` random variables
(`\label{eq:LLZ}`): `(13 / 6) * exp(-θ) * θ ^ 4 / (1 + θ) ^ 2`. -/
theorem convSumPDF_lindleySame_one (θ : ℝ) :
    convSumPDF (lindleySameJointPDF θ) 1 =
      (13 / 6) * Real.exp (-θ) * θ ^ 4 / (1 + θ) ^ 2 := by
  rw [show lindleySameJointPDF θ = fun p ↦ lindleyPDFReal θ p.1 * lindleyPDFReal θ p.2
    from funext (lindleySameJointPDF_def θ), convSumPDF_prod _ _ zero_lt_one]
  have hcongr : ∫ y in (0 : ℝ)..1, lindleyPDFReal θ (1 - y) * lindleyPDFReal θ y =
      ∫ y in (0 : ℝ)..1,
        (Real.exp (-θ) * θ ^ 4 / (1 + θ) ^ 2) * (2 + y - y ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with y hy1 hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    rw [lindleyPDFReal_of_pos θ (sub_pos.mpr (lt_of_le_of_ne hy.2 hy1)),
      lindleyPDFReal_of_pos θ hy.1]
    have hexp : Real.exp (-θ * (1 - y)) * Real.exp (-θ * y) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (θ ^ 2 * (1 + (1 - y)) * Real.exp (-θ * (1 - y)) / (1 + θ)) *
            (θ ^ 2 * (1 + y) * Real.exp (-θ * y) / (1 + θ))
        = (Real.exp (-θ * (1 - y)) * Real.exp (-θ * y)) * θ ^ 4 / (1 + θ) ^ 2 *
            (2 + y - y ^ 2) := by rw [div_mul_div_comm]; ring
      _ = (Real.exp (-θ) * θ ^ 4 / (1 + θ) ^ 2) * (2 + y - y ^ 2) := by rw [hexp]
  rw [hcongr, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun y ↦ 2 * y + y ^ 2 / 2 - y ^ 3 / 3
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (2 + y - y ^ 2) y := fun y _ ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 y := by
      simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) y y := by
      convert ((hasDerivAt_pow 2 y).div_const (2 : ℝ)) using 1; ring
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (y ^ 2) y := by
      convert ((hasDerivAt_pow 3 y).div_const (3 : ℝ)) using 1; ring
    exact (hd1.add hd2).sub hd3
  have hint : IntervalIntegrable (fun y : ℝ ↦ 2 + y - y ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦ 2 + y - y ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; norm_num; ring

/-- For `0 < θ`, `convSumPDF (lindleySameJointPDF θ) 1` is strictly positive. -/
theorem convSumPDF_lindleySame_one_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < convSumPDF (lindleySameJointPDF θ) 1 := by
  rw [convSumPDF_lindleySame_one]; positivity

/-- Real-valued probability density function of Distribution 3 (`\label{eq:LLU}`) on `(0, 1)`,
equal to `(6 / 13) * (2 - u) * (1 + u)` on `(0, 1)` and `0` elsewhere. -/
def dist3PDFReal (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then (6 / 13) * (2 - u) * (1 + u) else 0

/-- Definitional unfolding of `dist3PDFReal`. -/
theorem dist3PDFReal_def (u : ℝ) :
    dist3PDFReal u = if u ∈ Set.Ioo (0 : ℝ) 1 then (6 / 13) * (2 - u) * (1 + u) else 0 := (rfl)

/-- `dist3PDFReal` vanishes outside `Set.Ioo 0 1`. -/
@[simp, grind =] theorem dist3PDFReal_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    dist3PDFReal u = 0 := by
  rw [dist3PDFReal_def, ite_eq_right hu]

/-- Evaluation of `dist3PDFReal` on `Set.Ioo 0 1`. -/
theorem dist3PDFReal_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    dist3PDFReal u = (6 / 13) * (2 - u) * (1 + u) := by
  rw [dist3PDFReal_def, ite_eq_left hu]

/-- `ℝ≥0∞`-valued probability density function of Distribution 3. -/
def dist3PDF (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (dist3PDFReal u)

/-- Definitional unfolding of `dist3PDF`. -/
theorem dist3PDF_def (u : ℝ) : dist3PDF u = ENNReal.ofReal (dist3PDFReal u) := (rfl)

/-- Probability measure on `ℝ` supported on `(0, 1)` for Distribution 3. -/
def dist3Measure : Measure ℝ := volume.withDensity dist3PDF

/-- Definitional unfolding of `dist3Measure`. -/
theorem dist3Measure_def : dist3Measure = volume.withDensity dist3PDF := (rfl)

/-- For `0 < θ`, the unit conditional convolution density of two independent `Lindley(θ)` random
variables equals `dist3PDFReal` (`\label{eq:LLU}`). -/
theorem condUnitPDF_lindleySame {θ : ℝ} (hθ : 0 < θ) :
    condUnitPDF (lindleySameJointPDF θ) = dist3PDFReal := by
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [condUnitPDF_of_mem_Ioo _ hu, dist3PDFReal_of_mem_Ioo hu, lindleySameJointPDF_def,
      convSumPDF_lindleySame_one, lindleyPDFReal_of_pos θ hu.1,
      lindleyPDFReal_of_pos θ (sub_pos.mpr hu.2)]
    have hexp : Real.exp (-θ * u) * Real.exp (-θ * (1 - u)) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexpne : Real.exp (-θ) ≠ 0 := (Real.exp_pos _).ne'
    have h1θ : 1 + θ ≠ 0 := by positivity
    have hnum : (θ ^ 2 * (1 + u) * Real.exp (-θ * u) / (1 + θ)) *
          (θ ^ 2 * (1 + (1 - u)) * Real.exp (-θ * (1 - u)) / (1 + θ)) =
        Real.exp (-θ) * θ ^ 4 * (2 - u) * (1 + u) / (1 + θ) ^ 2 := by
      calc (θ ^ 2 * (1 + u) * Real.exp (-θ * u) / (1 + θ)) *
              (θ ^ 2 * (1 + (1 - u)) * Real.exp (-θ * (1 - u)) / (1 + θ))
          = (Real.exp (-θ * u) * Real.exp (-θ * (1 - u))) * θ ^ 4 * (2 - u) * (1 + u) /
              (1 + θ) ^ 2 := by rw [div_mul_div_comm]; ring
        _ = Real.exp (-θ) * θ ^ 4 * (2 - u) * (1 + u) / (1 + θ) ^ 2 := by rw [hexp]
    rw [hnum, div_div_div_cancel_right₀ (pow_ne_zero 2 h1θ)]
    field_simp [hθ.ne', hexpne]
  · rw [condUnitPDF_of_notMem_Ioo _ hu, dist3PDFReal_of_notMem_Ioo hu]

/-- For `0 < θ`, conditioning two independent `Lindley(θ)` random variables on `X + Y = 1` yields
`dist3Measure`. -/
theorem condUnitMeasure_lindleySame {θ : ℝ} (hθ : 0 < θ) :
    condUnitMeasure (lindleySameJointPDF θ) = dist3Measure := by
  rw [condUnitMeasure_def, dist3Measure_def, condUnitPDF_lindleySame hθ]; rfl

/-- `dist3Measure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dist3Measure : IsProbabilityMeasure dist3Measure := by
  rw [← condUnitMeasure_lindleySame zero_lt_one]
  exact isProbabilityMeasure_condUnitMeasure
    (fun u _ ↦ mul_nonneg (lindleyPDFReal_nonneg zero_lt_one u)
      (lindleyPDFReal_nonneg zero_lt_one (1 - u)))
    (convSumPDF_lindleySame_one_pos zero_lt_one)

/-- Reflection symmetry of `dist3PDFReal` about `1 / 2`: `dist3PDFReal (1 - u) = dist3PDFReal u`. -/
theorem dist3PDFReal_one_sub (u : ℝ) : dist3PDFReal (1 - u) = dist3PDFReal u := by
  have hmem : 1 - u ∈ Set.Ioo (0 : ℝ) 1 ↔ u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
     fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [dist3PDFReal_of_mem_Ioo (hmem.mpr hu), dist3PDFReal_of_mem_Ioo hu]; ring
  · rw [dist3PDFReal_of_notMem_Ioo (mt hmem.mp hu), dist3PDFReal_of_notMem_Ioo hu]

/-- Pushing `dist3Measure` forward along `u ↦ 1 - u` leaves it invariant. -/
theorem map_one_sub_dist3Measure : dist3Measure.map (fun u ↦ 1 - u) = dist3Measure := by
  rw [← condUnitMeasure_lindleySame zero_lt_one, map_one_sub_condUnitMeasure]
  have hswap : (fun p : ℝ × ℝ ↦ lindleySameJointPDF 1 p.swap) = lindleySameJointPDF 1 := by
    ext p; simp [lindleySameJointPDF_def, mul_comm]
  rw [hswap]

end Distribution3

/-! ### Section 3.2, Distribution 4: Independent Lindley Variables with Distinct Parameters -/

section Distribution4

/-- Joint probability density function of independent `Lindley(θ₁)` and `Lindley(θ₂)` random
variables on `ℝ × ℝ`. -/
def lindleyIndepJointPDF (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  lindleyPDFReal θ₁ p.1 * lindleyPDFReal θ₂ p.2

/-- Definitional unfolding of `lindleyIndepJointPDF`. -/
theorem lindleyIndepJointPDF_def (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    lindleyIndepJointPDF θ₁ θ₂ p = lindleyPDFReal θ₁ p.1 * lindleyPDFReal θ₂ p.2 := (rfl)

/-- Closed-form convolution sum density at `z = 1` for independent `Lindley(θ₁)` and `Lindley(θ₂)`
random variables with `δ = θ₁ - θ₂`. -/
theorem convSumPDF_lindleyIndep_one (θ₁ θ₂ : ℝ) :
    convSumPDF (lindleyIndepJointPDF θ₁ θ₂) 1 =
      if θ₁ = θ₂ then (13 / 6) * Real.exp (-θ₁) * θ₁ ^ 4 / (1 + θ₁) ^ 2
      else
        -(θ₁ ^ 2 * θ₂ ^ 2 * Real.exp (-θ₂) *
          ((2 - (θ₁ - θ₂) - 2 * (θ₁ - θ₂) ^ 2) +
            Real.exp (-(θ₁ - θ₂)) * (2 * (θ₁ - θ₂) ^ 2 - 2 - (θ₁ - θ₂)))) /
          ((1 + θ₁) * (1 + θ₂) * (θ₁ - θ₂) ^ 3) := by
  split_ifs with h
  · subst h
    have heq : lindleyIndepJointPDF θ₁ θ₁ = lindleySameJointPDF θ₁ := funext fun _ ↦ rfl
    rw [heq, convSumPDF_lindleySame_one]
  · rw [show lindleyIndepJointPDF θ₁ θ₂ = fun p ↦ lindleyPDFReal θ₁ p.1 * lindleyPDFReal θ₂ p.2
      from funext (lindleyIndepJointPDF_def θ₁ θ₂), convSumPDF_prod _ _ zero_lt_one]
    set δ : ℝ := θ₁ - θ₂
    have hδ : δ ≠ 0 := sub_ne_zero.mpr h
    have hcongr : ∫ y in (0 : ℝ)..1, lindleyPDFReal θ₁ (1 - y) * lindleyPDFReal θ₂ y =
        ∫ y in (0 : ℝ)..1,
          (θ₁ ^ 2 * θ₂ ^ 2 * Real.exp (-θ₁) / ((1 + θ₁) * (1 + θ₂))) *
            ((2 + y - y ^ 2) * Real.exp (δ * y)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(volume : Measure ℝ).ae_ne 1] with y hy1 hy
      rw [Set.uIoc_of_le zero_le_one] at hy
      rw [lindleyPDFReal_of_pos θ₁ (sub_pos.mpr (lt_of_le_of_ne hy.2 hy1)),
        lindleyPDFReal_of_pos θ₂ hy.1]
      have hexp : Real.exp (-θ₁ * (1 - y)) * Real.exp (-θ₂ * y) =
          Real.exp (-θ₁) * Real.exp (δ * y) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ]; ring
      calc (θ₁ ^ 2 * (1 + (1 - y)) * Real.exp (-θ₁ * (1 - y)) / (1 + θ₁)) *
              (θ₂ ^ 2 * (1 + y) * Real.exp (-θ₂ * y) / (1 + θ₂))
          = (θ₁ ^ 2 * θ₂ ^ 2 * (Real.exp (-θ₁ * (1 - y)) * Real.exp (-θ₂ * y)) /
              ((1 + θ₁) * (1 + θ₂))) * (2 + y - y ^ 2) := by rw [div_mul_div_comm]; ring
        _ = (θ₁ ^ 2 * θ₂ ^ 2 * Real.exp (-θ₁) / ((1 + θ₁) * (1 + θ₂))) *
              ((2 + y - y ^ 2) * Real.exp (δ * y)) := by rw [hexp]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun y ↦
      ((2 * δ ^ 2 - δ - 2) + (δ + 2) * δ * y - δ ^ 2 * y ^ 2) * Real.exp (δ * y) / δ ^ 3
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((2 + y - y ^ 2) * Real.exp (δ * y)) y := fun y _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦
            (2 * δ ^ 2 - δ - 2) + (δ + 2) * δ * s - δ ^ 2 * s ^ 2)
          ((δ + 2) * δ - 2 * δ ^ 2 * y) y := by
        have ha : HasDerivAt (fun s : ℝ ↦ (2 * δ ^ 2 - δ - 2) + (δ + 2) * δ * s)
            ((δ + 2) * δ) y := by
          simpa using ((hasDerivAt_id' y).const_mul ((δ + 2) * δ)).const_add
            (2 * δ ^ 2 - δ - 2)
        have hb : HasDerivAt (fun s : ℝ ↦ δ ^ 2 * s ^ 2) (2 * δ ^ 2 * y) y := by
          convert ((hasDerivAt_pow 2 y).const_mul (δ ^ 2)) using 1; ring
        exact ha.sub hb
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (δ * s)) (δ * Real.exp (δ * y)) y := by
        convert ((hasDerivAt_id' y).const_mul δ).exp using 1; ring
      convert ((hd1.mul hd2).div_const (δ ^ 3)) using 1
      field_simp [hδ]; ring
    have hint : IntervalIntegrable
        (fun y : ℝ ↦ (2 + y - y ^ 2) * Real.exp (δ * y)) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ (2 + y - y ^ 2) * Real.exp (δ * y))
        |>.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    simp only [mul_one, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.exp_zero]
    have hexp1 : Real.exp (-θ₁) * Real.exp δ = Real.exp (-θ₂) := by
      rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
    have hexp2 : Real.exp (-θ₁) = Real.exp (-θ₂) * Real.exp (-δ) := by
      rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
    calc (θ₁ ^ 2 * θ₂ ^ 2 * Real.exp (-θ₁) / ((1 + θ₁) * (1 + θ₂))) *
            (((2 * δ ^ 2 - δ - 2) + (δ + 2) * δ - δ ^ 2 * 1 ^ 2) * Real.exp δ / δ ^ 3 -
              (2 * δ ^ 2 - δ - 2) / δ ^ 3)
        = θ₁ ^ 2 * θ₂ ^ 2 *
            ((2 * δ ^ 2 + δ - 2) * (Real.exp (-θ₁) * Real.exp δ) -
              (2 * δ ^ 2 - δ - 2) * Real.exp (-θ₁)) /
            ((1 + θ₁) * (1 + θ₂) * δ ^ 3) := by
          rw [← sub_div, div_mul_div_comm]; ring
      _ = -(θ₁ ^ 2 * θ₂ ^ 2 * Real.exp (-θ₂) *
            ((2 - δ - 2 * δ ^ 2) + Real.exp (-δ) * (2 * δ ^ 2 - 2 - δ))) /
            ((1 + θ₁) * (1 + θ₂) * δ ^ 3) := by rw [hexp1, hexp2]; ring

/-- For `0 < θ₁` and `0 < θ₂`, `convSumPDF (lindleyIndepJointPDF θ₁ θ₂) 1` is strictly positive. -/
theorem convSumPDF_lindleyIndep_one_pos {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 < convSumPDF (lindleyIndepJointPDF θ₁ θ₂) 1 := by
  rw [show lindleyIndepJointPDF θ₁ θ₂ = fun p ↦ lindleyPDFReal θ₁ p.1 * lindleyPDFReal θ₂ p.2
    from funext (lindleyIndepJointPDF_def θ₁ θ₂), convSumPDF_prod _ _ zero_lt_one]
  refine setIntegral_Ioo_pos_of_continuousOn (fun y hy ↦ ?_) ?_
  · rw [lindleyPDFReal_of_pos θ₁ (sub_pos.mpr hy.2), lindleyPDFReal_of_pos θ₂ hy.1]
    have h1y : 0 < 1 + (1 - y) := by linarith [hy.2]
    have h2y : 0 < 1 + y := by linarith [hy.1]
    positivity
  · have hcongr : Set.EqOn
        (fun y ↦ lindleyPDFReal θ₁ (1 - y) * lindleyPDFReal θ₂ y)
        (fun y ↦ (θ₁ ^ 2 * (2 - y) * Real.exp (-θ₁ * (1 - y)) / (1 + θ₁)) *
          (θ₂ ^ 2 * (1 + y) * Real.exp (-θ₂ * y) / (1 + θ₂))) (Set.Ioo 0 1) := by
      intro y hy
      dsimp only
      rw [lindleyPDFReal_of_pos θ₁ (sub_pos.mpr hy.2), lindleyPDFReal_of_pos θ₂ hy.1]
      ring
    exact ((by fun_prop : Continuous fun y : ℝ ↦
      (θ₁ ^ 2 * (2 - y) * Real.exp (-θ₁ * (1 - y)) / (1 + θ₁)) *
        (θ₂ ^ 2 * (1 + y) * Real.exp (-θ₂ * y) / (1 + θ₂))).intervalIntegrable 0 1).congr_ae
      (by rw [Set.uIoc_of_le zero_le_one]
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with y hy hy1
          exact (hcongr ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).symm)

private lemma dist4Denom_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    (2 - δ - 2 * δ ^ 2) + Real.exp (-δ) * (2 * δ ^ 2 - 2 - δ) ≠ 0 := by
  obtain ⟨⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩, hsub⟩ := surjective_rate_sub δ
  dsimp at hsub
  have hne : θ₁ ≠ θ₂ := sub_ne_zero.mp (hsub.symm ▸ hδ)
  have hpos := convSumPDF_lindleyIndep_one_pos hθ₁ hθ₂
  rw [convSumPDF_lindleyIndep_one, ite_eq_right hne, hsub] at hpos
  intro h0
  rw [h0, mul_zero, neg_zero, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- Closed-form core expression of Distribution 4 (`\label{eq:LLU2}`):
`(6 / 13) * (2 - u) * (1 + u)` for `δ = 0`, and
`δ ^ 3 * exp(-δ * u) * (u - 2) * (1 + u) / ((2 - δ - 2 * δ ^ 2) + exp(-δ) * (2 * δ ^ 2 - 2 - δ))`
for `δ ≠ 0`. -/
def dist4CorePDF (δ u : ℝ) : ℝ :=
  if δ = 0 then (6 / 13) * (2 - u) * (1 + u)
  else δ ^ 3 * Real.exp (-δ * u) * (u - 2) * (1 + u) /
    ((2 - δ - 2 * δ ^ 2) + Real.exp (-δ) * (2 * δ ^ 2 - 2 - δ))

/-- Definitional unfolding of `dist4CorePDF`. -/
theorem dist4CorePDF_def (δ u : ℝ) :
    dist4CorePDF δ u =
      if δ = 0 then (6 / 13) * (2 - u) * (1 + u)
      else δ ^ 3 * Real.exp (-δ * u) * (u - 2) * (1 + u) /
        ((2 - δ - 2 * δ ^ 2) + Real.exp (-δ) * (2 * δ ^ 2 - 2 - δ)) := (rfl)

/-- At `δ = 0`, `dist4CorePDF 0 u` evaluates to `(6 / 13) * (2 - u) * (1 + u)`. -/
@[simp, grind =] theorem dist4CorePDF_zero (u : ℝ) :
    dist4CorePDF 0 u = (6 / 13) * (2 - u) * (1 + u) := by
  simp [dist4CorePDF_def]

/-- Real-valued probability density function of Distribution 4 (`\label{eq:LLU2}`) on `(0, 1)`,
extended by `0` outside `(0, 1)`. -/
def dist4PDFReal (δ u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then dist4CorePDF δ u else 0

/-- Definitional unfolding of `dist4PDFReal`. -/
theorem dist4PDFReal_def (δ u : ℝ) :
    dist4PDFReal δ u = if u ∈ Set.Ioo (0 : ℝ) 1 then dist4CorePDF δ u else 0 := (rfl)

/-- `dist4PDFReal` vanishes outside `Set.Ioo 0 1`. -/
@[simp, grind =] theorem dist4PDFReal_of_notMem_Ioo {δ u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    dist4PDFReal δ u = 0 := by
  rw [dist4PDFReal_def, ite_eq_right hu]

/-- Evaluation of `dist4PDFReal` on `Set.Ioo 0 1`. -/
theorem dist4PDFReal_of_mem_Ioo {δ u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    dist4PDFReal δ u = dist4CorePDF δ u := by
  rw [dist4PDFReal_def, ite_eq_left hu]

/-- `ℝ≥0∞`-valued probability density function of Distribution 4. -/
def dist4PDF (δ u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (dist4PDFReal δ u)

/-- Definitional unfolding of `dist4PDF`. -/
theorem dist4PDF_def (δ u : ℝ) : dist4PDF δ u = ENNReal.ofReal (dist4PDFReal δ u) := (rfl)

/-- Probability measure on `ℝ` supported on `(0, 1)` for Distribution 4 with parameter `δ ∈ ℝ`. -/
def dist4Measure (δ : ℝ) : Measure ℝ := volume.withDensity (dist4PDF δ)

/-- Definitional unfolding of `dist4Measure`. -/
theorem dist4Measure_def (δ : ℝ) : dist4Measure δ = volume.withDensity (dist4PDF δ) := (rfl)

/-- For `0 < θ₁` and `0 < θ₂`, the unit conditional convolution density of independent
`Lindley(θ₁)` and `Lindley(θ₂)` random variables equals `dist4PDFReal (θ₁ - θ₂)`
(`\label{eq:LLU2}`). -/
theorem condUnitPDF_lindleyIndep {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    condUnitPDF (lindleyIndepJointPDF θ₁ θ₂) = dist4PDFReal (θ₁ - θ₂) := by
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [dist4PDFReal_of_mem_Ioo hu]
    by_cases h : θ₁ = θ₂
    · subst h
      have heq : lindleyIndepJointPDF θ₁ θ₁ = lindleySameJointPDF θ₁ := funext fun _ ↦ rfl
      rw [heq, sub_self, dist4CorePDF_zero, condUnitPDF_lindleySame hθ₁, dist3PDFReal_of_mem_Ioo hu]
    · rw [condUnitPDF_of_mem_Ioo _ hu, lindleyIndepJointPDF_def, convSumPDF_lindleyIndep_one,
        ite_eq_right h, dist4CorePDF_def]
      set δ : ℝ := θ₁ - θ₂
      have hδ : δ ≠ 0 := sub_ne_zero.mpr h
      rw [ite_eq_right hδ, lindleyPDFReal_of_pos θ₁ hu.1,
        lindleyPDFReal_of_pos θ₂ (sub_pos.mpr hu.2)]
      have hexp : Real.exp (-θ₁ * u) * Real.exp (-θ₂ * (1 - u)) =
          Real.exp (-θ₂) * Real.exp (-δ * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ]; ring
      have hexpne : Real.exp (-θ₂) ≠ 0 := (Real.exp_pos _).ne'
      have h1θ₁ : 1 + θ₁ ≠ 0 := by positivity
      have h1θ₂ : 1 + θ₂ ≠ 0 := by positivity
      have hden : (2 - δ - 2 * δ ^ 2) + Real.exp (-δ) * (2 * δ ^ 2 - 2 - δ) ≠ 0 :=
        dist4Denom_ne_zero hδ
      have hnum : (θ₁ ^ 2 * (1 + u) * Real.exp (-θ₁ * u) / (1 + θ₁)) *
            (θ₂ ^ 2 * (1 + (1 - u)) * Real.exp (-θ₂ * (1 - u)) / (1 + θ₂)) =
          -(θ₁ ^ 2 * θ₂ ^ 2 * Real.exp (-θ₂) * Real.exp (-δ * u) * (u - 2) * (1 + u)) /
            ((1 + θ₁) * (1 + θ₂)) := by
        calc (θ₁ ^ 2 * (1 + u) * Real.exp (-θ₁ * u) / (1 + θ₁)) *
                (θ₂ ^ 2 * (1 + (1 - u)) * Real.exp (-θ₂ * (1 - u)) / (1 + θ₂))
            = -(θ₁ ^ 2 * θ₂ ^ 2 * (Real.exp (-θ₁ * u) * Real.exp (-θ₂ * (1 - u))) *
                (u - 2) * (1 + u)) / ((1 + θ₁) * (1 + θ₂)) := by rw [div_mul_div_comm]; ring
          _ = -(θ₁ ^ 2 * θ₂ ^ 2 * Real.exp (-θ₂) * Real.exp (-δ * u) * (u - 2) * (1 + u)) /
                ((1 + θ₁) * (1 + θ₂)) := by rw [hexp]; ring
      rw [hnum]
      field_simp [hθ₁.ne', hθ₂.ne', hexpne, h1θ₁, h1θ₂, hδ, hden]
  · rw [condUnitPDF_of_notMem_Ioo _ hu, dist4PDFReal_of_notMem_Ioo hu]

/-- For `0 < θ₁` and `0 < θ₂`, conditioning independent `Lindley(θ₁)` and `Lindley(θ₂)` random
variables on `X + Y = 1` yields `dist4Measure (θ₁ - θ₂)`. -/
theorem condUnitMeasure_lindleyIndep {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    condUnitMeasure (lindleyIndepJointPDF θ₁ θ₂) = dist4Measure (θ₁ - θ₂) := by
  rw [condUnitMeasure_def, dist4Measure_def, condUnitPDF_lindleyIndep hθ₁ hθ₂]; rfl

/-- For every `δ : ℝ`, `dist4Measure δ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dist4Measure (δ : ℝ) : IsProbabilityMeasure (dist4Measure δ) := by
  obtain ⟨⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩, rfl⟩ := surjective_rate_sub δ
  dsimp only
  rw [← condUnitMeasure_lindleyIndep hθ₁ hθ₂]
  exact isProbabilityMeasure_condUnitMeasure
    (fun u _ ↦ mul_nonneg (lindleyPDFReal_nonneg hθ₁ u) (lindleyPDFReal_nonneg hθ₂ (1 - u)))
    (convSumPDF_lindleyIndep_one_pos hθ₁ hθ₂)

/-- At `δ = 0`, `dist4Measure 0` reduces to `dist3Measure`. -/
@[simp] theorem dist4Measure_zero : dist4Measure 0 = dist3Measure := by
  have h := condUnitMeasure_lindleyIndep zero_lt_one zero_lt_one
  have heq : lindleyIndepJointPDF 1 1 = lindleySameJointPDF 1 := funext fun _ ↦ rfl
  rw [sub_self, heq, condUnitMeasure_lindleySame zero_lt_one] at h
  exact h.symm

end Distribution4

/-! ### Section 3.2, Distribution 5: Exponential and Lindley with Common Parameter -/

section Distribution5

/-- Joint probability density function of independent `Exp(θ)` and `Lindley(θ)` random variables
on `ℝ × ℝ`. -/
def expLindleySameJointPDF (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  exponentialPDFReal θ p.1 * lindleyPDFReal θ p.2

/-- Definitional unfolding of `expLindleySameJointPDF`. -/
theorem expLindleySameJointPDF_def (θ : ℝ) (p : ℝ × ℝ) :
    expLindleySameJointPDF θ p = exponentialPDFReal θ p.1 * lindleyPDFReal θ p.2 := (rfl)

/-- Convolution sum density at `z = 1` for independent `Exp(θ)` and `Lindley(θ)` random
variables: `(3 / 2) * θ ^ 3 * exp(-θ) / (1 + θ)`. -/
theorem convSumPDF_expLindleySame_one (θ : ℝ) :
    convSumPDF (expLindleySameJointPDF θ) 1 =
      (3 / 2) * θ ^ 3 * Real.exp (-θ) / (1 + θ) := by
  rw [show expLindleySameJointPDF θ = fun p ↦ exponentialPDFReal θ p.1 * lindleyPDFReal θ p.2
    from funext (expLindleySameJointPDF_def θ), convSumPDF_prod _ _ zero_lt_one]
  have hcongr : ∫ y in (0 : ℝ)..1, exponentialPDFReal θ (1 - y) * lindleyPDFReal θ y =
      ∫ y in (0 : ℝ)..1, (θ ^ 3 * Real.exp (-θ) / (1 + θ)) * (1 + y) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hy
    rw [exponentialPDFReal_of_nonneg' (sub_nonneg.mpr hy.2), lindleyPDFReal_of_pos θ hy.1]
    have hexp : Real.exp (-(θ * (1 - y))) * Real.exp (-θ * y) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (θ * Real.exp (-(θ * (1 - y)))) * (θ ^ 2 * (1 + y) * Real.exp (-θ * y) / (1 + θ))
        = (θ ^ 3 * (Real.exp (-(θ * (1 - y))) * Real.exp (-θ * y)) / (1 + θ)) * (1 + y) := by
          ring
      _ = (θ ^ 3 * Real.exp (-θ) / (1 + θ)) * (1 + y) := by rw [hexp]
  rw [hcongr, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun y ↦ y + y ^ 2 / 2
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 + y) y := fun y _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) y y := by
      convert ((hasDerivAt_pow 2 y).div_const (2 : ℝ)) using 1; ring
    exact (hasDerivAt_id' y).add hd
  have hint : IntervalIntegrable (fun y : ℝ ↦ 1 + y) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦ 1 + y).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; norm_num; ring

/-- For `0 < θ`, `convSumPDF (expLindleySameJointPDF θ) 1` is strictly positive. -/
theorem convSumPDF_expLindleySame_one_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < convSumPDF (expLindleySameJointPDF θ) 1 := by
  rw [convSumPDF_expLindleySame_one]; positivity

/-- Linear core density `(2 / 3) * (2 - u)` of Distribution 5 (`\label{eq:EL1}`). -/
def dist5CorePDF (u : ℝ) : ℝ := (2 / 3) * (2 - u)

/-- Definitional unfolding of `dist5CorePDF`. -/
theorem dist5CorePDF_def (u : ℝ) : dist5CorePDF u = (2 / 3) * (2 - u) := (rfl)

/-- Real-valued probability density function of Distribution 5 (`\label{eq:EL1}`) on `(0, 1)`,
extended by `0` outside `(0, 1)`. -/
def dist5PDFReal (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then dist5CorePDF u else 0

/-- Definitional unfolding of `dist5PDFReal`. -/
theorem dist5PDFReal_def (u : ℝ) :
    dist5PDFReal u = if u ∈ Set.Ioo (0 : ℝ) 1 then dist5CorePDF u else 0 := (rfl)

/-- `dist5PDFReal` vanishes outside `Set.Ioo 0 1`. -/
@[simp, grind =] theorem dist5PDFReal_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    dist5PDFReal u = 0 := by
  rw [dist5PDFReal_def, ite_eq_right hu]

/-- Evaluation of `dist5PDFReal` on `Set.Ioo 0 1`. -/
theorem dist5PDFReal_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    dist5PDFReal u = dist5CorePDF u := by
  rw [dist5PDFReal_def, ite_eq_left hu]

/-- `ℝ≥0∞`-valued probability density function of Distribution 5. -/
def dist5PDF (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (dist5PDFReal u)

/-- Definitional unfolding of `dist5PDF`. -/
theorem dist5PDF_def (u : ℝ) : dist5PDF u = ENNReal.ofReal (dist5PDFReal u) := (rfl)

/-- Probability measure on `ℝ` supported on `(0, 1)` for Distribution 5. -/
def dist5Measure : Measure ℝ := volume.withDensity dist5PDF

/-- Definitional unfolding of `dist5Measure`. -/
theorem dist5Measure_def : dist5Measure = volume.withDensity dist5PDF := (rfl)

/-- For `0 < θ`, the unit conditional convolution density of independent `Exp(θ)` and
`Lindley(θ)` random variables equals `dist5PDFReal` (`\label{eq:EL1}`). -/
theorem condUnitPDF_expLindleySame {θ : ℝ} (hθ : 0 < θ) :
    condUnitPDF (expLindleySameJointPDF θ) = dist5PDFReal := by
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [condUnitPDF_of_mem_Ioo _ hu, dist5PDFReal_of_mem_Ioo hu, dist5CorePDF_def,
      expLindleySameJointPDF_def, convSumPDF_expLindleySame_one,
      exponentialPDFReal_of_nonneg' hu.1.le, lindleyPDFReal_of_pos θ (sub_pos.mpr hu.2)]
    have hexp : Real.exp (-(θ * u)) * Real.exp (-θ * (1 - u)) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexpne : Real.exp (-θ) ≠ 0 := (Real.exp_pos _).ne'
    have h1θ : 1 + θ ≠ 0 := by positivity
    have hnum : (θ * Real.exp (-(θ * u))) *
          (θ ^ 2 * (1 + (1 - u)) * Real.exp (-θ * (1 - u)) / (1 + θ)) =
        θ ^ 3 * Real.exp (-θ) * (2 - u) / (1 + θ) := by
      calc (θ * Real.exp (-(θ * u))) *
              (θ ^ 2 * (1 + (1 - u)) * Real.exp (-θ * (1 - u)) / (1 + θ))
          = θ ^ 3 * (Real.exp (-(θ * u)) * Real.exp (-θ * (1 - u))) * (2 - u) / (1 + θ) := by
            ring
        _ = θ ^ 3 * Real.exp (-θ) * (2 - u) / (1 + θ) := by rw [hexp]
    rw [hnum]; field_simp [hθ.ne', hexpne, h1θ]
  · rw [condUnitPDF_of_notMem_Ioo _ hu, dist5PDFReal_of_notMem_Ioo hu]

/-- For `0 < θ`, conditioning independent `Exp(θ)` and `Lindley(θ)` random variables on
`X + Y = 1` yields `dist5Measure`. -/
theorem condUnitMeasure_expLindleySame {θ : ℝ} (hθ : 0 < θ) :
    condUnitMeasure (expLindleySameJointPDF θ) = dist5Measure := by
  rw [condUnitMeasure_def, dist5Measure_def, condUnitPDF_expLindleySame hθ]; rfl

/-- `dist5Measure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dist5Measure : IsProbabilityMeasure dist5Measure := by
  rw [← condUnitMeasure_expLindleySame zero_lt_one]
  exact isProbabilityMeasure_condUnitMeasure
    (fun u _ ↦ mul_nonneg (exponentialPDFReal_nonneg zero_lt_one u)
      (lindleyPDFReal_nonneg zero_lt_one (1 - u)))
    (convSumPDF_expLindleySame_one_pos zero_lt_one)

/-- `dist5CorePDF` is strictly decreasing on `ℝ`. -/
theorem strictAnti_dist5CorePDF : StrictAnti dist5CorePDF := fun u v huv ↦ by
  rw [dist5CorePDF_def, dist5CorePDF_def]; linarith

/-- Left endpoint value `dist5CorePDF 0 = 4 / 3`. -/
@[simp, grind =] theorem dist5CorePDF_zero : dist5CorePDF 0 = 4 / 3 := by
  rw [dist5CorePDF_def]; norm_num

/-- Right endpoint value `dist5CorePDF 1 = 2 / 3`. -/
@[simp, grind =] theorem dist5CorePDF_one : dist5CorePDF 1 = 2 / 3 := by
  rw [dist5CorePDF_def]; norm_num

end Distribution5

/-! ### Section 3.2, Distribution 6: Independent Exponential and Lindley Variables -/

section Distribution6

/-- Joint probability density function of independent `Exp(θ₁)` and `Lindley(θ₂)` random
variables on `ℝ × ℝ`. -/
def expLindleyIndepJointPDF (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  exponentialPDFReal θ₁ p.1 * lindleyPDFReal θ₂ p.2

/-- Definitional unfolding of `expLindleyIndepJointPDF`. -/
theorem expLindleyIndepJointPDF_def (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    expLindleyIndepJointPDF θ₁ θ₂ p = exponentialPDFReal θ₁ p.1 * lindleyPDFReal θ₂ p.2 := (rfl)

/-- Closed-form convolution sum density at `z = 1` for independent `Exp(θ₁)` and `Lindley(θ₂)`
random variables with `δ = θ₁ - θ₂`. -/
theorem convSumPDF_expLindleyIndep_one (θ₁ θ₂ : ℝ) :
    convSumPDF (expLindleyIndepJointPDF θ₁ θ₂) 1 =
      if θ₁ = θ₂ then (3 / 2) * θ₁ ^ 3 * Real.exp (-θ₁) / (1 + θ₁)
      else
        θ₁ * θ₂ ^ 2 * Real.exp (-θ₁) *
          (1 - (θ₁ - θ₂) + (2 * (θ₁ - θ₂) - 1) * Real.exp (θ₁ - θ₂)) /
          ((1 + θ₂) * (θ₁ - θ₂) ^ 2) := by
  split_ifs with h
  · subst h
    have heq : expLindleyIndepJointPDF θ₁ θ₁ = expLindleySameJointPDF θ₁ := funext fun _ ↦ rfl
    rw [heq, convSumPDF_expLindleySame_one]
  · rw [show expLindleyIndepJointPDF θ₁ θ₂ =
      fun p ↦ exponentialPDFReal θ₁ p.1 * lindleyPDFReal θ₂ p.2
      from funext (expLindleyIndepJointPDF_def θ₁ θ₂), convSumPDF_prod _ _ zero_lt_one]
    set δ : ℝ := θ₁ - θ₂
    have hδ : δ ≠ 0 := sub_ne_zero.mpr h
    have hcongr : ∫ y in (0 : ℝ)..1, exponentialPDFReal θ₁ (1 - y) * lindleyPDFReal θ₂ y =
        ∫ y in (0 : ℝ)..1,
          (θ₁ * θ₂ ^ 2 * Real.exp (-θ₁) / (1 + θ₂)) * ((1 + y) * Real.exp (δ * y)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hy
      rw [exponentialPDFReal_of_nonneg' (sub_nonneg.mpr hy.2), lindleyPDFReal_of_pos θ₂ hy.1]
      have hexp : Real.exp (-(θ₁ * (1 - y))) * Real.exp (-θ₂ * y) =
          Real.exp (-θ₁) * Real.exp (δ * y) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ]; ring
      calc (θ₁ * Real.exp (-(θ₁ * (1 - y)))) *
              (θ₂ ^ 2 * (1 + y) * Real.exp (-θ₂ * y) / (1 + θ₂))
          = (θ₁ * θ₂ ^ 2 * (Real.exp (-(θ₁ * (1 - y))) * Real.exp (-θ₂ * y)) / (1 + θ₂)) *
              (1 + y) := by ring
        _ = (θ₁ * θ₂ ^ 2 * Real.exp (-θ₁) / (1 + θ₂)) * ((1 + y) * Real.exp (δ * y)) := by
          rw [hexp]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun y ↦ (δ - 1 + δ * y) * Real.exp (δ * y) / δ ^ 2
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 + y) * Real.exp (δ * y)) y :=
      fun y _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ δ - 1 + δ * s) δ y := by
          simpa using ((hasDerivAt_id' y).const_mul δ).const_add (δ - 1)
        have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (δ * s)) (δ * Real.exp (δ * y)) y := by
          convert ((hasDerivAt_id' y).const_mul δ).exp using 1; ring
        convert ((hd1.mul hd2).div_const (δ ^ 2)) using 1
        field_simp [hδ]; ring
    have hint : IntervalIntegrable (fun y : ℝ ↦ (1 + y) * Real.exp (δ * y)) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ (1 + y) * Real.exp (δ * y)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    rw [mul_one, mul_zero, Real.exp_zero, add_zero]
    field_simp [hδ]; ring

/-- For `0 < θ₁` and `0 < θ₂`, `convSumPDF (expLindleyIndepJointPDF θ₁ θ₂) 1` is strictly
positive. -/
theorem convSumPDF_expLindleyIndep_one_pos {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 < convSumPDF (expLindleyIndepJointPDF θ₁ θ₂) 1 := by
  rw [show expLindleyIndepJointPDF θ₁ θ₂ =
    fun p ↦ exponentialPDFReal θ₁ p.1 * lindleyPDFReal θ₂ p.2
    from funext (expLindleyIndepJointPDF_def θ₁ θ₂), convSumPDF_prod _ _ zero_lt_one]
  refine setIntegral_Ioo_pos_of_continuousOn (fun y hy ↦ ?_) ?_
  · rw [exponentialPDFReal_of_nonneg' (sub_nonneg.mpr hy.2.le), lindleyPDFReal_of_pos θ₂ hy.1]
    have h1y : 0 < 1 + y := by linarith [hy.1]
    positivity
  · have hcongr : Set.EqOn
        (fun y ↦ exponentialPDFReal θ₁ (1 - y) * lindleyPDFReal θ₂ y)
        (fun y ↦ (θ₁ * Real.exp (-(θ₁ * (1 - y)))) *
          (θ₂ ^ 2 * (1 + y) * Real.exp (-θ₂ * y) / (1 + θ₂))) (Set.Ioo 0 1) := by
      intro y hy
      dsimp only
      rw [exponentialPDFReal_of_nonneg' (sub_nonneg.mpr hy.2.le), lindleyPDFReal_of_pos θ₂ hy.1]
    exact ((by fun_prop : Continuous fun y : ℝ ↦
      (θ₁ * Real.exp (-(θ₁ * (1 - y)))) *
        (θ₂ ^ 2 * (1 + y) * Real.exp (-θ₂ * y) / (1 + θ₂))).intervalIntegrable 0 1).congr_ae
      (by rw [Set.uIoc_of_le zero_le_one]
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with y hy hy1
          exact (hcongr ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩).symm)

private lemma dist6Denom_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    1 - δ + (2 * δ - 1) * Real.exp δ ≠ 0 := by
  obtain ⟨⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩, hsub⟩ := surjective_rate_sub δ
  dsimp at hsub
  have hne : θ₁ ≠ θ₂ := sub_ne_zero.mp (hsub.symm ▸ hδ)
  have hpos := convSumPDF_expLindleyIndep_one_pos hθ₁ hθ₂
  rw [convSumPDF_expLindleyIndep_one, ite_eq_right hne, hsub] at hpos
  intro h0
  rw [h0, mul_zero, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- Closed-form core expression of Distribution 6 (`\label{EL2}`):
`(2 / 3) * (2 - u)` for `δ = 0`, and
`δ ^ 2 * exp(δ * (1 - u)) * (2 - u) / (1 - δ + (2 * δ - 1) * exp(δ))` for `δ ≠ 0`. -/
def dist6CorePDF (δ u : ℝ) : ℝ :=
  if δ = 0 then (2 / 3) * (2 - u)
  else δ ^ 2 * Real.exp (δ * (1 - u)) * (2 - u) / (1 - δ + (2 * δ - 1) * Real.exp δ)

/-- Definitional unfolding of `dist6CorePDF`. -/
theorem dist6CorePDF_def (δ u : ℝ) :
    dist6CorePDF δ u =
      if δ = 0 then (2 / 3) * (2 - u)
      else δ ^ 2 * Real.exp (δ * (1 - u)) * (2 - u) / (1 - δ + (2 * δ - 1) * Real.exp δ) :=
  (rfl)

/-- At `δ = 0`, `dist6CorePDF 0 u` evaluates to `(2 / 3) * (2 - u)`. -/
@[simp, grind =] theorem dist6CorePDF_zero (u : ℝ) : dist6CorePDF 0 u = (2 / 3) * (2 - u) := by
  simp [dist6CorePDF_def]

/-- Real-valued probability density function of Distribution 6 (`\label{EL2}`) on `(0, 1)`,
extended by `0` outside `(0, 1)`. -/
def dist6PDFReal (δ u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then dist6CorePDF δ u else 0

/-- Definitional unfolding of `dist6PDFReal`. -/
theorem dist6PDFReal_def (δ u : ℝ) :
    dist6PDFReal δ u = if u ∈ Set.Ioo (0 : ℝ) 1 then dist6CorePDF δ u else 0 := (rfl)

/-- `dist6PDFReal` vanishes outside `Set.Ioo 0 1`. -/
@[simp, grind =] theorem dist6PDFReal_of_notMem_Ioo {δ u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    dist6PDFReal δ u = 0 := by
  rw [dist6PDFReal_def, ite_eq_right hu]

/-- Evaluation of `dist6PDFReal` on `Set.Ioo 0 1`. -/
theorem dist6PDFReal_of_mem_Ioo {δ u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    dist6PDFReal δ u = dist6CorePDF δ u := by
  rw [dist6PDFReal_def, ite_eq_left hu]

/-- `ℝ≥0∞`-valued probability density function of Distribution 6. -/
def dist6PDF (δ u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (dist6PDFReal δ u)

/-- Definitional unfolding of `dist6PDF`. -/
theorem dist6PDF_def (δ u : ℝ) : dist6PDF δ u = ENNReal.ofReal (dist6PDFReal δ u) := (rfl)

/-- Probability measure on `ℝ` supported on `(0, 1)` for Distribution 6 with parameter `δ ∈ ℝ`. -/
def dist6Measure (δ : ℝ) : Measure ℝ := volume.withDensity (dist6PDF δ)

/-- Definitional unfolding of `dist6Measure`. -/
theorem dist6Measure_def (δ : ℝ) : dist6Measure δ = volume.withDensity (dist6PDF δ) := (rfl)

/-- For `0 < θ₁` and `0 < θ₂`, the unit conditional convolution density of independent `Exp(θ₁)`
and `Lindley(θ₂)` random variables equals `dist6PDFReal (θ₁ - θ₂)` (`\label{EL2}`). -/
theorem condUnitPDF_expLindleyIndep {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    condUnitPDF (expLindleyIndepJointPDF θ₁ θ₂) = dist6PDFReal (θ₁ - θ₂) := by
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [dist6PDFReal_of_mem_Ioo hu]
    by_cases h : θ₁ = θ₂
    · subst h
      have heq : expLindleyIndepJointPDF θ₁ θ₁ = expLindleySameJointPDF θ₁ := funext fun _ ↦ rfl
      rw [heq, sub_self, dist6CorePDF_zero, condUnitPDF_expLindleySame hθ₁,
        dist5PDFReal_of_mem_Ioo hu, dist5CorePDF_def]
    · rw [condUnitPDF_of_mem_Ioo _ hu, expLindleyIndepJointPDF_def, convSumPDF_expLindleyIndep_one,
        ite_eq_right h, dist6CorePDF_def]
      set δ : ℝ := θ₁ - θ₂
      have hδ : δ ≠ 0 := sub_ne_zero.mpr h
      rw [ite_eq_right hδ, exponentialPDFReal_of_nonneg' hu.1.le,
        lindleyPDFReal_of_pos θ₂ (sub_pos.mpr hu.2)]
      have hexp : Real.exp (-(θ₁ * u)) * Real.exp (-θ₂ * (1 - u)) =
          Real.exp (-θ₁) * Real.exp (δ * (1 - u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ]; ring
      have hexpne : Real.exp (-θ₁) ≠ 0 := (Real.exp_pos _).ne'
      have h1θ₂ : 1 + θ₂ ≠ 0 := by positivity
      have hden : 1 - δ + (2 * δ - 1) * Real.exp δ ≠ 0 := dist6Denom_ne_zero hδ
      have hnum : (θ₁ * Real.exp (-(θ₁ * u))) *
            (θ₂ ^ 2 * (1 + (1 - u)) * Real.exp (-θ₂ * (1 - u)) / (1 + θ₂)) =
          θ₁ * θ₂ ^ 2 * Real.exp (-θ₁) * Real.exp (δ * (1 - u)) * (2 - u) / (1 + θ₂) := by
        calc (θ₁ * Real.exp (-(θ₁ * u))) *
                (θ₂ ^ 2 * (1 + (1 - u)) * Real.exp (-θ₂ * (1 - u)) / (1 + θ₂))
            = θ₁ * θ₂ ^ 2 * (Real.exp (-(θ₁ * u)) * Real.exp (-θ₂ * (1 - u))) * (2 - u) /
                (1 + θ₂) := by ring
          _ = θ₁ * θ₂ ^ 2 * Real.exp (-θ₁) * Real.exp (δ * (1 - u)) * (2 - u) / (1 + θ₂) := by
            rw [hexp]; ring
      rw [hnum]
      field_simp [hθ₁.ne', hθ₂.ne', hexpne, h1θ₂, hδ, hden]
  · rw [condUnitPDF_of_notMem_Ioo _ hu, dist6PDFReal_of_notMem_Ioo hu]

/-- For `0 < θ₁` and `0 < θ₂`, conditioning independent `Exp(θ₁)` and `Lindley(θ₂)` random
variables on `X + Y = 1` yields `dist6Measure (θ₁ - θ₂)`. -/
theorem condUnitMeasure_expLindleyIndep {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    condUnitMeasure (expLindleyIndepJointPDF θ₁ θ₂) = dist6Measure (θ₁ - θ₂) := by
  rw [condUnitMeasure_def, dist6Measure_def, condUnitPDF_expLindleyIndep hθ₁ hθ₂]; rfl

/-- For every `δ : ℝ`, `dist6Measure δ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dist6Measure (δ : ℝ) : IsProbabilityMeasure (dist6Measure δ) := by
  obtain ⟨⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩, rfl⟩ := surjective_rate_sub δ
  dsimp only
  rw [← condUnitMeasure_expLindleyIndep hθ₁ hθ₂]
  exact isProbabilityMeasure_condUnitMeasure
    (fun u _ ↦ mul_nonneg (exponentialPDFReal_nonneg hθ₁ u) (lindleyPDFReal_nonneg hθ₂ (1 - u)))
    (convSumPDF_expLindleyIndep_one_pos hθ₁ hθ₂)

/-- At `δ = 0`, `dist6Measure 0` reduces to `dist5Measure`. -/
@[simp] theorem dist6Measure_zero : dist6Measure 0 = dist5Measure := by
  have h := condUnitMeasure_expLindleyIndep zero_lt_one zero_lt_one
  have heq : expLindleyIndepJointPDF 1 1 = expLindleySameJointPDF 1 := funext fun _ ↦ rfl
  rw [sub_self, heq, condUnitMeasure_expLindleySame zero_lt_one] at h
  exact h.symm

end Distribution6

/-! ### Section 3.2, Distribution 7: Independent Exponential and Gamma Variables -/

section Distribution7

/-- Joint probability density function of independent `Exp(θ)` and `Gamma(β, α)` (shape `β`,
rate `α`) random variables on `ℝ × ℝ`. -/
def expGammaJointPDF (θ α β : ℝ) (p : ℝ × ℝ) : ℝ :=
  exponentialPDFReal θ p.1 * gammaPDFReal β α p.2

/-- Definitional unfolding of `expGammaJointPDF`. -/
theorem expGammaJointPDF_def (θ α β : ℝ) (p : ℝ × ℝ) :
    expGammaJointPDF θ α β p = exponentialPDFReal θ p.1 * gammaPDFReal β α p.2 := (rfl)

/-- General integral formula for `convSumPDF (expGammaJointPDF θ α β) 1` valid for all `0 < θ`,
`0 < α`, and `0 < β`. -/
theorem convSumPDF_expGamma_one_eq_integral {θ α β : ℝ} (_hθ : 0 < θ) (_hα : 0 < α)
    (_hβ : 0 < β) :
    convSumPDF (expGammaJointPDF θ α β) 1 =
      (θ * α ^ β * Real.exp (-θ) / Real.Gamma β) *
        ∫ y in (0 : ℝ)..1, y ^ (β - 1) * Real.exp (-(α - θ) * y) := by
  rw [show expGammaJointPDF θ α β = fun p ↦ exponentialPDFReal θ p.1 * gammaPDFReal β α p.2
    from funext (expGammaJointPDF_def θ α β), convSumPDF_prod _ _ zero_lt_one]
  have hcongr : ∫ y in (0 : ℝ)..1, exponentialPDFReal θ (1 - y) * gammaPDFReal β α y =
      ∫ y in (0 : ℝ)..1,
        (θ * α ^ β * Real.exp (-θ) / Real.Gamma β) *
          (y ^ (β - 1) * Real.exp (-(α - θ) * y)) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hy
    rw [exponentialPDFReal_of_nonneg' (sub_nonneg.mpr hy.2),
      TauCeti.Probability.gammaPDFReal_of_nonneg hy.1.le]
    have hexp : Real.exp (-(θ * (1 - y))) * Real.exp (-(α * y)) =
        Real.exp (-θ) * Real.exp (-(α - θ) * y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (θ * Real.exp (-(θ * (1 - y)))) *
            (α ^ β / Real.Gamma β * y ^ (β - 1) * Real.exp (-(α * y)))
        = (θ * α ^ β * (Real.exp (-(θ * (1 - y))) * Real.exp (-(α * y))) / Real.Gamma β) *
            y ^ (β - 1) := by ring
      _ = (θ * α ^ β * Real.exp (-θ) / Real.Gamma β) *
            (y ^ (β - 1) * Real.exp (-(α - θ) * y)) := by rw [hexp]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- For all `0 < θ`, `0 < α`, and `0 < β`, `convSumPDF (expGammaJointPDF θ α β) 1` is strictly
positive. -/
theorem convSumPDF_expGamma_one_pos {θ α β : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hβ : 0 < β) :
    0 < convSumPDF (expGammaJointPDF θ α β) 1 := by
  rw [convSumPDF_expGamma_one_eq_integral hθ hα hβ]
  have hpref : 0 < θ * α ^ β * Real.exp (-θ) / Real.Gamma β := by
    have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    positivity
  refine mul_pos hpref ?_
  have hintOn : IntegrableOn (fun y : ℝ ↦ y ^ (β - 1) * Real.exp (-(α - θ) * y))
      (Set.Ioc 0 1) volume := by
    have hbase := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by linarith : (-1 : ℝ) < β - 1)).1
    have hbound : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 1)),
        ‖Real.exp (-(α - θ) * y)‖ ≤ Real.exp |α - θ| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc -(α - θ) * y ≤ |-(α - θ) * y| := le_abs_self _
        _ = |α - θ| * |y| := by rw [abs_mul, abs_neg]
        _ ≤ |α - θ| * 1 := mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) (abs_nonneg _)
        _ = |α - θ| := mul_one _
    have hmul : Integrable (fun y : ℝ ↦ Real.exp (-(α - θ) * y) * y ^ (β - 1))
        (volume.restrict (Set.Ioc 0 1)) :=
      hbase.bdd_mul (by fun_prop : Continuous fun y : ℝ ↦
        Real.exp (-(α - θ) * y)).aestronglyMeasurable hbound
    exact hmul.congr (ae_of_all _ fun y ↦ mul_comm _ _)
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (β - 1) * Real.exp (-(α - θ) * y)) volume 0 1 :=
    ⟨hintOn, by simp⟩
  refine setIntegral_Ioo_pos_of_continuousOn (fun y hy ↦ ?_) hint
  exact mul_pos (Real.rpow_pos_of_pos hy.1 _) (Real.exp_pos _)

/-- When `α = θ` (`0 < α`, `0 < β`), `convSumPDF (expGammaJointPDF α α β) 1` evaluates to
`α ^ (β + 1) * exp(-α) / Γ(β + 1)` (`\label{eq:egz}`, second branch). -/
theorem convSumPDF_expGamma_one_of_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    convSumPDF (expGammaJointPDF α α β) 1 =
      α ^ (β + 1) * Real.exp (-α) / Real.Gamma (β + 1) := by
  rw [convSumPDF_expGamma_one_eq_integral hα hα hβ]
  simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one]
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1)), Real.one_rpow,
    Real.zero_rpow (by linarith : β - 1 + 1 ≠ 0)]
  have hsub : β - 1 + 1 = β := by ring
  rw [hsub, sub_zero, Real.Gamma_add_one hβ.ne', Real.rpow_add_one hα.ne']
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp [hβ.ne', hG]

/-- When `θ < α` (`δ = α - θ > 0`, `0 < θ`, `0 < β`), `convSumPDF (expGammaJointPDF θ α β) 1`
evaluates to `θ * α ^ β * exp(-θ) * (Γ(β) - Γ(β, α - θ)) / (Γ(β) * (α - θ) ^ β)`
(`\label{eq:egz}`, first branch). -/
theorem convSumPDF_expGamma_one_of_lt {θ α β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hθα : θ < α) :
    convSumPDF (expGammaJointPDF θ α β) 1 =
      θ * α ^ β * Real.exp (-θ) * (Real.Gamma β - Real.upperIncompleteGamma β (α - θ)) /
        (Real.Gamma β * (α - θ) ^ β) := by
  have hα : 0 < α := hθ.trans hθα
  set δ : ℝ := α - θ
  have hδ : 0 < δ := sub_pos.mpr hθα
  rw [convSumPDF_expGamma_one_eq_integral hθ hα hβ]
  have hsub := intervalIntegral.integral_comp_mul_right
    (a := (0 : ℝ)) (b := 1) (c := δ) (fun v : ℝ ↦ v ^ (β - 1) * Real.exp (-v)) hδ.ne'
  rw [zero_mul, one_mul, smul_eq_mul, ← TauCeti.lowerIncompleteGamma_eq_integral hδ.le] at hsub
  have hcongr : ∫ y in (0 : ℝ)..1, y ^ (β - 1) * Real.exp (-δ * y) =
      δ ^ (-(β - 1)) * ∫ y in (0 : ℝ)..1, (y * δ) ^ (β - 1) * Real.exp (-(y * δ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hy
    rw [Real.mul_rpow hy.1.le hδ.le]
    have hpow : δ ^ (-(β - 1)) * (y ^ (β - 1) * δ ^ (β - 1)) = y ^ (β - 1) := by
      calc δ ^ (-(β - 1)) * (y ^ (β - 1) * δ ^ (β - 1))
          = y ^ (β - 1) * (δ ^ (-(β - 1)) * δ ^ (β - 1)) := by ring
        _ = y ^ (β - 1) * δ ^ (-(β - 1) + (β - 1)) := by rw [← Real.rpow_add hδ]
        _ = y ^ (β - 1) := by simp
    have hexp : Real.exp (-(y * δ)) = Real.exp (-δ * y) := by congr 1; ring
    calc y ^ (β - 1) * Real.exp (-δ * y)
        = (δ ^ (-(β - 1)) * (y ^ (β - 1) * δ ^ (β - 1))) * Real.exp (-(y * δ)) := by
          rw [hpow, hexp]
      _ = δ ^ (-(β - 1)) * (y ^ (β - 1) * δ ^ (β - 1) * Real.exp (-(y * δ))) := by ring
  have hint_eq : ∫ y in (0 : ℝ)..1, y ^ (β - 1) * Real.exp (-δ * y) =
      TauCeti.lowerIncompleteGamma β δ / δ ^ β := by
    rw [hcongr, hsub, ← mul_assoc]
    have hδpow : δ ^ (-(β - 1)) * δ⁻¹ = (δ ^ β)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hδ, ← Real.rpow_neg hδ.le]; congr 1; ring
    rw [hδpow, div_eq_mul_inv, mul_comm]
  have hlow : TauCeti.lowerIncompleteGamma β δ =
      Real.Gamma β - Real.upperIncompleteGamma β δ :=
    eq_sub_of_add_eq (Real.lowerIncompleteGamma_add_upperIncompleteGamma hβ δ)
  rw [hint_eq, hlow]
  ring

/-- Corrected core density of Distribution 7 (`\label{eq:egu}` with negative exponent
`exp(-δ * (1 - u))` for `δ > 0`, `β * (1 - u) ^ (β - 1)` for `δ = 0`, and the general Laplace
integral normalization for `δ < 0`). -/
def dist7CorePDF (β δ u : ℝ) : ℝ :=
  if δ = 0 then β * (1 - u) ^ (β - 1)
  else if 0 < δ then
    (δ ^ β / (Real.Gamma β - Real.upperIncompleteGamma β δ)) *
      Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1)
  else
    Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1) /
      ∫ y in (0 : ℝ)..1, y ^ (β - 1) * Real.exp (-δ * y)

/-- Definitional unfolding of `dist7CorePDF`. -/
theorem dist7CorePDF_def (β δ u : ℝ) :
    dist7CorePDF β δ u =
      if δ = 0 then β * (1 - u) ^ (β - 1)
      else if 0 < δ then
        (δ ^ β / (Real.Gamma β - Real.upperIncompleteGamma β δ)) *
          Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1)
      else
        Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1) /
          ∫ y in (0 : ℝ)..1, y ^ (β - 1) * Real.exp (-δ * y) := (rfl)

/-- At `δ = 0`, `dist7CorePDF β 0 u` evaluates to `β * (1 - u) ^ (β - 1)`. -/
@[simp, grind =] theorem dist7CorePDF_zero (β u : ℝ) :
    dist7CorePDF β 0 u = β * (1 - u) ^ (β - 1) := by
  simp [dist7CorePDF_def]

/-- For `0 < δ`, `dist7CorePDF β δ u` evaluates to
`(δ ^ β / (Γ(β) - Γ(β, δ))) * exp(-δ * (1 - u)) * (1 - u) ^ (β - 1)`. -/
theorem dist7CorePDF_of_pos (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    dist7CorePDF β δ u =
      (δ ^ β / (Real.Gamma β - Real.upperIncompleteGamma β δ)) *
        Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1) := by
  rw [dist7CorePDF_def, ite_eq_right hδ.ne', ite_eq_left hδ]

/-- Real-valued probability density function of Distribution 7 on `(0, 1)`, extended by `0`
outside `(0, 1)`. -/
def dist7PDFReal (β δ u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then dist7CorePDF β δ u else 0

/-- Definitional unfolding of `dist7PDFReal`. -/
theorem dist7PDFReal_def (β δ u : ℝ) :
    dist7PDFReal β δ u = if u ∈ Set.Ioo (0 : ℝ) 1 then dist7CorePDF β δ u else 0 := (rfl)

/-- `dist7PDFReal` vanishes outside `Set.Ioo 0 1`. -/
@[simp, grind =] theorem dist7PDFReal_of_notMem_Ioo {β δ u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) :
    dist7PDFReal β δ u = 0 := by
  rw [dist7PDFReal_def, ite_eq_right hu]

/-- Evaluation of `dist7PDFReal` on `Set.Ioo 0 1`. -/
theorem dist7PDFReal_of_mem_Ioo {β δ u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    dist7PDFReal β δ u = dist7CorePDF β δ u := by
  rw [dist7PDFReal_def, ite_eq_left hu]

/-- `ℝ≥0∞`-valued probability density function of Distribution 7. -/
def dist7PDF (β δ u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (dist7PDFReal β δ u)

/-- Definitional unfolding of `dist7PDF`. -/
theorem dist7PDF_def (β δ u : ℝ) : dist7PDF β δ u = ENNReal.ofReal (dist7PDFReal β δ u) := (rfl)

/-- Probability measure on `ℝ` supported on `(0, 1)` for Distribution 7 with shape `β` and rate
difference `δ = α - θ`. -/
def dist7Measure (β δ : ℝ) : Measure ℝ := volume.withDensity (dist7PDF β δ)

/-- Definitional unfolding of `dist7Measure`. -/
theorem dist7Measure_def (β δ : ℝ) : dist7Measure β δ = volume.withDensity (dist7PDF β δ) := (rfl)

/-- For all `0 < θ`, `0 < α`, and `0 < β`, the unit conditional convolution density of independent
`Exp(θ)` and `Gamma(β, α)` random variables equals `dist7PDFReal β (α - θ)` (repairing the
exponent sign in `\label{eq:egu}` and covering all `δ = α - θ ∈ ℝ`). -/
theorem condUnitPDF_expGamma {θ α β : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hβ : 0 < β) :
    condUnitPDF (expGammaJointPDF θ α β) = dist7PDFReal β (α - θ) := by
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [dist7PDFReal_of_mem_Ioo hu]
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hexp : Real.exp (-(θ * u)) * Real.exp (-(α * (1 - u))) =
        Real.exp (-θ) * Real.exp (-(α - θ) * (1 - u)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexpne : Real.exp (-θ) ≠ 0 := (Real.exp_pos _).ne'
    rcases lt_trichotomy α θ with hlt | rfl | hgt
    · rw [condUnitPDF_of_mem_Ioo _ hu, expGammaJointPDF_def,
        convSumPDF_expGamma_one_eq_integral hθ hα hβ, dist7CorePDF_def]
      set δ : ℝ := α - θ
      have hδneg : δ < 0 := sub_neg.mpr hlt
      have hpos_int : 0 < ∫ y in (0 : ℝ)..1, y ^ (β - 1) * Real.exp (-δ * y) := by
        have hpos := convSumPDF_expGamma_one_pos hθ hα hβ
        rw [convSumPDF_expGamma_one_eq_integral hθ hα hβ] at hpos
        have hpref : 0 < θ * α ^ β * Real.exp (-θ) / Real.Gamma β := by
          have hGp := Real.Gamma_pos_of_pos hβ; positivity
        exact (mul_pos_iff_of_pos_left hpref).mp hpos
      rw [ite_eq_right hδneg.ne, ite_eq_right (not_lt.mpr hδneg.le),
        exponentialPDFReal_of_nonneg' hu.1.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg h1u.le]
      have hnum : (θ * Real.exp (-(θ * u))) *
            (α ^ β / Real.Gamma β * (1 - u) ^ (β - 1) * Real.exp (-(α * (1 - u)))) =
          (θ * α ^ β * Real.exp (-θ) / Real.Gamma β) *
            (Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1)) := by
        calc (θ * Real.exp (-(θ * u))) *
                (α ^ β / Real.Gamma β * (1 - u) ^ (β - 1) * Real.exp (-(α * (1 - u))))
            = (θ * α ^ β * (Real.exp (-(θ * u)) * Real.exp (-(α * (1 - u)))) / Real.Gamma β) *
                (1 - u) ^ (β - 1) := by ring
          _ = (θ * α ^ β * Real.exp (-θ) / Real.Gamma β) *
                (Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1)) := by rw [hexp]; ring
      have hαne : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
      rw [hnum]
      field_simp [hθ.ne', hαne, hexpne, hG, hpos_int.ne']
    · rw [sub_self, dist7CorePDF_zero, condUnitPDF_of_mem_Ioo _ hu, expGammaJointPDF_def,
        convSumPDF_expGamma_one_of_eq hα hβ, exponentialPDFReal_of_nonneg' hu.1.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg h1u.le, Real.Gamma_add_one hβ.ne',
        Real.rpow_add_one hα.ne']
      have hexp0 : Real.exp (-(α * u)) * Real.exp (-(α * (1 - u))) = Real.exp (-α) := by
        rw [← Real.exp_add]; congr 1; ring
      have hαne : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
      have hexp0ne : Real.exp (-α) ≠ 0 := (Real.exp_pos _).ne'
      have hnum : (α * Real.exp (-(α * u))) *
            (α ^ β / Real.Gamma β * (1 - u) ^ (β - 1) * Real.exp (-(α * (1 - u)))) =
          α * α ^ β * Real.exp (-α) * (1 - u) ^ (β - 1) / Real.Gamma β := by
        calc (α * Real.exp (-(α * u))) *
                (α ^ β / Real.Gamma β * (1 - u) ^ (β - 1) * Real.exp (-(α * (1 - u))))
            = α * α ^ β * (Real.exp (-(α * u)) * Real.exp (-(α * (1 - u)))) *
                (1 - u) ^ (β - 1) / Real.Gamma β := by ring
          _ = α * α ^ β * Real.exp (-α) * (1 - u) ^ (β - 1) / Real.Gamma β := by rw [hexp0]
      rw [hnum]
      field_simp [hα.ne', hαne, hexp0ne, hG]
    · rw [condUnitPDF_of_mem_Ioo _ hu, expGammaJointPDF_def,
        convSumPDF_expGamma_one_of_lt hθ hβ hgt, dist7CorePDF_def]
      set δ : ℝ := α - θ
      have hδpos : 0 < δ := sub_pos.mpr hgt
      have hsub_ne : Real.Gamma β - Real.upperIncompleteGamma β δ ≠ 0 :=
        sub_ne_zero.mpr (Real.upperIncompleteGamma_lt_gamma hβ hδpos).ne'
      rw [ite_eq_right hδpos.ne', ite_eq_left hδpos,
        exponentialPDFReal_of_nonneg' hu.1.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg h1u.le]
      have hαne : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
      have hδne : δ ^ β ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
      have hnum : (θ * Real.exp (-(θ * u))) *
            (α ^ β / Real.Gamma β * (1 - u) ^ (β - 1) * Real.exp (-(α * (1 - u)))) =
          θ * α ^ β * Real.exp (-θ) * Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1) /
            Real.Gamma β := by
        calc (θ * Real.exp (-(θ * u))) *
                (α ^ β / Real.Gamma β * (1 - u) ^ (β - 1) * Real.exp (-(α * (1 - u))))
            = θ * α ^ β * (Real.exp (-(θ * u)) * Real.exp (-(α * (1 - u)))) *
                (1 - u) ^ (β - 1) / Real.Gamma β := by ring
          _ = θ * α ^ β * Real.exp (-θ) * Real.exp (-δ * (1 - u)) * (1 - u) ^ (β - 1) /
                Real.Gamma β := by rw [hexp]; ring
      rw [hnum]
      field_simp [hθ.ne', hαne, hexpne, hG, hδne, hsub_ne]
  · rw [condUnitPDF_of_notMem_Ioo _ hu, dist7PDFReal_of_notMem_Ioo hu]

/-- For `0 < θ`, `0 < α`, and `0 < β`, conditioning independent `Exp(θ)` and `Gamma(β, α)` random
variables on `X + Y = 1` yields `dist7Measure β (α - θ)`. -/
theorem condUnitMeasure_expGamma {θ α β : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hβ : 0 < β) :
    condUnitMeasure (expGammaJointPDF θ α β) = dist7Measure β (α - θ) := by
  rw [condUnitMeasure_def, dist7Measure_def, condUnitPDF_expGamma hθ hα hβ]; rfl

/-- For every `0 < β` and `δ : ℝ`, `dist7Measure β δ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_dist7Measure {β : ℝ} (hβ : 0 < β) (δ : ℝ) :
    IsProbabilityMeasure (dist7Measure β δ) := by
  obtain ⟨⟨⟨α, hα⟩, ⟨θ, hθ⟩⟩, rfl⟩ := surjective_rate_sub δ
  dsimp only
  rw [← condUnitMeasure_expGamma hθ hα hβ]
  refine isProbabilityMeasure_condUnitMeasure (fun u hu ↦ ?_)
    (convSumPDF_expGamma_one_pos hθ hα hβ)
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  rw [expGammaJointPDF_def, TauCeti.Probability.gammaPDFReal_of_nonneg h1u]
  have hGp := Real.Gamma_pos_of_pos hβ
  exact mul_nonneg (exponentialPDFReal_nonneg hθ u)
    (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hα.le _) hGp.le)
      (Real.rpow_nonneg h1u _)) (Real.exp_nonneg _))

/-- **Statement-discrepancy witness for `\label{eq:egu}`**: at `β = 1` and `δ = 1` (arising e.g.
from `X ~ Exp(1)` and `Y ~ Gamma(1, 2)`), the printed formula
`(δ ^ β / (Γ(β) - Γ(β, δ))) * exp(δ * (1 - u)) * (1 - u) ^ (β - 1)` with positive sign in the
exponent integrates over `(0, 1)` to `exp 1 ≠ 1`, whereas `dist7PDFReal 1 1` integrates to `1`. -/
theorem paper_dist7_printed_integral_ne_one :
    (∫ u in (0 : ℝ)..1,
      ((1 : ℝ) ^ (1 : ℝ) / (Real.Gamma 1 - Real.upperIncompleteGamma 1 1)) *
        Real.exp ((1 : ℝ) * (1 - u)) * (1 - u) ^ ((1 : ℝ) - 1)) ≠ 1 ∧
      ∫ u, dist7PDFReal 1 1 u = 1 := by
  have hup : Real.upperIncompleteGamma 1 1 = Real.exp (-1) := by
    rw [Real.upperIncompleteGamma_eq_gamma_sub zero_lt_one 1, Real.Gamma_one,
      TauCeti.lowerIncompleteGamma_one zero_le_one]
    ring
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hsub_ne : 1 - Real.exp (-1) ≠ 0 := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hcongr : ∫ u in (0 : ℝ)..1,
      ((1 : ℝ) ^ (1 : ℝ) / (Real.Gamma 1 - Real.upperIncompleteGamma 1 1)) *
        Real.exp ((1 : ℝ) * (1 - u)) * (1 - u) ^ ((1 : ℝ) - 1) =
      (1 / (1 - Real.exp (-1))) * ∫ u in (0 : ℝ)..1, Real.exp (1 - u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ ?_)
    rw [hG1, hup, Real.one_rpow, sub_self, Real.rpow_zero, mul_one, one_mul]
  let F : ℝ → ℝ := fun u ↦ -Real.exp (1 - u)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (1 - u)) u := fun u _ ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    convert (hl.exp).neg using 1; ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (1 - u)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (1 - u)).intervalIntegrable 0 1
  have hval : ∫ u in (0 : ℝ)..1, Real.exp (1 - u) = Real.exp 1 - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]; simp; ring
  have hexp_rel : Real.exp 1 - 1 = Real.exp 1 * (1 - Real.exp (-1)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprinted : ∫ u in (0 : ℝ)..1,
      ((1 : ℝ) ^ (1 : ℝ) / (Real.Gamma 1 - Real.upperIncompleteGamma 1 1)) *
        Real.exp ((1 : ℝ) * (1 - u)) * (1 - u) ^ ((1 : ℝ) - 1) = Real.exp 1 := by
    rw [hcongr, hval, hexp_rel]
    field_simp [hsub_ne]
  have hne1 : Real.exp 1 ≠ 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  refine ⟨hprinted ▸ hne1, ?_⟩
  have h1eq : dist7PDFReal 1 1 = dist7PDFReal 1 (2 - 1) := by congr 1; norm_num
  rw [h1eq, ← condUnitPDF_expGamma zero_lt_one zero_lt_two zero_lt_one]
  exact integral_condUnitPDF_eq_one
    (convSumPDF_expGamma_one_pos zero_lt_one zero_lt_two zero_lt_one)

end Distribution7

/-! ### Section 3.2, Distribution 8: Lindley and Gamma with Common Rate Parameter -/

section Distribution8

/-- Joint probability density function of independent `Lindley(θ)` and `Gamma(β, θ)` (shape `β`,
rate `θ`) random variables on `ℝ × ℝ`. -/
def lindleyGammaJointPDF (θ β : ℝ) (p : ℝ × ℝ) : ℝ :=
  lindleyPDFReal θ p.1 * gammaPDFReal β θ p.2

/-- Definitional unfolding of `lindleyGammaJointPDF`. -/
theorem lindleyGammaJointPDF_def (θ β : ℝ) (p : ℝ × ℝ) :
    lindleyGammaJointPDF θ β p = lindleyPDFReal θ p.1 * gammaPDFReal β θ p.2 := (rfl)

/-- Convolution sum density at `z = 1` for independent `Lindley(θ)` and `Gamma(β, θ)` random
variables (`0 < θ`, `0 < β`). -/
theorem convSumPDF_lindleyGamma_one {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    convSumPDF (lindleyGammaJointPDF θ β) 1 =
      θ ^ (β + 2) * Real.exp (-θ) * (2 + β) / ((1 + θ) * Real.Gamma β * (β * (1 + β))) := by
  rw [show lindleyGammaJointPDF θ β = fun p ↦ lindleyPDFReal θ p.1 * gammaPDFReal β θ p.2
    from funext (lindleyGammaJointPDF_def θ β), convSumPDF_prod _ _ zero_lt_one]
  have hcongr : ∫ y in (0 : ℝ)..1, lindleyPDFReal θ (1 - y) * gammaPDFReal β θ y =
      ∫ y in (0 : ℝ)..1,
        (θ ^ (β + 2) * Real.exp (-θ) / ((1 + θ) * Real.Gamma β)) *
          (2 * y ^ (β - 1) - y ^ β) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne 1] with y hy1 hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    rw [lindleyPDFReal_of_pos θ (sub_pos.mpr (lt_of_le_of_ne hy.2 hy1)),
      TauCeti.Probability.gammaPDFReal_of_nonneg hy.1.le]
    have hexp : Real.exp (-θ * (1 - y)) * Real.exp (-(θ * y)) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hθpow : θ ^ 2 * θ ^ β = θ ^ (β + 2) := by
      rw [← Real.rpow_natCast θ 2, ← Real.rpow_add hθ]; congr 1; ring
    have hypow : y * y ^ (β - 1) = y ^ β := by
      calc y * y ^ (β - 1) = y ^ (1 : ℝ) * y ^ (β - 1) := by rw [Real.rpow_one]
        _ = y ^ (1 + (β - 1)) := (Real.rpow_add hy.1 1 _).symm
        _ = y ^ β := by congr 1; ring
    have h1θ : 1 + θ ≠ 0 := by positivity
    have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    calc (θ ^ 2 * (1 + (1 - y)) * Real.exp (-θ * (1 - y)) / (1 + θ)) *
            (θ ^ β / Real.Gamma β * y ^ (β - 1) * Real.exp (-(θ * y)))
        = ((θ ^ 2 * θ ^ β) * (Real.exp (-θ * (1 - y)) * Real.exp (-(θ * y))) /
            ((1 + θ) * Real.Gamma β)) * (2 * y ^ (β - 1) - y * y ^ (β - 1)) := by
          field_simp [h1θ, hG]; ring
      _ = (θ ^ (β + 2) * Real.exp (-θ) / ((1 + θ) * Real.Gamma β)) *
            (2 * y ^ (β - 1) - y ^ β) := by rw [hθpow, hexp, hypow]
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ 2 * y ^ (β - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < β - 1)).const_mul 2
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ y ^ β) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < β)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1)),
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β)),
    Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by linarith : β - 1 + 1 ≠ 0),
    Real.zero_rpow (by linarith : β + 1 ≠ 0)]
  have hsub : β - 1 + 1 = β := by ring
  rw [hsub, sub_zero]
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have h1θ : 1 + θ ≠ 0 := by positivity
  have h1β : 1 + β ≠ 0 := by positivity
  have hβ1 : β + 1 = 1 + β := add_comm β 1
  rw [hβ1]
  field_simp [hβ.ne', h1β, hG, h1θ]; ring

/-- For `0 < θ` and `0 < β`, `convSumPDF (lindleyGammaJointPDF θ β) 1` is strictly positive. -/
theorem convSumPDF_lindleyGamma_one_pos {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    0 < convSumPDF (lindleyGammaJointPDF θ β) 1 := by
  rw [convSumPDF_lindleyGamma_one hθ hβ]
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  positivity

/-- **Derivation of the LCG distribution (`\label{eq:flg}`)**: for `0 < θ` and `0 < β`,
conditioning independent `Lindley(θ)` and `Gamma(β, θ)` random variables on `X + Y = 1` produces
the unit conditional convolution density `lcgPDFReal β`, independent of `θ`. -/
theorem condUnitPDF_lindleyGamma {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    condUnitPDF (lindleyGammaJointPDF θ β) = lcgPDFReal β := by
  ext u
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    rw [condUnitPDF_of_mem_Ioo _ hu, lcgPDFReal_of_mem_Ioo hu, lindleyGammaJointPDF_def,
      convSumPDF_lindleyGamma_one hθ hβ, lindleyPDFReal_of_pos θ hu.1,
      TauCeti.Probability.gammaPDFReal_of_nonneg h1u.le]
    have hexp : Real.exp (-θ * u) * Real.exp (-(θ * (1 - u))) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hθpow : θ ^ 2 * θ ^ β = θ ^ (β + 2) := by
      rw [← Real.rpow_natCast θ 2, ← Real.rpow_add hθ]; congr 1; ring
    have hθne : θ ^ (β + 2) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
    have hexpne : Real.exp (-θ) ≠ 0 := (Real.exp_pos _).ne'
    have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have h1θ : 1 + θ ≠ 0 := by positivity
    have h2β : 2 + β ≠ 0 := by positivity
    have hnum : (θ ^ 2 * (1 + u) * Real.exp (-θ * u) / (1 + θ)) *
          (θ ^ β / Real.Gamma β * (1 - u) ^ (β - 1) * Real.exp (-(θ * (1 - u)))) =
        θ ^ (β + 2) * Real.exp (-θ) * (1 + u) * (1 - u) ^ (β - 1) /
          ((1 + θ) * Real.Gamma β) := by
      calc (θ ^ 2 * (1 + u) * Real.exp (-θ * u) / (1 + θ)) *
              (θ ^ β / Real.Gamma β * (1 - u) ^ (β - 1) * Real.exp (-(θ * (1 - u))))
          = (θ ^ 2 * θ ^ β) * (Real.exp (-θ * u) * Real.exp (-(θ * (1 - u)))) *
              (1 + u) * (1 - u) ^ (β - 1) / ((1 + θ) * Real.Gamma β) := by
            field_simp [h1θ, hG]
        _ = θ ^ (β + 2) * Real.exp (-θ) * (1 + u) * (1 - u) ^ (β - 1) /
              ((1 + θ) * Real.Gamma β) := by rw [hθpow, hexp]
    rw [hnum]
    field_simp [hθne, hexpne, hG, h1θ, h2β]
  · rw [condUnitPDF_of_notMem_Ioo _ hu, lcgPDFReal_of_notMem_Ioo hu]

/-- For `0 < θ` and `0 < β`, conditioning independent `Lindley(θ)` and `Gamma(β, θ)` random
variables on `X + Y = 1` yields `lcgMeasure β`. -/
theorem condUnitMeasure_lindleyGamma {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    condUnitMeasure (lindleyGammaJointPDF θ β) = lcgMeasure β := by
  rw [condUnitMeasure_def, lcgMeasure_def, condUnitPDF_lindleyGamma hθ hβ]
  simp only [← lcgPDF_def]

end Distribution8

end Papers.arxiv_2101_04661
