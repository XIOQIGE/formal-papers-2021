module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_05073.StripKernel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.OwensT

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2104_05073.OrthantAndLowDim
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.OwensT

/-!
# Special Functions and Parameters for Symmetric Triplet Correlations

This module formalizes the geometric correlation parameters `ρ₁₂(τ)` and `r(τ)` together with the
special functions `𝒴(η, τ)` and `𝒦(η, τ)` governing symmetric triplet spin correlation functions on
a phase-separated strip, along with Owen's `T` derivative and integral identities and the
`η → ±∞` limits of `𝒴(η, τ)`, from Alessio Squarcini, *"Multipoint correlation functions at phase
separation. Exact results from field theory"*, `arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Bridge parameters**: `tripletCorrRho`, `tripletCorrRho_pos`, `tripletCorrRho_sq`,
  `tripletCorrRho_lt_one`, `abs_tripletCorrRho_lt_one`, `bridgeCorrCoeff_zero_right`,
  `bridgeCorrCoeff_zero_left`, `bridgeCorrCoeff_symm_neg`, `tripletRatioR`,
  `tripletRatioR_eq_sqrt`, `tripletRatioR_one_third`, `arctan_tripletRatioR`.
* **Triplet special functions and asymptotics**: `tripletFunY`, `tripletFunY_zero_left`,
  `tripletFunY_neg_left`, `tripletFunK`, `tripletFunK_neg_left`, `tripletFunK_zero_left`,
  `hasDerivAt_owensT_sqrt_two`, `integral_Iic_exp_neg_sq_mul_erf`,
  `tendsto_tripletFunY_atTop`, `tendsto_tripletFunY_atBot`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  * Sec. 3.4 (lines 1908–1935): `tripletCorrRho`, `tripletRatioR`, `tripletFunY`, `tripletFunK`.
  * Appendix B.1 (lines 2520–2528, 2566–2569): `integral_Iic_exp_neg_sq_mul_erf`,
    `tendsto_tripletFunY_atTop`, `tendsto_tripletFunY_atBot`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2104_05073

section TripletSpecialFunctions

/-- Adjacent Brownian-bridge correlation coefficient `ρ₁₂(τ) = √((1 - τ) / (1 + τ))` for the
symmetric triplet configuration `(0, y), (x, 0), (0, -y)` at rescaled height `τ = 2 * y / R`. -/
def tripletCorrRho (τ : ℝ) : ℝ :=
  √((1 - τ) / (1 + τ))

/-- Definitional unfolding of `tripletCorrRho`. -/
theorem tripletCorrRho_def (τ : ℝ) :
    tripletCorrRho τ = √((1 - τ) / (1 + τ)) := by
  rfl

/-- Strict positivity of `tripletCorrRho τ` for `|τ| < 1`. -/
theorem tripletCorrRho_pos {τ : ℝ} (hτ : |τ| < 1) : 0 < tripletCorrRho τ := by
  have h := abs_lt.mp hτ
  rw [tripletCorrRho_def]
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Square of `tripletCorrRho τ` for `-1 < τ` and `τ ≤ 1`. -/
theorem tripletCorrRho_sq {τ : ℝ} (h1 : -1 < τ) (h2 : τ ≤ 1) :
    tripletCorrRho τ ^ 2 = (1 - τ) / (1 + τ) := by
  rw [tripletCorrRho_def, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]

/-- Strict upper bound `tripletCorrRho τ < 1` for `0 < τ` and `τ < 1`. -/
theorem tripletCorrRho_lt_one {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    tripletCorrRho τ < 1 := by
  rw [tripletCorrRho_def, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
  linarith

/-- Bound `|tripletCorrRho τ| < 1` for `0 < τ` and `τ < 1`. -/
theorem abs_tripletCorrRho_lt_one {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    |tripletCorrRho τ| < 1 := by
  have habs : |τ| < 1 := abs_lt.mpr ⟨by linarith, h1⟩
  rw [abs_of_pos (tripletCorrRho_pos habs)]
  exact tripletCorrRho_lt_one h0 h1

/-- Upper-pair bridge correlation `bridgeCorrCoeff τ 0 = tripletCorrRho τ` for `0 ≤ τ < 1`. -/
theorem bridgeCorrCoeff_zero_right {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    bridgeCorrCoeff τ 0 = tripletCorrRho τ := by
  have habs : |τ| < 1 := abs_lt.mpr ⟨by linarith, h1⟩
  have h0abs : |(0 : ℝ)| < 1 := by norm_num
  rw [bridgeCorrCoeff_of_le habs h0abs h0, tripletCorrRho_def]
  simp

/-- Lower-pair bridge correlation `bridgeCorrCoeff 0 (-τ) = tripletCorrRho τ` for `0 ≤ τ < 1`. -/
theorem bridgeCorrCoeff_zero_left {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    bridgeCorrCoeff 0 (-τ) = tripletCorrRho τ := by
  have habs : |-τ| < 1 := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith, h1⟩
  have h0abs : |(0 : ℝ)| < 1 := by norm_num
  rw [bridgeCorrCoeff_of_le h0abs habs (by linarith), tripletCorrRho_def]
  congr 1
  ring

/-- Outer-pair bridge correlation `bridgeCorrCoeff τ (-τ) = tripletCorrRho τ ^ 2` for
`0 ≤ τ < 1`. -/
theorem bridgeCorrCoeff_symm_neg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    bridgeCorrCoeff τ (-τ) = tripletCorrRho τ ^ 2 := by
  have habs : |τ| < 1 := abs_lt.mpr ⟨by linarith, h1⟩
  have hneg : |-τ| < 1 := by rwa [abs_neg]
  have h0abs : |(0 : ℝ)| < 1 := by norm_num
  rw [bridgeCorrCoeff_markov habs h0abs hneg h0 (by linarith),
    bridgeCorrCoeff_zero_right h0 h1, bridgeCorrCoeff_zero_left h0 h1, sq]

/-- Ratio parameter `r(τ) = ρ₁₂(τ) / √(1 - ρ₁₂(τ) ^ 2)` governing the bivariate and trivariate
triplet integrals. -/
def tripletRatioR (τ : ℝ) : ℝ :=
  tripletCorrRho τ / √(1 - tripletCorrRho τ ^ 2)

/-- Definitional unfolding of `tripletRatioR`. -/
theorem tripletRatioR_def (τ : ℝ) :
    tripletRatioR τ = tripletCorrRho τ / √(1 - tripletCorrRho τ ^ 2) := by
  rfl

/-- Simplified radical expression `tripletRatioR τ = √((1 - τ) / (2 * τ))` for `0 < τ < 1`. -/
theorem tripletRatioR_eq_sqrt {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    tripletRatioR τ = √((1 - τ) / (2 * τ)) := by
  have hsq := tripletCorrRho_sq (by linarith) h1.le
  have hsub : 1 - tripletCorrRho τ ^ 2 = 2 * τ / (1 + τ) := by
    rw [hsq]
    field_simp [show 1 + τ ≠ 0 by linarith]
    ring
  rw [tripletRatioR_def, hsub, tripletCorrRho_def, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [show 1 + τ ≠ 0 by linarith, show τ ≠ 0 by linarith]

/-- At the special height `τ = 1 / 3` (`y = R / 6`), `tripletRatioR (1 / 3) = 1`. -/
theorem tripletRatioR_one_third : tripletRatioR (1 / 3) = 1 := by
  rw [tripletRatioR_eq_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- Trigonometric identity `arctan (tripletRatioR τ) = arcsin (tripletCorrRho τ)` for
`0 < τ < 1`. -/
theorem arctan_tripletRatioR {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    Real.arctan (tripletRatioR τ) = Real.arcsin (tripletCorrRho τ) := by
  have hρ := abs_tripletCorrRho_lt_one h0 h1
  have htan : Real.tan (Real.arcsin (tripletCorrRho τ)) = tripletRatioR τ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith [abs_lt.mp hρ])
      (by linarith [abs_lt.mp hρ]), Real.cos_arcsin, tripletRatioR_def]
  rw [← htan, Real.arctan_tan (Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hρ).1)
    (Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hρ).2)]

/-- Connected three-body special function
`𝒴(η, τ) = (2 / √π) * ∫ u in 0..η, exp (-u ^ 2) * erf (tripletRatioR τ * u) ^ 2`. -/
def tripletFunY (η τ : ℝ) : ℝ :=
  (2 / √Real.pi) *
    ∫ u in (0 : ℝ)..η, Real.exp (-u ^ 2) * TauCeti.Real.erf (tripletRatioR τ * u) ^ 2

/-- Definitional unfolding of `tripletFunY`. -/
theorem tripletFunY_def (η τ : ℝ) :
    tripletFunY η τ =
      (2 / √Real.pi) *
        ∫ u in (0 : ℝ)..η, Real.exp (-u ^ 2) * TauCeti.Real.erf (tripletRatioR τ * u) ^ 2 := by
  rfl

/-- Vanishing of `tripletFunY` at `η = 0`. -/
@[simp]
theorem tripletFunY_zero_left (τ : ℝ) : tripletFunY 0 τ = 0 := by
  simp [tripletFunY_def]

/-- Odd parity `tripletFunY (-η) τ = -tripletFunY η τ` with respect to `η`. -/
theorem tripletFunY_neg_left (η τ : ℝ) : tripletFunY (-η) τ = -tripletFunY η τ := by
  rw [tripletFunY_def, tripletFunY_def]
  let f : ℝ → ℝ := fun u => Real.exp (-u ^ 2) * TauCeti.Real.erf (tripletRatioR τ * u) ^ 2
  have heven : ∀ u : ℝ, f (-u) = f u := fun u => by
    simp only [f, neg_sq, mul_neg, TauCeti.Real.erf_neg]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -η) (f := f)
  simp only [neg_zero, neg_neg, heven] at hcomp
  change (2 / √Real.pi) * (∫ u in (0 : ℝ)..(-η), f u) = -((2 / √Real.pi) * ∫ u in (0 : ℝ)..η, f u)
  rw [hcomp, intervalIntegral.integral_symm]
  ring

/-- Two-body combination
`𝒦(η, τ) = (2 / π) * arcsin (tripletCorrRho τ ^ 2) + 8 * owensT (√2 * η) (tripletRatioR τ)`. -/
def tripletFunK (η τ : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arcsin (tripletCorrRho τ ^ 2) +
    8 * Real.owensT (√2 * η) (tripletRatioR τ)

/-- Definitional unfolding of `tripletFunK`. -/
theorem tripletFunK_def (η τ : ℝ) :
    tripletFunK η τ =
      (2 / Real.pi) * Real.arcsin (tripletCorrRho τ ^ 2) +
        8 * Real.owensT (√2 * η) (tripletRatioR τ) := by
  rfl

/-- Even parity `tripletFunK (-η) τ = tripletFunK η τ` with respect to `η`. -/
theorem tripletFunK_neg_left (η τ : ℝ) : tripletFunK (-η) τ = tripletFunK η τ := by
  rw [tripletFunK_def, tripletFunK_def, mul_neg, Real.owensT_neg_left]

/-- Value of `tripletFunK 0 τ` for `0 < τ < 1` in terms of `arcsin`. -/
theorem tripletFunK_zero_left {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    tripletFunK 0 τ =
      (2 / Real.pi) *
        (2 * Real.arcsin (tripletCorrRho τ) + Real.arcsin (tripletCorrRho τ ^ 2)) := by
  rw [tripletFunK_def, mul_zero, Real.owensT_zero_left, arctan_tripletRatioR h0 h1]
  ring

/-- Derivative of `t ↦ Real.owensT (√2 * t) r` in terms of `exp (-x ^ 2) * erf (r * x)`. -/
theorem hasDerivAt_owensT_sqrt_two (r x : ℝ) :
    HasDerivAt (fun t => Real.owensT (√2 * t) r)
      (-(1 / (2 * √Real.pi)) * (Real.exp (-x ^ 2) * TauCeti.Real.erf (r * x))) x := by
  have hcomp := (Real.hasDerivAt_owensT_left (√2 * x) r).comp x
    ((hasDerivAt_id x).const_mul √2)
  refine hcomp.congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one (r * (√2 * x))]
  have hsqrt2_ne : √2 ≠ 0 := by positivity
  have hpi_ne : √Real.pi ≠ 0 := by positivity
  have harg : r * (√2 * x) / √2 = r * x := by field_simp
  have hexp : -((√2 * x) ^ 2 / 2) = -x ^ 2 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    calc
      -((√2 * x) ^ 2 / 2) = -(√2 ^ 2 * x ^ 2 / 2) := by ring
      _ = -(2 * x ^ 2 / 2) := by rw [h2]
      _ = -x ^ 2 := by ring
  rw [harg, hexp, Real.sqrt_mul two_pos.le Real.pi]
  field_simp
  ring

private lemma integrable_exp_neg_sq_mul_erf (r : ℝ) :
    Integrable fun t : ℝ => Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t) := by
  have hint_exp : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (TauCeti.Real.abs_erf_lt_one _).le

private lemma integrable_exp_neg_sq_mul_erf_sq (r : ℝ) :
    Integrable fun t : ℝ => Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t) ^ 2 := by
  have hint_exp : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_sq]
  have hsq : TauCeti.Real.erf (r * t) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (TauCeti.Real.erf (r * t)), abs_nonneg (TauCeti.Real.erf (r * t)),
      TauCeti.Real.abs_erf_lt_one (r * t)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hsq

/-- Gaussian error-function integral representation of Owen's `T` function:
`∫ t in Set.Iic η, exp (-t ^ 2) * erf (r * t) = -2 * √π * owensT (√2 * η) r`. -/
theorem integral_Iic_exp_neg_sq_mul_erf (η r : ℝ) :
    (∫ t in Set.Iic η, Real.exp (-t ^ 2) * TauCeti.Real.erf (r * t)) =
      -2 * √Real.pi * Real.owensT (√2 * η) r := by
  let F : ℝ → ℝ := fun t => -2 * √Real.pi * Real.owensT (√2 * t) r
  have hderiv : ∀ x ∈ Set.Iic η,
      HasDerivAt F (Real.exp (-x ^ 2) * TauCeti.Real.erf (r * x)) x := fun x _ => by
    have h := (hasDerivAt_owensT_sqrt_two r x).const_mul (-2 * √Real.pi)
    refine h.congr_deriv ?_
    have hpi : √Real.pi ≠ 0 := by positivity
    field_simp
  have hlim : Tendsto F atBot (𝓝 0) := by
    have hscale : Tendsto (fun t : ℝ => √2 * t) atBot atBot :=
      Tendsto.const_mul_atBot (by positivity) tendsto_id
    simpa [F] using ((Real.tendsto_owensT_atBot r).comp hscale).const_mul (-2 * √Real.pi)
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    (integrable_exp_neg_sq_mul_erf r).integrableOn hlim
  simpa [F] using hftc

/-- Asymptotic value of `tripletFunY η τ` as `η → +∞` for `0 < τ < 1`:
`lim_{η → +∞} 𝒴(η, τ) = (2 / π) * arcsin (tripletCorrRho τ ^ 2)`. -/
theorem tendsto_tripletFunY_atTop {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    Tendsto (fun η => tripletFunY η τ) atTop
      (𝓝 ((2 / Real.pi) * Real.arcsin (tripletCorrRho τ ^ 2))) := by
  rw [← integral_Ioi_exp_neg_sq_mul_erf_sq (abs_tripletCorrRho_lt_one h0 h1)]
  simp_rw [tripletFunY_def, ← tripletRatioR_def]
  exact (intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrable_exp_neg_sq_mul_erf_sq (tripletRatioR τ)).integrableOn tendsto_id).const_mul _

/-- Asymptotic value of `tripletFunY η τ` as `η → -∞` for `0 < τ < 1`:
`lim_{η → -∞} 𝒴(η, τ) = -(2 / π) * arcsin (tripletCorrRho τ ^ 2)`. -/
theorem tendsto_tripletFunY_atBot {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    Tendsto (fun η => tripletFunY η τ) atBot
      (𝓝 (-(2 / Real.pi) * Real.arcsin (tripletCorrRho τ ^ 2))) := by
  have h := ((tendsto_tripletFunY_atTop h0 h1).comp tendsto_neg_atBot_atTop).neg
  have hfn : (fun η => -tripletFunY (-η) τ) = fun η => tripletFunY η τ := by
    ext η
    rw [tripletFunY_neg_left, neg_neg]
  simpa [Function.comp_def, hfn, neg_mul] using h

end TripletSpecialFunctions

end Papers.arxiv_2104_05073
