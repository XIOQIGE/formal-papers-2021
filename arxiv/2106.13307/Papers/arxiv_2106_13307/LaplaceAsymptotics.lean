module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Negative-Tail Error Function Asymptotics and Uniform Laplace-Type Half-Line Integrals

This module formalizes two asymptotic estimates used in the global limit analysis of parabolic
equations with a potential (proved under standard Lean axioms):

1. **Negative-tail asymptotics of `1 + erf u`**: the complementary Gaussian tail representation
   `1 + erf u = (2 / √π) * ∫ s in Ioi (-u), exp (-s ^ 2)`, the two-sided Mills-ratio sandwich for
   `u < 0`, and the limit `(1 + erf u) / ((√π * |u|)⁻¹ * exp (-u ^ 2)) → 1` as `u → -∞`.
2. **Uniform half-line Laplace-type integral asymptotics**: for `C²` functions `h : ℝ → ℝ` with
   sub-Gaussian growth and polynomial-power negative tail control, the asymptotic expansion of
   `∫ τ in Iic l, h τ * exp (-ω * τ ^ 2)` as `ω → ∞`, uniform in `l : ℝ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2106_13307

/-! ### Part 1: Negative-tail asymptotics of `1 + erf u` -/

private lemma integral_Ioi_exp_neg_sq (a : ℝ) :
    ∫ s in Ioi a, Real.exp (-s ^ 2) =
      Real.sqrt Real.pi / 2 - ∫ s in (0 : ℝ)..a, Real.exp (-s ^ 2) := by
  have hint : Integrable fun s : ℝ => Real.exp (-s ^ 2) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hgauss : ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  rcases le_or_gt 0 a with ha | ha
  · have hunion : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha).symm
    have hadd := setIntegral_union (s := Ioc 0 a) (t := Ioi a)
      Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [← hunion, hgauss, ← intervalIntegral.integral_of_le ha] at hadd
    linarith
  · have hunion : Ioi a = Ioc a 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi ha.le).symm
    have hadd := setIntegral_union (s := Ioc a 0) (t := Ioi 0)
      Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [← hunion, hgauss, ← intervalIntegral.integral_of_le ha.le] at hadd
    have hsymm := intervalIntegral.integral_symm
      (f := fun s : ℝ => Real.exp (-s ^ 2)) (μ := volume) 0 a
    linarith

/-- Express `1 + TauCeti.Real.erf u` as a scaled upper Gaussian tail integral over `(-u, ∞)`. -/
theorem one_add_erf_eq_two_div_sqrt_pi_integral (u : ℝ) :
    1 + TauCeti.Real.erf u =
      (2 / Real.sqrt Real.pi) * ∫ s in Set.Ioi (-u), Real.exp (-s ^ 2) := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have herf : TauCeti.Real.erf u = -TauCeti.Real.erf (-u) := by
    rw [TauCeti.Real.erf_neg, neg_neg]
  rw [herf, TauCeti.Real.erf_def (-u), integral_Ioi_exp_neg_sq (-u)]
  field_simp
  ring

private lemma hasDerivAt_inv_two_mul {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun x : ℝ => (2 * x)⁻¹) (-(2 * s ^ 2)⁻¹) s := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
    simpa using (hasDerivAt_id s).const_mul 2
  convert h1.inv (mul_ne_zero two_ne_zero hs) using 1
  field_simp

private lemma tail_gaussian_ibp {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi a, Real.exp (-s ^ 2) =
      (2 * a)⁻¹ * Real.exp (-a ^ 2) -
        ∫ s in Ioi a, (2 * s ^ 2)⁻¹ * Real.exp (-s ^ 2) := by
  have hint0 : IntegrableOn (fun s : ℝ => Real.exp (-s ^ 2)) (Ioi a) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have hu : ∀ s ∈ Ioi a, HasDerivAt (fun x : ℝ => (2 * x)⁻¹) (-(2 * s ^ 2)⁻¹) s :=
    fun s hs => hasDerivAt_inv_two_mul (ha.trans hs).ne'
  have hv : ∀ s ∈ Ioi a,
      HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2)) (2 * s * Real.exp (-s ^ 2)) s := by
    intro s _
    have hpow : HasDerivAt (fun x : ℝ => -x ^ 2) (-2 * s) s := by
      convert (hasDerivAt_pow 2 s).neg using 1
      ring
    convert hpow.exp.neg using 1
    ring
  have huv' : IntegrableOn (fun s : ℝ => (2 * s)⁻¹ * (2 * s * Real.exp (-s ^ 2))) (Ioi a) := by
    refine hint0.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hs0 : s ≠ 0 := (ha.trans hs).ne'
    field_simp
  have hu'v : IntegrableOn (fun s : ℝ => -(2 * s ^ 2)⁻¹ * -Real.exp (-s ^ 2)) (Ioi a) := by
    refine (hint0.const_mul (2 * a ^ 2)⁻¹).mono' ?_ ?_
    · exact ((measurable_const.mul (measurable_id.pow_const 2)).inv.neg.mul
        ((measurable_id.pow_const 2).neg.exp.neg)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hspos : 0 < s := ha.trans hs
      have hle : a ≤ s := (mem_Ioi.mp hs).le
      rw [neg_mul_neg, Real.norm_of_nonneg (by positivity)]
      gcongr
  have hzero : Tendsto (fun s : ℝ => (2 * s)⁻¹ * -Real.exp (-s ^ 2))
      (𝓝[>] a) (𝓝 ((2 * a)⁻¹ * -Real.exp (-a ^ 2))) := by
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun x : ℝ => (2 * x)⁻¹) a :=
      (continuous_const.mul continuous_id).continuousAt.inv₀ (mul_ne_zero two_ne_zero ha.ne')
    have h2 : ContinuousAt (fun x : ℝ => -Real.exp (-x ^ 2)) a := by fun_prop
    exact h1.mul h2
  have hinf : Tendsto (fun s : ℝ => (2 * s)⁻¹ * -Real.exp (-s ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (2 * s)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
    have h2 : Tendsto (fun s : ℝ => -Real.exp (-s ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))).neg
    simpa using h1.mul h2
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  have hlhs : ∫ s in Ioi a, (2 * s)⁻¹ * (2 * s * Real.exp (-s ^ 2)) =
      ∫ s in Ioi a, Real.exp (-s ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : s ≠ 0 := (ha.trans hs).ne'
    field_simp
  have hrhs : ∫ s in Ioi a, -(2 * s ^ 2)⁻¹ * -Real.exp (-s ^ 2) =
      ∫ s in Ioi a, (2 * s ^ 2)⁻¹ * Real.exp (-s ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
  rw [hlhs, hrhs] at hibp
  linarith

/-- Upper Mills-ratio bound on `1 + erf u` for `u < 0`. -/
theorem one_add_erf_le_tail {u : ℝ} (hu : u < 0) :
    1 + TauCeti.Real.erf u ≤ (Real.sqrt Real.pi * |u|)⁻¹ * Real.exp (-u ^ 2) := by
  have ha : 0 < -u := neg_pos.mpr hu
  have hnonneg : 0 ≤ ∫ s in Ioi (-u), (2 * s ^ 2)⁻¹ * Real.exp (-s ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun s _ => by positivity
  have htail : ∫ s in Ioi (-u), Real.exp (-s ^ 2) ≤ (2 * (-u))⁻¹ * Real.exp (-(-u) ^ 2) := by
    linarith [tail_gaussian_ibp ha]
  rw [one_add_erf_eq_two_div_sqrt_pi_integral u, abs_of_neg hu]
  calc (2 / Real.sqrt Real.pi) * ∫ s in Ioi (-u), Real.exp (-s ^ 2)
      ≤ (2 / Real.sqrt Real.pi) * ((2 * (-u))⁻¹ * Real.exp (-(-u) ^ 2)) := by
        gcongr
    _ = (Real.sqrt Real.pi * -u)⁻¹ * Real.exp (-u ^ 2) := by
        have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        have hu0 : u ≠ 0 := hu.ne
        field_simp

/-- Lower Mills-ratio bound on `1 + erf u` for `u < 0`. -/
theorem tail_lower_le_one_add_erf {u : ℝ} (hu : u < 0) :
    (1 - 1 / (2 * u ^ 2)) * (Real.sqrt Real.pi * |u|)⁻¹ * Real.exp (-u ^ 2) ≤
      1 + TauCeti.Real.erf u := by
  have ha : 0 < -u := neg_pos.mpr hu
  have hint0 : IntegrableOn (fun s : ℝ => Real.exp (-s ^ 2)) (Ioi (-u)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have hrem : ∫ s in Ioi (-u), (2 * s ^ 2)⁻¹ * Real.exp (-s ^ 2) ≤
      (2 * u ^ 2)⁻¹ * ∫ s in Ioi (-u), Real.exp (-s ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ (hint0.const_mul (2 * u ^ 2)⁻¹) measurableSet_Ioi fun s hs => ?_
    · refine (hint0.const_mul (2 * u ^ 2)⁻¹).mono' ?_ ?_
      · exact ((measurable_const.mul (measurable_id.pow_const 2)).inv.mul
          ((measurable_id.pow_const 2).neg.exp)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : (-u) ^ 2 ≤ s ^ 2 := by nlinarith [mem_Ioi.mp hs]
        have hu2 : u ^ 2 ≤ s ^ 2 := by linarith [neg_sq u]
        have hu2_pos : 0 < 2 * u ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero hu.ne)
        gcongr
    · have hsq : (-u) ^ 2 ≤ s ^ 2 := by nlinarith [mem_Ioi.mp hs]
      have hu2 : u ^ 2 ≤ s ^ 2 := by linarith [neg_sq u]
      have hu2_pos : 0 < 2 * u ^ 2 := mul_pos zero_lt_two (sq_pos_of_ne_zero hu.ne)
      gcongr
  have htail1 : ∫ s in Ioi (-u), Real.exp (-s ^ 2) ≤ (2 * (-u))⁻¹ * Real.exp (-(-u) ^ 2) := by
    have hnonneg : 0 ≤ ∫ s in Ioi (-u), (2 * s ^ 2)⁻¹ * Real.exp (-s ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun s _ => by positivity
    linarith [tail_gaussian_ibp ha]
  have htail2 : (1 - (2 * u ^ 2)⁻¹) * ((2 * (-u))⁻¹ * Real.exp (-(-u) ^ 2)) ≤
      ∫ s in Ioi (-u), Real.exp (-s ^ 2) := by
    have h1 : (1 - (2 * u ^ 2)⁻¹) * ∫ s in Ioi (-u), Real.exp (-s ^ 2) ≤
        (2 * (-u))⁻¹ * Real.exp (-(-u) ^ 2) := by
      linarith [tail_gaussian_ibp ha, hrem]
    have h2 : (1 + (2 * u ^ 2)⁻¹) * ∫ s in Ioi (-u), Real.exp (-s ^ 2) ≥
        (2 * (-u))⁻¹ * Real.exp (-(-u) ^ 2) := by
      linarith [tail_gaussian_ibp ha, hrem]
    nlinarith [show 0 ≤ (2 * u ^ 2)⁻¹ by positivity,
      show 0 ≤ ∫ s in Ioi (-u), Real.exp (-s ^ 2) from
        setIntegral_nonneg measurableSet_Ioi fun s _ => (Real.exp_pos _).le]
  rw [one_add_erf_eq_two_div_sqrt_pi_integral u, abs_of_neg hu]
  calc (1 - 1 / (2 * u ^ 2)) * (Real.sqrt Real.pi * -u)⁻¹ * Real.exp (-u ^ 2)
      = (2 / Real.sqrt Real.pi) *
          ((1 - (2 * u ^ 2)⁻¹) * ((2 * (-u))⁻¹ * Real.exp (-(-u) ^ 2))) := by
        have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        have hu0 : u ≠ 0 := hu.ne
        field_simp
    _ ≤ (2 / Real.sqrt Real.pi) * ∫ s in Ioi (-u), Real.exp (-s ^ 2) := by
        gcongr

/-- Asymptotic equivalence `1 + erf u ~ (√π * |u|)⁻¹ * exp (-u ^ 2)` as `u → -∞`. -/
theorem one_add_erf_div_tail_tendsto :
    Tendsto (fun u =>
      (1 + TauCeti.Real.erf u) / ((Real.sqrt Real.pi * |u|)⁻¹ * Real.exp (-u ^ 2)))
      Filter.atBot (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun u : ℝ => 1 - 1 / (2 * u ^ 2)) (h := fun _ : ℝ => 1)
    ?_ tendsto_const_nhds ?_ ?_
  · have hsq : Tendsto (fun u : ℝ => u ^ 2) atBot atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun u => by simp
    have hinv : Tendsto (fun u : ℝ => 1 / (2 * u ^ 2)) atBot (nhds 0) :=
      (tendsto_inv_atTop_zero.comp (hsq.const_mul_atTop zero_lt_two)).congr fun u => by
        simp [one_div]
    simpa using tendsto_const_nhds.sub hinv
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with u hu
    have hden : 0 < (Real.sqrt Real.pi * |u|)⁻¹ * Real.exp (-u ^ 2) := by
      have : 0 < |u| := abs_pos.mpr hu.ne
      positivity
    rw [le_div_iff₀ hden, ← mul_assoc]
    exact tail_lower_le_one_add_erf hu
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with u hu
    have hden : 0 < (Real.sqrt Real.pi * |u|)⁻¹ * Real.exp (-u ^ 2) := by
      have : 0 < |u| := abs_pos.mpr hu.ne
      positivity
    rw [div_le_iff₀ hden, one_mul]
    exact one_add_erf_le_tail hu

/-! ### Part 2: Uniform Laplace-type half-line integral asymptotic -/

/-- The half-line Gaussian-weighted integral `∫ τ in Iic l, h τ * exp (-ω * τ ^ 2)`. -/
def halfLineGaussianIntegral (h : ℝ → ℝ) (ω l : ℝ) : ℝ :=
  ∫ τ in Set.Iic l, h τ * Real.exp (-ω * τ ^ 2)

/-- Defining equation for `halfLineGaussianIntegral`. -/
theorem halfLineGaussianIntegral_def (h : ℝ → ℝ) (ω l : ℝ) :
    halfLineGaussianIntegral h ω l = ∫ τ in Set.Iic l, h τ * Real.exp (-ω * τ ^ 2) :=
  rfl

/-- Leading two-term asymptotic approximation for `halfLineGaussianIntegral h ω l`, using
`dslope h 0 l` (`(h l - h 0) / l` for `l ≠ 0` and `deriv h 0` at `l = 0`). -/
def laplaceHalfLineApprox (h : ℝ → ℝ) (ω l : ℝ) : ℝ :=
  (Real.sqrt Real.pi / (2 * Real.sqrt ω)) * (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * h 0 +
    (-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2)

/-- Defining equation for `laplaceHalfLineApprox`. -/
theorem laplaceHalfLineApprox_def (h : ℝ → ℝ) (ω l : ℝ) :
    laplaceHalfLineApprox h ω l =
      (Real.sqrt Real.pi / (2 * Real.sqrt ω)) * (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * h 0 +
        (-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2) :=
  rfl

/-- At `l = 0`, `laplaceHalfLineApprox` evaluates using `deriv h 0`. -/
@[simp]
theorem laplaceHalfLineApprox_zero (h : ℝ → ℝ) (ω : ℝ) :
    laplaceHalfLineApprox h ω 0 =
      (Real.sqrt Real.pi / (2 * Real.sqrt ω)) * h 0 + (-(deriv h 0) / (2 * ω)) := by
  simp [laplaceHalfLineApprox_def]

/-- For `l ≠ 0`, `laplaceHalfLineApprox` expands `dslope h 0 l = (h l - h 0) / l`. -/
theorem laplaceHalfLineApprox_of_ne_zero (h : ℝ → ℝ) (ω : ℝ) {l : ℝ} (hl : l ≠ 0) :
    laplaceHalfLineApprox h ω l =
      (Real.sqrt Real.pi / (2 * Real.sqrt ω)) * (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * h 0 +
        ((h 0 - h l) / (2 * ω * l)) * Real.exp (-ω * l ^ 2) := by
  rw [laplaceHalfLineApprox_def, dslope_of_ne h hl, slope_def_field]
  congr 2
  field_simp
  ring

private lemma halfLineGaussianIntegral_const (c ω l : ℝ) (hω : 0 < ω) :
    halfLineGaussianIntegral (fun _ => c) ω l =
      (Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
        (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * c := by
  have hsω : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have h1 : ∫ τ in Iic l, Real.exp (-ω * τ ^ 2) =
      ∫ τ in Ioi (-l), Real.exp (-ω * τ ^ 2) := by
    have hneg := integral_comp_neg_Iic l (fun τ : ℝ => Real.exp (-ω * τ ^ 2))
    refine (setIntegral_congr_fun measurableSet_Iic fun τ _ => ?_).trans hneg
    simp only [neg_sq]
  have h2 : ∫ τ in Ioi (-l), Real.exp (-ω * τ ^ 2) =
      (Real.sqrt ω)⁻¹ * ∫ s in Ioi (-l * Real.sqrt ω), Real.exp (-s ^ 2) := by
    have hsub := integral_comp_mul_right_Ioi (fun s : ℝ => Real.exp (-s ^ 2)) (-l) hsω
    have heq : (fun τ : ℝ => Real.exp (-(τ * Real.sqrt ω) ^ 2)) =
        fun τ : ℝ => Real.exp (-ω * τ ^ 2) := by
      ext τ
      congr 1
      calc -(τ * Real.sqrt ω) ^ 2 = -(Real.sqrt ω ^ 2 * τ ^ 2) := by ring
        _ = -ω * τ ^ 2 := by rw [Real.sq_sqrt hω.le]; ring
    simpa only [smul_eq_mul, heq] using hsub
  rw [halfLineGaussianIntegral_def, integral_const_mul, h1, h2,
    show -l * Real.sqrt ω = -(l * Real.sqrt ω) by ring]
  have herf := one_add_erf_eq_two_div_sqrt_pi_integral (l * Real.sqrt ω)
  have hsqrtπ : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsqrtω : Real.sqrt ω ≠ 0 := hsω.ne'
  calc c * ((Real.sqrt ω)⁻¹ * ∫ s in Ioi (-(l * Real.sqrt ω)), Real.exp (-s ^ 2))
      = c * ((Real.sqrt ω)⁻¹ * ((Real.sqrt Real.pi / 2) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω)))) := by
        rw [herf]
        field_simp
    _ = (Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * c := by
        field_simp

private lemma integrableOn_subGaussian_Iic {h : ℝ → ℝ} (hm : Measurable h)
    {C0 : ℝ} (hgrowth : ∀ τ, |h τ| ≤ C0 * Real.exp (τ ^ 2))
    {ω : ℝ} (hω : 2 ≤ ω) (l : ℝ) :
    IntegrableOn (fun τ => h τ * Real.exp (-ω * τ ^ 2)) (Iic l) := by
  have hint : Integrable fun τ : ℝ => C0 * Real.exp (-(ω - 1) * τ ^ 2) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < ω - 1)).const_mul C0
  refine hint.integrableOn.mono' ?_ ?_
  · exact (hm.mul ((measurable_const.mul (measurable_id.pow_const 2)).exp)).aestronglyMeasurable
  · filter_upwards with τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |h τ| * Real.exp (-ω * τ ^ 2)
        ≤ C0 * Real.exp (τ ^ 2) * Real.exp (-ω * τ ^ 2) := by gcongr; exact hgrowth τ
      _ = C0 * Real.exp (-(ω - 1) * τ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

private noncomputable def dslopeZeroDeriv (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then (1 / 2) * deriv (deriv h) 0
  else (deriv h x * x - (h x - h 0)) / x ^ 2

private lemma hasDerivAt_dslope_zero {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (x : ℝ) :
    HasDerivAt (dslope h 0) (dslopeZeroDeriv h x) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [dslopeZeroDeriv, ↓reduceIte, hasDerivAt_iff_tendsto_slope_zero,
      dslope_same, zero_add]
    have hd1 : ContDiff ℝ 1 (deriv h) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
    have hdiff2 : DifferentiableAt ℝ (deriv h) 0 :=
      hd1.differentiable one_ne_zero 0
    have hlim2 : Tendsto (fun c : ℝ => c⁻¹ • (deriv h c - deriv h 0))
        (𝓝[≠] 0) (𝓝 (deriv (deriv h) 0)) := by
      simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hdiff2.hasDerivAt
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim2 ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim2 (2 * ε) (by linarith)
    refine ⟨δ, hδ, fun {t} ht0 htd => ?_⟩
    have htne : t ≠ 0 := mem_compl_singleton_iff.mp ht0
    let f : ℝ → ℝ := fun y => h y - h 0 - deriv h 0 * y
    have hf_diff : ∀ y, HasDerivAt f (deriv h y - deriv h 0) y := fun y =>
      (((hh.differentiable two_ne_zero y).hasDerivAt.sub_const (h 0)).sub
        ((hasDerivAt_id y).const_mul (deriv h 0))).congr_deriv (by ring)
    have hg_diff : ∀ y : ℝ, HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := fun y => by
      simpa using hasDerivAt_pow 2 y
    have hf_cont : ContinuousOn f univ :=
      (hh.continuous.sub continuous_const |>.sub (continuous_const.mul continuous_id)).continuousOn
    have hg_cont : ContinuousOn (fun z : ℝ => z ^ 2) univ := (continuous_pow 2).continuousOn
    have hc_ex : ∃ c : ℝ, c ≠ 0 ∧ dist c 0 < δ ∧
        (f t - f 0) * (2 * c) = (deriv h c - deriv h 0) * (t ^ 2 - 0 ^ 2) := by
      rcases lt_or_gt_of_ne htne with hlt | hgt
      · obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
          (fun y => deriv h y - deriv h 0) hlt (hf_cont.mono (subset_univ _))
          (fun y _ => hf_diff y) (fun z : ℝ => z ^ 2) (fun y => 2 * y)
          (hg_cont.mono (subset_univ _)) (fun y _ => hg_diff y)
        refine ⟨c, hc.2.ne, ?_, by linarith⟩
        rw [Real.dist_eq, sub_zero] at htd ⊢
        rw [abs_of_neg hc.2]
        rw [abs_of_neg hlt] at htd
        linarith [hc.1]
      · obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
          (fun y => deriv h y - deriv h 0) hgt (hf_cont.mono (subset_univ _))
          (fun y _ => hf_diff y) (fun z : ℝ => z ^ 2) (fun y => 2 * y)
          (hg_cont.mono (subset_univ _)) (fun y _ => hg_diff y)
        refine ⟨c, hc.1.ne', ?_, by linarith⟩
        rw [Real.dist_eq, sub_zero] at htd ⊢
        rw [abs_of_pos hc.1]
        rw [abs_of_pos hgt] at htd
        linarith [hc.2]
    obtain ⟨c, hc0, hcd, hratio⟩ := hc_ex
    have hc_spec := hball (mem_compl_singleton_iff.mpr hc0) hcd
    have hval : t⁻¹ • (dslope h 0 t - deriv h 0) =
        (1 / 2) * (c⁻¹ • (deriv h c - deriv h 0)) := by
      rw [dslope_of_ne h htne, slope_def_field, smul_eq_mul, smul_eq_mul]
      have hft : f t - f 0 = h t - h 0 - deriv h 0 * t := by simp [f]
      rw [hft] at hratio
      field_simp at hratio ⊢
      linarith
    rw [hval]
    calc dist ((1 / 2) * (c⁻¹ • (deriv h c - deriv h 0))) ((1 / 2) * deriv (deriv h) 0)
        = |(1 / 2) * (c⁻¹ • (deriv h c - deriv h 0) - deriv (deriv h) 0)| := by
          rw [Real.dist_eq]; ring_nf
      _ = (1 / 2) * |c⁻¹ • (deriv h c - deriv h 0) - deriv (deriv h) 0| := by
          rw [abs_mul, abs_of_pos (by norm_num)]
      _ < (1 / 2) * (2 * ε) := by
          rw [Real.dist_eq] at hc_spec
          gcongr
      _ = ε := by ring
  · simp only [dslopeZeroDeriv, hx, ↓reduceIte]
    have hquot : HasDerivAt (fun y => (h y - h 0) / y)
        ((deriv h x * x - (h x - h 0) * 1) / x ^ 2) x :=
      ((hh.differentiable two_ne_zero x).hasDerivAt.sub_const (h 0)).div (hasDerivAt_id x) hx
    rw [mul_one] at hquot
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [dslope_of_ne h hy, slope_def_field, sub_zero]

private lemma dslopeZeroDeriv_bound_Icc {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 1, |dslopeZeroDeriv h x| ≤ K := by
  have hd1 : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hd2_cont : Continuous (deriv (deriv h)) :=
    (contDiff_succ_iff_deriv (n := 0)).mp hd1 |>.2.2.continuous
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont.continuousOn
  let M : ℝ := max M₂ 0
  refine ⟨2 * M, by positivity, fun x hx => ?_⟩
  have hM_bound : ∀ y ∈ Icc (-1 : ℝ) 1, |deriv (deriv h) y| ≤ M := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hM₂ y hy) (le_max_left _ _)
  have hd1_diff : Differentiable ℝ (deriv h) := hd1.differentiable one_ne_zero
  have hslope1_all : ∀ y ∈ Icc (-1 : ℝ) 1, |deriv h y - deriv h 0| ≤ M * |y| := by
    intro y hy
    have hconv : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc (-1) 1
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    simpa [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hd1_diff z).hasDerivAt.hasDerivWithinAt) hM_bound h0 hy
  by_cases hx0 : x = 0
  · subst hx0
    simp only [dslopeZeroDeriv, ↓reduceIte, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    linarith [hM_bound 0 ⟨by norm_num, by norm_num⟩, show (0 : ℝ) ≤ M from le_max_right _ _]
  · simp only [dslopeZeroDeriv, hx0, ↓reduceIte]
    let f : ℝ → ℝ := fun y => h y - h 0 - deriv h 0 * y
    have hf_diff : ∀ y, HasDerivAt f (deriv h y - deriv h 0) y := fun y =>
      (((hh.differentiable two_ne_zero y).hasDerivAt.sub_const (h 0)).sub
        ((hasDerivAt_id y).const_mul (deriv h 0))).congr_deriv (by ring)
    have hslope2 : |f x| ≤ M * x ^ 2 := by
      have hconv : Convex ℝ (Icc (-|x|) |x|) := convex_Icc (-|x|) |x|
      have h0 : (0 : ℝ) ∈ Icc (-|x|) |x| := ⟨by simp, by simp⟩
      have hx_mem : x ∈ Icc (-|x|) |x| := ⟨neg_abs_le x, le_abs_self x⟩
      have hfb : ∀ y ∈ Icc (-|x|) |x|, ‖deriv h y - deriv h 0‖ ≤ M * |x| := by
        intro y hy
        rw [Real.norm_eq_abs]
        have hy_abs : |y| ≤ |x| := abs_le.mpr hy
        have hx_abs : |x| ≤ 1 := abs_le.mpr hx
        have hy_Icc : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hy_abs.trans hx_abs)
        calc |deriv h y - deriv h 0| ≤ M * |y| := hslope1_all y hy_Icc
          _ ≤ M * |x| := by gcongr
      have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ => (hf_diff y).hasDerivWithinAt) hfb h0 hx_mem
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      calc |f x| ≤ M * |x| * |x| := hmvt
        _ = M * |x| ^ 2 := by ring
        _ = M * x ^ 2 := by rw [sq_abs]
    have hdeq : (deriv h x * x - (h x - h 0)) / x ^ 2 =
        (deriv h x - deriv h 0) / x - f x / x ^ 2 := by
      simp only [f]
      field_simp
      ring
    rw [hdeq]
    have ht1 : |(deriv h x - deriv h 0) / x| ≤ M := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hx0)]
      exact hslope1_all x hx
    have ht2 : |f x / x ^ 2| ≤ M := by
      rw [abs_div, abs_pow, sq_abs, div_le_iff₀ (sq_pos_of_ne_zero hx0)]
      exact hslope2
    calc |(deriv h x - deriv h 0) / x - f x / x ^ 2|
        ≤ |(deriv h x - deriv h 0) / x| + |f x / x ^ 2| := abs_sub _ _
      _ ≤ M + M := add_le_add ht1 ht2
      _ = 2 * M := by ring

private lemma dslopeZeroDeriv_bound_Iic_one {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (htail : ∃ T0 > 0, ∃ c0 > 0, ∃ C1 > 0, ∀ τ ≤ -T0,
      c0 * |τ| ^ (-2 : ℝ) ≤ h τ ∧ |deriv h τ| ≤ C1 * |τ| * h τ) :
    ∃ M > 0, ∃ C' > 0, ∀ τ ≤ 1, 1 ≤ h τ + M ∧ |dslopeZeroDeriv h τ| ≤ C' * (h τ + M) := by
  obtain ⟨T0, hT0, c0, hc0, C1, hC1, htail_spec⟩ := htail
  let R : ℝ := max 1 T0
  have hR1 : 1 ≤ R := le_max_left 1 T0
  have hRT0 : T0 ≤ R := le_max_right 1 T0
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuous.continuousOn (s := Icc (-R) 1))
  let B : ℝ := max B₀ 0
  let M : ℝ := B + 1
  have hM_pos : 0 < M := by positivity
  have hpos_all : ∀ τ ≤ 1, 1 ≤ h τ + M := by
    intro τ hτ1
    by_cases hτR : -R ≤ τ
    · have hbd : |h τ| ≤ B := le_trans (by simpa [Real.norm_eq_abs] using hB₀ τ ⟨hτR, hτ1⟩)
        (le_max_left _ _)
      linarith [(abs_le.mp hbd).1]
    · push Not at hτR
      have hτT0 : τ ≤ -T0 := by linarith
      have hh_pos : 0 < h τ := by
        have h1 := (htail_spec τ hτT0).1
        have habsτ_pos : 0 < |τ| := by rw [abs_of_neg (by linarith)]; linarith
        have : 0 < c0 * |τ| ^ (-2 : ℝ) := mul_pos hc0 (Real.rpow_pos_of_pos habsτ_pos _)
        linarith
      linarith [show (0 : ℝ) ≤ B from le_max_right _ _]
  obtain ⟨K₁, hK₁, hbound1⟩ := dslopeZeroDeriv_bound_Icc hh
  have hd1 : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hcont_mid : ContinuousOn (dslopeZeroDeriv h) (Icc (-R) (-1)) := by
    refine ContinuousOn.congr (f := fun τ => (deriv h τ * τ - (h τ - h 0)) / τ ^ 2) ?_ ?_
    · refine ((hd1.continuous.mul continuous_id |>.sub
        (hh.continuous.sub continuous_const)).continuousOn).div
        (continuous_pow 2).continuousOn fun τ hτ => ?_
      have : τ ≠ 0 := by linarith [hτ.2]
      exact pow_ne_zero 2 this
    · intro τ hτ
      have hτ0 : τ ≠ 0 := by linarith [hτ.2]
      simp [dslopeZeroDeriv, hτ0]
  obtain ⟨K₂₀, hK₂₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_mid
  let K₂ : ℝ := max K₂₀ 0
  let C_tail : ℝ := C1 + 1 + |h 0| / c0
  let C' : ℝ := max (max K₁ K₂) C_tail + 1
  refine ⟨M, hM_pos, C', by positivity, fun τ hτ1 => ⟨hpos_all τ hτ1, ?_⟩⟩
  have hhM_pos : 0 < h τ + M := lt_of_lt_of_le zero_lt_one (hpos_all τ hτ1)
  have hC'_ge1 : K₁ ≤ C' :=
    (le_max_left K₁ K₂).trans ((le_max_left _ C_tail).trans (le_add_of_nonneg_right zero_le_one))
  have hC'_ge2 : K₂ ≤ C' :=
    (le_max_right K₁ K₂).trans ((le_max_left _ C_tail).trans (le_add_of_nonneg_right zero_le_one))
  have hC'_ge3 : C_tail ≤ C' :=
    (le_max_right _ C_tail).trans (le_add_of_nonneg_right zero_le_one)
  by_cases h1 : -1 ≤ τ
  · calc |dslopeZeroDeriv h τ| ≤ K₁ := hbound1 τ ⟨h1, hτ1⟩
      _ ≤ C' := hC'_ge1
      _ = C' * 1 := (mul_one _).symm
      _ ≤ C' * (h τ + M) := by gcongr; exact hpos_all τ hτ1
  · push Not at h1
    by_cases h2 : -R ≤ τ
    · have hbd : |dslopeZeroDeriv h τ| ≤ K₂ :=
        le_trans (by simpa [Real.norm_eq_abs] using hK₂₀ τ ⟨h2, h1.le⟩) (le_max_left _ _)
      calc |dslopeZeroDeriv h τ| ≤ K₂ := hbd
        _ ≤ C' := hC'_ge2
        _ = C' * 1 := (mul_one _).symm
        _ ≤ C' * (h τ + M) := by gcongr; exact hpos_all τ hτ1
    · push Not at h2
      have hτT0 : τ ≤ -T0 := by linarith
      have hτ0 : τ ≠ 0 := by linarith
      have habsτ : |τ| = -τ := abs_of_neg (by linarith)
      have habs_ge1 : 1 ≤ |τ| := by linarith
      obtain ⟨hlow, hder⟩ := htail_spec τ hτT0
      have hrpow : |τ| ^ (-2 : ℝ) = (τ ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg τ),
          Real.rpow_natCast, sq_abs]
      have hh_pos : 0 < h τ := by
        have : 0 < c0 * |τ| ^ (-2 : ℝ) := mul_pos hc0 (Real.rpow_pos_of_pos (by linarith) _)
        linarith
      have h_inv_sq_le : (τ ^ 2)⁻¹ ≤ c0⁻¹ * h τ := by
        rw [← hrpow]
        calc |τ| ^ (-2 : ℝ) = c0⁻¹ * (c0 * |τ| ^ (-2 : ℝ)) := by field_simp
          _ ≤ c0⁻¹ * h τ := by gcongr
      simp only [dslopeZeroDeriv, hτ0, ↓reduceIte]
      have hsplit : (deriv h τ * τ - (h τ - h 0)) / τ ^ 2 =
          deriv h τ / τ - h τ / τ ^ 2 + h 0 * (τ ^ 2)⁻¹ := by
        field_simp
        ring
      rw [hsplit]
      have ht1 : |deriv h τ / τ| ≤ C1 * h τ := by
        rw [abs_div, div_le_iff₀ (by linarith : 0 < |τ|)]
        calc |deriv h τ| ≤ C1 * |τ| * h τ := hder
          _ = C1 * h τ * |τ| := by ring
      have ht2 : |h τ / τ ^ 2| ≤ h τ := by
        rw [abs_div, abs_of_pos hh_pos, abs_pow, sq_abs, div_le_iff₀ (sq_pos_of_ne_zero hτ0)]
        have hsq_ge1 : 1 ≤ τ ^ 2 := by nlinarith [sq_abs τ]
        nlinarith
      have ht3 : |h 0 * (τ ^ 2)⁻¹| ≤ (|h 0| / c0) * h τ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hτ0))]
        calc |h 0| * (τ ^ 2)⁻¹ ≤ |h 0| * (c0⁻¹ * h τ) := by gcongr
          _ = (|h 0| / c0) * h τ := by ring
      calc |deriv h τ / τ - h τ / τ ^ 2 + h 0 * (τ ^ 2)⁻¹|
          ≤ |deriv h τ / τ - h τ / τ ^ 2| + |h 0 * (τ ^ 2)⁻¹| := abs_add_le _ _
        _ ≤ |deriv h τ / τ| + |h τ / τ ^ 2| + |h 0 * (τ ^ 2)⁻¹| := by
            linarith [abs_sub (deriv h τ / τ) (h τ / τ ^ 2)]
        _ ≤ C_tail * h τ := by dsimp [C_tail]; linarith
        _ ≤ C_tail * (h τ + M) := by gcongr; linarith
        _ ≤ C' * (h τ + M) := by gcongr

private lemma halfLineGaussianIntegral_sub_approx_add_const {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {C0 : ℝ} (hgrowth : ∀ τ, |h τ| ≤ C0 * Real.exp (τ ^ 2))
    (M : ℝ) {ω : ℝ} (hω : 2 ≤ ω) (l : ℝ) :
    halfLineGaussianIntegral (fun τ => h τ + M) ω l -
      laplaceHalfLineApprox (fun τ => h τ + M) ω l =
        halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l := by
  have hint_h : IntegrableOn (fun τ => h τ * Real.exp (-ω * τ ^ 2)) (Iic l) :=
    integrableOn_subGaussian_Iic hh.continuous.measurable hgrowth hω l
  have hint_M : IntegrableOn (fun τ => M * Real.exp (-ω * τ ^ 2)) (Iic l) :=
    ((integrable_exp_neg_mul_sq (by linarith : 0 < ω)).const_mul M).integrableOn
  have hsum : halfLineGaussianIntegral (fun τ => h τ + M) ω l =
      halfLineGaussianIntegral h ω l + halfLineGaussianIntegral (fun _ => M) ω l := by
    simp only [halfLineGaussianIntegral_def, add_mul]
    exact integral_add hint_h hint_M
  have hdslope_add : dslope (fun τ => h τ + M) 0 l = dslope h 0 l := by
    by_cases hl : l = 0
    · subst hl
      simp only [dslope_same]
      have hd : HasDerivAt (fun τ => h τ + M) (deriv h 0) 0 := by
        simpa using (hh.differentiable two_ne_zero 0).hasDerivAt.add_const M
      exact hd.deriv
    · simp only [dslope_of_ne _ hl, slope_def_field]
      ring
  rw [hsum, halfLineGaussianIntegral_const M ω l (by linarith), laplaceHalfLineApprox_def,
    laplaceHalfLineApprox_def, hdslope_add]
  ring

private lemma laplace_bound_of_lt_one {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {C0 : ℝ} (_hC0 : 0 < C0) (hgrowth : ∀ τ, |h τ| ≤ C0 * Real.exp (τ ^ 2))
    (htail : ∃ T0 > 0, ∃ c0 > 0, ∃ C1 > 0, ∀ τ ≤ -T0,
      c0 * |τ| ^ (-2 : ℝ) ≤ h τ ∧ |deriv h τ| ≤ C1 * |τ| * h τ) :
    ∃ ω1 ≥ 2, ∃ C_lt > 0, ∀ ω ≥ ω1, ∀ l < 1,
      |halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l| ≤
        (C_lt / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
          |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by
  obtain ⟨M, hM, C', hC', hbound_Iic⟩ := dslopeZeroDeriv_bound_Iic_one hh htail
  let hM_fn : ℝ → ℝ := fun τ => h τ + M
  have hM_growth : ∀ τ, |hM_fn τ| ≤ (C0 + M) * Real.exp (τ ^ 2) := by
    intro τ
    have hexp1 : 1 ≤ Real.exp (τ ^ 2) := Real.one_le_exp (sq_nonneg τ)
    calc |h τ + M| ≤ |h τ| + |M| := abs_add_le _ _
      _ ≤ C0 * Real.exp (τ ^ 2) + M := by rw [abs_of_pos hM]; linarith [hgrowth τ]
      _ ≤ C0 * Real.exp (τ ^ 2) + M * Real.exp (τ ^ 2) := by nlinarith
      _ = (C0 + M) * Real.exp (τ ^ 2) := by ring
  refine ⟨max 2 C', le_max_left 2 C', C' * max 1 |hM_fn 0|, by positivity, fun ω hω l hl => ?_⟩
  have hω2 : 2 ≤ ω := (le_max_left 2 C').trans hω
  have hωC' : C' ≤ ω := (le_max_right 2 C').trans hω
  have hω_pos : 0 < ω := by linarith
  have hint_hM : IntegrableOn (fun τ => hM_fn τ * Real.exp (-ω * τ ^ 2)) (Iic l) :=
    integrableOn_subGaussian_Iic (hh.continuous.add continuous_const).measurable hM_growth hω2 l
  have hint_hM0 : IntegrableOn (fun τ => hM_fn 0 * Real.exp (-ω * τ ^ 2)) (Iic l) :=
    ((integrable_exp_neg_mul_sq hω_pos).const_mul (hM_fn 0)).integrableOn
  have hu : ∀ τ ∈ Iio l, HasDerivAt (fun x => -(dslope h 0 x) / (2 * ω))
      (-(dslopeZeroDeriv h τ) / (2 * ω)) τ := fun τ _ =>
    ((hasDerivAt_dslope_zero hh τ).neg).div_const (2 * ω)
  have hv : ∀ τ ∈ Iio l, HasDerivAt (fun x => Real.exp (-ω * x ^ 2))
      (-2 * ω * τ * Real.exp (-ω * τ ^ 2)) τ := by
    intro τ _
    have hpow : HasDerivAt (fun x : ℝ => -ω * x ^ 2) (-2 * ω * τ) τ := by
      convert (hasDerivAt_pow 2 τ).const_mul (-ω) using 1
      ring
    convert hpow.exp using 1
    ring
  have hprod_eq : ∀ τ : ℝ, (-(dslope h 0 τ) / (2 * ω)) * (-2 * ω * τ * Real.exp (-ω * τ ^ 2)) =
      (hM_fn τ - hM_fn 0) * Real.exp (-ω * τ ^ 2) := by
    intro τ
    by_cases hτ0 : τ = 0
    · subst hτ0; simp
    · rw [dslope_of_ne h hτ0, slope_def_field, sub_zero]
      dsimp [hM_fn]
      field_simp
      ring
  have huv' : IntegrableOn
      (fun τ => (-(dslope h 0 τ) / (2 * ω)) * (-2 * ω * τ * Real.exp (-ω * τ ^ 2))) (Iic l) := by
    refine (hint_hM.sub hint_hM0).congr_fun (fun τ _ => ?_) measurableSet_Iic
    rw [Pi.sub_apply, ← sub_mul]
    exact (hprod_eq τ).symm
  have hdslopeDeriv_meas : Measurable (dslopeZeroDeriv h) := by
    have heq : dslopeZeroDeriv h = deriv (dslope h 0) :=
      funext fun x => (hasDerivAt_dslope_zero hh x).deriv.symm
    rw [heq]
    exact measurable_deriv _
  have hu'v : IntegrableOn
      (fun τ => (-(dslopeZeroDeriv h τ) / (2 * ω)) * Real.exp (-ω * τ ^ 2)) (Iic l) := by
    refine (hint_hM.const_mul (C' / (2 * ω))).mono' ?_ ?_
    · exact ((hdslopeDeriv_meas.neg.div_const (2 * ω)).mul
        ((measurable_const.mul (measurable_id.pow_const 2)).exp)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
      have hτ1 : τ ≤ 1 := (mem_Iic.mp hτ).trans hl.le
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * ω), abs_of_pos (Real.exp_pos _)]
      have hhM_pos : 0 < hM_fn τ := lt_of_lt_of_le zero_lt_one (hbound_Iic τ hτ1).1
      calc |dslopeZeroDeriv h τ| / (2 * ω) * Real.exp (-ω * τ ^ 2)
          ≤ (C' * hM_fn τ) / (2 * ω) * Real.exp (-ω * τ ^ 2) := by
            gcongr; exact (hbound_Iic τ hτ1).2
        _ = C' / (2 * ω) * (hM_fn τ * Real.exp (-ω * τ ^ 2)) := by ring
  have hzero : Tendsto (fun τ => (-(dslope h 0 τ) / (2 * ω)) * Real.exp (-ω * τ ^ 2))
      (𝓝[<] l) (𝓝 ((-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2))) := by
    refine ContinuousAt.continuousWithinAt ?_
    have hc1 : ContinuousAt (dslope h 0) l := (hasDerivAt_dslope_zero hh l).continuousAt
    have hc2 : ContinuousAt (fun τ : ℝ => Real.exp (-ω * τ ^ 2)) l := by fun_prop
    exact ((hc1.neg.div_const (2 * ω)).mul hc2)
  have hbot : Tendsto (fun τ => (-(dslope h 0 τ) / (2 * ω)) * Real.exp (-ω * τ ^ 2))
      atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun τ : ℝ => ((C0 + |h 0|) / (2 * ω)) * Real.exp (-(ω - 1) * τ ^ 2))
        atBot (𝓝 0) := by
      have hsq_bot : Tendsto (fun τ : ℝ => τ ^ 2) atBot atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun τ => by simp
      have hexp : Tendsto (fun τ : ℝ => Real.exp (-(ω - 1) * τ ^ 2)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (hsq_bot.const_mul_atTop_of_neg (by linarith))
      simpa using hexp.const_mul ((C0 + |h 0|) / (2 * ω))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with τ hτ
    have hτ0 : τ ≠ 0 := by linarith
    have habs1 : 1 ≤ |τ| := by rw [abs_of_neg (by linarith)]; linarith
    have hexp1 : 1 ≤ Real.exp (τ ^ 2) := Real.one_le_exp (sq_nonneg τ)
    have hds_bd : |dslope h 0 τ| ≤ (C0 + |h 0|) * Real.exp (τ ^ 2) := by
      rw [dslope_of_ne h hτ0, slope_def_field, sub_zero, abs_div]
      calc |h τ - h 0| / |τ| ≤ |h τ - h 0| / 1 := by
            gcongr
        _ = |h τ - h 0| := div_one _
        _ ≤ |h τ| + |h 0| := abs_sub _ _
        _ ≤ C0 * Real.exp (τ ^ 2) + |h 0| * Real.exp (τ ^ 2) := by
            have := abs_nonneg (h 0)
            nlinarith [hgrowth τ]
        _ = (C0 + |h 0|) * Real.exp (τ ^ 2) := by ring
    rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * ω), abs_of_pos (Real.exp_pos _)]
    calc |dslope h 0 τ| / (2 * ω) * Real.exp (-ω * τ ^ 2)
        ≤ ((C0 + |h 0|) * Real.exp (τ ^ 2)) / (2 * ω) * Real.exp (-ω * τ ^ 2) := by gcongr
      _ = ((C0 + |h 0|) / (2 * ω)) * (Real.exp (τ ^ 2) * Real.exp (-ω * τ ^ 2)) := by ring
      _ = ((C0 + |h 0|) / (2 * ω)) * Real.exp (-(ω - 1) * τ ^ 2) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hibp := integral_Iic_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hbot
  have hdiff_eq : halfLineGaussianIntegral hM_fn ω l - laplaceHalfLineApprox hM_fn ω l =
      (1 / (2 * ω)) * ∫ τ in Iic l, dslopeZeroDeriv h τ * Real.exp (-ω * τ ^ 2) := by
    have hsplit : halfLineGaussianIntegral hM_fn ω l -
        (Real.sqrt Real.pi / (2 * Real.sqrt ω)) * (1 + TauCeti.Real.erf (l * Real.sqrt ω)) *
          hM_fn 0 =
        ∫ τ in Iic l, (hM_fn τ - hM_fn 0) * Real.exp (-ω * τ ^ 2) := by
      rw [← halfLineGaussianIntegral_const (hM_fn 0) ω l hω_pos,
        halfLineGaussianIntegral_def, halfLineGaussianIntegral_def, ← integral_sub hint_hM hint_hM0]
      refine setIntegral_congr_fun measurableSet_Iic fun τ _ => by ring
    have hlhs_ibp : ∫ τ in Iic l, (-(dslope h 0 τ) / (2 * ω)) *
        (-2 * ω * τ * Real.exp (-ω * τ ^ 2)) =
        ∫ τ in Iic l, (hM_fn τ - hM_fn 0) * Real.exp (-ω * τ ^ 2) :=
      setIntegral_congr_fun measurableSet_Iic fun τ _ => hprod_eq τ
    have hrhs_ibp : ∫ τ in Iic l, (-(dslopeZeroDeriv h τ) / (2 * ω)) * Real.exp (-ω * τ ^ 2) =
        -(1 / (2 * ω)) * ∫ τ in Iic l, dslopeZeroDeriv h τ * Real.exp (-ω * τ ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun τ _ => by ring
    rw [hlhs_ibp, hrhs_ibp, sub_zero] at hibp
    have hdslope_hM : dslope hM_fn 0 l = dslope h 0 l := by
      by_cases hl0 : l = 0
      · subst hl0
        simp only [dslope_same]
        exact ((hh.differentiable two_ne_zero 0).hasDerivAt.add_const M).deriv
      · simp only [dslope_of_ne _ hl0, slope_def_field, hM_fn]
        ring
    rw [laplaceHalfLineApprox_def, hdslope_hM]
    linarith
  have hrem_le : |halfLineGaussianIntegral hM_fn ω l - laplaceHalfLineApprox hM_fn ω l| ≤
      (C' / (2 * ω)) * halfLineGaussianIntegral hM_fn ω l := by
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * ω))]
    have hint_abs : |∫ τ in Iic l, dslopeZeroDeriv h τ * Real.exp (-ω * τ ^ 2)| ≤
        ∫ τ in Iic l, C' * (hM_fn τ * Real.exp (-ω * τ ^ 2)) := by
      rw [← Real.norm_eq_abs]
      refine le_trans (norm_integral_le_integral_norm _)
        (setIntegral_mono_on ?_ (hint_hM.const_mul C') measurableSet_Iic fun τ hτ => ?_)
      · refine (hint_hM.const_mul C').mono' ?_ ?_
        · exact ((hdslopeDeriv_meas.mul
            ((measurable_const.mul (measurable_id.pow_const 2)).exp)).norm).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
          have hτ1 : τ ≤ 1 := (mem_Iic.mp hτ).trans hl.le
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |dslopeZeroDeriv h τ| * Real.exp (-ω * τ ^ 2)
              ≤ (C' * hM_fn τ) * Real.exp (-ω * τ ^ 2) := by gcongr; exact (hbound_Iic τ hτ1).2
            _ = C' * (hM_fn τ * Real.exp (-ω * τ ^ 2)) := by ring
      · have hτ1 : τ ≤ 1 := (mem_Iic.mp hτ).trans hl.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |dslopeZeroDeriv h τ| * Real.exp (-ω * τ ^ 2)
            ≤ (C' * hM_fn τ) * Real.exp (-ω * τ ^ 2) := by gcongr; exact (hbound_Iic τ hτ1).2
          _ = C' * (hM_fn τ * Real.exp (-ω * τ ^ 2)) := by ring
    rw [integral_const_mul] at hint_abs
    calc (1 / (2 * ω)) * |∫ τ in Iic l, dslopeZeroDeriv h τ * Real.exp (-ω * τ ^ 2)|
        ≤ (1 / (2 * ω)) * (C' * halfLineGaussianIntegral hM_fn ω l) := by
          gcongr
          exact hint_abs
      _ = (C' / (2 * ω)) * halfLineGaussianIntegral hM_fn ω l := by ring
  have hH_nonneg : 0 ≤ halfLineGaussianIntegral hM_fn ω l := by
    refine setIntegral_nonneg measurableSet_Iic fun τ hτ => ?_
    have hτ1 : τ ≤ 1 := (mem_Iic.mp hτ).trans hl.le
    have hnonneg : 0 ≤ hM_fn τ := le_trans zero_le_one (hbound_Iic τ hτ1).1
    exact mul_nonneg hnonneg (Real.exp_pos _).le
  have hH_le : halfLineGaussianIntegral hM_fn ω l ≤ 2 * |laplaceHalfLineApprox hM_fn ω l| := by
    have hhalf : C' / (2 * ω) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    have h1 : halfLineGaussianIntegral hM_fn ω l - |laplaceHalfLineApprox hM_fn ω l| ≤
        (1 / 2) * halfLineGaussianIntegral hM_fn ω l := by
      have habs := le_abs_self
        (halfLineGaussianIntegral hM_fn ω l - laplaceHalfLineApprox hM_fn ω l)
      have htri := sub_le_sub_left (le_abs_self (laplaceHalfLineApprox hM_fn ω l))
        (halfLineGaussianIntegral hM_fn ω l)
      nlinarith
    linarith
  have hdslope_hM : dslope hM_fn 0 l = dslope h 0 l := by
    by_cases hl0 : l = 0
    · subst hl0
      simp only [dslope_same]
      exact ((hh.differentiable two_ne_zero 0).hasDerivAt.add_const M).deriv
    · simp only [dslope_of_ne _ hl0, slope_def_field, hM_fn]
      ring
  have happrox_le : |laplaceHalfLineApprox hM_fn ω l| ≤
      max 1 |hM_fn 0| * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
        (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
        |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by
    rw [laplaceHalfLineApprox_def, hdslope_hM]
    have hterm1_nonneg : 0 ≤ (Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
        (1 + TauCeti.Real.erf (l * Real.sqrt ω)) := by
      have : -1 < TauCeti.Real.erf (l * Real.sqrt ω) := TauCeti.Real.neg_one_lt_erf _
      have : 0 < 1 + TauCeti.Real.erf (l * Real.sqrt ω) := by linarith
      positivity
    have hterm2_nonneg : 0 ≤ |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2) := by positivity
    have hmax1 : 1 ≤ max 1 |hM_fn 0| := le_max_left 1 _
    have hmax2 : |hM_fn 0| ≤ max 1 |hM_fn 0| := le_max_right 1 _
    calc |(Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * hM_fn 0 +
            (-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2)|
        ≤ |(Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * hM_fn 0| +
            |(-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2)| := abs_add_le _ _
      _ = (Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * |hM_fn 0| +
            |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2) := by
          rw [abs_mul, abs_of_nonneg hterm1_nonneg, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ max 1 |hM_fn 0| * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω))) +
            max 1 |hM_fn 0| * (|-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by
          nlinarith
      _ = max 1 |hM_fn 0| * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
            |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by ring
  rw [← halfLineGaussianIntegral_sub_approx_add_const hh hgrowth M hω2 l]
  calc |halfLineGaussianIntegral hM_fn ω l - laplaceHalfLineApprox hM_fn ω l|
      ≤ (C' / (2 * ω)) * halfLineGaussianIntegral hM_fn ω l := hrem_le
    _ ≤ (C' / (2 * ω)) * (2 * |laplaceHalfLineApprox hM_fn ω l|) := by gcongr
    _ = (C' / ω) * |laplaceHalfLineApprox hM_fn ω l| := by ring
    _ ≤ (C' / ω) * (max 1 |hM_fn 0| * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
          |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2))) := by gcongr
    _ = (C' * max 1 |hM_fn 0| / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
          |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by ring

private lemma integral_sq_mul_exp_neg_mul_sq {ω : ℝ} (hω : 0 < ω) :
    ∫ τ : ℝ, τ ^ 2 * Real.exp (-ω * τ ^ 2) =
      ω⁻¹ * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
  have hu : ∀ τ : ℝ, HasDerivAt (fun x : ℝ => x) 1 τ := fun τ => hasDerivAt_id τ
  have hv : ∀ τ : ℝ, HasDerivAt (fun x : ℝ => -(2 * ω)⁻¹ * Real.exp (-ω * x ^ 2))
      (τ * Real.exp (-ω * τ ^ 2)) τ := by
    intro τ
    have hpow : HasDerivAt (fun x : ℝ => -ω * x ^ 2) (-2 * ω * τ) τ := by
      convert (hasDerivAt_pow 2 τ).const_mul (-ω) using 1
      ring
    convert hpow.exp.const_mul (-(2 * ω)⁻¹) using 1
    field_simp
  have huv' : Integrable (fun τ : ℝ => τ * (τ * Real.exp (-ω * τ ^ 2))) := by
    simpa [sq, mul_assoc] using integrable_rpow_mul_exp_neg_mul_sq hω (by norm_num : (-1 : ℝ) < 2)
  have hu'v : Integrable (fun τ : ℝ => (1 : ℝ) * (-(2 * ω)⁻¹ * Real.exp (-ω * τ ^ 2))) := by
    simpa using (integrable_exp_neg_mul_sq hω).const_mul (-(2 * ω)⁻¹)
  have huv : Integrable (fun τ : ℝ => τ * (-(2 * ω)⁻¹ * Real.exp (-ω * τ ^ 2))) := by
    have h1 := (integrable_mul_exp_neg_mul_sq hω).const_mul (-(2 * ω)⁻¹)
    refine h1.congr (Filter.Eventually.of_forall fun τ => by ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun τ _ => hu τ) (fun τ _ => hv τ) huv' hu'v huv
  have hlhs : ∫ τ : ℝ, τ ^ 2 * Real.exp (-ω * τ ^ 2) =
      ∫ τ : ℝ, τ * (τ * Real.exp (-ω * τ ^ 2)) := by
    congr 1; ext τ; ring
  have hrhs : ∫ τ : ℝ, (1 : ℝ) * (-(2 * ω)⁻¹ * Real.exp (-ω * τ ^ 2)) =
      -(2 * ω)⁻¹ * Real.sqrt (Real.pi / ω) := by
    simp only [one_mul, integral_const_mul, integral_gaussian ω]
  rw [hlhs, hibp, hrhs, Real.sqrt_div Real.pi_pos.le ω]
  have hω0 : ω ≠ 0 := hω.ne'
  have hsω : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  field_simp

private lemma integral_Ioc_odd_mul_exp_neg_mul_sq (ω : ℝ) :
    ∫ τ in Ioc (-1 : ℝ) 1, τ * Real.exp (-ω * τ ^ 2) = 0 := by
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hpre : (fun τ : ℝ => -τ) ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext τ
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun τ => τ * Real.exp (-ω * τ ^ 2)) (Ioo (-1 : ℝ) 1)
  rw [hpre] at hmp
  have heq : ∫ τ in Ioo (-1 : ℝ) 1, -τ * Real.exp (-ω * (-τ) ^ 2) =
      -∫ τ in Ioo (-1 : ℝ) 1, τ * Real.exp (-ω * τ ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ => by simp only [neg_sq]; ring
  rw [heq] at hmp
  linarith

private lemma exp_neg_quarter_le_inv_mul_sqrt {ω : ℝ} (hω : 2 ≤ ω) :
    Real.exp (-(ω / 4)) ≤ 32 / (ω * Real.sqrt ω) := by
  have hx : 0 ≤ ω / 4 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at hsum
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hquad : ω ^ 2 / 32 ≤ Real.exp (ω / 4) := by linarith
  have hexp_inv : Real.exp (-(ω / 4)) ≤ 32 / ω ^ 2 := by
    rw [Real.exp_neg]
    calc (Real.exp (ω / 4))⁻¹ ≤ (ω ^ 2 / 32)⁻¹ := by gcongr
      _ = 32 / ω ^ 2 := by field_simp
  have hsqrt_le : Real.sqrt ω ≤ ω := by
    calc Real.sqrt ω ≤ Real.sqrt (ω ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = ω := Real.sqrt_sq (by linarith)
  calc Real.exp (-(ω / 4)) ≤ 32 / ω ^ 2 := hexp_inv
    _ ≤ 32 / (ω * Real.sqrt ω) := by
        gcongr
        rw [sq]
        exact mul_le_mul_of_nonneg_left hsqrt_le (by linarith)

private lemma laplace_bound_of_one_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {C0 : ℝ} (hC0 : 0 < C0) (hgrowth : ∀ τ, |h τ| ≤ C0 * Real.exp (τ ^ 2)) :
    ∃ C_ge > 0, ∀ ω ≥ 2, ∀ l : ℝ, 1 ≤ l →
      |halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l| ≤
        (C_ge / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
          |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by
  have hd1 : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hd2_cont : Continuous (deriv (deriv h)) :=
    (contDiff_succ_iff_deriv (n := 0)).mp hd1 |>.2.2.continuous
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont.continuousOn
  let M : ℝ := max M₂ 0
  have hM_bound : ∀ y ∈ Icc (-1 : ℝ) 1, |deriv (deriv h) y| ≤ M := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hM₂ y hy) (le_max_left _ _)
  have hd1_diff : Differentiable ℝ (deriv h) := hd1.differentiable one_ne_zero
  let f : ℝ → ℝ := fun y => h y - h 0 - deriv h 0 * y
  have hf_diff : ∀ y, HasDerivAt f (deriv h y - deriv h 0) y := fun y =>
    (((hh.differentiable two_ne_zero y).hasDerivAt.sub_const (h 0)).sub
      ((hasDerivAt_id y).const_mul (deriv h 0))).congr_deriv (by ring)
  have hf_quad : ∀ τ ∈ Icc (-1 : ℝ) 1, |f τ| ≤ M * τ ^ 2 := by
    intro τ hτ
    have hconv : Convex ℝ (Icc (-|τ|) |τ|) := convex_Icc (-|τ|) |τ|
    have h0 : (0 : ℝ) ∈ Icc (-|τ|) |τ| := ⟨by simp, by simp⟩
    have hτ_mem : τ ∈ Icc (-|τ|) |τ| := ⟨neg_abs_le τ, le_abs_self τ⟩
    have hfb : ∀ y ∈ Icc (-|τ|) |τ|, ‖deriv h y - deriv h 0‖ ≤ M * |τ| := by
      intro y hy
      rw [Real.norm_eq_abs]
      have hy_Icc : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((abs_le.mpr hy).trans (abs_le.mpr hτ))
      have hd1_mvt : |deriv h y - deriv h 0| ≤ M * |y| := by
        simpa [Real.norm_eq_abs] using
          (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := deriv h) (f' := deriv (deriv h)) (x := 0) (y := y)
            (fun z _ => (hd1_diff z).hasDerivAt.hasDerivWithinAt) hM_bound
            ⟨by norm_num, by norm_num⟩ hy_Icc
      have hy_le : |y| ≤ |τ| := abs_le.mpr hy
      calc |deriv h y - deriv h 0| ≤ M * |y| := hd1_mvt
        _ ≤ M * |τ| := by gcongr
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hf_diff y).hasDerivWithinAt) hfb h0 hτ_mem
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |f τ| ≤ M * |τ| * |τ| := hmvt
      _ = M * |τ| ^ 2 := by ring
      _ = M * τ ^ 2 := by rw [sq_abs]
  let A_tail : ℝ := (C0 + |h 0|) * (128 * Real.sqrt (2 * Real.pi) / Real.sqrt Real.pi)
  let B_edge : ℝ := 32 * (C0 + |h 0|) / Real.sqrt Real.pi
  let C_ge : ℝ := M + A_tail + B_edge + 1
  refine ⟨C_ge, by positivity, fun ω hω l hl => ?_⟩
  have hω_pos : 0 < ω := by linarith
  have hsω_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω_pos
  have herf_ge1 : 1 ≤ 1 + TauCeti.Real.erf (l * Real.sqrt ω) := by
    have : 0 ≤ TauCeti.Real.erf (l * Real.sqrt ω) :=
      TauCeti.Real.erf_nonneg (by positivity)
    linarith
  have hbase_ge : Real.sqrt Real.pi / (2 * Real.sqrt ω) ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt ω)) * (1 + TauCeti.Real.erf (l * Real.sqrt ω)) := by
    nlinarith [show 0 ≤ Real.sqrt Real.pi / (2 * Real.sqrt ω) by positivity]
  have hint_h : IntegrableOn (fun τ => h τ * Real.exp (-ω * τ ^ 2)) (Iic l) :=
    integrableOn_subGaussian_Iic hh.continuous.measurable hgrowth hω l
  have hint_h0 : IntegrableOn (fun τ => h 0 * Real.exp (-ω * τ ^ 2)) (Iic l) :=
    ((integrable_exp_neg_mul_sq hω_pos).const_mul (h 0)).integrableOn
  have hdiff_int : halfLineGaussianIntegral h ω l -
      (Real.sqrt Real.pi / (2 * Real.sqrt ω)) * (1 + TauCeti.Real.erf (l * Real.sqrt ω)) * h 0 =
      ∫ τ in Iic l, (h τ - h 0) * Real.exp (-ω * τ ^ 2) := by
    rw [← halfLineGaussianIntegral_const (h 0) ω l hω_pos,
      halfLineGaussianIntegral_def, halfLineGaussianIntegral_def, ← integral_sub hint_h hint_h0]
    refine setIntegral_congr_fun measurableSet_Iic fun τ _ => by ring
  have hint_sub : IntegrableOn (fun τ => (h τ - h 0) * Real.exp (-ω * τ ^ 2)) (Iic l) :=
    (hint_h.sub hint_h0).congr_fun (fun τ _ => by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Iic
  have hunion1 : Iic l = Iic 1 ∪ Ioc 1 l := (Iic_union_Ioc_eq_Iic hl).symm
  have hunion2 : Iic (1 : ℝ) = Iic (-1) ∪ Ioc (-1) 1 :=
    (Iic_union_Ioc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 1)).symm
  have hsplit1 := setIntegral_union (s := Iic 1) (t := Ioc 1 l)
    (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (hint_sub.mono_set (Iic_subset_Iic.mpr hl)) (hint_sub.mono_set Ioc_subset_Iic_self)
  have hsplit2 := setIntegral_union (s := Iic (-1)) (t := Ioc (-1) 1)
    (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (hint_sub.mono_set ((Iic_subset_Iic.mpr (by norm_num)).trans (Iic_subset_Iic.mpr hl)))
    (hint_sub.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hl)))
  rw [← hunion1] at hsplit1
  rw [← hunion2] at hsplit2
  have hmid_int : ∫ τ in Ioc (-1 : ℝ) 1, (h τ - h 0) * Real.exp (-ω * τ ^ 2) =
      ∫ τ in Ioc (-1 : ℝ) 1, f τ * Real.exp (-ω * τ ^ 2) := by
    have hint_lin : IntegrableOn (fun τ => deriv h 0 * τ * Real.exp (-ω * τ ^ 2)) (Ioc (-1) 1) :=
      ((integrable_mul_exp_neg_mul_sq hω_pos).const_mul (deriv h 0)).integrableOn.congr_fun
        (fun τ _ => by ring) measurableSet_Ioc
    have hint_f : IntegrableOn (fun τ => f τ * Real.exp (-ω * τ ^ 2)) (Ioc (-1) 1) := by
      have hsub_f : (fun τ => f τ * Real.exp (-ω * τ ^ 2)) =
          fun τ => (h τ - h 0) * Real.exp (-ω * τ ^ 2) - deriv h 0 * τ * Real.exp (-ω * τ ^ 2) := by
        ext τ; dsimp [f]; ring
      rw [hsub_f]
      exact (hint_sub.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hl))).sub hint_lin
    have hadd_f : ∫ τ in Ioc (-1 : ℝ) 1, (h τ - h 0) * Real.exp (-ω * τ ^ 2) =
        ∫ τ in Ioc (-1 : ℝ) 1, (f τ * Real.exp (-ω * τ ^ 2) +
          deriv h 0 * τ * Real.exp (-ω * τ ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => by dsimp [f]; ring
    rw [hadd_f, integral_add hint_f hint_lin]
    have hlin0 : ∫ τ in Ioc (-1 : ℝ) 1, deriv h 0 * τ * Real.exp (-ω * τ ^ 2) = 0 := by
      have : (fun τ => deriv h 0 * τ * Real.exp (-ω * τ ^ 2)) =
          fun τ => deriv h 0 * (τ * Real.exp (-ω * τ ^ 2)) := by ext τ; ring
      rw [this, integral_const_mul, integral_Ioc_odd_mul_exp_neg_mul_sq ω, mul_zero]
    linarith
  have hmid_bd : |∫ τ in Ioc (-1 : ℝ) 1, (h τ - h 0) * Real.exp (-ω * τ ^ 2)| ≤
      (M / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
    rw [hmid_int, ← Real.norm_eq_abs]
    have hint_sq : Integrable (fun τ : ℝ => M * (τ ^ 2 * Real.exp (-ω * τ ^ 2))) := by
      simpa only [Real.rpow_two] using
        (integrable_rpow_mul_exp_neg_mul_sq hω_pos (by norm_num : (-1 : ℝ) < 2)).const_mul M
    have h1 : ‖∫ τ in Ioc (-1 : ℝ) 1, f τ * Real.exp (-ω * τ ^ 2)‖ ≤
        ∫ τ in Ioc (-1 : ℝ) 1, M * (τ ^ 2 * Real.exp (-ω * τ ^ 2)) := by
      refine le_trans (norm_integral_le_integral_norm _)
        (setIntegral_mono_on ?_ hint_sq.integrableOn measurableSet_Ioc fun τ hτ => ?_)
      · refine hint_sq.integrableOn.mono' ?_ ?_
        · exact (((hh.continuous.sub continuous_const |>.sub
            (continuous_const.mul continuous_id)).measurable.mul
            ((measurable_const.mul (measurable_id.pow_const 2)).exp)).norm).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |f τ| * Real.exp (-ω * τ ^ 2) ≤ (M * τ ^ 2) * Real.exp (-ω * τ ^ 2) := by
                gcongr; exact hf_quad τ ⟨hτ.1.le, hτ.2⟩
            _ = M * (τ ^ 2 * Real.exp (-ω * τ ^ 2)) := by ring
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |f τ| * Real.exp (-ω * τ ^ 2) ≤ (M * τ ^ 2) * Real.exp (-ω * τ ^ 2) := by
              gcongr; exact hf_quad τ ⟨hτ.1.le, hτ.2⟩
          _ = M * (τ ^ 2 * Real.exp (-ω * τ ^ 2)) := by ring
    have h2 : ∫ τ in Ioc (-1 : ℝ) 1, M * (τ ^ 2 * Real.exp (-ω * τ ^ 2)) ≤
        ∫ τ : ℝ, M * (τ ^ 2 * Real.exp (-ω * τ ^ 2)) :=
      setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun τ => by positivity)
    rw [integral_const_mul] at h1
    simp only [integral_const_mul, integral_sq_mul_exp_neg_mul_sq hω_pos] at h2
    calc ‖∫ τ in Ioc (-1 : ℝ) 1, f τ * Real.exp (-ω * τ ^ 2)‖
        ≤ M * (ω⁻¹ * (Real.sqrt Real.pi / (2 * Real.sqrt ω))) := h1.trans h2
      _ = (M / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by ring
  have houter_bd : ∀ S : Set ℝ, MeasurableSet S → (∀ τ ∈ S, 1 ≤ τ ^ 2) →
      |∫ τ in S, (h τ - h 0) * Real.exp (-ω * τ ^ 2)| ≤
        ((A_tail / 2) / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
    intro S hS hS_sq
    rw [← Real.norm_eq_abs]
    let K : ℝ := (C0 + |h 0|) * Real.exp (-(ω / 4))
    have hint_dom : Integrable (fun τ : ℝ => K * Real.exp (-(1 / 2 : ℝ) * τ ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K
    have hpt : ∀ τ ∈ S, |(h τ - h 0) * Real.exp (-ω * τ ^ 2)| ≤
        K * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by
      intro τ hτ
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : 1 ≤ Real.exp (τ ^ 2) := Real.one_le_exp (sq_nonneg τ)
      have hsub_le : |h τ - h 0| ≤ (C0 + |h 0|) * Real.exp (τ ^ 2) := by
        have := abs_nonneg (h 0)
        calc |h τ - h 0| ≤ |h τ| + |h 0| := abs_sub _ _
          _ ≤ C0 * Real.exp (τ ^ 2) + |h 0| * Real.exp (τ ^ 2) := by nlinarith [hgrowth τ]
          _ = (C0 + |h 0|) * Real.exp (τ ^ 2) := by ring
      have hexp_split : Real.exp (τ ^ 2) * Real.exp (-ω * τ ^ 2) ≤
          Real.exp (-(ω / 4)) * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [hS_sq τ hτ]
      calc |h τ - h 0| * Real.exp (-ω * τ ^ 2)
          ≤ ((C0 + |h 0|) * Real.exp (τ ^ 2)) * Real.exp (-ω * τ ^ 2) := by gcongr
        _ = (C0 + |h 0|) * (Real.exp (τ ^ 2) * Real.exp (-ω * τ ^ 2)) := by ring
        _ ≤ (C0 + |h 0|) * (Real.exp (-(ω / 4)) * Real.exp (-(1 / 2 : ℝ) * τ ^ 2)) := by
            gcongr
        _ = K * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by dsimp [K]; ring
    have h1 : ‖∫ τ in S, (h τ - h 0) * Real.exp (-ω * τ ^ 2)‖ ≤
        ∫ τ in S, K * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) := by
      refine le_trans (norm_integral_le_integral_norm _)
        (setIntegral_mono_on ?_ hint_dom.integrableOn hS fun τ hτ => ?_)
      · refine hint_dom.integrableOn.mono' ?_ ?_
        · exact (((hh.continuous.sub continuous_const).measurable.mul
            ((measurable_const.mul (measurable_id.pow_const 2)).exp)).norm).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hS] with τ hτ
          rw [norm_norm, Real.norm_eq_abs]
          exact hpt τ hτ
      · rw [Real.norm_eq_abs]
        exact hpt τ hτ
    have h2 : ∫ τ in S, K * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) ≤
        ∫ τ : ℝ, K * Real.exp (-(1 / 2 : ℝ) * τ ^ 2) :=
      setIntegral_le_integral hint_dom (Filter.Eventually.of_forall fun τ => by positivity)
    rw [integral_const_mul] at h1
    simp only [integral_const_mul, integral_gaussian (1 / 2 : ℝ)] at h2
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at h2
    have hexp_w := exp_neg_quarter_le_inv_mul_sqrt hω
    have hsqrtπ : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hω0 : ω ≠ 0 := hω_pos.ne'
    calc ‖∫ τ in S, (h τ - h 0) * Real.exp (-ω * τ ^ 2)‖
        ≤ K * Real.sqrt (2 * Real.pi) := h1.trans h2
      _ = (C0 + |h 0|) * Real.exp (-(ω / 4)) * Real.sqrt (2 * Real.pi) := by dsimp [K]
      _ ≤ (C0 + |h 0|) * (32 / (ω * Real.sqrt ω)) * Real.sqrt (2 * Real.pi) := by gcongr
      _ = ((A_tail / 2) / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
          dsimp [A_tail]
          field_simp
          ring
  have hleft_bd := houter_bd (Iic (-1)) measurableSet_Iic fun τ hτ => by
    have : τ ≤ -1 := mem_Iic.mp hτ
    nlinarith
  have hright_bd := houter_bd (Ioc 1 l) measurableSet_Ioc fun τ hτ => by
    have : 1 < τ := (mem_Ioc.mp hτ).1
    nlinarith
  have hedge_bd : |(-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2)| ≤
      (B_edge / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
    have hl0 : l ≠ 0 := by linarith
    have hexp1 : 1 ≤ Real.exp (l ^ 2) := Real.one_le_exp (sq_nonneg l)
    have hds : |dslope h 0 l| ≤ (C0 + |h 0|) * Real.exp (l ^ 2) := by
      rw [dslope_of_ne h hl0, slope_def_field, sub_zero, abs_div, abs_of_pos (by linarith : 0 < l)]
      calc |h l - h 0| / l ≤ |h l - h 0| / 1 := by gcongr
        _ = |h l - h 0| := div_one _
        _ ≤ |h l| + |h 0| := abs_sub _ _
        _ ≤ C0 * Real.exp (l ^ 2) + |h 0| * Real.exp (l ^ 2) := by
            have := abs_nonneg (h 0)
            nlinarith [hgrowth l]
        _ = (C0 + |h 0|) * Real.exp (l ^ 2) := by ring
    have hexp_comb : Real.exp (l ^ 2) * Real.exp (-ω * l ^ 2) ≤ Real.exp (-(ω / 4)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [show (1 : ℝ) ≤ l ^ 2 by nlinarith]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * ω),
      abs_of_pos (Real.exp_pos _)]
    have hexp_w := exp_neg_quarter_le_inv_mul_sqrt hω
    have hsqrtπ : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hω0 : ω ≠ 0 := hω_pos.ne'
    have h2ω : (2 : ℝ) ≤ 2 * ω := by linarith
    calc |dslope h 0 l| / (2 * ω) * Real.exp (-ω * l ^ 2)
        ≤ ((C0 + |h 0|) * Real.exp (l ^ 2)) / (2 * ω) * Real.exp (-ω * l ^ 2) := by gcongr
      _ = ((C0 + |h 0|) / (2 * ω)) * (Real.exp (l ^ 2) * Real.exp (-ω * l ^ 2)) := by ring
      _ ≤ ((C0 + |h 0|) / (2 * ω)) * Real.exp (-(ω / 4)) := by gcongr
      _ ≤ ((C0 + |h 0|) / (2 * ω)) * (32 / (ω * Real.sqrt ω)) := by gcongr
      _ ≤ ((C0 + |h 0|) / 2) * (32 / (ω * Real.sqrt ω)) := by gcongr
      _ = (B_edge / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
          dsimp [B_edge]
          field_simp
  have hmain_bd : |∫ τ in Iic l, (h τ - h 0) * Real.exp (-ω * τ ^ 2)| ≤
      ((M + A_tail) / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
    rw [hsplit1, hsplit2]
    let I1 := ∫ τ in Iic (-1), (h τ - h 0) * Real.exp (-ω * τ ^ 2)
    let I2 := ∫ τ in Ioc (-1) 1, (h τ - h 0) * Real.exp (-ω * τ ^ 2)
    let I3 := ∫ τ in Ioc 1 l, (h τ - h 0) * Real.exp (-ω * τ ^ 2)
    calc |I1 + I2 + I3| ≤ |I1 + I2| + |I3| := abs_add_le _ _
      _ ≤ |I1| + |I2| + |I3| := by linarith [abs_add_le I1 I2]
      _ ≤ ((A_tail / 2) / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) +
            (M / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) +
            ((A_tail / 2) / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
          dsimp [I1, I2, I3]
          linarith
      _ = ((M + A_tail) / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by ring
  have htotal : |halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l| ≤
      (C_ge / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
    let J := ∫ τ in Iic l, (h τ - h 0) * Real.exp (-ω * τ ^ 2)
    have hsub_eq : halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l =
        J - (-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2) := by
      dsimp [J]
      rw [laplaceHalfLineApprox_def, ← hdiff_int]
      ring
    rw [hsub_eq]
    calc |J - (-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2)|
        ≤ |J| + |(-(dslope h 0 l) / (2 * ω)) * Real.exp (-ω * l ^ 2)| := abs_sub _ _
      _ ≤ ((M + A_tail) / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) +
            (B_edge / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
          dsimp [J]
          linarith
      _ = ((M + A_tail + B_edge) / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by ring
      _ ≤ (C_ge / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := by
          have hC_le : (M + A_tail + B_edge) / ω ≤ C_ge / ω := by
            gcongr; dsimp [C_ge]; linarith
          exact mul_le_mul_of_nonneg_right hC_le (by positivity)
  calc |halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l|
      ≤ (C_ge / ω) * (Real.sqrt Real.pi / (2 * Real.sqrt ω)) := htotal
    _ ≤ (C_ge / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω))) := by
        nlinarith [show 0 ≤ C_ge / ω by positivity]
    _ ≤ (C_ge / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
          |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by
        nlinarith [show 0 ≤ C_ge / ω by positivity,
          show 0 ≤ |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2) by positivity]

/-- **Lemma 2.1 (Uniform Laplace-type half-line integral asymptotic)**: for any `C²` function
`h : ℝ → ℝ` with sub-Gaussian growth `|h τ| ≤ C0 * exp (τ ^ 2)` and negative-tail control
`c0 * |τ| ^ (-2) ≤ h τ` and `|deriv h τ| ≤ C1 * |τ| * h τ` for `τ ≤ -T0`, the asymptotic
approximation `laplaceHalfLineApprox h ω l` holds with relative error `O(ω⁻¹)` uniformly in
`l : ℝ` as `ω → ∞`. -/
theorem halfLineGaussianIntegral_asymptotic_uniform
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hgrowth : ∃ C0 > 0, ∀ τ, |h τ| ≤ C0 * Real.exp (τ ^ 2))
    (htail : ∃ T0 > 0, ∃ c0 > 0, ∃ C1 > 0, ∀ τ ≤ -T0,
      c0 * |τ| ^ (-2 : ℝ) ≤ h τ ∧ |deriv h τ| ≤ C1 * |τ| * h τ) :
    ∃ ω0 > 0, ∃ C > 0, ∀ ω ≥ ω0, ∀ l : ℝ,
      |halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l| ≤
        (C / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
          (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
          |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by
  obtain ⟨C0, hC0, hgrowth_spec⟩ := hgrowth
  obtain ⟨ω1, hω1, C_lt, hC_lt, hbound_lt⟩ := laplace_bound_of_lt_one hh hC0 hgrowth_spec htail
  obtain ⟨C_ge, hC_ge, hbound_ge⟩ := laplace_bound_of_one_le hh hC0 hgrowth_spec
  have hC_pos : 0 < max C_lt C_ge := lt_of_lt_of_le hC_lt (le_max_left _ _)
  refine ⟨ω1, by linarith, max C_lt C_ge, hC_pos, fun ω hω l => ?_⟩
  have hω2 : 2 ≤ ω := hω1.trans hω
  have hnonneg : 0 ≤ (Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
      (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
      |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2) := by
    have : -1 < TauCeti.Real.erf (l * Real.sqrt ω) := TauCeti.Real.neg_one_lt_erf _
    have : 0 < 1 + TauCeti.Real.erf (l * Real.sqrt ω) := by linarith
    positivity
  rcases lt_or_ge l 1 with hl | hl
  · calc |halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l|
        ≤ (C_lt / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
            |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := hbound_lt ω hω l hl
      _ ≤ (max C_lt C_ge / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
            |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by
          gcongr; exact le_max_left _ _
  · calc |halfLineGaussianIntegral h ω l - laplaceHalfLineApprox h ω l|
        ≤ (C_ge / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
            |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := hbound_ge ω hω2 l hl
      _ ≤ (max C_lt C_ge / ω) * ((Real.sqrt Real.pi / (2 * Real.sqrt ω)) *
            (1 + TauCeti.Real.erf (l * Real.sqrt ω)) +
            |-(dslope h 0 l) / (2 * ω)| * Real.exp (-ω * l ^ 2)) := by
          gcongr; exact le_max_right _ _

end Papers.arxiv_2106_13307
