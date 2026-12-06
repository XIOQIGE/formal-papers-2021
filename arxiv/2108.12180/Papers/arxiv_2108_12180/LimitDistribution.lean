module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180, https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12180.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf

/-!
# Properties and Transforms of the Limiting Mittag-Leffler–Stable Law

This module establishes the foundational analytic and probabilistic properties of the limiting
distribution `limitMeasure ν`, its density `limitDensity ν`, cumulative distribution function
`limitCdf ν`, Laplace transform `limitLaplace ν`, and characteristic function `charFun` for
`0 < ν < 1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2108_12180.limitDensity_nonneg`,
  `Papers.arxiv_2108_12180.limitDensity_of_nonpos`,
  `Papers.arxiv_2108_12180.measurable_limitDensity`,
  `Papers.arxiv_2108_12180.limitDensity_le_const`: nonnegativity, support on `(0, ∞)`,
  measurability, and uniform boundedness of `limitDensity ν`.
- `Papers.arxiv_2108_12180.setIntegral_limitDensity_Ioi`,
  `Papers.arxiv_2108_12180.integral_limitDensity`,
  `Papers.arxiv_2108_12180.isProbabilityMeasure_limitMeasure`,
  `Papers.arxiv_2108_12180.limitMeasure_Iic_zero`,
  `Papers.arxiv_2108_12180.limitCdf_of_nonpos`: unit total mass and vanishing of the limiting
  law on `(-∞, 0]`.
- `Papers.arxiv_2108_12180.abs_limitCdf_sub_le`,
  `Papers.arxiv_2108_12180.lipschitzWith_limitCdf`: global Lipschitz continuity of
  `limitCdf ν`.
- `Papers.arxiv_2108_12180.setIntegral_exp_neg_mul_limitDensity`,
  `Papers.arxiv_2108_12180.integral_exp_neg_mul_limitMeasure`: exact Laplace transform
  `limitLaplace ν θ = (1 + θ ^ ν) ^ (-(1 + 1 / ν))` for `θ ≥ 0`.
- `Papers.arxiv_2108_12180.integral_Ioi_rpow_mul_cexp_neg_mul`,
  `Papers.arxiv_2108_12180.charFun_limitMeasure_eq`,
  `Papers.arxiv_2108_12180.charFun_limitMeasure_of_pos`: analytic continuation of the Gamma
  Laplace integral to the right half-plane and exact characteristic function formulas for
  `limitMeasure ν`.

## Source correspondence

- `main.tex`: limiting law $D(x)$ and Laplace transform
  $\Psi(\theta) = (1 + \theta^\nu)^{-(1 + 1/\nu)}$ in Theorem 4 and its
  Corollary.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_12180

/-! ### 1. Gamma-scaling and kernel helpers -/

private def limitKernel (ν t s : ℝ) : ℝ :=
  (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) * stableSubDensity (2 * ν) t s

private lemma cos_pi_nu_div_two_pos {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    0 < Real.cos (Real.pi * ν / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma limitKernel_nonneg {ν : ℝ} (hν0 : 0 < ν) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    0 ≤ limitKernel ν t s := by
  have hΓ : 0 < Real.Gamma (1 + 1 / ν) := Real.Gamma_pos_of_pos (by positivity)
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hΓ.le) (Real.rpow_nonneg ht _))
      (Real.exp_pos _).le)
    (stableSubDensity_nonneg (2 * ν) t s)

private lemma measurable_limitKernel {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Measurable (Function.uncurry (limitKernel ν)) := by
  have hm_pre : Measurable (fun p : ℝ × ℝ ↦
      (Real.Gamma (1 + 1 / ν))⁻¹ * p.1 ^ (1 / ν) * Real.exp (-p.1)) :=
    ((measurable_const.mul (measurable_fst.pow_const (1 / ν))).mul
      (Real.measurable_exp.comp measurable_fst.neg))
  exact hm_pre.mul (measurable_uncurry_stableSubDensity (by linarith) (by linarith))

private lemma integrableOn_rpow_mul_exp_neg_mul {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-c * t)) (Ioi 0) volume := by
  have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (q - 1) * Real.exp (-w)) (Ioi 0) volume := by
    simpa [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := q - 1) (by linarith) one_pos
  have hind : Integrable
      (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun w ↦ w ^ (q - 1) * Real.exp (-w)) (t * c))
      volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_right' hc.ne'
  have hind_mul : IntegrableOn (fun t : ℝ ↦ (t * c) ^ (q - 1) * Real.exp (-(t * c)))
      (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hind.congr (ae_of_all _ fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [ht, mul_pos ht hc]
    · have htc : ¬ 0 < t * c := fun h ↦ ht ((mul_pos_iff_of_pos_right hc).mp h)
      simp [ht, htc]
  have hcr : c ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  refine IntegrableOn.congr_fun (hind_mul.const_mul (c ^ (q - 1))⁻¹) (fun t ht ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow ht.le hc.le, show -(t * c) = -c * t by ring]
  field_simp [hcr]

private lemma integral_rpow_mul_exp_neg_mul {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-c * t) = Real.Gamma q * c ^ (-q) := by
  have hΓ : ∫ w in Ioi (0 : ℝ), w ^ (q - 1) * Real.exp (-w) = Real.Gamma q := by
    rw [Real.Gamma_eq_integral hq]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ mul_comm _ _
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun w : ℝ ↦ w ^ (q - 1) * Real.exp (-w)) 0 hc
  simp only [zero_mul, smul_eq_mul, hΓ] at hchg
  have hpull : ∫ t in Ioi (0 : ℝ), (t * c) ^ (q - 1) * Real.exp (-(t * c)) =
      c ^ (q - 1) * ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-c * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Real.mul_rpow ht.le hc.le, show -(t * c) = -c * t by ring]
    ring
  rw [hpull] at hchg
  have hcr : c ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hval : ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-c * t) =
      (c ^ (q - 1))⁻¹ * (c⁻¹ * Real.Gamma q) := by
    rw [← hchg, inv_mul_cancel_left₀ hcr]
  have hpow : c ^ (-q) = c⁻¹ * (c ^ (q - 1))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
    congr 1
    ring
  rw [hval, hpow]
  ring

private lemma limitKernel_le_const_mul_exp {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {t : ℝ} (ht : 0 < t) (s : ℝ) :
    limitKernel ν t s ≤
      (1 / (Real.pi * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν))) * Real.exp (-t) := by
  have hcos : 0 < Real.cos (Real.pi * ν / 2) := cos_pi_nu_div_two_pos hν0 hν1
  have hle := stableSubDensity_le (α := 2 * ν) (by linarith) (by linarith) ht s
  have hscale : (stableSubScale (2 * ν) t : ℝ) =
      t ^ (1 / ν) * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν) := by
    rw [stableSubScale_of_pos (by linarith) (by linarith) ht]
    have h1 : 2 * ν / 2 = ν := by ring
    have h2 : 2 / (2 * ν) = 1 / ν := by field_simp [hν0.ne']
    rw [h1, h2, Real.mul_rpow ht.le hcos.le]
  have hhalf : 2 * ν / 2 = ν := by ring
  rw [hhalf, hscale] at hle
  have hΓ_inv : 0 < Real.Gamma ν⁻¹ := Real.Gamma_pos_of_pos (inv_pos.mpr hν0)
  have hΓ_add : Real.Gamma (1 + 1 / ν) = ν⁻¹ * Real.Gamma ν⁻¹ := by
    rw [add_comm, one_div, Real.Gamma_add_one (inv_ne_zero hν0.ne')]
  have htpow : 0 < t ^ (1 / ν) := Real.rpow_pos_of_pos ht _
  have hcpow : 0 < (Real.cos (Real.pi * ν / 2)) ^ (1 / ν) := Real.rpow_pos_of_pos hcos _
  have hpre : 0 ≤ (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) := by
    rw [hΓ_add]
    positivity
  calc limitKernel ν t s
      = (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) *
          stableSubDensity (2 * ν) t s := rfl
    _ ≤ (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) *
          (Real.Gamma ν⁻¹ /
            (Real.pi * ν * (t ^ (1 / ν) * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν)))) :=
        mul_le_mul_of_nonneg_left hle hpre
    _ = (1 / (Real.pi * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν))) * Real.exp (-t) := by
        rw [hΓ_add]
        field_simp [htpow.ne', hcpow.ne', hΓ_inv.ne', hν0.ne', Real.pi_ne_zero]

private lemma integrableOn_limitKernel {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ limitKernel ν t s) (Ioi 0) volume := by
  let M : ℝ := 1 / (Real.pi * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν))
  have hm : Measurable (fun t : ℝ ↦ limitKernel ν t s) :=
    (measurable_limitKernel hν0 hν1).comp (measurable_id.prodMk measurable_const)
  have hexp : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-t)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ M * (t ^ ((1 : ℝ) - 1) * Real.exp (-1 * t)))
        (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul zero_lt_one one_pos).const_mul M
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp
  refine hexp.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (limitKernel_nonneg hν0 (le_of_lt ht) s)]
  exact limitKernel_le_const_mul_exp hν0 hν1 ht s

/-! ### 2. Basic properties and uniform density bound -/

/-- Nonnegativity of the limiting density `limitDensity ν s` for all `s : ℝ` when `0 < ν`. -/
theorem limitDensity_nonneg {ν : ℝ} (hν0 : 0 < ν) (s : ℝ) : 0 ≤ limitDensity ν s := by
  rw [limitDensity_def]
  split_ifs with hs
  · refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    exact limitKernel_nonneg hν0 (le_of_lt ht) s
  · exact le_rfl

/-- Vanishing of the limiting density `limitDensity ν s` for `s ≤ 0`. -/
theorem limitDensity_of_nonpos {ν s : ℝ} (hs : s ≤ 0) : limitDensity ν s = 0 := by
  rw [limitDensity_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)

/-- Measurability of the limiting density `limitDensity ν`. -/
theorem measurable_limitDensity {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Measurable (limitDensity ν) := by
  have hf : StronglyMeasurable (Function.uncurry (limitKernel ν)) :=
    (measurable_limitKernel hν0 hν1).stronglyMeasurable
  have hint_meas : Measurable (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), limitKernel ν t s) :=
    (hf.integral_prod_left (μ := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hfun : limitDensity ν = fun s : ℝ ↦ if s ∈ Ioi (0 : ℝ) then
      ∫ t in Ioi (0 : ℝ), limitKernel ν t s else 0 := by
    ext s
    rw [limitDensity_def]
    rfl
  rw [hfun]
  exact Measurable.ite measurableSet_Ioi hint_meas measurable_const

/-- Uniform upper bound on the limiting density `limitDensity ν s` for `0 < ν < 1`. -/
theorem limitDensity_le_const {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (s : ℝ) :
    limitDensity ν s ≤ 1 / (Real.pi * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν)) := by
  let M : ℝ := 1 / (Real.pi * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν))
  have hcos : 0 < Real.cos (Real.pi * ν / 2) := cos_pi_nu_div_two_pos hν0 hν1
  have hMnn : 0 ≤ M := by positivity
  rw [limitDensity_def]
  split_ifs with hs
  · have hexp : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-t)) (Ioi 0) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ M * (t ^ ((1 : ℝ) - 1) * Real.exp (-1 * t)))
          (Ioi 0) volume :=
        (integrableOn_rpow_mul_exp_neg_mul zero_lt_one one_pos).const_mul M
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp
    have hmono := setIntegral_mono_on (integrableOn_limitKernel hν0 hν1 s) hexp measurableSet_Ioi
      fun t ht ↦ limitKernel_le_const_mul_exp hν0 hν1 ht s
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  · exact hMnn

/-! ### 3. Total mass, probability measure, and Lipschitz CDF -/

private lemma lintegral_limitDensity_Ioi {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (limitDensity ν s) = 1 := by
  have hmeas_enn : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (limitKernel ν p.1 p.2)) :=
    (measurable_limitKernel hν0 hν1).ennreal_ofReal
  have hs_eq : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (limitDensity ν s) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (limitKernel ν t s) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hd : limitDensity ν s = ∫ t in Ioi (0 : ℝ), limitKernel ν t s := by
      rw [limitDensity_def]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)
    rw [hd, ofReal_integral_eq_lintegral_ofReal (integrableOn_limitKernel hν0 hν1 s)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ limitKernel_nonneg hν0 ht.le s)]
  rw [hs_eq, lintegral_lintegral_swap
    (f := fun s t ↦ ENNReal.ofReal (limitKernel ν t s))
    (hmeas_enn.comp measurable_swap).aemeasurable]
  have hinner : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (limitKernel ν t s) =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hint : IntegrableOn (fun s : ℝ ↦ limitKernel ν t s) (Ioi 0) volume :=
      (integrableOn_stableSubDensity (2 * ν) t).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
          limitKernel_nonneg hν0 ht.le s),
      show (∫ s in Ioi (0 : ℝ), limitKernel ν t s) =
        ((Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t)) *
          ∫ s in Ioi (0 : ℝ), stableSubDensity (2 * ν) t s from
        integral_const_mul _ _,
      setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) ht, mul_one]
  rw [hinner]
  have hΓ : 0 < Real.Gamma (1 + 1 / ν) := Real.Gamma_pos_of_pos (by positivity)
  have houter_int : IntegrableOn
      (fun t : ℝ ↦ (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t))
      (Ioi 0) volume := by
    have h1 : IntegrableOn
        (fun t : ℝ ↦ (Real.Gamma (1 + 1 / ν))⁻¹ * (t ^ ((1 + 1 / ν) - 1) * Real.exp (-1 * t)))
        (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul (q := 1 + 1 / ν) (c := 1)
        (by positivity) one_pos).const_mul (Real.Gamma (1 + 1 / ν))⁻¹
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [mul_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := ht
        positivity)]
  have hval : ∫ t in Ioi (0 : ℝ),
      (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) = 1 := by
    have h1 : (fun t : ℝ ↦ (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t)) =
        fun t : ℝ ↦ (Real.Gamma (1 + 1 / ν))⁻¹ * (t ^ ((1 + 1 / ν) - 1) * Real.exp (-1 * t)) := by
      ext t
      simp [mul_assoc]
    rw [h1, integral_const_mul, integral_rpow_mul_exp_neg_mul (by positivity) one_pos,
      Real.one_rpow, mul_one, inv_mul_cancel₀ hΓ.ne']
  rw [hval, ENNReal.ofReal_one]

/-- Integrability of `limitDensity ν` on `ℝ` for `0 < ν < 1`. -/
theorem integrable_limitDensity {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Integrable (limitDensity ν) := by
  refine ⟨(measurable_limitDensity hν0 hν1).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_eq : (∫⁻ s : ℝ, ‖limitDensity ν s‖ₑ) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (limitDensity ν s) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s ↦ ?_
    rw [Real.eNorm_eq_ofReal (limitDensity_nonneg hν0 s)]
    by_cases hs : 0 < s
    · simp [hs]
    · simp [hs, limitDensity_of_nonpos (not_lt.mp hs)]
  rw [h_eq, lintegral_limitDensity_Ioi hν0 hν1]
  exact ENNReal.one_lt_top

/-- The integral of `limitDensity ν` over `(0, ∞)` equals `1`. -/
theorem setIntegral_limitDensity_Ioi {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∫ s in Ioi (0 : ℝ), limitDensity ν s = 1 := by
  have hnn : 0 ≤ ∫ s in Ioi (0 : ℝ), limitDensity ν s :=
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦ limitDensity_nonneg hν0 s
  rw [← ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_limitDensity hν0 hν1).integrableOn
      (ae_of_all _ fun s ↦ limitDensity_nonneg hν0 s),
    lintegral_limitDensity_Ioi hν0 hν1]

/-- The integral of `limitDensity ν` over `ℝ` equals `1`. -/
theorem integral_limitDensity {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∫ s : ℝ, limitDensity ν s = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun s hs ↦
      limitDensity_of_nonpos (not_lt.mp (by simpa [mem_Ioi] using hs)),
    setIntegral_limitDensity_Ioi hν0 hν1]

/-- For `0 < ν < 1`, `limitMeasure ν` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_limitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    IsProbabilityMeasure (limitMeasure ν) := by
  constructor
  rw [limitMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h_eq : (∫⁻ s : ℝ, ENNReal.ofReal (limitDensity ν s)) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (limitDensity ν s) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : 0 < s
    · simp [hs]
    · simp [hs, limitDensity_of_nonpos (not_lt.mp hs)]
  rw [h_eq, lintegral_limitDensity_Ioi hν0 hν1]

/-- The limiting measure assigns zero mass to `(-∞, 0]`. -/
theorem limitMeasure_Iic_zero (ν : ℝ) : limitMeasure ν (Iic 0) = 0 := by
  rw [limitMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hzero : ∀ s ∈ Iic (0 : ℝ), ENNReal.ofReal (limitDensity ν s) = 0 := fun s hs ↦ by
    simp [limitDensity_of_nonpos hs]
  rw [setLIntegral_congr_fun measurableSet_Iic hzero, lintegral_zero]

/-- Vanishing of the limiting CDF `limitCdf ν x` for `x ≤ 0`. -/
theorem limitCdf_of_nonpos {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {x : ℝ} (hx : x ≤ 0) :
    limitCdf ν x = 0 := by
  have _ := isProbabilityMeasure_limitMeasure hν0 hν1
  rw [limitCdf_def, cdf_eq_real, measureReal_def]
  have hle : limitMeasure ν (Iic x) ≤ limitMeasure ν (Iic 0) :=
    measure_mono (Iic_subset_Iic.mpr hx)
  rw [limitMeasure_Iic_zero ν, nonpos_iff_eq_zero] at hle
  simp [hle]

/-- Representation of CDF increments `limitCdf ν v - limitCdf ν u` as density integrals. -/
theorem limitCdf_sub_limitCdf_eq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {u v : ℝ} (huv : u ≤ v) :
    limitCdf ν v - limitCdf ν u = ∫ x in Ioc u v, limitDensity ν x := by
  have _ := isProbabilityMeasure_limitMeasure hν0 hν1
  rw [limitCdf_def, limitCdf_def, ← Measure.measureReal_Ioc_eq_cdf_sub (limitMeasure ν) huv,
    measureReal_def, limitMeasure_def, withDensity_apply _ measurableSet_Ioc]
  have h_eq : ENNReal.ofReal (∫ x in Ioc u v, limitDensity ν x) =
      ∫⁻ x in Ioc u v, ENNReal.ofReal (limitDensity ν x) :=
    ofReal_integral_eq_lintegral_ofReal
      ((integrable_limitDensity hν0 hν1).integrableOn (s := Ioc u v))
      (ae_of_all _ fun x ↦ limitDensity_nonneg hν0 x)
  rw [← h_eq, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ limitDensity_nonneg hν0 x)]

/-- Explicit global Lipschitz bound for `limitCdf ν`. -/
theorem abs_limitCdf_sub_le {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (u v : ℝ) :
    |limitCdf ν u - limitCdf ν v| ≤
      (1 / (Real.pi * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν))) * |u - v| := by
  let M : ℝ := 1 / (Real.pi * (Real.cos (Real.pi * ν / 2)) ^ (1 / ν))
  have h_ordered : ∀ {a b : ℝ}, a ≤ b → limitCdf ν b - limitCdf ν a ≤ M * (b - a) := by
    intro a b hab
    rw [limitCdf_sub_limitCdf_eq hν0 hν1 hab]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ M) (Ioc a b) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono := setIntegral_mono_on (integrable_limitDensity hν0 hν1).integrableOn hconst_int
      measurableSet_Ioc fun x _ ↦ limitDensity_le_const hν0 hν1 x
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]
  rcases le_total u v with huv | hvu
  · have hmono : limitCdf ν u ≤ limitCdf ν v := monotone_cdf (limitMeasure ν) huv
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono), abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact h_ordered huv
  · have hmono : limitCdf ν v ≤ limitCdf ν u := monotone_cdf (limitMeasure ν) hvu
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact h_ordered hvu

/-- Existence of a global Lipschitz constant for `limitCdf ν`. -/
theorem lipschitzWith_limitCdf {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : ℝ, |limitCdf ν u - limitCdf ν v| ≤ M * |u - v| := by
  have hcos : 0 < Real.cos (Real.pi * ν / 2) := cos_pi_nu_div_two_pos hν0 hν1
  exact ⟨_, by positivity, fun u v ↦ abs_limitCdf_sub_le hν0 hν1 u v⟩

/-! ### 4. Laplace transform of the limiting distribution -/

/-- The Laplace transform of `limitDensity ν` equals `limitLaplace ν θ` for all `θ ≥ 0`. -/
theorem setIntegral_exp_neg_mul_limitDensity {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) * limitDensity ν x = limitLaplace ν θ := by
  have hmeas_enn : Measurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-(θ * p.2)) * limitKernel ν p.1 p.2)) :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg).mul
      (measurable_limitKernel hν0 hν1)).ennreal_ofReal
  have hint_main : IntegrableOn (fun x : ℝ ↦ Real.exp (-(θ * x)) * limitDensity ν x)
      (Ioi 0) volume := by
    refine (integrable_limitDensity hν0 hν1).integrableOn.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_limitDensity hν0 hν1)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hle1 : Real.exp (-(θ * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.le])
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (limitDensity_nonneg hν0 x))]
      exact mul_le_of_le_one_left (limitDensity_nonneg hν0 x) hle1
  have hlhs : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) * limitDensity ν x) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(θ * x)) * limitKernel ν t x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_main
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
        mul_nonneg (Real.exp_pos _).le (limitDensity_nonneg hν0 x))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-(θ * x)) * limitKernel ν t x)
        (Ioi 0) volume :=
      (integrableOn_limitKernel hν0 hν1 x).const_mul _
    have hd : Real.exp (-(θ * x)) * limitDensity ν x =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(θ * x)) * limitKernel ν t x := by
      rw [limitDensity_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_Ioi.mp hx))),
        integral_const_mul]
      rfl
    rw [hd, ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.exp_pos _).le (limitKernel_nonneg hν0 ht.le x))]
  have hswap : (∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(θ * x)) * limitKernel ν t x)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(θ * x)) * limitKernel ν t x) := by
    rw [lintegral_lintegral_swap (f := fun x t ↦
      ENNReal.ofReal (Real.exp (-(θ * x)) * limitKernel ν t x))]
    exact (hmeas_enn.comp measurable_swap).aemeasurable
  have hrhs_inner : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(θ * x)) * limitKernel ν t x)) =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) *
          Real.exp (-(1 + θ ^ ν) * t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(θ * x)) * limitKernel ν t x)
        (Ioi 0) volume := by
      refine ((integrableOn_stableSubDensity (2 * ν) t).const_mul
        ((Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t))).mono' ?_ ?_
      · exact ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg).measurable.mul
          ((measurable_limitKernel hν0 hν1).comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hle1 : Real.exp (-(θ * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.le])
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (limitKernel_nonneg hν0 ht.le x))]
        exact mul_le_of_le_one_left (limitKernel_nonneg hν0 ht.le x) hle1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
        mul_nonneg (Real.exp_pos _).le (limitKernel_nonneg hν0 ht.le x))]
    have hpull : ∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) * limitKernel ν t x =
        ((Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t)) *
          ∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) * stableSubDensity (2 * ν) t x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [limitKernel]
      ring
    rw [hpull, laplace_stableSubDensity (by linarith) (by linarith) ht hθ]
    have hnu : 2 * ν / 2 = ν := by ring
    rw [hnu]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring_nf
  have hc : 0 < 1 + θ ^ ν := by positivity
  have hΓ : 0 < Real.Gamma (1 + 1 / ν) := Real.Gamma_pos_of_pos (by positivity)
  have houter_int : IntegrableOn
      (fun t : ℝ ↦ (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-(1 + θ ^ ν) * t))
      (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ (Real.Gamma (1 + 1 / ν))⁻¹ *
          (t ^ ((1 + 1 / ν) - 1) * Real.exp (-(1 + θ ^ ν) * t))) (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul (q := 1 + 1 / ν) (c := 1 + θ ^ ν)
        (by positivity) hc).const_mul (Real.Gamma (1 + 1 / ν))⁻¹
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [mul_assoc]
  have hval : ∫ t in Ioi (0 : ℝ),
      (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-(1 + θ ^ ν) * t) =
      limitLaplace ν θ := by
    have h1 : (fun t : ℝ ↦ (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) *
          Real.exp (-(1 + θ ^ ν) * t)) =
        fun t : ℝ ↦ (Real.Gamma (1 + 1 / ν))⁻¹ *
          (t ^ ((1 + 1 / ν) - 1) * Real.exp (-(1 + θ ^ ν) * t)) := by
      ext t
      simp [mul_assoc]
    rw [h1, integral_const_mul, integral_rpow_mul_exp_neg_mul (by positivity) hc,
      ← mul_assoc, inv_mul_cancel₀ hΓ.ne', one_mul, limitLaplace_def]
  have h_enn_eq : ENNReal.ofReal (∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) * limitDensity ν x) =
      ENNReal.ofReal (limitLaplace ν θ) := by
    rw [hlhs, hswap, hrhs_inner,
      ← ofReal_integral_eq_lintegral_ofReal houter_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          have ht0 : 0 < t := ht
          positivity),
      hval]
  have hlhs_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) * limitDensity ν x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (limitDensity_nonneg hν0 x)
  have hrhs_nn : 0 ≤ limitLaplace ν θ := by
    rw [limitLaplace_def]
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp h_enn_eq

/-- The Laplace transform of `limitMeasure ν` equals `limitLaplace ν θ` for all `θ ≥ 0`. -/
theorem integral_exp_neg_mul_limitMeasure {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x : ℝ, Real.exp (-(θ * x)) ∂(limitMeasure ν) = limitLaplace ν θ := by
  rw [limitMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_limitDensity hν0 hν1).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq : (fun x : ℝ ↦ (ENNReal.ofReal (limitDensity ν x)).toReal • Real.exp (-(θ * x))) =
      fun x : ℝ ↦ Real.exp (-(θ * x)) * limitDensity ν x := by
    ext x
    rw [ENNReal.toReal_ofReal (limitDensity_nonneg hν0 x), smul_eq_mul, mul_comm]
  rw [h_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
      simp [limitDensity_of_nonpos (not_lt.mp (by simpa [mem_Ioi] using hx))],
    setIntegral_exp_neg_mul_limitDensity hν0 hν1 hθ]

/-! ### 5. Complex Gamma Laplace integral and characteristic function -/

/-- Analytic continuation of the Gamma Laplace integral to the right half-plane `0 < w.re`. -/
theorem integral_Ioi_rpow_mul_cexp_neg_mul {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-w * (t : ℂ)) =
      (Real.Gamma a : ℂ) * w ^ (-(a : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let f : ℂ → ℂ := fun z ↦
    ∫ t in Ioi (0 : ℝ), ((t ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))
  let g : ℂ → ℂ := fun z ↦ (Real.Gamma a : ℂ) * z ^ (-(a : ℂ))
  have hU_open : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy c d hc hd hcd
    change 0 < (c • x + d • y).re
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    have hre : (c • x + d • y).re = c * x.re + d * y.re := by simp
    rw [hre]
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · have hd1 : d = 1 := by linarith
      simpa [hd1] using hy'
    · have h1 : 0 < c * x.re := mul_pos hcpos hx'
      have h2 : 0 ≤ d * y.re := mul_nonneg hd hy'.le
      linarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have hg_an : AnalyticOnNhd ℂ g U :=
    analyticOnNhd_const.mul (analyticOnNhd_id.cpow analyticOnNhd_const fun z hz ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl hz))
  have hf_diff : DifferentiableOn ℂ f U := by
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz₀'
    let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let F : ℂ → ℝ → ℂ := fun z t ↦ ((t ^ (a - 1) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z t ↦ -((t ^ a : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))
    let bound : ℝ → ℝ := fun t ↦ t ^ a * Real.exp (-r * t)
    have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦
      ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const (a - 1))).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    have hF_int : Integrable (F z₀) μ := by
      refine (integrableOn_rpow_mul_exp_neg_mul ha hz₀').mono' (hF_meas z₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        Complex.norm_exp]
      simp [Complex.neg_re, mul_comm z₀.re t]
    have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
      ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const a)).neg.mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have hre_dist : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have hz_re : r ≤ z.re := by
        have hlt : ‖z - z₀‖ < r := mem_ball_iff_norm.mp hz
        have hsub : -r ≤ z.re - z₀.re := (abs_le.mp (hre_dist.trans hlt.le)).1
        have hr_eq : z₀.re - r = r := by dsimp [r]; ring
        linarith
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        Complex.norm_exp]
      have hre_exp : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.le]))
        (Real.rpow_nonneg ht.le _)
    have hbound_int : Integrable bound μ := by
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (a + 1 - 1) * Real.exp (-r * t)) (Ioi 0) volume :=
        integrableOn_rpow_mul_exp_neg_mul (q := a + 1) (c := r) (by linarith) hr
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simp [bound]
    have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · t) (F' z t) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_neg z).mul_const (t : ℂ))
      have hd2 := (hd1.cexp).const_mul ((t ^ (a - 1) : ℝ) : ℂ)
      refine hd2.congr_deriv ?_
      have hpow : t ^ (a - 1) * t = t ^ a := by
        have := Real.rpow_sub_one ht.ne' a
        field_simp [ht.ne'] at this ⊢
        linarith
      calc ((t ^ (a - 1) : ℝ) : ℂ) * (Complex.exp (-z * (t : ℂ)) * (-(t : ℂ)))
          = -(((t ^ (a - 1) * t : ℝ) : ℂ)) * Complex.exp (-z * (t : ℂ)) := by
            push_cast
            ring
        _ = F' z t := by rw [hpow]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int
      h_diff).2.differentiableAt.differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ f U := hf_diff.analyticOnNhd hU_open
  have hreal : ∀ {x : ℝ}, 0 < x → f (x : ℂ) = g (x : ℂ) := by
    intro x hx
    have hfn : f (x : ℂ) = ∫ t in Ioi (0 : ℝ), ((t ^ (a - 1) * Real.exp (-x * t) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show (-(x : ℂ) * (t : ℂ)) = ((-x * t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [hfn, integral_complex_ofReal, integral_rpow_mul_exp_neg_mul ha hx]
    simp only [g]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.le (-a)]
    simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    have hseq : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).comp hlim, ?_⟩
      filter_upwards with n
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hgt : (1 : ℝ) < 1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by linarith
      exact fun heq ↦ hgt.ne' (Complex.ofReal_injective heq)
    refine hseq.frequently (Filter.Eventually.of_forall fun n ↦ ?_).frequently
    have hpos : (0 : ℝ) < 1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    exact hreal hpos
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hU_conn (by simp [U]) hfreq hw

private lemma stableSubCharExp_eq (α u : ℝ) :
    stableSubCharExp α u =
      ((-(Real.cos (Real.pi * (α / 2) / 2) * |u| ^ (α / 2)) : ℝ) : ℂ) +
        (((Real.sign u * (Real.cos (Real.pi * (α / 2) / 2) * |u| ^ (α / 2)) *
          Real.tan (Real.pi * (α / 2) / 2) : ℝ) : ℂ) * Complex.I) := rfl

private lemma neg_stableSubCharExp_eq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (u : ℝ) :
    -stableSubCharExp (2 * ν) u = (-(u : ℂ) * Complex.I) ^ (ν : ℂ) := by
  have hcos : 0 < Real.cos (Real.pi * ν / 2) := cos_pi_nu_div_two_pos hν0 hν1
  have htan : Real.cos (Real.pi * ν / 2) * Real.tan (Real.pi * ν / 2) =
      Real.sin (Real.pi * ν / 2) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']
  have hhalf : 2 * ν / 2 = ν := by ring
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hsign : Real.sign u = -1 := Real.sign_of_neg hu
    have hnorm : ‖-(u : ℂ) * Complex.I‖ = |u| := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have harg : Complex.arg (-(u : ℂ) * Complex.I) = Real.pi / 2 := by
      rw [Complex.arg_eq_pi_div_two_iff]
      simp [hu]
    rw [Complex.cpow_ofReal, hnorm, harg, div_mul_eq_mul_div,
      show Real.pi * ν / 2 = Real.pi * (2 * ν / 2) / 2 by ring,
      stableSubCharExp_eq, hhalf, hsign,
      show -1 * (Real.cos (Real.pi * ν / 2) * |u| ^ ν) * Real.tan (Real.pi * ν / 2) =
        -(|u| ^ ν * (Real.cos (Real.pi * ν / 2) * Real.tan (Real.pi * ν / 2))) by ring, htan]
    push_cast
    ring
  · simp [stableSubCharExp_zero (by linarith : 0 < 2 * ν),
      Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hν0.ne')]
  · have hsign : Real.sign u = 1 := Real.sign_of_pos hu
    have hnorm : ‖-(u : ℂ) * Complex.I‖ = |u| := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have harg : Complex.arg (-(u : ℂ) * Complex.I) = -(Real.pi / 2) := by
      rw [Complex.arg_eq_neg_pi_div_two_iff]
      simp [hu]
    rw [Complex.cpow_ofReal, hnorm, harg, neg_mul, div_mul_eq_mul_div, Real.cos_neg, Real.sin_neg,
      stableSubCharExp_eq, hhalf, hsign, one_mul,
      mul_right_comm (Real.cos _) (|u| ^ ν) (Real.tan _), htan]
    push_cast
    ring

/-- Explicit polar evaluation of `(-(u : ℂ) * Complex.I) ^ (ν : ℂ)` for `u > 0`. -/
theorem neg_mul_I_cpow_eq_of_pos {ν u : ℝ} (hu : 0 < u) :
    (-(u : ℂ) * Complex.I) ^ (ν : ℂ) =
      ((u ^ ν : ℝ) : ℂ) * Complex.exp (-(Real.pi * ν / 2 : ℝ) * Complex.I) := by
  have hnorm : ‖-(u : ℂ) * Complex.I‖ = u := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos hu]
  have harg : Complex.arg (-(u : ℂ) * Complex.I) = -(Real.pi / 2) := by
    rw [Complex.arg_eq_neg_pi_div_two_iff]
    simp [hu]
  rw [Complex.cpow_ofReal, hnorm, harg, neg_mul, div_mul_eq_mul_div,
    ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]

/-- Characteristic function of `limitMeasure ν` for all `u : ℝ`. -/
theorem charFun_limitMeasure_eq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (u : ℝ) :
    charFun (limitMeasure ν) u =
      (1 + (-(u : ℂ) * Complex.I) ^ (ν : ℂ)) ^ (-(1 + 1 / ν : ℂ)) := by
  let H : ℝ → ℝ → ℂ := fun s t ↦
    ((limitKernel ν t s : ℝ) : ℂ) * Complex.exp (((u * s : ℝ) : ℂ) * Complex.I)
  have hH_meas : Measurable (Function.uncurry H) := by
    have hm_ker : Measurable (fun p : ℝ × ℝ ↦ ((limitKernel ν p.2 p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_limitKernel hν0 hν1).comp measurable_swap)
    have hm_exp : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (((u * p.1 : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_fst)).mul measurable_const)
    exact hm_ker.mul hm_exp
  have hH_int : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hH_meas.eNorm.aemeasurable]
    have hnorm : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ‖H s t‖ₑ) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (limitDensity ν s) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have h_eq : ∫⁻ t in Ioi (0 : ℝ), ‖H s t‖ₑ =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (limitKernel ν t s) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have h_nrm : ‖H s t‖ = limitKernel ν t s := by
          dsimp only [H]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (limitKernel_nonneg hν0 ht.le s),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [eNorm_eq_nnNorm, ← Real.eNorm_eq_ofReal (limitKernel_nonneg hν0 ht.le s),
          eNorm_eq_nnNorm]
        congr 1
        apply NNReal.coe_injective
        simpa [coe_nnNorm, Real.norm_of_nonneg (limitKernel_nonneg hν0 ht.le s)] using h_nrm
      have hd : limitDensity ν s = ∫ t in Ioi (0 : ℝ), limitKernel ν t s := by
        rw [limitDensity_def]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)
      rw [h_eq, hd, ofReal_integral_eq_lintegral_ofReal (integrableOn_limitKernel hν0 hν1 s)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ limitKernel_nonneg hν0 ht.le s)]
    change (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ‖H s t‖ₑ) < ∞
    rw [hnorm, lintegral_limitDensity_Ioi hν0 hν1]
    exact ENNReal.one_lt_top
  have hcf : charFun (limitMeasure ν) u = ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), H s t := by
    rw [charFun_apply_real, limitMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_limitDensity hν0 hν1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_eq : (fun s : ℝ ↦ (ENNReal.ofReal (limitDensity ν s)).toReal •
          Complex.exp ((u : ℂ) * (s : ℂ) * Complex.I)) =
        fun s : ℝ ↦ ((limitDensity ν s : ℝ) : ℂ) *
          Complex.exp (((u * s : ℝ) : ℂ) * Complex.I) := by
      ext s
      rw [ENNReal.toReal_ofReal (limitDensity_nonneg hν0 s), Complex.real_smul]
      simp [mul_assoc]
    rw [h_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun s hs ↦ by
        simp [limitDensity_of_nonpos (not_lt.mp (by simpa [mem_Ioi] using hs))]]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have h_inner : ∫ t in Ioi (0 : ℝ), H s t =
        ((limitDensity ν s : ℝ) : ℂ) * Complex.exp (((u * s : ℝ) : ℂ) * Complex.I) := by
      dsimp only [H]
      rw [integral_mul_const, integral_complex_ofReal, limitDensity_def,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_Ioi.mp hs))]
      rfl
    exact h_inner.symm
  rw [hcf, integral_integral_swap hH_int]
  have h_sub_int : ∀ {t : ℝ}, 0 < t →
      ∫ s in Ioi (0 : ℝ), H s t =
        (((Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * stableSubCharExp (2 * ν) u) := by
    intro t ht
    have hpull : ∫ s in Ioi (0 : ℝ), H s t =
        (((Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) : ℝ) : ℂ) *
          ∫ s in Ioi (0 : ℝ), ((stableSubDensity (2 * ν) t s : ℝ) : ℂ) *
            Complex.exp (((u * s : ℝ) : ℂ) * Complex.I) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [H, limitKernel]
      push_cast
      ring
    have hcf_sub : ∫ s in Ioi (0 : ℝ), ((stableSubDensity (2 * ν) t s : ℝ) : ℂ) *
          Complex.exp (((u * s : ℝ) : ℂ) * Complex.I) =
        charFun (stableSubMeasure (2 * ν) t) u := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          have hs' : s ≤ 0 := not_lt.mp (by simpa [mem_Ioi] using hs)
          simp [stableSubDensity_of_nonpos_right (by linarith : 0 < 2 * ν)
            (by linarith : 2 * ν < 2) t hs'],
        charFun_apply_real, stableSubMeasure_eq_withDensity (by linarith) (by linarith) ht,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_stableSubDensity (2 * ν) t).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1
      ext s
      rw [ENNReal.toReal_ofReal (stableSubDensity_nonneg (2 * ν) t s), Complex.real_smul]
      simp [mul_assoc]
    rw [hpull, hcf_sub, charFun_stableSubMeasure_eq_exp (by linarith) (by linarith) ht.le u]
  have houter_eq : ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), H s t =
      ((Real.Gamma (1 + 1 / ν))⁻¹ : ℂ) * ∫ t in Ioi (0 : ℝ),
        ((t ^ ((1 + 1 / ν) - 1) : ℝ) : ℂ) *
          Complex.exp (-(1 - stableSubCharExp (2 * ν) u) * (t : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [h_sub_int ht]
    push_cast
    rw [mul_assoc _ (Complex.exp (-↑t)) _, ← Complex.exp_add]
    have hpow_eq : (1 + 1 / ν) - 1 = 1 / ν := by ring
    rw [hpow_eq]
    have hexp_eq : (-t : ℂ) + (t : ℂ) * stableSubCharExp (2 * ν) u =
        -(1 - stableSubCharExp (2 * ν) u) * (t : ℂ) := by ring
    rw [hexp_eq]
    ring
  have hw_re : 0 < (1 - stableSubCharExp (2 * ν) u).re := by
    have hcos : 0 < Real.cos (Real.pi * ν / 2) := cos_pi_nu_div_two_pos hν0 hν1
    have hre : (1 - stableSubCharExp (2 * ν) u).re =
        1 + Real.cos (Real.pi * ν / 2) * |u| ^ ν := by
      rw [stableSubCharExp_eq]
      simp only [show 2 * ν / 2 = ν by ring, Complex.sub_re, Complex.one_re,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, sub_neg_eq_add]
    rw [hre]
    positivity
  have hΓ : 0 < Real.Gamma (1 + 1 / ν) := Real.Gamma_pos_of_pos (by positivity)
  rw [houter_eq, integral_Ioi_rpow_mul_cexp_neg_mul (by positivity) hw_re,
    ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hΓ.ne',
    Complex.ofReal_one, one_mul, sub_eq_add_neg, neg_stableSubCharExp_eq hν0 hν1 u]
  push_cast
  rfl

/-- Polar form of the characteristic function of `limitMeasure ν` for `u > 0`. -/
theorem charFun_limitMeasure_of_pos {ν u : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hu : 0 < u) :
    charFun (limitMeasure ν) u =
      (1 + ((u ^ ν : ℝ) : ℂ) * Complex.exp (-(Real.pi * ν / 2 : ℝ) * Complex.I)) ^
        (-(1 + 1 / ν : ℂ)) := by
  rw [charFun_limitMeasure_eq hν0 hν1 u, neg_mul_I_cpow_eq_of_pos hu]

end Papers.arxiv_2108_12180

end

end
