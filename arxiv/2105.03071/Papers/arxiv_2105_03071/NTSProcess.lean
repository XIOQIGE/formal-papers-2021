module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ParametricStable
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import PaperLib.Probability.LevyProcess.SubordinatorFourier
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2105_03071.MixturesAndNTS
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Transforms

/-!
# Classical Tempered Stable Subordinators and Normal Tempered Stable Processes

Formalization of the classical tempered stable (CTS) subordinator and Normal Tempered Stable (NTS)
process results in Section 2.1 of Piergiacomo Sabino, *Normal Tempered Stable Processes and the
Pricing of Energy Derivatives* (`Sabino_NCTS.tex`):
unit-mean variance-$\nu$ CTS subordinators (`Papers.arxiv_2105_03071.ntsSubordinatorMeasure`), and
Normal Tempered Stable (NTS) processes (`Papers.arxiv_2105_03071.ntsProcess`) with the $\alpha =
1/2$
Normal Inverse Gaussian (NIG) specialization (`Papers.arxiv_2105_03071.nts_nig_specialization`).

## Main declarations

* `Papers.arxiv_2105_03071.ntsSubordinatorDensity`,
  `Papers.arxiv_2105_03071.ntsSubordinatorMeasure`,
  `Papers.arxiv_2105_03071.ntsSubordinatorMeasure_eq_temperedStableLevyMeasure`,
  `Papers.arxiv_2105_03071.isSubordinatorLevyMeasure_ntsSubordinatorMeasure`,
  `Papers.arxiv_2105_03071.ntsSubordinator_laplace_exponent`,
  `Papers.arxiv_2105_03071.ntsSubordinator_mean_eq_one`,
  `Papers.arxiv_2105_03071.ntsSubordinator_variance_eq_nu`,
  `Papers.arxiv_2105_03071.ntsSubordinator_half_eq_inverseGaussianLevyMeasure`,
  `Papers.arxiv_2105_03071.unscaledNtsSubordinatorDensity`,
  `Papers.arxiv_2105_03071.not_integrableOn_mul_unscaledNtsSubordinatorDensity`.
* `Papers.arxiv_2105_03071.ntsCharExp`, `Papers.arxiv_2105_03071.ntsLaw`,
  `Papers.arxiv_2105_03071.ntsProcess`,
  `Papers.arxiv_2105_03071.isLevyProcess_ntsProcess`,
  `Papers.arxiv_2105_03071.charFun_subordinatedBrownianMotion_nts`,
  `Papers.arxiv_2105_03071.charFun_ntsProcess`,
  `Papers.arxiv_2105_03071.charFun_map_ntsProcess`,
  `Papers.arxiv_2105_03071.ntsCharExp_half_eq_nig`,
  `Papers.arxiv_2105_03071.hasLaw_ntsSubordinator_half`,
  `Papers.arxiv_2105_03071.nts_nig_specialization`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 2.1):
  * `\label{eq:cts:density}` and `\label{eq:cts:sub:density}`:
    `Papers.arxiv_2105_03071.ntsSubordinatorDensity`,
    `Papers.arxiv_2105_03071.ntsSubordinatorMeasure`,
    `Papers.arxiv_2105_03071.ntsSubordinatorMeasure_eq_temperedStableLevyMeasure`,
    `Papers.arxiv_2105_03071.isSubordinatorLevyMeasure_ntsSubordinatorMeasure`,
    `Papers.arxiv_2105_03071.ntsSubordinator_laplace_exponent`,
    `Papers.arxiv_2105_03071.ntsSubordinator_mean_eq_one`,
    `Papers.arxiv_2105_03071.ntsSubordinator_variance_eq_nu`,
    `Papers.arxiv_2105_03071.ntsSubordinator_half_eq_inverseGaussianLevyMeasure`,
    `Papers.arxiv_2105_03071.unscaledNtsSubordinatorDensity`,
    `Papers.arxiv_2105_03071.not_integrableOn_mul_unscaledNtsSubordinatorDensity`.
  * `\label{eq:che:ncts}`: `Papers.arxiv_2105_03071.ntsCharExp`,
    `Papers.arxiv_2105_03071.ntsLaw`,
    `Papers.arxiv_2105_03071.ntsProcess`, `Papers.arxiv_2105_03071.isLevyProcess_ntsProcess`,
    `Papers.arxiv_2105_03071.charFun_ntsProcess`,
    `Papers.arxiv_2105_03071.nts_nig_specialization`.

## Formalization Notes

* In `Sabino_NCTS.tex`, the exponential numerator is typeset as
  $e^{-(1-\alpha)/\nu}$ rather than $e^{-(1-\alpha) x / \nu}$; without $x$ in the exponent,
  $\int_0^\infty x \ell_L(x)\,dx = \infty$ diverges instead of giving $\mathbb{E}[L(1)] = 1$
  (`Papers.arxiv_2105_03071.not_integrableOn_mul_unscaledNtsSubordinatorDensity`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### Part 3: Classical tempered stable (CTS) subordinators -/

section NTSSubordinator

/-- **Unit-mean, variance-$\nu$ CTS subordinator Lévy density**
$\ell_L(x) = \frac{1}{\Gamma(1 - \alpha)} \left(\frac{1 - \alpha}{\nu}\right)^{1 - \alpha}
\frac{e^{-(1 - \alpha) x / \nu}}{x^{1 + \alpha}} \mathbf{1}_{x > 0}$
for $0 < \alpha < 1$ and $\nu > 0$ (zero elsewhere). -/
def ntsSubordinatorDensity (α ν x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < ν ∧ 0 < x then
    (1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α) *
      Real.exp (-((1 - α) / ν * x)) / x ^ (1 + α)
  else 0

/-- Defining equation for `Papers.arxiv_2105_03071.ntsSubordinatorDensity`. -/
theorem ntsSubordinatorDensity_def (α ν x : ℝ) :
    ntsSubordinatorDensity α ν x =
      if 0 < α ∧ α < 1 ∧ 0 < ν ∧ 0 < x then
        (1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α) *
          Real.exp (-((1 - α) / ν * x)) / x ^ (1 + α)
      else 0 := rfl

/-- Evaluation of `Papers.arxiv_2105_03071.ntsSubordinatorDensity` on the positive parameter
domain. -/
@[simp, grind =] theorem ntsSubordinatorDensity_of_pos {α ν x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hx : 0 < x) :
    ntsSubordinatorDensity α ν x =
      (1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α) *
        Real.exp (-((1 - α) / ν * x)) / x ^ (1 + α) := ite_eq_left ⟨hα0, hα1, hν, hx⟩

/-- Vanishing of `Papers.arxiv_2105_03071.ntsSubordinatorDensity` on the nonpositive half-line. -/
@[simp, grind =] theorem ntsSubordinatorDensity_of_nonpos {α ν x : ℝ} (hx : x ≤ 0) :
    ntsSubordinatorDensity α ν x = 0 := ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2

/-- Nonnegativity of `Papers.arxiv_2105_03071.ntsSubordinatorDensity`. -/
theorem ntsSubordinatorDensity_nonneg (α ν x : ℝ) : 0 ≤ ntsSubordinatorDensity α ν x := by
  rw [ntsSubordinatorDensity_def]; split_ifs with h
  · have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith [h.2.1])
    have hb : 0 < (1 - α) / ν := div_pos (by linarith [h.2.1]) h.2.2.1
    exact div_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hΓ.le)
      (Real.rpow_nonneg hb.le _)) (Real.exp_nonneg _)) (Real.rpow_nonneg h.2.2.2.le _)
  · exact le_rfl

/-- Measurability of `Papers.arxiv_2105_03071.ntsSubordinatorDensity α ν`. -/
@[fun_prop] theorem measurable_ntsSubordinatorDensity (α ν : ℝ) :
    Measurable (ntsSubordinatorDensity α ν) := by
  by_cases hp : 0 < α ∧ α < 1 ∧ 0 < ν
  · have heq : ntsSubordinatorDensity α ν = fun x : ℝ ↦
        if 0 < x then (1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α) *
          Real.exp (-((1 - α) / ν * x)) / x ^ (1 + α) else 0 := by
      ext x; exact if_ctx_congr (by simp [hp]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [heq]; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · have heq : ntsSubordinatorDensity α ν = fun _ ↦ 0 := by
      ext x; exact ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
    rw [heq]; exact measurable_const

/-- **Unit-mean, variance-$\nu$ CTS subordinator Lévy measure**
`volume.withDensity (ENNReal.ofReal ∘ ntsSubordinatorDensity α ν)`. -/
def ntsSubordinatorMeasure (α ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (ntsSubordinatorDensity α ν x))

/-- Defining equation for `Papers.arxiv_2105_03071.ntsSubordinatorMeasure`. -/
theorem ntsSubordinatorMeasure_def (α ν : ℝ) :
    ntsSubordinatorMeasure α ν =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ntsSubordinatorDensity α ν x)) := rfl

/-- Every `ntsSubordinatorMeasure α ν` is $\sigma$-finite. -/
instance instSigmaFiniteNtsSubordinatorMeasure (α ν : ℝ) :
    SigmaFinite (ntsSubordinatorMeasure α ν) := by
  rw [ntsSubordinatorMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- **Identification with the general tempered stable Lévy measure**: for $0 < \alpha < 1$ and
$\nu > 0$, `ntsSubordinatorMeasure α ν` equals `temperedStableLevyMeasure α c β` with
$\beta = (1 - \alpha) / \nu$ and $c = \beta^{1 - \alpha} / \Gamma(1 - \alpha)$. -/
theorem ntsSubordinatorMeasure_eq_temperedStableLevyMeasure {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) :
    ntsSubordinatorMeasure α ν =
      temperedStableLevyMeasure α
        ((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) ((1 - α) / ν) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hβ : 0 < (1 - α) / ν := div_pos (by linarith) hν
  have hc : 0 < (1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α) := by positivity
  rw [ntsSubordinatorMeasure_def, temperedStableLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; congr 1
  by_cases hx : 0 < x
  · rw [ntsSubordinatorDensity_of_pos hα0 hα1 hν hx,
      temperedStableLevyDensity_of_pos hα0 (by linarith) hc hβ hx, add_comm]
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [ntsSubordinatorDensity_of_nonpos hx', temperedStableLevyDensity_of_nonpos hx']

/-- **Subordinator Lévy measure verification**: for $0 < \alpha < 1$ and $\nu > 0$,
`ntsSubordinatorMeasure α ν` is a subordinator Lévy measure. -/
theorem isSubordinatorLevyMeasure_ntsSubordinatorMeasure {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) :
    IsSubordinatorLevyMeasure (ntsSubordinatorMeasure α ν) := by
  let β : ℝ := (1 - α) / ν
  let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hβ : 0 < β := div_pos (by linarith) hν
  have hc : 0 < c := by positivity
  rw [ntsSubordinatorMeasure_def]
  refine isSubordinatorLevyMeasure_withDensity (measurable_ntsSubordinatorDensity α ν)
    (ntsSubordinatorDensity_nonneg α ν) (fun _ hx ↦ ntsSubordinatorDensity_of_nonpos hx) ?_ ?_
  · refine (((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr
      (by linarith : -1 < -α)).const_mul c).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
    rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (ntsSubordinatorDensity_nonneg α ν x)),
      ntsSubordinatorDensity_of_pos hα0 hα1 hν hx.1]
    have hexp : Real.exp (-(β * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have hrpow : x / x ^ (1 + α) = x ^ (-α) := by
      simpa [Real.rpow_one, sub_add_cancel_left] using (Real.rpow_sub hx.1 1 (1 + α)).symm
    change x * (c * Real.exp (-(β * x)) / x ^ (1 + α)) ≤ c * x ^ (-α)
    calc x * (c * Real.exp (-(β * x)) / x ^ (1 + α))
      _ = c * Real.exp (-(β * x)) * (x / x ^ (1 + α)) := by ring
      _ ≤ c * 1 * x ^ (-α) := by
          rw [hrpow]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp hc.le) (Real.rpow_nonneg hx.1.le _)
      _ = c * x ^ (-α) := by ring
  · refine (((integrableOn_exp_mul_Ioi (by linarith : -β < 0) 0).mono_set
      (Ici_subset_Ioi.mpr zero_lt_one)).const_mul c).mono'
      (measurable_ntsSubordinatorDensity α ν).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    rw [Real.norm_of_nonneg (ntsSubordinatorDensity_nonneg α ν x),
      ntsSubordinatorDensity_of_pos hα0 hα1 hν (zero_lt_one.trans_le hx), neg_mul]
    exact div_le_self (mul_nonneg hc.le (Real.exp_nonneg _)) (Real.one_le_rpow hx (by linarith))

private lemma mul_ntsSubordinatorDensity_eq_gammaPDFReal {α ν x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hx : 0 < x) :
    x * ntsSubordinatorDensity α ν x = gammaPDFReal (1 - α) ((1 - α) / ν) x := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    ntsSubordinatorDensity_of_pos hα0 hα1 hν hx]
  have hrpow : x / x ^ (1 + α) = x ^ ((1 - α) - 1) := by
    simpa [Real.rpow_one, show (1 : ℝ) - (1 + α) = (1 - α) - 1 by ring] using
      (Real.rpow_sub hx 1 (1 + α)).symm
  calc x * (1 / Real.Gamma (1 - α) * ((1 - α) / ν) ^ (1 - α) *
        Real.exp (-((1 - α) / ν * x)) / x ^ (1 + α))
    _ = ((1 - α) / ν) ^ (1 - α) / Real.Gamma (1 - α) *
          (x / x ^ (1 + α)) * Real.exp (-((1 - α) / ν * x)) := by ring
    _ = ((1 - α) / ν) ^ (1 - α) / Real.Gamma (1 - α) *
          x ^ (1 - α - 1) * Real.exp (-((1 - α) / ν * x)) := by rw [hrpow]

/-- Complex Laplace exponent of `ntsSubordinatorMeasure α ν` on the right half-plane `0 ≤ w.re`. -/
theorem ntsSubordinator_complex_laplace {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) {w : ℂ} (hw : 0 ≤ w.re) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Complex.exp (-w * (x : ℂ))) ∂(ntsSubordinatorMeasure α ν) =
      ((1 - α) / (α * ν) : ℝ) * ((1 + (ν : ℂ) * w / ((1 - α : ℝ) : ℂ)) ^ (α : ℂ) - 1) := by
  let β : ℝ := (1 - α) / ν
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  rw [ntsSubordinatorMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_ntsSubordinatorDensity α ν).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ntsSubordinatorDensity_nonneg α ν _), Complex.real_smul]
  have hftc_s : ∀ x : ℝ, (ntsSubordinatorDensity α ν x : ℂ) * (1 - Complex.exp (-w * (x : ℂ))) =
      ∫ s in (0 : ℝ)..1, (w * ((x * ntsSubordinatorDensity α ν x : ℝ) : ℂ) *
        Complex.exp (-w * (s : ℂ) * (x : ℂ))) := by
    intro x
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ -Complex.exp (-w * (u : ℂ) * (x : ℂ)))
          (w * (x : ℂ) * Complex.exp (-w * (s : ℂ) * (x : ℂ))) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ ↦ -w * (u : ℂ) * (x : ℂ)) (-w * (x : ℂ)) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-w)).mul_const (x : ℂ)
      convert (h1.cexp).neg using 1; ring
    simp_rw [show ∀ s : ℝ, w * ((x * ntsSubordinatorDensity α ν x : ℝ) : ℂ) *
        Complex.exp (-w * (s : ℂ) * (x : ℂ)) =
      (ntsSubordinatorDensity α ν x : ℂ) * (w * (x : ℂ) * Complex.exp (-w * (s : ℂ) * (x : ℂ))) by
        intro s; push_cast; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦
        w * (x : ℂ) * Complex.exp (-w * (s : ℂ) * (x : ℂ))).intervalIntegrable _ _)]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero]; ring
  have hswap : ∫ x in Ioi (0 : ℝ),
        (ntsSubordinatorDensity α ν x : ℂ) * (1 - Complex.exp (-w * (x : ℂ))) =
      ∫ s in (0 : ℝ)..1, ∫ x in Ioi (0 : ℝ), w * ((x * ntsSubordinatorDensity α ν x : ℝ) : ℂ) *
        Complex.exp (-w * (s : ℂ) * (x : ℂ)) := by
    simp_rw [hftc_s, intervalIntegral.integral_of_le zero_le_one]
    have hx_int : IntegrableOn (fun x : ℝ ↦ x * ntsSubordinatorDensity α ν x) (Ioi 0) := by
      have hprob : IsProbabilityMeasure (gammaMeasure (1 - α) β) :=
        isProbabilityMeasure_gammaMeasure h1α hβ
      have hg : Integrable (fun x : ℝ ↦ gammaPDFReal (1 - α) β x • (1 : ℝ)) volume :=
        (TauCeti.Probability.integrable_gammaMeasure_iff h1α hβ).mp (integrable_const (1 : ℝ))
      exact hg.integrableOn.congr_fun (fun x hx ↦ by
        simp [mul_ntsSubordinatorDensity_eq_gammaPDFReal hα0 hα1 hν hx, β]) measurableSet_Ioi
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    refine integral_integral_swap (f := fun x s : ℝ ↦
        w * ((x * ntsSubordinatorDensity α ν x : ℝ) : ℂ) * Complex.exp (-w * (s : ℂ) * (x : ℂ)))
      (((hx_int.const_mul ‖w‖).mul_prod (integrable_const (1 : ℝ))).mono'
        (by fun_prop : Measurable (uncurry fun x s : ℝ ↦
          w * ((x * ntsSubordinatorDensity α ν x : ℝ) : ℂ) *
            Complex.exp (-w * (s : ℂ) * (x : ℂ)))).aestronglyMeasurable ?_)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, s⟩ ⟨hx, hs⟩
    have hre : (-w * (s : ℂ) * (x : ℂ)).re ≤ 0 := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hw hs.1.le) hx.le)
    simpa [uncurry, norm_mul, Complex.norm_real, abs_of_nonneg hx.le,
      abs_of_nonneg (ntsSubordinatorDensity_nonneg α ν x), Complex.norm_exp, mul_one] using
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hre)
        (mul_nonneg (norm_nonneg w) (mul_nonneg hx.le (ntsSubordinatorDensity_nonneg α ν x)))
  rw [hswap]
  have hinner : ∀ s ∈ Ioc (0 : ℝ) 1,
      (∫ x in Ioi (0 : ℝ),
        w * ((x * ntsSubordinatorDensity α ν x : ℝ) : ℂ) * Complex.exp (-w * (s : ℂ) * (x : ℂ))) =
        w * (1 + (ν : ℂ) * w * (s : ℂ) / ((1 - α : ℝ) : ℂ)) ^ (((α - 1 : ℝ) : ℂ)) := by
    intro s hs
    have hgamma := TauCeti.Probability.complexMGF_id_gammaMeasure h1α hβ
      (z := -w * (s : ℂ)) (by simp; nlinarith [hs.1])
    simp only [complexMGF, id_eq] at hgamma
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi h1α hβ] at hgamma
    have hcongr : EqOn
        (fun x : ℝ ↦ w * ((x * ntsSubordinatorDensity α ν x : ℝ) : ℂ) *
          Complex.exp (-w * (s : ℂ) * (x : ℂ)))
        (fun x : ℝ ↦ w * ((β ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) *
          Real.exp (-(β * x))) • Complex.exp ((-w * (s : ℂ)) * (x : ℂ)))) (Ioi (0 : ℝ)) := by
      intro x (hx : 0 < x)
      change w * ((x * ntsSubordinatorDensity α ν x : ℝ) : ℂ) *
          Complex.exp (-w * (s : ℂ) * (x : ℂ)) =
        w * ((β ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) *
          Real.exp (-(β * x))) • Complex.exp ((-w * (s : ℂ)) * (x : ℂ)))
      rw [Complex.real_smul, ← mul_assoc]; congr 2
      have hreal := mul_ntsSubordinatorDensity_eq_gammaPDFReal hα0 hα1 hν hx
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le] at hreal
      exact_mod_cast hreal
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      show ∫ x in Ioi (0 : ℝ), w * ((β ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) *
            Real.exp (-(β * x))) • Complex.exp ((-w * (s : ℂ)) * (x : ℂ))) =
          w * ∫ x in Ioi (0 : ℝ), (β ^ (1 - α) / Real.Gamma (1 - α) * x ^ (1 - α - 1) *
            Real.exp (-(β * x))) • Complex.exp ((-w * (s : ℂ)) * (x : ℂ)) from
        integral_const_mul w _, hgamma]
    congr 1
    have hbase : 1 - -w * (s : ℂ) / (β : ℂ) = 1 + (ν : ℂ) * w * (s : ℂ) / ((1 - α : ℝ) : ℂ) := by
      dsimp only [β]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr h1α.ne', Complex.ofReal_ne_zero.mpr hν.ne']; ring
    rw [hbase, show -((1 - α : ℝ) : ℂ) = ((α - 1 : ℝ) : ℂ) by push_cast; ring]
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le zero_le_one]
  have hslit : ∀ s ∈ uIcc (0 : ℝ) 1,
      1 + (ν : ℂ) * w * (s : ℂ) / ((1 - α : ℝ) : ℂ) ∈ Complex.slitPlane := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs; rw [Complex.mem_slitPlane_iff]; left
    have hdiv : (ν : ℂ) * w * (s : ℂ) / ((1 - α : ℝ) : ℂ) =
        (((ν * s / (1 - α) : ℝ) : ℂ) * w) := by rw [Complex.ofReal_div, Complex.ofReal_mul]; ring
    rw [hdiv, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_nonneg (div_nonneg (mul_nonneg hν.le hs.1) h1α.le) hw]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ ((1 - α) / (α * ν) : ℝ) *
          (1 + (ν : ℂ) * w * (u : ℂ) / ((1 - α : ℝ) : ℂ)) ^ (α : ℂ))
        (w * (1 + (ν : ℂ) * w * (s : ℂ) / ((1 - α : ℝ) : ℂ)) ^ (((α - 1 : ℝ) : ℂ))) s := by
    intro s hs
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + (ν : ℂ) * w * (u : ℂ) / ((1 - α : ℝ) : ℂ))
        ((ν : ℂ) * w / ((1 - α : ℝ) : ℂ)) s := by
      have : (fun u : ℝ ↦ 1 + (ν : ℂ) * w * (u : ℂ) / ((1 - α : ℝ) : ℂ)) =
          fun u : ℝ ↦ 1 + ((ν : ℂ) * w / ((1 - α : ℝ) : ℂ)) * (u : ℂ) := by ext u; ring
      rw [this]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul _).const_add 1
    have hcomp := (((hasDerivAt_id _).cpow_const (hslit s hs) (c := (α : ℂ))).scomp s
      hlin).const_mul (((1 - α) / (α * ν) : ℝ) : ℂ)
    simp only [Function.comp_def, smul_eq_mul, id_eq, mul_one] at hcomp; convert hcomp using 1
    have hc_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α.ne'
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    rw [show ((α - 1 : ℝ) : ℂ) = (α : ℂ) - 1 by simp [sub_eq_add_neg],
      Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hc_ne, hα_ne, hν_ne]
  have hcont : ContinuousOn (fun s : ℝ ↦
      w * (1 + (ν : ℂ) * w * (s : ℂ) / ((1 - α : ℝ) : ℂ)) ^ (((α - 1 : ℝ) : ℂ))) (uIcc 0 1) :=
    ContinuousOn.mul continuousOn_const
      ((by fun_prop : Continuous fun s : ℝ ↦
        1 + (ν : ℂ) * w * (s : ℂ) / ((1 - α : ℝ) : ℂ)).continuousOn.cpow_const hslit)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, zero_div, add_zero,
    Complex.one_cpow]; ring

/-- **Laplace exponent of the unit-mean, variance-$\nu$ CTS subordinator**: for $0 < \alpha < 1$,
$\nu > 0$, and $\lambda \ge 0$,
$\int_{(0, \infty)} (1 - e^{-\lambda x})\,Q_{\alpha, \nu}(dx) =
\frac{1 - \alpha}{\alpha \nu} \left(\left(1 + \frac{\nu \lambda}{1 - \alpha}\right)^\alpha -
1\right)$. -/
theorem ntsSubordinator_laplace_exponent {α ν lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hlam : 0 ≤ lam) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂(ntsSubordinatorMeasure α ν) =
      ((1 - α) / (α * ν)) * ((1 + ν * lam / (1 - α)) ^ α - 1) := by
  have hc := ntsSubordinator_complex_laplace hα0 hα1 hν (w := (lam : ℂ)) (by simpa using hlam)
  rw [show ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-(lam : ℂ) * (x : ℂ)))
        ∂(ntsSubordinatorMeasure α ν) =
      ((∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x))
        ∂(ntsSubordinatorMeasure α ν) : ℝ) : ℂ) from
    (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      simp [Complex.ofReal_exp]).trans (integral_ofReal (𝕜 := ℂ))] at hc
  have hbase : 1 + (ν : ℂ) * (lam : ℂ) / ((1 - α : ℝ) : ℂ) =
      ((1 + ν * lam / (1 - α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add]
  rw [hbase, ← Complex.ofReal_cpow (by positivity : 0 ≤ 1 + ν * lam / (1 - α)),
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

private lemma one_sub_exp_neg_div_eq_integral (y : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (1 - Real.exp (-lam * y)) / lam = ∫ s in (0 : ℝ)..1, y * Real.exp (-(lam * s * y)) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -(1 / lam) * Real.exp (-(lam * u * y)))
        (y * Real.exp (-(lam * s * y))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -(lam * u * y)) (-(lam * y)) s := by
      have : (fun u : ℝ ↦ -(lam * u * y)) = fun u : ℝ ↦ (-(lam * y)) * u := by ext u; ring
      rw [this]; simpa using (hasDerivAt_id s).const_mul (-(lam * y))
    convert (h1.exp).const_mul (-(1 / lam)) using 1; field_simp [hlam.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ y * Real.exp (-(lam * s * y))).intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, zero_mul, neg_zero, Real.exp_zero]; field_simp [hlam.ne']; ring

private lemma exp_neg_sub_one_add_div_sq_eq_integral (y : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Real.exp (-lam * y) - 1 + lam * y) / lam ^ 2 =
      ∫ s in (0 : ℝ)..1, (1 - s) * y ^ 2 * Real.exp (-(lam * s * y)) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ (-(1 - u) * y / lam + 1 / lam ^ 2) * Real.exp (-(lam * u * y)))
        ((1 - s) * y ^ 2 * Real.exp (-(lam * s * y))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -(1 - u) * y / lam + 1 / lam ^ 2) (y / lam) s := by
      have : (fun u : ℝ ↦ -(1 - u) * y / lam + 1 / lam ^ 2) =
          fun u : ℝ ↦ (y / lam) * u + (-y / lam + 1 / lam ^ 2) := by ext u; ring
      rw [this]
      simpa using ((hasDerivAt_id s).const_mul (y / lam)).add_const (-y / lam + 1 / lam ^ 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ -(lam * u * y)) (-(lam * y)) s := by
      have : (fun u : ℝ ↦ -(lam * u * y)) = fun u : ℝ ↦ (-(lam * y)) * u := by ext u; ring
      rw [this]; simpa using (hasDerivAt_id s).const_mul (-(lam * y))
    convert h1.mul h2.exp using 1; field_simp [hlam.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦
      (1 - s) * y ^ 2 * Real.exp (-(lam * s * y))).intervalIntegrable _ _)]
  simp only [sub_self, neg_zero, zero_mul, zero_div, zero_add, mul_one, sub_zero, mul_zero,
    Real.exp_zero]; field_simp [hlam.ne']; ring

private lemma tendsto_one_sub_exp_neg_div {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦ (1 - Real.exp (-(((n : ℝ) + 1)⁻¹) * y)) / (((n : ℝ) + 1)⁻¹))
      atTop (𝓝 y) := by
  have ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (ha_lim.mul_const (y ^ 2))) tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_)
  · dsimp only; have ha : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hu : 0 ≤ ((n : ℝ) + 1)⁻¹ * y := mul_nonneg ha.le hy
    have hprod : Real.exp (-(((n : ℝ) + 1)⁻¹ * y)) * (1 + ((n : ℝ) + 1)⁻¹ * y) ≤ 1 := by
      simpa [add_comm, ← Real.exp_add] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (((n : ℝ) + 1)⁻¹ * y))
          (Real.exp_nonneg (-(((n : ℝ) + 1)⁻¹ * y)))
    have hcub : 0 ≤ ((n : ℝ) + 1)⁻¹ * y * (((n : ℝ) + 1)⁻¹ * y) ^ 2 := mul_nonneg hu (sq_nonneg _)
    have hlo : ((n : ℝ) + 1)⁻¹ * y - (((n : ℝ) + 1)⁻¹ * y) ^ 2 ≤
        1 - Real.exp (-(((n : ℝ) + 1)⁻¹ * y)) := by nlinarith
    rw [le_div_iff₀ ha, neg_mul]
    calc (y - ((n : ℝ) + 1)⁻¹ * y ^ 2) * ((n : ℝ) + 1)⁻¹ =
        ((n : ℝ) + 1)⁻¹ * y - (((n : ℝ) + 1)⁻¹ * y) ^ 2 := by ring
      _ ≤ 1 - Real.exp (-(((n : ℝ) + 1)⁻¹ * y)) := hlo
  · dsimp only; have ha : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [div_le_iff₀ ha]; linarith [Real.add_one_le_exp (-(((n : ℝ) + 1)⁻¹) * y)]

private lemma tendsto_exp_neg_sub_one_add_div_sq {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦
        (Real.exp (-(((n : ℝ) + 1)⁻¹) * y) - 1 + (((n : ℝ) + 1)⁻¹) * y) / (((n : ℝ) + 1)⁻¹) ^ 2)
      atTop (𝓝 (y ^ 2 / 2)) := by
  have ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hhalf : ∫ s in (0 : ℝ)..1, (1 - s) * y ^ 2 = y ^ 2 / 2 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ (u - u ^ 2 / 2) * y ^ 2) ((1 - s) * y ^ 2) s := by
      intro s _
      have hd1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - s) s := by
        simpa [Pi.sub_def] using (hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)
      exact hd1.mul_const (y ^ 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (ha_lim.mul_const (y ^ 3 / 2))) tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_)
  · dsimp only; have ha : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [exp_neg_sub_one_add_div_sq_eq_integral y ha,
      show y ^ 2 / 2 - ((n : ℝ) + 1)⁻¹ * (y ^ 3 / 2) =
        ∫ s in (0 : ℝ)..1, (1 - s) * y ^ 2 * (1 - ((n : ℝ) + 1)⁻¹ * y) by
        rw [intervalIntegral.integral_mul_const, hhalf]; ring]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs ↦ by
        have hle_s : ((n : ℝ) + 1)⁻¹ * s * y ≤ ((n : ℝ) + 1)⁻¹ * y := by
          calc ((n : ℝ) + 1)⁻¹ * s * y = ((n : ℝ) + 1)⁻¹ * y * s := by ring
            _ ≤ ((n : ℝ) + 1)⁻¹ * y * 1 := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg ha.le hy)
            _ = ((n : ℝ) + 1)⁻¹ * y := mul_one _
        have hexp : 1 - ((n : ℝ) + 1)⁻¹ * y ≤ Real.exp (-(((n : ℝ) + 1)⁻¹ * s * y)) := by
          linarith [Real.add_one_le_exp (-(((n : ℝ) + 1)⁻¹ * s * y))]
        exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg y))
  · dsimp only; have ha : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rw [exp_neg_sub_one_add_div_sq_eq_integral y ha, ← hhalf]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs ↦
      mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg y))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg ha.le hs.1) hy)))

private lemma nts_laplace_deriv_limits {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) :
    let M : ℝ → ℝ := fun lam ↦
      Real.exp (-t * (((1 - α) / (α * ν)) * ((1 + ν * lam / (1 - α)) ^ α - 1)))
    Tendsto (fun n : ℕ ↦ (1 - M (((n : ℝ) + 1)⁻¹)) / (((n : ℝ) + 1)⁻¹)) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ ↦
        (M (((n : ℝ) + 1)⁻¹) - 1 + t * (((n : ℝ) + 1)⁻¹)) / (((n : ℝ) + 1)⁻¹) ^ 2)
      atTop (𝓝 ((ν * t + t ^ 2) / 2)) := by
  intro M; have h1α : 0 < 1 - α := by linarith
  let M' (lam : ℝ) : ℝ := -t * (1 + ν * lam / (1 - α)) ^ (α - 1) * M lam
  let M'' (lam : ℝ) : ℝ :=
    -t * ((α - 1) * (1 + ν * lam / (1 - α)) ^ (α - 2) * (ν / (1 - α))) * M lam +
      (-t * (1 + ν * lam / (1 - α)) ^ (α - 1)) * M' lam
  have hM_deriv : ∀ lam : ℝ, 0 ≤ lam → HasDerivAt M (M' lam) lam := by
    intro lam hlam
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + ν * x / (1 - α)) (ν / (1 - α)) lam := by
      have : (fun x : ℝ ↦ 1 + ν * x / (1 - α)) = fun x : ℝ ↦ 1 + (ν / (1 - α)) * x := by ext x; ring
      rw [this]; simpa using ((hasDerivAt_id lam).const_mul (ν / (1 - α))).const_add 1
    convert ((((hlin.rpow_const
      (Or.inl (by positivity : 0 < 1 + ν * lam / (1 - α)).ne')).sub_const 1).const_mul
      ((1 - α) / (α * ν))).const_mul (-t)).exp using 1
    dsimp only [M', M]; field_simp [hα0.ne', hν.ne', h1α.ne']
  have hM0 : M 0 = 1 := by simp [M]
  have hM'0 : M' 0 = -t := by simp [M', hM0]
  have hM''0 : M'' 0 = ν * t + t ^ 2 := by
    dsimp only [M'', M']; simp only [mul_zero, zero_div, add_zero, Real.one_rpow, mul_one, hM0]
    field_simp [h1α.ne']; ring
  have hM'_deriv : HasDerivAt M' (M'' 0) 0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + ν * x / (1 - α)) (ν / (1 - α)) 0 := by
      have : (fun x : ℝ ↦ 1 + ν * x / (1 - α)) = fun x : ℝ ↦ 1 + (ν / (1 - α)) * x := by ext x; ring
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ν / (1 - α))).const_add 1
    convert (((hlin.rpow_const (Or.inl (by positivity))).const_mul (-t)).mul
      (hM_deriv 0 le_rfl)) using 1
    dsimp only [M', M'']; simp only [mul_zero, zero_div, add_zero, Real.one_rpow, mul_one, hM0]
    field_simp [h1α.ne']
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha_lim0 : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_lim : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim0
      (.of_forall fun n ↦ show 0 < a n by positivity)
  refine ⟨?_, ?_⟩
  · have hcongr : (fun n : ℕ ↦ (1 - M (a n)) / a n) = fun n : ℕ ↦ -(a n)⁻¹ • (M (a n) - M 0) := by
      ext n; rw [hM0, smul_eq_mul, div_eq_mul_inv]; ring
    rw [hcongr]; simpa [hM'0] using ((hM_deriv 0 le_rfl).tendsto_slope_zero_right.comp ha_lim).neg
  · have hcauchy : ∀ n : ℕ, ∃ c ∈ Ioo (0 : ℝ) (a n),
        (M (a n) - 1 + t * a n) / (a n) ^ 2 = (1 / 2) * (c⁻¹ • (M' c - M' 0)) := by
      intro n; have ha : 0 < a n := by positivity
      have h1_cont : ContinuousOn (fun x : ℝ ↦ M x - 1 + t * x) (Icc 0 (a n)) :=
        ContinuousOn.add (ContinuousOn.sub
          (fun x hx ↦ (hM_deriv x hx.1).continuousAt.continuousWithinAt) continuousOn_const)
          (by fun_prop)
      obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (fun x : ℝ ↦ M x - 1 + t * x) (fun x : ℝ ↦ M' x + t) ha h1_cont
        (fun x hx ↦ by
          simpa [Pi.add_def] using ((hM_deriv x hx.1.le).sub_const 1).add
            ((hasDerivAt_id x).const_mul t))
        (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x) (by fun_prop)
        (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
      refine ⟨c, hc, ?_⟩
      simp only [hM0, sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hratio
      rw [smul_eq_mul, hM'0, sub_neg_eq_add]
      field_simp [hc.1.ne', ha.ne'] at hratio ⊢; linarith
    choose c hc_mem hc_eq using hcauchy
    have hc_lim : Tendsto c atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_lim0
          (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le))
        (.of_forall fun n ↦ (hc_mem n).1)
    change Tendsto (fun n : ℕ ↦ (M (a n) - 1 + t * a n) / (a n) ^ 2) atTop
      (𝓝 ((ν * t + t ^ 2) / 2))
    simp_rw [hc_eq]
    have hlim2 := (hM'_deriv.tendsto_slope_zero_right.comp hc_lim).const_mul (1 / 2 : ℝ)
    rw [hM''0, show (1 / 2 : ℝ) * (ν * t + t ^ 2) = (ν * t + t ^ 2) / 2 by ring] at hlim2
    exact hlim2.congr fun n ↦ by dsimp only [Function.comp_def]; rw [zero_add, smul_eq_mul]

private lemma integrable_and_integral_eq_of_monotone_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ ω, 0 ≤ f ω) {g : ℕ → Ω → ℝ≥0∞} (hg_meas : ∀ n, Measurable (g n))
    (hg_mono : Monotone g) (hg_sup : ∀ ω, (⨆ n : ℕ, g n ω) = ENNReal.ofReal (f ω))
    {val : ℝ} (hval_nn : 0 ≤ val)
    (hlim : Tendsto (fun n ↦ ∫⁻ ω, g n ω ∂P) atTop (𝓝 (ENNReal.ofReal val))) :
    Integrable f P ∧ ∫ ω, f ω ∂P = val := by
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal val := by
    simp_rw [← hg_sup]; rw [lintegral_iSup hg_meas hg_mono]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hg_mono hmn)) hlim
  refine ⟨⟨hf_meas.aestronglyMeasurable,
    (lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hf_nn ω)).trans_lt
      (hlint_eq.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf_nn) hf_meas.aestronglyMeasurable,
    hlint_eq, ENNReal.toReal_ofReal hval_nn]

/-- **Marginal expectation of the CTS subordinator**: for $0 < \alpha < 1$, $\nu > 0$, and any
zero-drift subordinator $L$ with Lévy measure `ntsSubordinatorMeasure α ν`,
$\mathbb{E}[L(t)] = t$ for all $t \ge 0$. -/
theorem HasZeroDriftSubordinatorLaw.integral_ntsSubordinator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (ht : 0 ≤ t) (hL : HasZeroDriftSubordinatorLaw P L (ntsSubordinatorMeasure α ν)) :
    ∫ ω, L t ω ∂P = t := by
  have hsub : IsSubordinator P L := (hasZeroDriftSubordinatorLaw_iff.mp hL).1
  have hlap := (hasZeroDriftSubordinatorLaw_iff.mp hL).2.2
  have : IsProbabilityMeasure P := hsub.1.isProbabilityMeasure
  have hLt_meas : Measurable (L t) := hsub.1.measurable_eval ht
  have hLt_nn : ∀ ω, 0 ≤ L t ω := fun ω ↦ hsub.nonneg ω ht
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let g (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((1 - Real.exp (-a n * L t ω)) / a n)
  have hg_mono : Monotone g := fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal (by
    have h1 : 0 < a n := by positivity
    have h12 : a n ≤ a m := inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    rw [one_sub_exp_neg_div_eq_integral _ h1, one_sub_exp_neg_div_eq_integral _ (h1.trans_le h12)]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hs.1) (hLt_nn ω))))
        (hLt_nn ω))
  let M (lam : ℝ) : ℝ :=
    Real.exp (-t * (((1 - α) / (α * ν)) * ((1 + ν * lam / (1 - α)) ^ α - 1)))
  have hg_lint : ∀ n : ℕ, ∫⁻ ω, g n ω ∂P = ENNReal.ofReal ((1 - M (a n)) / a n) := by
    intro n; have ha : 0 < a n := by positivity
    have hnn : ∀ ω, 0 ≤ (1 - Real.exp (-a n * L t ω)) / a n := fun ω ↦
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hLt_nn ω)))) ha.le
    have hint : Integrable (fun ω ↦ (1 - Real.exp (-a n * L t ω)) / a n) P :=
      Integrable.of_bound (by fun_prop) (a n)⁻¹ (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnn ω), ← one_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a n * L t ω)]) ha.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]; congr 1
    rw [integral_div, integral_sub (integrable_const (1 : ℝ)) (Integrable.of_bound (by fun_prop) 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hLt_nn ω))),
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      hlap ht ha.le, ntsSubordinator_laplace_exponent hα0 hα1 hν ha.le]
  refine (integrable_and_integral_eq_of_monotone_ofReal hLt_meas hLt_nn (fun n ↦ by fun_prop)
    hg_mono (fun ω ↦ tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn ω)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_sub_exp_neg_div (hLt_nn ω)))) ht
    ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (nts_laplace_deriv_limits hα0 hα1 hν (t := t)).1).congr fun n ↦ (hg_lint n).symm)).2

/-- **Marginal variance of the CTS subordinator**: for $0 < \alpha < 1$, $\nu > 0$, and any
zero-drift subordinator $L$ with Lévy measure `ntsSubordinatorMeasure α ν`,
$\mathrm{Var}(L(t)) = \nu t$ for all $t \ge 0$. -/
theorem HasZeroDriftSubordinatorLaw.variance_ntsSubordinator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (ht : 0 ≤ t) (hL : HasZeroDriftSubordinatorLaw P L (ntsSubordinatorMeasure α ν)) :
    variance (L t) P = ν * t := by
  have hsub : IsSubordinator P L := (hasZeroDriftSubordinatorLaw_iff.mp hL).1
  have hlap := (hasZeroDriftSubordinatorLaw_iff.mp hL).2.2
  have : IsProbabilityMeasure P := hsub.1.isProbabilityMeasure
  have hLt_meas : Measurable (L t) := hsub.1.measurable_eval ht
  have hLt_nn : ∀ ω, 0 ≤ L t ω := fun ω ↦ hsub.nonneg ω ht
  have hmean : ∫ ω, L t ω ∂P = t :=
    HasZeroDriftSubordinatorLaw.integral_ntsSubordinator_eq hα0 hα1 hν ht hL
  have hint_Lt : Integrable (L t) P := by
    by_contra hnot; rw [integral_undef hnot] at hmean
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact hnot (Integrable.congr (integrable_zero _ _ _) (.of_forall fun ω ↦ (hsub.1.2.2 ω).symm))
    · linarith
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let g (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal ((Real.exp (-a n * L t ω) - 1 + a n * L t ω) / (a n) ^ 2)
  have hg_mono : Monotone g := fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal (by
    have h1 : 0 < a n := by positivity
    have h12 : a n ≤ a m := inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    rw [exp_neg_sub_one_add_div_sq_eq_integral _ h1,
      exp_neg_sub_one_add_div_sq_eq_integral _ (h1.trans_le h12)]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hs.1) (hLt_nn ω))))
        (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg (L t ω))))
  let M (lam : ℝ) : ℝ :=
    Real.exp (-t * (((1 - α) / (α * ν)) * ((1 + ν * lam / (1 - α)) ^ α - 1)))
  have hg_lint : ∀ n : ℕ,
      ∫⁻ ω, g n ω ∂P = ENNReal.ofReal ((M (a n) - 1 + t * a n) / (a n) ^ 2) := by
    intro n; have ha : 0 < a n := by positivity
    have hnn : ∀ ω, 0 ≤ (Real.exp (-a n * L t ω) - 1 + a n * L t ω) / (a n) ^ 2 := fun ω ↦ by
      rw [exp_neg_sub_one_add_div_sq_eq_integral _ ha]
      exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _)) (Real.exp_nonneg _)
    have hexp_int : Integrable (fun ω ↦ Real.exp (-a n * L t ω)) P :=
      Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hLt_nn ω))
    have hint1 : Integrable (fun ω ↦ Real.exp (-a n * L t ω) - 1) P :=
      hexp_int.sub (integrable_const (1 : ℝ))
    have hint : Integrable (fun ω ↦ (Real.exp (-a n * L t ω) - 1 + a n * L t ω) / (a n) ^ 2) P :=
      (hint1.add (hint_Lt.const_mul (a n))).div_const ((a n) ^ 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]; congr 1
    rw [integral_div, integral_add hint1 (hint_Lt.const_mul (a n)),
      integral_sub hexp_int (integrable_const (1 : ℝ)), integral_const_mul, hmean,
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      hlap ht ha.le, ntsSubordinator_laplace_exponent hα0 hα1 hν ha.le]; ring
  obtain ⟨hint_half, hsq_eq⟩ := integrable_and_integral_eq_of_monotone_ofReal
    (f := fun ω ↦ L t ω ^ 2 / 2) (by fun_prop) (fun _ ↦ by positivity) (fun n ↦ by fun_prop)
    hg_mono (fun ω ↦ tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn ω)
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_exp_neg_sub_one_add_div_sq (hLt_nn ω)))) (by positivity)
    ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (nts_laplace_deriv_limits hα0 hα1 hν (t := t)).2).congr fun n ↦ (hg_lint n).symm)
  have hint_sq : Integrable (fun ω ↦ L t ω ^ 2) P := by
    convert hint_half.const_mul (2 : ℝ) using 1; ext ω; ring
  have hint_sq2 : ∫ ω, L t ω ^ 2 ∂P = ν * t + t ^ 2 := by
    have hmul : ∫ ω, (2 : ℝ) * (L t ω ^ 2 / 2) ∂P = ν * t + t ^ 2 := by
      rw [integral_const_mul, hsq_eq]; ring
    convert hmul using 1; congr 1; ext ω; ring
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hLt_meas.aestronglyMeasurable).mpr hint_sq)]
  simp only [Pi.pow_apply]; rw [hint_sq2, hmean]; ring

/-- **Unit-mean normalization at $t = 1$**: any zero-drift subordinator $L$ with Lévy measure
`ntsSubordinatorMeasure α ν` ($0 < \alpha < 1$, $\nu > 0$) satisfies $\mathbb{E}[L(1)] = 1$. -/
theorem ntsSubordinator_mean_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hL : HasZeroDriftSubordinatorLaw P L (ntsSubordinatorMeasure α ν)) :
    ∫ ω, L 1 ω ∂P = 1 :=
  HasZeroDriftSubordinatorLaw.integral_ntsSubordinator_eq hα0 hα1 hν zero_le_one hL

/-- **Variance-$\nu$ normalization at $t = 1$**: any zero-drift subordinator $L$ with Lévy measure
`ntsSubordinatorMeasure α ν` ($0 < \alpha < 1$, $\nu > 0$) satisfies $\mathrm{Var}(L(1)) = \nu$. -/
theorem ntsSubordinator_variance_eq_nu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hL : HasZeroDriftSubordinatorLaw P L (ntsSubordinatorMeasure α ν)) :
    variance (L 1) P = ν := by
  simpa using HasZeroDriftSubordinatorLaw.variance_ntsSubordinator_eq hα0 hα1 hν zero_le_one hL

/-- **Inverse Gaussian specialization ($\alpha = 1/2$)**: for $\nu > 0$,
`ntsSubordinatorMeasure (1 / 2) ν` coincides with `inverseGaussianLevyMeasure (1 / √ν) (1 / √ν)`. -/
theorem ntsSubordinator_half_eq_inverseGaussianLevyMeasure {ν : ℝ} (hν : 0 < ν) :
    ntsSubordinatorMeasure (1 / 2) ν =
      inverseGaussianLevyMeasure (1 / Real.sqrt ν) (1 / Real.sqrt ν) := by
  have hsqν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hδ : 0 < 1 / Real.sqrt ν := by positivity
  rw [ntsSubordinatorMeasure_def, inverseGaussianLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; congr 1
  by_cases hx : 0 < x
  · rw [ntsSubordinatorDensity_of_pos (by norm_num) (by norm_num) hν hx,
      inverseGaussianLevyDensity_def, ite_eq_left ⟨hδ, hδ, hx⟩,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      show Real.sqrt ((1 / 2 : ℝ) / ν) = 1 / Real.sqrt (2 * ν) by
        rw [show (1 / 2 : ℝ) / ν = 1 / (2 * ν) by ring, Real.sqrt_div zero_le_one, Real.sqrt_one],
      show x ^ (3 / 2 : ℝ) = Real.sqrt (x ^ 3) by
        rw [show (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.rpow_natCast_mul hx.le,
          ← Real.sqrt_eq_rpow],
      show -((1 / 2 : ℝ) / ν * x) = -(1 / 2 : ℝ) * (1 / Real.sqrt ν) ^ 2 * x by
        rw [one_div_pow, Real.sq_sqrt hν.le]; ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
      Real.sqrt_mul zero_le_two Real.pi]
    field_simp [Real.pi_pos.ne', hsqν.ne', (Real.sqrt_pos.mpr (pow_pos hx 3)).ne']
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [ntsSubordinatorDensity_of_nonpos hx', inverseGaussianLevyDensity_def,
      ite_eq_right (fun h ↦ not_lt_of_ge hx' h.2.2)]

end NTSSubordinator

/-! ### Part 4: Normal Tempered Stable (NTS) processes and NIG specialization -/

section NTSProcess

/-- **Characteristic exponent of the Normal Tempered Stable (NTS) process**
$\psi_Y(u) = \frac{1 - \alpha}{\alpha \nu}
\left[1 - \left(1 + \frac{\nu (u^2 \sigma^2 / 2 - i \theta u)}{1 - \alpha}\right)^\alpha\right]$. -/
def ntsCharExp (θ σ α ν u : ℝ) : ℂ :=
  ((1 - α) / (α * ν) : ℝ) *
    (1 - (1 + ((ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) * u) /
      ((1 - α : ℝ) : ℂ))) ^ (α : ℂ))

/-- Defining equation for `Papers.arxiv_2105_03071.ntsCharExp`. -/
theorem ntsCharExp_def (θ σ α ν u : ℝ) :
    ntsCharExp θ σ α ν u =
      ((1 - α) / (α * ν) : ℝ) *
        (1 - (1 + ((ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) * u) /
          ((1 - α : ℝ) : ℂ))) ^ (α : ℂ)) := rfl

/-- Vanishing of `Papers.arxiv_2105_03071.ntsCharExp` at $u = 0$. -/
@[simp, grind =] theorem ntsCharExp_zero (θ σ α ν : ℝ) : ntsCharExp θ σ α ν 0 = 0 := by
  simp [ntsCharExp_def]

/-- Continuity of `Papers.arxiv_2105_03071.ntsCharExp θ σ α ν` for `0 < α < 1` and `0 < ν`. -/
@[fun_prop] theorem continuous_ntsCharExp (θ σ : ℝ) {α ν : ℝ} (hα1 : α < 1) (hν : 0 < ν) :
    Continuous (ntsCharExp θ σ α ν) := by
  unfold ntsCharExp
  have h1α : 0 < 1 - α := by linarith
  have hre : ∀ u : ℝ, 0 < (1 + ((ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2 -
      Complex.I * (θ : ℂ) * u) / ((1 - α : ℝ) : ℂ))).re := by
    intro u
    have hsplit : 1 + ((ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2 -
        Complex.I * (θ : ℂ) * u) / ((1 - α : ℝ) : ℂ)) =
        ((1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α) : ℝ) : ℂ) +
          ((-(ν * θ * u / (1 - α)) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr h1α.ne']; ring
    rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    positivity
  exact continuous_const.mul (continuous_const.sub
    (Continuous.cpow (by fun_prop) continuous_const fun u ↦ Or.inl (hre u)))

/-- **Canonical product-space probability measure for the NTS process**: product of the glued
standard Wiener measure on `ℕ → C(unitInterval, ℝ)` and the Poisson random measure law of
`ntsSubordinatorMeasure α ν`. -/
def ntsLaw (α ν : ℝ) : Measure ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :=
  stdWienerInfinitePi.prod
    (((volume.restrict (Set.Ioi (0 : ℝ))).prod (ntsSubordinatorMeasure α ν)).poissonLaw)

/-- Defining equation for `Papers.arxiv_2105_03071.ntsLaw`. -/
theorem ntsLaw_def (α ν : ℝ) :
    ntsLaw α ν = stdWienerInfinitePi.prod
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (ntsSubordinatorMeasure α ν)).poissonLaw) := rfl

/-- `Papers.arxiv_2105_03071.ntsLaw α ν` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureNtsLaw (α ν : ℝ) : IsProbabilityMeasure (ntsLaw α ν) := by
  rw [ntsLaw_def]; infer_instance

/-- **Nonnegativity of the Poisson-random-measure subordinator** at all times. -/
theorem prmSubordinator_nonneg {Q : Measure ℝ} (ω : Measure (ℝ × ℝ)) (t : ℝ) :
    0 ≤ prmSubordinator Q t ω := by
  classical
  rw [prmSubordinator_def]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- **Canonical Normal Tempered Stable (NTS) Lévy process**
$Y(t) = \theta L(t) + \sigma W(L(t))$ driven by `gluedWienerProcess` and
`prmSubordinator (ntsSubordinatorMeasure α ν)`. -/
def ntsProcess (θ σ α ν : ℝ) : ℝ → (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
  subordinatedBrownianMotion θ σ gluedWienerProcess
    (prmSubordinator (ntsSubordinatorMeasure α ν)) (fun ω t _ ↦ prmSubordinator_nonneg ω t)

/-- Defining equation for `Papers.arxiv_2105_03071.ntsProcess`. -/
theorem ntsProcess_def (θ σ α ν : ℝ) :
    ntsProcess θ σ α ν =
      subordinatedBrownianMotion θ σ gluedWienerProcess
        (prmSubordinator (ntsSubordinatorMeasure α ν)) (fun ω t _ ↦ prmSubordinator_nonneg ω t) :=
  rfl

/-- Evaluation of `Papers.arxiv_2105_03071.ntsProcess` at nonnegative times $t \ge 0$. -/
@[simp, grind =] theorem ntsProcess_of_nonneg (θ σ α ν : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :
    ntsProcess θ σ α ν t ω =
      θ * prmSubordinator (ntsSubordinatorMeasure α ν) t ω.2 +
        σ * gluedWienerProcess
          ⟨prmSubordinator (ntsSubordinatorMeasure α ν) t ω.2,
            prmSubordinator_nonneg ω.2 t⟩ ω.1 := by
  rw [ntsProcess_def, subordinatedBrownianMotion_of_nonneg _ _ _ _ _ ht]

/-- Evaluation of `Papers.arxiv_2105_03071.ntsProcess` at negative times $t < 0$. -/
@[simp, grind =] theorem ntsProcess_of_neg (θ σ α ν : ℝ) {t : ℝ} (ht : t < 0)
    (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :
    ntsProcess θ σ α ν t ω = 0 := by
  rw [ntsProcess_def, subordinatedBrownianMotion_of_neg _ _ _ _ _ ht]

/-- **The NTS process is a càdlàg Lévy process**: for $0 < \alpha < 1$ and $\nu > 0$,
`ntsProcess θ σ α ν` is a càdlàg Lévy process under `ntsLaw α ν`. -/
theorem isLevyProcess_ntsProcess (θ σ : ℝ) {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) :
    IsLevyProcess (ntsLaw α ν) (ntsProcess θ σ α ν) := by
  rw [ntsLaw_def, ntsProcess_def]
  exact isLevyProcess_subordinatedBrownianMotion θ σ isBrownianReal_gluedWienerProcess
    measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero
    (isSubordinator_prmSubordinator (isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν))

/-- **Characteristic function of subordinated Brownian motion with CTS subordinator**: for any
Brownian motion $W$ and independent zero-drift subordinator $L$ with Lévy measure
`ntsSubordinatorMeasure α ν`, $\mathbb{E}[\exp(i u Y(t))] = \exp(t \psi_Y(u))$. -/
theorem charFun_subordinatedBrownianMotion_nts {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    (θ σ : ℝ) {W : ℝ≥0 → Ω₁ → ℝ} {L : ℝ → Ω₂ → ℝ} {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hW : IsBrownianReal W P₁) (hWm : ∀ s : ℝ≥0, Measurable (W s))
    (hL : HasZeroDriftSubordinatorLaw P₂ L (ntsSubordinatorMeasure α ν))
    (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (u : ℂ) *
        (subordinatedBrownianMotion θ σ W L
          (hasZeroDriftSubordinatorLaw_iff.mp hL).1.nonneg t ω : ℂ)) ∂(P₁.prod P₂) =
      Complex.exp ((t : ℂ) * ntsCharExp θ σ α ν u) := by
  rw [charFun_subordinatedBrownianMotion θ σ hW hWm hL ht u]; congr 1
  let w : ℂ := -Complex.I * ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2)
  have hw_def : w = ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) + ((-(θ * u) : ℝ) : ℂ) * Complex.I := by
    dsimp only [w]; push_cast; linear_combination -((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * Complex.I_sq
  have hw_re : 0 ≤ w.re := by
    rw [hw_def, Complex.add_re, Complex.ofReal_re]
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]; positivity
  simp_rw [show ∀ x : ℝ,
    Complex.I * ((θ : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * (x : ℂ) =
      -w * (x : ℂ) by intro x; dsimp only [w]; ring]
  rw [ntsSubordinator_complex_laplace hα0 hα1 hν hw_re, ntsCharExp_def]
  have hw_eq : w = (u : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2 - Complex.I * (θ : ℂ) * u := by
    dsimp only [w]; linear_combination -((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) * Complex.I_sq
  rw [hw_eq]; ring

/-- **Characteristic function of the canonical NTS process**: for $0 < \alpha < 1$, $\nu > 0$,
$t \ge 0$, and $u \in \mathbb{R}$,
$\mathbb{E}[\exp(i u Y(t))] = \exp(t \psi_Y(u))$. -/
theorem charFun_ntsProcess (θ σ : ℝ) {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (ntsProcess θ σ α ν t ω : ℂ)) ∂(ntsLaw α ν) =
      Complex.exp ((t : ℂ) * ntsCharExp θ σ α ν u) := by
  rw [ntsLaw_def, ntsProcess_def]
  exact charFun_subordinatedBrownianMotion_nts θ σ hα0 hα1 hν isBrownianReal_gluedWienerProcess
    measurable_gluedWienerProcess
    (hasZeroDriftSubordinatorLaw_prmSubordinator
      (isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν)) ht u

/-- **Marginal characteristic function of the canonical NTS process**:
`charFun (Measure.map (ntsProcess θ σ α ν t) (ntsLaw α ν)) u` equals
`Complex.exp (t * ntsCharExp θ σ α ν u)`. -/
theorem charFun_map_ntsProcess (θ σ : ℝ) {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) (u : ℝ) :
    charFun (Measure.map (ntsProcess θ σ α ν t) (ntsLaw α ν)) u =
      Complex.exp ((t : ℂ) * ntsCharExp θ σ α ν u) := by
  have hmeas : Measurable (ntsProcess θ σ α ν t) :=
    (isLevyProcess_ntsProcess θ σ hα0 hα1 hν).1.2.1 ht
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop),
    ← charFun_ntsProcess θ σ hα0 hα1 hν ht u]
  congr 1; ext ω; congr 1; ring

/-- **Normal Inverse Gaussian (NIG) characteristic exponent specialization ($\alpha = 1/2$)**:
$\psi_Y(u) = \frac{1}{\nu}\left(1 - \sqrt{1 + \nu (u^2 \sigma^2 - 2 i \theta u)}\right)$. -/
theorem ntsCharExp_half_eq_nig (θ σ : ℝ) {ν : ℝ} (hν : 0 < ν) (u : ℝ) :
    ntsCharExp θ σ (1 / 2) ν u =
      (1 / ν : ℝ) * (1 - Complex.sqrt
        (1 + (ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 - 2 * Complex.I * (θ : ℂ) * u))) := by
  rw [ntsCharExp_def]
  have hcoef : (((1 : ℝ) - 1 / 2) / ((1 / 2) * ν) : ℝ) = (1 / ν : ℝ) := by
    field_simp [hν.ne']; ring
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hpow : ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [hcoef, h12, hpow, Complex.sqrt]; congr 3; ring

private lemma map_prmSubordinator_congr {Q₁ Q₂ : Measure ℝ} [SigmaFinite Q₁] [SigmaFinite Q₂]
    (hQ : Q₁ = Q₂) (t : ℝ) :
    Measure.map (prmSubordinator Q₁ t) (((volume.restrict (Ioi (0 : ℝ))).prod Q₁).poissonLaw) =
      Measure.map (prmSubordinator Q₂ t)
        (((volume.restrict (Ioi (0 : ℝ))).prod Q₂).poissonLaw) := by
  subst hQ; rfl

/-- **Marginal inverse Gaussian law of the NTS subordinator at $\alpha = 1/2$**: at any $t > 0$,
`prmSubordinator (ntsSubordinatorMeasure (1 / 2) ν) t` has law
`inverseGaussianMeasure t (t ^ 2 / ν)`. -/
theorem hasLaw_ntsSubordinator_half {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    HasLaw (prmSubordinator (ntsSubordinatorMeasure (1 / 2) ν) t)
      (TauCeti.Probability.inverseGaussianMeasure t (t ^ 2 / ν))
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (ntsSubordinatorMeasure (1 / 2) ν)).poissonLaw) := by
  have hsqν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hδ : 0 < 1 / Real.sqrt ν := by positivity
  have hlaw := hasLaw_inverseGaussianProcess hδ hδ ht
  rw [inverseGaussianProcess_def] at hlaw
  have hμ_eq : (1 / Real.sqrt ν) * t / (1 / Real.sqrt ν) = t := by field_simp [hsqν.ne']
  have hlam_eq : (1 / Real.sqrt ν) ^ 2 * t ^ 2 = t ^ 2 / ν := by
    rw [one_div_pow, Real.sq_sqrt hν.le]; ring
  rw [hμ_eq, hlam_eq] at hlaw
  have hsub := isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_ntsSubordinatorMeasure
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hν)
  refine ⟨(hsub.1.measurable_eval ht.le).aemeasurable, ?_⟩
  rw [map_prmSubordinator_congr (ntsSubordinator_half_eq_inverseGaussianLevyMeasure hν) t,
    hlaw.map_eq]

/-- **Normal Inverse Gaussian (NIG) specialization of the NTS process ($\alpha = 1/2$)**: at any
$t > 0$, the marginal distribution of `ntsProcess θ σ (1 / 2) ν t` coincides with the normal
variance-mean mixture `normalVarianceMeanMix 0 θ σ V X` for $V \sim \mathrm{IG}(t, t^2 / \nu)$
independent of $X \sim \mathcal{N}(0, 1)$, and its characteristic function is
$\exp\left(\frac{t}{\nu}\left(1 - \sqrt{1 + \nu (u^2 \sigma^2 - 2 i \theta u)}\right)\right)$. -/
theorem nts_nig_specialization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ σ : ℝ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    {V X : Ω → ℝ} (hVX : IndepFun V X P)
    (hV : HasLaw V (TauCeti.Probability.inverseGaussianMeasure t (t ^ 2 / ν)) P)
    (hX : HasLaw X (gaussianReal 0 1) P) :
    Measure.map (ntsProcess θ σ (1 / 2) ν t) (ntsLaw (1 / 2) ν) =
      Measure.map (normalVarianceMeanMix 0 θ σ V X) P ∧
    ∀ u : ℝ,
      charFun (Measure.map (ntsProcess θ σ (1 / 2) ν t) (ntsLaw (1 / 2) ν)) u =
        Complex.exp ((t / ν : ℝ) * (1 - Complex.sqrt
          (1 + (ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 - 2 * Complex.I * (θ : ℂ) * u)))) := by
  have hsub := isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_ntsSubordinatorMeasure
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hν)
  have hV' : HasLaw V (Measure.map (prmSubordinator (ntsSubordinatorMeasure (1 / 2) ν) t)
      (((volume.restrict (Ioi (0 : ℝ))).prod
        (ntsSubordinatorMeasure (1 / 2) ν)).poissonLaw)) P := by
    rwa [(hasLaw_ntsSubordinator_half hν ht).map_eq]
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [ntsLaw_def, ntsProcess_def]
    exact map_subordinatedBrownianMotion_eq_map_normalVarianceMeanMix θ σ
      isBrownianReal_gluedWienerProcess.toIsPreBrownianReal
      measurable_gluedWienerProcess continuous_gluedWienerProcess hsub ht.le hVX hV' hX
  · rw [charFun_map_ntsProcess θ σ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hν ht.le u, ntsCharExp_half_eq_nig θ σ hν u]
    congr 1; push_cast; ring

/-- Unscaled subordinator Lévy density obtained when $x$ is omitted from the exponential numerator
$e^{-(1-\alpha)/\nu}$ in `\label{eq:cts:sub:density}`. -/
def unscaledNtsSubordinatorDensity (α ν x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < ν ∧ 0 < x then
    (1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α) *
      Real.exp (-((1 - α) / ν)) / x ^ (1 + α)
  else 0

/-- Defining equation for `unscaledNtsSubordinatorDensity`. -/
theorem unscaledNtsSubordinatorDensity_def (α ν x : ℝ) :
    unscaledNtsSubordinatorDensity α ν x =
      if 0 < α ∧ α < 1 ∧ 0 < ν ∧ 0 < x then
        (1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α) *
          Real.exp (-((1 - α) / ν)) / x ^ (1 + α)
      else 0 := rfl

/-- **Erratum witness (divergent first moment without $x$ in the exponential)**: for any
$0 < \alpha < 1$ and $\nu > 0$,
$x \mapsto x \cdot \mathrm{unscaledNtsSubordinatorDensity}\,\alpha\,\nu\,x$
is not integrable on $(0, \infty)$, contradicting $\mathbb{E}[L(1)] = 1$. -/
theorem not_integrableOn_mul_unscaledNtsSubordinatorDensity {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) :
    ¬ IntegrableOn (fun x : ℝ ↦ x * unscaledNtsSubordinatorDensity α ν x) (Set.Ioi (0 : ℝ)) := by
  intro hint
  let C : ℝ := (1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α) * Real.exp (-((1 - α) / ν))
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hC : C ≠ 0 := by positivity
  have hcongr : EqOn (fun x : ℝ ↦ x * unscaledNtsSubordinatorDensity α ν x)
      (fun x : ℝ ↦ C * x ^ (-α)) (Ioi (1 : ℝ)) := by
    intro x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only
    rw [unscaledNtsSubordinatorDensity_def, ite_eq_left ⟨hα0, hα1, hν, hx0⟩]
    have hrpow : x / x ^ (1 + α) = x ^ (-α) := by
      simpa [Real.rpow_one, sub_add_cancel_left] using (Real.rpow_sub hx0 1 (1 + α)).symm
    dsimp only [C]; rw [← hrpow]; ring
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioi (1 : ℝ)) := by
    simpa only [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC)] using
      (hint.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun hcongr measurableSet_Ioi
  linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hint_rpow]

end NTSProcess

end Papers.arxiv_2105_03071
