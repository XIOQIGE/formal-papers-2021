module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Lauber Bonomo, Arnab Pal, Shlomi
   Reuveni, "Mitigating long queues and waiting times with service resetting", arXiv:2111.02097
   (v1), https://arxiv.org/abs/2111.02097, DOI: https://doi.org/10.1093/pnasnexus/pgac070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02097.Basic
public import Papers.arxiv_2111_02097.GeneralRestart
public import Papers.arxiv_2111_02097.PoissonResetting
public import Papers.arxiv_2111_02097.SharpResetting
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Log-Normal and Pareto Service-Time Examples Under Service Resetting

This module formalizes Section 6 (``) of Bonomo, Pal, and Reuveni
(`arXiv:2111.02097v1`), evaluating the general Pollaczek–Khinchin, Poissonian resetting, and
sharp resetting formulas on two canonical heavy-tailed service-time distributions:

1. **Log-normal service times (Section 6.1, ``)**:
   density (Eq. `\eqref{log normal dist}`), survival function in terms of `TauCeti.Real.erfc`
   (Eq. `\eqref{Survival LogNormal}`), mean $e^{\mu + \sigma^2/2}$ (Eq. `\eqref{mean log normal}`),
   variance $(e^{\sigma^2} - 1)e^{2\mu + \sigma^2}$ (Eq. `\eqref{var log normal}`),
   scale-invariant squared coefficient of variation $CV^2 = e^{\sigma^2} - 1$
   (Eq. `\eqref{CV log normal}`), high-variability threshold $\sigma^2 > \ln 2$, and stationarity
   equations for $r^*$ and $\tau^*$ (Eqs. `\eqref{trans r*}`, `\eqref{transc-1}`).
2. **Pareto service times (Section 6.2, ``)**:
   density $\alpha L^\alpha / t^{\alpha + 1}$ (Eq. `\eqref{Pareto dist}`), survival function
   $(t / L)^{-\alpha}$ (Eq. `\eqref{Survival Pareto}`), regime-dependent mean and variance
   (Eqs. `\eqref{Mean Pareto}`, `\eqref{Variance Pareto}`), scale-invariant squared coefficient
   of variation $CV^2 = \frac{1}{\alpha(\alpha - 2)}$ for $\alpha > 2$ (Eq. `\eqref{CV pareto}`),
   Laplace transform $\tilde{S}(r) = \alpha (Lr)^\alpha \Gamma(-\alpha, Lr)$
   (Eq. `\eqref{Laplace Pareto}`), exact mean and second moment under Poissonian resetting
   (Eqs. `\eqref{mean Sr Pareto}`, (501)) and under sharp resetting for $\tau > L$
   (Eqs. `\eqref{mean Pareto sharp restart}`, `\eqref{second moment Pareto sharp restart}`), and
   the sharp-resetting stationarity fixed-point equation
   $\mathcal{G}(\langle S \rangle, \alpha, \tau^*) = \tau^*$ (Eqs. `\eqref{transc-2}`–(528)).
3. **Intended-domain non-vacuity witnesses**: explicit verification of the resetting hypotheses
   and mean service-time reduction on concrete heavy-tailed Pareto distributions.

## Main declarations

* `Papers.arxiv_2111_02097.logNormalServiceMeasure`,
  `Papers.arxiv_2111_02097.logNormalPDFReal_eq_paper`,
  `Papers.arxiv_2111_02097.survivalFun_logNormalServiceMeasure`,
  `Papers.arxiv_2111_02097.integral_id_logNormalServiceMeasure`,
  `Papers.arxiv_2111_02097.variance_id_logNormalServiceMeasure`,
  `Papers.arxiv_2111_02097.coeffVarSq_logNormalServiceMeasure`,
  `Papers.arxiv_2111_02097.one_lt_coeffVarSq_logNormalServiceMeasure_iff`,
  `Papers.arxiv_2111_02097.logNormal_poisson_stationary_iff`,
  `Papers.arxiv_2111_02097.logNormal_sharp_stationary_iff`.
* `Papers.arxiv_2111_02097.paretoPDFReal_eq_paper`,
  `Papers.arxiv_2111_02097.survivalFun_paretoMeasure`,
  `Papers.arxiv_2111_02097.integral_id_paretoMeasure`,
  `Papers.arxiv_2111_02097.not_integrable_id_paretoMeasure`,
  `Papers.arxiv_2111_02097.variance_id_paretoMeasure`,
  `Papers.arxiv_2111_02097.not_memLp_two_paretoMeasure`,
  `Papers.arxiv_2111_02097.coeffVarSq_paretoMeasure`,
  `Papers.arxiv_2111_02097.one_lt_coeffVarSq_paretoMeasure_iff`,
  `Papers.arxiv_2111_02097.serviceLaplace_paretoMeasure`,
  `Papers.arxiv_2111_02097.poissonRestartMean_paretoMeasure`,
  `Papers.arxiv_2111_02097.poissonRestartSecondMoment_paretoMeasure`,
  `Papers.arxiv_2111_02097.paretoPoissonStationaryS`,
  `Papers.arxiv_2111_02097.pareto_poisson_stationary_iff`,
  `Papers.arxiv_2111_02097.sharpRestartMean_paretoMeasure`,
  `Papers.arxiv_2111_02097.sharpRestartSecondMoment_paretoMeasure`,
  `Papers.arxiv_2111_02097.paretoSharpStationaryG`,
  `Papers.arxiv_2111_02097.pareto_sharp_stationary_iff`,
  `Papers.arxiv_2111_02097.pareto_resetting_witness`,
  `Papers.arxiv_2111_02097.twoPoint_sharp_resetting_witness`.

## Source correspondence

Corresponds to Section 6 (``, Subsections `` and
``, Eqs. `\eqref{log normal dist}`–`\eqref{transc-2}`) of
`arXivSubmission.tex` (`arXiv:2111.02097v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_02097

/-! ### 1. Log-Normal Service Time Distribution (Section 6.1) -/

/-- The log-normal service-time law $\mathrm{LogNormal}(\mu, \sigma^2)$ for log-mean
$\mu \in \mathbb{R}$ and log-standard-deviation $\sigma > 0$. -/
def logNormalServiceMeasure (μ σ : ℝ) : Measure ℝ :=
  logNormalMeasure μ (Real.toNNReal (σ ^ 2))

/-- Definitional unfolding of `logNormalServiceMeasure`. -/
lemma logNormalServiceMeasure_def (μ σ : ℝ) :
    logNormalServiceMeasure μ σ = logNormalMeasure μ (Real.toNNReal (σ ^ 2)) := rfl

private lemma toNNReal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) : Real.toNNReal (σ ^ 2) ≠ 0 := by
  rw [ne_eq, Real.toNNReal_eq_zero]
  nlinarith

private lemma coe_toNNReal_sq (σ : ℝ) :
    ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 :=
  Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)

/-- **Log-normal probability density function (Eq. `\eqref{log normal dist}`)**:
for $\sigma > 0$ and $t > 0$,
$f_S(t) = \frac{1}{\sqrt{2\pi}\sigma t} \exp\!\left(-\frac{(\ln t - \mu)^2}{2\sigma^2}\right)$. -/
theorem logNormalPDFReal_eq_paper {μ σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    logNormalPDFReal μ (Real.toNNReal (σ ^ 2)) t =
      1 / (√(2 * Real.pi) * σ * t) * Real.exp (-((Real.log t - μ) ^ 2 / (2 * σ ^ 2))) := by
  rw [logNormalPDFReal_of_pos ht, coe_toNNReal_sq σ]
  have hsqrt : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsqrt]
  have hneg : -((Real.log t - μ) ^ 2) / (2 * σ ^ 2) = -((Real.log t - μ) ^ 2 / (2 * σ ^ 2)) :=
    neg_div _ _
  rw [hneg]
  ring

/-- **Log-normal survival function (Eq. `\eqref{Survival LogNormal}`)**:
$q_S(t) = \frac{1}{2}\mathrm{erfc}\!\left(-\frac{\mu - \ln t}{\sqrt{2}\sigma}\right)$ for $t > 0$
and $q_S(t) = 1$ for $t \le 0$. -/
theorem survivalFun_logNormalServiceMeasure {μ σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    survivalFun (logNormalServiceMeasure μ σ) t =
      if 0 < t then
        (1 / 2 : ℝ) * TauCeti.Real.erfc (-((μ - Real.log t) / (√2 * σ)))
      else 1 := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := toNNReal_sq_ne_zero hσ
  rw [survivalFun_def, logNormalServiceMeasure_def, cdf_logNormalMeasure_eq μ hv t]
  by_cases ht : 0 < t
  · have hle : ¬ t ≤ 0 := not_le.mpr ht
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
      coe_toNNReal_sq σ, TauCeti.Real.erfc_def]
    have hsqrt : √(2 * σ ^ 2) = √2 * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have harg : -((μ - Real.log t) / (√2 * σ)) = (Real.log t - μ) / √(2 * σ ^ 2) := by
      rw [hsqrt]; ring
    rw [harg]
    ring
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
      ite_eq_left_iff.mpr (fun h ↦ absurd hle h), sub_zero]

/-- **Mean of the log-normal service time (Eq. `\eqref{mean log normal}`)**:
$\langle S \rangle = e^{\mu + \sigma^2 / 2}$. -/
theorem integral_id_logNormalServiceMeasure (μ σ : ℝ) :
    ∫ s, s ∂(logNormalServiceMeasure μ σ) = Real.exp (μ + σ ^ 2 / 2) := by
  rw [logNormalServiceMeasure_def, integral_id_logNormalMeasure, coe_toNNReal_sq σ]

/-- **Variance of the log-normal service time (Eq. `\eqref{var log normal}`)**:
$\mathrm{Var}(S) = (e^{\sigma^2} - 1) e^{2\mu + \sigma^2}$. -/
theorem variance_id_logNormalServiceMeasure (μ σ : ℝ) :
    Var[id; logNormalServiceMeasure μ σ] =
      (Real.exp (σ ^ 2) - 1) * Real.exp (2 * μ + σ ^ 2) := by
  rw [logNormalServiceMeasure_def, variance_id_logNormalMeasure, coe_toNNReal_sq σ]

/-- **Squared coefficient of variation of the log-normal service time
(Eq. `\eqref{CV log normal}`)**: $CV^2 = e^{\sigma^2} - 1$ (independent of $\mu$). -/
theorem coeffVarSq_logNormalServiceMeasure (μ σ : ℝ) :
    coeffVarSq (logNormalServiceMeasure μ σ) = Real.exp (σ ^ 2) - 1 := by
  rw [coeffVarSq_def, variance_id_logNormalServiceMeasure μ σ,
    integral_id_logNormalServiceMeasure μ σ]
  have hexp_sq : (Real.exp (μ + σ ^ 2 / 2)) ^ 2 = Real.exp (2 * μ + σ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_sq]
  have hne : Real.exp (2 * μ + σ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hne]

/-- **High-variability regime for log-normal service times**:
$CV^2 > 1 \iff \sigma^2 > \ln 2$. -/
theorem one_lt_coeffVarSq_logNormalServiceMeasure_iff (μ σ : ℝ) :
    1 < coeffVarSq (logNormalServiceMeasure μ σ) ↔ Real.log 2 < σ ^ 2 := by
  rw [coeffVarSq_logNormalServiceMeasure μ σ]
  constructor
  · intro h
    have h2 : (2 : ℝ) < Real.exp (σ ^ 2) := by linarith
    simpa [Real.log_exp] using Real.log_lt_log (by positivity : (0 : ℝ) < 2) h2
  · intro h
    have h2 : (2 : ℝ) < Real.exp (σ ^ 2) := by
      simpa [Real.exp_log (by positivity : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr h
    linarith

/-- **Unique determination of $\mu$ from prescribed mean $m > 0$ and shape $\sigma$**:
$\langle S \rangle = m \iff \mu = \ln m - \sigma^2 / 2$. -/
theorem logNormal_mean_param_eq {μ σ m : ℝ} (hm : 0 < m) :
    ∫ s, s ∂(logNormalServiceMeasure μ σ) = m ↔ μ = Real.log m - σ ^ 2 / 2 := by
  rw [integral_id_logNormalServiceMeasure μ σ]
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp] at hlog
    linarith
  · intro h
    rw [h, sub_add_cancel, Real.exp_log hm]

/-- **Log-normal stationarity equation for optimal Poissonian rate $r^*$
(Eq. `\eqref{trans r*}`)**: under prescribed mean $\langle S \rangle = m > 0$
($\mu = \ln m - \sigma^2 / 2$) and shape $\sigma > 0$, stationarity of $\langle S_r \rangle$ at
$r > 0$ reduces to Eq. `\eqref{r* equation}` for
`logNormalServiceMeasure (Real.log m - σ ^ 2 / 2) σ` (which has mean $m$). -/
theorem logNormal_poisson_stationary_iff {m σ r : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hr : 0 < r) :
    let μS := logNormalServiceMeasure (Real.log m - σ ^ 2 / 2) σ
    ∫ s, s ∂μS = m ∧
      0 < Var[id; μS] ∧
      (deriv (poissonRestartMean μS) r = 0 ↔
        serviceLaplace μS r ^ 2 - serviceLaplace μS r - r * deriv (serviceLaplace μS) r = 0) := by
  intro μS
  have _ : IsProbabilityMeasure μS := by
    dsimp only [μS]; rw [logNormalServiceMeasure_def]; infer_instance
  have hmean : ∫ s, s ∂μS = m := (logNormal_mean_param_eq hm).mpr rfl
  have hvar : 0 < Var[id; μS] := by
    dsimp only [μS]
    rw [variance_id_logNormalServiceMeasure]
    have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
    exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hsq)) (Real.exp_pos _)
  have hsupp : μS (Set.Iio 0) = 0 := by
    dsimp only [μS]; rw [logNormalServiceMeasure_def]
    exact measure_mono_null Set.Iio_subset_Iic_self (logNormalMeasure_Iic_zero _ _)
  exact ⟨hmean, hvar, poissonRestart_stationary_iff hsupp hr (serviceLaplace_pos hsupp hr.le).ne'⟩

/-- **Log-normal stationarity equation for optimal sharp resetting period $\tau^*$
(Eq. `\eqref{transc-1}`)**: under prescribed mean $\langle S \rangle = m > 0$
($\mu = \ln m - \sigma^2 / 2$) and $\sigma > 0$, substituting Eq. `\eqref{Survival LogNormal}` into
Eq. `\eqref{tau* equation}` gives the fixed-point stationarity equation for $\tau^* > 0$ in terms
of `TauCeti.Real.erfc` and the log-normal density `logNormalPDFReal`. -/
theorem logNormal_sharp_stationary_iff {m σ τ : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hτ : 0 < τ) :
    let μS := logNormalServiceMeasure (Real.log m - σ ^ 2 / 2) σ
    ∫ s, s ∂μS = m ∧
      (deriv (sharpRestartMean μS) τ = 0 ↔
        survivalFun μS τ - survivalFun μS τ ^ 2 -
          logNormalPDFReal (Real.log m - σ ^ 2 / 2) (Real.toNNReal (σ ^ 2)) τ *
            ∫ t in (0 : ℝ)..τ, survivalFun μS t = 0) := by
  intro μS
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := toNNReal_sq_ne_zero hσ
  have _ : IsProbabilityMeasure μS := by
    dsimp only [μS]; rw [logNormalServiceMeasure_def]; infer_instance
  have hmean : ∫ s, s ∂μS = m := (logNormal_mean_param_eq hm).mpr rfl
  set mu₀ : ℝ := Real.log m - σ ^ 2 / 2
  have hq_congr : survivalFun μS =ᶠ[𝓝 τ]
      fun t ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (-((mu₀ - Real.log t) / (√2 * σ))) := by
    filter_upwards [Ioi_mem_nhds hτ] with t ht
    rw [survivalFun_logNormalServiceMeasure hσ t,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Set.mem_Ioi.mp ht) h)]
  have hd_inner : HasDerivAt (fun t : ℝ ↦ -((mu₀ - Real.log t) / (√2 * σ)))
      (1 / (√2 * σ * τ)) τ := by
    have hdlog : HasDerivAt (fun t : ℝ ↦ Real.log t) (τ⁻¹) τ := Real.hasDerivAt_log hτ.ne'
    have hd_sub : HasDerivAt (fun t : ℝ ↦ -((mu₀ - Real.log t) / (√2 * σ)))
        (-((0 - τ⁻¹) / (√2 * σ))) τ := (((hasDerivAt_const τ mu₀).sub hdlog).div_const _).neg
    refine hd_sub.congr_deriv ?_
    field_simp [hσ.ne', hτ.ne']
    ring
  have hd_erfc : HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (-((mu₀ - Real.log t) / (√2 * σ))))
      (-(logNormalPDFReal mu₀ (Real.toNNReal (σ ^ 2)) τ)) τ := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc (-((mu₀ - Real.log t) / (√2 * σ))))
        (-(2 / √Real.pi * Real.exp (-(-((mu₀ - Real.log τ) / (√2 * σ))) ^ 2)) *
          (1 / (√2 * σ * τ))) τ :=
      (TauCeti.Real.hasDerivAt_erfc (-((mu₀ - Real.log τ) / (√2 * σ)))).comp τ hd_inner
    refine (hcomp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [logNormalPDFReal_eq_paper hσ hτ]
    have harg : (-((mu₀ - Real.log τ) / (√2 * σ))) ^ 2 =
        (Real.log τ - mu₀) ^ 2 / (2 * σ ^ 2) := by
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
      calc (-((mu₀ - Real.log τ) / (√2 * σ))) ^ 2
          = (Real.log τ - mu₀) ^ 2 / ((√2) ^ 2 * σ ^ 2) := by ring
        _ = (Real.log τ - mu₀) ^ 2 / (2 * σ ^ 2) := by rw [hsq2]
    have hsqrt : √(2 * Real.pi) = √2 * √Real.pi := by
      rw [Real.sqrt_mul (by positivity)]
    rw [harg, hsqrt]
    field_simp [hσ.ne', hτ.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hdq : HasDerivAt (survivalFun μS) (-(logNormalPDFReal mu₀ (Real.toNNReal (σ ^ 2)) τ)) τ :=
    hd_erfc.congr_of_eventuallyEq hq_congr
  have hq_lt : survivalFun μS τ < 1 := by
    rw [survivalFun_def]
    have hcpos : 0 < cdf μS τ := by
      dsimp only [μS]
      rw [logNormalServiceMeasure_def, cdf_logNormalMeasure_eq mu₀ hv τ,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ))]
      have h1 : -1 < TauCeti.Real.erf ((Real.log τ - mu₀) / √(2 * ↑(Real.toNNReal (σ ^ 2)))) :=
        TauCeti.Real.neg_one_lt_erf _
      linarith
    linarith
  refine ⟨hmean, ?_⟩
  rw [sharpRestart_stationary_iff hq_lt hdq, neg_mul, ← sub_eq_add_neg]

/-! ### 2. Pareto Service Time Distribution (Section 6.2) -/

private lemma paretoMeasure_eq_withDensity (L α : ℝ) :
    paretoMeasure L α = volume.withDensity (paretoPDF L α) := rfl

private lemma measurable_paretoPDF' (L α : ℝ) : Measurable (paretoPDF L α) :=
  (measurable_paretoPDFReal L α).ennreal_ofReal

private lemma paretoMeasure_Iio_L {L α : ℝ} :
    paretoMeasure L α (Set.Iio L) = 0 := by
  rw [paretoMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le (le_refl L)

private lemma paretoMeasure_Iio_zero {L α : ℝ} (hL : 0 ≤ L) :
    paretoMeasure L α (Set.Iio 0) = 0 :=
  measure_mono_null (Set.Iio_subset_Iio hL) paretoMeasure_Iio_L

private lemma integral_paretoMeasure_eq_Ioi {L α : ℝ} (hL : 0 < L) (hα : 0 < α)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂(paretoMeasure L α) =
      ∫ x in Set.Ioi L, (α * L ^ α * x ^ (-(α + 1))) * g x := by
  rw [paretoMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (measurable_paretoPDF' L α)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ ↦ (paretoPDF L α x).toReal • g x) =ᵐ[volume]
      (Set.Ioi L).indicator (fun x : ℝ ↦ (α * L ^ α * x ^ (-(α + 1))) * g x) := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ L := compl_mem_ae_iff.mpr (measure_singleton L)
    filter_upwards [hae] with x hx
    rw [paretoPDF, ENNReal.toReal_ofReal (paretoPDFReal_nonneg hL.le hα.le x), paretoPDFReal]
    by_cases hlt : L < x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h), Set.indicator_of_mem hlt, smul_eq_mul]
    · have hlt' : x < L := lt_of_le_of_ne (not_lt.mp hlt) hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt')),
        Set.indicator_of_notMem hlt, zero_smul]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioi]

/-- **Pareto probability density function (Eq. `\eqref{Pareto dist}`)**:
for $L > 0$, $\alpha > 0$, and $t \ge L$, $f_S(t) = \frac{\alpha L^\alpha}{t^{\alpha + 1}} > 0$. -/
theorem paretoPDFReal_eq_paper {L α t : ℝ} (hL : 0 < L) (hα : 0 < α) (ht : L ≤ t) :
    paretoPDFReal L α t = α * L ^ α / t ^ (α + 1) ∧ 0 < paretoPDFReal L α t := by
  have ht_pos : 0 < t := lt_of_lt_of_le hL ht
  have heq : paretoPDFReal L α t = α * L ^ α / t ^ (α + 1) := by
    rw [paretoPDFReal, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Real.rpow_neg ht_pos.le,
      div_eq_mul_inv]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_pos (mul_pos hα (Real.rpow_pos_of_pos hL α)) (Real.rpow_pos_of_pos ht_pos (α + 1))

/-- **Pareto survival function (Eq. `\eqref{Survival Pareto}`)**:
$q_S(t) = (t / L)^{-\alpha}$ for $t \ge L$, and $q_S(t) = 1$ for $t < L$. -/
theorem survivalFun_paretoMeasure {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    survivalFun (paretoMeasure L α) t = if L ≤ t then (t / L) ^ (-α) else 1 := by
  have _ : IsProbabilityMeasure (paretoMeasure L α) := isProbabilityMeasure_paretoMeasure hL hα
  split_ifs with ht
  · have ht_pos : 0 < t := lt_of_lt_of_le hL ht
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, paretoMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Ioi]
    have hset : ∫⁻ x in Set.Ioi t, paretoPDF L α x =
        ∫⁻ x in Set.Ioi t, ENNReal.ofReal (α * L ^ α * x ^ (-(α + 1))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      exact paretoPDF_of_le (ht.trans (Set.mem_Ioi.mp hx).le)
    have hint_on : IntegrableOn (fun x : ℝ ↦ α * L ^ α * x ^ (-(α + 1))) (Set.Ioi t) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) ht_pos).const_mul _
    have hnn_ae : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi t)]
        fun x ↦ α * L ^ α * x ^ (-(α + 1)) := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hx_pos : 0 < x := lt_trans ht_pos hx
      exact mul_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg hx_pos.le _)
    have hint_eq := integral_eq_lintegral_of_nonneg_ae hnn_ae hint_on.aestronglyMeasurable
    rw [hset, ← hint_eq, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht_pos]
    have heval : α * L ^ α * (-t ^ (-(α + 1) + 1) / (-(α + 1) + 1)) = (t / L) ^ (-α) := by
      have h1 : -(α + 1) + 1 = -α := by ring
      rw [h1, Real.div_rpow ht_pos.le hL.le, Real.rpow_neg ht_pos.le, Real.rpow_neg hL.le]
      field_simp [hα.ne', (Real.rpow_pos_of_pos hL α).ne', (Real.rpow_pos_of_pos ht_pos α).ne']
    exact heval
  · have hlt : t < L := not_le.mp ht
    rw [survivalFun_eq_measureReal_Ioi]
    have hsub : (Set.Ioi t)ᶜ ⊆ Set.Iio L := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
      exact lt_of_le_of_lt hx hlt
    have hcompl : paretoMeasure L α (Set.Ioi t)ᶜ = 0 :=
      measure_mono_null hsub paretoMeasure_Iio_L
    have hadd := measureReal_add_measureReal_compl
      (μ := paretoMeasure L α) (s := Set.Ioi t) measurableSet_Ioi
    rw [probReal_univ, measureReal_def (s := (Set.Ioi t)ᶜ), hcompl,
      ENNReal.toReal_zero, add_zero] at hadd
    exact hadd

private lemma integrable_rpow_paretoMeasure_iff {L α q : ℝ} (hL : 0 < L) (hα : 0 < α) :
    Integrable (fun x : ℝ ↦ x ^ q) (paretoMeasure L α) ↔ q < α := by
  rw [paretoMeasure_eq_withDensity,
    integrable_withDensity_iff (measurable_paretoPDF' L α)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ ↦ x ^ q * (paretoPDF L α x).toReal) =ᵐ[volume]
      (Set.Ioi L).indicator (fun x : ℝ ↦ (α * L ^ α) * x ^ (q - α - 1)) := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ L := compl_mem_ae_iff.mpr (measure_singleton L)
    filter_upwards [hae] with x hx
    rw [paretoPDF, ENNReal.toReal_ofReal (paretoPDFReal_nonneg hL.le hα.le x), paretoPDFReal]
    by_cases hlt : L < x
    · have hx_pos : 0 < x := lt_trans hL hlt
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h), Set.indicator_of_mem hlt]
      calc x ^ q * (α * L ^ α * x ^ (-(α + 1)))
          = (α * L ^ α) * (x ^ q * x ^ (-(α + 1))) := by ring
        _ = (α * L ^ α) * x ^ (q + -(α + 1)) := by rw [← Real.rpow_add hx_pos]
        _ = (α * L ^ α) * x ^ (q - α - 1) := by ring_nf
    · have hlt' : x < L := lt_of_le_of_ne (not_lt.mp hlt) hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt')),
        Set.indicator_of_notMem hlt, mul_zero]
  have hne : α * L ^ α ≠ 0 := mul_ne_zero hα.ne' (Real.rpow_pos_of_pos hL α).ne'
  rw [integrable_congr hcongr, integrable_indicator_iff measurableSet_Ioi]
  constructor
  · intro h
    have h' : IntegrableOn (fun x : ℝ ↦ (α * L ^ α)⁻¹ * ((α * L ^ α) * x ^ (q - α - 1)))
        (Set.Ioi L) volume := h.const_mul (α * L ^ α)⁻¹
    have h'' : IntegrableOn (fun x : ℝ ↦ x ^ (q - α - 1)) (Set.Ioi L) volume := by
      refine h'.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      change (α * L ^ α)⁻¹ * ((α * L ^ α) * x ^ (q - α - 1)) = x ^ (q - α - 1)
      field_simp [hne]
    rw [integrableOn_Ioi_rpow_iff hL] at h''
    linarith
  · intro h
    have h' : IntegrableOn (fun x : ℝ ↦ x ^ (q - α - 1)) (Set.Ioi L) volume :=
      (integrableOn_Ioi_rpow_iff hL).mpr (by linarith)
    exact h'.const_mul (α * L ^ α)

/-- **Finite Pareto mean for $\alpha > 1$ (Eq. `\eqref{Mean Pareto}`, second branch)**:
$\langle S \rangle = \frac{\alpha L}{\alpha - 1}$. -/
theorem integral_id_paretoMeasure {L α : ℝ} (hL : 0 < L) (hα : 1 < α) :
    ∫ s, s ∂(paretoMeasure L α) = α * L / (α - 1) := by
  have hα0 : 0 < α := by linarith
  rw [integral_paretoMeasure_eq_Ioi hL hα0]
  have hcongr : Set.EqOn (fun x : ℝ ↦ α * L ^ α * x ^ (-(α + 1)) * x)
      (fun x : ℝ ↦ (α * L ^ α) * x ^ (-α)) (Set.Ioi L) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hL hx
    calc α * L ^ α * x ^ (-(α + 1)) * x
        = α * L ^ α * (x ^ (-(α + 1)) * x ^ (1 : ℝ)) := by simp; ring
      _ = α * L ^ α * x ^ (-(α + 1) + 1) := by rw [← Real.rpow_add hx_pos]
      _ = α * L ^ α * x ^ (-α) := by ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hL]
  have h1 : -α + 1 = -(α - 1) := by ring
  rw [h1, Real.rpow_neg hL.le]
  have hpow : L ^ α = L * L ^ (α - 1) := by
    calc L ^ α = L ^ ((1 : ℝ) + (α - 1)) := by ring_nf
      _ = L ^ (1 : ℝ) * L ^ (α - 1) := Real.rpow_add hL _ _
      _ = L * L ^ (α - 1) := by simp
  rw [hpow]
  field_simp [(sub_pos.mpr hα).ne', (Real.rpow_pos_of_pos hL (α - 1)).ne']

/-- **Infinite Pareto mean for $0 < \alpha \le 1$ (Eq. `\eqref{Mean Pareto}`, first branch)**:
the identity function is not integrable with respect to `paretoMeasure L α`. -/
theorem not_integrable_id_paretoMeasure {L α : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ Integrable id (paretoMeasure L α) := by
  have hiff := integrable_rpow_paretoMeasure_iff (q := 1) hL hα0
  have hnot : ¬ Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) (paretoMeasure L α) :=
    hiff.not.mpr (not_lt.mpr hα1)
  intro hint
  have hint' : Integrable (fun x : ℝ ↦ x) (paretoMeasure L α) := hint
  exact hnot (hint'.congr (ae_of_all _ fun x ↦ (Real.rpow_one x).symm))

/-- **Second moment of the Pareto distribution for $\alpha > 2$**:
$\langle S^2 \rangle = \frac{\alpha L^2}{\alpha - 2}$. -/
theorem integral_sq_paretoMeasure {L α : ℝ} (hL : 0 < L) (hα : 2 < α) :
    ∫ s, s ^ 2 ∂(paretoMeasure L α) = α * L ^ 2 / (α - 2) := by
  have hα0 : 0 < α := by linarith
  rw [integral_paretoMeasure_eq_Ioi hL hα0]
  have hcongr : Set.EqOn (fun x : ℝ ↦ α * L ^ α * x ^ (-(α + 1)) * x ^ 2)
      (fun x : ℝ ↦ (α * L ^ α) * x ^ (-(α - 1))) (Set.Ioi L) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hL hx
    have h2 : x ^ 2 = x ^ (2 : ℝ) := by norm_cast
    calc α * L ^ α * x ^ (-(α + 1)) * x ^ 2
        = α * L ^ α * (x ^ (-(α + 1)) * x ^ (2 : ℝ)) := by rw [h2]; ring
      _ = α * L ^ α * x ^ (-(α + 1) + 2) := by rw [← Real.rpow_add hx_pos]
      _ = α * L ^ α * x ^ (-(α - 1)) := by ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hL]
  have h1 : -(α - 1) + 1 = -(α - 2) := by ring
  rw [h1, Real.rpow_neg hL.le]
  have hpow : L ^ α = L ^ 2 * L ^ (α - 2) := by
    calc L ^ α = L ^ ((2 : ℝ) + (α - 2)) := by ring_nf
      _ = L ^ (2 : ℝ) * L ^ (α - 2) := Real.rpow_add hL _ _
      _ = L ^ 2 * L ^ (α - 2) := by norm_cast
  rw [hpow]
  field_simp [(sub_pos.mpr hα).ne', (Real.rpow_pos_of_pos hL (α - 2)).ne']

/-- **Finite variance of the Pareto distribution for $\alpha > 2$
(Eq. `\eqref{Variance Pareto}`, second branch)**:
$\mathrm{Var}(S) = \frac{\alpha L^2}{(\alpha - 1)^2(\alpha - 2)}$. -/
theorem variance_id_paretoMeasure {L α : ℝ} (hL : 0 < L) (hα : 2 < α) :
    Var[id; paretoMeasure L α] = α * L ^ 2 / ((α - 1) ^ 2 * (α - 2)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 < α := by linarith
  have _ : IsProbabilityMeasure (paretoMeasure L α) := isProbabilityMeasure_paretoMeasure hL hα0
  have h2 : MemLp id 2 (paretoMeasure L α) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa using (integrable_rpow_paretoMeasure_iff (q := 2) hL hα0).mpr hα
  rw [variance_eq_sub h2]
  change (∫ s, s ^ 2 ∂(paretoMeasure L α)) - (∫ s, s ∂(paretoMeasure L α)) ^ 2 =
    α * L ^ 2 / ((α - 1) ^ 2 * (α - 2))
  rw [integral_sq_paretoMeasure hL hα, integral_id_paretoMeasure hL hα1]
  have hne1 : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
  have hne2 : α - 2 ≠ 0 := (sub_pos.mpr hα).ne'
  field_simp [hne1, hne2]
  ring

/-- **Infinite Pareto variance for $0 < \alpha \le 2$
(Eq. `\eqref{Variance Pareto}`, first branch)**: `id` is not in
$L^2(\mathrm{Pareto}(L, \alpha))$. -/
theorem not_memLp_two_paretoMeasure {L α : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ¬ MemLp id 2 (paretoMeasure L α) := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  have hiff := integrable_rpow_paretoMeasure_iff (q := 2) hL hα0
  simpa using hiff.not.mpr (not_lt.mpr hα2)

/-- **Squared coefficient of variation of the Pareto service time (Eq. `\eqref{CV pareto}`)**:
for $\alpha > 2$, $CV^2 = \frac{1}{\alpha(\alpha - 2)}$ (independent of $L$). -/
theorem coeffVarSq_paretoMeasure {L α : ℝ} (hL : 0 < L) (hα : 2 < α) :
    coeffVarSq (paretoMeasure L α) = 1 / (α * (α - 2)) := by
  have hα1 : 1 < α := by linarith
  rw [coeffVarSq_def, variance_id_paretoMeasure hL hα, integral_id_paretoMeasure hL hα1]
  have hne0 : α ≠ 0 := (by linarith : 0 < α).ne'
  have hne1 : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
  have hne2 : α - 2 ≠ 0 := (sub_pos.mpr hα).ne'
  field_simp [hL.ne', hne0, hne1, hne2]

/-- **High-variability window for Pareto service times**:
for $\alpha > 2$, $CV^2 > 1 \iff 2 < \alpha < 1 + \sqrt{2}$. -/
theorem one_lt_coeffVarSq_paretoMeasure_iff {L α : ℝ} (hL : 0 < L) (hα : 2 < α) :
    1 < coeffVarSq (paretoMeasure L α) ↔ 2 < α ∧ α < 1 + √2 := by
  rw [coeffVarSq_paretoMeasure hL hα, one_lt_div (by positivity)]
  refine ⟨fun h ↦ ⟨hα, ?_⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
  · have hsq : (α - 1) ^ 2 < 2 := by nlinarith
    have hsub : α - 1 < √2 := by
      have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (by linarith)] at this
    linarith
  · have hsub : α - 1 < √2 := by linarith
    have hsq : (α - 1) ^ 2 < 2 := by
      have := Real.rpow_lt_rpow (by linarith) hsub (by norm_num : (0 : ℝ) < 2)
      simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)] using this
    nlinarith

/-- **Unique determination of $L$ from prescribed mean $m > 0$ and shape $\alpha > 1$**:
$\langle S \rangle = m \iff L = \frac{m (\alpha - 1)}{\alpha}$. -/
theorem pareto_mean_param_eq {L α m : ℝ} (hL : 0 < L) (hα : 1 < α) :
    ∫ s, s ∂(paretoMeasure L α) = m ↔ L = m * (α - 1) / α := by
  rw [integral_id_paretoMeasure hL hα]
  have hα0 : α ≠ 0 := (by linarith : 0 < α).ne'
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  constructor <;> intro h
  · rw [← h]; field_simp [hα0, hα1]
  · rw [h]; field_simp [hα0, hα1]

/-- **Laplace transform of the Pareto service time (Eq. `\eqref{Laplace Pareto}`)**:
for $L, \alpha, r > 0$,
$\tilde{S}(r) = \alpha (Lr)^\alpha \Gamma(-\alpha, Lr)$. -/
theorem serviceLaplace_paretoMeasure {L α r : ℝ} (hL : 0 < L) (hα : 0 < α) (hr : 0 < r) :
    serviceLaplace (paretoMeasure L α) r =
      α * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r) := by
  rw [serviceLaplace_apply, integral_paretoMeasure_eq_Ioi hL hα]
  have hcongr : Set.EqOn (fun x : ℝ ↦ α * L ^ α * x ^ (-(α + 1)) * Real.exp (-(r * x)))
      (fun x : ℝ ↦ (α * L ^ α) * (x ^ (-α - 1) * Real.exp (-(r * x)))) (Set.Ioi L) := by
    intro x _
    have hexp : -(α + 1) = -α - 1 := by ring
    rw [hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_Ioi_rpow_mul_exp_neg_mul (-α) hr hL.le]
  have hmul_pow : L ^ α * r ^ (-(-α)) = (L * r) ^ α := by
    rw [neg_neg, Real.mul_rpow hL.le hr.le]
  calc α * L ^ α * (r ^ (-(-α)) * Real.upperIncompleteGamma (-α) (r * L))
      = α * (L ^ α * r ^ (-(-α))) * Real.upperIncompleteGamma (-α) (L * r) := by
        rw [mul_comm r L]; ring
    _ = α * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r) := by rw [hmul_pow]

/-- **Mean Pareto service time under Poissonian resetting (Eq. `\eqref{mean Sr Pareto}`)**:
$\langle S_r \rangle = \frac{1 - \alpha (Lr)^\alpha \Gamma(-\alpha, Lr)}
{\alpha r (Lr)^\alpha \Gamma(-\alpha, Lr)}$. -/
theorem poissonRestartMean_paretoMeasure {L α r : ℝ} (hL : 0 < L) (hα : 0 < α) (hr : 0 < r) :
    poissonRestartMean (paretoMeasure L α) r =
      (1 - α * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r)) /
        (α * r * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r)) := by
  rw [poissonRestartMean_def, serviceLaplace_paretoMeasure hL hα hr]
  ring

private lemma r_mul_deriv_serviceLaplace_paretoMeasure {L α r : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hr : 0 < r) :
    r * deriv (serviceLaplace (paretoMeasure L α)) r =
      α ^ 2 * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r) -
        α * Real.exp (-(L * r)) := by
  let g : ℝ → ℝ := fun x ↦ α * (L * x) ^ α * Real.upperIncompleteGamma (-α) (L * x)
  have hcongr : serviceLaplace (paretoMeasure L α) =ᶠ[𝓝 r] g := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact serviceLaplace_paretoMeasure hL hα hx
  have hd_eq : deriv (serviceLaplace (paretoMeasure L α)) r = deriv g r := hcongr.deriv_eq
  have hd1 : HasDerivAt (fun x : ℝ ↦ L * x) L r := by
    simpa using (hasDerivAt_id r).const_mul L
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (L * x) ^ α) (α * (L * r) ^ (α - 1) * L) r := by
    have hbase := hd1.rpow_const (p := α) (Or.inl (mul_pos hL hr).ne')
    convert hbase using 1; ring
  have hd_gam : HasDerivAt (fun x : ℝ ↦ Real.upperIncompleteGamma (-α) (L * x))
      (-((L * r) ^ (-α - 1) * Real.exp (-(L * r))) * L) r :=
    (Real.hasDerivAt_upperIncompleteGamma (-α) (mul_pos hL hr)).comp r hd1
  have hdg : HasDerivAt g
      ((α * (α * (L * r) ^ (α - 1) * L)) * Real.upperIncompleteGamma (-α) (L * r) +
        (α * (L * r) ^ α) * (-((L * r) ^ (-α - 1) * Real.exp (-(L * r))) * L)) r :=
    (hd_pow.const_mul α).mul hd_gam
  rw [hd_eq, hdg.deriv]
  have hLr_pos : 0 < L * r := mul_pos hL hr
  have hpow_sub : (L * r) ^ (α - 1) * L * r = (L * r) ^ α := by
    calc (L * r) ^ (α - 1) * L * r = (L * r) ^ (α - 1) * (L * r) ^ (1 : ℝ) := by simp; ring
      _ = (L * r) ^ (α - 1 + 1) := (Real.rpow_add hLr_pos _ _).symm
      _ = (L * r) ^ α := by ring_nf
  have hpow_cancel : (L * r) ^ α * ((L * r) ^ (-α - 1) * Real.exp (-(L * r))) * L * r =
      Real.exp (-(L * r)) := by
    have hprod : (L * r) ^ α * (L * r) ^ (-α - 1) * (L * r) ^ (1 : ℝ) = 1 := by
      rw [← Real.rpow_add hLr_pos, ← Real.rpow_add hLr_pos]
      have : α + (-α - 1) + 1 = 0 := by ring
      rw [this, Real.rpow_zero]
    calc (L * r) ^ α * ((L * r) ^ (-α - 1) * Real.exp (-(L * r))) * L * r
        = ((L * r) ^ α * (L * r) ^ (-α - 1) * (L * r) ^ (1 : ℝ)) * Real.exp (-(L * r)) := by
          simp; ring
      _ = Real.exp (-(L * r)) := by rw [hprod, one_mul]
  calc r * ((α * (α * (L * r) ^ (α - 1) * L)) * Real.upperIncompleteGamma (-α) (L * r) +
          (α * (L * r) ^ α) * (-((L * r) ^ (-α - 1) * Real.exp (-(L * r))) * L))
      = α ^ 2 * ((L * r) ^ (α - 1) * L * r) * Real.upperIncompleteGamma (-α) (L * r) -
          α * ((L * r) ^ α * ((L * r) ^ (-α - 1) * Real.exp (-(L * r))) * L * r) := by ring
    _ = α ^ 2 * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r) -
          α * Real.exp (-(L * r)) := by rw [hpow_sub, hpow_cancel]

/-- **Second moment of Pareto service time under Poissonian resetting (Eq. (501))**:
$\langle S_r^2 \rangle = \frac{2\alpha(\alpha - 1)(Lr)^\alpha \Gamma(-\alpha, Lr) -
2\alpha e^{-Lr} + 2}{(\alpha r)^2 (Lr)^{2\alpha} \Gamma(-\alpha, Lr)^2}$. -/
theorem poissonRestartSecondMoment_paretoMeasure {L α r : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hr : 0 < r) :
    poissonRestartSecondMoment (paretoMeasure L α) r =
      (2 * α * (α - 1) * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r) -
          2 * α * Real.exp (-(L * r)) + 2) /
        ((α * r) ^ 2 * (L * r) ^ (2 * α) * Real.upperIncompleteGamma (-α) (L * r) ^ 2) := by
  have hLr_pos : 0 < L * r := mul_pos hL hr
  have hpow_2a : (L * r) ^ (2 * α) = ((L * r) ^ α) ^ 2 := by
    calc (L * r) ^ (2 * α) = (L * r) ^ (α * (2 : ℕ)) := by norm_num; ring_nf
      _ = ((L * r) ^ α) ^ 2 := by rw [Real.rpow_mul hLr_pos.le]; norm_cast
  have hgam_ne : Real.upperIncompleteGamma (-α) (L * r) ≠ 0 :=
    (Real.upperIncompleteGamma_pos_of_pos_right hLr_pos).ne'
  have hpow_ne : (L * r) ^ α ≠ 0 := (Real.rpow_pos_of_pos hLr_pos α).ne'
  rw [poissonRestartSecondMoment_def, r_mul_deriv_serviceLaplace_paretoMeasure hL hα hr,
    serviceLaplace_paretoMeasure hL hα hr, hpow_2a]
  field_simp [hα.ne', hr.ne', hpow_ne, hgam_ne]
  ring

/-- The stationarity function $\mathcal{S}(L, \alpha, r) =
\alpha^2 (Lr)^{2\alpha} \Gamma(-\alpha, Lr)^2 -
\alpha (1 + \alpha) (Lr)^\alpha \Gamma(-\alpha, Lr) + \alpha e^{-Lr}$ obtained by substituting
Eq. `\eqref{Laplace Pareto}` into the left-hand side of Eq. `\eqref{r* equation}`
(Eq. `\eqref{Pareto trans r*}`). -/
def paretoPoissonStationaryS (L α r : ℝ) : ℝ :=
  α ^ 2 * (L * r) ^ (2 * α) * Real.upperIncompleteGamma (-α) (L * r) ^ 2 -
    α * (1 + α) * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r) +
    α * Real.exp (-(L * r))

/-- Definitional unfolding of `paretoPoissonStationaryS`. -/
lemma paretoPoissonStationaryS_def (L α r : ℝ) :
    paretoPoissonStationaryS L α r =
      α ^ 2 * (L * r) ^ (2 * α) * Real.upperIncompleteGamma (-α) (L * r) ^ 2 -
        α * (1 + α) * (L * r) ^ α * Real.upperIncompleteGamma (-α) (L * r) +
        α * Real.exp (-(L * r)) := rfl

/-- **Poissonian-resetting stationarity equation for Pareto service times
(Eq. `\eqref{Pareto trans r*}`)**: for $L > 0$, $\alpha > 0$, and $r > 0$,
$\frac{\mathrm{d}\langle S_r \rangle}{\mathrm{d}r} = 0 \iff \mathcal{S}(L, \alpha, r) = 0$. -/
theorem pareto_poisson_stationary_iff {L α r : ℝ} (hL : 0 < L) (hα : 0 < α) (hr : 0 < r) :
    deriv (poissonRestartMean (paretoMeasure L α)) r = 0 ↔
      paretoPoissonStationaryS L α r = 0 := by
  have _ : IsProbabilityMeasure (paretoMeasure L α) := isProbabilityMeasure_paretoMeasure hL hα
  have hsupp : paretoMeasure L α (Set.Iio 0) = 0 := paretoMeasure_Iio_zero hL.le
  have hL_ne : serviceLaplace (paretoMeasure L α) r ≠ 0 :=
    (serviceLaplace_pos hsupp hr.le).ne'
  rw [poissonRestart_stationary_iff hsupp hr hL_ne]
  have hLr_pos : 0 < L * r := mul_pos hL hr
  have hpow_2a : (L * r) ^ (2 * α) = ((L * r) ^ α) ^ 2 := by
    calc (L * r) ^ (2 * α) = (L * r) ^ (α * (2 : ℕ)) := by norm_num; ring_nf
      _ = ((L * r) ^ α) ^ 2 := by rw [Real.rpow_mul hLr_pos.le]; norm_cast
  have hlhs :
      serviceLaplace (paretoMeasure L α) r ^ 2 - serviceLaplace (paretoMeasure L α) r -
          r * deriv (serviceLaplace (paretoMeasure L α)) r =
        paretoPoissonStationaryS L α r := by
    rw [ r_mul_deriv_serviceLaplace_paretoMeasure hL hα hr,
      serviceLaplace_paretoMeasure hL hα hr, paretoPoissonStationaryS_def, hpow_2a]
    ring
  rw [hlhs]

private lemma setIntegral_Ioc_pareto_survival {L α τ : ℝ} (hL : 0 < L) (hα : 0 < α)
    (hα1 : α ≠ 1) (hτ : L < τ) :
    ∫ t in (0 : ℝ)..τ, survivalFun (paretoMeasure L α) t =
      (α * L - τ * (τ / L) ^ (-α)) / (α - 1) := by
  have _ : IsProbabilityMeasure (paretoMeasure L α) := isProbabilityMeasure_paretoMeasure hL hα
  have hτ_pos : 0 < τ := lt_trans hL hτ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := L) (c := τ) ?_ ?_]
  · have h1 : ∫ t in (0 : ℝ)..L, survivalFun (paretoMeasure L α) t = L := by
      have heq : Set.EqOn (survivalFun (paretoMeasure L α)) (fun _ ↦ (1 : ℝ)) (Set.Ioo 0 L) := by
        intro t ht
        rw [survivalFun_paretoMeasure hL hα t,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht.2))]
      have hcongr : ∫ t in (0 : ℝ)..L, survivalFun (paretoMeasure L α) t =
          ∫ _ in (0 : ℝ)..L, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
          compl_mem_ae_iff.mpr (measure_singleton L)] with t _ htL ht_mem
        rw [Set.uIoc_of_le hL.le] at ht_mem
        exact heq ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 htL⟩
      rw [hcongr]
      simp
    have h2 : ∫ t in L..τ, survivalFun (paretoMeasure L α) t =
        (L - τ * (τ / L) ^ (-α)) / (α - 1) := by
      have heq : Set.EqOn (survivalFun (paretoMeasure L α))
          (fun t : ℝ ↦ L ^ α * t ^ (-α)) (Set.uIcc L τ) := by
        intro t ht
        rw [Set.uIcc_of_le hτ.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hL ht.1
        rw [survivalFun_paretoMeasure hL hα t, ite_eq_left_iff.mpr (fun h ↦ absurd ht.1 h),
          Real.div_rpow ht_pos.le hL.le, Real.rpow_neg ht_pos.le, Real.rpow_neg hL.le]
        field_simp [(Real.rpow_pos_of_pos hL α).ne', (Real.rpow_pos_of_pos ht_pos α).ne']
        rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by intro h; apply hα1; linarith,
          Set.notMem_uIcc_of_lt hL hτ_pos⟩)]
      have hexp : -α + 1 = -(α - 1) := by ring
      rw [hexp, Real.rpow_neg hτ_pos.le, Real.rpow_neg hL.le]
      have hLpow : L ^ α = L * L ^ (α - 1) := by
        calc L ^ α = L ^ ((1 : ℝ) + (α - 1)) := by ring_nf
          _ = L ^ (1 : ℝ) * L ^ (α - 1) := Real.rpow_add hL _ _
          _ = L * L ^ (α - 1) := by simp
      have hτpow : (τ ^ α)⁻¹ = τ⁻¹ * (τ ^ (α - 1))⁻¹ := by
        rw [← Real.rpow_neg hτ_pos.le, ← Real.rpow_neg_one, ← Real.rpow_neg hτ_pos.le,
          ← Real.rpow_add hτ_pos]
        congr 1; ring
      rw [Real.div_rpow hτ_pos.le hL.le, Real.rpow_neg hτ_pos.le, Real.rpow_neg hL.le,
        hLpow, hτpow]
      field_simp [sub_ne_zero.mpr hα1, (Real.rpow_pos_of_pos hL (α - 1)).ne',
        (Real.rpow_pos_of_pos hτ_pos (α - 1)).ne', (Real.rpow_pos_of_pos hL α).ne',
        (Real.rpow_pos_of_pos hτ_pos α).ne']
      ring
    rw [h1, h2]
    field_simp [sub_ne_zero.mpr hα1]
    ring
  · exact (antitone_survivalFun (paretoMeasure L α)).intervalIntegrable
  · exact (antitone_survivalFun (paretoMeasure L α)).intervalIntegrable

private lemma setIntegral_Ioc_mul_pareto_survival {L α τ : ℝ} (hL : 0 < L) (hα : 0 < α)
    (hα2 : α ≠ 2) (hτ : L < τ) :
    ∫ t in (0 : ℝ)..τ, t * survivalFun (paretoMeasure L α) t =
      L ^ 2 / 2 + (L ^ 2 - τ ^ 2 * (τ / L) ^ (-α)) / (α - 2) := by
  have _ : IsProbabilityMeasure (paretoMeasure L α) := isProbabilityMeasure_paretoMeasure hL hα
  have hτ_pos : 0 < τ := lt_trans hL hτ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := L) (c := τ) ?_ ?_]
  · have h1 : ∫ t in (0 : ℝ)..L, t * survivalFun (paretoMeasure L α) t = L ^ 2 / 2 := by
      have heq : Set.EqOn (fun t ↦ t * survivalFun (paretoMeasure L α) t)
          (fun t ↦ t) (Set.Ioo 0 L) := by
        intro t ht
        dsimp only
        rw [survivalFun_paretoMeasure hL hα t,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht.2)), mul_one]
      have hcongr : ∫ t in (0 : ℝ)..L, t * survivalFun (paretoMeasure L α) t =
          ∫ t in (0 : ℝ)..L, t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
          compl_mem_ae_iff.mpr (measure_singleton L)] with t _ htL ht_mem
        rw [Set.uIoc_of_le hL.le] at ht_mem
        exact heq ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 htL⟩
      rw [hcongr]
      simp
    have h2 : ∫ t in L..τ, t * survivalFun (paretoMeasure L α) t =
        (L ^ 2 - τ ^ 2 * (τ / L) ^ (-α)) / (α - 2) := by
      have heq : Set.EqOn (fun t ↦ t * survivalFun (paretoMeasure L α) t)
          (fun t : ℝ ↦ L ^ α * t ^ (1 - α)) (Set.uIcc L τ) := by
        intro t ht
        rw [Set.uIcc_of_le hτ.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hL ht.1
        dsimp only
        rw [survivalFun_paretoMeasure hL hα t, ite_eq_left_iff.mpr (fun h ↦ absurd ht.1 h),
          Real.div_rpow ht_pos.le hL.le, Real.rpow_neg ht_pos.le, Real.rpow_neg hL.le]
        have ht1 : t * (t ^ α)⁻¹ = t ^ (1 - α) := by
          calc t * (t ^ α)⁻¹ = t ^ (1 : ℝ) * t ^ (-α) := by
                rw [Real.rpow_one, Real.rpow_neg ht_pos.le]
            _ = t ^ (1 + -α) := (Real.rpow_add ht_pos _ _).symm
            _ = t ^ (1 - α) := by rw [sub_eq_add_neg]
        calc t * ((t ^ α)⁻¹ / (L ^ α)⁻¹) = L ^ α * (t * (t ^ α)⁻¹) := by field_simp
          _ = L ^ α * t ^ (1 - α) := by rw [ht1]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by intro h; apply hα2; linarith,
          Set.notMem_uIcc_of_lt hL hτ_pos⟩)]
      have hexp : 1 - α + 1 = -(α - 2) := by ring
      rw [hexp, Real.rpow_neg hτ_pos.le, Real.rpow_neg hL.le,
        Real.div_rpow hτ_pos.le hL.le, Real.rpow_neg hτ_pos.le, Real.rpow_neg hL.le]
      have hLpow : L ^ α = L ^ 2 * L ^ (α - 2) := by
        calc L ^ α = L ^ ((2 : ℝ) + (α - 2)) := by ring_nf
          _ = L ^ (2 : ℝ) * L ^ (α - 2) := Real.rpow_add hL _ _
          _ = L ^ 2 * L ^ (α - 2) := by norm_cast
      have hτpow : (τ ^ α)⁻¹ = τ ^ (-2 : ℝ) * (τ ^ (α - 2))⁻¹ := by
        rw [← Real.rpow_neg hτ_pos.le, ← Real.rpow_neg hτ_pos.le, ← Real.rpow_add hτ_pos]
        congr 1; ring
      rw [hLpow, hτpow, Real.rpow_neg hτ_pos.le]
      have hτ2 : (τ ^ (2 : ℝ))⁻¹ = (τ ^ 2)⁻¹ := by norm_cast
      rw [hτ2]
      field_simp [sub_ne_zero.mpr hα2, (Real.rpow_pos_of_pos hL (α - 2)).ne',
        (Real.rpow_pos_of_pos hτ_pos (α - 2)).ne', (Real.rpow_pos_of_pos hL α).ne',
        (Real.rpow_pos_of_pos hτ_pos α).ne']
      ring
    rw [h1, h2]
  · have hmul : IntervalIntegrable (fun t ↦ survivalFun (paretoMeasure L α) t * t) volume 0 L :=
      ((antitone_survivalFun (paretoMeasure L α)).intervalIntegrable).mul_continuousOn
        continuousOn_id
    exact ⟨hmul.1.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioc,
      hmul.2.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioc⟩
  · have hmul : IntervalIntegrable (fun t ↦ survivalFun (paretoMeasure L α) t * t) volume L τ :=
      ((antitone_survivalFun (paretoMeasure L α)).intervalIntegrable).mul_continuousOn
        continuousOn_id
    exact ⟨hmul.1.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioc,
      hmul.2.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioc⟩

/-- **Mean Pareto service time under sharp resetting (Eq. `\eqref{mean Pareto sharp restart}`)**:
for $\tau > L$ and $\alpha \neq 1$,
$\langle S_\tau \rangle = \frac{L\alpha}{\alpha - 1} +
\frac{L\alpha - \tau}{(\alpha - 1)[(\tau / L)^\alpha - 1]}$. -/
theorem sharpRestartMean_paretoMeasure {L α τ : ℝ} (hL : 0 < L) (hα : 0 < α)
    (hα1 : α ≠ 1) (hτ : L < τ) :
    sharpRestartMean (paretoMeasure L α) τ =
      L * α / (α - 1) + (L * α - τ) / ((α - 1) * ((τ / L) ^ α - 1)) := by
  have hτ_pos : 0 < τ := lt_trans hL hτ
  rw [sharpRestartMean_def, setIntegral_Ioc_pareto_survival hL hα hα1 hτ,
    survivalFun_paretoMeasure hL hα τ, ite_eq_left_iff.mpr (fun h ↦ absurd hτ.le h),
    Real.rpow_neg (div_nonneg hτ_pos.le hL.le)]
  have hpow_gt : 1 < (τ / L) ^ α := Real.one_lt_rpow ((one_lt_div hL).mpr hτ) hα
  have hpow_ne : (τ / L) ^ α ≠ 0 := (by linarith : 0 < (τ / L) ^ α).ne'
  have hsub_ne : (τ / L) ^ α - 1 ≠ 0 := (sub_pos.mpr hpow_gt).ne'
  field_simp [sub_ne_zero.mpr hα1, hpow_ne, hsub_ne]
  ring

/-- **Second moment of Pareto service time under sharp resetting
(Eq. `\eqref{second moment Pareto sharp restart}`)**: for $\tau > L$ and $\alpha \neq 1, 2$,
$\langle S_\tau^2 \rangle = \frac{2\tau^2 L^\alpha (L^\alpha - (\alpha - 1)\tau^\alpha)}
{(\alpha - 2)(\alpha - 1)(\tau^\alpha - L^\alpha)^2} +
\frac{2\alpha \tau^{\alpha + 1} L^{\alpha + 1}}{(\alpha - 1)(\tau^\alpha - L^\alpha)^2} +
\frac{\alpha L^2 \tau^\alpha}{(\alpha - 2)(\tau^\alpha - L^\alpha)}$. -/
theorem sharpRestartSecondMoment_paretoMeasure {L α τ : ℝ} (hL : 0 < L) (hα : 0 < α)
    (hα1 : α ≠ 1) (hα2 : α ≠ 2) (hτ : L < τ) :
    sharpRestartSecondMoment (paretoMeasure L α) τ =
      2 * τ ^ 2 * L ^ α * (L ^ α - (α - 1) * τ ^ α) /
          ((α - 2) * (α - 1) * (τ ^ α - L ^ α) ^ 2) +
        2 * α * τ ^ (α + 1) * L ^ (α + 1) / ((α - 1) * (τ ^ α - L ^ α) ^ 2) +
        α * L ^ 2 * τ ^ α / ((α - 2) * (τ ^ α - L ^ α)) := by
  have hτ_pos : 0 < τ := lt_trans hL hτ
  rw [sharpRestartSecondMoment_def, setIntegral_Ioc_pareto_survival hL hα hα1 hτ,
    setIntegral_Ioc_mul_pareto_survival hL hα hα2 hτ, survivalFun_paretoMeasure hL hα τ,
    ite_eq_left_iff.mpr (fun h ↦ absurd hτ.le h), Real.div_rpow hτ_pos.le hL.le,
    Real.rpow_neg hτ_pos.le, Real.rpow_neg hL.le]
  have hL_pow : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  have hτ_pow : 0 < τ ^ α := Real.rpow_pos_of_pos hτ_pos α
  have hlt_pow : L ^ α < τ ^ α := Real.rpow_lt_rpow hL.le hτ hα
  have hdiff_ne : τ ^ α - L ^ α ≠ 0 := (sub_pos.mpr hlt_pow).ne'
  have hτ_succ : τ ^ (α + 1) = τ ^ α * τ := by
    rw [Real.rpow_add hτ_pos, Real.rpow_one]
  have hL_succ : L ^ (α + 1) = L ^ α * L := by
    rw [Real.rpow_add hL, Real.rpow_one]
  rw [hτ_succ, hL_succ]
  field_simp [sub_ne_zero.mpr hα1, sub_ne_zero.mpr hα2, hL_pow.ne', hτ_pow.ne', hdiff_ne]
  ring

/-- The fixed-point function $\mathcal{G}(L, \alpha, \tau) =
(\tau / L)^\alpha (-\alpha \tau + \alpha^2 L + \tau)$ governing optimal sharp resetting for
Pareto service times (Eqs. `\eqref{transc-2}`–(528)). -/
def paretoSharpStationaryG (L α τ : ℝ) : ℝ :=
  (τ / L) ^ α * (-α * τ + α ^ 2 * L + τ)

/-- Definitional unfolding of `paretoSharpStationaryG`. -/
lemma paretoSharpStationaryG_def (L α τ : ℝ) :
    paretoSharpStationaryG L α τ = (τ / L) ^ α * (-α * τ + α ^ 2 * L + τ) := rfl

/-- **Sharp-resetting stationarity fixed-point equation for Pareto service times
(Eqs. `\eqref{transc-2}`–(528))**: for $\tau > L$ and $\alpha \neq 1$,
$\frac{\mathrm{d}\langle S_\tau \rangle}{\mathrm{d}\tau} = 0 \iff
\mathcal{G}(L, \alpha, \tau) = \tau$. -/
theorem pareto_sharp_stationary_iff {L α τ : ℝ} (hL : 0 < L) (hα : 0 < α)
    (hα1 : α ≠ 1) (hτ : L < τ) :
    deriv (sharpRestartMean (paretoMeasure L α)) τ = 0 ↔
      paretoSharpStationaryG L α τ = τ := by
  have hτ_pos : 0 < τ := lt_trans hL hτ
  have _ : IsProbabilityMeasure (paretoMeasure L α) := isProbabilityMeasure_paretoMeasure hL hα
  have hq_congr : survivalFun (paretoMeasure L α) =ᶠ[𝓝 τ] fun t ↦ (t / L) ^ (-α) := by
    filter_upwards [Ioi_mem_nhds hτ] with t ht
    rw [survivalFun_paretoMeasure hL hα t,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Set.mem_Ioi.mp ht).le h)]
  have hd_pow : HasDerivAt (fun t : ℝ ↦ (t / L) ^ (-α))
      ((-α) * (τ / L) ^ (-α - 1) * (1 / L)) τ := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t / L) (1 / L) τ := by
      simpa using (hasDerivAt_id τ).div_const L
    have hbase := hd1.rpow_const (p := -α) (Or.inl (div_pos hτ_pos hL).ne')
    convert hbase using 1; ring
  have hdq : HasDerivAt (survivalFun (paretoMeasure L α))
      ((-α) * (τ / L) ^ (-α - 1) * (1 / L)) τ := hd_pow.congr_of_eventuallyEq hq_congr
  have hq_lt : survivalFun (paretoMeasure L α) τ < 1 := by
    rw [survivalFun_paretoMeasure hL hα τ, ite_eq_left_iff.mpr (fun h ↦ absurd hτ.le h)]
    exact Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div hL).mpr hτ) (neg_lt_zero.mpr hα)
  rw [sharpRestart_stationary_iff hq_lt hdq,
    setIntegral_Ioc_pareto_survival hL hα hα1 hτ, survivalFun_paretoMeasure hL hα τ,
    ite_eq_left_iff.mpr (fun h ↦ absurd hτ.le h), paretoSharpStationaryG_def]
  have hratio_pos : 0 < τ / L := div_pos hτ_pos hL
  have hpow_a : 0 < (τ / L) ^ α := Real.rpow_pos_of_pos hratio_pos α
  have hpow_neg : (τ / L) ^ (-α) = ((τ / L) ^ α)⁻¹ := Real.rpow_neg hratio_pos.le α
  have hpow_neg1 : (τ / L) ^ (-α - 1) = ((τ / L) ^ α)⁻¹ * (L / τ) := by
    rw [sub_eq_add_neg, Real.rpow_add hratio_pos, Real.rpow_neg hratio_pos.le,
      Real.rpow_neg_one, inv_div]
  rw [hpow_neg, hpow_neg1]
  have hid : (τ * ((α - 1) * ((τ / L) ^ α) ^ 2)) *
      (((τ / L) ^ α)⁻¹ - (((τ / L) ^ α)⁻¹) ^ 2 +
        -α * (((τ / L) ^ α)⁻¹ * (L / τ)) * (1 / L) *
          ((α * L - τ * ((τ / L) ^ α)⁻¹) / (α - 1))) =
      τ - (τ / L) ^ α * (-α * τ + α ^ 2 * L + τ) := by
    field_simp [sub_ne_zero.mpr hα1, hpow_a.ne', hL.ne', hτ_pos.ne']
    ring
  have hcoeff_ne : τ * ((α - 1) * ((τ / L) ^ α) ^ 2) ≠ 0 :=
    mul_ne_zero hτ_pos.ne' (mul_ne_zero (sub_ne_zero.mpr hα1) (pow_ne_zero 2 hpow_a.ne'))
  constructor
  · intro h
    rw [h, mul_zero] at hid
    linarith [hid.symm]
  · intro h
    have hsub : τ - (τ / L) ^ α * (-α * τ + α ^ 2 * L + τ) = 0 := sub_eq_zero.mpr h.symm
    rw [hsub] at hid
    exact (mul_eq_zero.mp hid).resolve_left hcoeff_ne

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

/-- **Intended-domain Pareto witness**: for a heavy-tailed Pareto service-time law
`paretoMeasure (1 / 2) (9 / 4)` ($\alpha = 9/4 > 2$, $L = 1/2 > 0$), the probability measure has
positive finite mean $\langle S \rangle = 9/10$, squared coefficient of variation
$CV^2 = 16/9 > 1$, and slow Poissonian resetting strictly reduces the mean service time below
$9/10$ on an open interval $(0, r_0)$. -/
theorem pareto_resetting_witness :
    let μS := paretoMeasure (1 / 2) (9 / 4)
    IsProbabilityMeasure μS ∧
      ∫ s, s ∂μS = 9 / 10 ∧
      coeffVarSq μS = 16 / 9 ∧
      ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, poissonRestartMean μS r < 9 / 10 := by
  intro μS
  have hL : (0 : ℝ) < 1 / 2 := by norm_num
  have hα : (2 : ℝ) < 9 / 4 := by norm_num
  have hα0 : (0 : ℝ) < 9 / 4 := by norm_num
  have hα1 : (1 : ℝ) < 9 / 4 := by norm_num
  have hprob : IsProbabilityMeasure μS := isProbabilityMeasure_paretoMeasure hL hα0
  have hmean : ∫ s, s ∂μS = 9 / 10 := by
    dsimp only [μS]; rw [integral_id_paretoMeasure hL hα1]; norm_num
  have hcv : coeffVarSq μS = 16 / 9 := by
    dsimp only [μS]; rw [coeffVarSq_paretoMeasure hL hα]; norm_num
  have h2 : MemLp id 2 μS := by
    dsimp only [μS]; rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa using (integrable_rpow_paretoMeasure_iff (q := 2) hL hα0).mpr hα
  have hex := exists_poissonRestartMean_lt_of_one_lt_coeffVarSq
    (paretoMeasure_Iio_zero hL.le) h2 (by linarith) (by linarith)
  refine ⟨hprob, hmean, hcv, ?_⟩
  rcases hex with ⟨r₀, hr₀, hlt⟩
  exact ⟨r₀, hr₀, fun r hr ↦ by linarith [hlt r hr]⟩

/-- **Intended-domain sharp-resetting global-optimality witness**: for the high-variability
two-point service-time law $\mu_S = \frac{9}{10} \delta_1 + \frac{1}{10} \delta_{10}$
($\langle S \rangle = 19/10$, $CV^2 = 729/361 > 1$), $\tau^* = 1$ globally minimizes
$\langle S_\tau \rangle$ over all $\tau > 0$ with $q_S(\tau) < 1$
($\langle S_{\tau^*} \rangle = 10/9 < 19/10$), satisfies `sharpRestart_coeffVarSq_le_one_of_isMinOn`
($CV_{\tau^*}^2 \le 1$), dominates every Poissonian resetting rate $r > 0$ via
`sharpRestartMean_le_poissonRestartMean`, and strictly reduces the stationary $M/G/1$ mean queue
length at arrival rate $\lambda = 1/3$. -/
theorem twoPoint_sharp_resetting_witness :
    let μS : Measure ℝ := (9 / 10 : ℝ≥0∞) • Measure.dirac 1 + (1 / 10 : ℝ≥0∞) • Measure.dirac 10
    IsProbabilityMeasure μS ∧
      μS (Set.Iio 0) = 0 ∧
      ∫ s, s ∂μS = 19 / 10 ∧
      1 < coeffVarSq μS ∧
      sharpRestartMean μS 1 = 10 / 9 ∧
      (∀ τ > 0, survivalFun μS τ < 1 → sharpRestartMean μS 1 ≤ sharpRestartMean μS τ) ∧
      sharpRestartCoeffVarSq μS 1 ≤ 1 ∧
      (∀ r > 0, sharpRestartMean μS 1 ≤ poissonRestartMean μS r) ∧
      sharpRestartMeanQueueLength (1 / 3) μS 1 < mg1MeanQueueLength (1 / 3) μS := by
  intro μS
  have huniv : μS Set.univ = 1 := by
    simp only [μS, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, show (9 : ℝ≥0∞) + 1 = 10 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  have hprob : IsProbabilityMeasure μS := ⟨huniv⟩
  have hsupp : μS (Set.Iio 0) = 0 := by
    simp [μS, Measure.dirac_apply' _ measurableSet_Iio]
  have h_eval_meas : ∀ s : Set ℝ, MeasurableSet s →
      μS.real s = (9 / 10 : ℝ) * (s.indicator 1 1) + (1 / 10 : ℝ) * (s.indicator 1 10) := by
    intro s hs
    have h9 : ((9 / 10 : ℝ≥0∞)).toReal = (9 / 10 : ℝ) := by norm_num
    have h1 : ((1 / 10 : ℝ≥0∞)).toReal = (1 / 10 : ℝ) := by norm_num
    rw [measureReal_def, show μS s = (9 / 10 : ℝ≥0∞) * Measure.dirac 1 s +
        (1 / 10 : ℝ≥0∞) * Measure.dirac 10 s by simp [μS],
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, h9, h1,
      Measure.dirac_apply' 1 hs, Measure.dirac_apply' 10 hs]
    by_cases h1s : (1 : ℝ) ∈ s <;> by_cases h10s : (10 : ℝ) ∈ s <;> simp [h1s, h10s]
  have hsurv : ∀ t : ℝ, survivalFun μS t =
      if t < 1 then 1 else if t < 10 then 1 / 10 else 0 := by
    intro t
    rw [survivalFun_eq_measureReal_Ioi, h_eval_meas (Set.Ioi t) measurableSet_Ioi]
    split_ifs with ht1 ht10
    · have h10 : t < 10 := by linarith
      simp [Set.mem_Ioi, ht1, h10]; norm_num
    · have h1le : ¬ t < 1 := ht1
      simp [Set.mem_Ioi, h1le, ht10]
    · have h1le : ¬ t < 1 := ht1
      have h10le : ¬ t < 10 := ht10
      simp [Set.mem_Ioi, h1le, h10le]
  have hint_d1 : Integrable (fun s : ℝ ↦ s) ((9 / 10 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (a := (1 : ℝ)) (f := fun s : ℝ ↦ s) (by simp)).smul_measure
      (by finiteness)
  have hint_d10 : Integrable (fun s : ℝ ↦ s) ((1 / 10 : ℝ≥0∞) • Measure.dirac 10) :=
    (integrable_dirac (a := (10 : ℝ)) (f := fun s : ℝ ↦ s) (by simp)).smul_measure
      (by finiteness)
  have hint_sq1 : Integrable (fun s : ℝ ↦ s ^ 2) ((9 / 10 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (a := (1 : ℝ)) (f := fun s : ℝ ↦ s ^ 2) (by simp)).smul_measure
      (by finiteness)
  have hint_sq10 : Integrable (fun s : ℝ ↦ s ^ 2) ((1 / 10 : ℝ≥0∞) • Measure.dirac 10) :=
    (integrable_dirac (a := (10 : ℝ)) (f := fun s : ℝ ↦ s ^ 2) (by simp)).smul_measure
      (by finiteness)
  have hint_sq : Integrable (fun s : ℝ ↦ s ^ 2) μS := hint_sq1.add_measure hint_sq10
  have hS2 : MemLp id 2 μS := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint_sq
  have hmean : ∫ s, s ∂μS = 19 / 10 := by
    change ∫ s, s ∂((9 / 10 : ℝ≥0∞) • Measure.dirac 1 + (1 / 10 : ℝ≥0∞) • Measure.dirac 10) =
      19 / 10
    rw [integral_add_measure hint_d1 hint_d10, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [smul_eq_mul]; norm_num
  have hsec : ∫ s, s ^ 2 ∂μS = 109 / 10 := by
    change ∫ s, s ^ 2 ∂((9 / 10 : ℝ≥0∞) • Measure.dirac 1 + (1 / 10 : ℝ≥0∞) • Measure.dirac 10) =
      109 / 10
    rw [integral_add_measure hint_sq1 hint_sq10, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [smul_eq_mul]; norm_num
  have hcv : 1 < coeffVarSq μS := by
    rw [coeffVarSq_def, variance_eq_sub hS2]
    change 1 < ((∫ s, s ^ 2 ∂μS) - (∫ s, s ∂μS) ^ 2) / (∫ s, s ∂μS) ^ 2
    rw [hsec, hmean]; norm_num
  have hint_01 : ∫ t in (0 : ℝ)..1, survivalFun μS t = 1 := by
    have heq : ∫ t in (0 : ℝ)..1, survivalFun μS t = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht_mem
      rw [Set.uIoc_of_le zero_le_one] at ht_mem
      have hlt1 : t < 1 := lt_of_le_of_ne ht_mem.2 ht1
      rw [hsurv t, ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h)]
    rw [heq]; simp
  have hsurv_1 : survivalFun μS 1 = 1 / 10 := by rw [hsurv 1]; norm_num
  have hm1 : sharpRestartMean μS 1 = 10 / 9 := by
    rw [sharpRestartMean_def, hint_01, hsurv_1]; norm_num
  have hmin : ∀ τ > 0, survivalFun μS τ < 1 → sharpRestartMean μS 1 ≤ sharpRestartMean μS τ := by
    intro τ _ hqτ
    have h1le : 1 ≤ τ := by
      by_contra hlt
      rw [hsurv τ, ite_eq_left_iff.mpr (fun h ↦ absurd (not_le.mp hlt) h)] at hqτ
      exact lt_irrefl 1 hqτ
    rw [hm1, sharpRestartMean_def]
    have hsplit : ∫ t in (0 : ℝ)..τ, survivalFun μS t =
        (∫ t in (0 : ℝ)..1, survivalFun μS t) + ∫ t in (1 : ℝ)..τ, survivalFun μS t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (antitone_survivalFun μS).intervalIntegrable
        (antitone_survivalFun μS).intervalIntegrable).symm
    rw [hsplit, hint_01]
    by_cases hτ10 : τ < 10
    · have hsurv_τ : survivalFun μS τ = 1 / 10 := by
        rw [hsurv τ, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h1le)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hτ10 h)]
      have hnonneg : 0 ≤ ∫ t in (1 : ℝ)..τ, survivalFun μS t :=
        intervalIntegral.integral_nonneg h1le fun t _ ↦ survivalFun_nonneg μS t
      rw [hsurv_τ]
      have hnum_le : (1 : ℝ) ≤ 1 + ∫ t in (1 : ℝ)..τ, survivalFun μS t := by linarith
      linarith [div_le_div_of_nonneg_right hnum_le (by norm_num : (0 : ℝ) ≤ 1 - 1 / 10)]
    · have h10le : 10 ≤ τ := not_lt.mp hτ10
      have hsurv_τ : survivalFun μS τ = 0 := by
        rw [hsurv τ, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h1le)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hτ10)]
      have hsplit2 : ∫ t in (1 : ℝ)..τ, survivalFun μS t =
          (∫ t in (1 : ℝ)..10, survivalFun μS t) + ∫ t in (10 : ℝ)..τ, survivalFun μS t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (antitone_survivalFun μS).intervalIntegrable
          (antitone_survivalFun μS).intervalIntegrable).symm
      have hint_1_10 : ∫ t in (1 : ℝ)..10, survivalFun μS t = 9 / 10 := by
        have heq : ∫ t in (1 : ℝ)..10, survivalFun μS t = ∫ _ in (1 : ℝ)..10, (1 / 10 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (10 : ℝ))] with t ht10 ht_mem
          rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 10)] at ht_mem
          have hlt10 : t < 10 := lt_of_le_of_ne ht_mem.2 ht10
          rw [hsurv t, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht_mem.1.le)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt10 h)]
        rw [heq]; norm_num
      have hnonneg2 : 0 ≤ ∫ t in (10 : ℝ)..τ, survivalFun μS t :=
        intervalIntegral.integral_nonneg h10le fun t _ ↦ survivalFun_nonneg μS t
      rw [hsurv_τ, hsplit2, hint_1_10]
      linarith
  have hcv1 : sharpRestartCoeffVarSq μS 1 ≤ 1 :=
    sharpRestart_coeffVarSq_le_one_of_isMinOn zero_lt_one (by rw [hsurv_1]; norm_num)
      (by rw [hint_01]; norm_num) (fun t ht hqt ↦ hmin t ht.1 hqt)
  have hdom : ∀ r > 0, sharpRestartMean μS 1 ≤ poissonRestartMean μS r := fun r hr ↦
    sharpRestartMean_le_poissonRestartMean hsupp zero_lt_one hr
      (serviceLaplace_pos hsupp hr.le) hmin
  have hqueue : sharpRestartMeanQueueLength (1 / 3) μS 1 < mg1MeanQueueLength (1 / 3) μS := by
    have hle_mm1 : sharpRestartMeanQueueLength (1 / 3) μS 1 ≤
        ((1 / 3 : ℝ) * (10 / 9)) / (1 - (1 / 3 : ℝ) * (10 / 9)) := by
      have h := sharpRestartMeanQueueLength_le_mm1 (lam := 1 / 3) (μS := μS) (τStar := 1)
        (by rw [hm1]; norm_num) hcv1
      rwa [hm1] at h
    have hmg1 : mg1MeanQueueLength (1 / 3) μS =
        (1 / 3 : ℝ) * (((1 / 3 : ℝ) * (109 / 10)) / (2 * (1 - (1 / 3 : ℝ) * (19 / 10))) +
          19 / 10) := by
      rw [mg1MeanQueueLength_def, mg1MeanResponseTime_def, mg1MeanWaitFormula_def,
        mg1TrafficIntensity_def, hmean, hsec]
    rw [hmg1]
    linarith [show ((1 / 3 : ℝ) * (10 / 9)) / (1 - (1 / 3 : ℝ) * (10 / 9)) <
      (1 / 3 : ℝ) * (((1 / 3 : ℝ) * (109 / 10)) / (2 * (1 - (1 / 3 : ℝ) * (19 / 10))) + 19 / 10)
      by norm_num]
  exact ⟨hprob, hsupp, hmean, hcv, hm1, hmin, hcv1, hdom, hqueue⟩

end Papers.arxiv_2111_02097
