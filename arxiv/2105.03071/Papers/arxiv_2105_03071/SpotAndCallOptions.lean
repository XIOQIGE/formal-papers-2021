module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2105_03071.SymmetricOUNTSCharFun

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Spot Dynamics, Risk-Neutral Drift, Two-Factor Calibration, and Call/Asian Option Pricing

Formalization of Sections 4.1, 4.2, and 4.3 of Piergiacomo Sabino,
*Normal Tempered Stable Processes and the Pricing of Energy Derivatives* (`arXiv:2105.03071v1`,
<https://arxiv.org/abs/2105.03071>):

1. **One-factor OU-SNTS spot market & call-option strip (Section 4.1)**:
   * Spot price process $S(t) = F(0, t) e^{h(t) + N(t)}$ (`oneFactorSpotPrice`), exponential
     integrability and cumulant generating function $m_N(s, t) = s n_0 e^{-bt} + m_{Z_Y}(s, t)$
     (`cgf_ouSNTSProcess_of_indep`, `cgf_ouSNTSProcess_const_init`), and Hambly et al.
     risk-neutral forward consistency $\mathbb{E}[S(t)] = F(0, t) \iff h(t) = -m_N(1, t)$
     (`expectation_oneFactorSpotPrice_of_indep_eq_forward_iff`,
     `expectation_oneFactorSpotPrice_eq_forward_iff`).
   * Closed-form risk-neutral drift `ouSNTSRiskNeutralDrift` with denominator $2 \alpha b$
     (`ouSNTSRiskNeutralDrift_eq_neg_cgf`, `expectation_oneFactorSpotPrice_zero_init_eq_forward`),
     erratum counterexample for the missing factor of $2$ in `\label{eq:rn:ou:ncts}` line 813
     (`ouSNTSPaperDrift`, `expectation_oneFactorSpotPrice_paper_drift_eq`,
     `expectation_oneFactorSpotPrice_paper_drift_ne_forward`), and $\alpha = 1/2$ OU-NIG closed
     form (`ouSNTSRiskNeutralDrift_half_eq`).
   * Daily call-option strip $C(K, T) = \sum_{m=1}^M (S(t_m) - K)^+$ (`callStripPayoff`),
     integrability and linearity (`integrable_callStripPayoff_oneFactor`,
     `integral_callStripPayoff_eq_sum`), risk-neutral Jensen call lower bound
     (`le_expectation_callOption_oneFactor`), and closed-form characteristic function of
     $\log S(t)$ via $J$ (`log_oneFactorSpotPrice_eq`, `charFun_log_oneFactorSpotPrice`).
2. **Two-factor spot and month-ahead forward model (Section 4.2)**:
   * Canonical product probability measure `twoFactorLaw`, month-ahead forward dynamics
     $F_{\mathrm{MA}}(t) = F_{\mathrm{MA}}(0) e^{h_2(t) + N_2(t)}$ (`monthAheadForwardPrice`) with
     risk-neutral drift `monthAheadRiskNeutralDrift`, and two-factor spot dynamics
     $S(t) = F(0, t) e^{h_1(t) + h_2(t) + N_1(t) + N_2(t)}$ (`twoFactorSpotPrice`).
   * Short/long-factor independence (`indepFun_shortTerm_longTerm_twoFactorLaw`), exact forward
     consistency (`expectation_monthAheadForwardPrice_eq`, `expectation_twoFactorSpotPrice_eq`),
     deseasonalized log-spot and log-month-ahead spread identity
     (`deseasonalizedLogSpread_eq_ouSNTSProcess`), and exact AR(1) calibration recursion
     $s_{k+1} - f_{k+1} = (s_k - f_k) e^{-b \Delta t} + \epsilon_{k+1}$ with innovation law
     `IdentDistrib` to `ouSNTSIntegral b σ₁ α₁ ν₁ Δt` and `IndepFun` from $s_k - f_k$
     (`calibration_spread_ar1_recursion`).
3. **Forward-start arithmetic Asian call option (Section 4.3)**:
   * Asian call payoff $A(K, T) = (\frac{1}{I}\sum_{i=1}^I S(t_i) - K)^+$ (`asianCallPayoff`),
     integrability in the two-factor model (`integrable_asianCallPayoff_twoFactor`), risk-neutral
     Jensen lower bound (`le_expectation_asianCallPayoff_twoFactor`), and call-strip average upper
     bound (`expectation_asianCallPayoff_le_avg_call`,
     `expectation_asianCallPayoff_twoFactor_le_avg_call`).

## Main declarations

* `Papers.arxiv_2105_03071.oneFactorSpotPrice`,
  `Papers.arxiv_2105_03071.cgf_ouSNTSProcess_of_indep`,
  `Papers.arxiv_2105_03071.cgf_ouSNTSProcess_const_init`,
  `Papers.arxiv_2105_03071.expectation_oneFactorSpotPrice_of_indep_eq_forward_iff`,
  `Papers.arxiv_2105_03071.expectation_oneFactorSpotPrice_eq_forward_iff`,
  `Papers.arxiv_2105_03071.ouSNTSRiskNeutralDrift`,
  `Papers.arxiv_2105_03071.ouSNTSRiskNeutralDrift_eq_neg_cgf`,
  `Papers.arxiv_2105_03071.expectation_oneFactorSpotPrice_zero_init_eq_forward`,
  `Papers.arxiv_2105_03071.ouSNTSPaperDrift`,
  `Papers.arxiv_2105_03071.expectation_oneFactorSpotPrice_paper_drift_eq`,
  `Papers.arxiv_2105_03071.expectation_oneFactorSpotPrice_paper_drift_ne_forward`,
  `Papers.arxiv_2105_03071.ouSNTSRiskNeutralDrift_half_eq`,
  `Papers.arxiv_2105_03071.callStripPayoff`,
  `Papers.arxiv_2105_03071.integrable_callStripPayoff_oneFactor`,
  `Papers.arxiv_2105_03071.integral_callStripPayoff_eq_sum`,
  `Papers.arxiv_2105_03071.le_expectation_callOption_oneFactor`,
  `Papers.arxiv_2105_03071.charFun_log_oneFactorSpotPrice`.
* `Papers.arxiv_2105_03071.twoFactorLaw`,
  `Papers.arxiv_2105_03071.monthAheadRiskNeutralDrift`,
  `Papers.arxiv_2105_03071.monthAheadForwardPrice`,
  `Papers.arxiv_2105_03071.twoFactorSpotPrice`,
  `Papers.arxiv_2105_03071.indepFun_shortTerm_longTerm_twoFactorLaw`,
  `Papers.arxiv_2105_03071.expectation_monthAheadForwardPrice_eq`,
  `Papers.arxiv_2105_03071.expectation_twoFactorSpotPrice_eq`,
  `Papers.arxiv_2105_03071.deseasonalizedLogSpot`,
  `Papers.arxiv_2105_03071.deseasonalizedLogMonthAhead`,
  `Papers.arxiv_2105_03071.twoFactorCalibrationResidual`,
  `Papers.arxiv_2105_03071.deseasonalizedLogSpread_eq_ouSNTSProcess`,
  `Papers.arxiv_2105_03071.calibration_spread_ar1_recursion`.
* `Papers.arxiv_2105_03071.asianCallPayoff`,
  `Papers.arxiv_2105_03071.integrable_asianCallPayoff_twoFactor`,
  `Papers.arxiv_2105_03071.le_expectation_asianCallPayoff_twoFactor`,
  `Papers.arxiv_2105_03071.expectation_asianCallPayoff_le_avg_call`,
  `Papers.arxiv_2105_03071.expectation_asianCallPayoff_twoFactor_le_avg_call`.

## Source correspondence

* `Sabino_NCTS.tex` (Sections 4.1–4.3, lines 789–936):
  * `\label{sec:fin:app:call}`, lines 840–846: Section 1 declarations above.
  * `\label{sec:fin:app:two:factors}`,
    `\label{eq:ou:calibration}`: Section 2 declarations above.
  * `\label{sec:fin:app:asian}`, line 927: Section 3 declarations above.

## Formalization Notes

* In `Sabino_NCTS.tex` (`\label{eq:rn:ou:ncts}`, line 813), the deterministic risk-neutral drift
  for $N(0) = 0$ is printed as $\frac{c \beta^\alpha \Gamma(1 - \alpha)}{\alpha b}
  [\tilde{J}(1, \sigma, \alpha, \beta, \beta / \omega) + \log \omega]$, omitting the factor of $2$
  in the denominator from Corollary `\ref{corr:mgf:ou:sncts}` (`\label{eq:mgf:ou:sncts}`, line
  657). With the printed denominator $\alpha b$ (`ouSNTSPaperDrift`), for $F(0, t) > 0$, $b > 0$,
  $0 < \alpha < 1$, $\nu > 0$, $t > 0$, $\sigma \ne 0$, and
  $\frac{1}{2}\sigma^2 < \frac{1-\alpha}{\nu}$,
  $\mathbb{E}[S(t)] = F(0, t) e^{-m_{Z_Y}(1, t)} < F(0, t)$
  (`expectation_oneFactorSpotPrice_paper_drift_ne_forward`). The repaired denominator $2 \alpha b$
  is formalized in `ouSNTSRiskNeutralDrift` and verified in
  `expectation_oneFactorSpotPrice_zero_init_eq_forward`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### 1. One-Factor Spot Model, Risk-Neutral Drift, and Strip of Call Options -/

section OneFactorSpotAndCall

private lemma integrable_sum_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {f : Fin n → Ω → ℝ} (hf : ∀ i : Fin n, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : Fin n, f i ω) P := by
  suffices ∀ s : Finset (Fin n), Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i).add ih

private lemma integral_sum_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {f : Fin n → Ω → ℝ} (hf : ∀ i : Fin n, Integrable (f i) P) :
    (∫ ω, (∑ i : Fin n, f i ω) ∂P) = ∑ i : Fin n, ∫ ω, f i ω ∂P := by
  suffices ∀ s : Finset (Fin n),
      (Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
        (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P) from (this Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ⟨(hf i).add ih.1, by rw [integral_add (hf i) ih.1, ih.2]⟩

private lemma integrable_max_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (K : ℝ) :
    Integrable (fun ω ↦ max (X ω - K) 0) P := by
  have hsub : Integrable (fun ω ↦ X ω - K) P := hX.sub (integrable_const K)
  refine hsub.mono
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable hsub.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  rcases le_total (X ω - K) 0 with hle | hge
  · rw [max_eq_right hle]; exact abs_nonneg _
  · rw [max_eq_left hge]; exact le_abs_self _

private lemma max_expectation_sub_le_expectation_max {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (K : ℝ) :
    max ((∫ ω, X ω ∂P) - K) 0 ≤ ∫ ω, max (X ω - K) 0 ∂P := by
  have hmax_int := integrable_max_sub_const hX K
  refine max_le ?_ (integral_nonneg fun _ ↦ le_max_right _ _)
  have hsub_eq : (∫ ω, X ω ∂P) - K = ∫ ω, (X ω - K) ∂P := by
    rw [integral_sub hX (integrable_const K), integral_const, probReal_univ, one_smul]
  rw [hsub_eq]
  exact integral_mono (hX.sub (integrable_const K)) hmax_int fun _ ↦ le_max_left _ _

/-- **One-factor OU-SNTS spot price process** $S(t) = F(0, t) e^{h(t) + N(t)}$
(`\label{eq:market}`, line 802). -/
def oneFactorSpotPrice (F₀ h : ℝ → ℝ) (b σ α ν : ℝ)
    (N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) (t : ℝ)
    (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) : ℝ :=
  F₀ t * Real.exp (h t + ouSNTSProcess b σ α ν N₀ t ω)

/-- Defining equation for `oneFactorSpotPrice`. -/
theorem oneFactorSpotPrice_def (F₀ h : ℝ → ℝ) (b σ α ν : ℝ)
    (N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) (t : ℝ)
    (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :
    oneFactorSpotPrice F₀ h b σ α ν N₀ t ω =
      F₀ t * Real.exp (h t + ouSNTSProcess b σ α ν N₀ t ω) := by rfl

private lemma indepFun_init_ouSNTSIntegral {b σ α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t)
    {N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ} (hN₀ : Measurable N₀)
    (hind₀ : IndepFun N₀ (fun ω (u : ℝ≥0) ↦ ntsProcess 0 σ α ν u ω) (ntsLaw α ν)) :
    IndepFun (fun ω ↦ N₀ ω * Real.exp (-b * t)) (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) := by
  have hlevy := isLevyProcess_ntsProcess 0 σ hα0 hα1 hν
  have hind := indepFun_ouProcess_ouIncrement b hlevy hN₀ hind₀ le_rfl ht
  rw [show ouProcess b N₀ (ntsProcess 0 σ α ν) 0 = N₀ from
      funext fun ω ↦ ouProcess_zero b N₀ (hlevy.zero_apply ω),
    show ouIncrement b (ntsProcess 0 σ α ν) 0 t = ouSNTSIntegral b σ α ν t from
      funext fun ω ↦ by
        rw [ouSNTSIntegral_def, ouIncrement_zero_left b (hlevy.zero_apply ω) t]] at hind
  exact hind.comp (measurable_id.mul_const _) measurable_id

/-- **Exponential integrability of `ouSNTSProcess`** when the initial condition $N_0$ is
independent of the driving SNTS process and exponentially integrable at $s e^{-bt}$. -/
theorem integrable_exp_mul_ouSNTSProcess_of_indep {b σ α ν t s : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν)
    {N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ} (hN₀ : Measurable N₀)
    (hind₀ : IndepFun N₀ (fun ω (u : ℝ≥0) ↦ ntsProcess 0 σ α ν u ω) (ntsLaw α ν))
    (hN₀_int : Integrable (fun ω ↦ Real.exp ((s * Real.exp (-b * t)) * N₀ ω)) (ntsLaw α ν)) :
    Integrable (fun ω ↦ Real.exp (s * ouSNTSProcess b σ α ν N₀ t ω)) (ntsLaw α ν) := by
  have hind := indepFun_init_ouSNTSIntegral (b := b) hα0 hα1 hν ht hN₀ hind₀
  have hN₀_scaled :
      Integrable (fun ω ↦ Real.exp (s * (N₀ ω * Real.exp (-b * t)))) (ntsLaw α ν) := by
    refine hN₀_int.congr (ae_of_all _ fun ω ↦ congr_arg Real.exp (by ring))
  have hZ := integrable_exp_mul_ouSNTSIntegral hb hα0 hα1 hν ht hs
  have hsum := hind.integrable_exp_mul_add hN₀_scaled hZ
  refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [ouSNTSProcess_def, ouSNTSIntegral_def, ouProcess_def]

/-- **Cumulant generating function of `ouSNTSProcess` for independent initial state $N_0$**
(generalizing line 811): $m_N(s, t) = m_{N_0}(s e^{-bt}) + m_{Z_Y}(s, t)$. -/
theorem cgf_ouSNTSProcess_of_indep {b σ α ν t s : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν)
    {N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ} (hN₀ : Measurable N₀)
    (hind₀ : IndepFun N₀ (fun ω (u : ℝ≥0) ↦ ntsProcess 0 σ α ν u ω) (ntsLaw α ν))
    (hN₀_int : Integrable (fun ω ↦ Real.exp ((s * Real.exp (-b * t)) * N₀ ω)) (ntsLaw α ν)) :
    cgf (ouSNTSProcess b σ α ν N₀ t) (ntsLaw α ν) s =
      cgf N₀ (ntsLaw α ν) (s * Real.exp (-b * t)) +
        cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s := by
  have hind := indepFun_init_ouSNTSIntegral (b := b) hα0 hα1 hν ht hN₀ hind₀
  have hN₀_scaled :
      Integrable (fun ω ↦ Real.exp (s * (N₀ ω * Real.exp (-b * t)))) (ntsLaw α ν) :=
    hN₀_int.congr (ae_of_all _ fun ω ↦ congr_arg Real.exp (by ring))
  have hZ := integrable_exp_mul_ouSNTSIntegral hb hα0 hα1 hν ht hs
  have hdecomp : ouSNTSProcess b σ α ν N₀ t =
      (fun ω ↦ N₀ ω * Real.exp (-b * t)) + ouSNTSIntegral b σ α ν t :=
    funext fun ω ↦ by rw [Pi.add_apply, ouSNTSProcess_def, ouSNTSIntegral_def, ouProcess_def]
  rw [hdecomp, hind.cgf_add hN₀_scaled hZ]
  congr 1
  rw [cgf, cgf, show (fun ω ↦ N₀ ω * Real.exp (-b * t)) = fun ω ↦ Real.exp (-b * t) * N₀ ω from
      funext fun ω ↦ mul_comm _ _,
    mgf_const_mul, mul_comm]

/-- **Exponential integrability of `ouSNTSProcess` for deterministic initial value $n_0$**. -/
theorem integrable_exp_mul_ouSNTSProcess_const_init {b σ α ν t s : ℝ} (n₀ : ℝ) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    Integrable (fun ω ↦ Real.exp (s * ouSNTSProcess b σ α ν (fun _ ↦ n₀) t ω)) (ntsLaw α ν) :=
  integrable_exp_mul_ouSNTSProcess_of_indep hb hα0 hα1 hν ht hs measurable_const
    (indepFun_const_left _ _) (integrable_const _)

/-- **Cumulant generating function of `ouSNTSProcess` for deterministic initial value $n_0$**
(`Sabino_NCTS.tex`, line 811): $m_N(s, t) = s n_0 e^{-bt} + m_{Z_Y}(s, t)$. -/
theorem cgf_ouSNTSProcess_const_init {b σ α ν t s : ℝ} (n₀ : ℝ) (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    cgf (ouSNTSProcess b σ α ν (fun _ ↦ n₀) t) (ntsLaw α ν) s =
      s * n₀ * Real.exp (-b * t) + cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s := by
  rw [cgf_ouSNTSProcess_of_indep hb hα0 hα1 hν ht hs measurable_const
    (indepFun_const_left _ _) (integrable_const _), cgf_const]
  ring

/-- **Hambly et al. risk-neutral spot-forward consistency for independent $N_0$
(`\label{eq:rn:spot}`, lines 806–811)**: for $F(0, t) > 0$ and $\frac{1}{2}\sigma^2 <
\frac{1 - \alpha}{\nu}$, `oneFactorSpotPrice` is integrable and satisfies
$\mathbb{E}[S(t)] = F(0, t) \iff h(t) = -m_N(1, t)$. -/
theorem expectation_oneFactorSpotPrice_of_indep_eq_forward_iff {F₀ h : ℝ → ℝ}
    {b σ α ν t : ℝ} {N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ}
    (hF₀ : 0 < F₀ t) (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hσ : σ ^ 2 / 2 < (1 - α) / ν) (hN₀ : Measurable N₀)
    (hind₀ : IndepFun N₀ (fun ω (u : ℝ≥0) ↦ ntsProcess 0 σ α ν u ω) (ntsLaw α ν))
    (hN₀_int : Integrable (fun ω ↦ Real.exp (Real.exp (-b * t) * N₀ ω)) (ntsLaw α ν)) :
    Integrable (oneFactorSpotPrice F₀ h b σ α ν N₀ t) (ntsLaw α ν) ∧
      ((∫ ω, oneFactorSpotPrice F₀ h b σ α ν N₀ t ω ∂(ntsLaw α ν)) = F₀ t ↔
        h t = -cgf (ouSNTSProcess b σ α ν N₀ t) (ntsLaw α ν) 1) := by
  have hs1 : σ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α) / ν := by linarith
  have hint_N := integrable_exp_mul_ouSNTSProcess_of_indep hb hα0 hα1 hν ht hs1 hN₀ hind₀
    (by rwa [one_mul])
  have hspot_eq : oneFactorSpotPrice F₀ h b σ α ν N₀ t =
      fun ω ↦ (F₀ t * Real.exp (h t)) * Real.exp (1 * ouSNTSProcess b σ α ν N₀ t ω) :=
    funext fun ω ↦ by rw [oneFactorSpotPrice_def, Real.exp_add, one_mul, mul_assoc]
  refine ⟨by rw [hspot_eq]; exact hint_N.const_mul _, ?_⟩
  have hint_eval : (∫ ω, oneFactorSpotPrice F₀ h b σ α ν N₀ t ω ∂(ntsLaw α ν)) =
      F₀ t * Real.exp (h t + cgf (ouSNTSProcess b σ α ν N₀ t) (ntsLaw α ν) 1) := by
    rw [hspot_eq, integral_const_mul, ← mgf, ← exp_cgf hint_N, mul_assoc, ← Real.exp_add]
  rw [hint_eval]
  constructor
  · intro heq
    have hexp1 : Real.exp (h t + cgf (ouSNTSProcess b σ α ν N₀ t) (ntsLaw α ν) 1) =
        Real.exp 0 := by
      rw [Real.exp_zero]
      exact mul_left_cancel₀ hF₀.ne' (by linarith)
    linarith [Real.exp_injective hexp1]
  · intro hh
    rw [hh, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Hambly et al. risk-neutral spot-forward consistency for deterministic $n_0$
(`\label{eq:rn:spot}`, lines 806–811)**. -/
theorem expectation_oneFactorSpotPrice_eq_forward_iff {F₀ h : ℝ → ℝ} {b σ α ν t : ℝ} (n₀ : ℝ)
    (hF₀ : 0 < F₀ t) (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hσ : σ ^ 2 / 2 < (1 - α) / ν) :
    Integrable (oneFactorSpotPrice F₀ h b σ α ν (fun _ ↦ n₀) t) (ntsLaw α ν) ∧
      ((∫ ω, oneFactorSpotPrice F₀ h b σ α ν (fun _ ↦ n₀) t ω ∂(ntsLaw α ν)) = F₀ t ↔
        h t = -cgf (ouSNTSProcess b σ α ν (fun _ ↦ n₀) t) (ntsLaw α ν) 1) :=
  expectation_oneFactorSpotPrice_of_indep_eq_forward_iff hF₀ hb hα0 hα1 hν ht hσ
    measurable_const (indepFun_const_left _ _) (integrable_const _)

/-- **Closed-form risk-neutral deterministic drift for $N(0) = 0$** (repairing the missing factor
of $2$ in `\label{eq:rn:ou:ncts}`, line 813, so the denominator is $2 \alpha b$ matching
Corollary `\ref{corr:mgf:ou:sncts}`):
$h(t) = \frac{c \beta^\alpha \Gamma(1 - \alpha)}{2 \alpha b}
\left[\tilde{J}(1, \sigma, \alpha, \beta, \beta / \omega) + \log \omega\right]$. -/
def ouSNTSRiskNeutralDrift (b σ α ν t : ℝ) : ℝ :=
  let β : ℝ := (1 - α) / ν
  let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
  let ω : ℝ := Real.exp (-2 * b * t)
  (c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
    (ouSNTSIntegralJTilde 1 σ α β (β / ω) + Real.log ω)

/-- Defining equation for `ouSNTSRiskNeutralDrift`. -/
theorem ouSNTSRiskNeutralDrift_def (b σ α ν t : ℝ) :
    ouSNTSRiskNeutralDrift b σ α ν t =
      let β : ℝ := (1 - α) / ν
      let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
      let ω : ℝ := Real.exp (-2 * b * t)
      (c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        (ouSNTSIntegralJTilde 1 σ α β (β / ω) + Real.log ω) := by rfl

/-- `ouSNTSRiskNeutralDrift` equals $-m_{Z_Y}(1, t)$ when $\frac{1}{2}\sigma^2 <
\frac{1 - \alpha}{\nu}$. -/
theorem ouSNTSRiskNeutralDrift_eq_neg_cgf {b σ α ν t : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hσ : σ ^ 2 / 2 < (1 - α) / ν) :
    ouSNTSRiskNeutralDrift b σ α ν t = -cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) 1 := by
  have hs1 : σ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α) / ν := by linarith
  rw [cgf_ouSNTSIntegral_eq_jTilde hb hα0 hα1 hν ht hs1, ouSNTSRiskNeutralDrift_def]
  ring

/-- **Exact forward consistency under `ouSNTSRiskNeutralDrift`** when $N(0) = 0$:
$\mathbb{E}[S(t)] = F(0, t)$ for all $t \ge 0$. -/
theorem expectation_oneFactorSpotPrice_zero_init_eq_forward (F₀ : ℝ → ℝ) {b σ α ν t : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hσ : σ ^ 2 / 2 < (1 - α) / ν) :
    ∫ ω, oneFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ α ν) b σ α ν (fun _ ↦ 0) t ω
        ∂(ntsLaw α ν) =
      F₀ t := by
  have hs1 : σ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α) / ν := by linarith
  have hint_Z := integrable_exp_mul_ouSNTSIntegral hb hα0 hα1 hν ht hs1
  have hspot_eq : oneFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ α ν) b σ α ν (fun _ ↦ 0) t =
      fun ω ↦ (F₀ t * Real.exp (ouSNTSRiskNeutralDrift b σ α ν t)) *
        Real.exp (1 * ouSNTSIntegral b σ α ν t ω) :=
    funext fun ω ↦ by
      rw [oneFactorSpotPrice_def, ouSNTSProcess_def, ouSNTSIntegral_def, ouProcess_def,
        zero_mul, zero_add, Real.exp_add, one_mul, mul_assoc]
  rw [hspot_eq, integral_const_mul, ← mgf, ← exp_cgf hint_Z,
    ouSNTSRiskNeutralDrift_eq_neg_cgf hb hα0 hα1 hν ht hσ, mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one]

/-- **Printed drift formula in `\label{eq:rn:ou:ncts}` (line 813)** with denominator $\alpha b$
(omitting the factor of $2$). -/
def ouSNTSPaperDrift (b σ α ν t : ℝ) : ℝ :=
  let β : ℝ := (1 - α) / ν
  let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
  let ω : ℝ := Real.exp (-2 * b * t)
  (c * β ^ α * Real.Gamma (1 - α) / (α * b)) *
    (ouSNTSIntegralJTilde 1 σ α β (β / ω) + Real.log ω)

/-- Defining equation for `ouSNTSPaperDrift`. -/
theorem ouSNTSPaperDrift_def (b σ α ν t : ℝ) :
    ouSNTSPaperDrift b σ α ν t =
      let β : ℝ := (1 - α) / ν
      let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
      let ω : ℝ := Real.exp (-2 * b * t)
      (c * β ^ α * Real.Gamma (1 - α) / (α * b)) *
        (ouSNTSIntegralJTilde 1 σ α β (β / ω) + Real.log ω) := by rfl

/-- Exact spot expectation under `ouSNTSPaperDrift`:
$\mathbb{E}[S_{\mathrm{paper}}(t)] = F(0, t) \exp(-m_{Z_Y}(1, t))$. -/
theorem expectation_oneFactorSpotPrice_paper_drift_eq (F₀ : ℝ → ℝ) {b σ α ν t : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hσ : σ ^ 2 / 2 < (1 - α) / ν) :
    ∫ ω, oneFactorSpotPrice F₀ (ouSNTSPaperDrift b σ α ν) b σ α ν (fun _ ↦ 0) t ω ∂(ntsLaw α ν) =
      F₀ t * Real.exp (-cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) 1) := by
  have hs1 : σ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α) / ν := by linarith
  have hint_Z := integrable_exp_mul_ouSNTSIntegral hb hα0 hα1 hν ht hs1
  have htwo : ouSNTSPaperDrift b σ α ν t = 2 * ouSNTSRiskNeutralDrift b σ α ν t := by
    rw [ouSNTSPaperDrift_def, ouSNTSRiskNeutralDrift_def]; ring
  have hspot_eq : oneFactorSpotPrice F₀ (ouSNTSPaperDrift b σ α ν) b σ α ν (fun _ ↦ 0) t =
      fun ω ↦ (F₀ t * Real.exp (ouSNTSPaperDrift b σ α ν t)) *
        Real.exp (1 * ouSNTSIntegral b σ α ν t ω) :=
    funext fun ω ↦ by
      rw [oneFactorSpotPrice_def, ouSNTSProcess_def, ouSNTSIntegral_def, ouProcess_def,
        zero_mul, zero_add, Real.exp_add, one_mul, mul_assoc]
  rw [hspot_eq, integral_const_mul, ← mgf, ← exp_cgf hint_Z, htwo,
    ouSNTSRiskNeutralDrift_eq_neg_cgf hb hα0 hα1 hν ht hσ, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Erratum witness for `\label{eq:rn:ou:ncts}` (line 813)**: for $F(0, t) > 0$, $b > 0$,
$0 < \alpha < 1$, $\nu > 0$, $t > 0$, $\sigma \ne 0$, and $\frac{1}{2}\sigma^2 <
\frac{1 - \alpha}{\nu}$, the printed drift `ouSNTSPaperDrift` yields
$\mathbb{E}[S_{\mathrm{paper}}(t)] < F(0, t)$, hence
$\mathbb{E}[S_{\mathrm{paper}}(t)] \ne F(0, t)$. -/
theorem expectation_oneFactorSpotPrice_paper_drift_ne_forward {F₀ : ℝ → ℝ} {b σ α ν t : ℝ}
    (hF₀ : 0 < F₀ t) (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 < t)
    (hσ0 : σ ≠ 0) (hσ : σ ^ 2 / 2 < (1 - α) / ν) :
    (∫ ω, oneFactorSpotPrice F₀ (ouSNTSPaperDrift b σ α ν) b σ α ν (fun _ ↦ 0) t ω
        ∂(ntsLaw α ν)) < F₀ t ∧
      (∫ ω, oneFactorSpotPrice F₀ (ouSNTSPaperDrift b σ α ν) b σ α ν (fun _ ↦ 0) t ω
        ∂(ntsLaw α ν)) ≠ F₀ t := by
  have hs1 : σ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α) / ν := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0
  have hcgf_pos : 0 < cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) 1 := by
    rw [cgf_ouSNTSIntegral hb hα0 hα1 hν ht.le hs1]
    have hcont : ContinuousOn
        (fun r : ℝ ↦ ((1 - α) / (α * ν)) *
          (1 - (1 - ν * (σ ^ 2 * (1 : ℝ) ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α))
        (Icc 0 t) := by
      refine continuousOn_const.mul (continuousOn_const.sub ?_)
      refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hα0.le
      exact continuousOn_const.sub ((continuousOn_const.mul (continuousOn_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))).div_const
        (1 - α))
    have hpt_pos : ∀ r ∈ Icc (0 : ℝ) t,
        0 < ((1 - α) / (α * ν)) *
          (1 - (1 - ν * (σ ^ 2 * (1 : ℝ) ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α) := by
      intro r hr
      let u : ℝ := ν * (σ ^ 2 * (1 : ℝ) ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)
      have hu_pos : 0 < u := by dsimp [u]; positivity
      have hexp_le : Real.exp (-(2 * b) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
      have hu_lt1 : u < 1 := by
        dsimp [u]
        rw [div_lt_one h1α]
        have hle : σ ^ 2 * (1 : ℝ) ^ 2 / 2 * Real.exp (-(2 * b) * r) ≤ σ ^ 2 / 2 := by
          simpa using mul_le_of_le_one_right (by positivity : 0 ≤ σ ^ 2 / 2) hexp_le
        exact (mul_le_mul_of_nonneg_left hle hν.le).trans_lt ((lt_div_iff₀' hν).mp hσ)
      have hrpow_lt1 : (1 - u) ^ α < 1 := by
        simpa using Real.rpow_lt_rpow (by linarith : 0 ≤ 1 - u) (by linarith : 1 - u < 1) hα0
      exact mul_pos (by positivity) (sub_pos.mpr hrpow_lt1)
    exact intervalIntegral.integral_pos ht hcont
      (fun r hr ↦ (hpt_pos r (Ioc_subset_Icc_self hr)).le)
      ⟨0, left_mem_Icc.mpr ht.le, hpt_pos 0 (left_mem_Icc.mpr ht.le)⟩
  rw [expectation_oneFactorSpotPrice_paper_drift_eq F₀ hb hα0 hα1 hν ht.le hσ]
  have hlt : F₀ t * Real.exp (-cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) 1) < F₀ t :=
    mul_lt_of_lt_one_right hF₀ (Real.exp_lt_one_iff.mpr (by linarith))
  exact ⟨hlt, hlt.ne⟩

/-- **Elementary logarithmic closed form of `ouSNTSRiskNeutralDrift` at $\alpha = 1/2$**
(OU-NIG specialization, combining `\label{eq:rn:ou:ncts}` with `\label{eq:rn:integrals_p_0.5}`,
lines 825–838). -/
theorem ouSNTSRiskNeutralDrift_half_eq {b σ ν t : ℝ} (hb : 0 < b) (hσ0 : 0 < σ) (hν : 0 < ν)
    (ht : 0 ≤ t) (hσ : σ ^ 2 / 2 < 1 / (2 * ν)) :
    let β : ℝ := 1 / (2 * ν)
    let ω : ℝ := Real.exp (-2 * b * t)
    ouSNTSRiskNeutralDrift b σ (1 / 2) ν t =
      (1 / (2 * ν * b)) *
        (2 * (Real.log (Real.sqrt (2 * (β / ω) / σ ^ 2) +
                Real.sqrt (2 * (β / ω) / σ ^ 2 - 1)) -
              Real.sqrt ((2 * (β / ω) - σ ^ 2) / (2 * (β / ω)))) -
          2 * (Real.log (Real.sqrt (2 * β / σ ^ 2) + Real.sqrt (2 * β / σ ^ 2 - 1)) -
              Real.sqrt ((2 * β - σ ^ 2) / (2 * β))) +
          Real.log ω) := by
  intro β ω
  have hβ_eq : (1 - (1 / 2 : ℝ)) / ν = β := by dsimp [β]; ring
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hω_pos : 0 < ω := Real.exp_pos _
  have hω_le1 : ω ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hβ_le : β ≤ β / ω := (le_div_iff₀ hω_pos).mpr (by nlinarith)
  have hΓ : Real.Gamma (1 - (1 / 2 : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [ouSNTSRiskNeutralDrift_def]
  dsimp only
  rw [hβ_eq, ouSNTSIntegralJTilde_one_half_eq hσ0 hσ hβ_le]
  have hc_simp : ((1 / Real.Gamma (1 - (1 / 2 : ℝ))) * β ^ (1 - (1 / 2 : ℝ))) *
      β ^ (1 / 2 : ℝ) * Real.Gamma (1 - (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ) * b) =
      1 / (2 * ν * b) := by
    have hpow : β ^ (1 - (1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ) = β := by
      rw [← Real.rpow_add hβ_pos]; simp
    have h1 : ((1 / Real.Gamma (1 - (1 / 2 : ℝ))) * β ^ (1 - (1 / 2 : ℝ))) *
        β ^ (1 / 2 : ℝ) * Real.Gamma (1 - (1 / 2 : ℝ)) =
        β ^ (1 - (1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ) := by field_simp [hΓ]
    rw [h1, hpow]; dsimp [β]; field_simp [hν.ne', hb.ne']
  rw [hc_simp]

/-- **Payoff of a strip of $M$ European call options** with strike $K$ on settlement dates
`grid : Fin M → ℝ` (`Sabino_NCTS.tex`, lines 840–843):
$C(K, T) = \sum_{m=1}^M (S(t_m) - K)^+$. -/
def callStripPayoff (K : ℝ) {M : ℕ} (grid : Fin M → ℝ) {Ω : Type*} (S : ℝ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ∑ m : Fin M, max (S (grid m) ω - K) 0

/-- Defining equation for `callStripPayoff`. -/
theorem callStripPayoff_def (K : ℝ) {M : ℕ} (grid : Fin M → ℝ) {Ω : Type*} (S : ℝ → Ω → ℝ)
    (ω : Ω) :
    callStripPayoff K grid S ω = ∑ m : Fin M, max (S (grid m) ω - K) 0 := by rfl

/-- Integrability of `callStripPayoff` in the one-factor OU-SNTS spot market. -/
theorem integrable_callStripPayoff_oneFactor (K : ℝ) {M : ℕ} (grid : Fin M → ℝ)
    (F₀ h : ℝ → ℝ) {b σ α ν : ℝ} (n₀ : ℝ) (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hσ : σ ^ 2 / 2 < (1 - α) / ν) (hgrid : ∀ m : Fin M, 0 ≤ grid m) :
    Integrable (callStripPayoff K grid (oneFactorSpotPrice F₀ h b σ α ν (fun _ ↦ n₀)))
      (ntsLaw α ν) := by
  have hs1 : σ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α) / ν := by linarith
  refine integrable_sum_univ fun m ↦ ?_
  have hint_N := integrable_exp_mul_ouSNTSProcess_const_init n₀ hb hα0 hα1 hν (hgrid m) hs1
  have hspot : Integrable (oneFactorSpotPrice F₀ h b σ α ν (fun _ ↦ n₀) (grid m)) (ntsLaw α ν) :=
    (hint_N.const_mul (F₀ (grid m) * Real.exp (h (grid m)))).congr (ae_of_all _ fun ω ↦ by
      dsimp only
      rw [oneFactorSpotPrice_def, Real.exp_add, one_mul, mul_assoc])
  exact integrable_max_sub_const hspot K

/-- **Linearity of the call-strip price** (`Sabino_NCTS.tex`, line 842):
$\mathbb{E}[C(K, T)] = \sum_{m=1}^M \mathbb{E}[(S(t_m) - K)^+]$. -/
theorem integral_callStripPayoff_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (K : ℝ) {M : ℕ} (grid : Fin M → ℝ) {S : ℝ → Ω → ℝ}
    (hS : ∀ m : Fin M, Integrable (S (grid m)) P) :
    (∫ ω, callStripPayoff K grid S ω ∂P) =
      ∑ m : Fin M, ∫ ω, max (S (grid m) ω - K) 0 ∂P := by
  simp_rw [callStripPayoff_def]
  exact integral_sum_univ fun m ↦ integrable_max_sub_const (hS m) K

/-- **Risk-neutral Jensen lower bound for a one-factor call option**: under
`ouSNTSRiskNeutralDrift` with $N(0) = 0$, $\max(F(0, t) - K, 0) \le \mathbb{E}[(S(t) - K)^+]$. -/
theorem le_expectation_callOption_oneFactor (F₀ : ℝ → ℝ) (K : ℝ) {b σ α ν t : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hσ : σ ^ 2 / 2 < (1 - α) / ν) :
    max (F₀ t - K) 0 ≤
      ∫ ω, max (oneFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ α ν) b σ α ν (fun _ ↦ 0) t ω -
        K) 0 ∂(ntsLaw α ν) := by
  have hs1 : σ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α) / ν := by linarith
  have hint_N := integrable_exp_mul_ouSNTSProcess_const_init (s := 1) 0 hb hα0 hα1 hν ht hs1
  have hspot : Integrable
      (oneFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ α ν) b σ α ν (fun _ ↦ 0) t)
      (ntsLaw α ν) :=
    (hint_N.const_mul (F₀ t * Real.exp (ouSNTSRiskNeutralDrift b σ α ν t))).congr
      (ae_of_all _ fun ω ↦ by
        dsimp only; rw [oneFactorSpotPrice_def, Real.exp_add, one_mul, mul_assoc])
  have hexp := expectation_oneFactorSpotPrice_zero_init_eq_forward F₀ hb hα0 hα1 hν ht hσ
  simpa [hexp] using max_expectation_sub_le_expectation_max hspot K

/-- **Log-spot decomposition** (`Sabino_NCTS.tex`, line 846): for $F(0, t) > 0$,
$\log S(t) = \log F(0, t) + h(t) + N(t)$. -/
theorem log_oneFactorSpotPrice_eq {F₀ : ℝ → ℝ} (h : ℝ → ℝ) (b σ α ν : ℝ)
    (N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) {t : ℝ} (hF₀ : 0 < F₀ t)
    (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :
    Real.log (oneFactorSpotPrice F₀ h b σ α ν N₀ t ω) =
      Real.log (F₀ t) + h t + ouSNTSProcess b σ α ν N₀ t ω := by
  rw [oneFactorSpotPrice_def, Real.log_mul hF₀.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

/-- **Closed-form characteristic function of $\log S(t)$ via $J$** (`Sabino_NCTS.tex`, line 846,
applying Proposition `\ref{prop:chf:ou:sncts}` for Carr–Madan Fourier call pricing): for
$F(0, t) > 0$, $b > 0$, $0 < \alpha < 1$, $\nu > 0$, $t \ge 0$, and deterministic $n_0$,
$\mathbb{E}[e^{i u \log S(t)}] = \exp(i u (\log F(0, t) + h(t) + n_0 e^{-bt}))
\exp\left(-\frac{c \beta^\alpha \Gamma(1 - \alpha)}{2 \alpha b}
[J(u, \sigma, \alpha, \beta, \beta / \omega) + \log \omega]\right)$. -/
theorem charFun_log_oneFactorSpotPrice {F₀ : ℝ → ℝ} (h : ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (σ : ℝ) {α ν t : ℝ} (n₀ : ℝ) (hF₀ : 0 < F₀ t) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (ht : 0 ≤ t) (u : ℝ) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    ∫ ω₀, Complex.exp (Complex.I * (u : ℂ) *
        (Real.log (oneFactorSpotPrice F₀ h b σ α ν (fun _ ↦ n₀) t ω₀) : ℂ)) ∂(ntsLaw α ν) =
      Complex.exp (Complex.I * (u : ℂ) *
          ((Real.log (F₀ t) + h t + n₀ * Real.exp (-b * t) : ℝ) : ℂ)) *
        ((Real.exp (-(c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
          (ouSNTSIntegralJ u σ α β (β / ω) + Real.log ω)) : ℝ) : ℂ) := by
  intro ω β c
  have hfactor : (fun ω₀ ↦ Complex.exp (Complex.I * (u : ℂ) *
      (Real.log (oneFactorSpotPrice F₀ h b σ α ν (fun _ ↦ n₀) t ω₀) : ℂ))) =
      fun ω₀ ↦ Complex.exp (Complex.I * (u : ℂ) *
          ((Real.log (F₀ t) + h t + n₀ * Real.exp (-b * t) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (u : ℂ) * (ouSNTSIntegral b σ α ν t ω₀ : ℂ)) := by
    ext ω₀
    rw [log_oneFactorSpotPrice_eq h b σ α ν (fun _ ↦ n₀) hF₀ ω₀,
      ouSNTSProcess_def, ouSNTSIntegral_def, ouProcess_def, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfactor, integral_const_mul, charFun_ouSNTSIntegral_eq_integralJ hb σ hα0 hα1 hν ht u]

end OneFactorSpotAndCall

/-! ### 2. Two-Factor Spot and Month-Ahead Forward Model -/

section TwoFactorModel

/-- **Canonical product probability measure** for the two-factor energy market model, combining
an independent short-term SNTS factor
`ntsLaw α₁ ν₁` and long-term NTS factor `ntsLaw α₂ ν₂`. -/
def twoFactorLaw (α₁ ν₁ α₂ ν₂ : ℝ) :
    Measure (((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) :=
  (ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)

/-- Defining equation for `twoFactorLaw`. -/
theorem twoFactorLaw_def (α₁ ν₁ α₂ ν₂ : ℝ) :
    twoFactorLaw α₁ ν₁ α₂ ν₂ = (ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂) := by rfl

/-- `twoFactorLaw α₁ ν₁ α₂ ν₂` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureTwoFactorLaw (α₁ ν₁ α₂ ν₂ : ℝ) :
    IsProbabilityMeasure (twoFactorLaw α₁ ν₁ α₂ ν₂) := by
  rw [twoFactorLaw_def]; infer_instance

/-- **Risk-neutral deterministic drift for the long-term NTS factor $N_2(t)$**
(`\label{eq:front:month}`, lines 878–882):
$h_2(t) = -t \frac{1 - \alpha_2}{\alpha_2 \nu_2}
\left(1 - \left(1 - \frac{\nu_2(\theta_2 + \sigma_2^2 / 2)}{1 - \alpha_2}\right)^{\alpha_2}\right)$.
-/
def monthAheadRiskNeutralDrift (θ₂ σ₂ α₂ ν₂ t : ℝ) : ℝ :=
  -t * ((1 - α₂) / (α₂ * ν₂)) *
    (1 - (1 - ν₂ * (θ₂ + σ₂ ^ 2 / 2) / (1 - α₂)) ^ α₂)

/-- Defining equation for `monthAheadRiskNeutralDrift`. -/
theorem monthAheadRiskNeutralDrift_def (θ₂ σ₂ α₂ ν₂ t : ℝ) :
    monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂ t =
      -t * ((1 - α₂) / (α₂ * ν₂)) *
        (1 - (1 - ν₂ * (θ₂ + σ₂ ^ 2 / 2) / (1 - α₂)) ^ α₂) := by rfl

/-- `monthAheadRiskNeutralDrift` equals $-\mathrm{cgf}(N_2(t))(1)$ when
$\theta_2 + \frac{1}{2}\sigma_2^2 < \frac{1 - \alpha_2}{\nu_2}$. -/
theorem monthAheadRiskNeutralDrift_eq_neg_cgf {θ₂ σ₂ α₂ ν₂ t : ℝ} (hα₂0 : 0 < α₂)
    (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t)
    (hdom : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂) :
    monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂ t =
      -cgf (ntsProcess θ₂ σ₂ α₂ ν₂ t) (ntsLaw α₂ ν₂) 1 := by
  have hs1 : θ₂ * 1 + σ₂ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α₂) / ν₂ := by linarith
  rw [cgf_ntsProcess hα₂0 hα₂1 hν₂ ht hs1, monthAheadRiskNeutralDrift_def, mul_one, one_pow,
    mul_one]
  ring

/-- **Month-ahead forward price process**
$F_{\mathrm{MA}}(t) = F_{\mathrm{MA}}(0) e^{h_2(t) + N_2(t)}$
(`\label{eq:front:month}`, line 880). -/
def monthAheadForwardPrice (F_MA0 : ℝ) (h₂ : ℝ → ℝ) (θ₂ σ₂ α₂ ν₂ t : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) : ℝ :=
  F_MA0 * Real.exp (h₂ t + ntsProcess θ₂ σ₂ α₂ ν₂ t ω.2)

/-- Defining equation for `monthAheadForwardPrice`. -/
theorem monthAheadForwardPrice_def (F_MA0 : ℝ) (h₂ : ℝ → ℝ) (θ₂ σ₂ α₂ ν₂ t : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) :
    monthAheadForwardPrice F_MA0 h₂ θ₂ σ₂ α₂ ν₂ t ω =
      F_MA0 * Real.exp (h₂ t + ntsProcess θ₂ σ₂ α₂ ν₂ t ω.2) := by rfl

/-- **Two-factor spot price process**
$S(t) = F(0, t) e^{h_1(t) + h_2(t) + N_1(t) + N_2(t)}$
(`\label{eq:market:two:factors}`, line 876). -/
def twoFactorSpotPrice (F₀ h₁ h₂ : ℝ → ℝ) (b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ)
    (N₁₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) (t : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) : ℝ :=
  F₀ t * Real.exp (h₁ t + h₂ t + ouSNTSProcess b σ₁ α₁ ν₁ N₁₀ t ω.1 +
    ntsProcess θ₂ σ₂ α₂ ν₂ t ω.2)

/-- Defining equation for `twoFactorSpotPrice`. -/
theorem twoFactorSpotPrice_def (F₀ h₁ h₂ : ℝ → ℝ) (b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ)
    (N₁₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) (t : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) :
    twoFactorSpotPrice F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ t ω =
      F₀ t * Real.exp (h₁ t + h₂ t + ouSNTSProcess b σ₁ α₁ ν₁ N₁₀ t ω.1 +
        ntsProcess θ₂ σ₂ α₂ ν₂ t ω.2) := by rfl

/-- **Independence of the short-term OU-SNTS factor $N_1(t)$ and long-term NTS factor $N_2(t)$**
under `twoFactorLaw` (`Sabino_NCTS.tex`, line 878). -/
theorem indepFun_shortTerm_longTerm_twoFactorLaw (b σ₁ : ℝ) {α₁ ν₁ : ℝ} (θ₂ σ₂ : ℝ) {α₂ ν₂ t : ℝ}
    {N₁₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ}
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t) (hN₁₀ : Measurable N₁₀) :
    IndepFun (fun ω ↦ ouSNTSProcess b σ₁ α₁ ν₁ N₁₀ t ω.1)
      (fun ω ↦ ntsProcess θ₂ σ₂ α₂ ν₂ t ω.2) (twoFactorLaw α₁ ν₁ α₂ ν₂) := by
  rw [twoFactorLaw_def, ouSNTSProcess_def]
  exact indepFun_prod (measurable_ouProcess b hN₁₀ (isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁) ht)
    ((isLevyProcess_ntsProcess θ₂ σ₂ hα₂0 hα₂1 hν₂).measurable_eval ht)

/-- **Martingale / risk-neutral expectation of the month-ahead forward price**
(`\label{eq:front:month}`, line 880): under `monthAheadRiskNeutralDrift`,
$\mathbb{E}[F_{\mathrm{MA}}(t)] = F_{\mathrm{MA}}(0)$. -/
theorem expectation_monthAheadForwardPrice_eq (F_MA0 α₁ ν₁ : ℝ) {θ₂ σ₂ α₂ ν₂ t : ℝ}
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂) (ht : 0 ≤ t)
    (hdom : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂) :
    ∫ ω, monthAheadForwardPrice F_MA0 (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂)
        θ₂ σ₂ α₂ ν₂ t ω ∂(twoFactorLaw α₁ ν₁ α₂ ν₂) =
      F_MA0 := by
  have hs1 : θ₂ * 1 + σ₂ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α₂) / ν₂ := by linarith
  have hint₂ := integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ ht hs1
  have hcongr : ∀ ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)),
      monthAheadForwardPrice F_MA0 (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂) θ₂ σ₂ α₂ ν₂ t ω =
        (fun _ ↦ (1 : ℝ)) ω.1 *
          ((F_MA0 * Real.exp (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂ t)) *
            Real.exp (1 * ntsProcess θ₂ σ₂ α₂ ν₂ t ω.2)) := fun ω ↦ by
    rw [monthAheadForwardPrice_def, Real.exp_add, one_mul, one_mul, mul_assoc]
  simp_rw [hcongr]
  rw [twoFactorLaw_def,
    integral_prod_mul (fun _ ↦ (1 : ℝ))
      (fun ω₂ ↦ (F_MA0 * Real.exp (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂ t)) *
        Real.exp (1 * ntsProcess θ₂ σ₂ α₂ ν₂ t ω₂)),
    integral_const, probReal_univ, one_smul, one_mul, integral_const_mul, ← mgf,
    ← exp_cgf hint₂, monthAheadRiskNeutralDrift_eq_neg_cgf hα₂0 hα₂1 hν₂ ht hdom,
    mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Integrability of `twoFactorSpotPrice` under `twoFactorLaw` for deterministic $n_{1,0}$. -/
theorem integrable_twoFactorSpotPrice (F₀ h₁ h₂ : ℝ → ℝ) {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ t : ℝ}
    (n₁₀ : ℝ) (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hσ₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hdom₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂) (ht : 0 ≤ t) :
    Integrable (twoFactorSpotPrice F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ (fun _ ↦ n₁₀) t)
      (twoFactorLaw α₁ ν₁ α₂ ν₂) := by
  have hs₁ : σ₁ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α₁) / ν₁ := by linarith
  have hs₂ : θ₂ * 1 + σ₂ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α₂) / ν₂ := by linarith
  have hint₁ : Integrable (fun ω₁ ↦ F₀ t * Real.exp (h₁ t +
      ouSNTSProcess b σ₁ α₁ ν₁ (fun _ ↦ n₁₀) t ω₁)) (ntsLaw α₁ ν₁) :=
    ((integrable_exp_mul_ouSNTSProcess_const_init (s := 1) n₁₀ hb hα₁0 hα₁1 hν₁ ht hs₁).const_mul
      (F₀ t * Real.exp (h₁ t))).congr
      (ae_of_all _ fun ω₁ ↦ by dsimp only; rw [Real.exp_add, one_mul, mul_assoc])
  have hint₂ : Integrable (fun ω₂ ↦ Real.exp (h₂ t + ntsProcess θ₂ σ₂ α₂ ν₂ t ω₂))
      (ntsLaw α₂ ν₂) :=
    ((integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ ht hs₂).const_mul (Real.exp (h₂ t))).congr
      (ae_of_all _ fun ω₂ ↦ by dsimp only; rw [Real.exp_add, one_mul])
  have hind : IndepFun
      (fun ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
          ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ↦
        F₀ t * Real.exp (h₁ t + ouSNTSProcess b σ₁ α₁ ν₁ (fun _ ↦ n₁₀) t ω.1))
      (fun ω ↦ Real.exp (h₂ t + ntsProcess θ₂ σ₂ α₂ ν₂ t ω.2))
      (twoFactorLaw α₁ ν₁ α₂ ν₂) := by
    rw [twoFactorLaw_def, ouSNTSProcess_def]
    exact indepFun_prod
      (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.add
        (measurable_ouProcess b measurable_const
          (isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁) ht))))
      (Real.continuous_exp.measurable.comp (measurable_const.add
        ((isLevyProcess_ntsProcess θ₂ σ₂ hα₂0 hα₂1 hν₂).measurable_eval ht)))
  have hmul := hind.integrable_mul
    (by rw [twoFactorLaw_def]; exact hint₁.comp_fst (ntsLaw α₂ ν₂))
    (by rw [twoFactorLaw_def]; exact hint₂.comp_snd (ntsLaw α₁ ν₁))
  refine hmul.congr (ae_of_all _ fun ω ↦ ?_)
  rw [Pi.mul_apply, twoFactorSpotPrice_def, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Risk-neutral spot-forward consistency in the two-factor model**
(`\label{eq:market:two:factors}`, line 876): when $N_{1,0} = 0$,
$h_1 = \mathrm{ouSNTSRiskNeutralDrift}$, and $h_2 = \mathrm{monthAheadRiskNeutralDrift}$,
$\mathbb{E}[S(t)] = F(0, t)$ for all $t \ge 0$. -/
theorem expectation_twoFactorSpotPrice_eq (F₀ : ℝ → ℝ) {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ t : ℝ}
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hσ₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hdom₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂) (ht : 0 ≤ t) :
    ∫ ω, twoFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ₁ α₁ ν₁)
        (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂) b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ (fun _ ↦ 0) t ω
        ∂(twoFactorLaw α₁ ν₁ α₂ ν₂) =
      F₀ t := by
  have hs₂ : θ₂ * 1 + σ₂ ^ 2 * (1 : ℝ) ^ 2 / 2 < (1 - α₂) / ν₂ := by linarith
  have hint₂ := integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ ht hs₂
  have hcongr : ∀ ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)),
      twoFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ₁ α₁ ν₁)
          (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂) b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ (fun _ ↦ 0) t ω =
        oneFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ₁ α₁ ν₁) b σ₁ α₁ ν₁ (fun _ ↦ 0) t ω.1 *
          (Real.exp (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂ t) *
            Real.exp (1 * ntsProcess θ₂ σ₂ α₂ ν₂ t ω.2)) := fun ω ↦ by
    rw [twoFactorSpotPrice_def, oneFactorSpotPrice_def, one_mul, ← Real.exp_add, mul_assoc,
      ← Real.exp_add]
    congr 2; ring
  simp_rw [hcongr]
  rw [twoFactorLaw_def,
    integral_prod_mul
      (oneFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ₁ α₁ ν₁) b σ₁ α₁ ν₁ (fun _ ↦ 0) t)
      (fun ω₂ ↦ Real.exp (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂ t) *
        Real.exp (1 * ntsProcess θ₂ σ₂ α₂ ν₂ t ω₂)),
    expectation_oneFactorSpotPrice_zero_init_eq_forward F₀ hb hα₁0 hα₁1 hν₁ ht hσ₁,
    integral_const_mul, ← mgf, ← exp_cgf hint₂,
    monthAheadRiskNeutralDrift_eq_neg_cgf hα₂0 hα₂1 hν₂ ht hdom₂,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Deseasonalized log-spot process** $s_t = \log(S(t) / F(0, t)) - h_1(t)$
(`Sabino_NCTS.tex`, lines 887–890). -/
def deseasonalizedLogSpot (F₀ h₁ h₂ : ℝ → ℝ) (b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ)
    (N₁₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) (t : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) : ℝ :=
  Real.log (twoFactorSpotPrice F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ t ω / F₀ t) - h₁ t

/-- Defining equation for `deseasonalizedLogSpot`. -/
theorem deseasonalizedLogSpot_def (F₀ h₁ h₂ : ℝ → ℝ) (b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ)
    (N₁₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) (t : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) :
    deseasonalizedLogSpot F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ t ω =
      Real.log (twoFactorSpotPrice F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ t ω / F₀ t) - h₁ t := by
  rfl

/-- **Log-month-ahead forward process** $f_t = \log(F_{\mathrm{MA}}(t) / F_{\mathrm{MA}}(0))$
(`Sabino_NCTS.tex`, lines 888–890). -/
def deseasonalizedLogMonthAhead (F_MA0 : ℝ) (h₂ : ℝ → ℝ) (θ₂ σ₂ α₂ ν₂ t : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) : ℝ :=
  Real.log (monthAheadForwardPrice F_MA0 h₂ θ₂ σ₂ α₂ ν₂ t ω / F_MA0)

/-- Defining equation for `deseasonalizedLogMonthAhead`. -/
theorem deseasonalizedLogMonthAhead_def (F_MA0 : ℝ) (h₂ : ℝ → ℝ) (θ₂ σ₂ α₂ ν₂ t : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) :
    deseasonalizedLogMonthAhead F_MA0 h₂ θ₂ σ₂ α₂ ν₂ t ω =
      Real.log (monthAheadForwardPrice F_MA0 h₂ θ₂ σ₂ α₂ ν₂ t ω / F_MA0) := by rfl

/-- **Calibration AR(1) innovation** $\epsilon_{k+1} =
\mathrm{ouIncrement}\,b\,Y_1\,t_k\,(t_k + \Delta t)\,\omega_1$ (`\label{eq:ou:calibration}`,
lines 890–893). -/
def twoFactorCalibrationResidual (b σ₁ α₁ ν₁ t Δt : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) : ℝ :=
  ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) t (t + Δt) ω.1

/-- Defining equation for `twoFactorCalibrationResidual`. -/
theorem twoFactorCalibrationResidual_def (b σ₁ α₁ ν₁ t Δt : ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) :
    twoFactorCalibrationResidual b σ₁ α₁ ν₁ t Δt ω =
      ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) t (t + Δt) ω.1 := by rfl

/-- Exact isolation of the short-term OU-SNTS factor from the deseasonalized log-spot /
log-month-ahead spread: $s_t - f_t = N_1(t)$ whenever $F(0, t) > 0$ and $F_{\mathrm{MA}}(0) > 0$. -/
theorem deseasonalizedLogSpread_eq_ouSNTSProcess {F₀ : ℝ → ℝ} (h₁ h₂ : ℝ → ℝ)
    (b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ)
    (N₁₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) {F_MA0 t : ℝ}
    (hF₀ : 0 < F₀ t) (hF_MA0 : 0 < F_MA0)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
      ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) :
    deseasonalizedLogSpot F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ t ω -
        deseasonalizedLogMonthAhead F_MA0 h₂ θ₂ σ₂ α₂ ν₂ t ω =
      ouSNTSProcess b σ₁ α₁ ν₁ N₁₀ t ω.1 := by
  rw [deseasonalizedLogSpot_def, deseasonalizedLogMonthAhead_def, twoFactorSpotPrice_def,
    monthAheadForwardPrice_def, mul_div_cancel_left₀ _ hF₀.ne',
    mul_div_cancel_left₀ _ hF_MA0.ne', Real.log_exp, Real.log_exp]
  ring

private lemma map_comp_fst_prod {Ω₁ Ω₂ β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace β] (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    {f : Ω₁ → β} (hf : Measurable f) :
    (μ.prod ν).map (fun ω ↦ f ω.1) = μ.map f := by
  have hcomp : (fun ω : Ω₁ × Ω₂ ↦ f ω.1) = f ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private lemma indepFun_comp_fst_prod {Ω₁ Ω₂ β₁ β₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ : Measure Ω₁} (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    {X : Ω₁ → β₁} {Y : Ω₁ → β₂} (hXY : IndepFun X Y μ) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ X ω.1) (fun ω : Ω₁ × Ω₂ ↦ Y ω.1) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hXY ⊢
  intro s t hs ht
  have hpreX : (fun ω : Ω₁ × Ω₂ ↦ X ω.1) ⁻¹' s = (X ⁻¹' s) ×ˢ Set.univ := by ext ⟨_, _⟩; simp
  have hpreY : (fun ω : Ω₁ × Ω₂ ↦ Y ω.1) ⁻¹' t = (Y ⁻¹' t) ×ˢ Set.univ := by ext ⟨_, _⟩; simp
  have hinter : ((fun ω : Ω₁ × Ω₂ ↦ X ω.1) ⁻¹' s) ∩ ((fun ω : Ω₁ × Ω₂ ↦ Y ω.1) ⁻¹' t) =
      (X ⁻¹' s ∩ Y ⁻¹' t) ×ˢ Set.univ := by ext ⟨_, _⟩; simp
  rw [hinter, hpreX, hpreY, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, mul_one, mul_one, hXY s t hs ht]

/-- **Exact AR(1) calibration recursion for the deseasonalized log-spread
(`\label{eq:ou:calibration}`, lines 889–893)**: for $t \ge 0$, $\Delta t \ge 0$, $F(0, t) > 0$,
$F(0, t + \Delta t) > 0$, $F_{\mathrm{MA}}(0) > 0$, and $N_{1,0}$ independent of $Y_1$:
1. $s_{t + \Delta t} - f_{t + \Delta t} = (s_t - f_t) e^{-b \Delta t} + \epsilon_{t, \Delta t}$,
2. $\epsilon_{t, \Delta t}$ has the exact law (`IdentDistrib`) of `ouSNTSIntegral b σ₁ α₁ ν₁ Δt`,
3. $\epsilon_{t, \Delta t}$ is independent (`IndepFun`) of $s_t - f_t$ under `twoFactorLaw`. -/
theorem calibration_spread_ar1_recursion {F₀ : ℝ → ℝ} (h₁ h₂ : ℝ → ℝ)
    (b σ₁ : ℝ) {α₁ ν₁ : ℝ} (θ₂ σ₂ α₂ ν₂ : ℝ)
    {N₁₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ} {F_MA0 t Δt : ℝ}
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁) (ht : 0 ≤ t) (hΔt : 0 ≤ Δt)
    (hF₀_t : 0 < F₀ t) (hF₀_next : 0 < F₀ (t + Δt)) (hF_MA0 : 0 < F_MA0)
    (hN₁₀ : Measurable N₁₀)
    (hind₀ : IndepFun N₁₀ (fun ω₁ (u : ℝ≥0) ↦ ntsProcess 0 σ₁ α₁ ν₁ u ω₁) (ntsLaw α₁ ν₁)) :
    (∀ ω, deseasonalizedLogSpot F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ (t + Δt) ω -
          deseasonalizedLogMonthAhead F_MA0 h₂ θ₂ σ₂ α₂ ν₂ (t + Δt) ω =
        (deseasonalizedLogSpot F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ t ω -
            deseasonalizedLogMonthAhead F_MA0 h₂ θ₂ σ₂ α₂ ν₂ t ω) * Real.exp (-b * Δt) +
          twoFactorCalibrationResidual b σ₁ α₁ ν₁ t Δt ω) ∧
      IdentDistrib (twoFactorCalibrationResidual b σ₁ α₁ ν₁ t Δt)
        (ouSNTSIntegral b σ₁ α₁ ν₁ Δt) (twoFactorLaw α₁ ν₁ α₂ ν₂) (ntsLaw α₁ ν₁) ∧
      IndepFun
        (fun ω ↦ deseasonalizedLogSpot F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ t ω -
          deseasonalizedLogMonthAhead F_MA0 h₂ θ₂ σ₂ α₂ ν₂ t ω)
        (twoFactorCalibrationResidual b σ₁ α₁ ν₁ t Δt)
        (twoFactorLaw α₁ ν₁ α₂ ν₂) := by
  have hlevy := isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁
  have hst : t ≤ t + Δt := by linarith
  have hsub : (t + Δt) - t = Δt := by ring
  refine ⟨fun ω ↦ ?_, ?_, ?_⟩
  · rw [deseasonalizedLogSpread_eq_ouSNTSProcess h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ hF₀_next
        hF_MA0 ω,
      deseasonalizedLogSpread_eq_ouSNTSProcess h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ hF₀_t hF_MA0 ω,
      twoFactorCalibrationResidual_def, ouSNTSProcess_def,
      ouProcess_eq_exp_mul_add_ouIncrement b N₁₀ (hlevy.isCadlag ω.1) ht hst, hsub]
    ring
  · have hm_inc : Measurable (ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) t (t + Δt)) :=
      measurable_ouIncrement b hlevy ht hst
    have hm_int : Measurable (ouSNTSIntegral b σ₁ α₁ ν₁ Δt) := by
      rw [ouSNTSIntegral_def]; exact measurable_ouIntegralProcess b hlevy hΔt
    refine ⟨(hm_inc.comp measurable_fst).aemeasurable, hm_int.aemeasurable, ?_⟩
    have hid := (identDistrib_ouIncrement b hlevy ht hst).map_eq
    rw [hsub] at hid
    rw [twoFactorLaw_def, show twoFactorCalibrationResidual b σ₁ α₁ ν₁ t Δt =
        fun ω ↦ ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) t (t + Δt) ω.1 from rfl,
      map_comp_fst_prod (ntsLaw α₁ ν₁) (ntsLaw α₂ ν₂) hm_inc, hid, ouSNTSIntegral_def]
  · have hspread_eq : (fun ω ↦ deseasonalizedLogSpot F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ t ω -
        deseasonalizedLogMonthAhead F_MA0 h₂ θ₂ σ₂ α₂ ν₂ t ω) =
        fun ω ↦ ouProcess b N₁₀ (ntsProcess 0 σ₁ α₁ ν₁) t ω.1 :=
      funext fun ω ↦ by
        rw [deseasonalizedLogSpread_eq_ouSNTSProcess h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ N₁₀ hF₀_t
          hF_MA0 ω, ouSNTSProcess_def]
    rw [hspread_eq, twoFactorLaw_def]
    exact indepFun_comp_fst_prod (ntsLaw α₂ ν₂)
      (indepFun_ouProcess_ouIncrement b hlevy hN₁₀ hind₀ ht hst)

end TwoFactorModel

/-! ### 3. Forward-Start Arithmetic Asian Call Option -/

section AsianCallOption

/-- **European-style arithmetic Asian call option payoff** on settlement dates `grid : Fin I → ℝ`
(`Sabino_NCTS.tex`, line 927):
$A(K, T) = \left(\frac{1}{I}\sum_{i=1}^I S(t_i) - K\right)^+$. -/
def asianCallPayoff (K : ℝ) {I : ℕ} (grid : Fin I → ℝ) {Ω : Type*} (S : ℝ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  max (((∑ i : Fin I, S (grid i) ω) / (I : ℝ)) - K) 0

/-- Defining equation for `asianCallPayoff`. -/
theorem asianCallPayoff_def (K : ℝ) {I : ℕ} (grid : Fin I → ℝ) {Ω : Type*} (S : ℝ → Ω → ℝ)
    (ω : Ω) :
    asianCallPayoff K grid S ω = max (((∑ i : Fin I, S (grid i) ω) / (I : ℝ)) - K) 0 := by rfl

/-- Integrability of `asianCallPayoff` whenever each underlying price $S(t_i)$ is integrable. -/
theorem integrable_asianCallPayoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (K : ℝ) {I : ℕ} (grid : Fin I → ℝ) {S : ℝ → Ω → ℝ}
    (hS : ∀ i : Fin I, Integrable (S (grid i)) P) :
    Integrable (asianCallPayoff K grid S) P :=
  integrable_max_sub_const ((integrable_sum_univ hS).div_const (I : ℝ)) K

/-- Integrability of `asianCallPayoff` in the two-factor spot market (`twoFactorLaw`). -/
theorem integrable_asianCallPayoff_twoFactor (K : ℝ) {I : ℕ} (grid : Fin I → ℝ)
    (F₀ h₁ h₂ : ℝ → ℝ) {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ} (n₁₀ : ℝ)
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hσ₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hdom₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂) (hgrid : ∀ i : Fin I, 0 ≤ grid i) :
    Integrable
      (asianCallPayoff K grid
        (twoFactorSpotPrice F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ (fun _ ↦ n₁₀)))
      (twoFactorLaw α₁ ν₁ α₂ ν₂) :=
  integrable_asianCallPayoff K grid fun i ↦
    integrable_twoFactorSpotPrice F₀ h₁ h₂ n₁₀ hb hα₁0 hα₁1 hν₁ hσ₁ hα₂0 hα₂1 hν₂ hdom₂ (hgrid i)

/-- **Risk-neutral Jensen lower bound for the forward-start arithmetic Asian call option** in the
two-factor model:
$\max\left(\frac{1}{I}\sum_{i=1}^I F(0, t_i) - K, 0\right) \le \mathbb{E}[A(K, T)]$. -/
theorem le_expectation_asianCallPayoff_twoFactor (F₀ : ℝ → ℝ) (K : ℝ) {I : ℕ}
    (grid : Fin I → ℝ) {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ}
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hσ₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hdom₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂) (hgrid : ∀ i : Fin I, 0 ≤ grid i) :
    max (((∑ i : Fin I, F₀ (grid i)) / (I : ℝ)) - K) 0 ≤
      ∫ ω, asianCallPayoff K grid
        (twoFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ₁ α₁ ν₁)
          (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂) b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ (fun _ ↦ 0)) ω
        ∂(twoFactorLaw α₁ ν₁ α₂ ν₂) := by
  let S := twoFactorSpotPrice F₀ (ouSNTSRiskNeutralDrift b σ₁ α₁ ν₁)
    (monthAheadRiskNeutralDrift θ₂ σ₂ α₂ ν₂) b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ (fun _ ↦ 0)
  have hS_int : ∀ i : Fin I, Integrable (S (grid i)) (twoFactorLaw α₁ ν₁ α₂ ν₂) := fun i ↦
    integrable_twoFactorSpotPrice F₀ _ _ 0 hb hα₁0 hα₁1 hν₁ hσ₁ hα₂0 hα₂1 hν₂ hdom₂ (hgrid i)
  have havg_int : Integrable (fun ω ↦ (∑ i : Fin I, S (grid i) ω) / (I : ℝ))
      (twoFactorLaw α₁ ν₁ α₂ ν₂) :=
    (integrable_sum_univ hS_int).div_const (I : ℝ)
  have havg_exp : (∫ ω, (∑ i : Fin I, S (grid i) ω) / (I : ℝ) ∂(twoFactorLaw α₁ ν₁ α₂ ν₂)) =
      (∑ i : Fin I, F₀ (grid i)) / (I : ℝ) := by
    rw [integral_div, integral_sum_univ hS_int]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      expectation_twoFactorSpotPrice_eq F₀ hb hα₁0 hα₁1 hν₁ hσ₁ hα₂0 hα₂1 hν₂ hdom₂ (hgrid i)
  have hjensen := max_expectation_sub_le_expectation_max havg_int K
  rwa [havg_exp] at hjensen

/-- **Call-strip average upper bound for an arithmetic Asian call option**: for $I > 0$,
$\mathbb{E}[A(K, T)] \le \frac{1}{I}\sum_{i=1}^I \mathbb{E}[(S(t_i) - K)^+]$. -/
theorem expectation_asianCallPayoff_le_avg_call {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (K : ℝ) {I : ℕ} (hI : 0 < I) (grid : Fin I → ℝ) {S : ℝ → Ω → ℝ}
    (hS : ∀ i : Fin I, Integrable (S (grid i)) P) :
    (∫ ω, asianCallPayoff K grid S ω ∂P) ≤
      (∑ i : Fin I, ∫ ω, max (S (grid i) ω - K) 0 ∂P) / (I : ℝ) := by
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hpt : ∀ ω : Ω, asianCallPayoff K grid S ω ≤
      (∑ i : Fin I, max (S (grid i) ω - K) 0) / (I : ℝ) := fun ω ↦ by
    rw [asianCallPayoff_def]
    refine max_le ?_ (div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hI_pos.le)
    have hdiff : ((∑ i : Fin I, S (grid i) ω) / (I : ℝ)) - K =
        (∑ i : Fin I, (S (grid i) ω - K)) / (I : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ K hI_pos.ne']
    rw [hdiff]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ le_max_left _ _) hI_pos.le
  calc (∫ ω, asianCallPayoff K grid S ω ∂P)
    _ ≤ ∫ ω, (∑ i : Fin I, max (S (grid i) ω - K) 0) / (I : ℝ) ∂P :=
        integral_mono (integrable_asianCallPayoff K grid hS)
          ((integrable_sum_univ fun i ↦ integrable_max_sub_const (hS i) K).div_const
            (I : ℝ)) hpt
    _ = (∑ i : Fin I, ∫ ω, max (S (grid i) ω - K) 0 ∂P) / (I : ℝ) := by
        rw [integral_div, integral_sum_univ fun i ↦ integrable_max_sub_const (hS i) K]

/-- **Call-strip average upper bound for the two-factor Asian call option**: for $I > 0$,
$\mathbb{E}[A(K, T)] \le \frac{1}{I}\sum_{i=1}^I \mathbb{E}[(S(t_i) - K)^+]$. -/
theorem expectation_asianCallPayoff_twoFactor_le_avg_call (K : ℝ) {I : ℕ} (hI : 0 < I)
    (grid : Fin I → ℝ) (F₀ h₁ h₂ : ℝ → ℝ) {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ} (n₁₀ : ℝ)
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hσ₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hdom₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂) (hgrid : ∀ i : Fin I, 0 ≤ grid i) :
    (∫ ω, asianCallPayoff K grid
        (twoFactorSpotPrice F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ (fun _ ↦ n₁₀)) ω
        ∂(twoFactorLaw α₁ ν₁ α₂ ν₂)) ≤
      (∑ i : Fin I, ∫ ω,
        max (twoFactorSpotPrice F₀ h₁ h₂ b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ (fun _ ↦ n₁₀) (grid i) ω - K) 0
        ∂(twoFactorLaw α₁ ν₁ α₂ ν₂)) / (I : ℝ) :=
  expectation_asianCallPayoff_le_avg_call K hI grid fun i ↦
    integrable_twoFactorSpotPrice F₀ h₁ h₂ n₁₀ hb hα₁0 hα₁1 hν₁ hσ₁ hα₂0 hα₂1 hν₂ hdom₂ (hgrid i)

end AsianCallOption

end Papers.arxiv_2105_03071
