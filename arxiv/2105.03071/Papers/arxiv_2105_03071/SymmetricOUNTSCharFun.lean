module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2105_03071.SymmetricOUNTSMoments

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Closed-Form Characteristic Function and Cumulant Generating Function of OU-SNTS Processes

Formalization of Section 3 (`\label{sec:ou:ncts}`, Proposition `\label{prop:chf:ou:sncts}`,
Remark 2 lines 636–649, Corollary `\label{corr:mgf:ou:sncts}`) and Section 4.1
(Equation `\label{eq:rn:integrals_p_0.5}`, lines 825–838) of Piergiacomo Sabino,
*Normal Tempered Stable Processes and the Pricing of Energy Derivatives*
(`arXiv:2105.03071v1`, <https://arxiv.org/abs/2105.03071>):

1. **Characteristic exponent integral $J(u, \sigma, \alpha, \beta_1, \beta_2)$**: integral
   representation (`charFun_ouSNTSIntegral_eq_integralJ`), zero-frequency / zero-volatility
   evaluation (`ouSNTSIntegralJ_of_mul_eq_zero`, `charFun_ouSNTSIntegral_zero_freq`), hypergeometric
   evaluation (`ouSNTSIntegralJ_eq_hypergeometric`), universally valid Pfaff-transformed
   hypergeometric closed form (`ouSNTSIntegralJ_eq_pfaff_hypergeometric`), Remark 2 Euler
   transformation identity (`hypergeometric_neg_self_one_sub_euler_transform`) and transformed
   representation (`ouSNTSIntegralJ_eq_euler_hypergeometric`), $\alpha = 1/2$ elementary forms
   (`hypergeometric_neg_half_eq`, `ouSNTSIntegralJ_half_eq`,
   `ouSNTSIntegralJ_half_eq_of_ne_zero`, `ouSNTSIntegralJ_half_eq_prop32`), and
   linear-vs-quadratic erratum witness (`ouSNTSIntegralJ_linear_ne_quadratic`).
2. **Cumulant generating function integral $\tilde{J}(s, \sigma, \alpha, \beta_1, \beta_2)$**:
   MGF and CGF representations (`mgf_ouSNTSIntegral_eq_jTilde`,
   `cgf_ouSNTSIntegral_eq_jTilde`), zero-argument evaluation (`ouSNTSIntegralJTilde_of_mul_eq_zero`,
   `cgf_ouSNTSIntegral_zero_freq`, `mgf_ouSNTSIntegral_zero_freq`), convergent hypergeometric
   closed form (`ouSNTSIntegralJTilde_eq_hypergeometric`), divergence erratum witnesses for
   `\label{eq:I_tilde}` outside the unit disk (`not_summable_hypergeometric_iTilde_series`,
   `not_summable_paper_iTilde_eval`), and $\alpha = 1/2$ elementary logarithmic closed forms
   (`ouSNTSIntegralJTilde_half_eq`, `ouSNTSIntegralJTilde_one_half_eq`).

## Main declarations

* `Papers.arxiv_2105_03071.ouSNTSIntegralJ`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_def`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_of_mul_eq_zero`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_zero_freq`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_linear_ne_quadratic`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_eq_integralJ`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_eq_hypergeometric`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_eq_pfaff_hypergeometric`,
  `Papers.arxiv_2105_03071.hypergeometric_neg_self_one_sub_euler_transform`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_eq_euler_hypergeometric`,
  `Papers.arxiv_2105_03071.hypergeometric_neg_half_eq`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_half_eq`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_half_eq_of_ne_zero`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJ_half_eq_prop32`.
* `Papers.arxiv_2105_03071.ouSNTSIntegralJTilde`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJTilde_def`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJTilde_of_mul_eq_zero`,
  `Papers.arxiv_2105_03071.cgf_ouSNTSIntegral_zero_freq`,
  `Papers.arxiv_2105_03071.mgf_ouSNTSIntegral_zero_freq`,
  `Papers.arxiv_2105_03071.cgf_ouSNTSIntegral_eq_jTilde`,
  `Papers.arxiv_2105_03071.mgf_ouSNTSIntegral_eq_jTilde`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJTilde_eq_hypergeometric`,
  `Papers.arxiv_2105_03071.not_summable_hypergeometric_iTilde_series`,
  `Papers.arxiv_2105_03071.not_summable_paper_iTilde_eval`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJTilde_half_eq`,
  `Papers.arxiv_2105_03071.ouSNTSIntegralJTilde_one_half_eq`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 3 `\label{sec:ou:ncts}`, lines
  601–662, and Section 4.1 `\label{sec:fin:app:call}`, lines 825–838):
  * `\label{prop:chf:ou:sncts}`, `\label{eq:J_W}`:
    `ouSNTSIntegralJ`, `charFun_ouSNTSIntegral_eq_integralJ`,
    `ouSNTSIntegralJ_linear_ne_quadratic`, `ouSNTSIntegralJ_eq_hypergeometric`,
    `hypergeometric_neg_half_eq`.
  * Remark 2, lines 637–646:
    `hypergeometric_neg_self_one_sub_euler_transform`,
    `ouSNTSIntegralJ_eq_euler_hypergeometric`.
  * `\label{corr:mgf:ou:sncts}`,
    `\label{eq:rn:integrals_p_0.5}`: `ouSNTSIntegralJTilde`, `cgf_ouSNTSIntegral_eq_jTilde`,
    `mgf_ouSNTSIntegral_eq_jTilde`, `ouSNTSIntegralJTilde_eq_hypergeometric`,
    `not_summable_hypergeometric_iTilde_series`, `not_summable_paper_iTilde_eval`,
    `ouSNTSIntegralJTilde_half_eq`, `ouSNTSIntegralJTilde_one_half_eq`.

## Formalization Notes

* In `Sabino_NCTS.tex` (`\label{eq:J_W}`, line 609), the integrand is typeset with linear $u$
  rather than $u^2$ inside $(z + \frac{\sigma^2}{2} u^2)^\alpha$, whereas lines 610–611 use $u^2$
  (`ouSNTSIntegralJ_linear_ne_quadratic`).
* In `Sabino_NCTS.tex` (`\label{eq:I_tilde}`, lines 659–660), the hypergeometric evaluations are
  written as ${}_2F_1(1, 1; 1 - \alpha; +\frac{2\beta_2}{\sigma^2 s^2})$ and
  ${}_2F_1(1, 1; 1 - \alpha; -\frac{2\beta_1}{\sigma^2 s^2})$ (with inconsistent signs and
  arguments satisfying $|\pm \frac{2\beta_i}{\sigma^2 s^2}| > 1$ outside the unit disk of
  convergence of the Gauss hypergeometric series when $0 < \frac{1}{2}\sigma^2 s^2 < \beta_1$;
  `not_summable_hypergeometric_iTilde_series`, `not_summable_paper_iTilde_eval`). The convergent
  representation on $0 < \frac{1}{2}\sigma^2 s^2 < \beta_1 \le \beta_2$ is proved in
  `ouSNTSIntegralJTilde_eq_hypergeometric`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Polynomial ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Nat NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### 1. Characteristic Exponent Integral $J(u, \sigma, \alpha, \beta_1, \beta_2)$ -/

section CharacteristicExponentIntegral

/-- Integral $J(u, \sigma, \alpha, \beta_1, \beta_2) =
\int_{\beta_1}^{\beta_2} z^{-1-\alpha}(z + \frac{\sigma^2 u^2}{2})^\alpha\,dz$. -/
def ouSNTSIntegralJ (u σ α β₁ β₂ : ℝ) : ℝ :=
  ∫ z in β₁..β₂, z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α

/-- Defining equation for `ouSNTSIntegralJ`. -/
theorem ouSNTSIntegralJ_def (u σ α β₁ β₂ : ℝ) :
    ouSNTSIntegralJ u σ α β₁ β₂ =
      ∫ z in β₁..β₂, z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α := by rfl

/-- **Erratum witness for `\label{eq:J_W}` (line 609)**: for $0 < \alpha$, $0 < \beta_1 < \beta_2$,
$\sigma \ne 0$, $u \notin \{0, 1\}$, and $0 \le \beta_1 + \sigma^2 u / 2$, the integral printed on
line 609 with linear $u$ in $(z + \frac{\sigma^2}{2} u)^\alpha$ strictly differs from
`ouSNTSIntegralJ u σ α β₁ β₂`. -/
theorem ouSNTSIntegralJ_linear_ne_quadratic {u σ α β₁ β₂ : ℝ} (hα0 : 0 < α)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hσ : σ ≠ 0) (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hdom : 0 ≤ β₁ + σ ^ 2 * u / 2) :
    (∫ z in β₁..β₂, z ^ (-1 - α) * (z + σ ^ 2 * u / 2) ^ α) ≠
      ouSNTSIntegralJ u σ α β₁ β₂ := by
  have hcont (c : ℝ) :
      ContinuousOn (fun z : ℝ ↦ z ^ (-1 - α) * (z + c) ^ α) (Icc β₁ β₂) :=
    (continuousOn_id.rpow_const fun z (hz : z ∈ Icc β₁ β₂) ↦
      Or.inl (hβ₁.trans_le hz.1).ne').mul
      ((continuousOn_id.add continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα0.le)
  have hint_pos {c₁ c₂ : ℝ} (hc₁ : 0 ≤ β₁ + c₁) (hlt : c₁ < c₂) :
      0 < (∫ z in β₁..β₂, z ^ (-1 - α) * (z + c₂) ^ α) -
        (∫ z in β₁..β₂, z ^ (-1 - α) * (z + c₁) ^ α) := by
    rw [← intervalIntegral.integral_sub
      ((hcont c₂).intervalIntegrable_of_Icc hβ₁₂.le)
      ((hcont c₁).intervalIntegrable_of_Icc hβ₁₂.le)]
    refine intervalIntegral.integral_pos hβ₁₂ ((hcont c₂).sub (hcont c₁))
      (fun z hz ↦ ?_) ⟨β₁, left_mem_Icc.mpr hβ₁₂.le, ?_⟩
    · have hz0 : 0 < z := hβ₁.trans hz.1
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [hz.1]) (by linarith) hα0.le)
        (Real.rpow_nonneg hz0.le _))
    · exact sub_pos.mpr (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow hc₁ (by linarith) hα0) (Real.rpow_pos_of_pos hβ₁ _))
  have hu_ne : u ≠ u ^ 2 := fun h ↦ by
    rcases mul_eq_zero.mp (show u * (u - 1) = 0 by linear_combination -h) with rfl | h1
    · exact hu0 rfl
    · exact hu1 (sub_eq_zero.mp h1)
  rw [ouSNTSIntegralJ_def]; intro heq
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rcases lt_or_gt_of_ne hu_ne with hlt | hgt
  · linarith [hint_pos hdom (show σ ^ 2 * u / 2 < σ ^ 2 * u ^ 2 / 2 by nlinarith)]
  · linarith [hint_pos (by positivity) (show σ ^ 2 * u ^ 2 / 2 < σ ^ 2 * u / 2 by nlinarith)]

/-- **Integral representation of the OU-SNTS characteristic function
(`Proposition \ref{prop:chf:ou:sncts}`, Eq. `\label{eq:lch:ou:cts}`)**: for $0 < \alpha < 1$,
$\nu > 0$, $b > 0$, $t \ge 0$, and $u \in \mathbb{R}$,
$\mathbb{E}[e^{i u Z_Y(t)}] = \exp\left(-\frac{c \beta^\alpha \Gamma(1 - \alpha)}{2 \alpha b}
[J(u, \sigma, \alpha, \beta, \beta / \omega) + \log \omega]\right)$ with $\omega = e^{-2bt}$. -/
theorem charFun_ouSNTSIntegral_eq_integralJ {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (u : ℝ) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    ∫ ω₀, Complex.exp (Complex.I * (u : ℂ) * (ouSNTSIntegral b σ α ν t ω₀ : ℂ)) ∂(ntsLaw α ν) =
      ((Real.exp (-(c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        (ouSNTSIntegralJ u σ α β (β / ω) + Real.log ω)) : ℝ) : ℂ) := by
  intro ω β c
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1
  have hβ_le : β ≤ β / ω := (le_div_iff₀ hω0).mpr (by nlinarith)
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator
    (isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν)
  rw [charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb σ hα0 hα1 hν ht u,
    laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub ht
      (by positivity : 0 ≤ σ ^ 2 * u ^ 2 / 2)]
  congr 2
  have hsub_v : (∫ r in (0 : ℝ)..t,
      ∫ x in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(σ ^ 2 * u ^ 2 / 2 * Real.exp (-(2 * b) * r)) * x))
        ∂(ntsSubordinatorMeasure α ν)) =
      (c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        ∫ v in (1 : ℝ)..(1 / ω), ((1 + (σ ^ 2 * u ^ 2 / 2) / (β * v)) ^ α - 1) / v := by
    have hcongr_r : ∀ r : ℝ,
        (∫ x in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(σ ^ 2 * u ^ 2 / 2 * Real.exp (-(2 * b) * r)) * x))
          ∂(ntsSubordinatorMeasure α ν)) =
        ((c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
          (((1 + (σ ^ 2 * u ^ 2 / 2) / (β * Real.exp (2 * b * r))) ^ α - 1) /
            Real.exp (2 * b * r))) * (2 * b * Real.exp (2 * b * r)) := by
      intro r; rw [ntsSubordinator_laplace_exponent hα0 hα1 hν (by positivity)]
      have hexp_pos : 0 < Real.exp (2 * b * r) := Real.exp_pos _
      rw [show c * β ^ α * Real.Gamma (1 - α) = β by
          dsimp only [c]; field_simp [hΓ.ne']; rw [← Real.rpow_add hβ]; simp,
        show Real.exp (-(2 * b) * r) =
          (Real.exp (2 * b * r))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
        show 1 + ν * (σ ^ 2 * u ^ 2 / 2 * (Real.exp (2 * b * r))⁻¹) / (1 - α) =
          1 + (σ ^ 2 * u ^ 2 / 2) / (β * Real.exp (2 * b * r)) by
            dsimp only [β]; field_simp [h1α.ne', hν.ne', hexp_pos.ne']]
      dsimp only [β]; field_simp [hα0.ne', hν.ne', hb.ne', hexp_pos.ne']
    simp_rw [hcongr_r]
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := fun r : ℝ ↦ Real.exp (2 * b * r)) (f' := fun r : ℝ ↦ 2 * b * Real.exp (2 * b * r))
      (g := fun v : ℝ ↦ (c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        (((1 + (σ ^ 2 * u ^ 2 / 2) / (β * v)) ^ α - 1) / v)) (a := 0) (b := t)
      (fun r _ ↦ (((hasDerivAt_id' r).const_mul (2 * b)).exp.congr_deriv (by ring)))
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * b * Real.exp (2 * b * r)).continuousOn)
      (by
        refine ContinuousOn.const_mul (ContinuousOn.div ?_ continuousOn_id fun v hv ↦ ?_) _
        · refine (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hα0.le).sub continuousOn_const
          refine continuousOn_const.add (continuousOn_const.div
            (continuousOn_const.mul continuousOn_id) fun v hv ↦ ?_)
          rcases hv with ⟨r, _, rfl⟩; exact (mul_pos hβ (Real.exp_pos _)).ne'
        · rcases hv with ⟨r, _, rfl⟩; exact (Real.exp_pos _).ne')
    rw [show Real.exp (2 * b * 0) = 1 by simp,
      show Real.exp (2 * b * t) =
        1 / ω by dsimp only [ω]; rw [one_div, ← Real.exp_neg]; congr 1; ring,
      intervalIntegral.integral_const_mul] at hcomp
    exact hcomp
  have hsub_z : (∫ v in (1 : ℝ)..(1 / ω), ((1 + (σ ^ 2 * u ^ 2 / 2) / (β * v)) ^ α - 1) / v) =
      ouSNTSIntegralJ u σ α β (β / ω) + Real.log ω := by
    have hcomp2 := intervalIntegral.integral_comp_mul_left
      (f := fun z : ℝ ↦ z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α - z⁻¹) (c := β)
      (a := 1) (b := 1 / ω) hβ.ne'
    rw [smul_eq_mul, mul_one, show β * (1 / ω) = β / ω by ring] at hcomp2
    have hcongr_v : EqOn (fun v : ℝ ↦ ((1 + (σ ^ 2 * u ^ 2 / 2) / (β * v)) ^ α - 1) / v)
        (fun v : ℝ ↦ β * ((β * v) ^ (-1 - α) * (β * v + σ ^ 2 * u ^ 2 / 2) ^ α - (β * v)⁻¹))
        (uIcc 1 (1 / ω)) := by
      intro v hv; rw [uIcc_of_le h1ω] at hv
      have hv0 : 0 < v := zero_lt_one.trans_le hv.1
      have hbv0 : 0 < β * v := mul_pos hβ hv0
      have hrpow_split : (β * v) ^ (-1 - α) = (β * v)⁻¹ * (β * v) ^ (-α) := by
        rw [show (-1 : ℝ) - α = -1 + (-α) by ring, Real.rpow_add hbv0, Real.rpow_neg_one]
      have harg_eq : (1 + (σ ^ 2 * u ^ 2 / 2) / (β * v)) ^ α =
          (β * v) ^ (-α) * (β * v + σ ^ 2 * u ^ 2 / 2) ^ α := by
        rw [show 1 + (σ ^ 2 * u ^ 2 / 2) / (β * v) = (β * v)⁻¹ * (β * v + σ ^ 2 * u ^ 2 / 2) by
            field_simp [hbv0.ne'],
          Real.mul_rpow (inv_nonneg.mpr hbv0.le) (by positivity), Real.inv_rpow hbv0.le,
          ← Real.rpow_neg hbv0.le]
      dsimp only; rw [harg_eq, hrpow_split]; field_simp [hβ.ne', hv0.ne']
    have hint1 : IntervalIntegrable (fun z : ℝ ↦ z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α)
        volume β (β / ω) :=
      ((continuousOn_id.rpow_const fun z (hz : z ∈ Icc β (β / ω)) ↦
          Or.inl (hβ.trans_le hz.1).ne').mul
        ((continuousOn_id.add continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα0.le)
      ).intervalIntegrable_of_Icc hβ_le
    have hint2 : IntervalIntegrable (fun z : ℝ ↦ z⁻¹) volume β (β / ω) :=
      (continuousOn_id.inv₀ fun z (hz : z ∈ Icc β (β / ω)) ↦
        (hβ.trans_le hz.1).ne').intervalIntegrable_of_Icc hβ_le
    rw [intervalIntegral.integral_congr hcongr_v, intervalIntegral.integral_const_mul, hcomp2,
      ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul,
      intervalIntegral.integral_sub hint1 hint2,
      integral_inv_of_pos hβ (div_pos hβ hω0), div_div_cancel_left₀ hβ.ne', Real.log_inv,
      ouSNTSIntegralJ_def]
    ring
  rw [hsub_v, hsub_z]; ring

private lemma ascPochhammer_eval_ne_zero_local {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma neg_one_pow_mul_ringChoose_neg_local (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg_local (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg_local]

private lemma hasDerivAt_hypergeom_neg_self {α x : ℝ} (hα1 : α < 1) (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ ↦ ordinaryHypergeometric (-α) (-α) (1 - α) t)
      ((α ^ 2 / (1 - α)) * ordinaryHypergeometric (1 - α) (1 - α) (2 - α) x) x := by
  have hc : ∀ n : ℕ, (1 - α) + (n : ℝ) ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (hasDerivAt_ordinaryHypergeometric (-α) (-α) hc
    (by simpa [Real.norm_eq_abs] using hx)).congr_deriv
    (by rw [show -α + 1 = 1 - α by ring, show 1 - α + 1 = 2 - α by ring]; ring)

private lemma ascPochhammer_succ_eval_shift (c : ℝ) (m : ℕ) :
    (ascPochhammer ℝ (m + 1)).eval c = c * (ascPochhammer ℝ m).eval (c + 1) := by
  have hX : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hX, ascPochhammer_eval_comp]
  simp

private lemma hypergeom_neg_self_ode_rhs {α x : ℝ} (hα1 : α < 1) (hx : |x| < 1) :
    x * ((α ^ 2 / (1 - α)) * ordinaryHypergeometric (1 - α) (1 - α) (2 - α) x) -
      α * ordinaryHypergeometric (-α) (-α) (1 - α) x = -α * (1 - x) ^ α := by
  have h1α : 0 < 1 - α := by linarith
  have hsum1 := hasSum_ordinaryHypergeometric (1 - α) (1 - α) (2 - α)
    (by simpa [Real.norm_eq_abs] using hx)
  have hsum0 := hasSum_ordinaryHypergeometric (-α) (-α) (1 - α)
    (by simpa [Real.norm_eq_abs] using hx)
  have hbin : HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval (-α) / (n ! : ℝ) * x ^ n)
      ((1 - x) ^ α) := by simpa using hasSum_one_sub_rpow_neg_local (-α) hx
  have hshift : HasSum (fun n : ℕ ↦
      if n = 0 then 0 else x * ((α ^ 2 / (1 - α)) *
        (ordinaryHypergeometricCoefficient (1 - α) (1 - α) (2 - α) (n - 1) * x ^ (n - 1))))
      (x * ((α ^ 2 / (1 - α)) * ordinaryHypergeometric (1 - α) (1 - α) (2 - α) x)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    exact (hsum1.mul_left (α ^ 2 / (1 - α))).mul_left x
  have hterm : ∀ n : ℕ,
      (if n = 0 then 0 else x * ((α ^ 2 / (1 - α)) *
        (ordinaryHypergeometricCoefficient (1 - α) (1 - α) (2 - α) (n - 1) * x ^ (n - 1)))) -
        α * (ordinaryHypergeometricCoefficient (-α) (-α) (1 - α) n * x ^ n) =
        -α * ((ascPochhammer ℝ n).eval (-α) / (n ! : ℝ) * x ^ n) := by
    intro n; cases n with
    | zero => simp [ordinaryHypergeometricCoefficient]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        ordinaryHypergeometricCoefficient]
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hpoch_1α : (ascPochhammer ℝ (m + 1)).eval (-α) =
          (-α) * (ascPochhammer ℝ m).eval (1 - α) := by
        simpa [sub_eq_neg_add] using ascPochhammer_succ_eval_shift (-α) m
      have hpoch_c : (ascPochhammer ℝ (m + 1)).eval (1 - α) =
          (1 - α) * (ascPochhammer ℝ m).eval (2 - α) := by
        simpa [show 1 - α + 1 = 2 - α by ring] using ascPochhammer_succ_eval_shift (1 - α) m
      have hpoch_rel : (1 - α) * (ascPochhammer ℝ m).eval (2 - α) =
          (ascPochhammer ℝ m).eval (1 - α) * (1 - α + (m : ℝ)) := by
        rw [← hpoch_c, ascPochhammer_succ_eval]
      have hpoch_ne : (ascPochhammer ℝ m).eval (2 - α) ≠ 0 :=
        ascPochhammer_eval_ne_zero_local fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hfac_rel : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [hpoch_1α, hpoch_c, hfac_rel, pow_succ]
      field_simp [h1α.ne', hm_fac, hm1_ne, hpoch_ne]
      linear_combination ((ascPochhammer ℝ m).eval (1 - α) * x * x ^ m * α ^ 2) * (-hpoch_rel)
  exact (hshift.sub (hsum0.mul_left α)).unique ((hbin.mul_left (-α)).congr_fun hterm)

/-- **Hypergeometric evaluation of $J(u, \sigma, \alpha, \beta_1, \beta_2)$**:
for $0 < \alpha < 1$, $0 < \beta_1 \le \beta_2$, $\sigma \ne 0$, $u \ne 0$, and
$2 \beta_2 < \sigma^2 u^2$,
$J(u, \sigma, \alpha, \beta_1, \beta_2) = -\frac{1}{\alpha}\left[
(\frac{\sigma^2 u^2}{2 \beta_2})^\alpha {}_2F_1(-\alpha, -\alpha; 1 - \alpha;
-\frac{2 \beta_2}{\sigma^2 u^2}) - (\frac{\sigma^2 u^2}{2 \beta_1})^\alpha
{}_2F_1(-\alpha, -\alpha; 1 - \alpha; -\frac{2 \beta_1}{\sigma^2 u^2})\right]$. -/
theorem ouSNTSIntegralJ_eq_hypergeometric {u σ α β₁ β₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hσ : σ ≠ 0) (hu : u ≠ 0)
    (hdom : 2 * β₂ < σ ^ 2 * u ^ 2) :
    ouSNTSIntegralJ u σ α β₁ β₂ =
      -(1 / α) *
        ((σ ^ 2 * u ^ 2 / (2 * β₂)) ^ α *
          ordinaryHypergeometric (-α) (-α) (1 - α) (-(2 * β₂ / (σ ^ 2 * u ^ 2))) -
        (σ ^ 2 * u ^ 2 / (2 * β₁)) ^ α *
          ordinaryHypergeometric (-α) (-α) (1 - α) (-(2 * β₁ / (σ ^ 2 * u ^ 2)))) := by
  let A : ℝ := σ ^ 2 * u ^ 2 / 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hβ₂A : β₂ < A := by dsimp [A]; linarith
  let g (x : ℝ) : ℝ := ordinaryHypergeometric (-α) (-α) (1 - α) x
  let F (z : ℝ) : ℝ := -(1 / α) * (A / z) ^ α * g (-z / A)
  have hd : ∀ z ∈ uIcc β₁ β₂,
      HasDerivAt F (z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α) z := by
    intro z hz; rw [uIcc_of_le hβ₁₂] at hz
    have hz0 : 0 < z := hβ₁.trans_le hz.1
    have hzA : z < A := hz.2.trans_lt hβ₂A
    have hx_abs : |-z / A| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hz0, abs_of_pos hA, div_lt_one hA]; exact hzA
    have h1 : HasDerivAt (fun w : ℝ ↦ -(1 / α) * (A / w) ^ α) ((A / z) ^ α * z⁻¹) z := by
      have h1' : HasDerivAt (fun w : ℝ ↦ (-(1 / α) * A ^ α) * w ^ (-α))
          ((-(1 / α) * A ^ α) * ((-α) * z ^ (-α - 1))) z :=
        ((Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).const_mul (-(1 / α) * A ^ α))
      refine h1'.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hz0) fun w hw ↦ ?_)
        |>.congr_deriv ?_
      · rw [div_eq_mul_inv A w, Real.mul_rpow hA.le (inv_nonneg.mpr hw.le), Real.inv_rpow hw.le,
          ← Real.rpow_neg hw.le]
        ring
      · conv_rhs =>
          rw [div_eq_mul_inv A z, Real.mul_rpow hA.le (inv_nonneg.mpr hz0.le), Real.inv_rpow hz0.le,
            ← Real.rpow_neg hz0.le]
        rw [show -α - 1 = -α + (-1) by ring, Real.rpow_add hz0, Real.rpow_neg_one]
        field_simp [hα0.ne']
    have h2 : HasDerivAt (fun w : ℝ ↦ g (-w / A))
        (((α ^ 2 / (1 - α)) * ordinaryHypergeometric (1 - α) (1 - α) (2 - α) (-z / A)) *
          (-(1 / A))) z := by
      have hlin : HasDerivAt (fun w : ℝ ↦ -w / A) (-(1 / A)) z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' z).neg.div_const A
      exact (hasDerivAt_hypergeom_neg_self hα1 hx_abs).comp z hlin
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hode := hypergeom_neg_self_ode_rhs hα1 hx_abs
    dsimp only [g]
    have hrpow_z : (A / z) ^ α * z⁻¹ = A ^ α * z ^ (-1 - α) := by
      rw [div_eq_mul_inv, Real.mul_rpow hA.le (inv_nonneg.mpr hz0.le), Real.inv_rpow hz0.le,
        ← Real.rpow_neg hz0.le, show (-1 : ℝ) - α = -α + (-1) by ring, Real.rpow_add hz0,
        Real.rpow_neg_one]; ring
    have hA_pow : A ^ α * (1 - -z / A) ^ α = (z + σ ^ 2 * u ^ 2 / 2) ^ α := by
      have h1 : A * (1 - -z / A) = z + σ ^ 2 * u ^ 2 / 2 := by
        dsimp only [A]; field_simp [hA.ne']; ring
      have hnn : 0 ≤ 1 - -z / A := by rw [neg_div, sub_neg_eq_add]; positivity
      rw [← Real.mul_rpow hA.le hnn, h1]
    have hcomb_alg : ((A / z) ^ α * z⁻¹) * ordinaryHypergeometric (-α) (-α) (1 - α) (-z / A) +
        -(1 / α) * (A / z) ^ α *
          ((α ^ 2 / (1 - α) * ordinaryHypergeometric (1 - α) (1 - α) (2 - α) (-z / A)) *
            -(1 / A)) =
        -(1 / α) * ((A / z) ^ α * z⁻¹) *
          ((-z / A) * (α ^ 2 / (1 - α) *
              ordinaryHypergeometric (1 - α) (1 - α) (2 - α) (-z / A)) -
            α * ordinaryHypergeometric (-α) (-α) (1 - α) (-z / A)) := by
      field_simp [hα0.ne', hA.ne', hz0.ne']; ring
    rw [hcomb_alg, hode, hrpow_z, ← hA_pow]
    field_simp [hα0.ne']
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α)
      (uIcc β₁ β₂) := by
    rw [uIcc_of_le hβ₁₂]
    exact (continuousOn_id.rpow_const fun z (hz : z ∈ Icc β₁ β₂) ↦
      Or.inl (hβ₁.trans_le hz.1).ne').mul
      ((continuousOn_id.add continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα0.le)
  rw [ouSNTSIntegralJ_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  dsimp only [F, g, A]
  have h1 : (σ ^ 2 * u ^ 2 / 2) / β₂ = σ ^ 2 * u ^ 2 / (2 * β₂) := by ring
  have h2 : -β₂ / (σ ^ 2 * u ^ 2 / 2) = -(2 * β₂ / (σ ^ 2 * u ^ 2)) := by
    field_simp [hσ, hu]
  have h3 : (σ ^ 2 * u ^ 2 / 2) / β₁ = σ ^ 2 * u ^ 2 / (2 * β₁) := by ring
  have h4 : -β₁ / (σ ^ 2 * u ^ 2 / 2) = -(2 * β₁ / (σ ^ 2 * u ^ 2)) := by
    field_simp [hσ, hu]
  rw [h1, h2, h3, h4]; ring

/-- **Euler hypergeometric transformation (Remark 2, lines 637–640)**: for $\alpha < 1$ and
$|x| < 1$, ${}_2F_1(-\alpha, -\alpha; 1 - \alpha; x) = (1 - x)^{\alpha + 1}
{}_2F_1(1, 1; 1 - \alpha; x)$. -/
theorem hypergeometric_neg_self_one_sub_euler_transform {α x : ℝ} (hα1 : α < 1) (hx : |x| < 1) :
    ordinaryHypergeometric (-α) (-α) (1 - α) x =
      (1 - x) ^ (α + 1) * ordinaryHypergeometric 1 1 (1 - α) x := by
  have hc : ∀ n : ℕ, (1 - α) + (n : ℝ) ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := Real.ordinaryHypergeometric_euler_transform (-α) (-α) hc hx
  have h1 : (1 - α) - (-α) - (-α) = α + 1 := by ring
  have h2 : (1 - α) - (-α) = 1 := by ring
  rw [h1, h2] at h
  exact h

/-- **Remark 2 Euler-transformed representation of $J(u, \sigma, \alpha, \beta_1, \beta_2)$
(`\label{eq:J_W_2}`, lines 641–646)**: for $0 < \alpha < 1$, $0 < \beta_1 \le \beta_2$,
$\sigma \ne 0$, $u \ne 0$, and $2 \beta_2 < \sigma^2 u^2$,
$J(u, \sigma, \alpha, \beta_1, \beta_2) = -\frac{2}{\alpha \sigma^2 u^2}\left[
\beta_2^{-\alpha}(\beta_2 + \frac{\sigma^2 u^2}{2})^{\alpha + 1}
{}_2F_1(1, 1; 1 - \alpha; -\frac{2 \beta_2}{\sigma^2 u^2}) -
\beta_1^{-\alpha}(\beta_1 + \frac{\sigma^2 u^2}{2})^{\alpha + 1}
{}_2F_1(1, 1; 1 - \alpha; -\frac{2 \beta_1}{\sigma^2 u^2})\right]$. -/
theorem ouSNTSIntegralJ_eq_euler_hypergeometric {u σ α β₁ β₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hσ : σ ≠ 0) (hu : u ≠ 0)
    (hdom : 2 * β₂ < σ ^ 2 * u ^ 2) :
    ouSNTSIntegralJ u σ α β₁ β₂ =
      -(2 / (α * σ ^ 2 * u ^ 2)) *
        (β₂ ^ (-α) * (β₂ + σ ^ 2 * u ^ 2 / 2) ^ (α + 1) *
          ordinaryHypergeometric 1 1 (1 - α) (-(2 * β₂ / (σ ^ 2 * u ^ 2))) -
        β₁ ^ (-α) * (β₁ + σ ^ 2 * u ^ 2 / 2) ^ (α + 1) *
          ordinaryHypergeometric 1 1 (1 - α) (-(2 * β₁ / (σ ^ 2 * u ^ 2)))) := by
  have hsu : 0 < σ ^ 2 * u ^ 2 := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hu)
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂
  have hterm (β : ℝ) (hβ : 0 < β) (h2β : 2 * β < σ ^ 2 * u ^ 2) :
      (σ ^ 2 * u ^ 2 / (2 * β)) ^ α *
          ordinaryHypergeometric (-α) (-α) (1 - α) (-(2 * β / (σ ^ 2 * u ^ 2))) =
        (2 / (σ ^ 2 * u ^ 2)) * (β ^ (-α) * (β + σ ^ 2 * u ^ 2 / 2) ^ (α + 1) *
          ordinaryHypergeometric 1 1 (1 - α) (-(2 * β / (σ ^ 2 * u ^ 2)))) := by
    have hx : |-(2 * β / (σ ^ 2 * u ^ 2))| < 1 := by
      rw [abs_neg, abs_of_pos (by positivity), div_lt_one hsu]; exact h2β
    rw [hypergeometric_neg_self_one_sub_euler_transform hα1 hx]
    let A : ℝ := σ ^ 2 * u ^ 2 / 2
    have hA : 0 < A := by dsimp [A]; positivity
    have h1 : σ ^ 2 * u ^ 2 / (2 * β) = A * β⁻¹ := by
      dsimp [A]; field_simp [hβ.ne']
    have h2 : 1 - -(2 * β / (σ ^ 2 * u ^ 2)) = A⁻¹ * (β + A) := by
      dsimp [A]; field_simp [hsu.ne']; ring
    have h3 : 2 / (σ ^ 2 * u ^ 2) = A⁻¹ := by dsimp [A]; field_simp [hsu.ne']
    have hβ_neg : (β⁻¹) ^ α = β ^ (-α) := by rw [Real.inv_rpow hβ.le, Real.rpow_neg hβ.le]
    rw [h1, h2, h3, Real.mul_rpow hA.le (inv_nonneg.mpr hβ.le), hβ_neg,
      Real.mul_rpow (inv_nonneg.mpr hA.le) (by positivity),
      Real.rpow_add (inv_pos.mpr hA) α 1, Real.rpow_one]
    have hA_cancel : A ^ α * (A⁻¹) ^ α = 1 := by
      rw [← Real.mul_rpow hA.le (inv_nonneg.mpr hA.le), mul_inv_cancel₀ hA.ne', Real.one_rpow]
    change A ^ α * β ^ (-α) *
        (((A⁻¹) ^ α * A⁻¹ * (β + A) ^ (α + 1)) *
          ordinaryHypergeometric 1 1 (1 - α) (-(2 * β / (σ ^ 2 * u ^ 2)))) =
      A⁻¹ * (β ^ (-α) * (β + A) ^ (α + 1) *
        ordinaryHypergeometric 1 1 (1 - α) (-(2 * β / (σ ^ 2 * u ^ 2))))
    linear_combination
      (β ^ (-α) * A⁻¹ * (β + A) ^ (α + 1) *
        ordinaryHypergeometric 1 1 (1 - α) (-(2 * β / (σ ^ 2 * u ^ 2)))) * hA_cancel
  rw [ouSNTSIntegralJ_eq_hypergeometric hα0 hα1 hβ₁ hβ₁₂ hσ hu hdom,
    hterm β₂ hβ₂ hdom, hterm β₁ hβ₁ (by linarith)]
  field_simp [hα0.ne', hsu.ne']

private lemma arsinh_eq_mul_hypergeometric_half {u : ℝ} (hu : |u| < 1) :
    Real.arsinh u =
      u * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (-(u ^ 2)) := by
  let ψ : ℝ → ℝ := fun w ↦
    w * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (-(w ^ 2))
  have hψ_deriv : ∀ w ∈ Ioo (-1 : ℝ) 1, HasDerivAt ψ ((1 + w ^ 2) ^ (-(1 / 2 : ℝ))) w := by
    intro w hw
    have hw_abs : |-(w ^ 2)| < 1 := by
      rw [abs_neg, abs_of_nonneg (sq_nonneg w)]
      nlinarith [hw.1, hw.2]
    have hc : ∀ n : ℕ, (3 / 2 : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hhg : HasDerivAt
        (fun y : ℝ ↦ ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (-(y ^ 2)))
        (((1 / 2 : ℝ) * (1 / 2 : ℝ) / (3 / 2 : ℝ) *
          ordinaryHypergeometric (1 / 2 + 1 : ℝ) (1 / 2 + 1 : ℝ) (3 / 2 + 1 : ℝ) (-(w ^ 2))) *
          (-(2 * w))) w := by
      have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * w)) w :=
        ((hasDerivAt_pow 2 w).neg).congr_deriv (by ring)
      exact (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) hc
        (by rw [Real.norm_eq_abs]; exact hw_abs)).comp w hsq
    have hseries : ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (-(w ^ 2)) +
        w * (((1 / 2 : ℝ) * (1 / 2 : ℝ) / (3 / 2 : ℝ) *
          ordinaryHypergeometric (1 / 2 + 1 : ℝ) (1 / 2 + 1 : ℝ) (3 / 2 + 1 : ℝ) (-(w ^ 2))) *
          (-(2 * w))) = (1 + w ^ 2) ^ (-(1 / 2 : ℝ)) := by
      have hsumA := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ)
        (z := -(w ^ 2)) (by rw [Real.norm_eq_abs]; exact hw_abs)
      have hsumB := hasSum_ordinaryHypergeometric
        (1 / 2 + 1 : ℝ) (1 / 2 + 1 : ℝ) (3 / 2 + 1 : ℝ)
        (z := -(w ^ 2)) (by rw [Real.norm_eq_abs]; exact hw_abs)
      have hbin := hasSum_one_sub_rpow_neg_local (1 / 2 : ℝ) hw_abs
      rw [sub_neg_eq_add] at hbin
      have hshift : HasSum (fun n : ℕ ↦
          if n = 0 then 0 else -(2 * w ^ 2) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) / (3 / 2 : ℝ) *
            (ordinaryHypergeometricCoefficient (1 / 2 + 1 : ℝ) (1 / 2 + 1 : ℝ) (3 / 2 + 1 : ℝ)
              (n - 1) * (-(w ^ 2)) ^ (n - 1))))
          (-(2 * w ^ 2) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) / (3 / 2 : ℝ) *
            ordinaryHypergeometric (1 / 2 + 1 : ℝ) (1 / 2 + 1 : ℝ) (3 / 2 + 1 : ℝ)
              (-(w ^ 2)))) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel]
        exact (hsumB.mul_left ((1 / 2 : ℝ) * (1 / 2 : ℝ) / (3 / 2 : ℝ))).mul_left (-(2 * w ^ 2))
      have hterm : ∀ n : ℕ,
          (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) n *
              (-(w ^ 2)) ^ n) +
            (if n = 0 then 0 else -(2 * w ^ 2) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) / (3 / 2 : ℝ) *
              (ordinaryHypergeometricCoefficient
                  (1 / 2 + 1 : ℝ) (1 / 2 + 1 : ℝ) (3 / 2 + 1 : ℝ) (n - 1) *
                (-(w ^ 2)) ^ (n - 1)))) =
            (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n ! : ℝ) * (-(w ^ 2)) ^ n := by
        intro n; cases n with
        | zero => simp [ordinaryHypergeometricCoefficient]
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            ordinaryHypergeometricCoefficient]
          have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          have hpoch_12 := ascPochhammer_succ_eval_shift (1 / 2 : ℝ) m
          have hpoch_32 := ascPochhammer_succ_eval_shift (3 / 2 : ℝ) m
          have hpoch_rel : (3 / 2 : ℝ) * (ascPochhammer ℝ m).eval (3 / 2 + 1 : ℝ) =
              (ascPochhammer ℝ m).eval (1 / 2 + 1 : ℝ) * (3 / 2 + (m : ℝ)) := by
            rw [← hpoch_32, ascPochhammer_succ_eval]; norm_num
          have hpoch_ne : (ascPochhammer ℝ m).eval (3 / 2 + 1 : ℝ) ≠ 0 :=
            ascPochhammer_eval_ne_zero_local fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hfac_rel : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
          have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
          rw [hpoch_12, hpoch_32, hfac_rel, pow_succ]
          set P3 : ℝ := (ascPochhammer ℝ m).eval (1 / 2 + 1 : ℝ)
          set P5 : ℝ := (ascPochhammer ℝ m).eval (3 / 2 + 1 : ℝ)
          field_simp [hm_fac, hm1_ne, hpoch_ne]
          rw [show P5 = 2 / 3 * (P3 * (3 / 2 + (m : ℝ))) by linarith [hpoch_rel]]; ring
      have hsum_lhs := hsumA.add hshift
      linear_combination hsum_lhs.unique (hbin.congr_fun hterm)
    convert ((hasDerivAt_id' w).mul hhg) using 1
    rw [one_mul]; exact hseries.symm
  have harsinh_deriv : ∀ w ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt Real.arsinh ((1 + w ^ 2) ^ (-(1 / 2 : ℝ))) w := by
    intro w _
    convert Real.hasDerivAt_arsinh w using 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), add_comm]
  have hd_diff : ∀ w ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ Real.arsinh y - ψ y) 0 w :=
    fun w hw ↦ ((harsinh_deriv w hw).sub (hψ_deriv w hw)).congr_deriv (sub_self _)
  have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun w hw ↦ (hd_diff w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd_diff w hw).deriv)
    (abs_lt.mp hu) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
  have h0 : Real.arsinh 0 - ψ 0 = 0 := by simp [ψ]
  exact sub_eq_zero.mp (heq.trans h0)

/-- **Half-order elementary evaluation (`Proposition \ref{prop:chf:ou:sncts}`, line 617)**:
for $0 \le x < 1$,
${}_2F_1(-1/2, -1/2; 1/2; -x) = \sqrt{x + 1} - \sqrt{x} \mathrm{arsinh}(\sqrt{x})$. -/
theorem hypergeometric_neg_half_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ordinaryHypergeometric (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) (1 / 2 : ℝ) (-x) =
      Real.sqrt (x + 1) - Real.sqrt x * Real.arsinh (Real.sqrt x) := by
  let g : ℝ → ℝ := fun t ↦
    ordinaryHypergeometric (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) (1 / 2 : ℝ) (-t)
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (t + 1) - Real.sqrt t * Real.arsinh (Real.sqrt t)
  have h0 : f 0 = g 0 := by simp [f, g]
  rcases hx0.eq_or_lt with rfl | hx_pos
  · exact h0.symm
  · have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt g (-(Real.arsinh (Real.sqrt t) / (2 * Real.sqrt t))) t := by
      intro t ht
      have ht_abs : |-t| < 1 := by rw [abs_neg, abs_of_pos ht.1]; exact ht.2
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have h32 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
      have hraw := (hasDerivAt_hypergeom_neg_self (α := (1 / 2 : ℝ)) (by norm_num) ht_abs).comp t
        (hasDerivAt_id' t).neg
      rw [h12, h32] at hraw
      have h1 : HasDerivAt g
          (((1 / 2 : ℝ) ^ 2 / (1 / 2 : ℝ) *
            ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (-t)) * (-1)) t := hraw
      have hsq_abs : |Real.sqrt t| < 1 := by
        rw [abs_of_pos (Real.sqrt_pos.mpr ht.1), ← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt ht.1.le ht.2
      have h_arsinh := arsinh_eq_mul_hypergeometric_half hsq_abs
      rw [Real.sq_sqrt ht.1.le] at h_arsinh
      refine h1.congr_deriv ?_
      rw [h_arsinh]
      field_simp [(Real.sqrt_pos.mpr ht.1).ne']
    have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt f (-(Real.arsinh (Real.sqrt t) / (2 * Real.sqrt t))) t := by
      intro t ht
      have ht1_pos : 0 < t + 1 := by linarith [ht.1]
      have h1 : HasDerivAt (fun w : ℝ ↦ Real.sqrt (w + 1)) (1 / (2 * Real.sqrt (t + 1))) t :=
        ((Real.hasDerivAt_sqrt ht1_pos.ne').comp t
          ((hasDerivAt_id' t).add_const 1)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun w : ℝ ↦ Real.sqrt w * Real.arsinh (Real.sqrt w))
          ((1 / (2 * Real.sqrt t)) * Real.arsinh (Real.sqrt t) +
            Real.sqrt t * ((1 / Real.sqrt (t + 1)) * (1 / (2 * Real.sqrt t)))) t := by
        have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
          Real.hasDerivAt_sqrt ht.1.ne'
        have har : HasDerivAt (fun w : ℝ ↦ Real.arsinh (Real.sqrt w))
            ((1 / Real.sqrt (t + 1)) * (1 / (2 * Real.sqrt t))) t := by
          have hsq1 : Real.sqrt (1 + (Real.sqrt t) ^ 2) = Real.sqrt (t + 1) := by
            rw [Real.sq_sqrt ht.1.le, add_comm]
          have hc := (Real.hasDerivAt_arsinh (Real.sqrt t)).comp t hsq
          rwa [hsq1, inv_eq_one_div] at hc
        exact hsq.mul har
      refine (h1.sub h2).congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr ht.1).ne', (Real.sqrt_pos.mpr ht1_pos).ne']; ring
    have hcont_arsinh : Continuous Real.arsinh :=
      continuous_iff_continuousAt.mpr fun y ↦ (Real.hasDerivAt_arsinh y).continuousAt
    have hf_cont : ContinuousOn f (Icc 0 x) :=
      ((continuousOn_id.add continuousOn_const).sqrt).sub
        (continuousOn_id.sqrt.mul (hcont_arsinh.comp_continuousOn continuousOn_id.sqrt))
    have hg_cont : ContinuousOn g (Icc 0 x) := by
      intro t ht
      have ht_abs : |-t| < 1 := by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2.trans_lt hx1
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hraw := (hasDerivAt_hypergeom_neg_self (α := (1 / 2 : ℝ)) (by norm_num)
        ht_abs).continuousAt.comp continuous_neg.continuousAt
      rw [h12] at hraw
      exact hraw.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ f t - g t) (fun _ ↦ 0) hx_pos
      (hf_cont.sub hg_cont) fun t (ht : t ∈ Ioo 0 x) ↦ by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx1⟩
        exact ((hf_deriv t ht').sub (hg_deriv t ht')).congr_deriv (sub_self _)
    rw [sub_zero, eq_div_iff hx_pos.ne', zero_mul, h0, sub_self, sub_zero] at hc
    exact sub_eq_zero.mp hc.symm |>.symm

/-- **Zero-frequency / zero-volatility evaluation of $J(u, \sigma, \alpha, \beta_1, \beta_2)$**:
for $0 < \beta_1 \le \beta_2$ and $\sigma u = 0$,
$J(u, \sigma, \alpha, \beta_1, \beta_2) = \log(\beta_2 / \beta_1)$. -/
theorem ouSNTSIntegralJ_of_mul_eq_zero {u σ α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hzero : σ * u = 0) :
    ouSNTSIntegralJ u σ α β₁ β₂ = Real.log (β₂ / β₁) := by
  have hsu : σ ^ 2 * u ^ 2 / 2 = 0 := by
    have : (σ * u) ^ 2 = 0 := by rw [hzero, sq, zero_mul]
    linear_combination (1 / 2 : ℝ) * this
  rw [ouSNTSIntegralJ_def, intervalIntegral.integral_congr (g := fun z : ℝ ↦ z⁻¹) fun z hz ↦ by
    rw [uIcc_of_le hβ₁₂] at hz; have hz0 : 0 < z := hβ₁.trans_le hz.1
    rw [hsu, add_zero, ← Real.rpow_add hz0, show (-1 : ℝ) - α + α = -1 by ring, Real.rpow_neg_one]]
  exact integral_inv_of_pos hβ₁ (hβ₁.trans_le hβ₁₂)

/-- **Characteristic function at zero frequency $u = 0$**: for $b > 0$, $0 < \alpha < 1$,
$\nu > 0$, and $t \ge 0$, $\mathbb{E}[e^{i \cdot 0 \cdot Z_Y(t)}] = 1$. -/
theorem charFun_ouSNTSIntegral_zero_freq {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    ∫ ω₀, Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (ouSNTSIntegral b σ α ν t ω₀ : ℂ))
      ∂(ntsLaw α ν) = 1 := by
  rw [charFun_ouSNTSIntegral_eq_integralJ hb σ hα0 hα1 hν ht 0]
  set ω : ℝ := Real.exp (-2 * b * t); set β : ℝ := (1 - α) / ν
  have hβ : 0 < β := div_pos (by linarith) hν
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [ouSNTSIntegralJ_of_mul_eq_zero hβ ((le_div_iff₀ hω0).mpr (by nlinarith)) (by ring),
    div_div_cancel_left₀ hβ.ne', Real.log_inv]
  simp

private lemma ordinaryHypergeometricCoefficient_neg_one_sub {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (n : ℕ) :
    ordinaryHypergeometricCoefficient (-α) 1 (1 - α) n = -α / ((n : ℝ) - α) := by
  have hpoch_eq : (ascPochhammer ℝ n).eval (-α) * ((n : ℝ) - α) =
      -α * (ascPochhammer ℝ n).eval (1 - α) := by
    have h2 := ascPochhammer_succ_eval_shift (-α) n
    simp only [ascPochhammer_succ_eval, neg_add_eq_sub] at h2; exact h2
  have hm_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpoch_c : (ascPochhammer ℝ n).eval (1 - α) ≠ 0 :=
    ascPochhammer_eval_ne_zero_local fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn_sub : (n : ℝ) - α ≠ 0 := by
    cases n with
    | zero => simp [hα0.ne']
    | succ k => push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  rw [eq_div_iff hn_sub]
  field_simp [hm_fac, hpoch_c]
  linear_combination hpoch_eq

private lemma hypergeom_neg_one_sub_ode_rhs {α y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hy : |y| < 1) :
    y * ((-α / (1 - α)) * ordinaryHypergeometric (1 - α) 2 (2 - α) y) -
      α * ordinaryHypergeometric (-α) 1 (1 - α) y = -α * (1 - y)⁻¹ := by
  have h1α : 0 < 1 - α := by linarith
  have hsum1 := hasSum_ordinaryHypergeometric (1 - α) 2 (2 -
    α) (by simpa [Real.norm_eq_abs] using hy)
  have hsum0 := hasSum_ordinaryHypergeometric (-α) 1 (1 - α) (by simpa [Real.norm_eq_abs] using hy)
  have hshift : HasSum (fun n : ℕ ↦
      if n = 0 then 0 else y * ((-α / (1 - α)) *
        (ordinaryHypergeometricCoefficient (1 - α) 2 (2 - α) (n - 1) * y ^ (n - 1))))
      (y * ((-α / (1 - α)) * ordinaryHypergeometric (1 - α) 2 (2 - α) y)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    exact (hsum1.mul_left (-α / (1 - α))).mul_left y
  have hterm : ∀ n : ℕ,
      (if n = 0 then 0 else y * ((-α / (1 - α)) *
        (ordinaryHypergeometricCoefficient (1 - α) 2 (2 - α) (n - 1) * y ^ (n - 1)))) -
        α * (ordinaryHypergeometricCoefficient (-α) 1 (1 - α) n * y ^ n) = -α * y ^ n := by
    intro n; rw [ordinaryHypergeometricCoefficient_neg_one_sub hα0 hα1 n]
    cases n with
    | zero => simp only [↓reduceIte, Nat.cast_zero, zero_sub, pow_zero,
      mul_one]; field_simp [hα0.ne']
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        ordinaryHypergeometricCoefficient]
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hpoch_2 : (ascPochhammer ℝ m).eval 2 = ((m + 1)! : ℝ) := by
        have h1 := ascPochhammer_succ_eval_shift 1 m
        rw [ascPochhammer_eval_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at h1; exact h1.symm
      have hpoch_rel : (1 - α) * (ascPochhammer ℝ m).eval (2 - α) =
          (ascPochhammer ℝ m).eval (1 - α) * (1 - α + (m : ℝ)) := by
        have h1 := ascPochhammer_succ_eval_shift (1 - α) m
        rw [show 1 - α + 1 = 2 - α by ring, ascPochhammer_succ_eval] at h1; exact h1.symm
      have hpoch_ne : (ascPochhammer ℝ m).eval (2 - α) ≠ 0 :=
        ascPochhammer_eval_ne_zero_local fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hfac_rel : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm1α_ne : ((m + 1 : ℕ) : ℝ) - α ≠ 0 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [hpoch_2, hfac_rel, pow_succ]
      set P1 : ℝ := (ascPochhammer ℝ m).eval (1 - α)
      set P2 : ℝ := (ascPochhammer ℝ m).eval (2 - α)
      field_simp [h1α.ne', hm_fac, hm1_ne, hpoch_ne, hm1α_ne]; push_cast
      linear_combination (y * y ^ m * ((m : ℝ) + 1)) * hpoch_rel
  exact (hshift.sub (hsum0.mul_left α)).unique
    (((hasSum_geometric_of_abs_lt_one hy).mul_left (-α)).congr_fun hterm)

/-- **Universally valid Pfaff-transformed hypergeometric closed form of
$J(u, \sigma, \alpha, \beta_1, \beta_2)$**: for all $0 < \alpha < 1$, $0 < \beta_1 \le \beta_2$,
$\sigma \ne 0$, and $u \ne 0$ (without requiring $2\beta_2 < \sigma^2 u^2$),
$J(u, \sigma, \alpha, \beta_1, \beta_2) = -\frac{1}{\alpha}\left[
(1 + \frac{\sigma^2 u^2}{2 \beta_2})^\alpha {}_2F_1(-\alpha, 1; 1 - \alpha;
\frac{2 \beta_2}{\sigma^2 u^2 + 2 \beta_2}) -
(1 + \frac{\sigma^2 u^2}{2 \beta_1})^\alpha {}_2F_1(-\alpha, 1; 1 - \alpha;
\frac{2 \beta_1}{\sigma^2 u^2 + 2 \beta_1})\right]$. -/
theorem ouSNTSIntegralJ_eq_pfaff_hypergeometric {u σ α β₁ β₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hσ : σ ≠ 0) (hu : u ≠ 0) :
    ouSNTSIntegralJ u σ α β₁ β₂ =
      -(1 / α) *
        ((1 + σ ^ 2 * u ^ 2 / (2 * β₂)) ^ α *
          ordinaryHypergeometric (-α) 1 (1 - α) (2 * β₂ / (σ ^ 2 * u ^ 2 + 2 * β₂)) -
        (1 + σ ^ 2 * u ^ 2 / (2 * β₁)) ^ α *
          ordinaryHypergeometric (-α) 1 (1 - α) (2 * β₁ / (σ ^ 2 * u ^ 2 + 2 * β₁))) := by
  let A : ℝ := σ ^ 2 * u ^ 2 / 2
  have hA : 0 < A := by dsimp [A]; positivity
  let h (y : ℝ) : ℝ := ordinaryHypergeometric (-α) 1 (1 - α) y
  let F (z : ℝ) : ℝ := -(1 / α) * (1 + A / z) ^ α * h (z / (z + A))
  have hd : ∀ z ∈ uIcc β₁ β₂, HasDerivAt F (z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α) z := by
    intro z hz; rw [uIcc_of_le hβ₁₂] at hz
    have hz0 : 0 < z := hβ₁.trans_le hz.1
    have hzA : 0 < z + A := add_pos hz0 hA
    have h1Az : 0 < 1 + A / z := by positivity
    have hy_abs : |z / (z + A)| < 1 := by
      rw [abs_of_pos (div_pos hz0 hzA), div_lt_one hzA]; exact lt_add_of_pos_right z hA
    have h1 : HasDerivAt (fun w : ℝ ↦ -(1 / α) * (1 + A / w) ^ α)
        ((1 + A / z) ^ (α - 1) * (A / z ^ 2)) z := by
      have hd_in : HasDerivAt (fun w : ℝ ↦ 1 + A / w) (-A / z ^ 2) z :=
        ((hasDerivAt_const z (1 : ℝ)).add
          ((hasDerivAt_const z A).div (hasDerivAt_id' z) hz0.ne')).congr_deriv (by ring)
      refine (((Real.hasDerivAt_rpow_const (Or.inl h1Az.ne')).comp z hd_in).const_mul
        (-(1 / α))).congr_deriv ?_; field_simp [hα0.ne', hz0.ne']
    have h2 : HasDerivAt (fun w : ℝ ↦ h (w / (w + A)))
        (((-α / (1 - α)) * ordinaryHypergeometric (1 - α) 2 (2 - α) (z / (z + A))) *
          (A / (z + A) ^ 2)) z := by
      have hc : ∀ n : ℕ, (1 - α) + (n : ℝ) ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd_hg : HasDerivAt h
          ((-α / (1 - α)) * ordinaryHypergeometric (1 - α) 2 (2 - α) (z / (z + A)))
          (z / (z + A)) :=
        (hasDerivAt_ordinaryHypergeometric (-α) 1 hc
          (by rw [Real.norm_eq_abs]; exact hy_abs)).congr_deriv
          (by rw [show -α + 1 = 1 - α by ring, show (1 : ℝ) + 1 = 2 by ring,
            show 1 - α + 1 = 2 - α by ring]; ring)
      exact hd_hg.comp z
        (((hasDerivAt_id' z).div ((hasDerivAt_id' z).add_const A) hzA.ne').congr_deriv (by ring))
    refine (h1.mul h2).congr_deriv ?_; dsimp only [h]
    have hpow_rel : (1 + A / z) ^ (α - 1) = (1 + A / z) ^ α * (z / (z + A)) := by
      rw [show α - 1 = α + (-1) by ring, Real.rpow_add h1Az, Real.rpow_neg_one,
        show (1 + A / z)⁻¹ = z / (z + A) by field_simp [hz0.ne', hzA.ne']]
    have h1y : (1 - z / (z + A))⁻¹ = (z + A) / A := by field_simp [hzA.ne', hA.ne']; ring
    have hcomb : ((1 + A / z) ^ (α - 1) * (A / z ^ 2)) *
          ordinaryHypergeometric (-α) 1 (1 - α) (z / (z + A)) +
        -(1 / α) * (1 + A / z) ^ α *
          ((-α / (1 - α) * ordinaryHypergeometric (1 - α) 2 (2 - α) (z / (z + A))) *
            (A / (z + A) ^ 2)) =
        -(1 / α) * (1 + A / z) ^ α * (A / (z * (z + A))) *
          ((z / (z + A)) *
            (-α / (1 - α) * ordinaryHypergeometric (1 - α) 2 (2 - α) (z / (z + A))) -
            α * ordinaryHypergeometric (-α) 1 (1 - α) (z / (z + A))) := by
      rw [hpow_rel]; field_simp [hα0.ne', hz0.ne', hzA.ne']; ring
    rw [hcomb, hypergeom_neg_one_sub_ode_rhs hα0 hα1 hy_abs, h1y]
    have hrpow_z : (1 + A / z) ^ α * z⁻¹ = z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α := by
      rw [show 1 + A / z = z⁻¹ * (z + σ ^ 2 * u ^ 2 / 2) by dsimp only [A]; field_simp [hz0.ne'],
        Real.mul_rpow (inv_nonneg.mpr hz0.le) (by positivity), Real.inv_rpow hz0.le,
        ← Real.rpow_neg hz0.le, show z ^ (-α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α * z⁻¹ =
          (z ^ (-α) * z⁻¹) * (z + σ ^ 2 * u ^ 2 / 2) ^ α by ring,
        ← Real.rpow_neg_one z, ← Real.rpow_add hz0, show (-1 : ℝ) - α = -α + -1 by ring]
    rw [← hrpow_z]; field_simp [hα0.ne', hA.ne', hz0.ne', hzA.ne']
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (-1 - α) * (z + σ ^ 2 * u ^ 2 / 2) ^ α)
      (uIcc β₁ β₂) := by
    rw [uIcc_of_le hβ₁₂]
    exact (continuousOn_id.rpow_const fun z (hz : z ∈ Icc β₁ β₂) ↦
      Or.inl (hβ₁.trans_le hz.1).ne').mul
      ((continuousOn_id.add continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα0.le)
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂
  rw [ouSNTSIntegralJ_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  dsimp only [F, h, A]
  rw [show (σ ^ 2 * u ^ 2 / 2) / β₂ = σ ^ 2 * u ^ 2 / (2 * β₂) by ring,
    show β₂ / (β₂ + σ ^ 2 * u ^ 2 / 2) = 2 * β₂ / (σ ^ 2 * u ^ 2 + 2 * β₂) by
      have : σ ^ 2 * u ^ 2 + 2 * β₂ ≠ 0 := by positivity
      field_simp [this]; ring,
    show (σ ^ 2 * u ^ 2 / 2) / β₁ = σ ^ 2 * u ^ 2 / (2 * β₁) by ring,
    show β₁ / (β₁ + σ ^ 2 * u ^ 2 / 2) = 2 * β₁ / (σ ^ 2 * u ^ 2 + 2 * β₁) by
      have : σ ^ 2 * u ^ 2 + 2 * β₁ ≠ 0 := by positivity
      field_simp [this]; ring]
  ring

private lemma integral_z_neg_three_halves_sqrt_add {A β₁ β₂ : ℝ} (hA : 0 ≤ A)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) :
    (∫ z in β₁..β₂, z ^ (-1 - (1 / 2 : ℝ)) * (z + A) ^ (1 / 2 : ℝ)) =
      2 * (Real.log (Real.sqrt β₂ + Real.sqrt (β₂ + A)) - Real.sqrt (1 + A / β₂)) -
        2 * (Real.log (Real.sqrt β₁ + Real.sqrt (β₁ + A)) - Real.sqrt (1 + A / β₁)) := by
  let F (z : ℝ) : ℝ := 2 * (Real.log (Real.sqrt z + Real.sqrt (z + A)) - Real.sqrt (1 + A / z))
  have hd : ∀ z ∈ uIcc β₁ β₂, HasDerivAt F (z ^ (-1 - (1 / 2 : ℝ)) * (z + A) ^ (1 / 2 : ℝ)) z := by
    intro z hz; rw [uIcc_of_le hβ₁₂] at hz
    have hz0 : 0 < z := hβ₁.trans_le hz.1
    have hzA : 0 < z + A := by linarith
    have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
    have hsqzA : 0 < Real.sqrt (z + A) := Real.sqrt_pos.mpr hzA
    have hd_sq2 : HasDerivAt (fun w : ℝ ↦ Real.sqrt (w + A)) (1 / (2 * Real.sqrt (z + A))) z :=
      ((Real.hasDerivAt_sqrt hzA.ne').comp z ((hasDerivAt_id' z).add_const A)).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun w : ℝ ↦ Real.log (Real.sqrt w + Real.sqrt (w + A)))
        (1 / (2 * Real.sqrt z * Real.sqrt (z + A))) z := by
      have hsum_pos : 0 < Real.sqrt z + Real.sqrt (z + A) := add_pos hsqz hsqzA
      refine (((Real.hasDerivAt_sqrt hz0.ne').add hd_sq2).log hsum_pos.ne').congr_deriv ?_
      change ((1 / (2 * Real.sqrt z) + 1 / (2 * Real.sqrt (z + A))) /
          (Real.sqrt z + Real.sqrt (z + A))) = 1 / (2 * Real.sqrt z * Real.sqrt (z + A))
      field_simp [hsum_pos.ne', hsqz.ne', hsqzA.ne']; ring
    have hd_rem : HasDerivAt (fun w : ℝ ↦ Real.sqrt (1 + A / w))
        ((1 / (2 * Real.sqrt (1 + A / z))) * (-A / z ^ 2)) z := by
      have hd_in : HasDerivAt (fun w : ℝ ↦ 1 + A / w) (-A / z ^ 2) z :=
        ((hasDerivAt_const z (1 : ℝ)).add
          ((hasDerivAt_const z A).div (hasDerivAt_id' z) hz0.ne')).congr_deriv (by ring)
      exact ((Real.hasDerivAt_sqrt (by positivity)).scomp z hd_in).congr_deriv
        (by simp [smul_eq_mul]; ring)
    refine ((hd_log.sub hd_rem).const_mul 2).congr_deriv ?_
    have hrem_simp : (1 / (2 * Real.sqrt (1 + A / z))) * (-A / z ^ 2) =
        -(A * Real.sqrt z / (2 * z ^ 2 * Real.sqrt (z + A))) := by
      rw [show 1 + A / z = (z + A) / z by field_simp [hz0.ne'], Real.sqrt_div hzA.le z]
      field_simp [hz0.ne', hsqz.ne', hsqzA.ne']
    have hrpow_z : z ^ (-1 - (1 / 2 : ℝ)) = 1 / (z * Real.sqrt z) := by
      rw [show (-1 : ℝ) - 1 / 2 = -1 + -(1 / 2) by ring, Real.rpow_add hz0, Real.rpow_neg_one,
        Real.rpow_neg hz0.le, ← Real.sqrt_eq_rpow]; field_simp [hz0.ne', hsqz.ne']
    rw [hrem_simp, hrpow_z, ← Real.sqrt_eq_rpow]
    have hsqz2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0.le
    have hsqzA2 : Real.sqrt (z + A) ^ 2 = z + A := Real.sq_sqrt hzA.le
    field_simp [hz0.ne', hsqz.ne', hsqzA.ne']; rw [hsqz2, hsqzA2]; ring
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (-1 - (1 / 2 : ℝ)) * (z + A) ^ (1 / 2 : ℝ))
      (uIcc β₁ β₂) := by
    rw [uIcc_of_le hβ₁₂]
    exact (continuousOn_id.rpow_const fun z (hz : z ∈ Icc β₁ β₂) ↦
      Or.inl (hβ₁.trans_le hz.1).ne').mul
      ((continuousOn_id.add continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

/-- **Universally valid elementary closed form of $J(u, \sigma, 1/2, \beta_1, \beta_2)$**: for all
$u, \sigma \in \mathbb{R}$ (including $\sigma u = 0$ and $2\beta_2 \ge \sigma^2 u^2$) and
$0 < \beta_1 \le \beta_2$,
$J(u, \sigma, 1/2, \beta_1, \beta_2) =
2\left(\log\left(\sqrt{\beta_2} + \sqrt{\beta_2 + \frac{\sigma^2 u^2}{2}}\right) -
\sqrt{1 + \frac{\sigma^2 u^2}{2\beta_2}}\right) -
2\left(\log\left(\sqrt{\beta_1} + \sqrt{\beta_1 + \frac{\sigma^2 u^2}{2}}\right) -
\sqrt{1 + \frac{\sigma^2 u^2}{2\beta_1}}\right)$. -/
theorem ouSNTSIntegralJ_half_eq {u σ β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) :
    ouSNTSIntegralJ u σ (1 / 2) β₁ β₂ =
      2 * (Real.log (Real.sqrt β₂ + Real.sqrt (β₂ + σ ^ 2 * u ^ 2 / 2)) -
            Real.sqrt (1 + σ ^ 2 * u ^ 2 / (2 * β₂))) -
        2 * (Real.log (Real.sqrt β₁ + Real.sqrt (β₁ + σ ^ 2 * u ^ 2 / 2)) -
            Real.sqrt (1 + σ ^ 2 * u ^ 2 / (2 * β₁))) := by
  rw [ouSNTSIntegralJ_def, integral_z_neg_three_halves_sqrt_add (by positivity) hβ₁ hβ₁₂,
    show (σ ^ 2 * u ^ 2 / 2) / β₂ = σ ^ 2 * u ^ 2 / (2 * β₂) by ring,
    show (σ ^ 2 * u ^ 2 / 2) / β₁ = σ ^ 2 * u ^ 2 / (2 * β₁) by ring]

private lemma arsinh_sqrt_two_mul_div_abs {u σ β : ℝ} (hβ : 0 < β) (hσ : σ ≠ 0) (hu : u ≠ 0) :
    Real.arsinh (Real.sqrt (2 * β) / |σ * u|) =
      Real.log (Real.sqrt β + Real.sqrt (β + σ ^ 2 * u ^ 2 / 2)) +
        Real.log (Real.sqrt 2 / |σ * u|) := by
  set c : ℝ := |σ * u|
  have hc : 0 < c := abs_pos.mpr (mul_ne_zero hσ hu)
  have hc2 : c ^ 2 = σ ^ 2 * u ^ 2 := by dsimp only [c]; rw [sq_abs]; ring
  rw [← Real.log_exp (Real.arsinh _), Real.exp_arsinh, add_comm (1 : ℝ)]
  have hsq : Real.sqrt ((Real.sqrt (2 * β) / c) ^ 2 + 1) =
      Real.sqrt 2 * Real.sqrt (β + σ ^ 2 * u ^ 2 / 2) / c := by
    have h1 : (Real.sqrt (2 * β) / c) ^ 2 + 1 = (2 * (β + σ ^ 2 * u ^ 2 / 2)) / c ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), hc2]; field_simp [hc.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le, Real.sqrt_mul (by positivity)]
  rw [hsq, Real.sqrt_mul (by positivity),
    show Real.sqrt 2 * Real.sqrt β / c + Real.sqrt 2 * Real.sqrt (β + σ ^ 2 * u ^ 2 / 2) / c =
      (Real.sqrt β + Real.sqrt (β + σ ^ 2 * u ^ 2 / 2)) * (Real.sqrt 2 / c) by ring,
    Real.log_mul (by positivity) (by positivity)]

/-- **Universally valid $\mathrm{arsinh}$ closed form of $J(u, \sigma, 1/2, \beta_1, \beta_2)$ for
non-zero $\sigma u$**: for all $\sigma \ne 0$, $u \ne 0$, and $0 < \beta_1 \le \beta_2$
(without requiring $2\beta_2 < \sigma^2 u^2$),
$J(u, \sigma, 1/2, \beta_1, \beta_2) =
2\left(\mathrm{arsinh}\left(\frac{\sqrt{2\beta_2}}{|\sigma u|}\right) -
\sqrt{1 + \frac{\sigma^2 u^2}{2\beta_2}}\right) -
2\left(\mathrm{arsinh}\left(\frac{\sqrt{2\beta_1}}{|\sigma u|}\right) -
\sqrt{1 + \frac{\sigma^2 u^2}{2\beta_1}}\right)$. -/
theorem ouSNTSIntegralJ_half_eq_of_ne_zero {u σ β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hσ : σ ≠ 0) (hu : u ≠ 0) :
    ouSNTSIntegralJ u σ (1 / 2) β₁ β₂ =
      2 * (Real.arsinh (Real.sqrt (2 * β₂) / |σ * u|) -
            Real.sqrt (1 + σ ^ 2 * u ^ 2 / (2 * β₂))) -
        2 * (Real.arsinh (Real.sqrt (2 * β₁) / |σ * u|) -
            Real.sqrt (1 + σ ^ 2 * u ^ 2 / (2 * β₁))) := by
  rw [ouSNTSIntegralJ_half_eq hβ₁ hβ₁₂,
    arsinh_sqrt_two_mul_div_abs (hβ₁.trans_le hβ₁₂) hσ hu,
    arsinh_sqrt_two_mul_div_abs hβ₁ hσ hu]; ring

/-- **Universally valid Proposition 3.2 form of $J(u, \sigma, 1/2, \beta_1, \beta_2)$**: for all
$\sigma \ne 0$, $u \ne 0$, and $0 < \beta_1 \le \beta_2$ (extending
`ouSNTSIntegralJ_eq_hypergeometric` and `hypergeometric_neg_half_eq` beyond
$2\beta_2 < \sigma^2 u^2$),
$J(u, \sigma, 1/2, \beta_1, \beta_2) = -2\left[
\left(\frac{\sigma^2 u^2}{2\beta_2}\right)^{1/2}
\left(\sqrt{\frac{2\beta_2}{\sigma^2 u^2} + 1} -
\sqrt{\frac{2\beta_2}{\sigma^2 u^2}}\,\mathrm{arsinh}\!\left(\sqrt{\frac{2\beta_2}{\sigma^2 u^2}}
\right)\right) -
\left(\frac{\sigma^2 u^2}{2\beta_1}\right)^{1/2}
\left(\sqrt{\frac{2\beta_1}{\sigma^2 u^2} + 1} -
\sqrt{\frac{2\beta_1}{\sigma^2 u^2}}\,\mathrm{arsinh}\!\left(\sqrt{\frac{2\beta_1}{\sigma^2 u^2}}
\right)\right)\right]$. -/
theorem ouSNTSIntegralJ_half_eq_prop32 {u σ β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hσ : σ ≠ 0) (hu : u ≠ 0) :
    ouSNTSIntegralJ u σ (1 / 2) β₁ β₂ =
      -2 * ((σ ^ 2 * u ^ 2 / (2 * β₂)) ^ (1 / 2 : ℝ) *
              (Real.sqrt (2 * β₂ / (σ ^ 2 * u ^ 2) + 1) -
                Real.sqrt (2 * β₂ / (σ ^ 2 * u ^ 2)) *
                  Real.arsinh (Real.sqrt (2 * β₂ / (σ ^ 2 * u ^ 2)))) -
            (σ ^ 2 * u ^ 2 / (2 * β₁)) ^ (1 / 2 : ℝ) *
              (Real.sqrt (2 * β₁ / (σ ^ 2 * u ^ 2) + 1) -
                Real.sqrt (2 * β₁ / (σ ^ 2 * u ^ 2)) *
                  Real.arsinh (Real.sqrt (2 * β₁ / (σ ^ 2 * u ^ 2))))) := by
  have hterm (β : ℝ) (hβ : 0 < β) :
      (σ ^ 2 * u ^ 2 / (2 * β)) ^ (1 / 2 : ℝ) *
          (Real.sqrt (2 * β / (σ ^ 2 * u ^ 2) + 1) -
            Real.sqrt (2 * β / (σ ^ 2 * u ^ 2)) *
              Real.arsinh (Real.sqrt (2 * β / (σ ^ 2 * u ^ 2)))) =
        Real.sqrt (1 + σ ^ 2 * u ^ 2 / (2 * β)) -
          Real.arsinh (Real.sqrt (2 * β) / |σ * u|) := by
    set c : ℝ := |σ * u|
    have hc : 0 < c := abs_pos.mpr (mul_ne_zero hσ hu)
    have hc2 : c ^ 2 = σ ^ 2 * u ^ 2 := by dsimp only [c]; rw [sq_abs]; ring
    rw [show Real.sqrt (2 * β / (σ ^ 2 * u ^ 2)) = Real.sqrt (2 * β) / c by
        rw [← hc2, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le],
      show (σ ^ 2 * u ^ 2 / (2 * β)) ^ (1 / 2 : ℝ) = c / Real.sqrt (2 * β) by
        rw [← Real.sqrt_eq_rpow, ← hc2, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le],
      show Real.sqrt (2 * β / (σ ^ 2 * u ^ 2) + 1) = Real.sqrt (2 * β + c ^ 2) / c by
        rw [show 2 * β / (σ ^ 2 * u ^ 2) + 1 =
          (2 * β + c ^ 2) / c ^ 2 by rw [← hc2]; field_simp [hc.ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq hc.le],
      show Real.sqrt (1 + σ ^ 2 * u ^ 2 / (2 * β)) =
          Real.sqrt (2 * β + c ^ 2) / Real.sqrt (2 * β) by
        rw [show 1 + σ ^ 2 * u ^ 2 / (2 * β) = (2 * β + c ^ 2) / (2 * β) by
            rw [← hc2]; field_simp [hβ.ne'], Real.sqrt_div (by positivity)]]
    have h2β_ne : Real.sqrt (2 * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hc.ne', h2β_ne]
  rw [ouSNTSIntegralJ_half_eq_of_ne_zero hβ₁ hβ₁₂ hσ hu,
    hterm β₂ (hβ₁.trans_le hβ₁₂), hterm β₁ hβ₁]; ring

end CharacteristicExponentIntegral

/-! ### 2. Cumulant Generating Function Integral $\tilde{J}(s, \sigma, \alpha, \beta_1, \beta_2)$ -/

section CumulantGeneratingFunction

/-- Integral $\tilde{J}(s, \sigma, \alpha, \beta_1, \beta_2) =
\int_{\beta_1}^{\beta_2} z^{-1-\alpha}(z - \frac{\sigma^2 s^2}{2})^\alpha\,dz$. -/
def ouSNTSIntegralJTilde (s σ α β₁ β₂ : ℝ) : ℝ :=
  ∫ z in β₁..β₂, z ^ (-1 - α) * (z - σ ^ 2 * s ^ 2 / 2) ^ α

/-- Defining equation for `ouSNTSIntegralJTilde`. -/
theorem ouSNTSIntegralJTilde_def (s σ α β₁ β₂ : ℝ) :
    ouSNTSIntegralJTilde s σ α β₁ β₂ =
      ∫ z in β₁..β₂, z ^ (-1 - α) * (z - σ ^ 2 * s ^ 2 / 2) ^ α := by rfl

/-- **Cumulant generating function of `ouSNTSIntegral` via $\tilde{J}$
(`Corollary \ref{corr:mgf:ou:sncts}`, Eq. `\label{eq:mgf:ou:sncts}`)**: for $b > 0$,
$0 < \alpha < 1$, $\nu > 0$, $t \ge 0$, and $\frac{1}{2}\sigma^2 s^2 < \frac{1 - \alpha}{\nu}$,
$m_{Z_Y}(s, t) = -\frac{c \beta^\alpha \Gamma(1 - \alpha)}{2 \alpha b}
\left[\tilde{J}(s, \sigma, \alpha, \beta, \beta / \omega) + \log \omega\right]$
where $\omega = e^{-2bt}$, $\beta = (1 - \alpha)/\nu$, and
$c = \beta^{1 - \alpha} / \Gamma(1 - \alpha)$. -/
theorem cgf_ouSNTSIntegral_eq_jTilde {b σ α ν t s : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s =
      -(c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        (ouSNTSIntegralJTilde s σ α β (β / ω) + Real.log ω) := by
  intro ω β c
  let mu : ℝ := σ ^ 2 * s ^ 2 / 2
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1ω : 1 ≤ 1 / ω := (one_le_div hω0).mpr hω1
  have hβ_le : β ≤ β / ω := (le_div_iff₀ hω0).mpr (by nlinarith)
  have hmu_lt : mu < β := hs
  rw [cgf_ouSNTSIntegral hb hα0 hα1 hν ht hs]
  have hcongr_r : ∀ r ∈ uIcc (0 : ℝ) t,
      ((1 - α) / (α * ν)) *
        (1 - (1 - ν * (mu * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α) =
      ((c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        ((1 - (1 - mu / (β * Real.exp (2 * b * r))) ^ α) / Real.exp (2 * b * r))) *
        (2 * b * Real.exp (2 * b * r)) := by
    intro r _; have hexp_pos : 0 < Real.exp (2 * b * r) := Real.exp_pos _
    rw [show c * β ^ α * Real.Gamma (1 - α) = β by
        dsimp only [c]; field_simp [hΓ.ne']; rw [← Real.rpow_add hβ]; simp,
      show Real.exp (-(2 * b) * r) = (Real.exp (2 * b * r))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
      show ν * (mu * (Real.exp (2 * b * r))⁻¹) / (1 - α) = mu / (β * Real.exp (2 * b * r)) by
        dsimp only [β]; field_simp [h1α.ne', hν.ne', hexp_pos.ne']]
    dsimp only [β]; field_simp [hα0.ne', hν.ne', hb.ne', hexp_pos.ne']
  rw [show (∫ r in (0 : ℝ)..t,
        ((1 - α) / (α * ν)) *
          (1 - (1 - ν * (σ ^ 2 * s ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α)) =
      ∫ r in (0 : ℝ)..t,
        ((1 - α) / (α * ν)) *
          (1 - (1 - ν * (mu * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α) from rfl,
    intervalIntegral.integral_congr hcongr_r]
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := fun r : ℝ ↦ Real.exp (2 * b * r)) (f' := fun r : ℝ ↦ 2 * b * Real.exp (2 * b * r))
    (g := fun v : ℝ ↦ (c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
      ((1 - (1 - mu / (β * v)) ^ α) / v)) (a := 0) (b := t)
    (fun r _ ↦ (((hasDerivAt_id' r).const_mul (2 * b)).exp.congr_deriv (by ring)))
    ((by fun_prop : Continuous fun r : ℝ ↦ 2 * b * Real.exp (2 * b * r)).continuousOn)
    (by
      refine ContinuousOn.const_mul (ContinuousOn.div ?_ continuousOn_id fun v hv ↦ ?_) _
      · refine continuousOn_const.sub (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hα0.le)
        refine continuousOn_const.sub (continuousOn_const.div
          (continuousOn_const.mul continuousOn_id) fun v hv ↦ ?_)
        rcases hv with ⟨r, _, rfl⟩; exact (mul_pos hβ (Real.exp_pos _)).ne'
      · rcases hv with ⟨r, _, rfl⟩; exact (Real.exp_pos _).ne')
  rw [show Real.exp (2 * b * 0) = 1 by simp,
    show Real.exp (2 * b * t) =
      1 / ω by dsimp only [ω]; rw [one_div, ← Real.exp_neg]; congr 1; ring,
    intervalIntegral.integral_const_mul] at hcomp
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp]
  have hcomp2 := intervalIntegral.integral_comp_mul_left
    (f := fun z : ℝ ↦ z⁻¹ - z ^ (-1 - α) * (z - mu) ^ α) (c := β) (a := 1) (b := 1 / ω) hβ.ne'
  rw [smul_eq_mul, mul_one, show β * (1 / ω) = β / ω by ring] at hcomp2
  have hcongr_v : EqOn (fun v : ℝ ↦ (1 - (1 - mu / (β * v)) ^ α) / v)
      (fun v : ℝ ↦ β * ((β * v)⁻¹ - (β * v) ^ (-1 - α) * (β * v - mu) ^ α))
      (uIcc 1 (1 / ω)) := by
    intro v hv; rw [uIcc_of_le h1ω] at hv
    have hv0 : 0 < v := zero_lt_one.trans_le hv.1
    have hbv0 : 0 < β * v := mul_pos hβ hv0
    have hbv_gt : mu < β * v := by nlinarith [hmu_lt, hv.1]
    have hrpow_split : (β * v) ^ (-1 - α) = (β * v)⁻¹ * (β * v) ^ (-α) := by
      rw [show (-1 : ℝ) - α = -1 + (-α) by ring, Real.rpow_add hbv0, Real.rpow_neg_one]
    have harg_eq : (1 - mu / (β * v)) ^ α = (β * v) ^ (-α) * (β * v - mu) ^ α := by
      rw [show 1 - mu / (β * v) = (β * v)⁻¹ * (β * v - mu) by field_simp [hbv0.ne'],
        Real.mul_rpow (inv_nonneg.mpr hbv0.le) (sub_nonneg.mpr hbv_gt.le),
        Real.inv_rpow hbv0.le, ← Real.rpow_neg hbv0.le]
    dsimp only; rw [harg_eq, hrpow_split]; field_simp [hβ.ne', hv0.ne']
  have hint1 : IntervalIntegrable (fun z : ℝ ↦ z⁻¹) volume β (β / ω) :=
    (continuousOn_id.inv₀ fun z (hz : z ∈ Icc β (β / ω)) ↦
      (hβ.trans_le hz.1).ne').intervalIntegrable_of_Icc hβ_le
  have hint2 : IntervalIntegrable (fun z : ℝ ↦ z ^ (-1 - α) * (z - mu) ^ α)
      volume β (β / ω) :=
    ((continuousOn_id.rpow_const fun z (hz : z ∈ Icc β (β / ω)) ↦
        Or.inl (hβ.trans_le hz.1).ne').mul
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα0.le)
    ).intervalIntegrable_of_Icc hβ_le
  rw [intervalIntegral.integral_congr hcongr_v, intervalIntegral.integral_const_mul, hcomp2,
    ← mul_assoc β β⁻¹, mul_inv_cancel₀ hβ.ne', one_mul,
    intervalIntegral.integral_sub hint1 hint2,
    integral_inv_of_pos hβ (div_pos hβ hω0), div_div_cancel_left₀ hβ.ne', Real.log_inv,
    ouSNTSIntegralJTilde_def]
  dsimp only [mu]; ring

/-- **Moment generating function of `ouSNTSIntegral` via $\tilde{J}$**:
for $b > 0$, $0 < \alpha < 1$, $\nu > 0$, $t \ge 0$, and
$\frac{1}{2}\sigma^2 s^2 < \frac{1 - \alpha}{\nu}$,
$\mathbb{E}[e^{s Z_Y(t)}] = \exp\left(-\frac{c \beta^\alpha \Gamma(1 - \alpha)}{2 \alpha b}
[\tilde{J}(s, \sigma, \alpha, \beta, \beta / \omega) + \log \omega]\right)$. -/
theorem mgf_ouSNTSIntegral_eq_jTilde {b σ α ν t s : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    let ω : ℝ := Real.exp (-2 * b * t)
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    mgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s =
      Real.exp (-(c * β ^ α * Real.Gamma (1 - α) / (2 * α * b)) *
        (ouSNTSIntegralJTilde s σ α β (β / ω) + Real.log ω)) := by
  intro ω β c
  rw [mgf_ouSNTSIntegral hb hα0 hα1 hν ht hs, ← cgf_ouSNTSIntegral hb hα0 hα1 hν ht hs,
    cgf_ouSNTSIntegral_eq_jTilde hb hα0 hα1 hν ht hs]

private lemma hypergeometric_one_alpha_add_one_eq_integral {α u : ℝ} (hα0 : 0 < α)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (u ^ (α + 1) / (α + 1)) * ordinaryHypergeometric 1 (α + 1) (α + 2) u =
      ∫ y in (0 : ℝ)..u, y ^ α * (1 - y)⁻¹ := by
  have hα1_pos : 0 < α + 1 := by linarith
  have hu_abs : |u| < 1 := by rw [abs_of_pos hu0]; exact hu1
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral (a := α + 1) (1 : ℝ) (c := α + 2)
    (x := u) hα1_pos (by linarith) hu_abs
  have hG : Real.Gamma (α + 2) / (Real.Gamma (α + 1) * Real.Gamma (α + 2 - (α + 1))) = α + 1 := by
    have h1 : α + 2 = (α + 1) + 1 := by ring
    have h2 : α + 2 - (α + 1) = 1 := by ring
    rw [h2, h1, Real.Gamma_add_one hα1_pos.ne', Real.Gamma_one, mul_one,
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hα1_pos).ne']
  have hmul : (u ^ (α + 1) / (α + 1)) *
      ((α + 1) * ∫ t in (0 : ℝ)..1,
        t ^ (α + 1 - 1) * (1 - t) ^ (α + 2 - (α + 1) - 1) * (1 - u * t) ^ (-1 : ℝ)) =
      u ^ (α + 1) * ∫ t in (0 : ℝ)..1,
        t ^ (α + 1 - 1) * (1 - t) ^ (α + 2 - (α + 1) - 1) * (1 - u * t) ^ (-1 : ℝ) := by
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc _ (α + 1), inv_mul_cancel₀ hα1_pos.ne', one_mul]
  rw [ordinaryHypergeometric_symm 1 (α + 1) (α + 2) u, heuler, hG, hmul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun y : ℝ ↦ y ^ α * (1 - y)⁻¹) (c := u) (a := 0) (b := 1) hu0.ne'
  rw [smul_eq_mul, mul_zero, mul_one] at hcomp
  have hcongr : EqOn
      (fun t : ℝ ↦ t ^ (α + 1 - 1) * (1 - t) ^ (α + 2 - (α + 1) - 1) * (1 - u * t) ^ (-1 : ℝ))
      (fun t : ℝ ↦ u ^ (-α) * ((u * t) ^ α * (1 - u * t)⁻¹)) (uIcc 0 1) := by
    intro t ht; rw [uIcc_of_le zero_le_one] at ht
    have hsub1 : α + 1 - 1 = α := by ring
    have hsub2 : α + 2 - (α + 1) - 1 = 0 := by ring
    dsimp only
    rw [hsub1, hsub2, Real.rpow_zero, mul_one, Real.rpow_neg_one,
      Real.mul_rpow hu0.le ht.1, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hu0, neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hcomp,
    ← mul_assoc, ← mul_assoc, Real.rpow_add hu0 α 1, Real.rpow_one]
  have hcancel : u ^ α * u * u ^ (-α) * u⁻¹ = 1 := by
    have h1 : u ^ α * u ^ (-α) = 1 := by
      rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
    calc u ^ α * u * u ^ (-α) * u⁻¹ = (u ^ α * u ^ (-α)) * (u * u⁻¹) := by ring
      _ = 1 := by rw [h1, mul_inv_cancel₀ hu0.ne', mul_one]
  rw [hcancel, one_mul]

/-- **Convergent hypergeometric closed form of $\tilde{J}(s, \sigma, \alpha, \beta_1, \beta_2)$
(`Corollary \ref{corr:mgf:ou:sncts}`, repairing `\label{eq:I_tilde}`)**: for $0 < \alpha$,
$0 < \beta_1 \le \beta_2$, and $0 < \frac{1}{2}\sigma^2 s^2 < \beta_1$,
$\tilde{J}(s, \sigma, \alpha, \beta_1, \beta_2) =
\frac{(1 - \frac{\sigma^2 s^2}{2 \beta_2})^{\alpha + 1}}{\alpha + 1}
{}_2F_1(1, \alpha + 1; \alpha + 2; 1 - \frac{\sigma^2 s^2}{2 \beta_2}) -
\frac{(1 - \frac{\sigma^2 s^2}{2 \beta_1})^{\alpha + 1}}{\alpha + 1}
{}_2F_1(1, \alpha + 1; \alpha + 2; 1 - \frac{\sigma^2 s^2}{2 \beta_1})$. -/
theorem ouSNTSIntegralJTilde_eq_hypergeometric {s σ α β₁ β₂ : ℝ} (hα0 : 0 < α)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hs0 : 0 < σ ^ 2 * s ^ 2 / 2)
    (hs1 : σ ^ 2 * s ^ 2 / 2 < β₁) :
    ouSNTSIntegralJTilde s σ α β₁ β₂ =
      ((1 - σ ^ 2 * s ^ 2 / (2 * β₂)) ^ (α + 1) / (α + 1)) *
        ordinaryHypergeometric 1 (α + 1) (α + 2) (1 - σ ^ 2 * s ^ 2 / (2 * β₂)) -
      ((1 - σ ^ 2 * s ^ 2 / (2 * β₁)) ^ (α + 1) / (α + 1)) *
        ordinaryHypergeometric 1 (α + 1) (α + 2) (1 - σ ^ 2 * s ^ 2 / (2 * β₁)) := by
  let a : ℝ := σ ^ 2 * s ^ 2 / 2
  have ha0 : 0 < a := hs0; have ha1 : a < β₁ := hs1
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂; have ha2 : a < β₂ := ha1.trans_le hβ₁₂
  let u₁ : ℝ := 1 - σ ^ 2 * s ^ 2 / (2 * β₁); let u₂ : ℝ := 1 - σ ^ 2 * s ^ 2 / (2 * β₂)
  have hu₁_eq : u₁ = 1 - a / β₁ := by dsimp [u₁, a]; ring
  have hu₂_eq : u₂ = 1 - a / β₂ := by dsimp [u₂, a]; ring
  have hu₁0 : 0 < u₁ := by rw [hu₁_eq, sub_pos, div_lt_one hβ₁]; exact ha1
  have hu₁1 : u₁ < 1 := by rw [hu₁_eq]; linarith [div_pos ha0 hβ₁]
  have hu₂0 : 0 < u₂ := by rw [hu₂_eq, sub_pos, div_lt_one hβ₂]; exact ha2
  have hu₂1 : u₂ < 1 := by rw [hu₂_eq]; linarith [div_pos ha0 hβ₂]
  have hu₁₂ : u₁ ≤ u₂ := by rw [hu₁_eq, hu₂_eq]; gcongr
  rw [hypergeometric_one_alpha_add_one_eq_integral hα0 hu₂0 hu₂1,
    hypergeometric_one_alpha_add_one_eq_integral hα0 hu₁0 hu₁1]
  have hcont_y : ContinuousOn (fun y : ℝ ↦ y ^ α * (1 - y)⁻¹) (Icc 0 u₂) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le).mul
      ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy ↦ by
        simp only [Pi.sub_apply, id_eq]; linarith [hy.2])
  rw [show (∫ y in (0 : ℝ)..u₂, y ^ α * (1 - y)⁻¹) - (∫ y in (0 : ℝ)..u₁, y ^ α * (1 - y)⁻¹) =
      ∫ y in u₁..u₂, y ^ α * (1 - y)⁻¹ by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hcont_y.mono (Icc_subset_Icc_right hu₁₂)).intervalIntegrable_of_Icc hu₁0.le)
          ((hcont_y.mono (Icc_subset_Icc_left hu₁0.le)).intervalIntegrable_of_Icc hu₁₂)]; ring,
    hu₁_eq, hu₂_eq]
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := fun z : ℝ ↦ 1 - a / z) (f' := fun z : ℝ ↦ a / z ^ 2)
    (g := fun y : ℝ ↦ y ^ α * (1 - y)⁻¹) (a := β₁) (b := β₂)
    (fun z hz ↦ by
      rw [uIcc_of_le hβ₁₂] at hz; have hz0 : 0 < z := hβ₁.trans_le hz.1
      exact ((hasDerivAt_const z (1 : ℝ)).sub
        ((hasDerivAt_const z a).div (hasDerivAt_id' z) hz0.ne')).congr_deriv (by ring))
    (by
      rw [uIcc_of_le hβ₁₂]
      exact continuousOn_const.div (continuousOn_id.pow 2) fun z hz ↦
        pow_ne_zero 2 (hβ₁.trans_le hz.1).ne')
    (by
      refine (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le).mul
        ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy ↦ ?_)
      rcases hy with ⟨z, hz, rfl⟩; rw [uIcc_of_le hβ₁₂] at hz
      have hdiv_pos : 0 < a / z := div_pos ha0 (hβ₁.trans_le hz.1)
      simp only [Pi.sub_apply, id_eq]; linarith)
  rw [← hcomp, ouSNTSIntegralJTilde_def]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hβ₁₂] at hz; dsimp only [Function.comp_apply]
  change z ^ (-1 - α) * (z - a) ^ α = (1 - a / z) ^ α * (1 - (1 - a / z))⁻¹ * (a / z ^ 2)
  have hz0 : 0 < z := hβ₁.trans_le hz.1
  have hza : 0 < z - a := sub_pos.mpr (ha1.trans_le hz.1)
  have h1 : 1 - a / z = z⁻¹ * (z - a) := by field_simp [hz0.ne']
  have h2 : (1 - (1 - a / z))⁻¹ * (a / z ^ 2) = z⁻¹ := by field_simp [ha0.ne', hz0.ne']; ring
  rw [h1, Real.mul_rpow (inv_nonneg.mpr hz0.le) hza.le, Real.inv_rpow hz0.le,
    ← Real.rpow_neg hz0.le,
    show (z ^ (-α) * (z - a) ^ α) * (1 - (z⁻¹ * (z - a)))⁻¹ * (a / z ^ 2) =
      z ^ (-α) * ((1 - (1 - a / z))⁻¹ * (a / z ^ 2)) * (z - a) ^ α by rw [← h1]; ring,
    h2, ← Real.rpow_neg_one z, ← Real.rpow_add hz0, show (-1 : ℝ) - α = -α + -1 by ring]

private lemma one_le_ordinaryHypergeometricCoefficient_iTilde {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (n : ℕ) :
    1 ≤ ordinaryHypergeometricCoefficient 1 1 (1 - α) n := by
  have hpoch : 0 < (ascPochhammer ℝ n).eval (1 - α) ∧
      (ascPochhammer ℝ n).eval (1 - α) ≤ (n ! : ℝ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      refine ⟨mul_pos ih.1 (by linarith [Nat.cast_nonneg (α := ℝ) k]), ?_⟩
      calc (ascPochhammer ℝ k).eval (1 - α) * (1 - α + (k : ℝ))
        _ ≤ (k ! : ℝ) * ((k : ℝ) + 1) := mul_le_mul ih.2 (by linarith)
            (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Nat.cast_nonneg _)
        _ = ((k : ℝ) + 1) * (k ! : ℝ) := mul_comm _ _
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  rw [show (n ! : ℝ)⁻¹ * (n ! : ℝ) * (n ! : ℝ) * ((ascPochhammer ℝ n).eval (1 - α))⁻¹ =
      (n ! : ℝ) / (ascPochhammer ℝ n).eval (1 - α) by field_simp [hfac_pos.ne', hpoch.1.ne'],
    one_le_div hpoch.1]
  exact hpoch.2

/-- **Erratum witness for `\label{eq:I_tilde}` (lines 659–660)**: for $0 < \alpha < 1$ and any
$|x| > 1$, the Gauss hypergeometric series for ${}_2F_1(1, 1; 1 - \alpha; x)$ diverges. -/
theorem not_summable_hypergeometric_iTilde_series {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 1 < |x|) :
    ¬ Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient 1 1 (1 - α) n * x ^ n) := by
  intro hs
  have h0 : Tendsto (fun n : ℕ ↦ ordinaryHypergeometricCoefficient 1 1 (1 - α) n * x ^ n)
      atTop (𝓝 0) := Nat.cofinite_eq_atTop ▸ hs.tendsto_cofinite_zero
  have habs : Tendsto (fun n : ℕ ↦ |ordinaryHypergeometricCoefficient 1 1 (1 - α) n * x ^ n|)
      atTop (𝓝 0) := by
    rw [← abs_zero]
    exact (continuous_abs.tendsto 0).comp h0
  have hge1 : ∀ n : ℕ, 1 ≤ |ordinaryHypergeometricCoefficient 1 1 (1 - α) n * x ^ n| := fun n ↦ by
    have hc := one_le_ordinaryHypergeometricCoefficient_iTilde hα0 hα1 n
    have hxp : 1 ≤ |x| ^ n := one_le_pow₀ hx.le
    rw [abs_mul, abs_pow, abs_of_nonneg (by linarith)]
    nlinarith
  linarith [ge_of_tendsto' habs hge1]

/-- **Instantiated erratum witness for `\label{eq:I_tilde}` (lines 659–660)**: on the non-zero CGF
domain $0 < \frac{1}{2}\sigma^2 s^2 < \beta$, both series printed in `\label{eq:I_tilde}` at
$+\frac{2\beta}{\sigma^2 s^2}$ and $-\frac{2\beta}{\sigma^2 s^2}$ diverge. -/
theorem not_summable_paper_iTilde_eval {s σ α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs0 : 0 < σ ^ 2 * s ^ 2 / 2) (hsβ : σ ^ 2 * s ^ 2 / 2 < β) :
    ¬ Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient 1 1 (1 - α) n * (2 * β / (σ ^ 2 * s ^ 2)) ^ n) ∧
      ¬ Summable (fun n : ℕ ↦
        ordinaryHypergeometricCoefficient 1 1 (1 - α) n * (-(2 * β / (σ ^ 2 * s ^ 2))) ^ n) := by
  have hss : 0 < σ ^ 2 * s ^ 2 := by linarith
  have hgt : 1 < 2 * β / (σ ^ 2 * s ^ 2) := (one_lt_div hss).mpr (by linarith)
  exact ⟨not_summable_hypergeometric_iTilde_series hα0 hα1
      (by rwa [abs_of_pos (zero_lt_one.trans hgt)]),
    not_summable_hypergeometric_iTilde_series hα0 hα1
      (by rwa [abs_neg, abs_of_pos (zero_lt_one.trans hgt)])⟩

private lemma integral_z_neg_three_halves_sqrt_sub {A β₁ β₂ : ℝ} (hA : 0 < A)
    (hs1 : A < β₁) (hβ₁₂ : β₁ ≤ β₂) :
    (∫ z in β₁..β₂, z ^ (-1 - (1 / 2 : ℝ)) * (z - A) ^ (1 / 2 : ℝ)) =
      2 * (Real.log (Real.sqrt (β₂ / A) + Real.sqrt (β₂ / A - 1)) - Real.sqrt (1 - A / β₂)) -
        2 * (Real.log (Real.sqrt (β₁ / A) + Real.sqrt (β₁ / A - 1)) - Real.sqrt (1 - A / β₁)) := by
  have hβ₁ : 0 < β₁ := hA.trans hs1
  let F (z : ℝ) : ℝ :=
    2 * (Real.log (Real.sqrt (z / A) + Real.sqrt (z / A - 1)) - Real.sqrt (1 - A / z))
  have hd : ∀ z ∈ uIcc β₁ β₂, HasDerivAt F (z ^ (-1 - (1 / 2 : ℝ)) * (z - A) ^ (1 / 2 : ℝ)) z := by
    intro z hz; rw [uIcc_of_le hβ₁₂] at hz
    have hzA : A < z := hs1.trans_le hz.1
    have hz0 : 0 < z := hA.trans hzA
    have hy1 : 1 < z / A := (one_lt_div hA).mpr hzA
    have hsq1 : 0 < Real.sqrt (z / A) := Real.sqrt_pos.mpr (zero_lt_one.trans hy1)
    have hsq2 : 0 < Real.sqrt (z / A - 1) := Real.sqrt_pos.mpr (sub_pos.mpr hy1)
    have hd_y : HasDerivAt (fun w : ℝ ↦ w / A) (1 / A) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' z).div_const A
    have hd_log : HasDerivAt (fun w : ℝ ↦ Real.log (Real.sqrt (w / A) + Real.sqrt (w / A - 1)))
        (1 / (2 * A * Real.sqrt (z / A) * Real.sqrt (z / A - 1))) z := by
      have hsum_pos : 0 < Real.sqrt (z / A) + Real.sqrt (z / A - 1) := add_pos hsq1 hsq2
      have hd1 := (Real.hasDerivAt_sqrt (zero_lt_one.trans hy1).ne').comp z hd_y
      have hd2 := (Real.hasDerivAt_sqrt (sub_pos.mpr hy1).ne').comp z (hd_y.sub_const 1)
      refine ((hd1.add hd2).log hsum_pos.ne').congr_deriv ?_
      dsimp only [Pi.add_apply, Function.comp_apply]
      field_simp [hsum_pos.ne', hsq1.ne', hsq2.ne', hA.ne']; ring
    have hd_rem : HasDerivAt (fun w : ℝ ↦ Real.sqrt (1 - A / w))
        ((1 / (2 * Real.sqrt (1 - A / z))) * (A / z ^ 2)) z := by
      have hd_in : HasDerivAt (fun w : ℝ ↦ 1 - A / w) (A / z ^ 2) z :=
        ((hasDerivAt_const z (1 : ℝ)).sub
          ((hasDerivAt_const z A).div (hasDerivAt_id' z) hz0.ne')).congr_deriv (by ring)
      exact ((Real.hasDerivAt_sqrt (sub_pos.mpr ((div_lt_one hz0).mpr hzA)).ne').scomp z
        hd_in).congr_deriv (by simp [smul_eq_mul]; ring)
    refine ((hd_log.sub hd_rem).const_mul 2).congr_deriv ?_
    have hsqA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsqz_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz0).ne'
    have hsqzA_ne : Real.sqrt (z - A) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hzA)).ne'
    have hlog_simp : 1 / (2 * A * Real.sqrt (z / A) * Real.sqrt (z / A - 1)) =
        1 / (2 * Real.sqrt z * Real.sqrt (z - A)) := by
      rw [Real.sqrt_div hz0.le A, show z / A - 1 = (z - A) / A by field_simp [hA.ne'],
        Real.sqrt_div (sub_pos.mpr hzA).le A]
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
      field_simp [hA.ne', hsqA_ne, hsqz_ne, hsqzA_ne]; rw [hsqA]
    have hrem_simp : (1 / (2 * Real.sqrt (1 - A / z))) * (A / z ^ 2) =
        A * Real.sqrt z / (2 * z ^ 2 * Real.sqrt (z - A)) := by
      rw [show 1 - A / z = (z - A) / z by field_simp [hz0.ne'],
        Real.sqrt_div (sub_pos.mpr hzA).le z]
      field_simp [hz0.ne', hsqz_ne, hsqzA_ne]
    have hrpow_z : z ^ (-1 - (1 / 2 : ℝ)) = 1 / (z * Real.sqrt z) := by
      rw [show (-1 : ℝ) - 1 / 2 = -1 + -(1 / 2) by ring, Real.rpow_add hz0, Real.rpow_neg_one,
        Real.rpow_neg hz0.le, ← Real.sqrt_eq_rpow]; field_simp [hz0.ne', hsqz_ne]
    rw [hlog_simp, hrem_simp, hrpow_z, ← Real.sqrt_eq_rpow]
    have hsqz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0.le
    have hsqzA : Real.sqrt (z - A) ^ 2 = z - A := Real.sq_sqrt (sub_pos.mpr hzA).le
    field_simp [hz0.ne', hsqz_ne, hsqzA_ne]; rw [hsqz, hsqzA]; ring
  have hcont : ContinuousOn (fun z : ℝ ↦ z ^ (-1 - (1 / 2 : ℝ)) * (z - A) ^ (1 / 2 : ℝ))
      (uIcc β₁ β₂) := by
    rw [uIcc_of_le hβ₁₂]
    exact (continuousOn_id.rpow_const fun z (hz : z ∈ Icc β₁ β₂) ↦
      Or.inl (hβ₁.trans_le hz.1).ne').mul
      ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

/-- **Elementary logarithmic closed form of $\tilde{J}$ at $\alpha = 1/2$
(`\label{eq:rn:integrals_p_0.5}`, lines 825–838)**: for
$0 < \frac{1}{2}\sigma^2 s^2 < \beta_1 \le \beta_2$,
$\tilde{J}(s, \sigma, 1/2, \beta_1, \beta_2) =
2\left(\log\left(\sqrt{\frac{2\beta_2}{\sigma^2 s^2}} +
\sqrt{\frac{2\beta_2}{\sigma^2 s^2} - 1}\right) -
\sqrt{\frac{2\beta_2 - \sigma^2 s^2}{2\beta_2}}\right) -
2\left(\log\left(\sqrt{\frac{2\beta_1}{\sigma^2 s^2}} +
\sqrt{\frac{2\beta_1}{\sigma^2 s^2} - 1}\right) -
\sqrt{\frac{2\beta_1 - \sigma^2 s^2}{2\beta_1}}\right)$. -/
theorem ouSNTSIntegralJTilde_half_eq {s σ β₁ β₂ : ℝ} (hs0 : 0 < σ ^ 2 * s ^ 2 / 2)
    (hs1 : σ ^ 2 * s ^ 2 / 2 < β₁) (hβ₁₂ : β₁ ≤ β₂) :
    ouSNTSIntegralJTilde s σ (1 / 2) β₁ β₂ =
      2 * (Real.log (Real.sqrt (2 * β₂ / (σ ^ 2 * s ^ 2)) +
              Real.sqrt (2 * β₂ / (σ ^ 2 * s ^ 2) - 1)) -
            Real.sqrt ((2 * β₂ - σ ^ 2 * s ^ 2) / (2 * β₂))) -
        2 * (Real.log (Real.sqrt (2 * β₁ / (σ ^ 2 * s ^ 2)) +
              Real.sqrt (2 * β₁ / (σ ^ 2 * s ^ 2) - 1)) -
            Real.sqrt ((2 * β₁ - σ ^ 2 * s ^ 2) / (2 * β₁))) := by
  have hβ₁ : 0 < β₁ := hs0.trans hs1
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂
  have hss : σ ^ 2 * s ^ 2 ≠ 0 := by linarith
  rw [ouSNTSIntegralJTilde_def, integral_z_neg_three_halves_sqrt_sub hs0 hs1 hβ₁₂,
    show β₂ / (σ ^ 2 * s ^ 2 / 2) = 2 * β₂ / (σ ^ 2 * s ^ 2) by field_simp [hss],
    show 1 - (σ ^ 2 * s ^ 2 / 2) / β₂ = (2 * β₂ - σ ^ 2 * s ^ 2) / (2 * β₂) by field_simp [hβ₂.ne'],
    show β₁ / (σ ^ 2 * s ^ 2 / 2) = 2 * β₁ / (σ ^ 2 * s ^ 2) by field_simp [hss],
    show 1 - (σ ^ 2 * s ^ 2 / 2) / β₁ = (2 * β₁ - σ ^ 2 * s ^ 2) / (2 * β₁) by field_simp [hβ₁.ne']]

/-- **Unit-argument $\alpha = 1/2$ specialization (`\label{eq:rn:integrals_p_0.5}`, lines
832–837)**: for $\sigma > 0$ and $\frac{1}{2}\sigma^2 < \beta_1 \le \beta_2$,
$\tilde{J}(1, \sigma, 1/2, \beta_1, \beta_2) =
2\left(\log\left(\sqrt{\frac{2\beta_2}{\sigma^2}} +
\sqrt{\frac{2\beta_2}{\sigma^2} - 1}\right) -
\sqrt{\frac{2\beta_2 - \sigma^2}{2\beta_2}}\right) -
2\left(\log\left(\sqrt{\frac{2\beta_1}{\sigma^2}} +
\sqrt{\frac{2\beta_1}{\sigma^2} - 1}\right) -
\sqrt{\frac{2\beta_1 - \sigma^2}{2\beta_1}}\right)$. -/
theorem ouSNTSIntegralJTilde_one_half_eq {σ β₁ β₂ : ℝ} (hσ : 0 < σ)
    (hs1 : σ ^ 2 / 2 < β₁) (hβ₁₂ : β₁ ≤ β₂) :
    ouSNTSIntegralJTilde 1 σ (1 / 2) β₁ β₂ =
      2 * (Real.log (Real.sqrt (2 * β₂ / σ ^ 2) + Real.sqrt (2 * β₂ / σ ^ 2 - 1)) -
            Real.sqrt ((2 * β₂ - σ ^ 2) / (2 * β₂))) -
        2 * (Real.log (Real.sqrt (2 * β₁ / σ ^ 2) + Real.sqrt (2 * β₁ / σ ^ 2 - 1)) -
            Real.sqrt ((2 * β₁ - σ ^ 2) / (2 * β₁))) := by
  simpa using ouSNTSIntegralJTilde_half_eq (s := 1) (σ := σ)
    (by positivity) (by simpa using hs1) hβ₁₂

/-- **Zero-frequency / zero-volatility evaluation of
$\tilde{J}(s, \sigma, \alpha, \beta_1, \beta_2)$**: for $0 < \beta_1 \le \beta_2$ and $\sigma s =
0$,
$\tilde{J}(s, \sigma, \alpha, \beta_1, \beta_2) = \log(\beta_2 / \beta_1)$. -/
theorem ouSNTSIntegralJTilde_of_mul_eq_zero {s σ α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hzero : σ * s = 0) :
    ouSNTSIntegralJTilde s σ α β₁ β₂ = Real.log (β₂ / β₁) := by
  have hss : σ ^ 2 * s ^ 2 / 2 = 0 := by
    have : (σ * s) ^ 2 = 0 := by rw [hzero, sq, zero_mul]
    linear_combination (1 / 2 : ℝ) * this
  rw [ouSNTSIntegralJTilde_def, intervalIntegral.integral_congr (g := fun z : ℝ ↦ z⁻¹) fun z hz ↦ by
    rw [uIcc_of_le hβ₁₂] at hz; have hz0 : 0 < z := hβ₁.trans_le hz.1
    rw [hss, sub_zero, ← Real.rpow_add hz0, show (-1 : ℝ) - α + α = -1 by ring, Real.rpow_neg_one]]
  exact integral_inv_of_pos hβ₁ (hβ₁.trans_le hβ₁₂)

/-- **Cumulant generating function at zero argument $s = 0$**: for $b > 0$, $0 < \alpha < 1$,
$\nu > 0$, and $t \ge 0$, `cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) 0 = 0`. -/
theorem cgf_ouSNTSIntegral_zero_freq {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) 0 = 0 := by
  have hβ : 0 < (1 - α) / ν := div_pos (by linarith) hν
  rw [cgf_ouSNTSIntegral_eq_jTilde hb hα0 hα1 hν ht (by simpa using hβ)]
  set ω : ℝ := Real.exp (-2 * b * t); set β : ℝ := (1 - α) / ν
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [ouSNTSIntegralJTilde_of_mul_eq_zero hβ ((le_div_iff₀ hω0).mpr (by nlinarith)) (by ring),
    div_div_cancel_left₀ hβ.ne', Real.log_inv]; ring

/-- **Moment generating function at zero argument $s = 0$**: for $b > 0$, $0 < \alpha < 1$,
$\nu > 0$, and $t \ge 0$, `mgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) 0 = 1`. -/
theorem mgf_ouSNTSIntegral_zero_freq {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    mgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) 0 = 1 := by
  have hβ : 0 < (1 - α) / ν := div_pos (by linarith) hν
  rw [mgf_ouSNTSIntegral_eq_jTilde hb hα0 hα1 hν ht (by simpa using hβ)]
  set ω : ℝ := Real.exp (-2 * b * t); set β : ℝ := (1 - α) / ν
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [ouSNTSIntegralJTilde_of_mul_eq_zero hβ ((le_div_iff₀ hω0).mpr (by nlinarith)) (by ring),
    div_div_cancel_left₀ hβ.ne', Real.log_inv, neg_add_cancel, mul_zero, Real.exp_zero]

end CumulantGeneratingFunction

end Papers.arxiv_2105_03071
