module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, "On a discrete
   composition of the fractional integral and Caputo derivative", arXiv:2107.10489,
   https://arxiv.org/abs/2107.10489, DOI: https://doi.org/10.1016/j.cnsns.2021.106234. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10489.Defs
public import PaperLib.Analysis.Asymptotics.IntegrableEulerMaclaurin

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Euler–Maclaurin Split, Boundary Bound, and Main Integral Asymptotics

Develops the interior-$L^1$ Euler–Maclaurin decomposition of the discrete convolution kernel sum
$S_m$, the sharp boundary-average bound, the Euler Beta limit, and the quantitative
$O(m^{-\alpha} + m^{-(1-\alpha)})$ asymptotic expansion of the main Euler–Maclaurin integral
$m \int_1^m f(x)\,dx$ for Łukasz Płociniczak's *On a discrete composition of the fractional
integral and Caputo derivative* (`arXiv:2107.10489`; *Commun. Nonlinear Sci. Numer. Simul.*
**108** (2022), 106234).

## Main declarations

* `Papers.arxiv_2107_10489.DiscreteFractional.emKernelDeriv`: explicit interior derivative
  $f'(x)$ of `emKernel α m` on $(1, m)$.
* `Papers.arxiv_2107_10489.DiscreteFractional.continuousOn_emKernel`,
  `Papers.arxiv_2107_10489.DiscreteFractional.hasDerivAt_emKernel`,
  `Papers.arxiv_2107_10489.DiscreteFractional.intervalIntegrable_emKernelDeriv`,
  `Papers.arxiv_2107_10489.DiscreteFractional.kernelConvSum_eq_eulerMaclaurin`: interior-$L^1$
  Euler–Maclaurin decomposition of $S_m$.
* `Papers.arxiv_2107_10489.DiscreteFractional.emKernel_boundary_avg_eq`,
  `Papers.arxiv_2107_10489.DiscreteFractional.abs_emKernel_boundary_avg_le`: exact boundary
  average and uniform bound
  $\bigl|\frac{m}{2}(f(1) + f(m))\bigr| \le \frac{1}{2}(m^{-\alpha} + m^{-(1-\alpha)})$.
* `Papers.arxiv_2107_10489.DiscreteFractional.alpha_mul_one_sub_alpha_mul_beta_eq`: Euler Beta
  identity $\alpha(1 - \alpha)\int_0^1 (1 - y)^{\alpha - 1} y^{-\alpha}\,dy =
  \Gamma(1 + \alpha)\Gamma(2 - \alpha)$.
* `Papers.arxiv_2107_10489.DiscreteFractional.halfKernelConst`,
  `Papers.arxiv_2107_10489.DiscreteFractional.abs_half_scaledEMKernel_sub_beta_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_half_scaledEMKernel_right`: quantitative
  left and right half-integral estimates on $[1/m, 1/2]$ and $[1/2, 1]$.
* `Papers.arxiv_2107_10489.DiscreteFractional.mainIntegralConst`,
  `Papers.arxiv_2107_10489.DiscreteFractional.abs_mul_integral_emKernel_sub_gamma_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_mul_integral_emKernel`: quantitative
  $O(m^{-\alpha} + m^{-(1-\alpha)})$ estimate and limit for $m \int_1^m f(x)\,dx$.

## Source correspondence

* `main.tex` (`arXiv:2107.10489`):
  * Eq. (16): `Papers.arxiv_2107_10489.DiscreteFractional.kernelConvSum_eq_eulerMaclaurin`.
  * Eq. (17): `Papers.arxiv_2107_10489.DiscreteFractional.emKernel_boundary_avg_eq`,
    `Papers.arxiv_2107_10489.DiscreteFractional.abs_emKernel_boundary_avg_le`.
  * Eq. (20), Eq. (28):
    `Papers.arxiv_2107_10489.DiscreteFractional.alpha_mul_one_sub_alpha_mul_beta_eq`,
    `Papers.arxiv_2107_10489.DiscreteFractional.abs_half_scaledEMKernel_sub_beta_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_half_scaledEMKernel_right`,
    `Papers.arxiv_2107_10489.DiscreteFractional.abs_mul_integral_emKernel_sub_gamma_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_mul_integral_emKernel`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology intervalIntegral

namespace Papers.arxiv_2107_10489.DiscreteFractional

/-! ### 1. Interior Derivative, Integrability, and Euler–Maclaurin Split of $S_m$ -/

/-- Explicit interior derivative $f'(x)$ of `emKernel α m` on $(1, m)$:
$f'(x) = -\frac{\alpha}{m}\bigl((1 - \frac{x}{m} + \frac{1}{m})^{\alpha-1} -
(1 - \frac{x}{m})^{\alpha-1}\bigr)\bigl((\frac{x}{m})^{1-\alpha} -
(\frac{x}{m} - \frac{1}{m})^{1-\alpha}\bigr)
+ \frac{1-\alpha}{m}\bigl((1 - \frac{x}{m} + \frac{1}{m})^\alpha -
(1 - \frac{x}{m})^\alpha\bigr)\bigl((\frac{x}{m})^{-\alpha} -
(\frac{x}{m} - \frac{1}{m})^{-\alpha}\bigr)$. -/
noncomputable def emKernelDeriv (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  -(α / (m : ℝ)) *
      (((1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ (α - 1) - (1 - x / (m : ℝ)) ^ (α - 1)) *
        ((x / (m : ℝ)) ^ (1 - α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (1 - α))) +
    ((1 - α) / (m : ℝ)) *
      (((1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ α - (1 - x / (m : ℝ)) ^ α) *
        ((x / (m : ℝ)) ^ (-α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (-α)))

/-- Definitional unfolding of `DiscreteFractional.emKernelDeriv`. -/
lemma emKernelDeriv_def (α : ℝ) (m : ℕ) (x : ℝ) :
    emKernelDeriv α m x =
      -(α / (m : ℝ)) *
          (((1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ (α - 1) - (1 - x / (m : ℝ)) ^ (α - 1)) *
            ((x / (m : ℝ)) ^ (1 - α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (1 - α))) +
        ((1 - α) / (m : ℝ)) *
          (((1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ α - (1 - x / (m : ℝ)) ^ α) *
            ((x / (m : ℝ)) ^ (-α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (-α))) := rfl

/-- Continuity of `emKernel α m` on $[1, m]$ for $\alpha \in (0, 1)$ and $m \in \mathbb{N}$. -/
theorem continuousOn_emKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ContinuousOn (emKernel α m) (Icc (1 : ℝ) (m : ℝ)) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hc1 : Continuous (fun x : ℝ ↦ (1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ α) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le
  have hc2 : Continuous (fun x : ℝ ↦ (1 - x / (m : ℝ)) ^ α) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le
  have hc3 : Continuous (fun x : ℝ ↦ (x / (m : ℝ)) ^ (1 - α)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α
  have hc4 : Continuous (fun x : ℝ ↦ (x / (m : ℝ) - 1 / (m : ℝ)) ^ (1 - α)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α
  exact ((hc1.sub hc2).mul (hc3.sub hc4)).continuousOn

/-- Interior differentiability of `emKernel α m` on $(1, m)$ with derivative
`emKernelDeriv α m x`. -/
theorem hasDerivAt_emKernel (α : ℝ) {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Ioo (1 : ℝ) (m : ℝ)) :
    HasDerivAt (emKernel α m) (emKernelDeriv α m x) x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hb1 : 0 < 1 - x / (m : ℝ) + 1 / (m : ℝ) := by
    have : 1 - x / (m : ℝ) + 1 / (m : ℝ) = ((m : ℝ) - x + 1) / m := by field_simp [hm_ne]
    rw [this]; exact div_pos (by linarith [hx.2]) hm_pos
  have hb2 : 0 < 1 - x / (m : ℝ) := by rw [sub_pos, div_lt_one hm_pos]; exact hx.2
  have hb3 : 0 < x / (m : ℝ) := div_pos (lt_trans zero_lt_one hx.1) hm_pos
  have hb4 : 0 < x / (m : ℝ) - 1 / (m : ℝ) := by
    have : x / (m : ℝ) - 1 / (m : ℝ) = (x - 1) / m := by field_simp [hm_ne]
    rw [this]; exact div_pos (sub_pos.mpr hx.1) hm_pos
  have hd_id_div : HasDerivAt (fun t : ℝ ↦ t / (m : ℝ)) (1 / (m : ℝ)) x :=
    ((hasDerivAt_id' x).div_const (m : ℝ)).congr_deriv (by rw [one_div])
  have hlin1 : HasDerivAt (fun t : ℝ ↦ 1 - t / (m : ℝ) + 1 / (m : ℝ)) (-(1 / (m : ℝ))) x :=
    ((hd_id_div.const_sub 1).add_const (1 / (m : ℝ))).congr_deriv (by ring)
  have hlin2 : HasDerivAt (fun t : ℝ ↦ 1 - t / (m : ℝ)) (-(1 / (m : ℝ))) x :=
    (hd_id_div.const_sub 1).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t / (m : ℝ) + 1 / (m : ℝ)) ^ α)
      (α * (1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ (α - 1) * (-(1 / (m : ℝ)))) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := α) (Or.inl hb1.ne')).comp x hlin1
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t / (m : ℝ)) ^ α)
      (α * (1 - x / (m : ℝ)) ^ (α - 1) * (-(1 / (m : ℝ)))) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := α) (Or.inl hb2.ne')).comp x hlin2
  have hd3 : HasDerivAt (fun t : ℝ ↦ (t / (m : ℝ)) ^ (1 - α))
      ((1 - α) * (x / (m : ℝ)) ^ (-α) * (1 / (m : ℝ))) x := by
    simpa only [Function.comp_def, show 1 - α - 1 = -α by ring] using
      (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hb3.ne')).comp x hd_id_div
  have hd4 : HasDerivAt (fun t : ℝ ↦ (t / (m : ℝ) - 1 / (m : ℝ)) ^ (1 - α))
      ((1 - α) * (x / (m : ℝ) - 1 / (m : ℝ)) ^ (-α) * (1 / (m : ℝ))) x := by
    simpa only [Function.comp_def, show 1 - α - 1 = -α by ring] using
      (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hb4.ne')).comp x
        (hd_id_div.sub_const (1 / (m : ℝ)))
  refine ((hd1.sub hd2).mul (hd3.sub hd4)).congr_deriv ?_
  rw [emKernelDeriv_def]
  simp only [Pi.sub_apply]
  ring

private lemma intervalIntegrable_inv_sub_rpow {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ ↦ (1 - x / (m : ℝ)) ^ p) volume (1 : ℝ) (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 ((m : ℝ) - 1) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hsub : IntervalIntegrable (fun x : ℝ ↦ ((m : ℝ) - x) ^ p) volume (1 : ℝ) (m : ℝ) := by
    have hc := (h0.comp_sub_left (m : ℝ)).symm
    simpa only [sub_zero, sub_sub_cancel] using hc
  refine (hsub.const_mul ((m : ℝ) ^ (-p))).congr_ae ?_
  rw [uIoc_of_le hm_le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  have hmx : 0 < (m : ℝ) - x := sub_pos.mpr hx.2
  have heq : 1 - x / (m : ℝ) = ((m : ℝ) - x) * (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']
  rw [heq, Real.mul_rpow hmx.le (inv_nonneg.mpr hm_pos.le), Real.inv_rpow hm_pos.le,
    ← Real.rpow_neg hm_pos.le]
  ring

private lemma intervalIntegrable_sub_inv_rpow {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ ↦ (x / (m : ℝ) - 1 / (m : ℝ)) ^ p) volume (1 : ℝ) (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 ((m : ℝ) - 1) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hsub : IntervalIntegrable (fun x : ℝ ↦ (x - 1) ^ p) volume (1 : ℝ) (m : ℝ) := by
    simpa only [zero_add, sub_add_cancel] using h0.comp_sub_right 1
  refine (hsub.const_mul ((m : ℝ) ^ (-p))).congr_ae ?_
  rw [uIoc_of_le hm_le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
  have heq : x / (m : ℝ) - 1 / (m : ℝ) = (x - 1) * (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']
  rw [heq, Real.mul_rpow hx1.le (inv_nonneg.mpr hm_pos.le), Real.inv_rpow hm_pos.le,
    ← Real.rpow_neg hm_pos.le]
  ring

/-- Interval integrability of `emKernelDeriv α m` on $[1, m]$ for $\alpha \in (0, 1)$ and
$m \ge 1$. -/
theorem intervalIntegrable_emKernelDeriv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    IntervalIntegrable (emKernelDeriv α m) volume (1 : ℝ) (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hc_a : ContinuousOn (fun x : ℝ ↦ (1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ (α - 1))
      (uIcc (1 : ℝ) (m : ℝ)) := by
    rw [uIcc_of_le hm_le]
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_
    have : 1 - x / (m : ℝ) + 1 / (m : ℝ) = ((m : ℝ) - x + 1) / m := by field_simp [hm_pos.ne']
    rw [this]; exact (div_pos (by linarith [hx.2]) hm_pos).ne'
  have hc_b : ContinuousOn
      (fun x : ℝ ↦ (x / (m : ℝ)) ^ (1 - α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (1 - α))
      (uIcc (1 : ℝ) (m : ℝ)) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α).continuousOn.sub
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α).continuousOn
  have hc_c : ContinuousOn
      (fun x : ℝ ↦ (1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ α - (1 - x / (m : ℝ)) ^ α)
      (uIcc (1 : ℝ) (m : ℝ)) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le).continuousOn.sub
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le).continuousOn
  have hc_d : ContinuousOn (fun x : ℝ ↦ (x / (m : ℝ)) ^ (-α)) (uIcc (1 : ℝ) (m : ℝ)) := by
    rw [uIcc_of_le hm_le]
    exact ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
      Or.inl (div_pos (lt_of_lt_of_le zero_lt_one hx.1) hm_pos).ne'
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ ((1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ (α - 1) - (1 - x / (m : ℝ)) ^ (α - 1)) *
        ((x / (m : ℝ)) ^ (1 - α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (1 - α)))
      volume (1 : ℝ) (m : ℝ) :=
    ((hc_a.intervalIntegrable).sub
      (intervalIntegrable_inv_sub_rpow hm (by linarith))).mul_continuousOn hc_b
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ ((1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ α - (1 - x / (m : ℝ)) ^ α) *
        ((x / (m : ℝ)) ^ (-α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (-α)))
      volume (1 : ℝ) (m : ℝ) :=
    ((hc_d.intervalIntegrable).sub
      (intervalIntegrable_sub_inv_rpow hm (by linarith))).continuousOn_mul hc_c
  exact (hi1.const_mul (-(α / (m : ℝ)))).add (hi2.const_mul ((1 - α) / (m : ℝ)))

/-- **Euler–Maclaurin decomposition of $S_m$** for $\alpha \in (0, 1)$ and $m \ge 1$:
$S_m = m \int_1^m f(x)\,dx + \frac{m}{2}(f(1) + f(m)) + m \int_1^m \tilde{B}_1(x) f'(x)\,dx$. -/
theorem kernelConvSum_eq_eulerMaclaurin {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    kernelConvSum α m =
      (m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) +
      ((m : ℝ) / 2) * (emKernel α m 1 + emKernel α m m) +
      (m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), periodicBernoulli 1 x * emKernelDeriv α m x) := by
  have hem := sum_Icc_one_eq_integral_first_order_of_continuousOn hm
    (continuousOn_emKernel hα0 hα1 m)
    (fun _ hx ↦ hasDerivAt_emKernel α hm hx)
    (intervalIntegrable_emKernelDeriv hα0 hα1 hm)
  rw [kernelConvSum_eq_mul_sum_emKernel α hm, hem]
  ring

/-! ### 2. Boundary Average Bound -/

/-- Exact evaluation of the Euler–Maclaurin boundary average $\frac{m}{2}(f(1) + f(m))$ for
$\alpha \in (0, 1)$ and $m \ge 1$. -/
theorem emKernel_boundary_avg_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) / 2) * (emKernel α m 1 + emKernel α m m) =
      ((m : ℝ) / 2) *
        ((1 / (m : ℝ)) ^ (1 - α) * (1 - (1 - 1 / (m : ℝ)) ^ α) +
         (1 / (m : ℝ)) ^ α * (1 - (1 - 1 / (m : ℝ)) ^ (1 - α))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  simp only [emKernel_def]
  have h1a : 1 - (1 : ℝ) / m + 1 / m = 1 := by ring
  have h1b : (1 : ℝ) / m - 1 / m = 0 := sub_self _
  have hma : 1 - (m : ℝ) / m + 1 / m = 1 / m := by rw [div_self hm_ne]; ring
  have hmb : 1 - (m : ℝ) / m = 0 := by rw [div_self hm_ne, sub_self]
  have hmc : (m : ℝ) / m = 1 := div_self hm_ne
  rw [h1a, h1b, hma, hmb, hmc, Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (sub_pos.mpr hα1).ne', Real.zero_rpow hα0.ne', sub_zero, sub_zero]
  ring

private lemma one_sub_one_sub_inv_rpow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ 1 - (1 - 1 / (m : ℝ)) ^ γ ∧ 1 - (1 - 1 / (m : ℝ)) ^ γ ≤ 1 / (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hle1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
  have hnn : 0 ≤ 1 - 1 / (m : ℝ) := sub_nonneg.mpr hle1
  have hu1 : 1 - 1 / (m : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨sub_nonneg.mpr (Real.rpow_le_one hnn hu1 hγ0.le), ?_⟩
  linarith [Real.self_le_rpow_of_le_one hnn hu1 hγ1.le]

/-- Sharp uniform bound for the boundary average ($0 < \alpha < 1$, $m \ge 1$):
$\bigl|\frac{m}{2}(f(1) + f(m))\bigr| \le \frac{1}{2}\bigl(m^{-\alpha} + m^{-(1-\alpha)}\bigr)$. -/
theorem abs_emKernel_boundary_avg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |((m : ℝ) / 2) * (emKernel α m 1 + emKernel α m m)| ≤
      (1 / 2) * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨h1_nn, h1_le⟩ := one_sub_one_sub_inv_rpow_le hα0 hα1 hm
  obtain ⟨h2_nn, h2_le⟩ := one_sub_one_sub_inv_rpow_le (sub_pos.mpr hα1) (by linarith) hm
  rw [emKernel_boundary_avg_eq hα0 hα1 hm]
  have hp1 : (m : ℝ) * (1 / (m : ℝ)) ^ (1 - α) * (1 / (m : ℝ)) = (m : ℝ) ^ (-(1 - α)) := by
    rw [one_div, Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]; field_simp [hm_pos.ne']
  have hp2 : (m : ℝ) * (1 / (m : ℝ)) ^ α * (1 / (m : ℝ)) = (m : ℝ) ^ (-α) := by
    rw [one_div, Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]; field_simp [hm_pos.ne']
  have hnonneg : 0 ≤ ((m : ℝ) / 2) *
      ((1 / (m : ℝ)) ^ (1 - α) * (1 - (1 - 1 / (m : ℝ)) ^ α) +
       (1 / (m : ℝ)) ^ α * (1 - (1 - 1 / (m : ℝ)) ^ (1 - α))) := by positivity
  rw [abs_of_nonneg hnonneg]
  calc
    ((m : ℝ) / 2) *
        ((1 / (m : ℝ)) ^ (1 - α) * (1 - (1 - 1 / (m : ℝ)) ^ α) +
         (1 / (m : ℝ)) ^ α * (1 - (1 - 1 / (m : ℝ)) ^ (1 - α)))
      ≤ ((m : ℝ) / 2) * ((1 / (m : ℝ)) ^ (1 - α) * (1 / (m : ℝ)) +
          (1 / (m : ℝ)) ^ α * (1 / (m : ℝ))) := by gcongr
    _ = (1 / 2) * ((m : ℝ) * (1 / (m : ℝ)) ^ α * (1 / (m : ℝ)) +
          (m : ℝ) * (1 / (m : ℝ)) ^ (1 - α) * (1 / (m : ℝ))) := by ring
    _ = (1 / 2) * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) := by rw [hp1, hp2]

/-! ### 3. Euler Beta Limit and Quantitative Asymptotics of $m \int_1^m f(x)\,dx$ -/

/-- Exact Euler Beta integral identity for $\alpha \in (0, 1)$:
$\alpha(1 - \alpha)\int_0^1 (1 - y)^{\alpha - 1} y^{-\alpha}\,dy =
\Gamma(1 + \alpha)\Gamma(2 - \alpha)$. -/
theorem alpha_mul_one_sub_alpha_mul_beta_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α * (1 - α) * ∫ y in (0 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) =
      Real.Gamma (1 + α) * Real.Gamma (2 - α) := by
  have hint : ∫ y in (0 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) = beta (1 - α) α := by
    have heq : (fun y : ℝ ↦ (1 - y) ^ (α - 1) * y ^ (-α)) =
        fun y : ℝ ↦ y ^ ((1 - α) - 1) * (1 - y) ^ (α - 1) := by
      ext y; rw [mul_comm, show (1 - α) - 1 = -α by ring]
    rw [heq, TauCeti.integral_rpow_mul_one_sub_rpow (sub_pos.mpr hα1) hα0]
  rw [hint, ProbabilityTheory.beta, show 1 - α + α = 1 by ring, Real.Gamma_one, div_one]
  have h1 : α * Real.Gamma α = Real.Gamma (1 + α) := by
    rw [add_comm, Real.Gamma_add_one hα0.ne']
  have h2 : (1 - α) * Real.Gamma (1 - α) = Real.Gamma (2 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_pos.mpr hα1).ne']
  calc
    α * (1 - α) * (Real.Gamma (1 - α) * Real.Gamma α) =
      (α * Real.Gamma α) * ((1 - α) * Real.Gamma (1 - α)) := by ring
    _ = Real.Gamma (1 + α) * Real.Gamma (2 - α) := by rw [h1, h2]

/-- Explicit constant for the left half-integral estimate on $[1/m, 1/2]$. -/
noncomputable def halfKernelConst (α : ℝ) : ℝ :=
  α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + 3 * α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α)

/-- Definitional unfolding of `DiscreteFractional.halfKernelConst`. -/
lemma halfKernelConst_def (α : ℝ) :
    halfKernelConst α =
      α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) + 3 * α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) :=
  rfl

/-- Positivity of `halfKernelConst α` for $\alpha \in (0, 1)$. -/
lemma halfKernelConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < halfKernelConst α := by
  unfold halfKernelConst
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  positivity

private lemma continuousOn_scaledEMKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    ContinuousOn (scaledEMKernel α m) (Icc (1 / (m : ℝ)) 1) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hc1 : Continuous (fun y : ℝ ↦ (1 - y + 1 / (m : ℝ)) ^ α) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le
  have hc2 : Continuous (fun y : ℝ ↦ (1 - y) ^ α) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le
  have hc3 : Continuous (fun y : ℝ ↦ y ^ (1 - α)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α
  have hc4 : Continuous (fun y : ℝ ↦ (y - 1 / (m : ℝ)) ^ (1 - α)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α
  exact ((hc1.sub hc2).mul (hc3.sub hc4)).continuousOn

/-- Mean-value slope bounds for $t \mapsto t^\gamma$ ($\gamma \in (0, 1]$) on
$[a, b] \subset (0, \infty)$. -/
lemma mvt_diff_rpow_Ioo {γ a b : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : 0 < a) (hab : a < b) :
    γ * b ^ (γ - 1) ≤ (b ^ γ - a ^ γ) / (b - a) ∧
      (b ^ γ - a ^ γ) / (b - a) ≤ γ * a ^ (γ - 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ) (Icc a b) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne'
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ γ) (γ * t ^ (γ - 1)) t :=
    fun t ht ↦ by
      simpa using Real.hasDerivAt_rpow_const (p := γ) (Or.inl (lt_trans ha ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ) _ hab hcont hderiv
  have hξ_pos : 0 < ξ := lt_trans ha hξ.1
  have h1 : ξ ^ (γ - 1) ≤ a ^ (γ - 1) :=
    Real.rpow_le_rpow_of_nonpos ha hξ.1.le (by linarith)
  have h2 : b ^ (γ - 1) ≤ ξ ^ (γ - 1) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
  rw [← hslope]
  exact ⟨mul_le_mul_of_nonneg_left h2 hγ0.le, mul_le_mul_of_nonneg_left h1 hγ0.le⟩

private lemma mvt_diff1_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 4 ≤ m)
    {y : ℝ} (hy : y ∈ Icc (1 / (m : ℝ)) (1 / 2)) :
    |(m : ℝ) * ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) - α * (1 - y) ^ (α - 1)| ≤
      α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hu_ge : (1 / 2 : ℝ) ≤ 1 - y := by linarith [hy.2]
  have hu_pos : 0 < 1 - y := by linarith
  have hδ_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have hmvt := mvt_diff_rpow_Ioo hα0 hα1.le hu_pos (by linarith : 1 - y < 1 - y + 1 / (m : ℝ))
  have heq : ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) / (1 - y + 1 / (m : ℝ) - (1 - y)) =
      (m : ℝ) * ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) := by
    field_simp [hm_pos.ne']
    ring_nf
  rw [heq] at hmvt
  have hsub_nn : 0 ≤ α * (1 - y) ^ (α - 1) -
      (m : ℝ) * ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) := by linarith [hmvt.2]
  have hsub_le : α * (1 - y) ^ (α - 1) -
      (m : ℝ) * ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) ≤
      α * ((1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1)) := by linarith [hmvt.1]
  have hcont2 : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) (Icc (1 - y) (1 - y + 1 / (m : ℝ))) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le hu_pos ht.1).ne'
  have hderiv2 : ∀ t ∈ Ioo (1 - y) (1 - y + 1 / (m : ℝ)),
      HasDerivAt (fun t : ℝ ↦ t ^ (α - 1)) ((α - 1) * t ^ (α - 2)) t := fun t ht ↦ by
    simpa [show α - 1 - 1 = α - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (lt_trans hu_pos ht.1).ne')
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (α - 1)) _
    (by linarith : 1 - y < 1 - y + 1 / (m : ℝ)) hcont2 hderiv2
  have hη_ge : (1 / 2 : ℝ) ≤ η := le_trans hu_ge hη.1.le
  have hη_pow : η ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (α - 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hη_ge (by linarith)
  have hdiff2 : (1 - y) ^ (α - 1) - (1 - y + 1 / (m : ℝ)) ^ (α - 1) =
      (1 - α) * η ^ (α - 2) / (m : ℝ) := by
    rw [show 1 - y + 1 / (m : ℝ) - (1 - y) = 1 / (m : ℝ) by ring] at hslope2
    have hmul := congrArg (· / (m : ℝ)) hslope2.symm
    field_simp [hm_pos.ne'] at hmul ⊢
    linarith
  rw [abs_sub_comm, abs_of_nonneg hsub_nn]
  refine hsub_le.trans ?_
  rw [hdiff2]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmul1 : α * ((1 - α) * η ^ (α - 2) / (m : ℝ)) ≤
      α * ((1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) := by gcongr
  calc
    α * ((1 - α) * η ^ (α - 2) / (m : ℝ)) ≤
      α * ((1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) := hmul1
    _ = α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ) := by ring

/-- Uniform bound $m \int_{1/m}^{1/2} \bigl(y^{1 - \alpha} - (y - 1/m)^{1 - \alpha}\bigr)\,dy \le 1$
for $\alpha < 1$ and $m \ge 4$. -/
lemma integral_diff2_half_le {α : ℝ} (hα1 : α < 1) {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h12_sub_nn : 0 ≤ 1 / 2 - 1 / (m : ℝ) := by linarith
  have h12_sub_le : 1 / 2 - 1 / (m : ℝ) ≤ 1 / 2 := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcA : ContinuousOn (fun y : ℝ ↦ y ^ (1 - α)) (Icc 0 (1 / 2)) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α.le).continuousOn
  have hcB : ContinuousOn (fun y : ℝ ↦ (y - 1 / (m : ℝ)) ^ (1 - α)) (Icc (1 / (m : ℝ)) (1 / 2)) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr h1α.le).continuousOn
  have hiA1 : IntervalIntegrable (fun y : ℝ ↦ y ^ (1 - α)) volume (1 / (m : ℝ)) (1 / 2) :=
    (hcA.mono (Icc_subset_Icc_left h1m_pos.le)).intervalIntegrable_of_Icc h1m_le
  have hiB : IntervalIntegrable (fun y : ℝ ↦ (y - 1 / (m : ℝ)) ^ (1 - α))
      volume (1 / (m : ℝ)) (1 / 2) := hcB.intervalIntegrable_of_Icc h1m_le
  have hshift : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), (y - 1 / (m : ℝ)) ^ (1 - α) =
      ∫ u in (0 : ℝ)..(1 / 2 - 1 / (m : ℝ)), u ^ (1 - α) := by
    simpa only [sub_self] using intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ u ^ (1 - α)) (1 / (m : ℝ)) (a := 1 / (m : ℝ)) (b := 1 / 2)
  have hsplitA : ∫ y in (0 : ℝ)..(1 / 2 : ℝ), y ^ (1 - α) =
      (∫ y in (0 : ℝ)..(1 / (m : ℝ)), y ^ (1 - α)) +
        ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), y ^ (1 - α) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcA.mono (Icc_subset_Icc_right h1m_le)).intervalIntegrable_of_Icc h1m_pos.le)
      hiA1).symm
  have hsplitB : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ (1 - α) =
      (∫ u in (0 : ℝ)..(1 / 2 - 1 / (m : ℝ)), u ^ (1 - α)) +
        ∫ u in (1 / 2 - 1 / (m : ℝ))..(1 / 2 : ℝ), u ^ (1 - α) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcA.mono (Icc_subset_Icc_right h12_sub_le)).intervalIntegrable_of_Icc h12_sub_nn)
      ((hcA.mono (Icc_subset_Icc_left h12_sub_nn)).intervalIntegrable_of_Icc
        h12_sub_le)).symm
  have hdiff_eq : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) =
      (∫ u in (1 / 2 - 1 / (m : ℝ))..(1 / 2 : ℝ), u ^ (1 - α)) -
        ∫ y in (0 : ℝ)..(1 / (m : ℝ)), y ^ (1 - α) := by
    rw [intervalIntegral.integral_sub hiA1 hiB, hshift]; linarith
  have hnonneg0 : 0 ≤ ∫ y in (0 : ℝ)..(1 / (m : ℝ)), y ^ (1 - α) :=
    intervalIntegral.integral_nonneg h1m_pos.le fun y hy ↦ Real.rpow_nonneg hy.1 _
  have hle_top : ∫ u in (1 / 2 - 1 / (m : ℝ))..(1 / 2 : ℝ), u ^ (1 - α) ≤ 1 / (m : ℝ) := by
    have hconst : ∫ _ in (1 / 2 - 1 / (m : ℝ))..(1 / 2 : ℝ), (1 : ℝ) = 1 / (m : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc
      ∫ u in (1 / 2 - 1 / (m : ℝ))..(1 / 2 : ℝ), u ^ (1 - α)
        ≤ ∫ _ in (1 / 2 - 1 / (m : ℝ))..(1 / 2 : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on h12_sub_le
            ((hcA.mono (Icc_subset_Icc_left h12_sub_nn)).intervalIntegrable_of_Icc h12_sub_le)
            (intervalIntegrable_const (μ := volume)) fun u hu ↦
              Real.rpow_le_one (by linarith [hu.1]) (by linarith [hu.2]) h1α.le
      _ = 1 / (m : ℝ) := hconst
  rw [hdiff_eq]
  calc
    (m : ℝ) * ((∫ u in (1 / 2 - 1 / (m : ℝ))..(1 / 2 : ℝ), u ^ (1 - α)) -
        ∫ y in (0 : ℝ)..(1 / (m : ℝ)), y ^ (1 - α))
      ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    _ = 1 := mul_one_div_cancel hm_pos.ne'

private lemma continuousOn_phi_half (α : ℝ) :
    ContinuousOn (fun y : ℝ ↦ α * (1 - y) ^ (α - 1)) (Icc 0 (1 / 2)) :=
  continuousOn_const.mul
    (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2]))

private lemma continuousOn_d2_half {α : ℝ} (hα1 : α < 1) (m : ℕ) :
    ContinuousOn (fun y : ℝ ↦ (m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)))
      (Icc (1 / (m : ℝ)) (1 / 2)) :=
  continuousOn_const.mul
    ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (sub_pos.mpr hα1).le).continuousOn.sub
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (sub_pos.mpr hα1).le).continuousOn)

private lemma intervalIntegrable_g2_half {α : ℝ} (hα1 : α < 1) :
    IntervalIntegrable (fun y : ℝ ↦ (1 - α) * y ^ (-α)) volume 0 (1 / 2) :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).const_mul (1 - α)

private lemma half_piece2_left_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 4 ≤ m) :
    |∫ y in (1 / (m : ℝ))..(2 / (m : ℝ)),
        (α * (1 - y) ^ (α - 1)) * ((m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)))| ≤
      α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by rw [div_le_div_iff₀ hm_pos hm_pos]; linarith
  have h2m_le : 2 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let φ : ℝ → ℝ := fun y ↦ α * (1 - y) ^ (α - 1)
  let d₂ : ℝ → ℝ := fun y ↦ (m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
  have hφ_cont : ContinuousOn φ (Icc 0 (1 / 2)) := continuousOn_phi_half α
  have hd₂_cont : ContinuousOn d₂ (Icc (1 / (m : ℝ)) (1 / 2)) := continuousOn_d2_half hα1 m
  have hint : IntervalIntegrable (fun y ↦ φ y * d₂ y) volume (1 / (m : ℝ)) (2 / (m : ℝ)) :=
    ((hφ_cont.mono (Icc_subset_Icc h1m_pos.le h2m_le)).mul
      (hd₂_cont.mono (Icc_subset_Icc_right h2m_le))).intervalIntegrable_of_Icc h1m_le
  let C : ℝ := (α * (1 / 2 : ℝ) ^ (α - 1)) * ((m : ℝ) * (2 / (m : ℝ)) ^ (1 - α))
  have hconst : ∫ _ in (1 / (m : ℝ))..(2 / (m : ℝ)), C =
      α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have heq : (2 / (m : ℝ) - 1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp [hm_pos.ne']; norm_num
    have hrpow : (2 / (m : ℝ)) ^ (1 - α) = (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
      rw [Real.div_rpow (by norm_num) hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    rw [show C = (α * (1 / 2 : ℝ) ^ (α - 1)) * ((m : ℝ) * (2 / (m : ℝ)) ^ (1 - α)) from rfl, hrpow]
    calc
      (2 / (m : ℝ) - 1 / (m : ℝ)) *
          (α * (1 / 2 : ℝ) ^ (α - 1) * ((m : ℝ) * ((2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α))))) =
        ((2 / (m : ℝ) - 1 / (m : ℝ)) * (m : ℝ)) *
          (α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α))) := by ring
      _ = α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
        rw [heq, one_mul]
  calc
    |∫ y in (1 / (m : ℝ))..(2 / (m : ℝ)), φ y * d₂ y|
      ≤ ∫ y in (1 / (m : ℝ))..(2 / (m : ℝ)), |φ y * d₂ y| :=
        abs_integral_le_integral_abs h1m_le
    _ ≤ ∫ _ in (1 / (m : ℝ))..(2 / (m : ℝ)), C := by
        refine intervalIntegral.integral_mono_on h1m_le hint.abs
          (intervalIntegrable_const (μ := volume)) fun y hy ↦ ?_
        have hy0 : 0 ≤ y - 1 / (m : ℝ) := sub_nonneg.mpr hy.1
        have hd_nn : 0 ≤ d₂ y := mul_nonneg hm_pos.le
          (sub_nonneg.mpr (Real.rpow_le_rpow hy0 (sub_le_self _ h1m_pos.le) h1α.le))
        have hd_le : d₂ y ≤ (m : ℝ) * (2 / (m : ℝ)) ^ (1 - α) := by
          refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
          have hpow_le : y ^ (1 - α) ≤ (2 / (m : ℝ)) ^ (1 - α) :=
            Real.rpow_le_rpow (le_trans h1m_pos.le hy.1) hy.2 h1α.le
          linarith [Real.rpow_nonneg hy0 (1 - α)]
        have hφ_nn : 0 ≤ φ y := by
          dsimp only [φ]
          exact mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hy.2, h2m_le]) _)
        have hφ_le : φ y ≤ α * (1 / 2 : ℝ) ^ (α - 1) := by
          dsimp only [φ]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hy.2, h2m_le]) (by linarith))
            hα0.le
        rw [abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg hd_nn]
        exact mul_le_mul hφ_le hd_le hd_nn (by positivity)
    _ = α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := hconst

private lemma half_piece2_zero_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 4 ≤ m) :
    |∫ y in (0 : ℝ)..(2 / (m : ℝ)), (α * (1 - y) ^ (α - 1)) * ((1 - α) * y ^ (-α))| ≤
      α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_pos : 0 < 2 / (m : ℝ) := div_pos two_pos hm_pos
  have h2m_le : 2 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let φ : ℝ → ℝ := fun y ↦ α * (1 - y) ^ (α - 1)
  let g₂ : ℝ → ℝ := fun y ↦ (1 - α) * y ^ (-α)
  have hφ_cont : ContinuousOn φ (Icc 0 (1 / 2)) := continuousOn_phi_half α
  have hg₂_int : IntervalIntegrable g₂ volume 0 (1 / 2) := intervalIntegrable_g2_half hα1
  have hg₂_sub : IntervalIntegrable g₂ volume 0 (2 / (m : ℝ)) :=
    hg₂_int.mono_set (by
      rw [uIcc_of_le h2m_pos.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Icc_subset_Icc_right h2m_le)
  have hint : IntervalIntegrable (fun y ↦ φ y * g₂ y) volume 0 (2 / (m : ℝ)) :=
    hg₂_sub.continuousOn_mul (by
      rw [uIcc_of_le h2m_pos.le]
      exact hφ_cont.mono (Icc_subset_Icc_right h2m_le))
  have hdom_val : ∫ y in (0 : ℝ)..(2 / (m : ℝ)), (α * (1 / 2 : ℝ) ^ (α - 1)) * g₂ y =
      α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
    rw [intervalIntegral.integral_const_mul]
    have hpow : ∫ y in (0 : ℝ)..(2 / (m : ℝ)), g₂ y = (2 / (m : ℝ)) ^ (1 - α) := by
      dsimp only [g₂]
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < -α)), show -α + 1 = 1 - α by ring,
        Real.zero_rpow h1α.ne', sub_zero]
      field_simp [h1α.ne']
    rw [hpow, Real.div_rpow (by norm_num) hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    ring
  calc
    |∫ y in (0 : ℝ)..(2 / (m : ℝ)), φ y * g₂ y|
      ≤ ∫ y in (0 : ℝ)..(2 / (m : ℝ)), |φ y * g₂ y| :=
        abs_integral_le_integral_abs h2m_pos.le
    _ ≤ ∫ y in (0 : ℝ)..(2 / (m : ℝ)), (α * (1 / 2 : ℝ) ^ (α - 1)) * g₂ y := by
        refine intervalIntegral.integral_mono_on h2m_pos.le hint.abs
          (hg₂_sub.const_mul _) fun y hy ↦ ?_
        have hφ_nn : 0 ≤ φ y := by
          dsimp only [φ]
          exact mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hy.2, h2m_le]) _)
        have hφ_le : φ y ≤ α * (1 / 2 : ℝ) ^ (α - 1) := by
          dsimp only [φ]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hy.2, h2m_le]) (by linarith))
            hα0.le
        have hg_nn : 0 ≤ g₂ y := mul_nonneg h1α.le (Real.rpow_nonneg hy.1 _)
        rw [abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg hg_nn]
        exact mul_le_mul_of_nonneg_right hφ_le hg_nn
    _ = α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := hdom_val

private lemma half_piece2_tail_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 4 ≤ m) :
    |∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ),
        ((α * (1 - y) ^ (α - 1)) * ((m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) -
         (α * (1 - y) ^ (α - 1)) * ((1 - α) * y ^ (-α)))| ≤
      α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h2m_pos : 0 < 2 / (m : ℝ) := div_pos two_pos hm_pos
  have h2m_eq : 2 / (m : ℝ) = 1 / (m : ℝ) + 1 / (m : ℝ) := by ring
  have h1m_le : 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by linarith
  have h2m_le : 2 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let φ : ℝ → ℝ := fun y ↦ α * (1 - y) ^ (α - 1)
  let d₂ : ℝ → ℝ := fun y ↦ (m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
  let g₂ : ℝ → ℝ := fun y ↦ (1 - α) * y ^ (-α)
  let tail : ℝ → ℝ := fun y ↦ (1 - α) * ((y - 1 / (m : ℝ)) ^ (-α) - y ^ (-α))
  have hφ_cont : ContinuousOn φ (Icc 0 (1 / 2)) := continuousOn_phi_half α
  have hd₂_cont : ContinuousOn d₂ (Icc (1 / (m : ℝ)) (1 / 2)) := continuousOn_d2_half hα1 m
  have hg₂_int : IntervalIntegrable g₂ volume 0 (1 / 2) := intervalIntegrable_g2_half hα1
  have hi_d : IntervalIntegrable (fun y ↦ φ y * d₂ y) volume (2 / (m : ℝ)) (1 / 2) :=
    ((hφ_cont.mono (Icc_subset_Icc h2m_pos.le le_rfl)).mul
      (hd₂_cont.mono (Icc_subset_Icc_left h1m_le))).intervalIntegrable_of_Icc h2m_le
  have hi_g : IntervalIntegrable (fun y ↦ φ y * g₂ y) volume (2 / (m : ℝ)) (1 / 2) :=
    (hg₂_int.mono_set (by
      rw [uIcc_of_le h2m_le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Icc_subset_Icc_left h2m_pos.le)).continuousOn_mul (by
      rw [uIcc_of_le h2m_le]
      exact hφ_cont.mono (Icc_subset_Icc_left h2m_pos.le))
  have htail_cont : ContinuousOn tail (Icc (2 / (m : ℝ)) (1 / 2)) :=
    continuousOn_const.mul
      ((ContinuousOn.rpow_const (by fun_prop) fun y hy ↦
          Or.inl (by linarith [hy.1, h1m_pos, h2m_eq])).sub
        (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦
          Or.inl (by linarith [hy.1, h2m_pos])))
  have hdom_int : IntervalIntegrable (fun y ↦ (α * (1 / 2 : ℝ) ^ (α - 1)) * tail y)
      volume (2 / (m : ℝ)) (1 / 2) :=
    (continuousOn_const.mul htail_cont).intervalIntegrable_of_Icc h2m_le
  have htail_val : ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), tail y ≤
      (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
    have h1 : IntervalIntegrable (fun y : ℝ ↦ (y - 1 / (m : ℝ)) ^ (-α))
        volume (2 / (m : ℝ)) (1 / 2) :=
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦
        Or.inl (by linarith [hy.1, h1m_pos, h2m_eq])).intervalIntegrable_of_Icc h2m_le
    have h2 : IntervalIntegrable (fun y : ℝ ↦ y ^ (-α)) volume (2 / (m : ℝ)) (1 / 2) :=
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦
        Or.inl (by linarith [hy.1, h2m_pos])).intervalIntegrable_of_Icc h2m_le
    have hcomp : ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), (y - 1 / (m : ℝ)) ^ (-α) =
        ∫ u in (1 / (m : ℝ))..(1 / 2 - 1 / (m : ℝ)), u ^ (-α) := by
      have hc := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-α))
        (1 / (m : ℝ)) (a := 2 / (m : ℝ)) (b := 1 / 2)
      rw [show 2 / (m : ℝ) - 1 / (m : ℝ) = 1 / (m : ℝ) by ring] at hc; exact hc
    have h12m_ge : 1 / (m : ℝ) ≤ 1 / 2 - 1 / (m : ℝ) := by linarith [h2m_le, h2m_eq]
    have hI1 : ∫ u in (1 / (m : ℝ))..(1 / 2 - 1 / (m : ℝ)), u ^ (-α) =
        ((1 / 2 - 1 / (m : ℝ)) ^ (1 - α) - (1 / (m : ℝ)) ^ (1 - α)) / (1 - α) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -α)), show -α + 1 = 1 - α by ring]
    have hI2 : ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), y ^ (-α) =
        ((1 / 2 : ℝ) ^ (1 - α) - (2 / (m : ℝ)) ^ (1 - α)) / (1 - α) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -α)), show -α + 1 = 1 - α by ring]
    dsimp only [tail]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1 h2, hcomp, hI1, hI2]
    have hpow_cmp : (1 / 2 - 1 / (m : ℝ)) ^ (1 - α) ≤ (1 / 2 : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow (by linarith [h1m_pos, h12m_ge]) (by linarith) h1α.le
    have h1m_nn : 0 ≤ (1 / (m : ℝ)) ^ (1 - α) := Real.rpow_nonneg h1m_pos.le _
    have h2m_pow : (2 / (m : ℝ)) ^ (1 - α) = (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
      rw [Real.div_rpow (by norm_num) hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    have hcalc : (1 - α) * (((1 / 2 - 1 / (m : ℝ)) ^ (1 - α) - (1 / (m : ℝ)) ^ (1 - α)) /
          (1 - α) - ((1 / 2 : ℝ) ^ (1 - α) - (2 / (m : ℝ)) ^ (1 - α)) / (1 - α)) =
        ((1 / 2 - 1 / (m : ℝ)) ^ (1 - α) - (1 / 2 : ℝ) ^ (1 - α)) -
          (1 / (m : ℝ)) ^ (1 - α) + (2 / (m : ℝ)) ^ (1 - α) := by
      field_simp [h1α.ne']; ring
    rw [hcalc, h2m_pow]
    linarith
  have hC_pos : 0 < α * (1 / 2 : ℝ) ^ (α - 1) := by positivity
  calc
    |∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), (φ y * d₂ y - φ y * g₂ y)|
      ≤ ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), |φ y * d₂ y - φ y * g₂ y| :=
        abs_integral_le_integral_abs h2m_le
    _ ≤ ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), (α * (1 / 2 : ℝ) ^ (α - 1)) * tail y := by
        refine intervalIntegral.integral_mono_on h2m_le (hi_d.sub hi_g).abs hdom_int fun y hy ↦ ?_
        have hy_sub_pos : 0 < y - 1 / (m : ℝ) := by linarith [hy.1, h1m_pos, h2m_eq]
        have hmvt := mvt_diff_rpow_Ioo h1α (by linarith) hy_sub_pos
          (by linarith : y - 1 / (m : ℝ) < y)
        have heq : (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) / (y - (y - 1 / (m : ℝ))) =
            d₂ y := by
          dsimp only [d₂]; field_simp [hm_pos.ne']; ring_nf
        rw [heq, show 1 - α - 1 = -α by ring] at hmvt
        have hdiff_nn : 0 ≤ d₂ y - g₂ y := by dsimp only [g₂]; linarith [hmvt.1]
        have hdiff_le : d₂ y - g₂ y ≤ tail y := by dsimp only [tail, g₂]; linarith [hmvt.2]
        have hφ_nn : 0 ≤ φ y := by
          dsimp only [φ]
          exact mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hy.2]) _)
        have hφ_le : φ y ≤ α * (1 / 2 : ℝ) ^ (α - 1) := by
          dsimp only [φ]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hy.2]) (by linarith)) hα0.le
        rw [← mul_sub, abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg hdiff_nn]
        exact mul_le_mul hφ_le hdiff_le hdiff_nn hC_pos.le
    _ = (α * (1 / 2 : ℝ) ^ (α - 1)) * ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), tail y :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (α * (1 / 2 : ℝ) ^ (α - 1)) * ((2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α))) :=
        mul_le_mul_of_nonneg_left htail_val hC_pos.le
    _ = α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by ring

private lemma half_piece2_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 4 ≤ m) :
    |(m : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        α * (1 - y) ^ (α - 1) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) -
      α * (1 - α) * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α))| ≤
      3 * α * (1 / 2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * (m : ℝ) ^ (-(1 - α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h2m_pos : 0 < 2 / (m : ℝ) := div_pos two_pos hm_pos
  have h1m_le : 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by rw [div_le_div_iff₀ hm_pos hm_pos]; linarith
  have h2m_le : 2 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let φ : ℝ → ℝ := fun y ↦ α * (1 - y) ^ (α - 1)
  let d₂ : ℝ → ℝ := fun y ↦ (m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
  let g₂ : ℝ → ℝ := fun y ↦ (1 - α) * y ^ (-α)
  have hφ_cont : ContinuousOn φ (Icc 0 (1 / 2)) := continuousOn_phi_half α
  have hd₂_cont : ContinuousOn d₂ (Icc (1 / (m : ℝ)) (1 / 2)) := continuousOn_d2_half hα1 m
  have hg₂_int : IntervalIntegrable g₂ volume 0 (1 / 2) := intervalIntegrable_g2_half hα1
  have hi_d1 : IntervalIntegrable (fun y ↦ φ y * d₂ y) volume (1 / (m : ℝ)) (2 / (m : ℝ)) :=
    ((hφ_cont.mono (Icc_subset_Icc h1m_pos.le h2m_le)).mul
      (hd₂_cont.mono (Icc_subset_Icc_right h2m_le))).intervalIntegrable_of_Icc h1m_le
  have hi_d2 : IntervalIntegrable (fun y ↦ φ y * d₂ y) volume (2 / (m : ℝ)) (1 / 2) :=
    ((hφ_cont.mono (Icc_subset_Icc h2m_pos.le le_rfl)).mul
      (hd₂_cont.mono (Icc_subset_Icc_left h1m_le))).intervalIntegrable_of_Icc h2m_le
  have hi_g1 : IntervalIntegrable (fun y ↦ φ y * g₂ y) volume 0 (2 / (m : ℝ)) :=
    (hg₂_int.mono_set (by
      rw [uIcc_of_le h2m_pos.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Icc_subset_Icc_right h2m_le)).continuousOn_mul (by
      rw [uIcc_of_le h2m_pos.le]; exact hφ_cont.mono (Icc_subset_Icc_right h2m_le))
  have hi_g2 : IntervalIntegrable (fun y ↦ φ y * g₂ y) volume (2 / (m : ℝ)) (1 / 2) :=
    (hg₂_int.mono_set (by
      rw [uIcc_of_le h2m_le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Icc_subset_Icc_left h2m_pos.le)).continuousOn_mul (by
      rw [uIcc_of_le h2m_le]; exact hφ_cont.mono (Icc_subset_Icc_left h2m_pos.le))
  have hL_cong : (m : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        α * (1 - y) ^ (α - 1) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) =
      ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), φ y * d₂ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [φ, d₂]; ring
  have hL_eq : (m : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        α * (1 - y) ^ (α - 1) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) =
      (∫ y in (1 / (m : ℝ))..(2 / (m : ℝ)), φ y * d₂ y) +
        ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), φ y * d₂ y := by
    rw [hL_cong, ← intervalIntegral.integral_add_adjacent_intervals hi_d1 hi_d2]
  have hR_cong : α * (1 - α) * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)) =
      ∫ y in (0 : ℝ)..(1 / 2 : ℝ), φ y * g₂ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [φ, g₂]; ring
  have hR_eq : α * (1 - α) * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)) =
      (∫ y in (0 : ℝ)..(2 / (m : ℝ)), φ y * g₂ y) +
        ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), φ y * g₂ y := by
    rw [hR_cong, ← intervalIntegral.integral_add_adjacent_intervals hi_g1 hi_g2]
  have heq : (∫ y in (1 / (m : ℝ))..(2 / (m : ℝ)), φ y * d₂ y) +
        (∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), φ y * d₂ y) -
        ((∫ y in (0 : ℝ)..(2 / (m : ℝ)), φ y * g₂ y) +
        ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), φ y * g₂ y) =
      (∫ y in (1 / (m : ℝ))..(2 / (m : ℝ)), φ y * d₂ y) -
        (∫ y in (0 : ℝ)..(2 / (m : ℝ)), φ y * g₂ y) +
        ∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), (φ y * d₂ y - φ y * g₂ y) := by
    rw [intervalIntegral.integral_sub hi_d2 hi_g2]
    ring
  rw [hL_eq, hR_eq, heq]
  have h1 := half_piece2_left_bound hα0 hα1 hm
  have h2 := half_piece2_zero_bound hα0 hα1 hm
  have h3 := half_piece2_tail_bound hα0 hα1 hm
  linarith [abs_add_le ((∫ y in (1 / (m : ℝ))..(2 / (m : ℝ)), φ y * d₂ y) -
      ∫ y in (0 : ℝ)..(2 / (m : ℝ)), φ y * g₂ y)
      (∫ y in (2 / (m : ℝ))..(1 / 2 : ℝ), (φ y * d₂ y - φ y * g₂ y)),
    abs_sub (∫ y in (1 / (m : ℝ))..(2 / (m : ℝ)), φ y * d₂ y)
      (∫ y in (0 : ℝ)..(2 / (m : ℝ)), φ y * g₂ y)]

/-- Quantitative error estimate for the left half-integral $K_0$ on $[1/m, 1/2]$ ($m \ge 4$):
$\bigl|K_0 - \alpha(1 - \alpha) \int_0^{1/2} (1 - y)^{\alpha - 1} y^{-\alpha}\,dy\bigr| \le
\mathrm{halfKernelConst}(\alpha) \, m^{-(1-\alpha)}$. -/
theorem abs_half_scaledEMKernel_sub_beta_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 4 ≤ m) :
    |(m : ℝ) ^ 2 * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel α m y) -
      α * (1 - α) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)| ≤
      halfKernelConst α * (m : ℝ) ^ (-(1 - α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let d₁ : ℝ → ℝ := fun y ↦ (m : ℝ) * ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α)
  let d₂ : ℝ → ℝ := fun y ↦ (m : ℝ) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))
  let e₁ : ℝ → ℝ := fun y ↦ d₁ y - α * (1 - y) ^ (α - 1)
  have hd₁_cont : ContinuousOn d₁ (Icc (1 / (m : ℝ)) (1 / 2)) :=
    continuousOn_const.mul
      ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le).continuousOn.sub
        (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le).continuousOn)
  have hd₂_cont : ContinuousOn d₂ (Icc (1 / (m : ℝ)) (1 / 2)) := continuousOn_d2_half hα1 m
  have hφ_cont : ContinuousOn (fun y : ℝ ↦ α * (1 - y) ^ (α - 1)) (Icc (1 / (m : ℝ)) (1 / 2)) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl (by linarith [hy.2]))
  have hi_prod : IntervalIntegrable (fun y ↦ d₁ y * d₂ y) volume (1 / (m : ℝ)) (1 / 2) :=
    (hd₁_cont.mul hd₂_cont).intervalIntegrable_of_Icc h1m_le
  have hi_mid : IntervalIntegrable (fun y ↦ α * (1 - y) ^ (α - 1) * d₂ y)
      volume (1 / (m : ℝ)) (1 / 2) := (hφ_cont.mul hd₂_cont).intervalIntegrable_of_Icc h1m_le
  have hL_eq : (m : ℝ) ^ 2 * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel α m y) =
      ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₁ y * d₂ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [d₁, d₂]; rw [scaledEMKernel_def]; ring
  have hsplit : (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₁ y * d₂ y) -
        (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), α * (1 - y) ^ (α - 1) * d₂ y) =
      ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y := by
    rw [← intervalIntegral.integral_sub hi_prod hi_mid]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [e₁]; ring
  have hP1 : |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y| ≤
      α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * (m : ℝ) ^ (-(1 - α)) := by
    have he_int : IntervalIntegrable (fun y ↦ e₁ y * d₂ y) volume (1 / (m : ℝ)) (1 / 2) :=
      ((hd₁_cont.sub hφ_cont).mul hd₂_cont).intervalIntegrable_of_Icc h1m_le
    have hdom_int : IntervalIntegrable
        (fun y ↦ (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) * d₂ y)
        volume (1 / (m : ℝ)) (1 / 2) :=
      (continuousOn_const.mul hd₂_cont).intervalIntegrable_of_Icc h1m_le
    have hmono : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), |e₁ y * d₂ y| ≤
        ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
          (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) * d₂ y := by
      refine intervalIntegral.integral_mono_on h1m_le he_int.abs hdom_int fun y hy ↦ ?_
      have hd_nn : 0 ≤ d₂ y := mul_nonneg hm_pos.le
        (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hy.1)
          (sub_le_self _ (by positivity)) h1α.le))
      rw [abs_mul, abs_of_nonneg hd_nn]
      exact mul_le_mul_of_nonneg_right (mvt_diff1_bound hα0 hα1 hm hy) hd_nn
    rw [intervalIntegral.integral_const_mul] at hmono
    have hd2_int_le := integral_diff2_half_le hα1 hm
    have hdd : ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₂ y =
        (m : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
          (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) := by
      dsimp only [d₂]; rw [intervalIntegral.integral_const_mul]
    have hC_nn : 0 ≤ α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ) := by positivity
    have hm_le_pow : (m : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ) ^ (-(1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    rw [Real.rpow_neg_one] at hm_le_pow
    have hinv1 : (m : ℝ)⁻¹ ≤ 1 := by simpa [one_div] using div_le_one_of_le₀ hm1 hm_pos.le
    calc
      |∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y|
        ≤ ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), |e₁ y * d₂ y| :=
          abs_integral_le_integral_abs h1m_le
      _ ≤ (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) *
            ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₂ y := hmono
      _ = (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) *
            ((m : ℝ) * ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
              (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) := by rw [hdd]
      _ ≤ (α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) / (m : ℝ)) * 1 := by gcongr
      _ = α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * (m : ℝ)⁻¹ * 1 := by ring
      _ ≤ α * (1 - α) * (1 / 2 : ℝ) ^ (α - 2) * (m : ℝ) ^ (-(1 - α)) := by
          rw [mul_one]; gcongr
  have hP2 := half_piece2_bound hα0 hα1 hm
  have hP2_rw : (m : ℝ) * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ),
        α * (1 - y) ^ (α - 1) * (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))) =
      ∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), α * (1 - y) ^ (α - 1) * d₂ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [d₂]; ring
  rw [hP2_rw] at hP2
  rw [hL_eq]
  have hcomb : (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), d₁ y * d₂ y) -
        α * (1 - α) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α) =
      (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y) +
        ((∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), α * (1 - y) ^ (α - 1) * d₂ y) -
          α * (1 - α) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)) := by
    linarith [hsplit]
  rw [hcomb]
  unfold halfKernelConst
  linarith [abs_add_le (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), e₁ y * d₂ y)
    ((∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), α * (1 - y) ^ (α - 1) * d₂ y) -
      α * (1 - α) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)), hP1, hP2]

private lemma abs_right_scaledEMKernel_sub_beta_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 4 ≤ m) :
    |(m : ℝ) ^ 2 * (∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y) -
      α * (1 - α) * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)| ≤
      (halfKernelConst (1 - α) + 4 * α * (1 - α)) * (m : ℝ) ^ (-α) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_pos
  have h1m_half : 1 / (m : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 / 2 + 1 / (m : ℝ) := by linarith
  have htop_le : 1 / 2 + 1 / (m : ℝ) ≤ 3 / 4 := by
    have : 1 / (m : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
    linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsym_int : ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y =
      ∫ x in (1 / (m : ℝ))..(1 / 2 + 1 / (m : ℝ)), scaledEMKernel (1 - α) m x := by
    have hc := intervalIntegral.integral_comp_sub_left (scaledEMKernel (1 - α) m)
      (1 + 1 / (m : ℝ)) (a := 1 / 2) (b := 1)
    rw [show 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) by ring,
      show 1 + 1 / (m : ℝ) - 1 / 2 = 1 / 2 + 1 / (m : ℝ) by ring] at hc
    calc
      ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y =
        ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel (1 - α) m (1 - y + 1 / (m : ℝ)) :=
          intervalIntegral.integral_congr fun y _ ↦ (scaledEMKernel_symm α m y).symm
      _ = ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel (1 - α) m (1 + 1 / (m : ℝ) - y) :=
          intervalIntegral.integral_congr fun y _ ↦ by ring_nf
      _ = ∫ x in (1 / (m : ℝ))..(1 / 2 + 1 / (m : ℝ)), scaledEMKernel (1 - α) m x := hc
  have hcont_r : ContinuousOn (scaledEMKernel (1 - α) m) (Icc (1 / (m : ℝ)) 1) :=
    continuousOn_scaledEMKernel h1α (by linarith) m
  have hsplit_sym : ∫ x in (1 / (m : ℝ))..(1 / 2 + 1 / (m : ℝ)), scaledEMKernel (1 - α) m x =
      (∫ x in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel (1 - α) m x) +
        ∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), scaledEMKernel (1 - α) m x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_r.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc h1m_half)
      ((hcont_r.mono (Icc_subset_Icc h1m_half (by linarith))).intervalIntegrable_of_Icc
        hhalf_le)).symm
  have hbeta_sym : ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) =
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 - x) ^ ((1 - α) - 1) * x ^ (-(1 - α)) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ (1 - x) ^ ((1 - α) - 1) * x ^ (-(1 - α))) 1 (a := 1 / 2) (b := 1)
    rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show (1 : ℝ) - (1 - y) = y by ring, show (1 - α) - 1 = -α by ring,
      show -(1 - α) = α - 1 by ring, mul_comm]
  have htail_strip : |(m : ℝ) ^ 2 * ∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)),
        scaledEMKernel (1 - α) m x| ≤ 4 * α * (1 - α) * (m : ℝ) ^ (-α) := by
    have hint : IntervalIntegrable (fun x ↦ (m : ℝ) ^ 2 * scaledEMKernel (1 - α) m x)
        volume (1 / 2) (1 / 2 + 1 / (m : ℝ)) :=
      ((hcont_r.mono (Icc_subset_Icc h1m_half (by linarith))).const_mul _).intervalIntegrable_of_Icc
        hhalf_le
    have hconst : ∫ _ in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), (4 * α * (1 - α) : ℝ) =
        4 * α * (1 - α) / (m : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono : ∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)),
          |(m : ℝ) ^ 2 * scaledEMKernel (1 - α) m x| ≤
        ∫ _ in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), (4 * α * (1 - α) : ℝ) := by
      refine intervalIntegral.integral_mono_on hhalf_le hint.abs intervalIntegrable_const
        fun x hx ↦ ?_
      have h1x_pos : 0 < 1 - x := by linarith [hx.2, htop_le]
      have h1x_ge : (1 / 4 : ℝ) ≤ 1 - x := by linarith [hx.2, htop_le]
      have hx_sub_pos : 0 < x - 1 / (m : ℝ) := by linarith [hx.1, h1m_half]
      have hx_sub_ge : (1 / 4 : ℝ) ≤ x - 1 / (m : ℝ) := by
        have : 1 / (m : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
        linarith [hx.1]
      have hmvt1 := mvt_diff_rpow_Ioo h1α (by linarith) h1x_pos
        (by linarith : 1 - x < 1 - x + 1 / (m : ℝ))
      have hmvt2 := mvt_diff_rpow_Ioo hα0 hα1.le hx_sub_pos
        (by linarith : x - 1 / (m : ℝ) < x)
      have heq1 : ((1 - x + 1 / (m : ℝ)) ^ (1 - α) - (1 - x) ^ (1 - α)) /
            (1 - x + 1 / (m : ℝ) - (1 - x)) =
          (m : ℝ) * ((1 - x + 1 / (m : ℝ)) ^ (1 - α) - (1 - x) ^ (1 - α)) := by
        field_simp [hm_pos.ne']; ring_nf
      have heq2 : (x ^ α - (x - 1 / (m : ℝ)) ^ α) / (x - (x - 1 / (m : ℝ))) =
          (m : ℝ) * (x ^ α - (x - 1 / (m : ℝ)) ^ α) := by
        field_simp [hm_pos.ne']; ring_nf
      rw [heq1] at hmvt1; rw [heq2] at hmvt2
      have hf1_nn : 0 ≤ (m : ℝ) * ((1 - x + 1 / (m : ℝ)) ^ (1 - α) - (1 - x) ^ (1 - α)) :=
        mul_nonneg hm_pos.le (sub_nonneg.mpr (Real.rpow_le_rpow h1x_pos.le (by linarith) h1α.le))
      have hf2_nn : 0 ≤ (m : ℝ) * (x ^ α - (x - 1 / (m : ℝ)) ^ α) :=
        mul_nonneg hm_pos.le (sub_nonneg.mpr (Real.rpow_le_rpow hx_sub_pos.le (by linarith) hα0.le))
      have hf1_le : (m : ℝ) * ((1 - x + 1 / (m : ℝ)) ^ (1 - α) - (1 - x) ^ (1 - α)) ≤
          (1 - α) * (1 / 4 : ℝ) ^ (-α) := by
        have hp : (1 - x) ^ (1 - α - 1) ≤ (1 / 4 : ℝ) ^ (-α) := by
          rw [show 1 - α - 1 = -α by ring]
          exact Real.rpow_le_rpow_of_nonpos (by norm_num) h1x_ge (by linarith)
        linarith [hmvt1.2, mul_le_mul_of_nonneg_left hp h1α.le]
      have hf2_le : (m : ℝ) * (x ^ α - (x - 1 / (m : ℝ)) ^ α) ≤ α * (1 / 4 : ℝ) ^ (α - 1) := by
        have hp : (x - 1 / (m : ℝ)) ^ (α - 1) ≤ (1 / 4 : ℝ) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hx_sub_ge (by linarith)
        linarith [hmvt2.2, mul_le_mul_of_nonneg_left hp hα0.le]
      have hprod_eq : (m : ℝ) ^ 2 * scaledEMKernel (1 - α) m x =
          ((m : ℝ) * ((1 - x + 1 / (m : ℝ)) ^ (1 - α) - (1 - x) ^ (1 - α))) *
            ((m : ℝ) * (x ^ α - (x - 1 / (m : ℝ)) ^ α)) := by
        simp only [scaledEMKernel_def, sub_sub_cancel]; ring
      have h4_eq : (1 / 4 : ℝ) ^ (-α) * (1 / 4 : ℝ) ^ (α - 1) = 4 := by
        rw [← Real.rpow_add (by norm_num), show -α + (α - 1) = -1 by ring, Real.rpow_neg_one]
        norm_num
      rw [hprod_eq, abs_of_nonneg (mul_nonneg hf1_nn hf2_nn)]
      calc
        ((m : ℝ) * ((1 - x + 1 / (m : ℝ)) ^ (1 - α) - (1 - x) ^ (1 - α))) *
            ((m : ℝ) * (x ^ α - (x - 1 / (m : ℝ)) ^ α))
          ≤ ((1 - α) * (1 / 4 : ℝ) ^ (-α)) * (α * (1 / 4 : ℝ) ^ (α - 1)) :=
            mul_le_mul hf1_le hf2_le hf2_nn (by positivity)
        _ = α * (1 - α) * ((1 / 4 : ℝ) ^ (-α) * (1 / 4 : ℝ) ^ (α - 1)) := by ring
        _ = 4 * α * (1 - α) := by rw [h4_eq]; ring
    have hm_le : (m : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    rw [Real.rpow_neg_one] at hm_le
    rw [← intervalIntegral.integral_const_mul]
    calc
      |∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), (m : ℝ) ^ 2 * scaledEMKernel (1 - α) m x|
        ≤ ∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)),
            |(m : ℝ) ^ 2 * scaledEMKernel (1 - α) m x| :=
          abs_integral_le_integral_abs hhalf_le
      _ ≤ ∫ _ in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), (4 * α * (1 - α) : ℝ) := hmono
      _ = 4 * α * (1 - α) / (m : ℝ) := hconst
      _ = 4 * α * (1 - α) * (m : ℝ)⁻¹ := by ring
      _ ≤ 4 * α * (1 - α) * (m : ℝ) ^ (-α) := by gcongr
  have hleft := abs_half_scaledEMKernel_sub_beta_le h1α (by linarith) hm
  rw [show 1 - (1 - α) = α by ring, mul_comm (1 - α) α] at hleft
  rw [hsym_int, hsplit_sym, hbeta_sym, mul_add]
  have hcomb : ((m : ℝ) ^ 2 * ∫ x in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel (1 - α) m x) +
        ((m : ℝ) ^ 2 * ∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), scaledEMKernel (1 - α) m x) -
        α * (1 - α) * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 - x) ^ ((1 - α) - 1) * x ^ (-(1 - α)) =
      (((m : ℝ) ^ 2 * ∫ x in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel (1 - α) m x) -
        α * (1 - α) * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 - x) ^ ((1 - α) - 1) * x ^ (-(1 - α))) +
        (m : ℝ) ^ 2 * ∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)), scaledEMKernel (1 - α) m x := by
    ring
  rw [hcomb]
  refine (abs_add_le _ _).trans ?_
  calc
    |((m : ℝ) ^ 2 * ∫ x in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel (1 - α) m x) -
          α * (1 - α) * ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
            (1 - x) ^ ((1 - α) - 1) * x ^ (-(1 - α))| +
        |(m : ℝ) ^ 2 * ∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / (m : ℝ)),
          scaledEMKernel (1 - α) m x|
      ≤ halfKernelConst (1 - α) * (m : ℝ) ^ (-α) + 4 * α * (1 - α) * (m : ℝ) ^ (-α) :=
        add_le_add hleft htail_strip
    _ = (halfKernelConst (1 - α) + 4 * α * (1 - α)) * (m : ℝ) ^ (-α) := by ring

/-- Convergence of the right half-integral $K_1$ as $m \to \infty$ for $\alpha \in (0, 1)$:
$m^2 \int_{1/2}^1 \mathrm{scaledEMKernel}_\alpha(m, y)\,dy \to
\alpha(1 - \alpha) \int_{1/2}^1 (1 - y)^{\alpha - 1} y^{-\alpha}\,dy$. -/
theorem tendsto_half_scaledEMKernel_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y) atTop
      (𝓝 (α * (1 - α) * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α))) := by
  have hlim : Tendsto (fun m : ℕ ↦ (halfKernelConst (1 - α) + 4 * α * (1 - α)) * (m : ℝ) ^ (-α))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).const_mul
        (halfKernelConst (1 - α) + 4 * α * (1 - α))
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N 4, fun m hm ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd := abs_right_scaledEMKernel_sub_beta_le hα0 hα1 (le_trans (le_max_right N 4) hm)
  have hN' := hN m (le_trans (le_max_left N 4) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have := halfKernelConst_pos (sub_pos.mpr hα1) (by linarith)
    positivity)] at hN'
  exact hbd.trans_lt hN'

/-- Elementary lower bound $m^{-\alpha} + m^{-(1-\alpha)} \ge \frac{2}{3}$ for $m \in \{1, 2, 3\}$
and $\alpha \in (0, 1)$. -/
lemma pow_neg_sum_ge_two_thirds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
    (2 / 3 : ℝ) ≤ (m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
  have h3_eq : (3 : ℝ) ^ (-1 : ℝ) = 1 / 3 := by norm_num
  have h1 : (1 / 3 : ℝ) ≤ (m : ℝ) ^ (-α) := by
    have hpow : (3 : ℝ) ^ (-1 : ℝ) ≤ (3 : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [h3_eq] at hpow
    have hpow2 : (3 : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hm_le (by linarith)
    linarith
  have h2 : (1 / 3 : ℝ) ≤ (m : ℝ) ^ (-(1 - α)) := by
    have hpow : (3 : ℝ) ^ (-1 : ℝ) ≤ (3 : ℝ) ^ (-(1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [h3_eq] at hpow
    have hpow2 : (3 : ℝ) ^ (-(1 - α)) ≤ (m : ℝ) ^ (-(1 - α)) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hm_le (by linarith)
    linarith
  linarith

/-- Explicit constant for the main integral asymptotic error. -/
noncomputable def mainIntegralConst (α : ℝ) : ℝ :=
  max (max (halfKernelConst α) (halfKernelConst (1 - α) + 4 * α * (1 - α)))
    ((3 / 2 : ℝ) * max (fIntError α 1) (max (fIntError α 2) (fIntError α 3)))

/-- Definitional unfolding of `DiscreteFractional.mainIntegralConst`. -/
lemma mainIntegralConst_def (α : ℝ) :
    mainIntegralConst α =
      max (max (halfKernelConst α) (halfKernelConst (1 - α) + 4 * α * (1 - α)))
        ((3 / 2 : ℝ) * max (fIntError α 1) (max (fIntError α 2) (fIntError α 3))) := rfl

/-- Nonnegativity of `mainIntegralConst α` for every `α : ℝ`. -/
lemma mainIntegralConst_nonneg (α : ℝ) : 0 ≤ mainIntegralConst α :=
  le_trans (mul_nonneg (by norm_num) (le_max_of_le_left (abs_nonneg _))) (le_max_right _ _)

/-- Quantitative asymptotic bound for the main Euler–Maclaurin integral
($0 < \alpha < 1$, $m \ge 1$):
$\bigl|m \int_1^m f(x)\,dx - \Gamma(1+\alpha)\Gamma(2-\alpha)\bigr| \le
\mathrm{mainIntegralConst}(\alpha) \bigl(m^{-\alpha} + m^{-(1-\alpha)}\bigr)$. -/
theorem abs_mul_integral_emKernel_sub_gamma_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    |(m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) -
      Real.Gamma (1 + α) * Real.Gamma (2 - α)| ≤
      mainIntegralConst α * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) := by
  by_cases hm4 : 4 ≤ m
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1m_half : 1 / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos two_pos]
      have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      linarith
    have hcont := continuousOn_scaledEMKernel hα0 hα1 m
    have hsplit1 : ∫ y in (1 / (m : ℝ))..1, scaledEMKernel α m y =
        (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel α m y) +
          ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc h1m_half)
        ((hcont.mono (Icc_subset_Icc_left h1m_half)).intervalIntegrable_of_Icc
          (by norm_num))).symm
    have hbeta_int : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (α - 1) * y ^ (-α))
        volume 0 1 := by
      have heq : (fun y : ℝ ↦ (1 - y) ^ (α - 1) * y ^ (-α)) =
          fun y : ℝ ↦ y ^ ((1 - α) - 1) * (1 - y) ^ (α - 1) := by
        ext y; rw [mul_comm, show (1 - α) - 1 = -α by ring]
      rw [heq]
      exact TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (sub_pos.mpr hα1) hα0
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hsplit2 : ∫ y in (0 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) =
        (∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)) +
          ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hbeta_int.mono_set (by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right (by norm_num)))
        (hbeta_int.mono_set (by
          rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left (by norm_num)))).symm
    rw [mul_integral_emKernel_eq α hm, hsplit1, ← alpha_mul_one_sub_alpha_mul_beta_eq hα0 hα1,
      hsplit2]
    have hK0 := abs_half_scaledEMKernel_sub_beta_le hα0 hα1 hm4
    have hK1 := abs_right_scaledEMKernel_sub_beta_le hα0 hα1 hm4
    have hc0 : halfKernelConst α ≤ mainIntegralConst α :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hc1 : halfKernelConst (1 - α) + 4 * α * (1 - α) ≤ mainIntegralConst α :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hm_nn0 : 0 ≤ (m : ℝ) ^ (-α) := Real.rpow_nonneg hm_pos.le _
    have hm_nn1 : 0 ≤ (m : ℝ) ^ (-(1 - α)) := Real.rpow_nonneg hm_pos.le _
    have heq : (m : ℝ) ^ 2 * ((∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel α m y) +
          ∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y) -
        α * (1 - α) * ((∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)) +
          ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)) =
      ((m : ℝ) ^ 2 * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel α m y) -
        α * (1 - α) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α)) +
      ((m : ℝ) ^ 2 * (∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y) -
        α * (1 - α) * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α)) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    calc
      |((m : ℝ) ^ 2 * (∫ y in (1 / (m : ℝ))..(1 / 2 : ℝ), scaledEMKernel α m y) -
            α * (1 - α) * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (1 - y) ^ (α - 1) * y ^ (-α))| +
          |((m : ℝ) ^ 2 * (∫ y in (1 / 2 : ℝ)..1, scaledEMKernel α m y) -
            α * (1 - α) * ∫ y in (1 / 2 : ℝ)..1, (1 - y) ^ (α - 1) * y ^ (-α))|
        ≤ halfKernelConst α * (m : ℝ) ^ (-(1 - α)) +
            (halfKernelConst (1 - α) + 4 * α * (1 - α)) * (m : ℝ) ^ (-α) := add_le_add hK0 hK1
      _ ≤ mainIntegralConst α * (m : ℝ) ^ (-(1 - α)) +
            mainIntegralConst α * (m : ℝ) ^ (-α) := by gcongr
      _ = mainIntegralConst α * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) := by ring
  · have hm3 : m ≤ 3 := by omega
    have hpow_ge := pow_neg_sum_ge_two_thirds hα0 hα1 hm hm3
    have herr_le : fIntError α m ≤ max (fIntError α 1) (max (fIntError α 2) (fIntError α 3)) := by
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hc_ge : (3 / 2 : ℝ) * max (fIntError α 1) (max (fIntError α 2) (fIntError α 3)) ≤
        mainIntegralConst α := le_max_right _ _
    have hc_nn : 0 ≤ mainIntegralConst α :=
      le_trans (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) herr_le)) hc_ge
    rw [← fIntError_def]
    calc
      fIntError α m = (3 / 2 : ℝ) * fIntError α m * (2 / 3 : ℝ) := by ring
      _ ≤ mainIntegralConst α * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) :=
          mul_le_mul (le_trans (mul_le_mul_of_nonneg_left herr_le (by norm_num)) hc_ge)
            hpow_ge (by norm_num) hc_nn

/-- Convergence of $m \int_1^m f(x)\,dx \to \Gamma(1+\alpha)\Gamma(2-\alpha)$ as $m \to \infty$
for $\alpha \in (0, 1)$. -/
theorem tendsto_mul_integral_emKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * ∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) atTop
      (𝓝 (Real.Gamma (1 + α) * Real.Gamma (2 - α))) := by
  have hlim : Tendsto (fun m : ℕ ↦ mainIntegralConst α * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))))
      atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, add_zero, mul_zero] using
      (h1.add h2).const_mul (mainIntegralConst α)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd := abs_mul_integral_emKernel_sub_gamma_le hα0 hα1 (le_trans (le_max_right N 1) hm)
  have hN' := hN m (le_trans (le_max_left N 1) hm)
  have hpos : 0 ≤ mainIntegralConst α * ((m : ℝ) ^ (-α) + (m : ℝ) ^ (-(1 - α))) :=
    le_trans (abs_nonneg _) hbd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hN'
  exact hbd.trans_lt hN'

end Papers.arxiv_2107_10489.DiscreteFractional
