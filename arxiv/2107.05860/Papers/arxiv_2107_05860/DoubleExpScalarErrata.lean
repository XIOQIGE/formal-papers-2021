module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.HardyStrip
public import Papers.arxiv_2107_05860.DoubleExpSubstrip

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Counterexamples to Section 4.2 Intermediate Inequalities (L610, L645, L654)

This module provides compiling counterexamples under all standing assumptions of Section 4.2 of
Lidia Aceto and Paolo Novati, *"Exponentially convergent trapezoidal rules to approximate
fractional powers of operators"* (`arXiv:2107.05860v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_05860.not_forall_hardyStripNorm_deIntegrandComplex_le_L610`: counterexample
  to the unrestricted L610 bound $\mathcal{N}(g_{\lambda,\psi_{DE}}, d) \le
  \frac{\xi(d)}{\alpha(1-\alpha)}\lambda^{-\alpha}$ as $d \to (\mathrm{Im}\,x_0)^-$ when
  $\lambda \ne \tau$.
* `Papers.arxiv_2107_05860.not_forall_leftTruncError_deIntegrand_le_L645`: counterexample to
  the unrestricted L645 left-tail bound ($M \ge 1$) when $\alpha < 1/(2\pi)$ and $M h$ is small.
* `Papers.arxiv_2107_05860.not_forall_rightTruncError_deIntegrand_le`: symmetric counterexample
  to the unrestricted right-tail bound ($N \ge 1$) when $1 - \alpha < 1/(2\pi)$ and $N h$ is small.
* `Papers.arxiv_2107_05860.not_forall_rightTruncError_le_mul_h_L654`: counterexample to the
  stray factor $h$ in the L654 right-tail integral bound ($N \ge 1$).

## Source correspondence

* `Aceto_Novati_ArXiv2021.tex` L610: `not_forall_hardyStripNorm_deIntegrandComplex_le_L610`.
* `Aceto_Novati_ArXiv2021.tex` L641–646: `not_forall_leftTruncError_deIntegrand_le_L645`,
  `not_forall_rightTruncError_deIntegrand_le`.
* `Aceto_Novati_ArXiv2021.tex` L654: `not_forall_rightTruncError_le_mul_h_L654`.

## Formalization Notes

* Every counterexample in this module is paired with its sharp repaired theorem in
  `Papers.arxiv_2107_05860.DoubleExpScalar`.
-/

public section

namespace Papers.arxiv_2107_05860

open MeasureTheory Filter Set Quadrature
open scoped Topology

/-! ### Counterexample to L610 as $d \to (\mathrm{Im}\,x_0)^-$ -/

private lemma deXi_le_of_le {d y₀ : ℝ} (hd0 : 0 ≤ d) (hdy : d ≤ y₀) (hy₀ : y₀ < Real.pi / 2) :
    deXi d ≤ deXi y₀ := by
  rw [deXi_apply, deXi_apply]
  have hcos_y₀ : 0 < Real.cos y₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy₀⟩
  have hcos_le : Real.cos y₀ ≤ Real.cos d :=
    Real.antitoneOn_cos ⟨hd0, by linarith [Real.pi_pos]⟩ ⟨hd0.trans hdy, by linarith [Real.pi_pos]⟩
      hdy
  have hsin_le : Real.sin d ≤ Real.sin y₀ :=
    Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], hdy.trans hy₀.le⟩
      ⟨by linarith [Real.pi_pos], hy₀.le⟩ hdy
  have hsin_nn : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [Real.pi_pos])
  have hsin_y₀_lt : Real.sin y₀ < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hy₀.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hy₀
  have hcos2_y₀ : 0 < Real.cos (Real.pi / 2 * Real.sin y₀) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos2_le : Real.cos (Real.pi / 2 * Real.sin y₀) ≤ Real.cos (Real.pi / 2 * Real.sin d) :=
    Real.antitoneOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  exact div_le_div_of_nonneg_left two_pos.le (mul_pos hcos_y₀ hcos2_y₀)
    (mul_le_mul hcos_le hcos2_le hcos2_y₀.le (hcos_y₀.le.trans hcos_le))

private lemma memHardyStrip_de_aux {α lam τ d : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hτ : 0 < τ)
    (hd0 : 0 < d) (hdd : d < (dePrincipalPole lam τ).im) :
    MemHardyStrip (deIntegrandComplex α lam τ) d := by
  obtain ⟨C, hC, hbi⟩ := exists_hasBiExpStripDecay_deIntegrandComplex hα0 hα1 hlam hτ hd0 hdd
  exact hbi.memHardyStrip hd0 zero_lt_one zero_lt_one hC.le

/-- **Erratum L610**: for $\lambda = e^\pi$, $\tau = 1$, $\alpha = 1/2$, $\xi(d)$ stays bounded
on $(0, \mathrm{Im}\,x_0)$ while $\mathcal{N}(g_{\lambda,\psi_{DE}}, d) \to +\infty$ as
$d \to (\mathrm{Im}\,x_0)^-$, falsifying the unrestricted L610 inequality. -/
theorem not_forall_hardyStripNorm_deIntegrandComplex_le_L610 :
    ∃ α lam τ : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ lam ∧ 0 < τ ∧ lam ≠ τ ∧
      ∃ d : ℝ, 0 < d ∧ d < (dePrincipalPole lam τ).im ∧
        deXi d / (α * (1 - α)) * lam ^ (-α) < hardyStripNorm (deIntegrandComplex α lam τ) d := by
  set α : ℝ := 1 / 2
  set lam : ℝ := Real.exp Real.pi
  set τ : ℝ := 1
  have hα0 : 0 < α := by norm_num
  have hα1 : α < 1 := by norm_num
  have hlam1 : 1 < lam := Real.one_lt_exp_iff.mpr Real.pi_pos
  have hlam : 0 < lam := zero_lt_one.trans hlam1
  have hτ : 0 < τ := zero_lt_one
  have hne : lam ≠ τ := hlam1.ne'
  set x₀ : ℂ := dePrincipalPole lam τ
  have hy₀_pos : 0 < x₀.im := dePrincipalPole_im_pos lam τ
  have hy₀_lt : x₀.im < Real.pi / 2 := (dePrincipalPole_im_lt_pi_div_two_iff hlam hτ).mpr hne
  let numF : ℂ → ℂ := fun z ↦
    ((Real.pi / 2 * τ ^ (1 - α) : ℝ) : ℂ) *
      Complex.exp (((α * Real.pi : ℝ) : ℂ) * Complex.sinh z) * Complex.cosh z
  let denF : ℂ → ℂ := fun z ↦
    (τ : ℂ) + (lam : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.sinh z)
  have hnum_x₀_pos : 0 < ‖numF x₀‖ := by
    have hcos_pos : 0 < Real.cos x₀.im :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy₀_lt⟩
    have hcosh_ge : Real.cos x₀.im ≤ ‖Complex.cosh x₀‖ := by
      have h := norm_cosh_add_mul_I x₀.re x₀.im
      rw [Complex.re_add_im] at h; rw [h, ← Real.sqrt_sq hcos_pos.le]
      exact Real.sqrt_le_sqrt (by
        nlinarith [Real.cosh_sq_sub_sinh_sq x₀.re, Real.sin_sq_add_cos_sq x₀.im,
          sq_nonneg (Real.sinh x₀.re)])
    dsimp [numF]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity), Complex.norm_exp]
    exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (lt_of_lt_of_le hcos_pos hcosh_ge)
  have hnum_cont : Continuous (fun z : ℂ ↦ ‖numF z‖) := by dsimp [numF]; fun_prop
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp (hnum_cont.continuousAt (x := x₀))
    (‖numF x₀‖ / 2) (half_pos hnum_x₀_pos)
  set δ : ℝ := min (r₁ / 3) (x₀.im / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hden_deriv : ∀ z : ℂ, HasDerivAt denF
      ((lam : ℂ) * (Real.pi : ℝ) * Complex.cosh z *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh z)) z := fun z ↦ by
    dsimp [denF]
    exact (((((Complex.hasDerivAt_sinh z).const_mul ((Real.pi : ℝ) : ℂ)).cexp).const_mul
      (lam : ℂ)).const_add (τ : ℂ)).congr_deriv (by ring)
  have hden_deriv_cont : Continuous (fun z : ℂ ↦
      ‖(lam : ℂ) * (Real.pi : ℝ) * Complex.cosh z *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh z)‖) := by fun_prop
  obtain ⟨L₀, hL₀⟩ := ((isCompact_closedBall x₀ r₁).image hden_deriv_cont).bddAbove
  set L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hden_lip : ∀ z ∈ Metric.closedBall x₀ r₁, ‖denF z‖ ≤ L * ‖z - x₀‖ := fun z hz ↦ by
    have h0 : denF x₀ = 0 := isPole_dePrincipalPole hlam hτ
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := denF)
      (f' := fun w ↦ (lam : ℂ) * (Real.pi : ℝ) * Complex.cosh w *
        Complex.exp ((Real.pi : ℝ) * Complex.sinh w))
      (s := Metric.closedBall x₀ r₁) (C := L)
      (fun w _ ↦ (hden_deriv w).hasDerivWithinAt)
      (fun w hw ↦ (hL₀ (mem_image_of_mem _ hw)).trans (le_max_left _ _))
      (convex_closedBall x₀ r₁) (Metric.mem_closedBall_self hr₁_pos.le) hz
    rwa [h0, sub_zero] at hmvt
  set c₀ : ℝ := ‖numF x₀‖ / 2
  have hc₀_pos : 0 < c₀ := half_pos hnum_x₀_pos
  set B : ℝ := deXi x₀.im / (α * (1 - α)) * lam ^ (-α)
  set ε : ℝ := min (δ / 2) (δ / Real.exp (L * (max B 0 + 1) / c₀))
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (div_pos hδ_pos (Real.exp_pos _))
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  set d : ℝ := x₀.im - ε / 2
  set y : ℝ := x₀.im - ε
  have hd_pos : 0 < d := by dsimp [d]; linarith [min_le_right (r₁ / 3) (x₀.im / 4)]
  have hd_lt : d < x₀.im := by dsimp [d]; linarith
  have hy_pos : 0 < y := by dsimp [y]; linarith [min_le_right (r₁ / 3) (x₀.im / 4)]
  have hy_lt_d : |y| < d := by rw [abs_of_pos hy_pos]; dsimp [y, d]; linarith
  refine ⟨α, lam, τ, hα0, hα1, hlam1.le, hτ, hne, d, hd_pos, hd_lt, ?_⟩
  have hmem := memHardyStrip_de_aux hα0 hα1 hlam hτ hd_pos hd_lt
  have hhoriz_int := (hmem.integrable_horiz hy_lt_d).norm
  have hlower_pt : ∀ x ∈ Icc x₀.re (x₀.re + δ),
      c₀ / L * (x - x₀.re + ε)⁻¹ ≤ ‖deIntegrandComplex α lam τ ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
    by
    intro x hx
    set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz_diff : ‖z - x₀‖ ≤ x - x₀.re + ε := by
      have hre : (z - x₀).re = x - x₀.re := by simp [z]
      have him : (z - x₀).im = -ε := by simp [z, y]
      have hsq : ‖z - x₀‖ ^ 2 ≤ (x - x₀.re + ε) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; nlinarith [hx.1, hε_pos]
      nlinarith [norm_nonneg (z - x₀), hx.1, hε_pos]
    have hz_lt_r₁ : ‖z - x₀‖ < r₁ := by linarith [hx.2, min_le_left (r₁ / 3) (x₀.im / 4)]
    have hnum_ge : c₀ ≤ ‖numF z‖ := by
      have hdist := hr₁ (by rw [dist_eq_norm]; exact hz_lt_r₁)
      rw [Real.dist_eq, abs_lt] at hdist; dsimp [c₀] at hdist ⊢; linarith
    have hden_le : ‖denF z‖ ≤ L * (x - x₀.re + ε) :=
      (hden_lip z (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz_lt_r₁.le))).trans
        (mul_le_mul_of_nonneg_left hz_diff hL_pos.le)
    have hden_ne : denF z ≠ 0 := fun h0 ↦ by
      have hpole := dePrincipalPole_im_le_abs_im_of_pole hlam hτ h0
      have hzim : |z.im| = y := by simp [z, abs_of_pos hy_pos]
      rw [hzim] at hpole; dsimp [y] at hpole; linarith
    have hde_eq : ‖deIntegrandComplex α lam τ z‖ = ‖numF z‖ / ‖denF z‖ := by
      rw [deIntegrandComplex_apply, div_eq_mul_inv]
      dsimp [numF, denF]; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv]; ring
    rw [hde_eq]
    calc c₀ / L * (x - x₀.re + ε)⁻¹
        = c₀ / (L * (x - x₀.re + ε)) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
      _ ≤ ‖numF z‖ / ‖denF z‖ :=
          div_le_div₀ (norm_nonneg _) hnum_ge (norm_pos_iff.mpr hden_ne) hden_le
  have hlog_int : ∫ x in Icc x₀.re (x₀.re + δ), c₀ / L * (x - x₀.re + ε)⁻¹ =
      c₀ / L * Real.log ((δ + ε) / ε) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x₀.re ≤ x₀.re + δ),
      intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ x ∈ uIcc x₀.re (x₀.re + δ),
        HasDerivAt (fun t ↦ Real.log (t - x₀.re + ε)) (x - x₀.re + ε)⁻¹ x := fun x hx ↦ by
      rw [uIcc_of_le (by linarith : x₀.re ≤ x₀.re + δ)] at hx
      have hpos : 0 < x - x₀.re + ε := by linarith [hx.1]
      simpa using (((hasDerivAt_id x).sub_const x₀.re).add_const ε).log hpos.ne'
    have hcont : ContinuousOn (fun x ↦ (x - x₀.re + ε)⁻¹) (uIcc x₀.re (x₀.re + δ)) := by
      rw [uIcc_of_le (by linarith : x₀.re ≤ x₀.re + δ)]
      exact ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by linarith [hx.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      add_sub_cancel_left, sub_self, zero_add, ← Real.log_div (by positivity) hε_pos.ne']
  have hlog_gt : B < c₀ / L * Real.log ((δ + ε) / ε) := by
    have hratio : Real.exp (L * (max B 0 + 1) / c₀) < (δ + ε) / ε := by
      have hε_le : ε ≤ δ / Real.exp (L * (max B 0 + 1) / c₀) := min_le_right _ _
      have h1 : Real.exp (L * (max B 0 + 1) / c₀) ≤ δ / ε := by
        rw [le_div_iff₀ hε_pos]
        linarith [(le_div_iff₀ (Real.exp_pos (L * (max B 0 + 1) / c₀))).mp hε_le]
      have h2 : δ / ε < (δ + ε) / ε := div_lt_div_of_pos_right (by linarith) hε_pos
      linarith
    have hlog1 : L * (max B 0 + 1) / c₀ < Real.log ((δ + ε) / ε) := by
      rw [← Real.log_exp (L * (max B 0 + 1) / c₀)]
      exact Real.log_lt_log (Real.exp_pos _) hratio
    have hmul := mul_lt_mul_of_pos_left hlog1 (div_pos hc₀_pos hL_pos)
    have hcancel : c₀ / L * (L * (max B 0 + 1) / c₀) = max B 0 + 1 := by
      field_simp [hc₀_pos.ne', hL_pos.ne']
    linarith [le_max_left B 0]
  have hint_lower : c₀ / L * Real.log ((δ + ε) / ε) ≤
      ∫ x : ℝ, ‖deIntegrandComplex α lam τ ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
    rw [← hlog_int]
    have hcont_l : ContinuousOn (fun x ↦ c₀ / L * (x - x₀.re + ε)⁻¹) (Icc x₀.re (x₀.re + δ)) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by linarith [hx.1])
    exact (setIntegral_mono_on (hcont_l.integrableOn_compact isCompact_Icc) hhoriz_int.integrableOn
      measurableSet_Icc hlower_pt).trans
      (setIntegral_le_integral hhoriz_int (Eventually.of_forall fun _ ↦ norm_nonneg _))
  have hB_ge : deXi d / (α * (1 - α)) * lam ^ (-α) ≤ B := by
    dsimp [B]
    have hxi := deXi_le_of_le hd_pos.le hd_lt.le hy₀_lt
    have hα_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
    have hlam_pos : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hlam (-α)
    gcongr
  exact hB_ge.trans_lt (hlog_gt.trans_le (hint_lower.trans (hmem.integral_norm_horiz_le hy_lt_d)))

/-! ### Counterexamples to L645 (left/right tail bounds) and L654 (stray factor $h$) -/

private lemma summable_deIntegrand_grid {α lam τ h : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hτ : 0 < τ) (hh : 0 < h) :
    Summable (fun ℓ : ℤ ↦ |deIntegrand α lam τ ((ℓ : ℝ) * h)|) := by
  have hd_pos : 0 < (dePrincipalPole lam τ).im / 2 := half_pos (dePrincipalPole_im_pos lam τ)
  have hd_lt : (dePrincipalPole lam τ).im / 2 < (dePrincipalPole lam τ).im :=
    half_lt_self (dePrincipalPole_im_pos lam τ)
  have hmem := memHardyStrip_de_aux hα0 hα1 hlam hτ hd_pos hd_lt
  refine (hmem.summable_norm_sample hh).congr fun ℓ ↦ ?_
  rw [show (ℓ : ℂ) * (h : ℂ) = (((ℓ : ℝ) * h : ℝ) : ℂ) by push_cast; rfl,
    deIntegrandComplex_ofReal, Complex.norm_real, Real.norm_eq_abs]

private lemma leftTruncError_gt_bound_at_1e5 :
    (1 : ℝ) ^ (-(1 / 100000 : ℝ)) / (2 * (1 / 100000 : ℝ)) *
      Real.exp ((1 / 100000 : ℝ) * Real.pi / 2) *
      Real.exp (-((1 / 100000 : ℝ) * Real.pi / 2) * Real.exp (((1 : ℕ) : ℝ) * 5)) <
      leftTruncError 1 5 (deIntegrand (1 / 100000) 1 1) := by
  set α : ℝ := 1 / 100000
  rw [leftTruncError_def]
  have hrhs_le : (1 : ℝ) ^ (-α) / (2 * α) * Real.exp (α * Real.pi / 2) *
      Real.exp (-(α * Real.pi / 2) * Real.exp (((1 : ℕ) : ℝ) * 5)) ≤ 50000 := by
    have hpre : (1 : ℝ) ^ (-α) / (2 * α) = 50000 := by
      rw [Real.one_rpow]; norm_num [α]
    have hexp5 : 1 ≤ Real.exp (((1 : ℕ) : ℝ) * 5) := by
      simp only [Nat.cast_one, one_mul]; exact Real.one_le_exp (by norm_num)
    have hexp_le : Real.exp (α * Real.pi / 2) *
        Real.exp (-(α * Real.pi / 2) * Real.exp (((1 : ℕ) : ℝ) * 5)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff,
        show α * Real.pi / 2 + -(α * Real.pi / 2) * Real.exp (((1 : ℕ) : ℝ) * 5) =
          (α * Real.pi / 2) * (1 - Real.exp (((1 : ℕ) : ℝ) * 5)) by ring]
      have harg_nn : 0 ≤ α * Real.pi / 2 := by dsimp [α]; positivity
      exact mul_nonpos_of_nonneg_of_nonpos harg_nn (sub_nonpos.mpr hexp5)
    rw [hpre, mul_assoc]; exact mul_le_of_le_one_right (by norm_num) hexp_le
  have hsumm : Summable (fun k : ℕ ↦
      |deIntegrand α 1 1 ((-((1 + 1 + k : ℕ) : ℤ) : ℝ) * 5)|) := by
    have hs := summable_deIntegrand_grid (α := α) (lam := 1) (τ := 1) (h := 5)
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    exact (hs.comp_injective (i := fun k : ℕ ↦ -((1 + 1 + k : ℕ) : ℤ))
      (fun _ _ hij ↦ by dsimp at hij; omega)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; push_cast; rfl
  have hk0 : |deIntegrand α 1 1 ((-((1 + 1 + 0 : ℕ) : ℤ) : ℝ) * 5)| ≤
      ∑' k : ℕ, |deIntegrand α 1 1 ((-((1 + 1 + k : ℕ) : ℤ) : ℝ) * 5)| :=
    hsumm.le_tsum 0 fun k _ ↦ abs_nonneg _
  have harg : ((-((1 + 1 + 0 : ℕ) : ℤ) : ℝ) * 5) = -10 := by norm_num
  rw [harg, abs_of_pos (deIntegrand_pos zero_lt_one zero_lt_one _)] at hk0
  have he10_gt : (22000 : ℝ) < Real.exp 10 := by
    have h10 : ((2718 / 1000 : ℝ)) ^ 10 < Real.exp 1 ^ 10 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith
  have he10_lt : Real.exp 10 < 22200 := by
    have h10 : Real.exp 1 ^ 10 < ((272 / 100 : ℝ)) ^ 10 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith
  have hcosh_gt : (11000 : ℝ) < Real.cosh 10 := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-10 : ℝ)]
  have hsinh_lt : Real.sinh 10 < 11100 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-10 : ℝ)]
  have hsinh_gt : (10000 : ℝ) < Real.sinh 10 := by
    rw [Real.sinh_eq]; linarith [Real.exp_le_one_iff.mpr (by norm_num : (-10 : ℝ) ≤ 0)]
  have hexp_num : (65 / 100 : ℝ) ≤ Real.exp (α * Real.pi * Real.sinh (-10)) := by
    rw [Real.sinh_neg]
    have hle : -(35 / 100 : ℝ) ≤ α * Real.pi * -Real.sinh 10 := by
      have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d4]
      dsimp [α]; nlinarith [Real.pi_pos]
    exact (show (65 / 100 : ℝ) ≤ Real.exp (-(35 / 100 : ℝ)) by
      linarith [Real.add_one_le_exp (-(35 / 100 : ℝ))]).trans (Real.exp_le_exp.mpr hle)
  have hden_lt : 1 + 1 * Real.exp (Real.pi * Real.sinh (-10)) < 11 / 10 := by
    rw [Real.sinh_neg, one_mul]
    have hpi_sinh : (3 : ℝ) < Real.pi * Real.sinh 10 := by nlinarith [Real.pi_gt_three]
    have hexp_lt : Real.exp (Real.pi * -Real.sinh 10) < 1 / 10 := by
      have h1 : Real.exp (Real.pi * -Real.sinh 10) < Real.exp (-3) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h3 : (10 : ℝ) < Real.exp 1 ^ 3 := by
        have hp : ((5 / 2 : ℝ)) ^ 3 < Real.exp 1 ^ 3 :=
          pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
        linarith [show ((5 / 2 : ℝ) ^ 3) = 125 / 8 by norm_num]
      have h2 : Real.exp (-3) < 1 / 10 := by
        rw [show (-3 : ℝ) = -(((3 : ℕ) : ℝ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul,
          inv_lt_comm₀ (pow_pos (Real.exp_pos 1) 3) (by norm_num)]
        linarith
      exact h1.trans h2
    linarith
  have hterm : (50000 : ℝ) < 5 * deIntegrand α 1 1 (-10) := by
    rw [deIntegrand_apply, Real.one_rpow, mul_one, Real.cosh_neg]
    have hfrac : (65 / 110 : ℝ) < Real.exp (α * Real.pi * Real.sinh (-10)) /
        (1 + 1 * Real.exp (Real.pi * Real.sinh (-10))) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    have hpi_ge : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi_frac : (157 / 100 : ℝ) * (65 / 110) <
        Real.pi / 2 * (Real.exp (α * Real.pi * Real.sinh (-10)) /
          (1 + 1 * Real.exp (Real.pi * Real.sinh (-10)))) := by
      nlinarith
    nlinarith [hcosh_gt]
  linarith

/-- **Erratum L645**: for $\alpha = 10^{-5}$, $\lambda = \tau = 1$, $M = 1$, $h = 5$, the single
$k = 0$ term exceeds the Section 4.2 L645 bound, falsifying the unrestricted inequality even under
the standing assumption $M \ge 1$. -/
theorem not_forall_leftTruncError_deIntegrand_le_L645 :
    ∃ α lam τ : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ lam ∧ 0 < τ ∧ ∃ M : ℕ, 1 ≤ M ∧ ∃ h : ℝ, 0 < h ∧
      τ ^ (-α) / (2 * α) * Real.exp (α * Real.pi / 2) *
          Real.exp (-(α * Real.pi / 2) * Real.exp ((M : ℝ) * h)) <
        leftTruncError M h (deIntegrand α lam τ) :=
  ⟨1 / 100000, 1, 1, by norm_num, by norm_num, le_rfl, zero_lt_one, 1, le_rfl, 5, by norm_num,
    leftTruncError_gt_bound_at_1e5⟩

/-- Symmetric counterexample ($N = 1$, $h = 5$) to the unrestricted right-tail bound when
$1 - \alpha < 1/(2\pi)$ and $N h$ is small. -/
theorem not_forall_rightTruncError_deIntegrand_le :
    ∃ α lam τ : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ lam ∧ 0 < τ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ h : ℝ, 0 < h ∧
      lam⁻¹ * τ ^ (1 - α) / (2 * (1 - α)) * Real.exp ((1 - α) * Real.pi / 2) *
          Real.exp (-((1 - α) * Real.pi / 2) * Real.exp ((N : ℝ) * h)) <
        rightTruncError N h (deIntegrand α lam τ) := by
  set α : ℝ := 1 - 1 / 100000
  refine ⟨α, 1, 1, by norm_num, by norm_num, le_rfl, zero_lt_one, 1, le_rfl, 5, by norm_num, ?_⟩
  have h1mα : 1 - α = 1 / 100000 := by dsimp [α]; norm_num
  have hsym : rightTruncError 1 5 (deIntegrand α 1 1) =
      leftTruncError 1 5 (deIntegrand (1 / 100000) 1 1) := by
    rw [rightTruncError_def, leftTruncError_def]
    congr 1; refine tsum_congr fun k ↦ ?_
    have hneg := deIntegrand_neg (α := α) (lam := 1) (τ := 1) zero_lt_one
      (-(((1 + 1 + k : ℕ) : ℝ) * 5))
    rw [neg_neg, Real.one_rpow, Real.one_rpow, one_mul, one_mul, h1mα] at hneg
    rw [hneg]; congr 2; push_cast; ring
  rw [hsym, h1mα]
  simpa using leftTruncError_gt_bound_at_1e5

/-- **Erratum L654**: the stray factor $h$ in the L654 right-tail integral bound fails under
standing assumptions $N \ge 1$ at $\alpha = 1/2$, $\lambda = \tau = 1$, $N = 1$, $h = 1/10$. -/
theorem not_forall_rightTruncError_le_mul_h_L654 :
    ∃ α lam τ : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ lam ∧ 0 < τ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ h : ℝ, 0 < h ∧
      Real.pi / 2 * lam⁻¹ * τ ^ (1 - α) * h *
          (∫ x in Ioi ((N : ℝ) * h),
            Real.exp (-(1 - α) * Real.pi * Real.sinh x) * Real.cosh x) <
        rightTruncError N h (deIntegrand α lam τ) := by
  refine ⟨1 / 2, 1, 1, by norm_num, by norm_num, le_rfl, zero_lt_one, 1, le_rfl, 1 / 10,
    by norm_num, ?_⟩
  have hint_val : ∫ x in Ioi (((1 : ℕ) : ℝ) * (1 / 10)),
      Real.exp (-(1 - (1 / 2 : ℝ)) * Real.pi * Real.sinh x) * Real.cosh x =
      (2 / Real.pi) * Real.exp (-(Real.pi / 2) * Real.sinh (1 / 10)) := by
    simp only [Nat.cast_one, one_mul]
    let F : ℝ → ℝ := fun x ↦ -(2 / Real.pi) * Real.exp (-(Real.pi / 2) * Real.sinh x)
    have hF_deriv : ∀ x ∈ Ici (1 / 10 : ℝ),
        HasDerivAt F (Real.exp (-(1 - (1 / 2 : ℝ)) * Real.pi * Real.sinh x) * Real.cosh x) x :=
      fun x _ ↦
        ((((Real.hasDerivAt_sinh x).const_mul (-(Real.pi / 2))).exp).const_mul
          (-(2 / Real.pi))).congr_deriv (by
            rw [show -(1 - (1 / 2 : ℝ)) * Real.pi = -(Real.pi / 2) by ring]
            field_simp [Real.pi_ne_zero])
    have hF_top : Tendsto F atTop (𝓝 0) := by
      dsimp [F]
      have hsinh_top : Tendsto Real.sinh atTop atTop := by
        rw [funext Real.sinh_eq]
        exact (Tendsto.atTop_add Real.tendsto_exp_atTop
          Real.tendsto_exp_neg_atTop_nhds_zero.neg).atTop_div_const (by norm_num : (0 : ℝ) < 2)
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0) hsinh_top)).const_mul (-(2 / Real.pi))
    have hnn : ∀ x ∈ Ioi (1 / 10 : ℝ),
        0 ≤ Real.exp (-(1 - (1 / 2 : ℝ)) * Real.pi * Real.sinh x) * Real.cosh x := fun _ _ ↦ by
      positivity
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv hnn hF_top]
    dsimp [F]; rw [zero_sub, neg_mul, neg_neg]
  have hint_le : ∫ x in Ioi (((1 : ℕ) : ℝ) * (1 / 10)),
      Real.exp (-(1 - (1 / 2 : ℝ)) * Real.pi * Real.sinh x) * Real.cosh x ≤ 2 / Real.pi := by
    rw [hint_val]
    have hexp_le : Real.exp (-(Real.pi / 2) * Real.sinh (1 / 10)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hs : 0 ≤ Real.sinh (1 / 10) := Real.sinh_nonneg_iff.mpr (by norm_num)
      nlinarith [Real.pi_pos]
    exact mul_le_of_le_one_right (by positivity) hexp_le
  have hlhs_le : Real.pi / 2 * (1 : ℝ)⁻¹ * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 / 10) *
      (∫ x in Ioi (((1 : ℕ) : ℝ) * (1 / 10)),
        Real.exp (-(1 - (1 / 2 : ℝ)) * Real.pi * Real.sinh x) * Real.cosh x) ≤ 1 / 10 := by
    rw [inv_one, Real.one_rpow, mul_one, mul_one]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by
      rw [show Real.pi / 2 * (1 / 10) * (2 / Real.pi) =
        (Real.pi / 2 * (2 / Real.pi)) * (1 / 10) by ring,
        div_mul_div_cancel₀ two_ne_zero, div_self Real.pi_ne_zero, one_mul])
  rw [rightTruncError_def]
  have hsumm : Summable (fun k : ℕ ↦
      |deIntegrand (1 / 2) 1 1 (((1 + 1 + k : ℕ) : ℝ) * (1 / 10))|) := by
    have hs := summable_deIntegrand_grid (α := 1 / 2) (lam := 1) (τ := 1) (h := 1 / 10)
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    exact (hs.comp_injective (i := fun k : ℕ ↦ ((1 + 1 + k : ℕ) : ℤ))
      (fun _ _ hij ↦ by dsimp at hij; omega)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; push_cast; rfl
  have hsum4 : ∑ k ∈ Finset.range 4,
      |deIntegrand (1 / 2) 1 1 (((1 + 1 + k : ℕ) : ℝ) * (1 / 10))| ≤
      ∑' k : ℕ, |deIntegrand (1 / 2) 1 1 (((1 + 1 + k : ℕ) : ℝ) * (1 / 10))| :=
    hsumm.sum_le_tsum (Finset.range 4) fun _ _ ↦ abs_nonneg _
  have hterm_ge : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → (2 / 5 : ℝ) < deIntegrand (1 / 2) 1 1 x := by
    intro x hx0 hx5
    rw [deIntegrand_apply, Real.one_rpow, mul_one, one_mul]
    have hcosh_ge : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (17 / 10 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_neg_half_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hsinh_le : Real.sinh x ≤ 3 / 5 := by
      have h1 : Real.sinh x ≤ Real.sinh (1 / 2) := Real.sinh_le_sinh.mpr hx5
      have h2 : Real.sinh (1 / 2) ≤ 3 / 5 := by rw [Real.sinh_eq]; linarith
      linarith
    have hpi_sinh : (1 / 2 : ℝ) * Real.pi * Real.sinh x ≤ 1 := by
      have hpi_lt : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d4]
      have hsinh_nn : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0
      nlinarith
    have hden_le : Real.exp (-((1 / 2 : ℝ) * Real.pi * Real.sinh x)) +
        Real.exp ((1 / 2 : ℝ) * Real.pi * Real.sinh x) ≤ 372 / 100 := by
      have h1 : Real.exp (-((1 / 2 : ℝ) * Real.pi * Real.sinh x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, Real.sinh_nonneg_iff.mpr hx0])
      have h2 : Real.exp ((1 / 2 : ℝ) * Real.pi * Real.sinh x) ≤ 272 / 100 :=
        (Real.exp_le_exp.mpr hpi_sinh).trans (by linarith [Real.exp_one_lt_d9])
      linarith
    have hfrac_ge : (100 / 372 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * Real.pi * Real.sinh x) /
        (1 + Real.exp (Real.pi * Real.sinh x)) := by
      rw [le_div_iff₀ (by positivity)]
      have hexp_id : (Real.exp (-((1 / 2 : ℝ) * Real.pi * Real.sinh x)) +
          Real.exp ((1 / 2 : ℝ) * Real.pi * Real.sinh x)) *
          Real.exp ((1 / 2 : ℝ) * Real.pi * Real.sinh x) = 1 + Real.exp (Real.pi * Real.sinh x) :=
        by
        rw [add_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        congr 2; ring
      nlinarith [Real.exp_pos ((1 / 2 : ℝ) * Real.pi * Real.sinh x)]
    have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have h1 : (2 / 5 : ℝ) < Real.pi / 2 * (Real.exp ((1 / 2 : ℝ) * Real.pi * Real.sinh x) /
        (1 + Real.exp (Real.pi * Real.sinh x))) := by nlinarith
    nlinarith [hcosh_ge]
  have hsum4_gt : (8 / 5 : ℝ) < ∑ k ∈ Finset.range 4,
      |deIntegrand (1 / 2) 1 1 (((1 + 1 + k : ℕ) : ℝ) * (1 / 10))| := by
    calc (8 / 5 : ℝ) = ∑ _ ∈ Finset.range 4, (2 / 5 : ℝ) := by norm_num
      _ < ∑ k ∈ Finset.range 4,
            |deIntegrand (1 / 2) 1 1 (((1 + 1 + k : ℕ) : ℝ) * (1 / 10))| := by
        refine Finset.sum_lt_sum_of_nonempty (by simp) fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [abs_of_pos (deIntegrand_pos zero_lt_one zero_lt_one _)]
        exact hterm_ge _ (by positivity) (by
          have : ((1 + 1 + k : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : 1 + 1 + k ≤ 5)
          linarith)
  linarith

end Papers.arxiv_2107_05860
