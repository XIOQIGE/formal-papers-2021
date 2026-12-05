module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03935.BoundedTetrationSeries
public import Papers.arxiv_2106_03935.Defs
public import PaperLib.Dynamics.Complex.KoenigsLinearization
public import PaperLib.Analysis.Complex.IsolatedSingularity

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Bounded Analytic Tetration (`arXiv:2106.03935v1`, Section 4)

This module constructs and proves unconditionally under standard Lean axioms the bounded analytic
tetration function $\alpha \up\up z$ (`tet α z`) for $\alpha \in (1, \eta)$ (`etaThreshold =
e^{1/e}`) and $\Re(z) > -1$, establishing `thmBNDTET` (`main.tex:562-568`) without invoking the
refuted fractional calculus representation theorem (`thmREPFRC`).

## Main declarations

* `tet`: the analytic tetration $\mathrm{tet}_\alpha(z) = \omega_\alpha - \sum_{n=0}^\infty
  a_n (\lambda_\alpha^z v_1)^n$, holomorphic on $\{\Re(z) > -1\}$.
* `thmBNDTET`, `tet_mapsTo_rightHalfPlane`, `norm_tet_sub_fixedPt_lt`, `one_lt_re_tet`:
  unconditional contraction and right-half-plane invariance (`main.tex:551, 562-568`).
* `tet_one`, `tet_add_one`, `tet_real_im_eq_zero`, `tet_real_mem_Ioo`, `strictMonoOn_tet_real`,
  `deriv_tet_real_pos`, `deriv2_tet_real_neg`, `tet_periodic`, `injOn_tet_strip`,
  `deriv_tet_ne_zero`, `tet_eq_rayIntegral_theta`: functional equation, real monotonicity and
  concavity, periodicity, strip injectivity, non-vanishing derivative, and the Section 4
  ray-integral representation (`main.tex:485`).

## Source correspondence

* `arXiv:2106.03935v1`, Section 4 (`main.tex` lines 450–486, 548–568).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2106_03935

/-! ### 4. Bounded analytic tetration `tet` and its properties -/

/-- Bounded analytic tetration $\alpha \up\up z$ on $\{\Re(z) > -1\}$ for $\alpha \in (1, \eta)$,
defined via the Koenigs linearization series $\omega_\alpha - \sum_{n=0}^\infty a_n
(\lambda_\alpha^z v_1)^n$. -/
noncomputable def tet (α : ℝ) (z : ℂ) : ℂ :=
  (tetFixedPt α : ℂ) -
    ∑' n : ℕ, (tetInvSeriesCoeff α n : ℂ) *
      (Complex.exp (z * (Real.log (tetMultiplier α) : ℂ)) * (tetInitCoord α : ℂ)) ^ n

/-- Definitional unfolding of `tet`. -/
theorem tet_def (α : ℝ) (z : ℂ) :
    tet α z = (tetFixedPt α : ℂ) -
      ∑' n : ℕ, (tetInvSeriesCoeff α n : ℂ) *
        (Complex.exp (z * (Real.log (tetMultiplier α) : ℂ)) * (tetInitCoord α : ℂ)) ^ n := by
  rfl

private noncomputable def tetCoord (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z * (Real.log (tetMultiplier α) : ℂ)) * (tetInitCoord α : ℂ)

private lemma tet_eq_tetInvSum (α : ℝ) (z : ℂ) :
    tet α z = (tetFixedPt α : ℂ) - tetInvSum α (tetCoord α z) := by
  simp [tet_def, tetInvSum_def, tetCoord]

private lemma tetInitCoord_div_lt_radius' {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ENNReal.ofReal (tetInitCoord α / tetMultiplier α) < (tetInvSeries α).radius := by
  have hrad := tetInitCoord_div_lt_radius hα1 hαη
  rwa [← tetInvSeries_def] at hrad

private lemma tetInitCoord_lt_div {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    tetInitCoord α < tetInitCoord α / tetMultiplier α :=
  (lt_div_iff₀ (tetMultiplier_pos hα1 hαη)).mpr
    (mul_lt_of_lt_one_right (tetInitCoord_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη))

private lemma ofReal_lt_radius_of_lt_div {α r : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    (hr : r < tetInitCoord α / tetMultiplier α) :
    ENNReal.ofReal r < (tetInvSeries α).radius :=
  ((ENNReal.ofReal_lt_ofReal_iff
    (div_pos (tetInitCoord_pos hα1 hαη) (tetMultiplier_pos hα1 hαη))).mpr hr).trans
    (tetInitCoord_div_lt_radius' hα1 hαη)

private lemma tetInitCoord_lt_radius {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ENNReal.ofReal (tetInitCoord α) < (tetInvSeries α).radius :=
  ofReal_lt_radius_of_lt_div hα1 hαη (tetInitCoord_lt_div hα1 hαη)

private lemma hasFPowerSeriesOnBall_tetInvSum' {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    HasFPowerSeriesOnBall (tetInvSum α)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tetInvSeriesCoeff α n : ℂ))
      0 (tetInvSeries α).radius := by
  simpa [tetInvSeries_def] using hasFPowerSeriesOnBall_tetInvSum hα1 hαη

private lemma norm_tetCoord {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) (z : ℂ) :
    ‖tetCoord α z‖ = Real.exp (z.re * Real.log (tetMultiplier α)) * tetInitCoord α := by
  have hv1 := tetInitCoord_pos hα1 hαη
  rw [tetCoord, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hv1.le]
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

private lemma norm_tetCoord_lt {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : -1 < z.re) :
    ‖tetCoord α z‖ < tetInitCoord α / tetMultiplier α := by
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hlog_neg : Real.log (tetMultiplier α) < 0 :=
    Real.log_neg hlam_pos (tetMultiplier_lt_one hα1 hαη)
  rw [norm_tetCoord hα1 hαη z]
  have hexp_lt : Real.exp (z.re * Real.log (tetMultiplier α)) < (tetMultiplier α)⁻¹ := by
    calc Real.exp (z.re * Real.log (tetMultiplier α))
        < Real.exp (-Real.log (tetMultiplier α)) := Real.exp_lt_exp.mpr (by nlinarith)
      _ = (tetMultiplier α)⁻¹ := by rw [Real.exp_neg, Real.exp_log hlam_pos]
  calc Real.exp (z.re * Real.log (tetMultiplier α)) * tetInitCoord α
      < (tetMultiplier α)⁻¹ * tetInitCoord α :=
        mul_lt_mul_of_pos_right hexp_lt (tetInitCoord_pos hα1 hαη)
    _ = tetInitCoord α / tetMultiplier α := by rw [div_eq_inv_mul]

private lemma tetCoord_mem_ball {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : -1 < z.re) :
    tetCoord α z ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) := by
  rw [Metric.mem_ball, dist_zero_right]; exact norm_tetCoord_lt hα1 hαη hz

private lemma tetCoord_mem_eball {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : -1 < z.re) :
    tetCoord α z ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  exact ofReal_lt_radius_of_lt_div hα1 hαη (norm_tetCoord_lt hα1 hαη hz)

private lemma norm_tetCoord_lt_of_mem_rightHalfPlane {α : ℝ} (hα1 : 1 < α)
    (hαη : α < etaThreshold) {z : ℂ} (hz : z ∈ rightHalfPlane) :
    ‖tetCoord α z‖ < tetInitCoord α := by
  have hlog_neg : Real.log (tetMultiplier α) < 0 :=
    Real.log_neg (tetMultiplier_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη)
  rw [mem_rightHalfPlane_iff] at hz
  rw [norm_tetCoord hα1 hαη z]
  have hexp_lt : Real.exp (z.re * Real.log (tetMultiplier α)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hz hlog_neg)
  simpa using mul_lt_mul_of_pos_right hexp_lt (tetInitCoord_pos hα1 hαη)

private lemma cpow_tetMultiplier_eq_exp {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) (z : ℂ) :
    (tetMultiplier α : ℂ) ^ z = Complex.exp (z * (Real.log (tetMultiplier α) : ℂ)) := by
  have hlam_pos := tetMultiplier_pos hα1 hαη
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne'),
    ← Complex.ofReal_log hlam_pos.le, mul_comm]

/-- Power-series representation of `tet α z` in terms of `(tetMultiplier α : ℂ) ^ z`. -/
theorem tet_eq_series {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) (z : ℂ) :
    tet α z = (tetFixedPt α : ℂ) -
      ∑' n : ℕ, (tetInvSeriesCoeff α n : ℂ) *
        ((tetMultiplier α : ℂ) ^ z * (tetInitCoord α : ℂ)) ^ n := by
  rw [tet_def, cpow_tetMultiplier_eq_exp hα1 hαη z]

/-- For $\Re(z) > -1$, the Koenigs series for `tet α z` sums to `tetFixedPt α - tet α z`. -/
theorem hasSum_tet {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : -1 < z.re) :
    HasSum (fun n : ℕ ↦ (tetInvSeriesCoeff α n : ℂ) *
        (Complex.exp (z * (Real.log (tetMultiplier α) : ℂ)) * (tetInitCoord α : ℂ)) ^ n)
      ((tetFixedPt α : ℂ) - tet α z) := by
  simpa [tet_def, tetCoord] using (summable_tetInvSum (tetCoord_mem_eball hα1 hαη hz)).hasSum

/-- `tet α` is holomorphic on $\{z \in \mathbb{C} \mid -1 < \Re(z)\}$. -/
theorem analyticOnNhd_tet {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    AnalyticOnNhd ℂ (tet α) {z : ℂ | -1 < z.re} := by
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  intro z hz
  have hcoord : AnalyticAt ℂ (tetCoord α) z :=
    ((analyticAt_id.mul analyticAt_const).cexp).mul analyticAt_const
  have hcomp : AnalyticAt ℂ (fun w ↦ tetInvSum α (tetCoord α w)) z :=
    (hanS (tetCoord α z) (tetCoord_mem_eball hα1 hαη hz)).comp hcoord
  have hsub : (fun w ↦ (tetFixedPt α : ℂ) - tetInvSum α (tetCoord α w)) = tet α := by
    ext w; exact (tet_eq_tetInvSum α w).symm
  rw [← hsub]
  exact analyticAt_const.sub hcomp

/-- `tet α` is complex differentiable on `rightHalfPlane`. -/
theorem differentiableOn_tet {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    DifferentiableOn ℂ (tet α) rightHalfPlane :=
  (analyticOnNhd_tet hα1 hαη).differentiableOn.mono fun _ hz ↦ by
    rw [mem_rightHalfPlane_iff] at hz; exact (by norm_num : (-1 : ℝ) < 0).trans hz

private lemma ball_div_subset_eball {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) ⊆
      Metric.eball (0 : ℂ) (tetInvSeries α).radius := fun _ hw ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  exact ofReal_lt_radius_of_lt_div hα1 hαη hw

private lemma mul_mem_ball_div {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α)) :
    (tetMultiplier α : ℂ) * w ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) := by
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hlam_lt : tetMultiplier α < 1 := tetMultiplier_lt_one hα1 hαη
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0, mul_zero]; exact div_pos (tetInitCoord_pos hα1 hαη) hlam_pos
  · exact (mul_lt_mul_of_pos_right hlam_lt hpos).trans (by simpa using hw)

private lemma mul_norm_lt_initCoord {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α)) :
    ‖(tetMultiplier α : ℂ) * w‖ < tetInitCoord α := by
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  calc tetMultiplier α * ‖w‖ < tetMultiplier α * (tetInitCoord α / tetMultiplier α) :=
        mul_lt_mul_of_pos_left hw hlam_pos
    _ = tetInitCoord α := mul_div_cancel₀ _ hlam_pos.ne'

private lemma norm_tetInvSum_mul_div_lt_one {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α)) :
    ‖tetInvSum α ((tetMultiplier α : ℂ) * w) / (tetFixedPt α : ℂ)‖ < 1 := by
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  have hle := norm_tetInvSum_le_tetInvRealSum hα1 hαη (mul_norm_lt_initCoord hα1 hαη hw).le
    (tetInitCoord_lt_radius hα1 hαη)
  rw [tetInvRealSum_def, (hasSum_tetInitCoord hα1 hαη).tsum_eq] at hle
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hω_pos.le, div_lt_one hω_pos]
  linarith

private lemma tetInvSum_log_eq_on_ball {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ∀ w ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α),
      tetInvSum α w = -((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
        Complex.log (1 - tetInvSum α ((tetMultiplier α : ℂ) * w) / (tetFixedPt α : ℂ)) := by
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hv1 := tetInitCoord_pos hα1 hαη
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  let U : Set ℂ := Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α)
  let Φ : ℂ → ℂ := fun w ↦
    -((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
      Complex.log (1 - tetInvSum α ((tetMultiplier α : ℂ) * w) / (tetFixedPt α : ℂ))
  have hΦ_an : AnalyticOnNhd ℂ Φ U := fun w hw ↦ by
    have hmul_mem :
        (tetMultiplier α : ℂ) * w ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hv1).mpr
        (mul_norm_lt_initCoord hα1 hαη hw)).trans (tetInitCoord_lt_radius hα1 hαη)
    have hslit : 1 - tetInvSum α ((tetMultiplier α : ℂ) * w) / (tetFixedPt α : ℂ) ∈
        Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have hre := (Complex.re_le_norm _).trans_lt (norm_tetInvSum_mul_div_lt_one hα1 hαη hw)
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hS_an : AnalyticAt ℂ (fun v ↦ tetInvSum α ((tetMultiplier α : ℂ) * v)) w :=
      (hanS _ hmul_mem).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
    have harg_an : AnalyticAt ℂ
        (fun v ↦ 1 - tetInvSum α ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)) w :=
      analyticAt_const.sub (hS_an.div analyticAt_const (Complex.ofReal_ne_zero.mpr hω_pos.ne'))
    exact analyticAt_const.mul (harg_an.clog hslit)
  exact (hanS.mono (ball_div_subset_eball hα1 hαη)).eqOn_of_preconnected_of_eventuallyEq hΦ_an
    (convex_ball (0 : ℂ) _).isPreconnected (Metric.mem_ball_self (div_pos hv1 hlam_pos))
    (tetInvSum_log_ev hα1 hαη)

private lemma tetInvSum_exp_eq {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α)) :
    1 - tetInvSum α ((tetMultiplier α : ℂ) * w) / (tetFixedPt α : ℂ) =
      Complex.exp (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * tetInvSum α w) := by
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have harg_mul : -((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * tetInvSum α w =
      Complex.log (1 - tetInvSum α ((tetMultiplier α : ℂ) * w) / (tetFixedPt α : ℂ)) := by
    rw [tetInvSum_log_eq_on_ball hα1 hαη w hw]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hω_pos.ne', Complex.ofReal_ne_zero.mpr hlam_pos.ne']
  have hne0 : 1 - tetInvSum α ((tetMultiplier α : ℂ) * w) / (tetFixedPt α : ℂ) ≠ 0 := fun heq ↦ by
    have hlt := norm_tetInvSum_mul_div_lt_one hα1 hαη hw
    rw [sub_eq_zero] at heq; rw [← heq, norm_one] at hlt; linarith
  rw [harg_mul, Complex.exp_log hne0]

/-- Functional equation $\exp(\mathrm{tet}_\alpha(z) \ln \alpha) = \mathrm{tet}_\alpha(z + 1)$
for all $z$ with $\Re(z) > -1$. -/
theorem tet_add_one {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : -1 < z.re) :
    Complex.exp (tet α z * (Real.log α : ℂ)) = tet α (z + 1) := by
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hωc : (tetFixedPt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hw := tetCoord_mem_ball hα1 hαη hz
  have hexp := tetInvSum_exp_eq hα1 hαη hw
  have hmul_coord : (tetMultiplier α : ℂ) * tetCoord α z = tetCoord α (z + 1) := by
    simp only [tetCoord, add_mul, one_mul, Complex.exp_add]
    rw [← Complex.ofReal_exp, Real.exp_log hlam_pos]
    ring
  have hexp_ω : Complex.exp (tetMultiplier α : ℂ) = (tetFixedPt α : ℂ) := by
    rw [tetMultiplier_def, ← Complex.ofReal_exp, Real.exp_log hω_pos]
  have hlogα : (Real.log α : ℂ) = ((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) := by
    apply Complex.ofReal_inj.mpr
    have hml := tetFixedPt_mul_log_eq_tetMultiplier hα1 hαη
    field_simp [hω_pos.ne']; linarith
  have hsplit : tet α z * (Real.log α : ℂ) =
      (tetMultiplier α : ℂ) +
        (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * tetInvSum α (tetCoord α z)) := by
    rw [tet_eq_tetInvSum, sub_mul, ← Complex.ofReal_mul,
      tetFixedPt_mul_log_eq_tetMultiplier hα1 hαη, hlogα]
    ring
  rw [hsplit, Complex.exp_add, hexp_ω, ← hexp, hmul_coord, mul_sub, mul_one,
    mul_div_cancel₀ _ hωc, tet_eq_tetInvSum]

/-- Value at zero: `tet α 0 = 1`. -/
theorem tet_zero {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) : tet α 0 = 1 := by
  have hcoord0 : tetCoord α 0 = (tetInitCoord α : ℂ) := by simp [tetCoord]
  have hrad : ENNReal.ofReal |tetInitCoord α| < (tetInvSeries α).radius := by
    rw [abs_of_nonneg (tetInitCoord_pos hα1 hαη).le]
    exact tetInitCoord_lt_radius hα1 hαη
  rw [tet_eq_tetInvSum, hcoord0, tetInvSum_ofReal hα1 hαη hrad, tetInvRealSum_def,
    (hasSum_tetInitCoord hα1 hαη).tsum_eq]
  push_cast
  ring

/-- Value at one: `tet α 1 = α`. -/
theorem tet_one {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) : tet α 1 = (α : ℂ) := by
  have h := tet_add_one hα1 hαη (by norm_num : (-1 : ℝ) < (0 : ℂ).re)
  rw [zero_add, tet_zero hα1 hαη, one_mul, ← Complex.ofReal_exp,
    Real.exp_log (by linarith)] at h
  exact h.symm

/-- Strict contraction bound $\lVert \mathrm{tet}_\alpha(z) - \omega_\alpha \rVert <
\omega_\alpha - 1$ on the open right half-plane (`main.tex:551`). -/
theorem norm_tet_sub_fixedPt_lt {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    ‖tet α z - (tetFixedPt α : ℂ)‖ < tetFixedPt α - 1 := by
  have hnorm_lt := norm_tetCoord_lt_of_mem_rightHalfPlane hα1 hαη hz
  have hv_has := hasSum_tetInitCoord hα1 hαη
  have hbound : ∀ n : ℕ,
      ‖(tetInvSeriesCoeff α n : ℂ) * (tetCoord α z) ^ n‖ ≤
        tetInvSeriesCoeff α n * tetInitCoord α ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (tetInvSeriesCoeff_nonneg hα1 hαη n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_lt.le n)
      (tetInvSeriesCoeff_nonneg hα1 hαη n)
  have hsum_n : Summable fun n : ℕ ↦ ‖(tetInvSeriesCoeff α n : ℂ) * (tetCoord α z) ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hv_has.summable
  have hstrict : ∑' n : ℕ, ‖(tetInvSeriesCoeff α n : ℂ) * (tetCoord α z) ^ n‖ <
      tetFixedPt α - 1 := by
    rw [← hv_has.tsum_eq]
    refine hsum_n.tsum_lt_tsum (i := 1) hbound ?_ hv_has.summable
    simpa [norm_mul, norm_pow] using hnorm_lt
  have htet_sub : tet α z - (tetFixedPt α : ℂ) = -tetInvSum α (tetCoord α z) := by
    rw [tet_eq_tetInvSum]; ring
  rw [htet_sub, norm_neg, tetInvSum_def]
  exact (norm_tsum_le_tsum_norm hsum_n).trans_lt hstrict

/-- Every value $\mathrm{tet}_\alpha(z)$ for $\Re(z) > 0$ satisfies
$\Re(\mathrm{tet}_\alpha(z)) > 1$. -/
theorem one_lt_re_tet {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    1 < (tet α z).re := by
  have hlt := norm_tet_sub_fixedPt_lt hα1 hαη hz
  have hre := (Complex.abs_re_le_norm (tet α z - (tetFixedPt α : ℂ))).trans_lt hlt
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [(abs_lt.mp hre).1]

/-- `tet α` maps `rightHalfPlane` into `rightHalfPlane`. -/
theorem tet_mapsTo_rightHalfPlane {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    MapsTo (tet α) rightHalfPlane rightHalfPlane := fun _ hz ↦ by
  rw [mem_rightHalfPlane_iff]
  exact (by norm_num : (0 : ℝ) < 1).trans (one_lt_re_tet hα1 hαη hz)

/-- Bounded Analytic Tetration Theorem (`thmBNDTET`, `main.tex:562-568`): for
$\alpha \in (1, \eta)$, `tet α` is holomorphic on `rightHalfPlane` and maps `rightHalfPlane`
into itself. -/
theorem thmBNDTET {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    DifferentiableOn ℂ (tet α) rightHalfPlane ∧ MapsTo (tet α) rightHalfPlane rightHalfPlane :=
  ⟨differentiableOn_tet hα1 hαη, tet_mapsTo_rightHalfPlane hα1 hαη⟩

private noncomputable def tetRealCoord (α x : ℝ) : ℝ :=
  Real.exp (x * Real.log (tetMultiplier α)) * tetInitCoord α

private lemma tetRealCoord_pos {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) (x : ℝ) :
    0 < tetRealCoord α x :=
  mul_pos (Real.exp_pos _) (tetInitCoord_pos hα1 hαη)

private lemma tetCoord_ofReal {α : ℝ} (x : ℝ) :
    tetCoord α (x : ℂ) = (tetRealCoord α x : ℂ) := by
  simp [tetCoord, tetRealCoord, Complex.ofReal_exp]

private lemma tetRealCoord_rad {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : -1 < x) :
    ENNReal.ofReal (tetRealCoord α x) < (tetInvSeries α).radius := by
  have hlt := norm_tetCoord_lt hα1 hαη (by simp; linarith : -1 < (x : ℂ).re)
  rw [tetCoord_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (tetRealCoord_pos hα1 hαη x).le] at hlt
  exact ofReal_lt_radius_of_lt_div hα1 hαη hlt

private lemma tet_ofReal_eq {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : -1 < x) :
    tet α (x : ℂ) = ((tetFixedPt α - tetInvRealSum α (tetRealCoord α x) : ℝ) : ℂ) := by
  have hrad : ENNReal.ofReal |tetRealCoord α x| < (tetInvSeries α).radius := by
    rw [abs_of_nonneg (tetRealCoord_pos hα1 hαη x).le]
    exact tetRealCoord_rad hα1 hαη hx
  rw [tet_eq_tetInvSum, tetCoord_ofReal, tetInvSum_ofReal hα1 hαη hrad]
  push_cast
  rfl

/-- For real $x > -1$, `tet α x` is real-valued. -/
theorem tet_real_im_eq_zero {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : -1 < x) :
    (tet α (x : ℂ)).im = 0 := by
  rw [tet_ofReal_eq hα1 hαη hx, Complex.ofReal_im]

/-- For real $x > 0$, `(tet α x).re` lies strictly in `(1, tetFixedPt α)`
(hence `< Real.exp 1`). -/
theorem tet_real_mem_Ioo {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : 0 < x) :
    (tet α (x : ℂ)).re ∈ Set.Ioo 1 (tetFixedPt α) := by
  refine ⟨one_lt_re_tet hα1 hαη (by simpa [mem_rightHalfPlane_iff] using hx), ?_⟩
  rw [tet_ofReal_eq hα1 hαη (by linarith), Complex.ofReal_re]
  have hrc := tetRealCoord_pos hα1 hαη x
  have hrad : ENNReal.ofReal |tetRealCoord α x| < (tetInvSeries α).radius := by
    rw [abs_of_nonneg hrc.le]; exact tetRealCoord_rad hα1 hαη (by linarith)
  have hfin := (summable_tetInvReal_of_lt hα1 hαη hrad).sum_le_tsum ({1} : Finset ℕ)
    fun n _ ↦ mul_nonneg (tetInvSeriesCoeff_nonneg hα1 hαη n) (pow_nonneg hrc.le n)
  simp only [Finset.sum_singleton, tetInvSeriesCoeff_one, one_mul, pow_one,
    ← tetInvRealSum_def] at hfin
  linarith

/-- On $(-1, \infty)$, $x \mapsto \Re(\mathrm{tet}_\alpha(x))$ is strictly increasing. -/
theorem strictMonoOn_tet_real {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    StrictMonoOn (fun x : ℝ ↦ (tet α (x : ℂ)).re) (Set.Ioi (-1 : ℝ)) := by
  have hlog_neg : Real.log (tetMultiplier α) < 0 :=
    Real.log_neg (tetMultiplier_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη)
  intro x hx y hy hxy
  dsimp only
  rw [tet_ofReal_eq hα1 hαη hx, tet_ofReal_eq hα1 hαη hy, Complex.ofReal_re, Complex.ofReal_re]
  have hrc_y : 0 < tetRealCoord α y := tetRealCoord_pos hα1 hαη y
  have hrc_lt : tetRealCoord α y < tetRealCoord α x := by
    rw [tetRealCoord, tetRealCoord]
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hxy hlog_neg))
      (tetInitCoord_pos hα1 hαη)
  have hs := strictMonoOn_tetInvRealSum hα1 hαη (tetRealCoord_rad hα1 hαη hx)
  have hlt := hs ⟨hrc_y.le, hrc_lt.le⟩ ⟨(tetRealCoord_pos hα1 hαη x).le, le_rfl⟩ hrc_lt
  linarith

private lemma summable_descFactorial_tetInvReal {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r < (tetInvSeries α).radius) (n : ℕ) :
    Summable fun k : ℕ ↦ (k.descFactorial n : ℝ) * tetInvSeriesCoeff α k * r ^ (k - n) := by
  let p := tetInvSeries α
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact hr
  have hsum_c := ContinuousMultilinearMap.hasSum_eval
    ((p.hasFPowerSeriesOnBall_changeOrigin n (tetInvRadius_pos hα1 hαη)).hasSum hmem)
    fun _ ↦ (1 : ℂ)
  have hsum_r : Summable fun l : ℕ ↦
      ((n + l).choose l : ℝ) * tetInvSeriesCoeff α (n + l) * r ^ l := by
    refine (Complex.reCLM.hasSum hsum_c).summable.congr fun l ↦ ?_
    have heval : ((p.changeOriginSeries n l (fun _ ↦ (r : ℂ))) fun _ ↦ 1) =
        ((n + l).choose l : ℂ) * ((tetInvSeriesCoeff α (n + l) : ℂ) * (r : ℂ) ^ l) := by
      rw [show p = FormalMultilinearSeries.ofScalars ℂ fun k ↦ (tetInvSeriesCoeff α k : ℂ)
        from tetInvSeries_def α, FormalMultilinearSeries.changeOriginSeries_ofScalars_apply]
      simp [nsmul_eq_mul, smul_eq_mul, mul_comm, mul_left_comm]
    have hcast : ((n + l).choose l : ℂ) * ((tetInvSeriesCoeff α (n + l) : ℂ) * (r : ℂ) ^ l) =
        ((((n + l).choose l : ℝ) * tetInvSeriesCoeff α (n + l) * r ^ l : ℝ) : ℂ) := by
      push_cast; ring
    simp only [Complex.reCLM_apply, heval, hcast, Complex.ofReal_re]
  have hsum_shift : Summable fun l : ℕ ↦
      (((l + n).descFactorial n : ℝ) * tetInvSeriesCoeff α (l + n) * r ^ ((l + n) - n)) := by
    refine (hsum_r.mul_left (n.factorial : ℝ)).congr fun l ↦ ?_
    rw [add_comm l n, Nat.add_sub_cancel_left, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm_add]
    push_cast; ring
  refine (Function.Injective.summable_iff (add_left_injective n) fun k hk ↦ ?_).mp hsum_shift
  have hlt : k < n := not_le.mp fun h ↦ hk ⟨k - n, Nat.sub_add_cancel h⟩
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

private lemma re_iteratedDeriv_tetInvSum_eq {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r < (tetInvSeries α).radius) (n : ℕ) :
    (iteratedDeriv n (tetInvSum α) (r : ℂ)).re =
      ∑' k : ℕ, (k.descFactorial n : ℝ) * tetInvSeriesCoeff α k * r ^ (k - n) := by
  have hmem_e : ‖(r : ℂ)‖ₑ < (tetInvSeries α).radius := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr
  have hit :=
    (hasFPowerSeriesOnBall_tetInvSum' hα1 hαη).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hmem_e n
  have hs := summable_descFactorial_tetInvReal hα1 hαη hr0 hr n
  have hts : (∑' k : ℕ, (k.descFactorial n : ℂ) * (tetInvSeriesCoeff α k : ℂ) *
      (r : ℂ) ^ (k - n)) =
      ((∑' k : ℕ, (k.descFactorial n : ℝ) * tetInvSeriesCoeff α k * r ^ (k - n) : ℝ) : ℂ) := by
    simpa using (Complex.ofRealCLM.hasSum hs.hasSum).tsum_eq
  rw [hit, hts, Complex.ofReal_re]

private lemma re_deriv_tetInvSum_pos {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r < (tetInvSeries α).radius) :
    0 < (deriv (tetInvSum α) (r : ℂ)).re := by
  have hre := re_iteratedDeriv_tetInvSum_eq hα1 hαη hr0 hr 1
  rw [iteratedDeriv_one] at hre
  rw [hre]
  have hfin := (summable_descFactorial_tetInvReal hα1 hαη hr0 hr 1).sum_le_tsum
    ({1} : Finset ℕ) (fun k _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (tetInvSeriesCoeff_nonneg hα1 hαη k)) (pow_nonneg hr0 _))
  simp only [Finset.sum_singleton, Nat.descFactorial_one, Nat.cast_one,
    tetInvSeriesCoeff_one, Nat.sub_self, pow_zero, mul_one] at hfin
  simp only [Nat.descFactorial_one]
  linarith

private lemma hasDerivAt_tetCoord {α : ℝ} (z : ℂ) :
    HasDerivAt (tetCoord α) ((Real.log (tetMultiplier α) : ℂ) * tetCoord α z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w * (Real.log (tetMultiplier α) : ℂ))
      (Real.log (tetMultiplier α) : ℂ) z := by
    simpa using (hasDerivAt_id z).mul_const (Real.log (tetMultiplier α) : ℂ)
  exact ((h1.cexp).mul_const (tetInitCoord α : ℂ)).congr_deriv (by rw [tetCoord]; ring)

private lemma deriv_tet_eq {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : -1 < z.re) :
    deriv (tet α) z = -(Real.log (tetMultiplier α) : ℂ) *
      (tetCoord α z * deriv (tetInvSum α) (tetCoord α z)) := by
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  have hS : HasDerivAt (tetInvSum α) (deriv (tetInvSum α) (tetCoord α z)) (tetCoord α z) :=
    (hanS _ (tetCoord_mem_eball hα1 hαη hz)).differentiableAt.hasDerivAt
  have hcomp := (hS.comp z (hasDerivAt_tetCoord z)).const_sub (tetFixedPt α : ℂ)
  have hfn : (fun w ↦ (tetFixedPt α : ℂ) - tetInvSum α (tetCoord α w)) = tet α := by
    ext w; exact (tet_eq_tetInvSum α w).symm
  simp_rw [Function.comp_apply] at hcomp
  rw [hfn] at hcomp
  rw [hcomp.deriv]; ring

private lemma hasDerivAt_tet_real_re {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun u : ℝ ↦ (tet α (u : ℂ)).re) (deriv (tet α) (t : ℂ)).re t := by
  have hdiff :=
    (analyticOnNhd_tet hα1 hαη (t : ℂ) (by simpa using ht)).differentiableAt.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdiff.comp_ofReal

/-- For real $x > 0$, $\frac{d}{dx}\Re(\mathrm{tet}_\alpha(x)) > 0$. -/
theorem deriv_tet_real_pos {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun t : ℝ ↦ (tet α (t : ℂ)).re) x := by
  have hlog_neg : Real.log (tetMultiplier α) < 0 :=
    Real.log_neg (tetMultiplier_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη)
  rw [(hasDerivAt_tet_real_re hα1 hαη (by linarith)).deriv,
    deriv_tet_eq hα1 hαη (by simpa using (by linarith : -1 < x)), tetCoord_ofReal]
  set r : ℝ := tetRealCoord α x
  have hr_pos : 0 < r := tetRealCoord_pos hα1 hαη x
  have hS'_pos :=
    re_deriv_tetInvSum_pos hα1 hαη hr_pos.le (tetRealCoord_rad hα1 hαη (by linarith))
  have hre : ((-(Real.log (tetMultiplier α)) : ℝ) : ℂ) *
      ((r : ℂ) * deriv (tetInvSum α) (r : ℂ)) =
      -(Real.log (tetMultiplier α) : ℂ) * ((r : ℂ) * deriv (tetInvSum α) (r : ℂ)) := by
    push_cast; ring
  rw [← hre, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact mul_pos (neg_pos.mpr hlog_neg) (mul_pos hr_pos hS'_pos)

/-- For real $x > 0$, $\frac{d^2}{dx^2}\Re(\mathrm{tet}_\alpha(x)) < 0$ (strict concavity). -/
theorem deriv2_tet_real_neg {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (tet α (u : ℂ)).re) t) x < 0 := by
  have hlog_neg : Real.log (tetMultiplier α) < 0 :=
    Real.log_neg (tetMultiplier_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη)
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  have hderiv_ev : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (tet α (u : ℂ)).re) t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (deriv (tet α) (t : ℂ)).re := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < x)] with t ht
    exact (hasDerivAt_tet_real_re hα1 hαη ht).deriv
  have hx1 : -1 < (x : ℂ).re := by simp; linarith
  have hdiff2 : HasDerivAt (fun z ↦ deriv (tet α) z)
      (deriv (fun z ↦ deriv (tet α) z) (x : ℂ)) (x : ℂ) :=
    ((analyticOnNhd_tet hα1 hαη).deriv (x : ℂ) hx1).differentiableAt.hasDerivAt
  have hre2 : HasDerivAt (fun t : ℝ ↦ (deriv (tet α) (t : ℂ)).re)
      (deriv (fun z ↦ deriv (tet α) z) (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiff2.comp_ofReal
  rw [hderiv_ev.deriv_eq, hre2.deriv]
  have hderiv_eq_ev : (fun z ↦ deriv (tet α) z) =ᶠ[𝓝 (x : ℂ)]
      fun z ↦ -(Real.log (tetMultiplier α) : ℂ) *
        (tetCoord α z * deriv (tetInvSum α) (tetCoord α z)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx1] with z hz
    exact deriv_tet_eq hα1 hαη hz
  have hcoord := hasDerivAt_tetCoord (α := α) (x : ℂ)
  have hS'_at : HasDerivAt (deriv (tetInvSum α))
      (deriv (deriv (tetInvSum α)) (tetCoord α (x : ℂ))) (tetCoord α (x : ℂ)) :=
    (hanS _ (tetCoord_mem_eball hα1 hαη hx1)).deriv.differentiableAt.hasDerivAt
  have hrhs_at :=
    (hcoord.mul (hS'_at.comp (x : ℂ) hcoord)).const_mul (-(Real.log (tetMultiplier α) : ℂ))
  have hd2_eq : deriv (fun z ↦ deriv (tet α) z) (x : ℂ) =
      ((-(Real.log (tetMultiplier α) ^ 2) : ℝ) : ℂ) *
        (tetCoord α (x : ℂ) * deriv (tetInvSum α) (tetCoord α (x : ℂ)) +
          tetCoord α (x : ℂ) ^ 2 * deriv (deriv (tetInvSum α)) (tetCoord α (x : ℂ))) := by
    have hd := hrhs_at.deriv
    dsimp only [Pi.mul_apply, Function.comp_apply] at hd
    rw [hderiv_eq_ev.deriv_eq, hd]; push_cast; ring
  rw [hd2_eq, tetCoord_ofReal]
  set r : ℝ := tetRealCoord α x
  have hr_pos : 0 < r := tetRealCoord_pos hα1 hαη x
  have hr_rad := tetRealCoord_rad hα1 hαη (x := x) (by linarith)
  have hS'_pos := re_deriv_tetInvSum_pos hα1 hαη hr_pos.le hr_rad
  have hre_S'' := re_iteratedDeriv_tetInvSum_eq hα1 hαη hr_pos.le hr_rad 2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hre_S''
  have hS''_nn : 0 ≤ (deriv (deriv (tetInvSum α)) (r : ℂ)).re := by
    rw [hre_S'']
    exact tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (tetInvSeriesCoeff_nonneg hα1 hαη k)) (pow_nonneg hr_pos.le _)
  rw [← Complex.ofReal_pow]
  simp only [Complex.re_ofReal_mul, Complex.add_re]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hlog_neg.ne))
    (add_pos_of_pos_of_nonneg (mul_pos hr_pos hS'_pos) (mul_nonneg (sq_nonneg r) hS''_nn))

/-- Pure-imaginary periodicity of `tet α` with period $2\pi / |\ln \lambda_\alpha|$. -/
theorem tet_periodic {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) (z : ℂ) :
    tet α (z + ((2 * Real.pi / |Real.log (tetMultiplier α)| : ℝ) : ℂ) * Complex.I) =
      tet α z := by
  have hlog_neg : Real.log (tetMultiplier α) < 0 :=
    Real.log_neg (tetMultiplier_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη)
  have hexp_per : Complex.exp ((z + ((2 * Real.pi / |Real.log (tetMultiplier α)| : ℝ) : ℂ) *
      Complex.I) * (Real.log (tetMultiplier α) : ℂ)) =
      Complex.exp (z * (Real.log (tetMultiplier α) : ℂ)) := by
    have hmul : (z + ((2 * Real.pi / |Real.log (tetMultiplier α)| : ℝ) : ℂ) * Complex.I) *
        (Real.log (tetMultiplier α) : ℂ) =
        z * (Real.log (tetMultiplier α) : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      rw [abs_of_neg hlog_neg]; push_cast; field_simp [hlog_neg.ne]
    rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [tet_def, hexp_per]

private lemma tendsto_tetMultiplier_pow_mul {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    (w : ℂ) :
    Tendsto (fun k : ℕ ↦ (tetMultiplier α : ℂ) ^ k * w) atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (tetMultiplier_pos hα1 hαη).le
    (tetMultiplier_lt_one hα1 hαη)
  have hpow_c : Tendsto (fun k : ℕ ↦ ((tetMultiplier α ^ k : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hpow
  simpa using hpow_c.mul_const w

private lemma injOn_tetInvSum_ball {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    InjOn (tetInvSum α) (Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α)) := by
  obtain ⟨r₀, hr₀, hS_inj⟩ := exists_ball_injOn_tetInvSum hα1 hαη
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  have hωc : (tetFixedPt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hstep : ∀ {w₁ w₂ : ℂ},
      w₁ ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) →
      w₂ ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) →
      tetInvSum α w₁ = tetInvSum α w₂ →
      tetInvSum α ((tetMultiplier α : ℂ) * w₁) =
        tetInvSum α ((tetMultiplier α : ℂ) * w₂) := fun {w₁ w₂} hw₁ hw₂ heq ↦ by
    have he1 := tetInvSum_exp_eq hα1 hαη hw₁
    have he2 := tetInvSum_exp_eq hα1 hαη hw₂
    rw [heq] at he1
    have h1 : tetInvSum α ((tetMultiplier α : ℂ) * w₁) / (tetFixedPt α : ℂ) =
        tetInvSum α ((tetMultiplier α : ℂ) * w₂) / (tetFixedPt α : ℂ) := by
      linear_combination -(he1.trans he2.symm)
    rw [div_eq_mul_inv, div_eq_mul_inv] at h1
    exact mul_right_cancel₀ (inv_ne_zero hωc) h1
  have hiter : ∀ k : ℕ, ∀ {w₁ w₂ : ℂ},
      w₁ ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) →
      w₂ ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) →
      tetInvSum α w₁ = tetInvSum α w₂ →
      (tetMultiplier α : ℂ) ^ k * w₁ ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) ∧
      (tetMultiplier α : ℂ) ^ k * w₂ ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) ∧
      tetInvSum α ((tetMultiplier α : ℂ) ^ k * w₁) =
        tetInvSum α ((tetMultiplier α : ℂ) ^ k * w₂) := fun k ↦ by
    induction k with
    | zero => exact fun hw₁ hw₂ heq ↦ ⟨by simpa using hw₁, by simpa using hw₂, by simpa using heq⟩
    | succ k ih =>
      intro w₁ w₂ hw₁ hw₂ heq
      obtain ⟨h1m, h2m, hkeq⟩ := ih hw₁ hw₂ heq
      rw [pow_succ', mul_assoc, mul_assoc]
      exact ⟨mul_mem_ball_div hα1 hαη h1m, mul_mem_ball_div hα1 hαη h2m, hstep h1m h2m hkeq⟩
  intro w₁ hw₁ w₂ hw₂ heq
  have ht1 := (tendsto_tetMultiplier_pow_mul hα1 hαη w₁).norm
  have ht2 := (tendsto_tetMultiplier_pow_mul hα1 hαη w₂).norm
  rw [norm_zero] at ht1 ht2
  obtain ⟨k, hk1, hk2⟩ := ((ht1.eventually (gt_mem_nhds hr₀)).and
    (ht2.eventually (gt_mem_nhds hr₀))).exists
  obtain ⟨_, _, hkeq⟩ := hiter k hw₁ hw₂ heq
  exact mul_left_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hlam_pos.ne'))
    (hS_inj (by simpa [Metric.mem_ball, dist_zero_right] using hk1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hk2) hkeq)

/-- Strip injectivity (`thmINJ`, `main.tex:490-492`): `tet α` is injective on the horizontal strip
$\{z \in \mathbb{C} \mid -1 < \Re(z) \land 0 \le \Im(z) < 2\pi / |\ln \lambda_\alpha|\}$. -/
theorem injOn_tet_strip {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    InjOn (tet α)
      {z : ℂ | -1 < z.re ∧ 0 ≤ z.im ∧
        z.im < 2 * Real.pi / |Real.log (tetMultiplier α)|} := by
  have hlog_neg : Real.log (tetMultiplier α) < 0 :=
    Real.log_neg (tetMultiplier_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη)
  have hv1_ne : (tetInitCoord α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (tetInitCoord_pos hα1 hαη).ne'
  intro z₁ hz₁ z₂ hz₂ heq
  have hS1 : tetInvSum α (tetCoord α z₁) = tetInvSum α (tetCoord α z₂) := by
    simpa [tet_eq_tetInvSum] using congrArg (fun w ↦ (tetFixedPt α : ℂ) - w) heq
  have hexp_eq : Complex.exp (z₁ * (Real.log (tetMultiplier α) : ℂ)) =
      Complex.exp (z₂ * (Real.log (tetMultiplier α) : ℂ)) :=
    mul_right_cancel₀ hv1_ne (injOn_tetInvSum_ball hα1 hαη
      (tetCoord_mem_ball hα1 hαη hz₁.1) (tetCoord_mem_ball hα1 hαη hz₂.1) hS1)
  have hexp1 : Complex.exp ((z₁ - z₂) * (Real.log (tetMultiplier α) : ℂ)) = 1 := by
    rw [sub_mul, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hre : (z₁.re - z₂.re) * Real.log (tetMultiplier α) = 0 := by
    simpa [Complex.mul_re] using congrArg Complex.re hk
  have hre_eq : z₁.re = z₂.re := by rcases mul_eq_zero.mp hre with h | h <;> linarith
  have him : (z₁.im - z₂.im) * Real.log (tetMultiplier α) = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  have habs_im : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    have hlt : |z₁.im - z₂.im| < 2 * Real.pi / |Real.log (tetMultiplier α)| := by
      rw [abs_lt]; constructor <;> linarith [hz₁.2.1, hz₁.2.2, hz₂.2.1, hz₂.2.2]
    have hmul := mul_lt_mul_of_pos_right hlt (abs_pos.mpr hlog_neg.ne)
    rw [div_mul_cancel₀ _ (abs_pos.mpr hlog_neg.ne).ne'] at hmul
    have him_abs := congrArg abs him
    rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos] at him_abs
    linarith
  have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have hk0 : k = 0 := by
    rcases Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs : |k| < 1) with rfl; rfl
  have him_eq : z₁.im = z₂.im := by
    rw [hk0, Int.cast_zero, zero_mul] at him
    rcases mul_eq_zero.mp him with h | h <;> linarith
  exact Complex.ext hre_eq him_eq

private lemma deriv_tetInvSum_ne_zero {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α)) :
    deriv (tetInvSum α) w ≠ 0 := by
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  have hU_sub := ball_div_subset_eball hα1 hαη
  have hstep : ∀ {v : ℂ}, v ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) →
      deriv (tetInvSum α) ((tetMultiplier α : ℂ) * v) =
        Complex.exp (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * tetInvSum α v) *
          deriv (tetInvSum α) v := by
    intro v hv
    have hev : (fun u ↦ 1 - tetInvSum α ((tetMultiplier α : ℂ) * u) / (tetFixedPt α : ℂ)) =ᶠ[𝓝 v]
        fun u ↦ Complex.exp (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * tetInvSum α u) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with u hu
      exact tetInvSum_exp_eq hα1 hαη hu
    have hS_at := (hanS _ (hU_sub hv)).differentiableAt.hasDerivAt
    have hSm_at := (hanS _ (hU_sub (mul_mem_ball_div hα1 hαη hv))).differentiableAt.hasDerivAt
    have hlhs : HasDerivAt (fun u ↦ 1 - tetInvSum α ((tetMultiplier α : ℂ) * u) /
          (tetFixedPt α : ℂ))
        (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) *
          deriv (tetInvSum α) ((tetMultiplier α : ℂ) * v)) v := by
      have hm : HasDerivAt (fun u ↦ (tetMultiplier α : ℂ) * u) (tetMultiplier α : ℂ) v := by
        simpa using (hasDerivAt_id v).const_mul (tetMultiplier α : ℂ)
      have hcomp : HasDerivAt (fun u ↦ tetInvSum α ((tetMultiplier α : ℂ) * u))
          (deriv (tetInvSum α) ((tetMultiplier α : ℂ) * v) * (tetMultiplier α : ℂ)) v := by
        simpa [Function.comp_def] using hSm_at.comp v hm
      convert (hcomp.div_const (tetFixedPt α : ℂ)).const_sub 1 using 1
      push_cast; ring
    have hrhs : HasDerivAt
        (fun u ↦ Complex.exp (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * tetInvSum α u))
        (Complex.exp (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * tetInvSum α v) *
          (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * deriv (tetInvSum α) v)) v := by
      convert (hS_at.const_mul (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ))).cexp using 1
    have hc_ne : -((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) ≠ 0 := by
      simp [hlam_pos.ne', hω_pos.ne']
    exact mul_left_cancel₀ hc_ne (by
      linear_combination (hlhs.congr_of_eventuallyEq hev.symm).deriv.symm.trans hrhs.deriv)
  intro h0
  have hiter : ∀ k : ℕ,
      (tetMultiplier α : ℂ) ^ k * w ∈ Metric.ball (0 : ℂ) (tetInitCoord α / tetMultiplier α) ∧
      deriv (tetInvSum α) ((tetMultiplier α : ℂ) ^ k * w) = 0 := fun k ↦ by
    induction k with
    | zero => exact ⟨by simpa using hw, by simpa using h0⟩
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact ⟨mul_mem_ball_div hα1 hαη ih.1, by rw [hstep ih.1, ih.2, mul_zero]⟩
  have h0_mem : (0 : ℂ) ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius :=
    Metric.mem_eball_self (tetInvRadius_pos hα1 hαη)
  have hlim := ((hanS 0 h0_mem).deriv.continuousAt.tendsto).comp
    (tendsto_tetMultiplier_pow_mul hα1 hαη w)
  have hlim0 : Tendsto (fun k : ℕ ↦ deriv (tetInvSum α) ((tetMultiplier α : ℂ) ^ k * w))
      atTop (𝓝 0) := by simp [fun k ↦ (hiter k).2]
  have hd0 : deriv (tetInvSum α) 0 = 0 := tendsto_nhds_unique hlim hlim0
  have hit1 :=
    (hasFPowerSeriesOnBall_tetInvSum' hα1 hαη).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      (by simp [tetInvRadius_pos hα1 hαη] : ‖(0 : ℂ)‖ₑ < (tetInvSeries α).radius) 1
  rw [iteratedDeriv_one] at hit1
  have h1_val : deriv (tetInvSum α) 0 = 1 := by
    rw [hit1]
    have honly : ∀ k : ℕ, (k.descFactorial 1 : ℂ) * (tetInvSeriesCoeff α k : ℂ) *
        (0 : ℂ) ^ (k - 1) = if k = 1 then 1 else 0 := fun k ↦ by
      rcases k with _ | _ | k <;> simp
    simp_rw [honly]; simp
  exact one_ne_zero (h1_val.symm.trans hd0)

/-- Non-vanishing complex derivative of `tet α` everywhere on `rightHalfPlane`. -/
theorem deriv_tet_ne_zero {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    deriv (tet α) z ≠ 0 := by
  have hlog_ne : (Real.log (tetMultiplier α) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.log_neg (tetMultiplier_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη)).ne
  have hz1 : -1 < z.re := by rw [mem_rightHalfPlane_iff] at hz; linarith
  rw [deriv_tet_eq hα1 hαη hz1]
  have hcoord_ne : tetCoord α z ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (tetInitCoord_pos hα1 hαη).ne')
  exact mul_ne_zero (neg_ne_zero.mpr hlog_ne)
    (mul_ne_zero hcoord_ne (deriv_tetInvSum_ne_zero hα1 hαη (tetCoord_mem_ball hα1 hαη hz1)))

/-! ### 5. Ray-integral theta representation (`tet_eq_rayIntegral_theta`) -/

private lemma cpow_eq_mul_cpow_sub_one {w : ℂ} (hw : w ≠ 0) (q : ℂ) :
    w ^ q = w * w ^ (q - 1) := by
  conv_lhs => rw [show q = 1 + (q - 1) by ring]
  rw [Complex.cpow_add 1 (q - 1) hw, Complex.cpow_one]

private lemma eqOn_exp_neg_mul_rpow_scaled {a q : ℝ} (ha : 0 < a) :
    Set.EqOn (fun t : ℝ ↦ Real.exp (-a * t) * t ^ (q - 1))
      (fun t : ℝ ↦ a ^ (1 - q) * (Real.exp (-(a * t)) * (a * t) ^ (q - 1))) (Set.Ioi 0) :=
  fun t ht ↦ by
    dsimp only
    rw [Real.mul_rpow ha.le (ht : 0 < t).le, neg_mul]
    have hpow : a ^ (1 - q) * a ^ (q - 1) = 1 := by
      rw [← Real.rpow_add ha, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    linear_combination -(Real.exp (-(a * t)) * t ^ (q - 1)) * hpow

private lemma integrableOn_exp_neg_mul_rpow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * t ^ (q - 1)) (Set.Ioi 0) := by
  have hbase : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (q - 1)) (Set.Ioi 0) := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (q - 1)) 0 ha, mul_zero]
    exact Real.GammaIntegral_convergent hq
  exact MeasureTheory.IntegrableOn.congr_fun (hbase.const_mul (a ^ (1 - q)))
    (eqOn_exp_neg_mul_rpow_scaled ha).symm measurableSet_Ioi

private lemma integral_exp_neg_mul_rpow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * t ^ (q - 1)) = a ^ (-q) * Real.Gamma q := by
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (eqOn_exp_neg_mul_rpow_scaled ha),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) * u ^ (q - 1)) 0 ha,
    mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hq]
  have ha_pow : a ^ (1 - q) * a⁻¹ = a ^ (-q) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; ring
  rw [← mul_assoc, ha_pow]

private lemma integrableOn_cexp_neg_mul_cpow {w q : ℂ} (hw : 0 < w.re) (hq : 0 < q.re) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (t : ℂ) ^ (q - 1)) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * (t : ℂ) ^ (q - 1)) (Set.Ioi 0) :=
    (continuous_const.mul Complex.continuous_ofReal).cexp.continuousOn.mul fun t ht ↦ by
      have hslit : (t : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left; simpa using (ht : 0 < t)
      exact ((continuousAt_cpow_const hslit).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  refine (integrableOn_exp_neg_mul_rpow hw hq).mono'
    (hcont.aestronglyMeasurable (μ := MeasureTheory.volume) measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp [Complex.mul_re]

private lemma integrableOn_mul_cexp_neg_mul_cpow {w q : ℂ} (hw : 0 < w.re) (hq : 0 < q.re) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-w * (t : ℂ)) * (t : ℂ) ^ (q - 1)) (Set.Ioi 0) := by
  refine (integrableOn_cexp_neg_mul_cpow hw (by simp; linarith : 0 < (q + 1).re)).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [show (q + 1) - 1 = q by ring,
    cpow_eq_mul_cpow_sub_one (Complex.ofReal_ne_zero.mpr (ht : 0 < t).ne') q]
  ring

private lemma integral_cexp_neg_mul_cpow {w q : ℂ} (hw : 0 < w.re) (hq : 0 < q.re) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (t : ℂ) ^ (q - 1)) =
      w ^ (-q) * Complex.Gamma q := by
  let I : ℂ → ℂ := fun u ↦
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-u * (t : ℂ)) * (t : ℂ) ^ (q - 1)
  have hderiv_I : ∀ u ∈ rightHalfPlane,
      HasDerivAt I (-(∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) * Complex.exp (-u * (t : ℂ)) * (t : ℂ) ^ (q - 1))) u := by
    intro u hu
    rw [mem_rightHalfPlane_iff] at hu
    let F : ℂ → ℝ → ℂ := fun v t ↦ Complex.exp (-v * (t : ℂ)) * (t : ℂ) ^ (q - 1)
    let F' : ℂ → ℝ → ℂ := fun v t ↦ -(t : ℂ) * Complex.exp (-v * (t : ℂ)) * (t : ℂ) ^ (q - 1)
    let bound : ℝ → ℝ := fun t ↦ Real.exp (-(u.re / 2) * t) * t ^ ((q.re + 1) - 1)
    have hball_mem : Metric.ball u (u.re / 2) ∈ 𝓝 u := Metric.ball_mem_nhds u (half_pos hu)
    have hball_re : ∀ {v : ℂ}, v ∈ Metric.ball u (u.re / 2) → u.re / 2 < v.re :=
      fun {v} hv ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hv
        have h1 := (Complex.abs_re_le_norm (v - u)).trans_lt hv
        rw [Complex.sub_re] at h1; linarith [(abs_lt.mp h1).1]
    have hF_meas : ∀ᶠ v in 𝓝 u,
        MeasureTheory.AEStronglyMeasurable (F v) (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
      filter_upwards [hball_mem] with v hv
      exact (integrableOn_cexp_neg_mul_cpow (by linarith [hball_re hv]) hq).aestronglyMeasurable
    have hF'_meas :
        MeasureTheory.AEStronglyMeasurable (F' u)
          (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (integrableOn_mul_cexp_neg_mul_cpow hu hq).neg.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp [F']; ring)
    have hbound_le : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioi 0)),
        ∀ v ∈ Metric.ball u (u.re / 2), ‖F' v t‖ ≤ bound t := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht v hv
      have htp : 0 < t := ht
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg htp.le,
        Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos htp,
        show (-v * (t : ℂ)).re = -v.re * t by simp [Complex.mul_re],
        Complex.sub_re, Complex.one_re, mul_comm t, mul_assoc,
        show t * t ^ (q.re - 1) = t ^ ((q.re + 1) - 1) by
          rw [show (q.re + 1) - 1 = 1 + (q.re - 1) by ring, Real.rpow_add htp, Real.rpow_one]]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hball_re hv])) (Real.rpow_nonneg htp.le _)
    have hderiv_pt : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioi 0)),
        ∀ v ∈ Metric.ball u (u.re / 2), HasDerivAt (fun x ↦ F x t) (F' v t) v :=
      Filter.Eventually.of_forall fun t v _ ↦ by
        have h1 : HasDerivAt (fun x : ℂ ↦ -x * (t : ℂ)) (-(t : ℂ)) v := by
          simpa using ((hasDerivAt_id v).neg).mul_const (t : ℂ)
        convert (h1.cexp).mul_const ((t : ℂ) ^ (q - 1)) using 1
        dsimp only [F']; ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hball_mem hF_meas (integrableOn_cexp_neg_mul_cpow hu hq) hF'_meas hbound_le
      (integrableOn_exp_neg_mul_rpow (half_pos hu) (by linarith : 0 < q.re + 1)) hderiv_pt).2
    simpa [I, F, F', MeasureTheory.integral_neg] using hd
  have hibp : ∀ u ∈ rightHalfPlane,
      u * (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-u * (t : ℂ)) * (t : ℂ) ^ (q - 1)) =
        q * I u := by
    intro u hu
    rw [mem_rightHalfPlane_iff] at hu
    let g : ℝ → ℂ := fun t ↦ Complex.exp (-u * (t : ℂ)) * (t : ℂ) ^ q
    have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
      (((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).cexp).mul
        ((Complex.continuousAt_cpow_const_of_re_pos (by simp) hq).comp
          Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    have hq0 : q ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hq; exact lt_irrefl _ hq
    have hg0 : g 0 = 0 := by simp [g, Complex.zero_cpow hq0]
    have hg_top : Tendsto g atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q.re u.re hu).congr' ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [g]
      rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        show (-u * (t : ℂ)).re = -u.re * t by simp [Complex.mul_re], mul_comm]
    let g' : ℝ → ℂ := fun t ↦
      -u * ((t : ℂ) * Complex.exp (-u * (t : ℂ)) * (t : ℂ) ^ (q - 1)) +
        q * (Complex.exp (-u * (t : ℂ)) * (t : ℂ) ^ (q - 1))
    have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
      have htp : 0 < t := ht
      have hcexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-u * (x : ℂ)))
          (-u * Complex.exp (-u * (t : ℂ))) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -u * (x : ℂ)) (-u) t := by
          simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-u)
        convert h1.cexp using 1; ring
      have hslit : (t : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left; simpa using htp
      have hcpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ q) (q * (t : ℂ) ^ (q - 1)) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).cpow_const hslit (c := q)).comp_ofReal
      convert hcexp.mul hcpow using 1
      dsimp only [g']
      rw [cpow_eq_mul_cpow_sub_one (Complex.ofReal_ne_zero.mpr htp.ne') q]; ring
    have hint1 := (integrableOn_mul_cexp_neg_mul_cpow hu hq).const_mul (-u)
    have hint2 := (integrableOn_cexp_neg_mul_cpow hu hq).const_mul q
    have hIoi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      hg_cont hg_deriv (hint1.add hint2) hg_top
    rw [hg0, sub_zero, MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hIoi
    dsimp only [I]
    linear_combination -hIoi
  let H : ℂ → ℂ := fun u ↦ u ^ q * I u
  have hH_deriv : ∀ u ∈ rightHalfPlane, HasDerivAt H 0 u := fun u hu ↦ by
    have hu_re : 0 < u.re := mem_rightHalfPlane_iff.mp hu
    have hu0 : u ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hu_re; exact lt_irrefl _ hu_re
    have hslit : u ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; left; exact hu_re
    have hpow : HasDerivAt (fun x : ℂ ↦ x ^ q) (q * u ^ (q - 1)) u := by
      simpa using HasDerivAt.cpow_const (hasDerivAt_id u) hslit (c := q)
    have hzero : q * u ^ (q - 1) * I u +
        u ^ q * (-(∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) * Complex.exp (-u * (t : ℂ)) * (t : ℂ) ^ (q - 1))) = 0 := by
      rw [cpow_eq_mul_cpow_sub_one hu0 q]
      linear_combination -(u ^ (q - 1)) * (hibp u hu)
    change HasDerivAt (fun x ↦ x ^ q * I x) 0 u
    rw [← hzero]
    exact hpow.mul (hderiv_I u hu)
  have hH_fderiv : ∀ u ∈ rightHalfPlane, fderivWithin ℂ H rightHalfPlane u = 0 := fun u hu ↦ by
    rw [DifferentiableAt.fderivWithin (hH_deriv u hu).differentiableAt
      (isOpen_rightHalfPlane.uniqueDiffWithinAt hu)]
    ext1; simp [(hH_deriv u hu).deriv]
  have hH_const := convex_rightHalfPlane.is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hH_deriv u hu).differentiableAt.differentiableWithinAt) hH_fderiv
    (mem_rightHalfPlane_iff.mpr hw)
    (show (1 : ℂ) ∈ rightHalfPlane by simp [mem_rightHalfPlane_iff])
  have hI1 : I 1 = Complex.Gamma q := by
    rw [Complex.Gamma_eq_integral hq, Complex.GammaIntegral]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_exp, mul_comm]
  have hH1 : H 1 = Complex.Gamma q := by simp [H, hI1]
  rw [hH1] at hH_const
  have hw0 : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; exact lt_irrefl _ hw
  have hmul_pow : w ^ (-q) * w ^ q = 1 := by
    rw [← Complex.cpow_add (-q) q hw0, neg_add_cancel, Complex.cpow_zero]
  calc I w = (w ^ (-q) * w ^ q) * I w := by rw [hmul_pow, one_mul]
    _ = w ^ (-q) * H w := by dsimp [H]; ring
    _ = w ^ (-q) * Complex.Gamma q := by rw [hH_const]

private lemma cpow_ofReal_mul {t : ℝ} (ht : 0 < t) {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    ((t : ℂ) * c) ^ w = (t : ℂ) ^ w * c ^ w := by
  have htc : (t : ℂ) * c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hc
  have htp := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero htc, Complex.cpow_def_of_ne_zero htp,
    Complex.cpow_def_of_ne_zero hc, Complex.log_ofReal_mul ht hc,
    ← Complex.ofReal_log ht.le, add_mul, Complex.exp_add]

private lemma cpow_nat_cpow_of_pos {a : ℝ} (ha : 0 < a) (k : ℕ) (w : ℂ) :
    ((a : ℂ) ^ k) ^ w = ((a : ℂ) ^ w) ^ k := by
  rw [← Complex.cpow_natCast (a : ℂ) k,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
  have hexp_eq : Complex.exp (Complex.log (a : ℂ) * (k : ℂ)) =
      Complex.exp ((k : ℂ) * (Real.log a : ℂ)) := by
    rw [← Complex.ofReal_log ha.le, mul_comm]
  have hlog : Complex.log (Complex.exp ((k : ℂ) * (Real.log a : ℂ))) =
      ((k : ℕ) : ℂ) * (Real.log a : ℂ) := by
    have hreal : ((k : ℂ) * (Real.log a : ℂ)) = (((k : ℝ) * Real.log a : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  rw [hexp_eq, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log ha.le, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma integral_ray_exp_mul {μ : ℝ} (hμ : 0 < μ) {c z : ℂ} (hc : 0 < c.re)
    (hz1 : z.re < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(((μ : ℂ) * c) * (t : ℂ))) * ((t : ℂ) * c) ^ (-z) * c) =
      Complex.Gamma (1 - z) * ((μ : ℂ) ^ (z - 1)) := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hc; exact lt_irrefl _ hc
  have hq : 0 < (1 - z).re := by simp; linarith
  have hμc_re : 0 < ((μ : ℂ) * c).re := by simpa [Complex.mul_re] using mul_pos hμ hc
  have heq : Set.EqOn
      (fun t : ℝ ↦ Complex.exp (-(((μ : ℂ) * c) * (t : ℂ))) * ((t : ℂ) * c) ^ (-z) * c)
      (fun t : ℝ ↦ (c ^ (1 - z)) * (Complex.exp (-((μ : ℂ) * c) * (t : ℂ)) *
        (t : ℂ) ^ ((1 - z) - 1))) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [cpow_ofReal_mul (ht : 0 < t) hc0 (-z), cpow_eq_mul_cpow_sub_one hc0 (1 - z),
      show (1 - z) - 1 = -z by ring, neg_mul]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
    MeasureTheory.integral_const_mul, integral_cexp_neg_mul_cpow hμc_re hq,
    show -(1 - z) = z - 1 by ring, cpow_ofReal_mul hμ hc0 (z - 1)]
  have hc_inv : c ^ (1 - z) * c ^ (z - 1) = 1 := by
    rw [← Complex.cpow_add (1 - z) (z - 1) hc0]
    simp [sub_add_sub_cancel, Complex.cpow_zero]
  linear_combination (Complex.Gamma (1 - z) * (μ : ℂ) ^ (z - 1)) * hc_inv

private lemma tetMultiplier_mul_initCoord_rad {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ENNReal.ofReal |tetMultiplier α * tetInitCoord α| < (tetInvSeries α).radius := by
  have hlam_pos := tetMultiplier_pos hα1 hαη
  have hv1 := tetInitCoord_pos hα1 hαη
  rw [abs_of_nonneg (mul_pos hlam_pos hv1).le]
  exact ofReal_lt_radius_of_lt_div hα1 hαη
    ((mul_lt_of_lt_one_left hv1 (tetMultiplier_lt_one hα1 hαη)).trans
      (tetInitCoord_lt_div hα1 hαη))

private lemma iterate_exp_mul_log_one {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ∀ n : ℕ, (fun ξ : ℂ ↦ Complex.exp (ξ * (Real.log α : ℂ)))^[n + 1] 1 =
      tet α ((n + 1 : ℕ) : ℂ)
  | 0 => by
    simp only [Nat.zero_add, Function.iterate_one, one_mul, Nat.cast_one,
      ← Complex.ofReal_exp, Real.exp_log (by linarith : 0 < α)]
    exact (tet_one hα1 hαη).symm
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_exp_mul_log_one hα1 hαη n,
      tet_add_one hα1 hαη (by simp; linarith : (-1 : ℝ) < ((n + 1 : ℕ) : ℂ).re)]
    push_cast; rfl

private lemma tet_nat_succ {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) (n : ℕ) :
    tet α ((n + 1 : ℕ) : ℂ) = (tetFixedPt α : ℂ) -
      ∑' k : ℕ, ((tetInvSeriesCoeff α k * (tetMultiplier α * tetInitCoord α) ^ k : ℝ) : ℂ) *
        ((tetMultiplier α : ℂ) ^ k) ^ n := by
  rw [tet_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hexp_lam : Complex.exp (((n + 1 : ℕ) : ℂ) * (Real.log (tetMultiplier α) : ℂ)) =
      (tetMultiplier α : ℂ) ^ (n + 1) := by
    rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log (tetMultiplier_pos hα1 hαη)]
  rw [hexp_lam, pow_succ', mul_assoc, mul_pow, ← pow_mul, mul_comm k n, pow_mul]
  push_cast; ring

private lemma thetaSeries_tet_aux {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {b : ℕ → ℝ} (hb_nn : ∀ k : ℕ, 0 ≤ b k) (hb_sum : Summable b) (ω : ℝ) (w : ℂ) :
    ∑' n : ℕ, ((ω : ℂ) - ∑' k : ℕ, (b k : ℂ) * ((lam : ℂ) ^ k) ^ n) * w ^ n /
        (n.factorial : ℂ) =
      (ω : ℂ) * Complex.exp w - ∑' k : ℕ, (b k : ℂ) * Complex.exp ((lam : ℂ) ^ k * w) := by
  let F : ℕ → ℕ → ℂ := fun n k ↦ (b k : ℂ) * ((lam : ℂ) ^ k * w) ^ n / (n.factorial : ℂ)
  have hprod_sum : Summable (Function.uncurry F) := by
    have hreal_prod : Summable (fun p : ℕ × ℕ ↦ b p.2 * (‖w‖ ^ p.1 / (p.1.factorial : ℝ))) :=
      (Summable.mul_of_nonneg (Real.summable_pow_div_factorial ‖w‖) hb_sum
        (fun n ↦ div_nonneg (pow_nonneg (norm_nonneg w) n) (Nat.cast_nonneg _)) hb_nn).congr
        fun p ↦ mul_comm _ _
    refine hreal_prod.of_norm_bounded fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    rw [norm_div, norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hb_nn p.2), Complex.norm_real, Real.norm_of_nonneg hlam0,
      Complex.norm_natCast, mul_div_assoc]
    have hle1 : (lam ^ p.2 * ‖w‖) ^ p.1 ≤ ‖w‖ ^ p.1 :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg hlam0 _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg w) (pow_le_one₀ hlam0 hlam1)) _
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hle1 (Nat.cast_nonneg _)) (hb_nn p.2)
  have hF_col : ∀ k : ℕ, HasSum (fun n : ℕ ↦ F n k)
      ((b k : ℂ) * Complex.exp ((lam : ℂ) ^ k * w)) := fun k ↦ by
    have hexp := NormedSpace.expSeries_div_hasSum_exp ((lam : ℂ) ^ k * w)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    exact (hexp.mul_left (b k : ℂ)).congr_fun fun n ↦ by dsimp only [F]; rw [mul_div_assoc]
  have hrow_has : HasSum (fun n : ℕ ↦ ∑' k : ℕ, F n k) (∑' p : ℕ × ℕ, F p.1 p.2) :=
    hprod_sum.hasSum.prod_fiberwise fun n ↦
      (hprod_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2 : Injective (Prod.mk n))).hasSum
  have hleft_has : HasSum (fun n : ℕ ↦ (ω : ℂ) * (w ^ n / (n.factorial : ℂ)))
      ((ω : ℂ) * Complex.exp w) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp w
    rw [← Complex.exp_eq_exp_ℂ] at hexp; exact hexp.mul_left (ω : ℂ)
  have hcomm : ∑' p : ℕ × ℕ, F p.1 p.2 =
      ∑' k : ℕ, (b k : ℂ) * Complex.exp ((lam : ℂ) ^ k * w) := by
    change ∑' p : ℕ × ℕ, Function.uncurry F p = _
    rw [hprod_sum.tsum_prod]
    dsimp only [Function.uncurry]
    rw [← Summable.tsum_comm hprod_sum]
    exact tsum_congr fun k ↦ (hF_col k).tsum_eq
  have hterm : ∀ n : ℕ,
      ((ω : ℂ) - ∑' k : ℕ, (b k : ℂ) * ((lam : ℂ) ^ k) ^ n) * w ^ n / (n.factorial : ℂ) =
        (ω : ℂ) * (w ^ n / (n.factorial : ℂ)) - ∑' k : ℕ, F n k := fun n ↦ by
    rw [sub_mul, sub_div]
    congr 1
    · ring
    · rw [← tsum_mul_right, div_eq_mul_inv, ← tsum_mul_right]
      exact tsum_congr fun k ↦ by dsimp only [F]; rw [mul_pow, div_eq_mul_inv]; ring
  simp_rw [hterm]
  rw [hleft_has.summable.tsum_sub hrow_has.summable, hleft_has.tsum_eq, hrow_has.tsum_eq, hcomm]

private lemma thetaSeries_tet {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) (w : ℂ) :
    thetaSeries (fun ξ ↦ Complex.exp (ξ * (Real.log α : ℂ))) 1 w =
      (tetFixedPt α : ℂ) * Complex.exp w -
        ∑' k : ℕ, ((tetInvSeriesCoeff α k * (tetMultiplier α * tetInitCoord α) ^ k : ℝ) : ℂ) *
          Complex.exp ((tetMultiplier α : ℂ) ^ k * w) := by
  have hlam_pos := tetMultiplier_pos hα1 hαη
  let b : ℕ → ℝ := fun k ↦ tetInvSeriesCoeff α k * (tetMultiplier α * tetInitCoord α) ^ k
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦
    mul_nonneg (tetInvSeriesCoeff_nonneg hα1 hαη k)
      (pow_nonneg (mul_pos hlam_pos (tetInitCoord_pos hα1 hαη)).le k)
  rw [thetaSeries_def]
  have hterm : ∀ n : ℕ,
      (fun ξ : ℂ ↦ Complex.exp (ξ * (Real.log α : ℂ)))^[n + 1] 1 * w ^ n / (n.factorial : ℂ) =
        ((tetFixedPt α : ℂ) - ∑' k : ℕ, (b k : ℂ) * ((tetMultiplier α : ℂ) ^ k) ^ n) *
          w ^ n / (n.factorial : ℂ) := fun n ↦ by
    rw [iterate_exp_mul_log_one hα1 hαη n, tet_nat_succ hα1 hαη n]
  simp_rw [hterm]
  simpa [b] using thetaSeries_tet_aux hlam_pos.le (tetMultiplier_lt_one hα1 hαη).le hb_nn
    (summable_tetInvReal_of_lt hα1 hαη (tetMultiplier_mul_initCoord_rad hα1 hαη)) (tetFixedPt α) w

private lemma re_exp_mul_I_pos {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    0 < (Complex.exp ((φ : ℂ) * Complex.I)).re := by
  rw [Complex.exp_mul_I]
  simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_im] using
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)

private lemma norm_ray_exp_term {a0 r : ℝ} (ha0 : 0 ≤ a0) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    (z : ℂ) {t : ℝ} (ht : 0 < t) :
    let c := Complex.exp ((φ : ℂ) * Complex.I)
    ‖(a0 : ℂ) * Complex.exp (-(((r : ℂ) * c) * (t : ℂ))) * ((t : ℂ) * c) ^ (-z) * c‖ =
      (a0 * Real.exp (φ * z.im)) * (Real.exp (-(r * c.re) * t) * t ^ ((1 - z.re) - 1)) := by
  intro c
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hc_arg : c.arg = φ := by
    have h := abs_lt.mp hφ
    have hmem : φ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [show c = Complex.exp ((φ : ℂ) * Complex.I) from rfl, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.mpr hmem]
  have htc0 : (t : ℂ) * c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hc0
  rw [norm_mul, norm_mul, norm_mul, hc_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ha0, Complex.norm_exp, Complex.norm_cpow_of_ne_zero htc0 (-z),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hc_norm, mul_one,
    Complex.arg_real_mul c ht, hc_arg,
    show (-(((r : ℂ) * c) * (t : ℂ))).re = -(r * c.re) * t by simp [Complex.mul_re],
    Complex.neg_re, Complex.neg_im, div_eq_mul_inv, ← Real.exp_neg,
    show -(φ * -z.im) = φ * z.im by ring, show t ^ (-z.re) = t ^ ((1 - z.re) - 1) by ring_nf]
  ring

private lemma integrableOn_ray_exp_term {a0 r : ℝ} (ha0 : 0 ≤ a0) (hr : 0 < r)
    {φ : ℝ} (hφ : |φ| < Real.pi / 2) {z : ℂ} (hz1 : z.re < 1) :
    let c := Complex.exp ((φ : ℂ) * Complex.I)
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (a0 : ℂ) * Complex.exp (-(((r : ℂ) * c) * (t : ℂ))) *
        ((t : ℂ) * c) ^ (-z) * c) (Set.Ioi 0) := by
  intro c
  have hc_re : 0 < c.re := re_exp_mul_I_pos hφ
  have hlin : Continuous (fun x : ℝ ↦ (x : ℂ) * c) :=
    Complex.continuous_ofReal.mul continuous_const
  have hcexp : Continuous (fun x : ℝ ↦
      (a0 : ℂ) * Complex.exp (-(((r : ℂ) * c) * (x : ℂ)))) :=
    continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).neg.cexp
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (a0 : ℂ) * Complex.exp (-(((r : ℂ) * c) * (t : ℂ))) *
        ((t : ℂ) * c) ^ (-z) * c) (Set.Ioi 0) :=
    (hcexp.continuousOn.mul fun t ht ↦ by
      have hslit : (t : ℂ) * c ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        simpa [Complex.mul_re] using mul_pos (ht : 0 < t) hc_re
      exact ((continuousAt_cpow_const hslit).comp_of_eq hlin.continuousAt rfl).continuousWithinAt
      ).mul continuousOn_const
  refine ((integrableOn_exp_neg_mul_rpow (mul_pos hr hc_re)
      (by linarith : 0 < 1 - z.re)).const_mul (a0 * Real.exp (φ * z.im))).mono'
    (hcont.aestronglyMeasurable (μ := MeasureTheory.volume) measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  exact (norm_ray_exp_term ha0 hφ z (ht : 0 < t)).le

/-- Integral representation of `tet α z` via `thetaSeries` on the strip $0 < \Re(z) < 1$
along any ray $t \mapsto t e^{i\varphi}$ with $|\varphi| < \pi / 2$ (`main.tex:485`). -/
theorem tet_eq_rayIntegral_theta {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1)
    {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    tet α z = rayIntegral (Complex.exp ((φ : ℂ) * Complex.I)) (1 - z)
      (fun w ↦ thetaSeries (fun ξ ↦ Complex.exp (ξ * (Real.log α : ℂ))) 1 w) 0 := by
  have hlam_pos := tetMultiplier_pos hα1 hαη
  have hv1 := tetInitCoord_pos hα1 hαη
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  set c : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hc_re : 0 < c.re := re_exp_mul_I_pos hφ
  let b : ℕ → ℝ := fun k ↦ tetInvSeriesCoeff α k * (tetMultiplier α * tetInitCoord α) ^ k
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k ↦
    mul_nonneg (tetInvSeriesCoeff_nonneg hα1 hαη k) (pow_nonneg (mul_pos hlam_pos hv1).le k)
  let μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  let F0 : ℝ → ℂ := fun t ↦
    (tetFixedPt α : ℂ) * Complex.exp (-(((1 : ℝ) : ℂ) * c * (t : ℂ))) * ((t : ℂ) * c) ^ (-z) * c
  let F : ℕ → ℝ → ℂ := fun k t ↦
    (b k : ℂ) * Complex.exp (-(((tetMultiplier α ^ k : ℝ) : ℂ) * c * (t : ℂ))) *
      ((t : ℂ) * c) ^ (-z) * c
  have hF0_int : MeasureTheory.Integrable F0 μ :=
    integrableOn_ray_exp_term hω_pos.le zero_lt_one hφ hz1
  have hF_int : ∀ k : ℕ, MeasureTheory.Integrable (F k) μ := fun k ↦
    integrableOn_ray_exp_term (hb_nn k) (pow_pos hlam_pos k) hφ hz1
  have hnorm_val : ∀ k : ℕ, ∫ t : ℝ, ‖F k t‖ ∂μ =
      (Real.exp (φ * z.im) * c.re ^ (z.re - 1) * Real.Gamma (1 - z.re)) *
        (tetInvSeriesCoeff α k * (tetMultiplier α ^ z.re * tetInitCoord α) ^ k) := fun k ↦ by
    have hlamk_pos : 0 < tetMultiplier α ^ k := pow_pos hlam_pos k
    have heq : Set.EqOn (fun t : ℝ ↦ ‖F k t‖)
        (fun t : ℝ ↦ (b k * Real.exp (φ * z.im)) *
          (Real.exp (-(tetMultiplier α ^ k * c.re) * t) * t ^ ((1 - z.re) - 1))) (Set.Ioi 0) :=
      fun t ht ↦ norm_ray_exp_term (hb_nn k) hφ z (ht : 0 < t) (r := tetMultiplier α ^ k)
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      MeasureTheory.integral_const_mul,
      integral_exp_neg_mul_rpow (mul_pos hlamk_pos hc_re) (by linarith : 0 < 1 - z.re),
      show -(1 - z.re) = z.re - 1 by ring, Real.mul_rpow hlamk_pos.le hc_re.le]
    have hpow_lam : (tetMultiplier α ^ k) ^ (z.re - 1) = (tetMultiplier α ^ (z.re - 1)) ^ k := by
      rw [← Real.rpow_natCast (tetMultiplier α) k, ← Real.rpow_mul hlam_pos.le,
        ← Real.rpow_natCast (tetMultiplier α ^ (z.re - 1)) k, ← Real.rpow_mul hlam_pos.le,
        mul_comm]
    have hpow_split :
        tetMultiplier α ^ z.re = tetMultiplier α * tetMultiplier α ^ (z.re - 1) := by
      conv_lhs => rw [show z.re = 1 + (z.re - 1) by ring]
      rw [Real.rpow_add hlam_pos, Real.rpow_one]
    dsimp only [b]; rw [hpow_lam, hpow_split, mul_assoc (tetMultiplier α), mul_pow]; ring
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ t : ℝ, ‖F k t‖ ∂μ := by
    simp_rw [hnorm_val]
    have hrad : ENNReal.ofReal |tetMultiplier α ^ z.re * tetInitCoord α| <
        (tetInvSeries α).radius := by
      rw [abs_of_nonneg (mul_pos (Real.rpow_pos_of_pos hlam_pos _) hv1).le]
      exact ofReal_lt_radius_of_lt_div hα1 hαη
        ((mul_lt_of_lt_one_left hv1 (Real.rpow_lt_one hlam_pos.le
          (tetMultiplier_lt_one hα1 hαη) hz0)).trans (tetInitCoord_lt_div hα1 hαη))
    exact (summable_tetInvReal_of_lt hα1 hαη hrad).mul_left _
  have hF_sum_int : MeasureTheory.Integrable (fun t : ℝ ↦ ∑' k : ℕ, F k t) μ := by
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ ∑' k : ℕ, F k t) μ :=
      MeasureTheory.AEStronglyMeasurable.tsum fun k ↦ (hF_int k).aestronglyMeasurable
    have hb_s := summable_tetInvReal_of_lt hα1 hαη (tetMultiplier_mul_initCoord_rad hα1 hαη)
    have hpt_sum : ∀ t ∈ Set.Ioi (0 : ℝ), Summable fun k : ℕ ↦ ‖F k t‖ := fun t ht ↦ by
      have htp : 0 < t := ht
      refine (hb_s.mul_right (Real.exp (φ * z.im) * t ^ ((1 - z.re) - 1))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [norm_ray_exp_term (hb_nn k) hφ z htp (r := tetMultiplier α ^ k)]
      have hexp1 : Real.exp (-(tetMultiplier α ^ k * c.re) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_pos (pow_pos hlam_pos k) hc_re).le) htp.le)
      have hmul1 := (mul_le_mul_of_nonneg_right hexp1
        (Real.rpow_nonneg htp.le ((1 - z.re) - 1))).trans_eq (one_mul _)
      simpa [c, b] using (mul_le_mul_of_nonneg_left hmul1
        (mul_nonneg (hb_nn k) (Real.exp_pos _).le)).trans_eq
        (show b k * Real.exp (φ * z.im) * t ^ ((1 - z.re) - 1) =
          b k * (Real.exp (φ * z.im) * t ^ ((1 - z.re) - 1)) by ring)
    refine ⟨hmeas, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    have hmono : (∫⁻ t : ℝ, ENNReal.ofReal ‖∑' k : ℕ, F k t‖ ∂μ) ≤
        ∫⁻ t : ℝ, ∑' k : ℕ, ENNReal.ofReal ‖F k t‖ ∂μ := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hpt_sum t ht))).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ norm_nonneg _) (hpt_sum t ht))
    rw [MeasureTheory.lintegral_tsum fun k ↦ (hF_int k).norm.aemeasurable.ennreal_ofReal] at hmono
    simp_rw [(fun k ↦ (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hF_int k).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).symm :
      ∀ k : ℕ, (∫⁻ t : ℝ, ENNReal.ofReal ‖F k t‖ ∂μ) = ENNReal.ofReal (∫ t : ℝ, ‖F k t‖ ∂μ))]
      at hmono
    exact hmono.trans_lt hF_norm_sum.tsum_ofReal_lt_top
  have hray_pull : ∀ (a0 r : ℝ), 0 < r →
      ∫ t : ℝ, (a0 : ℂ) * Complex.exp (-(((r : ℂ) * c) * (t : ℂ))) *
        ((t : ℂ) * c) ^ (-z) * c ∂μ =
      Complex.Gamma (1 - z) * ((a0 : ℂ) * ((r : ℂ) ^ (z - 1))) := fun a0 r hr ↦ by
    have heq : ∫ t : ℝ, (a0 : ℂ) * Complex.exp (-(((r : ℂ) * c) * (t : ℂ))) *
          ((t : ℂ) * c) ^ (-z) * c ∂μ =
        (a0 : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-(((r : ℂ) * c) * (t : ℂ))) * ((t : ℂ) * c) ^ (-z) * c := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [heq, integral_ray_exp_mul hr hc_re hz1]; ring
  have hF0_val : ∫ t : ℝ, F0 t ∂μ = Complex.Gamma (1 - z) * (tetFixedPt α : ℂ) := by
    simpa [F0] using hray_pull (tetFixedPt α) 1 zero_lt_one
  have hFk_val : ∀ k : ℕ, ∫ t : ℝ, F k t ∂μ =
      Complex.Gamma (1 - z) *
        ((tetInvSeriesCoeff α k : ℂ) *
          ((tetMultiplier α : ℂ) ^ z * (tetInitCoord α : ℂ)) ^ k) := fun k ↦ by
    have h := hray_pull (b k) (tetMultiplier α ^ k) (pow_pos hlam_pos k)
    have hpow_z := cpow_nat_cpow_of_pos hlam_pos k (z - 1)
    have hz_split := cpow_eq_mul_cpow_sub_one (Complex.ofReal_ne_zero.mpr hlam_pos.ne') z
    dsimp only [F, b] at h ⊢; push_cast at hpow_z h ⊢; rw [h, hpow_z, hz_split]; ring
  have hintegrand_eq : ∀ t : ℝ,
      thetaSeries (fun ξ ↦ Complex.exp (ξ * (Real.log α : ℂ))) 1 (0 - (t : ℂ) * c) *
          ((t : ℂ) * c) ^ ((1 - z) - 1) * c =
        F0 t - ∑' k : ℕ, F k t := fun t ↦ by
    rw [zero_sub, thetaSeries_tet hα1 hαη (-((t : ℂ) * c)), sub_mul, sub_mul]
    congr 1
    · dsimp only [F0]; rw [show (1 - z) - 1 = -z by ring]; simp [mul_comm]
    · rw [← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun k ↦ ?_
      dsimp only [F, b]; rw [show (1 - z) - 1 = -z by ring]; push_cast
      rw [show (tetMultiplier α : ℂ) ^ k * -((t : ℂ) * c) =
        -(((tetMultiplier α : ℂ) ^ k) * c * (t : ℂ)) by ring]
  have hGamma_ne : Complex.Gamma (1 - z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsum_k : Summable fun k : ℕ ↦ (tetInvSeriesCoeff α k : ℂ) *
      ((tetMultiplier α : ℂ) ^ z * (tetInitCoord α : ℂ)) ^ k := by
    simpa [tetCoord, cpow_tetMultiplier_eq_exp hα1 hαη z] using
      summable_tetInvSum (tetCoord_mem_eball hα1 hαη (by linarith : -1 < z.re))
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  rw [rayIntegral_def]
  simp_rw [hintegrand_eq]
  rw [MeasureTheory.integral_sub hF0_int hF_sum_int, hF0_val, ← hint_tsum]
  simp_rw [hFk_val]
  rw [hsum_k.tsum_mul_left (Complex.Gamma (1 - z)), ← mul_sub, inv_mul_cancel_left₀ hGamma_ne,
    tet_eq_series hα1 hαη z]

end Papers.arxiv_2106_03935
