module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhang, Wenqiang Yi, Yuanwei Liu, Qiang
   Wang, "Multi-cell NOMA: Coherent Reconfigurable Intelligent Surfaces Model With Stochastic
   Geometry", arXiv:2103.02450 (v1), https://arxiv.org/abs/2103.02450. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Global Appendix B PGFL Hypergeometric Radial Integral and $\alpha = 2$ Pole Analysis

This module formalizes the Pfaff analytic continuation of Gauss's ordinary hypergeometric function,
the radial probability generating functional (PGFL) integral of Appendix B, and the $\alpha = 2$
path-loss divergence and hypergeometric pole analysis of `arXiv:2103.02450v1` (*Multi-cell NOMA:
Coherent Reconfigurable Intelligent Surfaces Model With Stochastic Geometry*):

1. **Pfaff analytic continuation (`gaussHypergeometricPfaff`)**:
   - Definition `gaussHypergeometricPfaff a b c x = (1 - x) ^ (-a) * ₂F₁ a (c - b) c (x / (x - 1))`
     directly on Mathlib's `ordinaryHypergeometric` and TauCeti's
     `TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one`, valid on $(-\infty, 1/2)$.
     (The pre-existing `PaperLib.Analysis.SpecialFunctions.Hypergeometric.{Pfaff,PfaffExtension}`
     modules cannot be imported on current `HEAD` because their transitive dependency
     `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer` fails to compile under the
     pinned `TauCeti` duplicate declaration `Complex.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add`.)
   - Smoothness `contDiffOn_gaussHypergeometricPfaff`, derivative at $0$
     `hasDerivAt_gaussHypergeometricPfaff_zero`, Gauss differential equation
     `gaussHypergeometricPfaff_ode`, and faithfulness bridge
     `gaussHypergeometricPfaff_pgfl_eq_ordinaryHypergeometric` on $(-1, 1/2)$.
2. **Global Appendix B hypergeometric PGFL radial integral** (valid for all $\tilde{s} \ge 0$ with
   no unit-disk restriction $\tilde{s} < A^\alpha$):
   - Euler-operator identity on the full half-line $(-\infty, 1/2)$ derived directly from the
     hypergeometric ODE `gaussHypergeometricPfaff_ode`.
   - Radial primitive `pgflRadialPrimitive` and exact derivative `hasDerivAt_pgflRadialPrimitive`.
   - Global radial integral `integral_Ioi_pgfl_hypergeometric`, Lebesgue integrability
     `integrableOn_pgfl_radial`, lower bounds `one_le_gaussHypergeometricPfaff_pgfl` and
     `one_lt_gaussHypergeometricPfaff_pgfl`, and strict monotonicity
     `gaussHypergeometricPfaff_pgfl_lt_of_lt`.
3. **Rigorous $\alpha = 2$ radial divergence and hypergeometric pole analysis**:
   - Divergence of the $\alpha = 2$ PGFL radial integral (`lintegral_pgfl_alpha_two_eq_top`).
   - Divergence of ${}_2F_1(-2/\alpha, N; 1 - 2/\alpha; -u)$ to $+\infty$ as $\alpha \to 2^+$
     (`tendsto_gaussHypergeometricPfaff_alpha_two`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_02450.gaussHypergeometricPfaff`,
  `Papers.arxiv_2103_02450.gaussHypergeometricPfaff_def`,
  `Papers.arxiv_2103_02450.gaussHypergeometricPfaff_zero`,
  `Papers.arxiv_2103_02450.contDiffOn_gaussHypergeometricPfaff`,
  `Papers.arxiv_2103_02450.hasDerivAt_gaussHypergeometricPfaff_zero`,
  `Papers.arxiv_2103_02450.gaussHypergeometricPfaff_ode`,
  `Papers.arxiv_2103_02450.gaussHypergeometricPfaff_pgfl_eq_ordinaryHypergeometric`,
  `Papers.arxiv_2103_02450.pgflRadialPrimitive`,
  `Papers.arxiv_2103_02450.pgflRadialPrimitive_def`,
  `Papers.arxiv_2103_02450.hasDerivAt_pgflRadialPrimitive`,
  `Papers.arxiv_2103_02450.pgfl_radial_integrand_nonneg`,
  `Papers.arxiv_2103_02450.integral_Ioi_pgfl_hypergeometric`,
  `Papers.arxiv_2103_02450.integrableOn_pgfl_radial`,
  `Papers.arxiv_2103_02450.one_le_gaussHypergeometricPfaff_pgfl`,
  `Papers.arxiv_2103_02450.gaussHypergeometricPfaff_pgfl_lt_of_lt`,
  `Papers.arxiv_2103_02450.one_lt_gaussHypergeometricPfaff_pgfl`,
  `Papers.arxiv_2103_02450.lintegral_pgfl_alpha_two_eq_top`,
  `Papers.arxiv_2103_02450.tendsto_gaussHypergeometricPfaff_alpha_two`.

## Source correspondence

* `double.tex` (Appendix B, line 405; Corollary 2, lines 291–297):
  - Appendix B PGFL radial integral (line 405): `pgflRadialPrimitive`,
    `hasDerivAt_pgflRadialPrimitive`, `integral_Ioi_pgfl_hypergeometric`,
    `integrableOn_pgfl_radial`.
  - Corollary 2 ($\alpha_t = 2$, lines 291–297) radial divergence and pole analysis:
    `lintegral_pgfl_alpha_two_eq_top`, `tendsto_gaussHypergeometricPfaff_alpha_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_02450

/-! ### 1. Pfaff Analytic Continuation of Gauss's Hypergeometric Function -/

/-- Pfaff analytic continuation of Gauss's ordinary hypergeometric function ${}_2F_1(a, b; c; x)$
to the real half-line $x < 1/2$, defined by
$(1 - x)^{-a} {}_2F_1(a, c - b; c; x / (x - 1))$. -/
def gaussHypergeometricPfaff (a b c x : ℝ) : ℝ :=
  (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))

theorem gaussHypergeometricPfaff_def (a b c x : ℝ) :
    gaussHypergeometricPfaff a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  rfl

@[simp, grind =]
theorem gaussHypergeometricPfaff_zero (a b c : ℝ) :
    gaussHypergeometricPfaff a b c 0 = 1 := by
  rw [gaussHypergeometricPfaff_def, sub_zero, Real.one_rpow, one_mul, zero_div,
    ordinaryHypergeometric_zero]

private lemma pfaff_arg_norm_lt_one {x : ℝ} (hx : x < 1 / 2) :
    ‖x / (x - 1)‖ < 1 := by
  have hx1 : x - 1 < 0 := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_neg hx1, div_lt_one (neg_pos.mpr hx1), abs_lt]
  constructor <;> linarith

/-- Smoothness of `gaussHypergeometricPfaff a b c` to any order on $(-\infty, 1/2)$. -/
theorem contDiffOn_gaussHypergeometricPfaff (a b c : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (gaussHypergeometricPfaff a b c) (Iio (1 / 2 : ℝ)) := by
  have hfun : gaussHypergeometricPfaff a b c =
      fun x : ℝ ↦ (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) :=
    funext (gaussHypergeometricPfaff_def a b c)
  rw [hfun]
  intro x hx
  have hx_lt : x < 1 / 2 := hx
  have hball : x / (x - 1) ∈ Metric.ball (0 : ℝ) 1 :=
    mem_ball_zero_iff.mpr (pfaff_arg_norm_lt_one hx_lt)
  have hpow : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t) ^ (-a)) x :=
    (Real.contDiffAt_rpow_const_of_ne (by linarith)).comp x (contDiffAt_const.sub contDiffAt_id)
  have hmob : ContDiffAt ℝ n (fun t : ℝ ↦ t / (t - 1)) x :=
    contDiffAt_id.div (contDiffAt_id.sub contDiffAt_const) (by linarith)
  have hhyp : ContDiffAt ℝ n (ordinaryHypergeometric a (c - b) c : ℝ → ℝ) (x / (x - 1)) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric (𝔸 := ℝ) a (c - b) c _ hball).contDiffAt
  exact (hpow.mul (hhyp.comp x hmob)).contDiffWithinAt

/-- Derivative of `gaussHypergeometricPfaff a b c` at $0$, for $c \ne 0$. -/
theorem hasDerivAt_gaussHypergeometricPfaff_zero (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (gaussHypergeometricPfaff a b c) (a * b / c) 0 := by
  have hfun : gaussHypergeometricPfaff a b c =
      fun t : ℝ ↦ (1 - t) ^ (-a) * ordinaryHypergeometric a (c - b) c (t / (t - 1)) :=
    funext (gaussHypergeometricPfaff_def a b c)
  rw [hfun]
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-a)) a 0 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    refine ((Real.hasDerivAt_rpow_const (p := -a)
      (Or.inl (by norm_num : (1 - (0 : ℝ)) ≠ 0))).comp 0 hsub).congr_deriv ?_
    simp
  have hmob : HasDerivAt (fun t : ℝ ↦ t / (t - 1)) (-1) 0 := by
    have hden : HasDerivAt (fun t : ℝ ↦ t - 1) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).sub_const 1
    exact ((hasDerivAt_id' (0 : ℝ)).div hden (by norm_num : (0 : ℝ) - 1 ≠ 0)).congr_deriv
      (by norm_num)
  have hhyp : HasDerivAt (ordinaryHypergeometric a (c - b) c : ℝ → ℝ) (a * (c - b) / c)
      ((0 : ℝ) / (0 - 1)) := by
    have hdiff : DifferentiableAt ℝ (ordinaryHypergeometric a (c - b) c : ℝ → ℝ) 0 :=
      (TauCeti.analyticOnNhd_ordinaryHypergeometric (𝔸 := ℝ) a (c - b) c 0
        (by simp)).differentiableAt
    rw [zero_div]
    simpa [TauCeti.deriv_ordinaryHypergeometric_zero] using hdiff.hasDerivAt
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ ordinaryHypergeometric a (c - b) c (t / (t - 1)))
      (-(a * (c - b) / c)) 0 := by
    refine (hhyp.comp 0 hmob).congr_deriv ?_
    ring
  refine (hpow.mul hcomp).congr_deriv ?_
  rw [show (0 : ℝ) / (0 - 1) = 0 by norm_num, ordinaryHypergeometric_zero, sub_zero, Real.one_rpow]
  field_simp [hc]
  ring

private lemma hasDerivAt_gaussHypergeometricPfaff_on_Iio (a b c : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (gaussHypergeometricPfaff a b c)
      (a * (1 - t) ^ (-a - 1) * ordinaryHypergeometric a (c - b) c (t / (t - 1)) -
        (1 - t) ^ (-a - 2) * deriv (ordinaryHypergeometric a (c - b) c : ℝ →
          ℝ) (t / (t - 1))) t := by
  have hfun : gaussHypergeometricPfaff a b c =
      fun u : ℝ ↦ (1 - u) ^ (-a) * ordinaryHypergeometric a (c - b) c (u / (u - 1)) :=
    funext (gaussHypergeometricPfaff_def a b c)
  rw [hfun]
  have h1t : 0 < 1 - t := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hball : t / (t - 1) ∈ Metric.ball (0 : ℝ) 1 :=
    mem_ball_zero_iff.mpr (pfaff_arg_norm_lt_one ht)
  have hpow : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (-a)) (a * (1 - t) ^ (-a - 1)) t := by
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    refine ((Real.hasDerivAt_rpow_const (p := -a) (Or.inl h1t.ne')).comp t hsub).congr_deriv ?_
    ring
  have hmob : HasDerivAt (fun u : ℝ ↦ u / (u - 1)) (-(1 - t) ^ (-(2 : ℝ))) t := by
    have hden : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t :=
      (hasDerivAt_id' t).sub_const 1
    refine ((hasDerivAt_id' t).div hden ht1).congr_deriv ?_
    rw [Real.rpow_neg h1t.le, Real.rpow_two]
    field_simp [ht1, h1t.ne']
    ring
  have hhyp : HasDerivAt (ordinaryHypergeometric a (c - b) c : ℝ → ℝ)
      (deriv (ordinaryHypergeometric a (c - b) c : ℝ → ℝ) (t / (t - 1))) (t / (t - 1)) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric (𝔸 := ℝ) a (c - b) c _
      hball).differentiableAt.hasDerivAt
  refine (hpow.mul (hhyp.comp t hmob)).congr_deriv ?_
  have hrpow_add : (1 - t) ^ (-a) * (1 - t) ^ (-(2 : ℝ)) = (1 - t) ^ (-a - 2) := by
    rw [← Real.rpow_add h1t, show -a + -(2 : ℝ) = -a - 2 by ring]
  calc a * (1 - t) ^ (-a - 1) * ordinaryHypergeometric a (c - b) c (t / (t - 1)) +
        (1 - t) ^ (-a) *
          (deriv (ordinaryHypergeometric a (c - b) c : ℝ → ℝ) (t / (t - 1)) *
            -(1 - t) ^ (-(2 : ℝ)))
      = a * (1 - t) ^ (-a - 1) * ordinaryHypergeometric a (c - b) c (t / (t - 1)) -
          ((1 - t) ^ (-a) * (1 - t) ^ (-(2 : ℝ))) *
            deriv (ordinaryHypergeometric a (c - b) c : ℝ → ℝ) (t / (t - 1)) := by ring
    _ = a * (1 - t) ^ (-a - 1) * ordinaryHypergeometric a (c - b) c (t / (t - 1)) -
          (1 - t) ^ (-a - 2) *
            deriv (ordinaryHypergeometric a (c - b) c : ℝ → ℝ) (t / (t - 1)) := by
        rw [hrpow_add]

/-- **Gauss's hypergeometric differential equation** for `gaussHypergeometricPfaff` on the full
half-line $x < 1/2$, proved by the chain rule and
`TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one`. -/
theorem gaussHypergeometricPfaff_ode (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx : x < 1 / 2) :
    x * (1 - x) * deriv (deriv (gaussHypergeometricPfaff a b c)) x +
      (c - (a + b + 1) * x) * deriv (gaussHypergeometricPfaff a b c) x -
      a * b * gaussHypergeometricPfaff a b c x = 0 := by
  let g : ℝ → ℝ := ordinaryHypergeometric a (c - b) c
  let F : ℝ → ℝ := gaussHypergeometricPfaff a b c
  let F₁ : ℝ → ℝ := fun t ↦
    a * (1 - t) ^ (-a - 1) * g (t / (t - 1)) - (1 - t) ^ (-a - 2) * deriv g (t / (t - 1))
  have h1x : 0 < 1 - x := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hnorm : ‖x / (x - 1)‖ < 1 := pfaff_arg_norm_lt_one hx
  have hball : x / (x - 1) ∈ Metric.ball (0 : ℝ) 1 := mem_ball_zero_iff.mpr hnorm
  have hdF_eq : deriv F =ᶠ[𝓝 x] F₁ := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    exact (hasDerivAt_gaussHypergeometricPfaff_on_Iio a b c ht).deriv
  have hdF_at : deriv F x = F₁ x := (hasDerivAt_gaussHypergeometricPfaff_on_Iio a b c hx).deriv
  have hmob : HasDerivAt (fun u : ℝ ↦ u / (u - 1)) (-(1 - x) ^ (-(2 : ℝ))) x := by
    have hden : HasDerivAt (fun u : ℝ ↦ u - 1) 1 x :=
      (hasDerivAt_id' x).sub_const 1
    refine ((hasDerivAt_id' x).div hden hx1).congr_deriv ?_
    rw [Real.rpow_neg h1x.le, Real.rpow_two]
    field_simp [hx1, h1x.ne']
    ring
  have hg_smooth : ContDiffOn ℝ 2 g (Metric.ball (0 : ℝ) 1) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric (𝔸 := ℝ) a (c - b) c).contDiffOn_of_completeSpace
  have hg1 : HasDerivAt g (deriv g (x / (x - 1))) (x / (x - 1)) :=
    ((hg_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hball)).differentiableAt
      (by norm_num)).hasDerivAt
  have hdg1 : HasDerivAt (deriv g) (deriv (deriv g) (x / (x - 1))) (x / (x - 1)) := by
    have h1 : ContDiffOn ℝ 1 (deriv g) (Metric.ball (0 : ℝ) 1) :=
      hg_smooth.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
    exact ((h1.contDiffAt (Metric.isOpen_ball.mem_nhds hball)).differentiableAt
      (by norm_num)).hasDerivAt
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hp1 : HasDerivAt (fun u : ℝ ↦ a * (1 - u) ^ (-a - 1)) (a * (a +
    1) * (1 - x) ^ (-a - 2)) x := by
    have hr := (Real.hasDerivAt_rpow_const (p := -a - 1) (Or.inl h1x.ne')).comp x hsub
    refine (hr.const_mul a).congr_deriv ?_
    rw [show (-a - 1) - 1 = -a - 2 by ring]
    ring
  have hp2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (-a - 2)) ((a + 2) * (1 - x) ^ (-a - 3)) x := by
    have hr := (Real.hasDerivAt_rpow_const (p := -a - 2) (Or.inl h1x.ne')).comp x hsub
    refine hr.congr_deriv ?_
    rw [show (-a - 2) - 1 = -a - 3 by ring]
    ring
  have hF1_deriv : HasDerivAt F₁
      (a * (a + 1) * (1 - x) ^ (-a - 2) * g (x / (x - 1)) -
        2 * (a + 1) * (1 - x) ^ (-a - 3) * deriv g (x / (x - 1)) +
        (1 - x) ^ (-a - 4) * deriv (deriv g) (x / (x - 1))) x := by
    have ht1 := hp1.mul (hg1.comp x hmob)
    have ht2 := hp2.mul (hdg1.comp x hmob)
    refine (ht1.sub ht2).congr_deriv ?_
    have hr13 : (1 - x) ^ (-a - 1) * (1 - x) ^ (-(2 : ℝ)) = (1 - x) ^ (-a - 3) := by
      rw [← Real.rpow_add h1x]
      congr 1
      ring
    have hr24 : (1 - x) ^ (-a - 2) * (1 - x) ^ (-(2 : ℝ)) = (1 - x) ^ (-a - 4) := by
      rw [← Real.rpow_add h1x]
      congr 1
      ring
    calc (a * (a + 1) * (1 - x) ^ (-a - 2) * g (x / (x - 1)) +
          a * (1 - x) ^ (-a - 1) * (deriv g (x / (x - 1)) * -(1 - x) ^ (-(2 : ℝ)))) -
          ((a + 2) * (1 - x) ^ (-a - 3) * deriv g (x / (x - 1)) +
            (1 - x) ^ (-a - 2) * (deriv (deriv g) (x / (x - 1)) * -(1 - x) ^ (-(2 : ℝ))))
        = a * (a + 1) * (1 - x) ^ (-a - 2) * g (x / (x - 1)) -
            a * ((1 - x) ^ (-a - 1) * (1 - x) ^ (-(2 : ℝ))) * deriv g (x / (x - 1)) -
            (a + 2) * (1 - x) ^ (-a - 3) * deriv g (x / (x - 1)) +
            ((1 - x) ^ (-a - 2) * (1 - x) ^ (-(2 : ℝ))) * deriv (deriv g) (x / (x - 1)) := by ring
      _ = a * (a + 1) * (1 - x) ^ (-a - 2) * g (x / (x - 1)) -
            2 * (a + 1) * (1 - x) ^ (-a - 3) * deriv g (x / (x - 1)) +
            (1 - x) ^ (-a - 4) * deriv (deriv g) (x / (x - 1)) := by
          rw [hr13, hr24]
          ring
  have hddF : deriv (deriv F) x =
      a * (a + 1) * (1 - x) ^ (-a - 2) * g (x / (x - 1)) -
        2 * (a + 1) * (1 - x) ^ (-a - 3) * deriv g (x / (x - 1)) +
        (1 - x) ^ (-a - 4) * deriv (deriv g) (x / (x - 1)) := by
    rw [hdF_eq.deriv_eq, hF1_deriv.deriv]
  have hc_tau : ∀ k : ℕ, (k : ℝ) ≠ -c := fun k hk ↦ hc k (by linarith)
  have hode_g := TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one a (c -
    b) c hc_tau hnorm
  change (x / (x - 1)) * (1 - x / (x - 1)) * deriv (deriv g) (x / (x - 1)) +
      (c - (a + (c - b) + 1) * (x / (x - 1))) * deriv g (x / (x - 1)) -
      a * (c - b) * g (x / (x - 1)) = 0 at hode_g
  have hp_sub1 : (1 - x) ^ (-a - 1) = (1 - x) ^ (-a) * (1 - x)⁻¹ := by
    rw [show -a - 1 = -a + (-1 : ℝ) by ring, Real.rpow_add h1x, Real.rpow_neg_one]
  have hp_sub2 : (1 - x) ^ (-a - 2) = (1 - x) ^ (-a) * (1 - x)⁻¹ ^ 2 := by
    rw [show -a - 2 = -a + (-(2 : ℝ)) by ring, Real.rpow_add h1x]
    congr 1
    rw [Real.rpow_neg h1x.le, Real.rpow_two, inv_pow]
  have hp_sub3 : (1 - x) ^ (-a - 3) = (1 - x) ^ (-a) * (1 - x)⁻¹ ^ 3 := by
    rw [show -a - 3 = -a + (-(3 : ℝ)) by ring, Real.rpow_add h1x]
    congr 1
    rw [Real.rpow_neg h1x.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_pow]
  have hp_sub4 : (1 - x) ^ (-a - 4) = (1 - x) ^ (-a) * (1 - x)⁻¹ ^ 4 := by
    rw [show -a - 4 = -a + (-(4 : ℝ)) by ring, Real.rpow_add h1x]
    congr 1
    rw [Real.rpow_neg h1x.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      inv_pow]
  change x * (1 - x) * deriv (deriv F) x + (c - (a + b + 1) * x) * deriv F x - a * b * F x = 0
  have hF_def : F x = (1 - x) ^ (-a) * g (x / (x - 1)) := gaussHypergeometricPfaff_def a b c x
  rw [hddF, hdF_at, hF_def]
  dsimp only [F₁]
  rw [hp_sub1, hp_sub2, hp_sub3, hp_sub4]
  have hid :
      x * (1 - x) *
          (a * (a + 1) * ((1 - x) ^ (-a) * (1 - x)⁻¹ ^ 2) * g (x / (x - 1)) -
            2 * (a + 1) * ((1 - x) ^ (-a) * (1 - x)⁻¹ ^ 3) * deriv g (x / (x - 1)) +
            ((1 - x) ^ (-a) * (1 - x)⁻¹ ^ 4) * deriv (deriv g) (x / (x - 1))) +
        (c - (a + b + 1) * x) *
          (a * ((1 - x) ^ (-a) * (1 - x)⁻¹) * g (x / (x - 1)) -
            ((1 - x) ^ (-a) * (1 - x)⁻¹ ^ 2) * deriv g (x / (x - 1))) -
        a * b * ((1 - x) ^ (-a) * g (x / (x - 1))) =
      -((1 - x) ^ (-a) * (1 - x)⁻¹) *
        ((x / (x - 1)) * (1 - x / (x - 1)) * deriv (deriv g) (x / (x - 1)) +
          (c - (a + (c - b) + 1) * (x / (x - 1))) * deriv g (x / (x - 1)) -
          a * (c - b) * g (x / (x - 1))) := by
    field_simp [h1x.ne', hx1]
    ring
  rw [hid, hode_g, mul_zero]

private lemma one_sub_two_div_add_nat_ne_zero {α : ℝ} (hα : 2 < α) (n : ℕ) :
    (1 - 2 / α) + (n : ℝ) ≠ 0 := by
  have hα0 : 0 < α := by linarith
  have hpos : 0 < 1 - 2 / α := by
    rw [sub_pos, div_lt_one hα0]
    exact hα
  positivity

private lemma euler_op_eq_rpow_neg_of_gaussOde {α N : ℝ} {s : Set ℝ} {F : ℝ → ℝ} (hα : 2 < α)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hs_lt : ∀ t ∈ s, t < 1 / 2) (hF_smooth : ContDiffOn ℝ 2 F s) (hF_zero : F 0 = 1)
    (hF_ode : ∀ t ∈ s, t * (1 - t) * deriv (deriv F) t +
      ((1 - 2 / α) - (-2 / α + N + 1) * t) * deriv F t - (-2 / α) * N * F t = 0)
    {x : ℝ} (hx : x ∈ s) :
    F x - (α / 2) * x * deriv F x = (1 - x) ^ (-N) := by
  have hα0 : 0 < α := by linarith
  let g : ℝ → ℝ := fun t ↦ F t - (α / 2) * t * deriv F t
  let h : ℝ → ℝ := fun t ↦ (1 - t) ^ N * g t
  have hF_diff : ∀ t ∈ s, DifferentiableAt ℝ F t := fun t ht ↦
    (hF_smooth.contDiffAt (hs_open.mem_nhds ht)).differentiableAt (by norm_num)
  have hdF_diff : ∀ t ∈ s, DifferentiableAt ℝ (deriv F) t := fun t ht ↦ by
    have h1 : ContDiffOn ℝ 1 (deriv F) s := hF_smooth.deriv_of_isOpen hs_open (by norm_num)
    exact (h1.contDiffAt (hs_open.mem_nhds ht)).differentiableAt (by norm_num)
  have hh_deriv : ∀ t ∈ s, HasDerivAt h 0 t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [hs_lt t ht]
    have hFt : HasDerivAt F (deriv F t) t := (hF_diff t ht).hasDerivAt
    have hdFt : HasDerivAt (deriv F) (deriv (deriv F) t) t := (hdF_diff t ht).hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ ↦ (α / 2) * u) (α / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (α / 2)
    have hgt : HasDerivAt g
        (deriv F t - ((α / 2) * deriv F t + (α / 2) * t * deriv (deriv F) t)) t :=
      hFt.sub (hlin.mul hdFt)
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ N) (N * (1 - t) ^ (N - 1) * (-1)) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      exact (Real.hasDerivAt_rpow_const (p := N) (Or.inl h1t.ne')).comp t hsub
    refine (hpow.mul hgt).congr_deriv ?_
    have hode := hF_ode t ht
    have h1t_rpow : (1 - t) ^ N = (1 - t) ^ (N - 1) * (1 - t) := by
      conv_lhs => rw [show N = (N - 1) + 1 by ring, Real.rpow_add h1t, Real.rpow_one]
    have hrel : (1 - t) * (deriv F t - ((α / 2) * deriv F t + (α / 2) * t * deriv (deriv F) t)) -
        N * g t = 0 := by
      dsimp only [g]
      have halg : (1 - t) * (deriv F t - ((α / 2) * deriv F t + (α / 2) * t * deriv (deriv F) t)) -
          N * (F t - (α / 2) * t * deriv F t) =
          -(α / 2) * (t * (1 - t) * deriv (deriv F) t +
            ((1 - 2 / α) - (-2 / α + N + 1) * t) * deriv F t - (-2 / α) * N * F t) := by
        field_simp [hα0.ne']
        ring
      rw [halg, hode, mul_zero]
    rw [h1t_rpow]
    calc N * (1 - t) ^ (N - 1) * (-1) * g t +
          (1 - t) ^ (N - 1) * (1 - t) *
            (deriv F t - ((α / 2) * deriv F t + (α / 2) * t * deriv (deriv F) t))
        = (1 - t) ^ (N - 1) *
            ((1 - t) * (deriv F t - ((α / 2) * deriv F t + (α / 2) * t * deriv (deriv F) t)) -
              N * g t) := by ring
      _ = 0 := by rw [hrel, mul_zero]
  have hh_const : h x = h 0 := by
    refine Convex.is_const_of_fderivWithin_eq_zero hs_conv
      (fun t ht ↦ (hh_deriv t ht).differentiableAt.differentiableWithinAt) ?_ hx h0
    intro t ht
    rw [(hh_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hs_open.uniqueDiffOn t ht)]
    ext
    simp
  have hh0 : h 0 = 1 := by
    dsimp only [h, g]
    rw [sub_zero, Real.one_rpow, one_mul, hF_zero]
    ring
  have h1x : 0 < 1 - x := by linarith [hs_lt x hx]
  have hprod : (1 - x) ^ N * g x = 1 := hh_const.trans hh0
  calc g x = (1 - x) ^ (-N) * ((1 - x) ^ N * g x) := by
        rw [← mul_assoc, ← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero, one_mul]
    _ = (1 - x) ^ (-N) := by rw [hprod, mul_one]

/-- Global Euler-operator identity for the Pfaff analytic continuation
${}_2F_1(-2/\alpha, N; 1 - 2/\alpha; x)$ on the full half-line $x < 1/2$ when $\alpha > 2$:
$F(x) - \frac{\alpha}{2} x F'(x) = (1 - x)^{-N}$. -/
private lemma gaussHypergeometricPfaff_sub_half_alpha_mul_deriv {α N x : ℝ} (hα : 2 < α)
    (hx : x < 1 / 2) :
    gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) x -
      (α / 2) * x * deriv (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α)) x =
      (1 - x) ^ (-N) :=
  euler_op_eq_rpow_neg_of_gaussOde hα isOpen_Iio (convex_Iio (1 / 2 : ℝ))
    (show (0 : ℝ) ∈ Iio (1 / 2 : ℝ) by norm_num) (fun _ ht ↦ ht)
    (contDiffOn_gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α))
    (gaussHypergeometricPfaff_zero _ _ _)
    (fun _ ht ↦ gaussHypergeometricPfaff_ode (-2 / α) N (one_sub_two_div_add_nat_ne_zero hα) ht) hx

private lemma euler_op_homog_eq_zero_of_pos {α b : ℝ} {H : ℝ → ℝ} (hα : 2 < α) (hb : 0 < b)
    (hH_diff : ∀ t ∈ Ioo 0 b, DifferentiableAt ℝ H t)
    (hH_eq : ∀ t ∈ Ioo 0 b, H t - (α / 2) * t * deriv H t = 0)
    (hH_diff0 : DifferentiableAt ℝ H 0) (hH0 : H 0 = 0) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    H x = 0 := by
  have hα0 : 0 < α := by linarith
  let φ : ℝ → ℝ := fun t ↦ t ^ (-2 / α) * H t
  have hφ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt φ 0 t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (-2 / α)) ((-2 / α) * t ^ (-2 / α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have hHt : HasDerivAt H (deriv H t) t := (hH_diff t ht).hasDerivAt
    refine (hpow.mul hHt).congr_deriv ?_
    have htrpow : t ^ (-2 / α) = t ^ (-2 / α - 1) * t := by
      conv_lhs => rw [show -2 / α = (-2 / α - 1) + 1 by ring, Real.rpow_add ht0, Real.rpow_one]
    rw [htrpow]
    calc (-2 / α) * t ^ (-2 / α - 1) * H t + t ^ (-2 / α - 1) * t * deriv H t
        = (-2 / α) * t ^ (-2 / α - 1) * (H t - (α / 2) * t * deriv H t) := by
          field_simp [hα0.ne']
          ring
      _ = 0 := by rw [hH_eq t ht, mul_zero]
  have hφ_const : ∀ t ∈ Ioo 0 b, φ t = φ x := by
    intro t ht
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo 0 b)
      (fun u hu ↦ (hφ_deriv u hu).differentiableAt.differentiableWithinAt) ?_ ht hx
    intro u hu
    rw [(hφ_deriv u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffOn u hu)]
    ext
    simp
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * H t) (𝓝[>] 0) (𝓝 (deriv H 0)) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hH_diff0.hasDerivAt).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)
    refine h0.congr fun t ↦ ?_
    rw [zero_add, hH0, sub_zero, smul_eq_mul]
  have hrpow_lim : Tendsto (fun t : ℝ ↦ t ^ (1 - 2 / α)) (𝓝[>] 0) (𝓝 0) := by
    have hexp_pos : 0 < 1 - 2 / α := by
      rw [sub_pos, div_lt_one hα0]
      exact hα
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 - 2 / α)) 0 :=
      Real.continuousAt_rpow_const 0 (1 - 2 / α) (Or.inr hexp_pos.le)
    have h0 : (0 : ℝ) ^ (1 - 2 / α) = 0 := Real.zero_rpow hexp_pos.ne'
    exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun t : ℝ ↦ t ^ (1 - 2 / α) * (t⁻¹ * H t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_mul] using hrpow_lim.mul hslope
  have hIoo_mem : Ioo (0 : ℝ) b ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hb))
  have hconst_lim : Tendsto (fun _ : ℝ ↦ φ x) (𝓝[>] 0) (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have ht0 : 0 < t := ht.1
    rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht0, show 1 - 2 / α + -1 = -2 / α by ring]
    exact hφ_const t ht
  have hφx : φ x = 0 := tendsto_const_nhds_iff.mp hconst_lim
  have hx_pow_pos : 0 < x ^ (-2 / α) := Real.rpow_pos_of_pos hx.1 (-2 / α)
  exact (mul_eq_zero.mp hφx).resolve_left hx_pow_pos.ne'

/-- **Faithfulness bridge on $(-1, 1/2)$**: `gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) x`
agrees with Mathlib's power-series `ordinaryHypergeometric (-2 / α) N (1 - 2 / α) x` on the
overlapping convergence interval $(-1, 1/2)$ for every $\alpha > 2$. -/
theorem gaussHypergeometricPfaff_pgfl_eq_ordinaryHypergeometric {α N x : ℝ} (hα : 2 < α)
    (hx1 : -1 < x) (hx2 : x < 1 / 2) :
    gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) x =
      ordinaryHypergeometric (-2 / α) N (1 - 2 / α) x := by
  let F₁ : ℝ → ℝ := gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α)
  let F₂ : ℝ → ℝ := ordinaryHypergeometric (-2 / α) N (1 - 2 / α)
  have hIoo_ball : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2 : ℝ), t ∈ Metric.ball (0 : ℝ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hF2_smooth : ContDiffOn ℝ 2 F₂ (Ioo (-1 : ℝ) (1 / 2 : ℝ)) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric (𝔸 := ℝ)
      (-2 / α) N (1 - 2 / α)).contDiffOn_of_completeSpace.mono fun t ht ↦ hIoo_ball t ht
  have hF2_ode : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2 : ℝ),
      t * (1 - t) * deriv (deriv F₂) t +
        ((1 - 2 / α) - (-2 / α + N + 1) * t) * deriv F₂ t - (-2 / α) * N * F₂ t = 0 := by
    intro t ht
    have hnorm : ‖t‖ < 1 := mem_ball_zero_iff.mp (hIoo_ball t ht)
    have hc_tau : ∀ k : ℕ, (k : ℝ) ≠ -(1 - 2 / α) := fun k hk ↦
      one_sub_two_div_add_nat_ne_zero hα k (by linarith)
    exact TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one
      (-2 / α) N (1 - 2 / α) hc_tau hnorm
  have hF2_euler : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2 : ℝ),
      F₂ t - (α / 2) * t * deriv F₂ t = (1 - t) ^ (-N) := fun t ht ↦
    euler_op_eq_rpow_neg_of_gaussOde hα isOpen_Ioo (convex_Ioo (-1 : ℝ) (1 / 2 : ℝ))
      (by norm_num) (fun _ hu ↦ hu.2) hF2_smooth (ordinaryHypergeometric_zero _ _ _) hF2_ode ht
  let D : ℝ → ℝ := fun t ↦ F₁ t - F₂ t
  have hF1_diff : ∀ t ∈ Iio (1 / 2 : ℝ), DifferentiableAt ℝ F₁ t := fun t ht ↦
    ((contDiffOn_gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (n := 1)).contDiffAt
      (isOpen_Iio.mem_nhds ht)).differentiableAt (by norm_num)
  have hF2_diff : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2 : ℝ), DifferentiableAt ℝ F₂ t := fun t ht ↦
    (hF2_smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  have hD_diff : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2 : ℝ), DifferentiableAt ℝ D t := fun t ht ↦
    (hF1_diff t ht.2).sub (hF2_diff t ht)
  have hD_eq : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2 : ℝ), D t - (α / 2) * t * deriv D t = 0 := by
    intro t ht
    have hd : deriv D t = deriv F₁ t - deriv F₂ t :=
      deriv_sub (hF1_diff t ht.2) (hF2_diff t ht)
    have h1 := gaussHypergeometricPfaff_sub_half_alpha_mul_deriv (N := N) hα ht.2
    have h2 := hF2_euler t ht
    dsimp only [D]
    rw [hd]
    change (F₁ t - F₂ t) - (α / 2) * t * (deriv F₁ t - deriv F₂ t) = 0
    linarith
  have hD0 : D 0 = 0 := by
    dsimp only [D, F₁, F₂]
    rw [gaussHypergeometricPfaff_zero, ordinaryHypergeometric_zero, sub_self]
  have hD_diff0 : DifferentiableAt ℝ D 0 := hD_diff 0 (by norm_num)
  have hDx : D x = 0 := by
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · let H : ℝ → ℝ := fun t ↦ D (-t)
      have hneg_mem : ∀ t ∈ Ioo (0 : ℝ) 1, -t ∈ Ioo (-1 : ℝ) (1 / 2 : ℝ) := fun t ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H (-deriv D (-t)) t := fun t ht ↦ by
        have h1 : HasDerivAt D (deriv D (-t)) (-t) := (hD_diff (-t) (hneg_mem t ht)).hasDerivAt
        have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
        refine (h1.comp t hneg).congr_deriv ?_
        ring
      have hH_diff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ H t := fun t ht ↦
        (hH_deriv t ht).differentiableAt
      have hH_eq : ∀ t ∈ Ioo (0 : ℝ) 1, H t - (α / 2) * t * deriv H t = 0 := fun t ht ↦ by
        rw [(hH_deriv t ht).deriv]
        have hdeq := hD_eq (-t) (hneg_mem t ht)
        dsimp only [H]
        linarith
      have hH_diff0 : DifferentiableAt ℝ H 0 := by
        have hneg0 : HasDerivAt (fun u : ℝ ↦ -u) (-1) (0 : ℝ) := (hasDerivAt_id' (0 : ℝ)).neg
        have hD_neg0 : HasDerivAt D (deriv D (-(0 : ℝ))) (-(0 : ℝ)) := by
          simpa only [neg_zero] using hD_diff0.hasDerivAt
        exact (hD_neg0.comp (0 : ℝ) hneg0).differentiableAt
      have hH0 : H 0 = 0 := by simpa [H] using hD0
      have hHx := euler_op_homog_eq_zero_of_pos hα one_pos hH_diff hH_eq hH_diff0 hH0
        (show -x ∈ Ioo (0 : ℝ) 1 from ⟨neg_pos.mpr hx_neg, by linarith⟩)
      simpa [H] using hHx
    · exact hD0
    · exact euler_op_homog_eq_zero_of_pos hα (by norm_num : (0 : ℝ) < 1 / 2)
        (fun t ht ↦ hD_diff t ⟨by linarith [ht.1], ht.2⟩)
        (fun t ht ↦ hD_eq t ⟨by linarith [ht.1], ht.2⟩)
        hD_diff0 hD0 ⟨hx_pos, hx2⟩
  exact sub_eq_zero.mp hDx

/-! ### 2. Global Appendix B Hypergeometric PGFL Radial Integral -/

/-- Radial primitive
$G(y) = \frac{y^2}{2}\left(1 - {}_2F_1\left(-\frac{2}{\alpha}, N; 1 - \frac{2}{\alpha};
-\tilde{s} y^{-\alpha}\right)\right)$ using the Pfaff analytic continuation
`gaussHypergeometricPfaff`, valid globally for all $y > 0$ and $\tilde{s} \ge 0$. -/
def pgflRadialPrimitive (α N s_tilde y : ℝ) : ℝ :=
  y ^ 2 / 2 *
    (1 - gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * y ^ (-α)))

theorem pgflRadialPrimitive_def (α N s_tilde y : ℝ) :
    pgflRadialPrimitive α N s_tilde y =
      y ^ 2 / 2 *
        (1 - gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * y ^ (-α))) := by
  rfl

/-- Exact derivative of `pgflRadialPrimitive` for all $\alpha > 2$, $y > 0$, and $\tilde{s} \ge 0$
with no upper bound on $\tilde{s}$. -/
theorem hasDerivAt_pgflRadialPrimitive {α N s_tilde y : ℝ} (hα : 2 < α) (hy : 0 < y)
    (hs0 : 0 ≤ s_tilde) :
    HasDerivAt (pgflRadialPrimitive α N s_tilde)
      ((1 - 1 / (1 + s_tilde * y ^ (-α)) ^ N) * y) y := by
  have hz_le : -s_tilde * y ^ (-α) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) (Real.rpow_pos_of_pos hy (-α)).le
  have hz_lt : -s_tilde * y ^ (-α) < 1 / 2 := by linarith
  have hpow : HasDerivAt (fun t : ℝ ↦ -s_tilde * t ^ (-α))
      (-s_tilde * (-α * y ^ (-α - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (-s_tilde)
  have hF : HasDerivAt (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α))
      (deriv (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α)) (-s_tilde * y ^ (-α)))
      (-s_tilde * y ^ (-α)) :=
    ((contDiffOn_gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (n := 1)).contDiffAt
      (isOpen_Iio.mem_nhds hz_lt)).differentiableAt one_ne_zero |>.hasDerivAt
  have hcomp : HasDerivAt
      (fun t : ℝ ↦
        1 - gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * t ^ (-α)))
      (-(deriv (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α)) (-s_tilde * y ^ (-α)) *
        (-s_tilde * (-α * y ^ (-α - 1))))) y :=
    by simpa only [Function.comp_apply] using (hF.comp y hpow).const_sub 1
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
    refine ((hasDerivAt_pow 2 y).div_const 2).congr_deriv ?_
    ring
  have hfun : pgflRadialPrimitive α N s_tilde =
      fun t ↦ t ^ 2 / 2 *
        (1 - gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * t ^ (-α))) := by
    ext t
    exact pgflRadialPrimitive_def α N s_tilde t
  rw [hfun]
  refine (hquad.mul hcomp).congr_deriv ?_
  have hkey := gaussHypergeometricPfaff_sub_half_alpha_mul_deriv (N := N) hα hz_lt
  have hy_pow : y ^ 2 * y ^ (-α - 1) = y * y ^ (-α) := by
    have h1 : y ^ 2 = y ^ (2 : ℝ) := (Real.rpow_two y).symm
    have h2 : y * y ^ (-α) = y ^ (1 : ℝ) * y ^ (-α) := by rw [Real.rpow_one]
    rw [h1, h2, ← Real.rpow_add hy, ← Real.rpow_add hy]
    congr 1
    ring
  have h1z : (1 - (-s_tilde * y ^ (-α))) ^ (-N) = 1 / (1 + s_tilde * y ^ (-α)) ^ N := by
    have hpos : 0 < 1 + s_tilde * y ^ (-α) := by positivity
    rw [show 1 - -s_tilde * y ^ (-α) = 1 + s_tilde * y ^ (-α) by ring, Real.rpow_neg hpos.le,
      one_div]
  calc y * (1 - gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * y ^ (-α))) +
        y ^ 2 / 2 *
          -(deriv (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α)) (-s_tilde * y ^ (-α)) *
            (-s_tilde * (-α * y ^ (-α - 1))))
      = y * (1 - (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * y ^ (-α)) -
          (α / 2) * (-s_tilde * (y ^ 2 * y ^ (-α - 1)) / y) *
            deriv (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α))
              (-s_tilde * y ^ (-α)))) := by
        field_simp [hy.ne']
        ring
    _ = y * (1 - (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * y ^ (-α)) -
          (α / 2) * (-s_tilde * y ^ (-α)) *
            deriv (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α))
              (-s_tilde * y ^ (-α)))) := by
        rw [hy_pow, mul_comm y (y ^ (-α)), ← mul_assoc, mul_div_cancel_right₀ _ hy.ne']
    _ = (1 - 1 / (1 + s_tilde * y ^ (-α)) ^ N) * y := by
        rw [hkey, h1z, mul_comm]

private lemma tendsto_pgflRadialPrimitive_atTop {α N s_tilde : ℝ} (hα : 2 < α)
    (hs0 : 0 ≤ s_tilde) :
    Tendsto (pgflRadialPrimitive α N s_tilde) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have hc0 : 1 - 2 / α ≠ 0 := by simpa using one_sub_two_div_add_nat_ne_zero hα 0
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards with y
    simp [pgflRadialPrimitive_def]
  · have hd0 := hasDerivAt_gaussHypergeometricPfaff_zero (-2 / α) N hc0
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd0
    have hz_lim : Tendsto (fun y : ℝ ↦ -s_tilde * y ^ (-α)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 := (tendsto_rpow_neg_atTop hα0).const_mul (-s_tilde)
        rw [mul_zero] at h0
        exact h0
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        exact mul_ne_zero (neg_ne_zero.mpr hs_pos.ne') (Real.rpow_pos_of_pos hy (-α)).ne'
    have hcomp_slope := hslope.comp hz_lim
    have hpow_lim : Tendsto (fun y : ℝ ↦ s_tilde / 2 * y ^ (2 - α)) atTop (𝓝 0) := by
      have hneg : 0 < α - 2 := sub_pos.mpr hα
      have h1 := (tendsto_rpow_neg_atTop hneg).const_mul (s_tilde / 2)
      rw [mul_zero] at h1
      exact h1.congr fun y ↦ by rw [show -(α - 2) = 2 - α by ring]
    have hprod := hpow_lim.mul hcomp_slope
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    dsimp only [Function.comp_apply]
    rw [pgflRadialPrimitive_def, zero_add, gaussHypergeometricPfaff_zero, smul_eq_mul]
    have hy_rpow : y ^ (2 - α) * (-s_tilde * y ^ (-α))⁻¹ = -(y ^ 2 / s_tilde) := by
      have h1 : y ^ (2 - α) = y ^ (2 : ℝ) * y ^ (-α) := by
        rw [show (2 - α : ℝ) = 2 + -α by ring, Real.rpow_add hy]
      have hynz : y ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hy (-α)).ne'
      rw [h1, Real.rpow_two, mul_inv]
      field_simp [hs_pos.ne', hynz]
    calc s_tilde / 2 * y ^ (2 - α) *
          ((-s_tilde * y ^ (-α))⁻¹ *
            (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * y ^ (-α)) - 1))
        = s_tilde / 2 * (y ^ (2 - α) * (-s_tilde * y ^ (-α))⁻¹) *
            (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α)
              (-s_tilde * y ^ (-α)) - 1) := by ring
      _ = y ^ 2 / 2 *
            (1 - gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α)
              (-s_tilde * y ^ (-α))) := by
          rw [hy_rpow]
          field_simp [hs_pos.ne']
          ring

private lemma continuousWithinAt_pgflRadialPrimitive {A α N s_tilde : ℝ} (hA : 0 < A)
    (hs0 : 0 ≤ s_tilde) :
    ContinuousWithinAt (pgflRadialPrimitive α N s_tilde) (Ici A) A := by
  have hz_lt : -s_tilde * A ^ (-α) < 1 / 2 := by
    have hle : -s_tilde * A ^ (-α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) (Real.rpow_pos_of_pos hA (-α)).le
    linarith
  have hhg_cont : ContinuousAt (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α))
      (-s_tilde * A ^ (-α)) :=
    (contDiffOn_gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (n := 1)).continuousOn
      |>.continuousAt (isOpen_Iio.mem_nhds hz_lt)
  have hinner_cont : ContinuousAt (fun t : ℝ ↦ -s_tilde * t ^ (-α)) A :=
    continuousAt_const.mul (Real.continuousAt_rpow_const A (-α) (Or.inl hA.ne'))
  have hfun : pgflRadialPrimitive α N s_tilde =
      fun t ↦ t ^ 2 / 2 *
        (1 - gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * t ^ (-α))) := by
    ext t
    exact pgflRadialPrimitive_def α N s_tilde t
  rw [hfun]
  have hfull : ContinuousAt
      (fun t ↦ t ^ 2 / 2 *
        (1 - gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde * t ^ (-α)))) A :=
    ((continuousAt_id.pow 2).div_const 2).mul
      (continuousAt_const.sub
        (ContinuousAt.comp (f := fun t : ℝ ↦ -s_tilde * t ^ (-α)) hhg_cont hinner_cont))
  exact hfull.continuousWithinAt

theorem pgfl_radial_integrand_nonneg {A α N s_tilde y : ℝ} (hA : 0 < A) (hN : 0 ≤ N)
    (hs0 : 0 ≤ s_tilde) (hy : y ∈ Ioi A) :
    0 ≤ (1 - 1 / (1 + s_tilde * y ^ (-α)) ^ N) * y := by
  have hy0 : 0 < y := hA.trans hy
  have h1 : 1 ≤ (1 + s_tilde * y ^ (-α)) ^ N :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hN
  have h2 : 1 / (1 + s_tilde * y ^ (-α)) ^ N ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  exact mul_nonneg (sub_nonneg.mpr h2) hy0.le

/-- **Global Appendix B PGFL radial integral identity**: for all $A > 0$, $\alpha > 2$,
$N \ge 0$, and $\tilde{s} \ge 0$ (without any unit-disk restriction $\tilde{s} < A^\alpha$),
$\int_A^\infty \left(1 - \frac{1}{(1 + \tilde{s} y^{-\alpha})^N}\right) y\,dy =
\frac{A^2}{2}\left({}_2F_1\left(-\frac{2}{\alpha}, N; 1 - \frac{2}{\alpha};
-\frac{\tilde{s}}{A^\alpha}\right) - 1\right)$. -/
theorem integral_Ioi_pgfl_hypergeometric {A α N s_tilde : ℝ} (hA : 0 < A) (hα : 2 < α)
    (hN : 0 ≤ N) (hs0 : 0 ≤ s_tilde) :
    ∫ y in Ioi A, (1 - 1 / (1 + s_tilde * y ^ (-α)) ^ N) * y =
      A ^ 2 / 2 *
        (gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-s_tilde / A ^ α) - 1) := by
  have hcont := continuousWithinAt_pgflRadialPrimitive (α := α) (N := N) hA hs0
  have hderiv : ∀ y ∈ Ioi A,
      HasDerivAt (pgflRadialPrimitive α N s_tilde)
        ((1 - 1 / (1 + s_tilde * y ^ (-α)) ^ N) * y) y :=
    fun y hy ↦ hasDerivAt_pgflRadialPrimitive hα (hA.trans hy) hs0
  have hnonneg : ∀ y ∈ Ioi A, 0 ≤ (1 - 1 / (1 + s_tilde * y ^ (-α)) ^ N) * y :=
    fun y hy ↦ pgfl_radial_integrand_nonneg hA hN hs0 hy
  have hlim := tendsto_pgflRadialPrimitive_atTop (N := N) hα hs0
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  rw [hint, pgflRadialPrimitive_def, Real.rpow_neg hA.le, ← div_eq_mul_inv]
  ring

/-- Global Lebesgue integrability of the PGFL radial integrand on $(A, \infty)$ for all $A > 0$,
$\alpha > 2$, $N \ge 0$, and $\tilde{s} \ge 0$. -/
theorem integrableOn_pgfl_radial {A α N s_tilde : ℝ} (hA : 0 < A) (hα : 2 < α) (hN : 0 ≤ N)
    (hs0 : 0 ≤ s_tilde) :
    IntegrableOn (fun y : ℝ ↦ (1 - 1 / (1 + s_tilde * y ^ (-α)) ^ N) * y) (Ioi A) :=
  integrableOn_Ioi_deriv_of_nonneg
    (continuousWithinAt_pgflRadialPrimitive (α := α) (N := N) hA hs0)
    (fun _ hy ↦ hasDerivAt_pgflRadialPrimitive hα (hA.trans hy) hs0)
    (fun _ hy ↦ pgfl_radial_integrand_nonneg hA hN hs0 hy)
    (tendsto_pgflRadialPrimitive_atTop (N := N) hα hs0)

/-- Nonnegativity of ${}_2F_1(-2/\alpha, N; 1 - 2/\alpha; -u) - 1$ for all $\alpha > 2$, $N \ge 0$,
and $u \ge 0$. -/
theorem one_le_gaussHypergeometricPfaff_pgfl {α N u : ℝ} (hα : 2 < α) (hN : 0 ≤ N)
    (hu : 0 ≤ u) :
    1 ≤ gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-u) := by
  have hint := integral_Ioi_pgfl_hypergeometric (A := 1) one_pos hα hN hu
  have hnn : 0 ≤ ∫ y in Ioi (1 : ℝ), (1 - 1 / (1 + u * y ^ (-α)) ^ N) * y :=
    setIntegral_nonneg measurableSet_Ioi fun _ hy ↦ pgfl_radial_integrand_nonneg one_pos hN hu hy
  rw [hint, one_pow, Real.one_rpow, div_one] at hnn
  linarith

/-- Strict monotonicity of $u \mapsto {}_2F_1(-2/\alpha, N; 1 - 2/\alpha; -u)$ on $[0, \infty)$
for all $\alpha > 2$ and $N > 0$. -/
theorem gaussHypergeometricPfaff_pgfl_lt_of_lt {α N u₁ u₂ : ℝ} (hα : 2 < α) (hN : 0 < N)
    (hu₁ : 0 ≤ u₁) (h12 : u₁ < u₂) :
    gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-u₁) <
      gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-u₂) := by
  have hu₂ : 0 ≤ u₂ := hu₁.trans h12.le
  have hint1 := integral_Ioi_pgfl_hypergeometric (A := 1) one_pos hα hN.le hu₁
  have hint2 := integral_Ioi_pgfl_hypergeometric (A := 1) one_pos hα hN.le hu₂
  rw [one_pow, Real.one_rpow, div_one] at hint1 hint2
  have hi1 := integrableOn_pgfl_radial (A := 1) (N := N) one_pos hα hN.le hu₁
  have hi2 := integrableOn_pgfl_radial (A := 1) (N := N) one_pos hα hN.le hu₂
  let f₁ : ℝ → ℝ := fun y ↦ (1 - 1 / (1 + u₁ * y ^ (-α)) ^ N) * y
  let f₂ : ℝ → ℝ := fun y ↦ (1 - 1 / (1 + u₂ * y ^ (-α)) ^ N) * y
  have hdiff_int : IntegrableOn (fun y ↦ f₂ y - f₁ y) (Ioi (1 : ℝ)) := hi2.sub hi1
  have hdiff_pos : ∀ y ∈ Ioi (1 : ℝ), 0 < f₂ y - f₁ y := by
    intro y hy
    have hy0 : 0 < y := one_pos.trans hy
    have hlt_base : 1 + u₁ * y ^ (-α) < 1 + u₂ * y ^ (-α) := by
      linarith [mul_lt_mul_of_pos_right h12 (Real.rpow_pos_of_pos hy0 (-α))]
    have hlt_pow : (1 + u₁ * y ^ (-α)) ^ N < (1 + u₂ * y ^ (-α)) ^ N :=
      Real.rpow_lt_rpow (by positivity) hlt_base hN
    have hlt_inv : 1 / (1 + u₂ * y ^ (-α)) ^ N < 1 / (1 + u₁ * y ^ (-α)) ^ N :=
      one_div_lt_one_div_of_lt (by positivity) hlt_pow
    dsimp only [f₁, f₂]
    have hsub : (1 - 1 / (1 + u₂ * y ^ (-α)) ^ N) * y -
        (1 - 1 / (1 + u₁ * y ^ (-α)) ^ N) * y =
        (1 / (1 + u₁ * y ^ (-α)) ^ N - 1 / (1 + u₂ * y ^ (-α)) ^ N) * y := by ring
    rw [hsub]
    exact mul_pos (sub_pos.mpr hlt_inv) hy0
  have hIoc_sub : Ioc (1 : ℝ) 2 ⊆ Ioi (1 : ℝ) := fun _ hy ↦ hy.1
  have hcont_diff : ContinuousOn (fun y ↦ f₂ y - f₁ y) (Icc (1 : ℝ) 2) := by
    have hpos1 : ∀ y ∈ Icc (1 : ℝ) 2, 0 < 1 + u₁ * y ^ (-α) := fun y hy ↦ by
      have hy0 : 0 < y := by linarith [hy.1]
      have hpow : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy0 (-α)
      positivity
    have hpos2 : ∀ y ∈ Icc (1 : ℝ) 2, 0 < 1 + u₂ * y ^ (-α) := fun y hy ↦ by
      have hy0 : 0 < y := by linarith [hy.1]
      have hpow : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy0 (-α)
      positivity
    have hynz : ∀ y ∈ Icc (1 : ℝ) 2, y ≠ 0 := fun y hy ↦ by linarith [hy.1]
    have hc1 : ContinuousOn f₁ (Icc (1 : ℝ) 2) := by
      refine (continuousOn_const.sub (continuousOn_const.div ?_ fun y hy ↦
        (Real.rpow_pos_of_pos (hpos1 y hy) N).ne')).mul continuousOn_id
      exact (continuousOn_const.add (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (hynz y hy)))).rpow_const
        fun y hy ↦ Or.inl (hpos1 y hy).ne'
    have hc2 : ContinuousOn f₂ (Icc (1 : ℝ) 2) := by
      refine (continuousOn_const.sub (continuousOn_const.div ?_ fun y hy ↦
        (Real.rpow_pos_of_pos (hpos2 y hy) N).ne')).mul continuousOn_id
      exact (continuousOn_const.add (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (hynz y hy)))).rpow_const
        fun y hy ↦ Or.inl (hpos2 y hy).ne'
    exact hc2.sub hc1
  have hpos_Ioc : 0 < ∫ y in Ioc (1 : ℝ) 2, (f₂ y - f₁ y) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2) hcont_diff
      (fun y hy ↦ (hdiff_pos y hy.1).le) ⟨(3 / 2 : ℝ), by norm_num, hdiff_pos _ (by norm_num)⟩
  have hle_Ioi : ∫ y in Ioc (1 : ℝ) 2, (f₂ y - f₁ y) ≤ ∫ y in Ioi (1 : ℝ), (f₂ y - f₁ y) :=
    setIntegral_mono_set hdiff_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦ (hdiff_pos y hy).le))
      (Eventually.of_forall hIoc_sub)
  have hsub_eq : ∫ y in Ioi (1 : ℝ), (f₂ y - f₁ y) =
      (∫ y in Ioi (1 : ℝ), f₂ y) - (∫ y in Ioi (1 : ℝ), f₁ y) :=
    integral_sub hi2 hi1
  have hstrict : ∫ y in Ioi (1 : ℝ), f₁ y < ∫ y in Ioi (1 : ℝ), f₂ y := by
    linarith [hpos_Ioc.trans_le hle_Ioi]
  dsimp only [f₁, f₂] at hstrict
  rw [hint1, hint2] at hstrict
  linarith

/-- Strict lower bound $1 < {}_2F_1(-2/\alpha, N; 1 - 2/\alpha; -u)$ for $\alpha > 2$, $N > 0$,
and $u > 0$. -/
theorem one_lt_gaussHypergeometricPfaff_pgfl {α N u : ℝ} (hα : 2 < α) (hN : 0 < N)
    (hu : 0 < u) :
    1 < gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-u) := by
  have h := gaussHypergeometricPfaff_pgfl_lt_of_lt hα hN le_rfl hu
  rwa [neg_zero, gaussHypergeometricPfaff_zero] at h

/-! ### 3. Rigorous $\alpha = 2$ Radial Divergence and Hypergeometric Pole Analysis -/

private lemma pgfl_linear_lower_bound {N t : ℝ} (hN : 0 < N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    N / (2 + N) * t ≤ 1 - 1 / (1 + t) ^ N := by
  have h1t : 0 < 1 + t := by linarith
  have hlog_ge : t / 2 ≤ Real.log (1 + t) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1t
    have h2 : t / 2 ≤ 1 - (1 + t)⁻¹ := by
      have hrew : 1 - (1 + t)⁻¹ = t / (1 + t) := by
        field_simp [h1t.ne']
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_left ht0 h1t (by linarith)
    exact h2.trans h1
  have hmul : N * t / 2 ≤ Real.log (1 + t) * N := by nlinarith
  have hpow_ge : 1 + N * t / 2 ≤ (1 + t) ^ N := by
    rw [Real.rpow_def_of_pos h1t]
    calc 1 + N * t / 2 = N * t / 2 + 1 := by ring
      _ ≤ Real.exp (N * t / 2) := Real.add_one_le_exp _
      _ ≤ Real.exp (Real.log (1 + t) * N) := Real.exp_le_exp.mpr hmul
  have hinv_le : 1 / (1 + t) ^ N ≤ 1 / (1 + N * t / 2) :=
    one_div_le_one_div_of_le (by positivity) hpow_ge
  have hstep : N / (2 + N) * t ≤ 1 - 1 / (1 + N * t / 2) := by
    have hd1 : 0 < 1 + N * t / 2 := by positivity
    have hd2 : 0 < 2 + N := by linarith
    have hrew : 1 - 1 / (1 + N * t / 2) = (N * t / 2) / (1 + N * t / 2) := by
      field_simp [hd1.ne']
      ring
    rw [hrew, div_mul_eq_mul_div, div_le_div_iff₀ hd2 hd1]
    have hsq : 0 ≤ N ^ 2 * (t * (1 - t)) :=
      mul_nonneg (sq_nonneg N) (mul_nonneg ht0 (sub_nonneg.mpr ht1))
    nlinarith
  linarith

private lemma integral_Ioc_inv_eq_log {B R : ℝ} (hB : 0 < B) (hBR : B ≤ R) :
    ∫ y in Ioc B R, y⁻¹ = Real.log (R / B) := by
  rw [← intervalIntegral.integral_of_le hBR,
    integral_inv_of_pos hB (hB.trans_le hBR)]

/-- **Divergence of the $\alpha = 2$ PGFL radial integral**: for every $A > 0$, $N > 0$, and
$\tilde{s} > 0$, the radial integral
$\int_A^\infty \left(1 - \frac{1}{(1 + \tilde{s} y^{-2})^N}\right) y\,dy$ equals $\infty$. -/
theorem lintegral_pgfl_alpha_two_eq_top {A N s_tilde : ℝ} (hA : 0 < A) (hN : 0 < N)
    (hs : 0 < s_tilde) :
    ∫⁻ y in Ioi A, ENNReal.ofReal ((1 - 1 / (1 + s_tilde * y ^ (-(2 : ℝ))) ^ N) * y) = ⊤ := by
  let B : ℝ := max A (Real.sqrt s_tilde)
  have hB_pos : 0 < B := lt_of_lt_of_le hA (le_max_left _ _)
  have hAB : A ≤ B := le_max_left _ _
  have hsqrtB : Real.sqrt s_tilde ≤ B := le_max_right _ _
  let c : ℝ := N * s_tilde / (2 + N)
  have hc_pos : 0 < c := by positivity
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_)
  cases x with
  | top => exact absurd hx (lt_irrefl _)
  | coe r =>
    let R : ℝ := B * Real.exp ((r : ℝ) / c + 1)
    have hBR : B ≤ R := by
      have h1 : (1 : ℝ) ≤ Real.exp ((r : ℝ) / c + 1) := by
        rw [Real.one_le_exp_iff]
        positivity
      nlinarith
    have hlog_ge : (r : ℝ) ≤ c * Real.log (R / B) := by
      have hdiv : R / B = Real.exp ((r : ℝ) / c + 1) := by
        dsimp only [R]
        field_simp [hB_pos.ne']
      rw [hdiv, Real.log_exp]
      have : c * ((r : ℝ) / c + 1) = (r : ℝ) + c := by
        field_simp [hc_pos.ne']
      linarith
    have hinv_int : IntegrableOn (fun y : ℝ ↦ c * y⁻¹) (Ioc B R) := by
      have hcont : ContinuousOn (fun y : ℝ ↦ c * y⁻¹) (Icc B R) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ (hB_pos.trans_le hy.1).ne')
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hval : ∫⁻ y in Ioc B R, ENNReal.ofReal (c * y⁻¹) =
        ENNReal.ofReal (c * Real.log (R / B)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hinv_int
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun y hy ↦ by
          have : 0 < y := hB_pos.trans hy.1
          positivity)),
        integral_const_mul, integral_Ioc_inv_eq_log hB_pos hBR]
    have hpt : ∀ y ∈ Ioc B R,
        ENNReal.ofReal (c * y⁻¹) ≤
          ENNReal.ofReal ((1 - 1 / (1 + s_tilde * y ^ (-(2 : ℝ))) ^ N) * y) := by
      intro y hy
      have hyB : B < y := hy.1
      have hy0 : 0 < y := hB_pos.trans hyB
      have ht0 : 0 ≤ s_tilde * y ^ (-(2 : ℝ)) := by positivity
      have ht1 : s_tilde * y ^ (-(2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hy0.le, Real.rpow_two, ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hy0)]
        have h1 : Real.sqrt s_tilde ≤ y := hsqrtB.trans hyB.le
        calc s_tilde = Real.sqrt s_tilde ^ 2 := (Real.sq_sqrt hs.le).symm
          _ ≤ y ^ 2 := by nlinarith [Real.sqrt_nonneg s_tilde]
      have hlb := pgfl_linear_lower_bound hN ht0 ht1
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul := mul_le_mul_of_nonneg_right hlb hy0.le
      refine le_trans ?_ hmul
      rw [Real.rpow_neg hy0.le, Real.rpow_two]
      dsimp only [c]
      field_simp [hy0.ne', (show 2 + N ≠ 0 by linarith)]
      rfl
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (c * Real.log (R / B)) := ENNReal.ofReal_le_ofReal hlog_ge
      _ = ∫⁻ y in Ioc B R, ENNReal.ofReal (c * y⁻¹) := hval.symm
      _ ≤ ∫⁻ y in Ioc B R,
            ENNReal.ofReal ((1 - 1 / (1 + s_tilde * y ^ (-(2 : ℝ))) ^ N) * y) :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hpt)
      _ ≤ ∫⁻ y in Ioi A,
            ENNReal.ofReal ((1 - 1 / (1 + s_tilde * y ^ (-(2 : ℝ))) ^ N) * y) :=
          lintegral_mono_set fun y hy ↦ hAB.trans_lt hy.1

/-- **Hypergeometric pole divergence as $\alpha \to 2^+$**: for every $N > 0$ and $u > 0$,
${}_2F_1(-2/\alpha, N; 1 - 2/\alpha; -u) \to +\infty$ as $\alpha \to 2^+$. -/
theorem tendsto_gaussHypergeometricPfaff_alpha_two {N u : ℝ} (hN : 0 < N) (hu : 0 < u) :
    Tendsto (fun α : ℝ ↦ gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-u))
      (𝓝[>] 2) atTop := by
  rw [tendsto_atTop]
  intro M
  let B : ℝ := max 1 (Real.sqrt u)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
  have hsqrtB : Real.sqrt u ≤ B := le_max_right _ _
  let c : ℝ := N * (u / 2) / (2 + N)
  have hc_pos : 0 < c := by positivity
  let R : ℝ := B * Real.exp (max (M - 1) 0 / (2 * c) + 1)
  have hR_gt_B : B < R := by
    have h1 : (1 : ℝ) < Real.exp (max (M - 1) 0 / (2 * c) + 1) := by
      rw [Real.one_lt_exp_iff]
      positivity
    nlinarith
  have hR_pos : 0 < R := hB_pos.trans hR_gt_B
  have hlog_ge : M ≤ 1 + 2 * (c * Real.log (R / B)) := by
    have hdiv : R / B = Real.exp (max (M - 1) 0 / (2 * c) + 1) := by
      dsimp only [R]
      field_simp [hB_pos.ne']
    rw [hdiv, Real.log_exp]
    have halg : 2 * (c * (max (M - 1) 0 / (2 * c) + 1)) = max (M - 1) 0 + 2 * c := by
      field_simp [hc_pos.ne']
    rw [halg]
    linarith [le_max_left (M - 1) (0 : ℝ)]
  have hRpow_tend : Tendsto (fun α : ℝ ↦ R ^ (2 - α)) (𝓝[>] 2) (𝓝 1) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ R ^ (2 - α)) 2 :=
      ContinuousAt.rpow continuousAt_const (continuousAt_const.sub continuousAt_id)
        (Or.inl hR_pos.ne')
    have h1 : R ^ (2 - (2 : ℝ)) = 1 := by simp
    rw [← h1]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_half : ∀ᶠ α : ℝ in 𝓝[>] 2, (1 / 2 : ℝ) ≤ R ^ (2 - α) :=
    hRpow_tend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hev_half] with α hα hRhalf
  have hint_eq := integral_Ioi_pgfl_hypergeometric (A := 1) (N := N) (s_tilde := u)
    one_pos hα hN.le hu.le
  rw [one_pow, Real.one_rpow, div_one] at hint_eq
  have hPfaff_eq : gaussHypergeometricPfaff (-2 / α) N (1 - 2 / α) (-u) =
      1 + 2 * ∫ y in Ioi (1 : ℝ), (1 - 1 / (1 + u * y ^ (-α)) ^ N) * y := by
    linarith
  rw [hPfaff_eq]
  have hinv_int : IntegrableOn (fun y : ℝ ↦ c * y⁻¹) (Ioc B R) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ c * y⁻¹) (Icc B R) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ (hB_pos.trans_le hy.1).ne')
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_Ioi := integrableOn_pgfl_radial (A := 1) (N := N) (s_tilde := u)
    one_pos hα hN.le hu.le
  have hsub : Ioc B R ⊆ Ioi (1 : ℝ) := fun y hy ↦ hB_ge1.trans_lt hy.1
  have hint_Ioc : IntegrableOn (fun y : ℝ ↦ (1 - 1 / (1 + u * y ^ (-α)) ^ N) * y) (Ioc B R) :=
    hint_Ioi.mono_set hsub
  have hpt_le : ∀ y ∈ Ioc B R, c * y⁻¹ ≤ (1 - 1 / (1 + u * y ^ (-α)) ^ N) * y := by
    intro y hy
    have hyB : B < y := hy.1
    have hyR : y ≤ R := hy.2
    have hy0 : 0 < y := hB_pos.trans hyB
    have h2a_le : 2 - α ≤ 0 := by linarith [show 2 < α from hα]
    have hy_pow_ge : (1 / 2 : ℝ) ≤ y ^ (2 - α) :=
      hRhalf.trans (Real.rpow_le_rpow_of_nonpos hy0 hyR h2a_le)
    have hu_le : (u / 2) * y ^ (-(2 : ℝ)) ≤ u * y ^ (-α) := by
      have hsplit : y ^ (-α) = y ^ (2 - α) * y ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hy0]
        congr 1
        ring
      rw [hsplit]
      have hpos_y2 : 0 ≤ y ^ (-(2 : ℝ)) := (Real.rpow_pos_of_pos hy0 _).le
      have h1 : u / 2 ≤ u * y ^ (2 - α) := by nlinarith
      calc (u / 2) * y ^ (-(2 : ℝ))
          ≤ (u * y ^ (2 - α)) * y ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right h1 hpos_y2
        _ = u * (y ^ (2 - α) * y ^ (-(2 : ℝ))) := by ring
    have ht0 : 0 ≤ (u / 2) * y ^ (-(2 : ℝ)) := by positivity
    have ht1 : (u / 2) * y ^ (-(2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hy0.le, Real.rpow_two, ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hy0)]
      have h1 : Real.sqrt u ≤ y := hsqrtB.trans hyB.le
      calc u / 2 ≤ u := by linarith
        _ = Real.sqrt u ^ 2 := (Real.sq_sqrt hu.le).symm
        _ ≤ y ^ 2 := by nlinarith [Real.sqrt_nonneg u]
    have hlb := pgfl_linear_lower_bound hN ht0 ht1
    have hmono : 1 - 1 / (1 + (u / 2) * y ^ (-(2 : ℝ))) ^ N ≤
        1 - 1 / (1 + u * y ^ (-α)) ^ N := by
      have hpow_le : (1 + (u / 2) * y ^ (-(2 : ℝ))) ^ N ≤ (1 + u * y ^ (-α)) ^ N :=
        Real.rpow_le_rpow (by positivity) (by linarith) hN.le
      have hinv := one_div_le_one_div_of_le (by positivity) hpow_le
      linarith
    have hmul := mul_le_mul_of_nonneg_right (hlb.trans hmono) hy0.le
    refine le_trans ?_ hmul
    rw [Real.rpow_neg hy0.le, Real.rpow_two]
    dsimp only [c]
    field_simp [hy0.ne', (show 2 + N ≠ 0 by linarith)]
    rfl
  have h1 : c * Real.log (R / B) ≤
      ∫ y in Ioc B R, (1 - 1 / (1 + u * y ^ (-α)) ^ N) * y := by
    rw [← integral_Ioc_inv_eq_log hB_pos hR_gt_B.le, ← integral_const_mul]
    exact setIntegral_mono_on hinv_int hint_Ioc measurableSet_Ioc hpt_le
  have h2 : ∫ y in Ioc B R, (1 - 1 / (1 + u * y ^ (-α)) ^ N) * y ≤
      ∫ y in Ioi (1 : ℝ), (1 - 1 / (1 + u * y ^ (-α)) ^ N) * y :=
    setIntegral_mono_set hint_Ioi
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦
        pgfl_radial_integrand_nonneg one_pos hN.le hu.le hy))
      (Eventually.of_forall hsub)
  linarith [h1.trans h2]

end Papers.arxiv_2103_02450

end
