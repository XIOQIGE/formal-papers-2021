module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Computing the Barnes
   $G$-function and the gamma function in the entire complex plane", arXiv:2109.12061,
   https://arxiv.org/abs/2109.12061. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Kuznetsov, "Computing the Barnes G-function and the gamma function in the entire complex
plane", arXiv:2109.12061 (v2), https://arxiv.org/abs/2109.12061. Original paper copyright (c) 2021
Alexey Kuznetsov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2109_12061.AppendixB
public import Papers.arxiv_2109_12061.GlobalExtension
public import Papers.arxiv_2109_12061.KernelMoments
public import Papers.arxiv_2109_12061.TwoPointPade

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Logarithmic Gamma and Barnes $G$-Function Approximations via Exponential Sums

Formalization of Section 2 (Propositions 1–2) and the global slit-plane algorithm (with
Section 4 and Appendix B instantiations) from Alexey Kuznetsov, *Computing the Barnes $G$-function
and the
gamma function in the entire complex plane* (`arXiv:2109.12061v2`,
`Barnes_G_function_revision2.tex`).

## Main declarations

* `auxF`, `hasDerivAt_auxF`, `deriv_auxF`, `differentiableOn_auxF`, `mul_deriv_auxF_eq_integral`,
  `mul_deriv_expSumPhi_eq_integral`, `logGamma_eq_auxF`, `logBarnesG_eq_auxF`,
  `logBarnesG_eq_logGamma_add_auxF`: Proposition 1, auxiliary integral $F(z)$, and IBP.
* `eta1`, `eta2`, `epsilon1`, `epsilon2`, `bddAbove_norm_eta1`, `bddAbove_norm_eta2`,
  `approxLogGamma`, `approxLogBarnesG`, `norm_logGamma_sub_approxLogGamma_le`,
  `norm_logBarnesG_sub_approxLogBarnesG_le`: Proposition 2 on $\mathrm{Re}(z) \ge 3/2$.
* `globalApproxLogGamma`, `globalApproxLogBarnesG`, `norm_logGamma_sub_globalApproxLogGamma_le`,
  `norm_logBarnesG_sub_globalApproxLogBarnesG_le`, `norm_logGamma_sub_globalApprox_p15_le`,
  `norm_logBarnesG_sub_globalApprox_p15_le`, `norm_logGamma_sub_globalApprox_test3_le`,
  `norm_logBarnesG_sub_globalApprox_test3_le`: global slit-plane algorithm.
* `isBigO_logBarnesG_sub_approxLogBarnesG_nhdsGT_one`,
  `isBigO_logGamma_sub_approxLogGamma_nhdsGT_one`, `cTable120`, `lamTable120`,
  `twoPointPade_table120_sol`, `moments_table120_eq`,
  `not_isBigO_logGamma_sub_approxLogGamma_nhdsGT_one_table1`,
  `isBigO_logGamma_sub_approxLogGamma_infty`, `isBigO_logBarnesG_sub_approxLogBarnesG_infty`,
  `isBigO_logGamma_sub_approxLogGamma_atTop`, `isBigO_logBarnesG_sub_approxLogBarnesG_atTop`: Remark
  1 asymptotics and Table 1 counterexample (line 485 erratum: $\log \Gamma$ rate as $z \to 1^+$ is
  $O((z - 1)^{N_1 - 2})$, not $O((z - 1)^{N_1 - 1})$). -/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped ContDiff Nat Real

namespace Papers.arxiv_2109_12061

/-! ### 1. Auxiliary Laplace integral `auxF`, derivatives, and integration by parts -/

/-- Auxiliary Laplace integral $F(z) = \int_0^\infty e^{-zx} x f(x)\,\mathrm{d}x$
(``). -/
noncomputable def auxF (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) * (kernelF x : ℂ)

/-- Definitional unfolding of `auxF`. -/
theorem auxF_def (z : ℂ) :
    auxF z = ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) * (kernelF x : ℂ) := rfl
private lemma norm_cexp_neg_mul_ofReal (z : ℂ) (x : ℝ) :
    ‖Complex.exp (-z * (x : ℂ))‖ = Real.exp (-z.re * x) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, neg_mul]
private lemma contDiffAt_kernelF {x : ℝ} (hx : 0 ≤ x) : ContDiffAt ℝ ∞ kernelF x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact analyticAt_kernelF_zero.contDiffAt
  · exact (contDiffOn_kernelF_Ioi x hx_pos).contDiffAt (isOpen_Ioi.mem_nhds hx_pos)
private lemma hasDerivAt_cexp_neg_mul_ofReal (w : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ))) (-w * Complex.exp (-w * (x : ℂ))) x := by
  have hC : HasDerivAt (fun u : ℂ ↦ Complex.exp (-w * u))
      (Complex.exp (-w * (x : ℂ)) * (-w)) (x : ℂ) :=
    (Complex.hasDerivAt_exp (-w * (x : ℂ))).comp (x : ℂ)
      (by simpa only [mul_one] using (hasDerivAt_id' (x : ℂ)).const_mul (-w))
  simpa only [Function.comp_def, mul_comm] using hC.comp_ofReal
private lemma integrableOn_cexp_mul_pow_mul_kernelF (n : ℕ) {z : ℂ} (hz : -1 < z.re) :
    IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ n * (kernelF x : ℂ)) (Set.Ioi 0) := by
  have hc : Continuous
      (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ n * (kernelF x : ℂ)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.pow n)).mul (Complex.continuous_ofReal.comp continuous_kernelF)
  refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n (by linarith : 0 < z.re + 1)).const_mul
    (1 / 720 : ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, norm_mul, norm_pow, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_kernelF_le hx.le) (by positivity)).trans_eq
    (by rw [show -((z.re + 1) * x) = -z.re * x + -x by ring, Real.exp_add]; ring)

/-- Half-line integrability of the `auxF` integrand for `-1 < z.re`. -/
theorem integrableOn_auxF_integrand {z : ℂ} (hz : -1 < z.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (x : ℂ) * (kernelF x : ℂ))
      (Set.Ioi 0) := by
  simpa only [pow_one] using integrableOn_cexp_mul_pow_mul_kernelF 1 hz

/-- Complex derivative of `auxF` on `-1 < z.re`:
$F'(z) = -\int_0^\infty e^{-zx} x^2 f(x)\,\mathrm{d}x$. -/
theorem hasDerivAt_auxF {z : ℂ} (hz : -1 < z.re) :
    HasDerivAt auxF
      (-∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ 2 * (kernelF x : ℂ)) z := by
  let r : ℝ := (z.re - 1) / 2; have hr_lt : r < z.re := by dsimp only [r]; linarith
  have hr_pos : 0 < r + 1 := by dsimp only [r]; linarith
  let F : ℂ → ℝ → ℂ := fun w x ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) * (kernelF x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w x ↦ -(Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * (kernelF x : ℂ))
  have hbound : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ {w : ℂ | r < w.re},
      ‖F' w x‖ ≤ (1 / 720 : ℝ) * (x ^ 2 * Real.exp (-((r + 1) * x))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) w (hw : r < w.re)
    dsimp only [F']; rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_cexp_neg_mul_ofReal,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, Complex.norm_real, Real.norm_eq_abs]
    have hexp : Real.exp (-w.re * x) ≤ Real.exp (-r * x) := Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp (sq_nonneg x)) (abs_kernelF_le hx.le)
      (abs_nonneg _) (by positivity)).trans_eq
      (by rw [show -((r + 1) * x) = -r * x + -x by ring, Real.exp_add]; ring)
  have hderiv : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ {w : ℂ | r < w.re},
      HasDerivAt (fun u : ℂ ↦ F u x) (F' w x) w := by
    filter_upwards with x w _
    have hd : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u * (x : ℂ)))
        (Complex.exp (-w * (x : ℂ)) * -(x : ℂ)) w := by
      simpa using ((hasDerivAt_id' w).neg.mul_const (x : ℂ)).cexp
    simpa only [F, F'] using
      ((hd.mul_const (x : ℂ)).mul_const (kernelF x : ℂ)).congr_deriv (by ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr_lt)
    (Eventually.of_forall fun _ ↦ (((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul Complex.continuous_ofReal).mul
      (Complex.continuous_ofReal.comp continuous_kernelF)).aestronglyMeasurable)
    (integrableOn_auxF_integrand hz)
    (integrableOn_cexp_mul_pow_mul_kernelF 2 hz).neg.aestronglyMeasurable hbound
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 hr_pos).const_mul (1 / 720 : ℝ)) hderiv).2
  change HasDerivAt auxF _ z at hmain; simpa only [F', integral_neg] using hmain

/-- Explicit formula for `deriv auxF z` on `-1 < z.re`. -/
theorem deriv_auxF {z : ℂ} (hz : -1 < z.re) :
    deriv auxF z =
      -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ 2 * (kernelF x : ℂ) :=
  (hasDerivAt_auxF hz).deriv

/-- Holomorphy of `auxF` on the half-plane `{z : ℂ | -1 < z.re}`. -/
theorem differentiableOn_auxF : DifferentiableOn ℂ auxF {z : ℂ | -1 < z.re} :=
  fun _ hz ↦ (hasDerivAt_auxF hz).differentiableAt.differentiableWithinAt
private lemma laplace_ibp_Ioi {w : ℂ} {v v' : ℝ → ℂ} {v0 : ℂ}
    (hv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x)
    (hint_v : IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * v x) (Set.Ioi 0))
    (hint_v' : IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * v' x) (Set.Ioi 0))
    (h0 : Tendsto v (𝓝[>] 0) (𝓝 v0))
    (hinf : Tendsto (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * v x) atTop (𝓝 0)) :
    w * ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * v x =
      v0 + ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * v' x := by
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-w * (x : ℂ))
  let u' : ℝ → ℂ := fun x ↦ -w * Complex.exp (-w * (x : ℂ))
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 v0) := by
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt u 0 :=
        Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (by fun_prop))
      simpa [u] using hc.tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto (fun x ↦ u x * v x) (𝓝[>] 0) (𝓝 v0); simpa only [one_mul] using hu0.mul h0
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_cexp_neg_mul_ofReal w x) hv hint_v'
    (IntegrableOn.congr_fun (hint_v.const_mul (-w))
      (fun _ _ ↦ by dsimp only [Pi.mul_apply, u']; ring) measurableSet_Ioi) hzero hinf
  have hright : ∫ x in Set.Ioi (0 : ℝ), u' x * v x =
      -(w * ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * v x) := by
    rw [← integral_const_mul, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [u']; ring
  rw [zero_sub, hright] at hibp; linear_combination -hibp
private lemma laplace_sq_ibp_Ioi {w : ℂ} {g g' : ℝ → ℂ}
    (hg : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x) (hcont : Continuous g)
    (hi1 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 1 * g x) (Set.Ioi 0))
    (hi2 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * g x) (Set.Ioi 0))
    (hi3 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * g' x) (Set.Ioi 0))
    (hinf : Tendsto (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * ((x : ℂ) ^ 2 * g x)) atTop (𝓝 0)) :
    w * (-∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * g x) =
      -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) *
        (2 * (x : ℂ) * g x + (x : ℂ) ^ 2 * g' x) := by
  have hv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 * g t)
      (2 * (x : ℂ) * g x + (x : ℂ) ^ 2 * g' x) x := fun x hx ↦ by
    have hx_pow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
      simpa only [Function.comp_def, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal
    convert hx_pow.mul (hg x hx) using 1
  have h0 : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ 2 * g x) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (x : ℂ) ^ 2 * g x) 0 :=
      (Complex.continuous_ofReal.pow 2).continuousAt.mul hcont.continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hibp := laplace_ibp_Ioi hv
    (IntegrableOn.congr_fun hi2 (fun _ _ ↦ by ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun ((hi1.const_mul (2 : ℂ)).add hi3)
      (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi) h0 hinf
  rw [zero_add, show ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * ((x : ℂ) ^ 2 * g x) =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ 2 * g x from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring] at hibp
  linear_combination -hibp
private lemma integrableOn_cexp_mul_pow_mul_deriv_kernelF (n : ℕ) {w : ℂ} (hw : -1 < w.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ n *
      ((deriv kernelF x : ℝ) : ℂ)) (Set.Ioi 0) := by
  have hr : 0 < w.re + 1 := by linarith
  have hc : ContinuousOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ n *
      ((deriv kernelF x : ℝ) : ℂ)) (Set.Ioi 0) :=
    (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.pow n)).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn fun x hx ↦
        ((contDiffAt_kernelF (le_of_lt hx)).derivWithin (by simp) :
          ContDiffAt ℝ ∞ (deriv kernelF) x).continuousAt.continuousWithinAt)
  refine (((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hr).const_mul (1 / 720 : ℝ)).add
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n + 1) hr).const_mul (1 / 15120 : ℝ))).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, norm_mul, norm_pow, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_deriv_kernelF_le hx.le) (by positivity)).trans_eq
    (by dsimp only [Pi.add_apply]; rw [show -((w.re + 1) * x) = -w.re * x + -x by ring,
      Real.exp_add, pow_succ]; ring)

/-- Integration by parts for `auxF` on `-1 < w.re`:
$w F'(w) = -\int_0^\infty e^{-wx} (2x f(x) + x^2 f'(x))\,\mathrm{d}x$. -/
theorem mul_deriv_auxF_eq_integral {w : ℂ} (hw : -1 < w.re) :
    w * deriv auxF w = -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) *
      (2 * (x : ℂ) * (kernelF x : ℂ) + (x : ℂ) ^ 2 * ((deriv kernelF x : ℝ) : ℂ)) := by
  rw [deriv_auxF hw]
  refine laplace_sq_ibp_Ioi (fun x hx ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      ((differentiableOn_kernelF_Ioi.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt))
    (Complex.continuous_ofReal.comp continuous_kernelF)
    (integrableOn_cexp_mul_pow_mul_kernelF 1 hw) (integrableOn_cexp_mul_pow_mul_kernelF 2 hw)
    (integrableOn_cexp_mul_pow_mul_deriv_kernelF 2 hw) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [Real.rpow_two, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (w.re + 1) (by linarith)).const_mul
        (1 / 720 : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [norm_mul, norm_pow, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_kernelF_le hx.le) (sq_nonneg x))
    (Real.exp_pos _).le).trans_eq
    (by rw [show -(w.re + 1) * x = -w.re * x + -x by ring, Real.exp_add]; ring)
private lemma hasDerivAt_expSum {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) :
    HasDerivAt (expSum c lam)
      (∑ j : Fin p, c j * (-lam j) * Complex.exp (-lam j * (x : ℂ))) x := by
  rw [funext (expSum_def c lam)]; exact HasDerivAt.fun_sum fun j _ ↦
    ((hasDerivAt_cexp_neg_mul_ofReal (lam j) x).const_mul (c j)).congr_deriv (by ring)
private lemma deriv_expSum_eq {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) :
    deriv (expSum c lam) x = ∑ j : Fin p, c j * (-lam j) * Complex.exp (-lam j * (x : ℂ)) :=
  (hasDerivAt_expSum c lam x).deriv
private lemma integrableOn_cexp_mul_pow_mul_expSum {p : ℕ} (c lam : Fin p → ℂ) {w : ℂ}
    (hw : ∀ j : Fin p, 0 < (w + lam j).re) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ n * expSum c lam x)
      (Set.Ioi 0) := by
  have hterm (j : Fin p) : IntegrableOn
      (fun x : ℝ ↦ c j * (Complex.exp (-(w + lam j) * (x : ℂ)) * (x : ℂ) ^ n)) (Set.Ioi 0) := by
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n (hw j)).mono' (by fun_prop)
      ?_).const_mul (c j)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, norm_pow, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx, neg_mul]; exact le_of_eq (mul_comm _ _)
  refine IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun j _ ↦ hterm j)
    (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [expSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Complex.exp (-(w + lam j) * (x : ℂ)) = Complex.exp (-w * (x : ℂ)) *
    Complex.exp (-lam j * (x : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]; ring
private lemma integrableOn_cexp_mul_pow_mul_deriv_expSum {p : ℕ} (c lam : Fin p → ℂ) {w : ℂ}
    (hw : ∀ j : Fin p, 0 < (w + lam j).re) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * (x : ℂ) ^ n * deriv (expSum c lam) x)
      (Set.Ioi 0) :=
  IntegrableOn.congr_fun (integrableOn_cexp_mul_pow_mul_expSum (fun j ↦ c j * (-lam j)) lam hw n)
    (fun _ _ ↦ by rw [deriv_expSum_eq, expSum_def]) measurableSet_Ioi

/-- Integration by parts for `expSumPhi` when $\mathrm{Re}(w +
\lambda_j) > 0$
for all $j$:
$w \Phi'(w) = -\int_0^\infty e^{-wx} (2x \phi(x) + x^2 \phi'(x))\,\mathrm{d}x$. -/
theorem mul_deriv_expSumPhi_eq_integral {p : ℕ} (c lam : Fin p → ℂ) {w : ℂ}
    (hw : ∀ j : Fin p, 0 < (w + lam j).re) :
    w * deriv (expSumPhi c lam) w = -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) *
      (2 * (x : ℂ) * expSum c lam x + (x : ℂ) ^ 2 * deriv (expSum c lam) x) := by
  rw [deriv_expSumPhi_eq_integral c lam hw]; refine laplace_sq_ibp_Ioi
    (fun x _ ↦ by have h := hasDerivAt_expSum c lam x; rwa [← h.deriv] at h)
    (continuous_expSum c lam) (integrableOn_cexp_mul_pow_mul_expSum c lam hw 1)
    (integrableOn_cexp_mul_pow_mul_expSum c lam hw 2)
    (integrableOn_cexp_mul_pow_mul_deriv_expSum c lam hw 2) ?_
  have hsum : Tendsto (fun x : ℝ ↦
      ∑ j : Fin p, c j * ((x : ℂ) ^ 2 * Complex.exp (-(w + lam j) * (x : ℂ)))) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin p)))]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    rw [← mul_zero (c j)]; refine Tendsto.const_mul (c j) ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (w + lam j).re (hw j)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_mul, norm_pow, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx, Real.rpow_two, mul_comm]
  refine hsum.congr fun x ↦ ?_
  simp only [expSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Complex.exp (-(w + lam j) * (x : ℂ)) = Complex.exp (-w * (x : ℂ)) *
    Complex.exp (-lam j * (x : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]; ring

/-! ### 2. Proposition 1: Binet–Ferreira–López representations via `auxF` -/
private lemma complex_log_two_pi_div_two :
    (Real.log (2 * Real.pi) / 2 : ℂ) = (1 / 2 : ℂ) * Complex.log (2 * Real.pi) := by
  rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; ring
private lemma cexp_sub_one_mul_exp_neg (z : ℂ) (x : ℝ) :
    Complex.exp (-(z - 1) * (x : ℂ)) * Complex.exp (-(x : ℂ)) = Complex.exp (-z * (x : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; ring
private lemma neg_deriv_auxF_sub_one_eq_binetRem {z : ℂ} (hz : 0 < z.re) :
    -deriv auxF (z - 1) =
      ∫ x in Set.Ioi (0 : ℝ), (Real.binetKernelRem 1 x : ℂ) * Complex.exp (-z * (x : ℂ)) := by
  rw [deriv_auxF (by simpa using hz), neg_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [kernelF_eq_exp_mul_binetKernelRem hx]; push_cast
  rw [show Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ 2 *
      (Complex.exp (-(x : ℂ)) * ((Real.binetKernelRem 1 x : ℂ) / (x : ℂ) ^ 2)) =
      (Complex.exp (-(z - 1) * (x : ℂ)) * Complex.exp (-(x : ℂ))) *
        ((Real.binetKernelRem 1 x : ℂ) * ((x : ℂ) ^ 2 / (x : ℂ) ^ 2)) by ring,
    cexp_sub_one_mul_exp_neg, div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne')),
    mul_one, mul_comm]
private lemma auxF_sub_one_eq_binetRem_div {z : ℂ} :
    auxF (z - 1) = ∫ x in Set.Ioi (0 : ℝ),
      ((Real.binetKernelRem 1 x / x : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ)) := by
  rw [auxF_def]; refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [kernelF_eq_exp_mul_binetKernelRem hx]; push_cast
  rw [show Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) *
      (Complex.exp (-(x : ℂ)) * ((Real.binetKernelRem 1 x : ℂ) / (x : ℂ) ^ 2)) =
      ((Real.binetKernelRem 1 x : ℂ) / (x : ℂ)) *
        (Complex.exp (-(z - 1) * (x : ℂ)) * Complex.exp (-(x : ℂ))) by field_simp [hxC],
    cexp_sub_one_mul_exp_neg]

/-- **Proposition 1 (``, ``)**: for $\mathrm{Re}(z) > 0$. -/
theorem logGamma_eq_auxF {z : ℂ} (hz : 0 < z.re) :
    TauCeti.logGamma z = (z - 1 / 2) * Complex.log z - z +
      (1 / 2 : ℂ) * Complex.log (2 * Real.pi) + 1 / (12 * z) - deriv auxF (z - 1) := by
  rw [logGamma_eq_binetRem_integral hz, complex_log_two_pi_div_two,
    ← neg_deriv_auxF_sub_one_eq_binetRem hz]; ring

/-- **Proposition 1 (``, ``)**: for $\mathrm{Re}(z) > 0$. -/
theorem logBarnesG_eq_auxF {z : ℂ} (hz : 0 < z.re) :
    Complex.logBarnesG z = (z ^ 2 / 2 - z + 5 / 12) * Complex.log z - (3 / 4 : ℂ) * z ^ 2 +
      (1 / 2 : ℂ) * Complex.log (2 * Real.pi) * (z - 1) + z + 1 / 12 -
      (Real.log Real.glaisherKinkelinConstant : ℂ) - 1 / (12 * z) +
      auxF (z - 1) - (z - 1) * deriv auxF (z - 1) := by
  rw [logBarnesG_eq_binet_integral hz, complex_log_two_pi_div_two,
    Real.glaisherKinkelinLog_eq_log_glaisherKinkelinConstant, ← auxF_sub_one_eq_binetRem_div,
    ← neg_deriv_auxF_sub_one_eq_binetRem hz]; ring

/-- Ferreira–López intermediate identity (`Barnes_G_function_revision2.tex`, line 190). -/
theorem logBarnesG_eq_logGamma_add_auxF {z : ℂ} (hz : 0 < z.re) :
    Complex.logBarnesG z = (z - 1) * TauCeti.logGamma z -
      (1 / 2 : ℂ) * (z ^ 2 - z + 1 / 6) * Complex.log z + z ^ 2 / 4 -
      (Real.log Real.glaisherKinkelinConstant : ℂ) + auxF (z - 1) := by
  rw [logBarnesG_eq_logGamma_add_integral hz,
    Real.glaisherKinkelinLog_eq_log_glaisherKinkelinConstant, ← auxF_sub_one_eq_binetRem_div]

/-! ### 3. Approximants, error bounds `eta1`/`eta2`/`epsilon1`/`epsilon2`, and Proposition 2 -/

/-- First approximation error kernel $\eta_1(x) = x^2 (f(x) - \phi(x))$. -/
noncomputable def eta1 {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ 2 * ((kernelF x : ℂ) - expSum c lam x)

/-- Definitional unfolding of `eta1`. -/
theorem eta1_def {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) :
    eta1 c lam x = (x : ℂ) ^ 2 * ((kernelF x : ℂ) - expSum c lam x) := rfl

/-- Second approximation error kernel $\eta_2(x) = 3x (f(x) - \phi(x)) + x^2 (f'(x) - \phi'(x))$.
-/
noncomputable def eta2 {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) : ℂ :=
  3 * (x : ℂ) * ((kernelF x : ℂ) - expSum c lam x) +
    (x : ℂ) ^ 2 * (((deriv kernelF x : ℝ) : ℂ) - deriv (expSum c lam) x)

/-- Definitional unfolding of `Papers.arxiv_2109_12061.eta2`. -/
theorem eta2_def {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) :
    eta2 c lam x = 3 * (x : ℂ) * ((kernelF x : ℂ) - expSum c lam x) +
      (x : ℂ) ^ 2 * (((deriv kernelF x : ℝ) : ℂ) - deriv (expSum c lam) x) := rfl

/-- First uniform error constant $\epsilon_1 = 2 \sup_{x > 0} |\eta_1(x)|$. -/
noncomputable def epsilon1 {p : ℕ} (c lam : Fin p → ℂ) : ℝ :=
  2 * sSup ((fun x : ℝ ↦ ‖eta1 c lam x‖) '' Set.Ioi 0)

/-- Definitional unfolding of `Papers.arxiv_2109_12061.epsilon1`. -/
theorem epsilon1_def {p : ℕ} (c lam : Fin p → ℂ) :
    epsilon1 c lam = 2 * sSup ((fun x : ℝ ↦ ‖eta1 c lam x‖) '' Set.Ioi 0) := rfl

/-- Second uniform error constant $\epsilon_2 = 2 \sup_{x > 0} |\eta_2(x)|$. -/
noncomputable def epsilon2 {p : ℕ} (c lam : Fin p → ℂ) : ℝ :=
  2 * sSup ((fun x : ℝ ↦ ‖eta2 c lam x‖) '' Set.Ioi 0)

/-- Definitional unfolding of `Papers.arxiv_2109_12061.epsilon2`. -/
theorem epsilon2_def {p : ℕ} (c lam : Fin p → ℂ) :
    epsilon2 c lam = 2 * sSup ((fun x : ℝ ↦ ‖eta2 c lam x‖) '' Set.Ioi 0) := rfl
private lemma pow_mul_exp_neg_mul_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-a * x) ≤ (k.factorial : ℝ) / a ^ k := by
  have h1 := Real.pow_div_factorial_le_exp (x := a * x) (mul_nonneg ha.le hx) k
  have h2 : (a * x) ^ k / (k.factorial : ℝ) * Real.exp (-a * x) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, show a * x + -a * x = 0 by ring, Real.exp_zero])
  rw [le_div_iff₀ (pow_pos ha k)]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (mul_one _)).trans_eq'
    (by rw [mul_pow]; field_simp [hfac])
private lemma norm_pow_mul_expSum_le {p : ℕ} (c lam : Fin p → ℂ)
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * ‖expSum c lam x‖ ≤ ∑ j : Fin p, ‖c j‖ * ((k.factorial : ℝ) / (lam j).re ^ k) := by
  rw [expSum_def]
  calc x ^ k * ‖∑ j : Fin p, c j * Complex.exp (-lam j * (x : ℂ))‖
      ≤ ∑ j : Fin p, ‖c j‖ * (x ^ k * Real.exp (-(lam j).re * x)) := by
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hx k)).trans_eq ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_cexp_neg_mul_ofReal]; ring
    _ ≤ ∑ j : Fin p, ‖c j‖ * ((k.factorial : ℝ) / (lam j).re ^ k) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (pow_mul_exp_neg_mul_le (hlam j) hx k) (norm_nonneg _)
private lemma pow_mul_abs_kernelF_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * |kernelF x| ≤ (1 / 720 : ℝ) * (k.factorial : ℝ) := by
  have h1 := pow_mul_exp_neg_mul_le one_pos hx k; rw [one_pow, div_one, neg_one_mul] at h1
  exact (mul_le_mul_of_nonneg_left (abs_kernelF_le hx) (pow_nonneg hx k)).trans
    ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq' (by ring))

/-- Boundedness from above of `{‖eta1 c lam x‖ | x > 0}` whenever `∀ j, 0 < (lam j).re`. -/
theorem bddAbove_norm_eta1 {p : ℕ} {c lam : Fin p → ℂ} (hlam : ∀ j : Fin p, 0 < (lam j).re) :
    BddAbove ((fun x : ℝ ↦ ‖eta1 c lam x‖) '' Set.Ioi 0) := by
  refine ⟨(1 / 720 : ℝ) * 2 + ∑ j : Fin p, ‖c j‖ * (2 / (lam j).re ^ 2), ?_⟩
  rintro _ ⟨x, hx : 0 < x, rfl⟩; dsimp only
  rw [eta1_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  exact ((mul_le_mul_of_nonneg_left (norm_sub_le (kernelF x : ℂ) (expSum c lam x))
    (sq_nonneg x)).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs, mul_add])).trans
    (add_le_add (by simpa [Nat.factorial] using pow_mul_abs_kernelF_le hx.le 2)
      (by simpa [Nat.factorial] using norm_pow_mul_expSum_le c lam hlam hx.le 2))

/-- Boundedness from above of `{‖eta2 c lam x‖ | x > 0}` whenever `∀ j, 0 < (lam j).re`. -/
theorem bddAbove_norm_eta2 {p : ℕ} {c lam : Fin p → ℂ} (hlam : ∀ j : Fin p, 0 < (lam j).re) :
    BddAbove ((fun x : ℝ ↦ ‖eta2 c lam x‖) '' Set.Ioi 0) := by
  let B₁ := 3 * ((1 / 720 : ℝ) + ∑ j : Fin p, ‖c j‖ * (1 / (lam j).re ^ 1))
  let B₂ := (1 / 720 : ℝ) * 2 + (1 / 15120 : ℝ) * 6 +
    ∑ j : Fin p, ‖c j * (-lam j)‖ * (2 / (lam j).re ^ 2)
  refine ⟨B₁ + B₂, ?_⟩; rintro _ ⟨x, hx : 0 < x, rfl⟩; dsimp only; rw [eta2_def]
  have h1 : ‖3 * (x : ℂ) * ((kernelF x : ℂ) - expSum c lam x)‖ ≤ B₁ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_left
      (norm_sub_le (kernelF x : ℂ) (expSum c lam x)) hx.le).trans_eq
      (by rw [Complex.norm_real, Real.norm_eq_abs, mul_add])).trans
      (add_le_add (by simpa [Nat.factorial] using pow_mul_abs_kernelF_le hx.le 1)
        (by simpa [Nat.factorial] using norm_pow_mul_expSum_le c lam hlam hx.le 1))) (by norm_num)
  have h2 : ‖(x : ℂ) ^ 2 * (((deriv kernelF x : ℝ) : ℂ) - deriv (expSum c lam) x)‖ ≤ B₂ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    have hk2 : x ^ 2 * Real.exp (-x) ≤ 2 := by
      simpa [Nat.factorial] using pow_mul_exp_neg_mul_le one_pos hx.le 2
    have hk3 : x ^ 3 * Real.exp (-x) ≤ 6 := by
      simpa [Nat.factorial] using pow_mul_exp_neg_mul_le one_pos hx.le 3
    have hkd : x ^ 2 * |deriv kernelF x| ≤ (1 / 720 : ℝ) * 2 + (1 / 15120 : ℝ) * 6 := by
      calc x ^ 2 * |deriv kernelF x| ≤ x ^ 2 * ((1 / 720 + x / 15120) * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (abs_deriv_kernelF_le hx.le) (sq_nonneg x)
        _ = (1 / 720 : ℝ) * (x ^ 2 * Real.exp (-x)) + (1 / 15120 : ℝ) * (x ^ 3 * Real.exp (-x)) :=
            by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hk2 (by norm_num))
            (mul_le_mul_of_nonneg_left hk3 (by norm_num))
    have hpd : x ^ 2 * ‖deriv (expSum c lam) x‖ ≤
        ∑ j : Fin p, ‖c j * (-lam j)‖ * (2 / (lam j).re ^ 2) := by
      rw [show deriv (expSum c lam) x = expSum (fun j ↦ c j * (-lam j)) lam x by
        rw [deriv_expSum_eq, expSum_def]]
      simpa [Nat.factorial] using norm_pow_mul_expSum_le (fun j ↦ c j * (-lam j)) lam hlam hx.le 2
    exact ((mul_le_mul_of_nonneg_left (norm_sub_le ((deriv kernelF x : ℝ) : ℂ)
      (deriv (expSum c lam) x)) (sq_nonneg x)).trans_eq
      (by rw [Complex.norm_real, Real.norm_eq_abs, mul_add])).trans (add_le_add hkd hpd)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Nonnegativity of `Papers.arxiv_2109_12061.epsilon1`. -/
theorem epsilon1_nonneg {p : ℕ} (c lam : Fin p → ℂ) : 0 ≤ epsilon1 c lam :=
  mul_nonneg (by norm_num) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)

/-- Nonnegativity of `Papers.arxiv_2109_12061.epsilon2`. -/
theorem epsilon2_nonneg {p : ℕ} (c lam : Fin p → ℂ) : 0 ≤ epsilon2 c lam :=
  mul_nonneg (by norm_num) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)

/-- Pointwise bound `‖eta1 c lam x‖ ≤ epsilon1 c lam / 2` on `0 < x`. -/
theorem norm_eta1_le_half_epsilon1 {p : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {x : ℝ} (hx : 0 < x) :
    ‖eta1 c lam x‖ ≤ epsilon1 c lam / 2 := by
  rw [epsilon1_def, mul_div_cancel_left₀ _ (by norm_num)]
  exact le_csSup (bddAbove_norm_eta1 hlam) ⟨x, hx, rfl⟩

/-- Pointwise bound `‖eta2 c lam x‖ ≤ epsilon2 c lam / 2` on `0 < x`. -/
theorem norm_eta2_le_half_epsilon2 {p : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {x : ℝ} (hx : 0 < x) :
    ‖eta2 c lam x‖ ≤ epsilon2 c lam / 2 := by
  rw [epsilon2_def, mul_div_cancel_left₀ _ (by norm_num)]
  exact le_csSup (bddAbove_norm_eta2 hlam) ⟨x, hx, rfl⟩

/-- Exponential-sum approximation $\log \widehat{\Gamma}(z)$ (``). -/
noncomputable def approxLogGamma {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) : ℂ :=
  (z - 1 / 2) * Complex.log z - z + (1 / 2 : ℂ) * Complex.log (2 * Real.pi) +
    1 / (12 * z) - deriv (expSumPhi c lam) (z - 1)

/-- Definitional unfolding of `Papers.arxiv_2109_12061.approxLogGamma`. -/
theorem approxLogGamma_def {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) :
    approxLogGamma c lam z = (z - 1 / 2) * Complex.log z - z +
      (1 / 2 : ℂ) * Complex.log (2 * Real.pi) + 1 / (12 * z) - deriv (expSumPhi c lam) (z - 1) :=
  rfl

/-- Exponential-sum approximation $\log \widehat{G}(z)$ (``). -/
noncomputable def approxLogBarnesG {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) : ℂ :=
  (z ^ 2 / 2 - z + 5 / 12) * Complex.log z - (3 / 4 : ℂ) * z ^ 2 +
    (1 / 2 : ℂ) * Complex.log (2 * Real.pi) * (z - 1) + z + 1 / 12 -
    (Real.log Real.glaisherKinkelinConstant : ℂ) - 1 / (12 * z) +
    expSumPhi c lam (z - 1) - (z - 1) * deriv (expSumPhi c lam) (z - 1)

/-- Definitional unfolding of `Papers.arxiv_2109_12061.approxLogBarnesG`. -/
theorem approxLogBarnesG_def {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) :
    approxLogBarnesG c lam z = (z ^ 2 / 2 - z + 5 / 12) * Complex.log z - (3 / 4 : ℂ) * z ^ 2 +
      (1 / 2 : ℂ) * Complex.log (2 * Real.pi) * (z - 1) + z + 1 / 12 -
      (Real.log Real.glaisherKinkelinConstant : ℂ) - 1 / (12 * z) +
      expSumPhi c lam (z - 1) - (z - 1) * deriv (expSumPhi c lam) (z - 1) := rfl
private lemma logGamma_sub_approxLogGamma_eq {p : ℕ} (c lam : Fin p → ℂ)
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {z : ℂ} (hz : 1 ≤ z.re) :
    TauCeti.logGamma z - approxLogGamma c lam z =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(z - 1) * (x : ℂ)) * eta1 c lam x := by
  have hw_gt : -1 < (z - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hw_lam : ∀ j : Fin p, 0 < ((z - 1) + lam j).re := fun j ↦ by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith [hlam j]
  rw [show TauCeti.logGamma z - approxLogGamma c lam z =
      deriv (expSumPhi c lam) (z - 1) - deriv auxF (z - 1) by
      rw [logGamma_eq_auxF (by linarith), approxLogGamma_def]; ring,
    deriv_auxF hw_gt, deriv_expSumPhi_eq_integral c lam hw_lam, sub_neg_eq_add, neg_add_eq_sub,
    ← integral_sub (integrableOn_cexp_mul_pow_mul_kernelF (z := z - 1) 2 hw_gt)
      (integrableOn_cexp_mul_pow_mul_expSum c lam hw_lam 2)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [eta1_def]; ring
private lemma logBarnesG_sub_approxLogBarnesG_aux {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : 0 < z.re) :
    Complex.logBarnesG z - approxLogBarnesG c lam z =
      (auxF (z - 1) - expSumPhi c lam (z - 1)) -
        (z - 1) * (deriv auxF (z - 1) - deriv (expSumPhi c lam) (z - 1)) := by
  rw [logBarnesG_eq_auxF hz, approxLogBarnesG_def]; ring
private lemma logBarnesG_sub_approxLogBarnesG_eq_raw {p : ℕ} (c lam : Fin p → ℂ)
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {z : ℂ} (hz : 1 ≤ z.re) :
    Complex.logBarnesG z - approxLogBarnesG c lam z =
      (∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) * ((kernelF x : ℂ) - expSum c lam x)) +
      (z - 1) * (∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ 2 * ((kernelF x : ℂ) - expSum c lam x)) := by
  have hw_gt : -1 < (z - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hw_lam : ∀ j : Fin p, 0 < ((z - 1) + lam j).re := fun j ↦ by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith [hlam j]
  rw [logBarnesG_sub_approxLogBarnesG_aux c lam (by linarith), auxF_def,
    ← expSumPhi_eq_integral c lam hw_lam, deriv_auxF hw_gt,
    deriv_expSumPhi_eq_integral c lam hw_lam]
  have ha2 := IntegrableOn.congr_fun (integrableOn_cexp_mul_pow_mul_expSum c lam hw_lam 1)
    (fun _ _ ↦ by rw [pow_one]) measurableSet_Ioi
  have hneg : ∀ a b : ℂ, -a - -b = -(a - b) := fun _ _ ↦ by ring
  rw [← integral_sub (integrableOn_auxF_integrand hw_gt) ha2, hneg, mul_neg, sub_neg_eq_add,
    ← integral_sub (integrableOn_cexp_mul_pow_mul_kernelF (z := z - 1) 2 hw_gt)
      (integrableOn_cexp_mul_pow_mul_expSum c lam hw_lam 2)]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  · congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
private lemma norm_laplace_eta_le {η : ℝ → ℂ} {ε : ℝ} {z : ℂ} (hz : 3 / 2 ≤ z.re)
    (hη : ∀ x : ℝ, 0 < x → ‖η x‖ ≤ ε / 2) :
    ‖∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(z - 1) * (x : ℂ)) * η x‖ ≤ ε := by
  have hw_re : 1 / 2 ≤ (z - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hdom : IntegrableOn (fun x : ℝ ↦ (ε / 2) * Real.exp (-(1 / 2 * x))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (b := 1 / 2) (by norm_num)).const_mul
        (ε / 2)) (fun _ _ ↦ by simp) measurableSet_Ioi
  have hle : ‖∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(z - 1) * (x : ℂ)) * η x‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), (ε / 2) * Real.exp (-(1 / 2 * x)) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, norm_cexp_neg_mul_ofReal]
    exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (hη x hx) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hint : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 * x)) = 2 := by
    simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (a := 1 / 2) (by norm_num)
  exact hle.trans_eq (by rw [integral_const_mul, hint]; ring)

/-- **Proposition 2 (``)**: for $\mathrm{Re}(z) \ge 3/2$ and
$\mathrm{Re}(\lambda_j) > 0$, $\|\log \Gamma(z) - \log \widehat{\Gamma}(z)\| \le \epsilon_1$. -/
theorem norm_logGamma_sub_approxLogGamma_le {p : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖TauCeti.logGamma z - approxLogGamma c lam z‖ ≤ epsilon1 c lam := by
  rw [logGamma_sub_approxLogGamma_eq c lam hlam (by linarith)]
  exact norm_laplace_eta_le hz fun _ hx ↦ norm_eta1_le_half_epsilon1 hlam hx

/-- **Proposition 2 (``)**: for $\mathrm{Re}(z) \ge 3/2$ and
$\mathrm{Re}(\lambda_j) > 0$, $\|\log G(z) - \log \widehat{G}(z)\| \le \epsilon_2$. -/
theorem norm_logBarnesG_sub_approxLogBarnesG_le {p : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {z : ℂ} (hz : 3 / 2 ≤ z.re) :
    ‖Complex.logBarnesG z - approxLogBarnesG c lam z‖ ≤ epsilon2 c lam := by
  have hw_gt : -1 < (z - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hw_lam : ∀ j : Fin p, 0 < ((z - 1) + lam j).re := fun j ↦ by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith [hlam j]
  have hdiff : Complex.logBarnesG z - approxLogBarnesG c lam z =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(z - 1) * (x : ℂ)) * eta2 c lam x := by
    rw [show Complex.logBarnesG z - approxLogBarnesG c lam z =
        (auxF (z - 1) - (z - 1) * deriv auxF (z - 1)) -
          (expSumPhi c lam (z - 1) - (z - 1) * deriv (expSumPhi c lam) (z - 1)) by
        rw [logBarnesG_sub_approxLogBarnesG_aux c lam (by linarith)]; ring,
      auxF_def, ← expSumPhi_eq_integral c lam hw_lam, mul_deriv_auxF_eq_integral hw_gt,
      mul_deriv_expSumPhi_eq_integral c lam hw_lam, sub_neg_eq_add, sub_neg_eq_add]
    have hi1 := integrableOn_auxF_integrand hw_gt
    have hi23 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-(z - 1) * (x : ℂ)) *
        (2 * (x : ℂ) * (kernelF x : ℂ) + (x : ℂ) ^ 2 * ((deriv kernelF x : ℝ) : ℂ)))
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun (((integrableOn_cexp_mul_pow_mul_kernelF (z := z - 1) 1
        hw_gt).const_mul (2 : ℂ)).add (integrableOn_cexp_mul_pow_mul_deriv_kernelF (w := z - 1) 2
        hw_gt)) (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hi4 := IntegrableOn.congr_fun (integrableOn_cexp_mul_pow_mul_expSum c lam hw_lam 1)
      (fun _ _ ↦ by rw [pow_one]) measurableSet_Ioi
    have hi56 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-(z - 1) * (x : ℂ)) *
        (2 * (x : ℂ) * expSum c lam x + (x : ℂ) ^ 2 * deriv (expSum c lam) x)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (((integrableOn_cexp_mul_pow_mul_expSum c lam hw_lam 1).const_mul
        (2 : ℂ)).add (integrableOn_cexp_mul_pow_mul_deriv_expSum c lam hw_lam 2))
        (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hiK : IntegrableOn (fun x : ℝ ↦ Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) *
        (kernelF x : ℂ) + Complex.exp (-(z - 1) * (x : ℂ)) *
          (2 * (x : ℂ) * (kernelF x : ℂ) + (x : ℂ) ^ 2 * ((deriv kernelF x : ℝ) : ℂ)))
        (Set.Ioi 0) := hi1.add hi23
    have hiP : IntegrableOn (fun x : ℝ ↦ Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) *
        expSum c lam x + Complex.exp (-(z - 1) * (x : ℂ)) *
          (2 * (x : ℂ) * expSum c lam x + (x : ℂ) ^ 2 * deriv (expSum c lam) x)) (Set.Ioi 0) :=
      hi4.add hi56
    rw [← integral_add hi1 hi23, ← integral_add hi4 hi56, ← integral_sub hiK hiP]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [eta2_def]; ring
  rw [hdiff]; exact norm_laplace_eta_le hz fun _ hx ↦ norm_eta2_le_half_epsilon2 hlam hx

/-! ### 4. Global slit-plane algorithm and Section 4 / Appendix B instantiations -/

/-- Global approximation of `TauCeti.logGamma` on `Complex.slitPlane`. -/
noncomputable def globalApproxLogGamma {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) : ℂ :=
  extendLogGamma (approxLogGamma c lam) z

/-- Definitional unfolding of `Papers.arxiv_2109_12061.globalApproxLogGamma`. -/
theorem globalApproxLogGamma_def {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) :
    globalApproxLogGamma c lam z = extendLogGamma (approxLogGamma c lam) z := rfl

/-- Global approximation of `Complex.logBarnesG` on `Complex.slitPlane`. -/
noncomputable def globalApproxLogBarnesG {p : ℕ} (c lam : Fin p → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  extendLogBarnesG (approxLogGamma c lam) (approxLogBarnesG c lam) N z

/-- Definitional unfolding of `Papers.arxiv_2109_12061.globalApproxLogBarnesG`. -/
theorem globalApproxLogBarnesG_def {p : ℕ} (c lam : Fin p → ℂ) (N : ℕ) (z : ℂ) :
    globalApproxLogBarnesG c lam N z =
      extendLogBarnesG (approxLogGamma c lam) (approxLogBarnesG c lam) N z := rfl

/-- Global `logGamma` error bound on `Complex.slitPlane`. -/
theorem norm_logGamma_sub_globalApproxLogGamma_le {p : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖TauCeti.logGamma z - globalApproxLogGamma c lam z‖ ≤ epsilon1 c lam :=
  error_extendLogGamma_le (fun _ hw ↦ norm_logGamma_sub_approxLogGamma_le hlam hw) hz

/-- Global `logBarnesG` error bound on `Complex.slitPlane`. -/
theorem norm_logBarnesG_sub_globalApproxLogBarnesG_le {p : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re) (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖Complex.logBarnesG z - globalApproxLogBarnesG c lam N z‖ ≤
      epsilon2 c lam + max (epsilon1 c lam) ((Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ)))) :=
  error_extendLogBarnesG_le (fun _ hw ↦ norm_logGamma_sub_approxLogGamma_le hlam hw)
    (fun _ hw ↦ norm_logBarnesG_sub_approxLogBarnesG_le hlam hw) N hz

/-- Global `logGamma` error bound on `Complex.slitPlane` for Appendix B `(cP15, lamP15)`. -/
theorem norm_logGamma_sub_globalApprox_p15_le {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖TauCeti.logGamma z - globalApproxLogGamma cP15 lamP15 z‖ ≤ epsilon1 cP15 lamP15 :=
  norm_logGamma_sub_globalApproxLogGamma_le re_lamP15_pos hz

/-- Global `logBarnesG` error bound on `Complex.slitPlane` for Appendix B `(cP15, lamP15)`. -/
theorem norm_logBarnesG_sub_globalApprox_p15_le (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖Complex.logBarnesG z - globalApproxLogBarnesG cP15 lamP15 N z‖ ≤ epsilon2 cP15 lamP15 +
      max (epsilon1 cP15 lamP15) ((Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ)))) :=
  norm_logBarnesG_sub_globalApproxLogBarnesG_le re_lamP15_pos N hz

/-- Global `logGamma` error bound on `Complex.slitPlane` for Section 4 `(cTest3, lamTest3)`. -/
theorem norm_logGamma_sub_globalApprox_test3_le {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖TauCeti.logGamma z - globalApproxLogGamma cTest3 lamTest3 z‖ ≤ epsilon1 cTest3 lamTest3 :=
  norm_logGamma_sub_globalApproxLogGamma_le re_lamTest3_pos hz

/-- Global `logBarnesG` error bound on `Complex.slitPlane` for Section 4 `(cTest3, lamTest3)`. -/
theorem norm_logBarnesG_sub_globalApprox_test3_le (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖Complex.logBarnesG z - globalApproxLogBarnesG cTest3 lamTest3 N z‖ ≤ epsilon2 cTest3 lamTest3 +
      max (epsilon1 cTest3 lamTest3) ((Real.pi ^ 2 / 630) * (6 : ℝ) ^ (-(2 * (N : ℤ)))) :=
  norm_logBarnesG_sub_globalApproxLogBarnesG_le re_lamTest3_pos N hz


end Papers.arxiv_2109_12061
