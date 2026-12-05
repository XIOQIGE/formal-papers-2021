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
public import Papers.arxiv_2109_12061.LogApproximation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Remark 1 Asymptotic Error Rates and Table 1 Counterexample

This module formalizes Section 3 Remark 1 of Alexey Kuznetsov, *Computing the Barnes
$G$-function and the gamma function in the entire complex plane* (`arXiv:2109.12061v2`,
`Barnes_G_function_revision2.tex`, lines 481–495), proving the
$O((z - 1)^{N_1 - 1})$ rate for $\log G(z) - \log \widehat{G}(z)$ as $z \to 1^+$, the sharp
repaired $O((z - 1)^{N_1 - 2})$ rate for $\log \Gamma(z) - \log \widehat{\Gamma}(z)$, the
explicit Table 1 ($p = 1, N_1 = 2, N_2 = 0$) counterexample refuting $O((z - 1)^{N_1 - 1})$ for
$\log \Gamma$, and the $O(z^{-N_2 - 2})$ large-$|z|$ decay rates as $z \to \infty$.

## Main declarations

* `isBigO_logGamma_sub_approxLogGamma_nhdsGT_one`,
  `isBigO_logBarnesG_sub_approxLogBarnesG_nhdsGT_one`: small-$(z - 1)$ asymptotic error bounds as $z
  \to 1^+$ (repaired exponent $N_1 - 2$ for $\log \Gamma$ and $N_1 - 1$ for $\log G$).
* `cTable120`, `lamTable120`, `twoPointPade_table120_sol`, `moments_table120_eq`,
  `not_isBigO_logGamma_sub_approxLogGamma_nhdsGT_one_table1`: exact Table 1 ($p = 1, N_1 = 2, N_2 =
  0$) solution and counterexample.
* `isBigO_logGamma_sub_approxLogGamma_infty`, `isBigO_logBarnesG_sub_approxLogBarnesG_infty`,
  `isBigO_logGamma_sub_approxLogGamma_atTop`, `isBigO_logBarnesG_sub_approxLogBarnesG_atTop`:
  large-$|z|$ asymptotic error bounds $O(z^{-N_2 - 2})$ on $\mathrm{Re}(z) \ge 3/2$ and as $z \to
  +\infty$.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped ContDiff Nat Real

namespace Papers.arxiv_2109_12061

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

/-! ### 5. Remark 1 asymptotics (`z → 1⁺`, `z → ∞`) and Table 1 counterexample -/
private lemma abs_exp_neg_sub_taylor_le (M : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - ∑ k ∈ Finset.range M, (-u) ^ k / (k.factorial : ℝ)| ≤
      u ^ M / (M.factorial : ℝ) := by
  let R : ℕ → ℝ → ℝ := fun m t ↦
    Real.exp (-t) - ∑ k ∈ Finset.range m, (-t) ^ k / (k.factorial : ℝ)
  change |R M u| ≤ u ^ M / (M.factorial : ℝ); induction M generalizing u with
  | zero =>
    simpa [R, abs_of_pos (Real.exp_pos (-u))] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  | succ M ih =>
    have hderiv (t : ℝ) : HasDerivAt (R (M + 1)) (-R M t) t := by
      have hterm (j : ℕ) : HasDerivAt (fun s : ℝ ↦ (-s) ^ (j + 1) / ((j + 1).factorial : ℝ))
          (-((-t) ^ j / (j.factorial : ℝ))) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ (-s) ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * (-t) ^ j * (-1)) t :=
          by simpa only [Function.comp_def, Nat.add_sub_cancel] using
            (hasDerivAt_pow (j + 1) (-t)).comp t (hasDerivAt_neg t)
        refine (hp.div_const ((j + 1).factorial : ℝ)).congr_deriv ?_
        have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac]
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ k ∈ Finset.range (M + 1), (-s) ^ k / (k.factorial : ℝ))
          (∑ j ∈ Finset.range M, -((-t) ^ j / (j.factorial : ℝ))) t :=
        ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range M) ↦ hterm j).const_add
          1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
            dsimp only; rw [Finset.sum_range_succ']; simp [add_comm])
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      refine (hexp.sub hsum).congr_deriv ?_; dsimp only [R]; rw [Finset.sum_neg_distrib]; ring
    have hcont : Continuous (fun t : ℝ ↦ -R M t) := ((Real.continuous_exp.comp continuous_neg).sub
      (continuous_finsetSum _ fun _ _ ↦ (continuous_neg.pow _).div_const _)).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 u)
    rw [show R (M + 1) 0 = 0 by
      dsimp only [R]; rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']; simp, sub_zero] at hftc
    have hbound : |R (M + 1) u| ≤ ∫ t in (0 : ℝ)..u, t ^ M / (M.factorial : ℝ) := by
      rw [← Real.norm_eq_abs, ← hftc]
      exact (intervalIntegral.norm_integral_le_integral_norm hu).trans
        (intervalIntegral.integral_mono_on hu (hcont.norm.intervalIntegrable 0 u)
          (((continuous_pow M).div_const _).intervalIntegrable 0 u) fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_neg]; exact ih ht.1)
    exact hbound.trans_eq (by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero M), sub_zero,
        div_div, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring)
private lemma integrableOn_pow_mul_diff {p : ℕ} (c lam : Fin p → ℂ)
    (hlam : ∀ j : Fin p, 0 < (lam j).re) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ n * ((kernelF x : ℂ) - expSum c lam x)) (Set.Ioi 0) := by
  have hk : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ n * (kernelF x : ℂ)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_pow_mul_kernelF n).ofReal
      (fun _ _ ↦ by simp) measurableSet_Ioi
  exact IntegrableOn.congr_fun (hk.sub (integrableOn_pow_mul_expSum c lam hlam n))
    (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
private lemma integral_pow_mul_diff_eq_zero {p : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {n : ℕ}
    (hm : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * expSum c lam x = (kernelMoment n : ℂ)) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * ((kernelF t : ℂ) - expSum c lam t) = 0 := by
  have hk1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * (kernelF t : ℂ)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_pow_mul_kernelF n).ofReal (fun _ _ ↦ by simp)
      measurableSet_Ioi
  rw [show ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * ((kernelF t : ℂ) - expSum c lam t) =
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * (kernelF t : ℂ)) -
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * expSum c lam t by
      rw [← integral_sub hk1 (integrableOn_pow_mul_expSum c lam hlam n)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    show ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * (kernelF t : ℂ) = (kernelMoment n : ℂ) by
      rw [kernelMoment_def, ← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp, hm, sub_self]
private lemma norm_laplace_pow_mul_diff_le {p : ℕ} (c lam : Fin p → ℂ)
    (hlam : ∀ j : Fin p, 0 < (lam j).re) {d M : ℕ}
    (hmom : ∀ k : ℕ, k < M →
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (k + d) * ((kernelF x : ℂ) - expSum c lam x) = 0) :
    ∃ C : ℝ, ∀ w : ℝ, 0 < w →
      ‖∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(w : ℂ) * (x : ℂ)) * (x : ℂ) ^ d *
        ((kernelF x : ℂ) - expSum c lam x)‖ ≤ C * w ^ M := by
  let g : ℝ → ℂ := fun x ↦ (kernelF x : ℂ) - expSum c lam x
  refine ⟨(M.factorial : ℝ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (M + d) * g x‖, fun w hw ↦ ?_⟩
  have hw_lam : ∀ j : Fin p, 0 < ((w : ℂ) + lam j).re := fun j ↦ by
    rw [Complex.add_re, Complex.ofReal_re]; linarith [hlam j]
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Complex.exp (-(w : ℂ) * (x : ℂ)) * (x : ℂ) ^ d * g x)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_cexp_mul_pow_mul_kernelF (z := (w : ℂ)) d (by simp; linarith)).sub
        (integrableOn_cexp_mul_pow_mul_expSum c lam hw_lam d))
      (fun _ _ ↦ by dsimp only [Pi.sub_apply, g]; ring) measurableSet_Ioi
  have hint_poly (k : ℕ) : IntegrableOn
      (fun x : ℝ ↦ ((-(w : ℂ)) ^ k / (k.factorial : ℂ)) * ((x : ℂ) ^ (k + d) * g x)) (Set.Ioi 0) :=
    (integrableOn_pow_mul_diff c lam hlam (k + d)).const_mul _
  have hzero_sum : ∫ x in Set.Ioi (0 : ℝ), (∑ k ∈ Finset.range M,
      ((-(w : ℂ)) ^ k / (k.factorial : ℂ)) * ((x : ℂ) ^ (k + d) * g x)) = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ hint_poly k]; exact Finset.sum_eq_zero fun k hk ↦ by
      rw [integral_const_mul, hmom k (Finset.mem_range.mp hk), mul_zero]
  have hsub_eq : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(w : ℂ) * (x : ℂ)) * (x : ℂ) ^ d * g x =
      ∫ x in Set.Ioi (0 : ℝ), (((Real.exp (-(w * x)) -
        ∑ k ∈ Finset.range M, (-(w * x)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
          ((x : ℂ) ^ d * g x)) := by
    rw [← sub_zero (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(w : ℂ) * (x : ℂ)) * (x : ℂ) ^ d * g x),
      ← hzero_sum, ← integral_sub hint_exp (integrable_finsetSum _ fun k _ ↦ hint_poly k)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show Complex.exp (-(w : ℂ) * (x : ℂ)) = (Real.exp (-(w * x)) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
      Complex.ofReal_sub, Complex.ofReal_sum, sub_mul, Finset.sum_mul]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; rw [show -((w : ℂ) * (x : ℂ)) = (-(w : ℂ)) * (x : ℂ) by ring, mul_pow, pow_add]; ring
  rw [hsub_eq]
  refine (norm_integral_le_of_norm_le ((integrableOn_pow_mul_diff c lam hlam (M + d)).norm.const_mul
    (w ^ M / (M.factorial : ℝ))) ?_).trans_eq (by rw [integral_const_mul]; ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_exp_neg_sub_taylor_le M (mul_nonneg hw.le hx.le))
    (norm_nonneg _)).trans_eq (by rw [mul_pow, pow_add, mul_assoc, norm_mul ((x : ℂ) ^ M),
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; ring)

/-- **Remark 1 (`logGamma` as $z \to 1^+$, repaired)**: when $\mathrm{Re}(\lambda_j) > 0$ and
$\phi$ matches the first $N_1 \ge 2$ moments $\mu_n$ ($n < N_1$),
$\log \Gamma(x) - \log \widehat{\Gamma}(x) = O((x - 1)^{N_1 - 2})$ as $x \to 1^+$. -/
theorem isBigO_logGamma_sub_approxLogGamma_nhdsGT_one {p N₁ : ℕ} (hN₁ : 2 ≤ N₁)
    {c lam : Fin p → ℂ} (hlam : ∀ j : Fin p, 0 < (lam j).re)
    (hmom : ∀ n : ℕ, n < N₁ →
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * expSum c lam x = (kernelMoment n : ℂ)) :
    (fun x : ℝ ↦ TauCeti.logGamma x - approxLogGamma c lam x) =O[𝓝[>] (1 : ℝ)]
      fun x : ℝ ↦ (x - 1) ^ (N₁ - 2) := by
  obtain ⟨C, hC⟩ := norm_laplace_pow_mul_diff_le c lam hlam (d := 2) (M := N₁ - 2)
    fun k hk ↦ integral_pow_mul_diff_eq_zero hlam (hmom (k + 2) (by omega))
  refine IsBigO.of_bound C ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hw : 0 < x - 1 := sub_pos.mpr hx
  rw [logGamma_sub_approxLogGamma_eq c lam hlam (by simpa using hx.le),
    show ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((x : ℂ) - 1) * (t : ℂ)) * eta1 c lam t =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((x - 1 : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ 2 *
        ((kernelF t : ℂ) - expSum c lam t) from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [eta1_def, show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl]; ring,
    Real.norm_of_nonneg (pow_nonneg hw.le _)]
  exact hC (x - 1) hw

/-- **Remark 1 (`logBarnesG` as $z \to 1^+$)**: when $\mathrm{Re}(\lambda_j) > 0$ and $\phi$
matches the first $N_1 \ge 1$ moments $\mu_n$ ($n < N_1$),
$\log G(x) - \log \widehat{G}(x) = O((x - 1)^{N_1 - 1})$ as $x \to 1^+$. -/
theorem isBigO_logBarnesG_sub_approxLogBarnesG_nhdsGT_one {p N₁ : ℕ} (hN₁ : 1 ≤ N₁)
    {c lam : Fin p → ℂ} (hlam : ∀ j : Fin p, 0 < (lam j).re)
    (hmom : ∀ n : ℕ, n < N₁ →
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * expSum c lam x = (kernelMoment n : ℂ)) :
    (fun x : ℝ ↦ Complex.logBarnesG x - approxLogBarnesG c lam x) =O[𝓝[>] (1 : ℝ)]
      fun x : ℝ ↦ (x - 1) ^ (N₁ - 1) := by
  obtain ⟨C₁, hC₁⟩ := norm_laplace_pow_mul_diff_le c lam hlam (d := 1) (M := N₁ - 1)
    fun k hk ↦ integral_pow_mul_diff_eq_zero hlam (hmom (k + 1) (by omega))
  obtain ⟨C₂, hC₂⟩ := norm_laplace_pow_mul_diff_le c lam hlam (d := 2) (M := N₁ - 2)
    fun k hk ↦ integral_pow_mul_diff_eq_zero hlam (hmom (k + 2) (by omega))
  refine IsBigO.of_bound (max C₁ 0 + max C₂ 0) ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_lt_two] with x (hx : 1 < x) hx2
  have hw : 0 < x - 1 := sub_pos.mpr hx; have hw1 : x - 1 < 1 := by linarith [hx2.2]
  rw [logBarnesG_sub_approxLogBarnesG_eq_raw c lam hlam (by simpa using hx.le),
    Real.norm_of_nonneg (pow_nonneg hw.le _)]
  have h1 : ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((x : ℂ) - 1) * (t : ℂ)) * (t : ℂ) *
      ((kernelF t : ℂ) - expSum c lam t)‖ ≤ max C₁ 0 * (x - 1) ^ (N₁ - 1) := by
    rw [show ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((x : ℂ) - 1) * (t : ℂ)) * (t : ℂ) *
        ((kernelF t : ℂ) - expSum c lam t) = ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((x - 1 : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ 1 * ((kernelF t : ℂ) -
          expSum c lam t) from setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [pow_one, show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl]]
    exact (hC₁ (x - 1) hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hw.le _))
  have h2 : ‖((x : ℂ) - 1) * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((x : ℂ) - 1) * (t : ℂ)) *
      (t : ℂ) ^ 2 * ((kernelF t : ℂ) - expSum c lam t)‖ ≤ max C₂ 0 * (x - 1) ^ (N₁ - 1) := by
    rw [norm_mul, show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hw.le]
    refine (mul_le_mul_of_nonneg_left (hC₂ (x - 1) hw) hw.le).trans ?_
    rcases eq_or_lt_of_le hN₁ with rfl | h2_le
    · simp only [show (1 : ℕ) - 2 = 0 by decide, pow_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hw.le).trans
        ((mul_le_mul_of_nonneg_right hw1.le (le_max_right _ _)).trans_eq (one_mul _))
    · have hmul : (x - 1) * (x - 1) ^ (N₁ - 2) = (x - 1) ^ (N₁ - 1) := by
        rw [← pow_succ', show N₁ - 2 + 1 = N₁ - 1 by omega]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hw.le _)).trans_eq'
        (by rw [← hmul]; ring)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! #### Counterexample for Remark 1 (`logGamma` as $z \to 1^+$) on Table 1 (`p = 1, N₁ = 2`) -/
private lemma kernelMoment_neg (n : ℕ) : kernelMoment n < 0 := by
  rw [kernelMoment_def, ← neg_pos, ← integral_neg, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun x : ℝ ↦ -(x ^ n * kernelF x)) ∩ Set.Ioi 0 = Set.Ioi 0 :=
      inter_eq_right.mpr fun x (hx : 0 < x) ↦
        (neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos hx n) (kernelF_neg_of_pos hx))).ne'
    rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact (neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos hx n) (kernelF_neg_of_pos hx))).le
  · exact (integrableOn_pow_mul_kernelF n).neg
private lemma riemannZeta_three_re_lt : (riemannZeta 3).re < 1.2035 := by
  have hsumR : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 3 :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))).congr
      fun _ ↦ by push_cast; rfl
  have hz_re : (riemannZeta 3).re = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
    have heq : (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℂ)) =
        ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (3 : ℂ).re), heq,
      Complex.ofReal_re]
  rw [hz_re, ← hsumR.sum_add_tsum_nat_add 7]
  have hhead : ∑ k ∈ Finset.range 7, (1 : ℝ) / ((k : ℝ) + 1) ^ 3 < 1.19321 := by
    norm_num [Finset.sum_range_succ]
  have htail_le : ∑' m : ℕ, (1 : ℝ) / (((m + 7 : ℕ) : ℝ) + 1) ^ 3 ≤ 1 / (2 * (7 : ℝ) ^ 2) := by
    have hterm (m : ℕ) : (1 : ℝ) / (((m + 7 : ℕ) : ℝ) + 1) ^ 3 ≤
        (1 / 2 : ℝ) * (1 / ((m : ℝ) + 7) ^ 2 - 1 / (((m + 1 : ℕ) : ℝ) + 7) ^ 2) := by
      set x : ℝ := (m : ℝ) + 8; have hx : 8 ≤ x := by dsimp only [x]; linarith
      rw [show ((m + 7 : ℕ) : ℝ) + 1 = x by dsimp only [x]; push_cast; ring,
        show (m : ℝ) + 7 = x - 1 by dsimp only [x]; ring,
        show ((m + 1 : ℕ) : ℝ) + 7 = x by dsimp only [x]; push_cast; ring,
        div_sub_div _ _ (pow_ne_zero 2 (by linarith)) (pow_ne_zero 2 (by linarith))]
      have hdiff : (1 / 2 : ℝ) * ((1 * x ^ 2 - (x - 1) ^ 2 * 1) / ((x - 1) ^ 2 * x ^ 2)) -
          1 / x ^ 3 = (3 * x - 2) / (2 * (x - 1) ^ 2 * x ^ 3) := by
        field_simp [(by linarith : x - 1 ≠ 0), (by linarith : x ≠ 0)]; ring
      linarith [div_nonneg (by linarith : 0 ≤ 3 * x - 2)
        (by positivity : 0 ≤ 2 * (x - 1) ^ 2 * x ^ 3)]
    exact le_of_tendsto ((summable_nat_add_iff 7).mpr hsumR).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ ((Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq (by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun m : ℕ ↦ 1 / ((m : ℝ) + 7) ^ 2) N])).trans
        ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)).trans_eq
          (by ring)))
  linarith [(by norm_num : (1 : ℝ) / (2 * (7 : ℝ) ^ 2) < 0.01021)]
private lemma log_two_pi_lt : Real.log (2 * Real.pi) < 1.837878 :=
  (Real.log_lt_iff_lt_exp (by positivity)).mpr <| ((by linarith [Real.pi_lt_d6] : 2 * Real.pi <
    2 * 3.141593).trans (by norm_num [Finset.sum_range_succ, Nat.factorial_succ] :
      (2 * 3.141593 : ℝ) < ∑ k ∈ Finset.range 12, (1.837878 : ℝ) ^ k / (k.factorial : ℝ))).trans_le
    (Real.sum_le_exp_of_nonneg (by norm_num) 12)
private lemma neg_kernelMoment_one_gt : 0.001244 < -kernelMoment 1 := by
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb6 : bernoulli 6 = 1 / 42 := by
    have h7 := sum_bernoulli 7; rw [ite_eq_right (by decide)] at h7
    norm_num [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
      bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide), hb4,
      bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide),
      (by decide : Nat.choose 7 2 = 21), (by decide : Nat.choose 7 4 = 35)] at h7; linarith
  have hG2 := logBarnesG_eq_logGamma_add_auxF (z := 2) (by norm_num)
  rw [Complex.logBarnesG_two, TauCeti.logGamma_two, mul_zero, zero_sub] at hG2
  have hG2_re : (0 : ℝ) = 1 - 13 / 12 * Real.log 2 - Real.log Real.glaisherKinkelinConstant +
      (auxF 1).re := by
    have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
    rw [show -((1 / 2 : ℂ) * ((2 : ℂ) ^ 2 - 2 + 1 / 6) * Complex.log 2) + (2 : ℂ) ^ 2 / 4 -
        (Real.log Real.glaisherKinkelinConstant : ℂ) + auxF (2 - 1) =
        ((1 - 13 / 12 * Real.log 2 - Real.log Real.glaisherKinkelinConstant : ℝ) : ℂ) + auxF 1 by
        rw [show (2 : ℂ) - 1 = 1 by norm_num, hlog2]; push_cast; ring] at hG2
    simpa only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] using congrArg Complex.re hG2
  have h1 := integrableOn_auxF_integrand (z := 1) (by norm_num)
  have hre_pt (x : ℝ) : (Complex.exp (-1 * (x : ℂ)) * (x : ℂ) * (kernelF x : ℂ)).re =
      Real.exp (-x) * x * kernelF x := by
    rw [show Complex.exp (-1 * (x : ℂ)) = (Real.exp (-x) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring]; norm_cast
  have hi1 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (b := 2) (by norm_num)).const_mul
    (-1 / 720 : ℝ)
  have hi3 := (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 3 (b := 2) (by norm_num)).const_mul
    (1 / 30240 : ℝ)
  have hI_le : (auxF 1).re ≤ -(3 / 8960 : ℝ) := by
    rw [show (auxF 1).re = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x * kernelF x by
        rw [auxF_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h1]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hre_pt x,
      show -(3 / 8960 : ℝ) = ∫ x in Set.Ioi (0 : ℝ), ((-1 / 720 : ℝ) *
        (x ^ 1 * Real.exp (-(2 * x))) + (1 / 30240 : ℝ) * (x ^ 3 * Real.exp (-(2 * x)))) by
        rw [integral_add hi1 hi3, integral_const_mul, integral_const_mul,
          TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by norm_num),
          TauCeti.integral_pow_mul_exp_neg_mul_Ioi 3 (by norm_num)]
        norm_num [Nat.factorial_succ]]
    refine setIntegral_mono_on (IntegrableOn.congr_fun (Complex.reCLM.integrable_comp h1)
      (fun x _ ↦ hre_pt x) measurableSet_Ioi) (hi1.add hi3) measurableSet_Ioi
      fun x (hx : 0 < x) ↦ ?_
    have hlt2 := Real.neg_one_pow_mul_binetKernelRem_lt 2 hx
    rw [Real.binetKernelRem_succ 1 x, hb4] at hlt2; norm_num [hb6, Nat.factorial_succ] at hlt2
    have hrem : Real.binetKernelRem 1 x / x ^ 2 ≤ -1 / 720 + x ^ 2 / 30240 := by
      rw [div_le_iff₀ (sq_pos_of_pos hx)]; linarith
    have hexp : Real.exp (-x) * Real.exp (-x) = Real.exp (-(2 * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [kernelF_eq_exp_mul_binetKernelRem hx]
    exact ((mul_le_mul_of_nonneg_left hrem (by positivity : 0 ≤ Real.exp (-(2 * x)) * x)).trans_eq
      (by ring)).trans_eq' (by rw [← hexp]; ring)
  rw [kernelMoment_one_eq]; linarith [hG2_re, hI_le, Real.log_two_gt_d9]
private lemma two_mul_kernelMoment_one_sq_ne :
    2 * kernelMoment 1 ^ 2 ≠ kernelMoment 0 * kernelMoment 2 := by
  have hm2_pos : 0 < -kernelMoment 2 := neg_pos.mpr (kernelMoment_neg 2)
  have hm0_ub : -kernelMoment 0 < 0.001354 := by
    rw [kernelMoment_zero_eq, neg_div]
    have hden : 8 * (3.141592 : ℝ) ^ 2 < 8 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_d6]
    have hdiv : (riemannZeta 3).re / (8 * Real.pi ^ 2) < 1.2035 / (8 * 3.141592 ^ 2) :=
      (div_lt_div_of_pos_right riemannZeta_three_re_lt (by positivity)).trans
        (div_lt_div_of_pos_left (by norm_num) (by positivity) hden)
    linarith [(by norm_num : (1.2035 : ℝ) / (8 * 3.141592 ^ 2) - 1 / 72 < 0.001354)]
  have hm2_ub : -kernelMoment 2 < 0.0022724 := by rw [kernelMoment_two_eq]; linarith [log_two_pi_lt]
  have h1 := mul_lt_mul hm0_ub hm2_ub.le hm2_pos (by norm_num)
  have h2 : 2 * (0.001244 : ℝ) ^ 2 < 2 * (-kernelMoment 1) ^ 2 := by
    nlinarith [neg_kernelMoment_one_gt]
  exact (show kernelMoment 0 * kernelMoment 2 < 2 * kernelMoment 1 ^ 2 by nlinarith).ne'

/-- Weight vector $c = [\mu_0^2 / \mu_1]$ for Table 1 ($p = 1, N_1 = 2, N_2 = 0$). -/
noncomputable def cTable120 : Fin 1 → ℂ := ![((kernelMoment 0 ^ 2 / kernelMoment 1 : ℝ) : ℂ)]

/-- Definitional unfolding of `Papers.arxiv_2109_12061.cTable120`. -/
theorem cTable120_def : cTable120 = ![((kernelMoment 0 ^ 2 / kernelMoment 1 : ℝ) : ℂ)] := rfl

/-- Exponent vector $\lambda = [\mu_0 / \mu_1]$ for Table 1 ($p = 1, N_1 = 2, N_2 = 0$). -/
noncomputable def lamTable120 : Fin 1 → ℂ := ![((kernelMoment 0 / kernelMoment 1 : ℝ) : ℂ)]

/-- Definitional unfolding of `Papers.arxiv_2109_12061.lamTable120`. -/
theorem lamTable120_def : lamTable120 = ![((kernelMoment 0 / kernelMoment 1 : ℝ) : ℂ)] := rfl

/-- Positivity $\mathrm{Re}(\lambda_0) > 0$ for Table 1 ($p = 1, N_1 = 2, N_2 = 0$). -/
theorem re_lamTable120_pos (j : Fin 1) : 0 < (lamTable120 j).re := by
  rw [Subsingleton.elim j 0, lamTable120_def]; simp only [Matrix.cons_val_zero, Complex.ofReal_re]
  exact div_pos_of_neg_of_neg (kernelMoment_neg 0) (kernelMoment_neg 1)

/-- The Table 1 vectors `(cTable120, lamTable120)` solve `twoPointPadeMatrix 1 2 0`. -/
theorem twoPointPade_table120_sol :
    let α : ℕ → ℂ := fun n ↦ ((iteratedDeriv n kernelF 0 : ℝ) : ℂ)
    let β : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n / (n.factorial : ℂ) * (kernelMoment n : ℂ)
    (twoPointPadeMatrix 1 2 0 rfl α β).mulVec (twoPointPadeVec cTable120 lamTable120) =
      twoPointPadeRhs 1 2 0 rfl α β := by
  intro α β; rw [twoPointPadeMatrix_mulVec_eq_iff]
  refine ⟨fun k hk ↦ ?_, fun l hl ↦ absurd hl (Nat.not_lt_zero l)⟩
  have hm1 : (kernelMoment 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kernelMoment_neg 1).ne
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp [cTable120_def, lamTable120_def, β]; field_simp [hm1]
  · simp [lamTable120_def, β]; field_simp [hm1]; ring

/-- Moment-matching property ($n < 2$) of `cTable120` and `lamTable120`. -/
theorem moments_table120_eq (n : ℕ) (hn : n < 2) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * expSum cTable120 lamTable120 x =
      (kernelMoment n : ℂ) := by
  have hQ : padeDenom lamTable120 = ∏ j : Fin 1, (Polynomial.X + Polynomial.C (lamTable120 j)) := by
    simp [padeDenom_def, lamTable120_def]
  have hc : ∀ j : Fin 1, cTable120 j = (padeNum cTable120).eval (-lamTable120 j) /
      (Polynomial.derivative (padeDenom lamTable120)).eval (-lamTable120 j) := fun j ↦ by
    rw [Subsingleton.elim j 0, hQ]; simp [eval_padeNum]
  exact (expSum_moments_and_derivs_of_twoPointPade rfl hQ (fun _ _ _ ↦ Subsingleton.elim _ _)
    re_lamTable120_pos hc (fun _ ↦ rfl) twoPointPade_table120_sol).1 n hn

/-- **Counterexample refuting the $O((z - 1)^{N_1 - 1})$ claim for $\log \Gamma$ in Remark 1**:
for Table 1 ($p = 1, N_1 = 2, N_2 = 0$), $\log \Gamma(x) - \log \widehat{\Gamma}(x)$ tends to
$\mu_2 - 2 \mu_1^2 / \mu_0 \ne 0$ as $x \to 1^+$. -/
theorem not_isBigO_logGamma_sub_approxLogGamma_nhdsGT_one_table1 :
    ¬ ((fun x : ℝ ↦ TauCeti.logGamma x - approxLogGamma cTable120 lamTable120 x) =O[𝓝[>] (1 : ℝ)]
        fun x : ℝ ↦ (x - 1) ^ (2 - 1)) := by
  intro hO; let g : ℝ → ℂ := fun t ↦ (kernelF t : ℂ) - expSum cTable120 lamTable120 t
  let L : ℂ := ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ 2 * g t
  have hlimL : Tendsto (fun x : ℝ ↦ TauCeti.logGamma x - approxLogGamma cTable120 lamTable120 x)
      (𝓝[>] (1 : ℝ)) (𝓝 L) := by
    let F : ℝ → ℝ → ℂ := fun x t ↦
      Complex.exp (-((x - 1 : ℝ) : ℂ) * (t : ℂ)) * ((t : ℂ) ^ 2 * g t)
    have hF_meas : ∀ᶠ x in 𝓝[>] (1 : ℝ),
        AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)) :=
      Eventually.of_forall fun _ ↦ ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul ((Complex.continuous_ofReal.pow
        2).mul ((Complex.continuous_ofReal.comp continuous_kernelF).sub
          (continuous_expSum cTable120 lamTable120)))).aestronglyMeasurable
    have hbound : ∀ᶠ x in 𝓝[>] (1 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        ‖F x t‖ ≤ ‖(t : ℂ) ^ 2 * g t‖ := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [F]; rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.ofReal_re]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        Tendsto (fun x : ℝ ↦ F x t) (𝓝[>] (1 : ℝ)) (𝓝 ((t : ℂ) ^ 2 * g t)) :=
      Eventually.of_forall fun t ↦ by
        have hc : ContinuousAt (fun x : ℝ ↦ F x t) 1 := by fun_prop
        simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine (tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ ‖(t : ℂ) ^ 2 * g t‖)
      hF_meas hbound (integrableOn_pow_mul_diff cTable120 lamTable120 re_lamTable120_pos 2).norm
      hpt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    rw [logGamma_sub_approxLogGamma_eq cTable120 lamTable120 re_lamTable120_pos
      (by simpa using hx.le)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp only [F, g]; rw [eta1_def, Complex.ofReal_sub, Complex.ofReal_one]
  have ht0 : Tendsto (fun x : ℝ ↦ (x - 1) ^ (2 - 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (x - 1) ^ (2 - 1)) 1 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hL0 : L = 0 := tendsto_nhds_unique hlimL (hO.trans_tendsto ht0)
  have hk2 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ 2 * (kernelF t : ℂ)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_pow_mul_kernelF 2).ofReal (fun _ _ ↦ by simp)
      measurableSet_Ioi
  have hL_val : L = ((kernelMoment 2 - 2 * kernelMoment 1 ^ 2 / kernelMoment 0 : ℝ) : ℂ) := by
    rw [show L = (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ 2 * (kernelF t : ℂ)) -
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ 2 * expSum cTable120 lamTable120 t by
        dsimp only [L, g]
        rw [← integral_sub hk2 (integrableOn_pow_mul_expSum cTable120 lamTable120
          re_lamTable120_pos 2)]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      show ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ 2 * (kernelF t : ℂ) = (kernelMoment 2 : ℂ) by
        rw [kernelMoment_def, ← integral_complex_ofReal]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp,
      integral_pow_mul_expSum cTable120 lamTable120 re_lamTable120_pos 2]
    simp only [Nat.factorial_two, Nat.cast_ofNat, Fin.sum_univ_one, cTable120_def, lamTable120_def,
      Matrix.cons_val_zero, show -((2 : ℤ) + 1) = -((3 : ℕ) : ℤ) by omega, zpow_neg]
    have hm0 : (kernelMoment 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kernelMoment_neg 0).ne
    have hm1 : (kernelMoment 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kernelMoment_neg 1).ne
    push_cast; field_simp [hm0, hm1]
  rw [hL_val, Complex.ofReal_eq_zero] at hL0
  have hm0 : kernelMoment 0 ≠ 0 := (kernelMoment_neg 0).ne
  exact two_mul_kernelMoment_one_sq_ne (by field_simp [hm0] at hL0; linarith)

/-! #### Remark 1 as $z \to \infty$ in $\mathrm{Re}(z) \ge 3/2$ and along $\mathbb{R}_{\to+\infty}$
-/
private noncomputable def kernelFC (u : ℂ) : ℂ :=
  Complex.exp (-u) / u ^ 3 * (1 / (Complex.exp u - 1) - 1 / u + 1 / 2 - u / 12)
private lemma differentiableOn_kernelFC : DifferentiableOn ℂ kernelFC {u : ℂ | 1 / 4 < u.re} := by
  intro u (hu : 1 / 4 < u.re); have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu; norm_num at hu
  have hexp_ne : Complex.exp u - 1 ≠ 0 := fun h ↦ by
    have hn : ‖Complex.exp u‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at hn; linarith
  exact (((Complex.differentiableAt_exp.comp u differentiableAt_id.neg).div
    (differentiableAt_id.pow 3) (pow_ne_zero 3 hu0)).mul
    ((((differentiableAt_const 1).div (Complex.differentiableAt_exp.sub (differentiableAt_const 1))
      hexp_ne).sub ((differentiableAt_const 1).div differentiableAt_id hu0)).add
      (differentiableAt_const (1 / 2 : ℂ)) |>.sub
      (differentiableAt_id.div_const 12))).differentiableWithinAt
private lemma contDiffAt_iteratedDeriv {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜} (m : ℕ)
    (hf : ContDiffAt 𝕜 ∞ f x) : ContDiffAt 𝕜 ∞ (iteratedDeriv m f) x := by
  induction m generalizing f with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ']; exact ih (hf.derivWithin (by simp))
private lemma eventually_contDiffAt_kernelF {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ kernelF y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact analyticAt_kernelF_zero.eventually_analyticAt.mono fun _ h ↦ h.contDiffAt
  · exact Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx_pos) fun _ hy ↦ contDiffAt_kernelF hy.le
private lemma iteratedDeriv_ofReal_of_eventually_contDiffAt {f : ℝ → ℝ} (m : ℕ) {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    iteratedDeriv m (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv m f x : ℝ) : ℂ) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℝ ↦ (f t : ℂ)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ ((iteratedDeriv m f t : ℝ) : ℂ) :=
      (eventually_eventually_nhds.mpr hf).mono fun _ hy ↦ ih hy
    have hdiff := (contDiffAt_iteratedDeriv m hf.self_of_nhds).differentiableAt (by simp)
    rw [hev.deriv_eq]; change deriv (Complex.ofRealCLM ∘ iteratedDeriv m f) x = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv]; simp
private lemma iteratedDeriv_kernelF_eq_kernelFC (m : ℕ) {x : ℝ} (hx : 1 / 4 < x) :
    ((iteratedDeriv m kernelF x : ℝ) : ℂ) = iteratedDeriv m kernelFC (x : ℂ) := by
  rw [← iteratedDeriv_ofReal_of_eventually_contDiffAt m
    (eventually_contDiffAt_kernelF (by linarith))]
  induction m generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, kernelFC, kernelF_eq_exp_sub_one (by linarith)]; push_cast; rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℝ ↦ (kernelF t : ℂ)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ iteratedDeriv m kernelFC (t : ℂ) :=
      Filter.Eventually.mono ((isOpen_Ioi (a := (1 / 4 : ℝ))).mem_nhds hx) fun _ hy ↦ ih hy
    have hcd_FC : ContDiffAt ℂ ∞ kernelFC (x : ℂ) := (differentiableOn_kernelFC.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re) (x : ℂ) (by simpa using hx)).contDiffAt
    rw [hev.deriv_eq, (((contDiffAt_iteratedDeriv m hcd_FC).differentiableAt
      (by simp)).hasDerivAt.comp_ofReal).deriv]
private lemma norm_kernelFC_le_on_closedBall {x : ℝ} (hx : 1 ≤ x) {u : ℂ}
    (hu : u ∈ Metric.closedBall (x : ℂ) (1 / 2)) :
    ‖kernelFC u‖ ≤ 56 * Real.exp (1 / 2) * Real.exp (-x / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hu; have hre : x - u.re ≤ 1 / 2 := by
    have h1 := Complex.re_le_norm ((x : ℂ) - u); rw [Complex.sub_re, Complex.ofReal_re] at h1
    rw [← norm_neg, neg_sub] at hu; linarith
  have hu_re : 1 / 2 ≤ u.re := by linarith
  have hu_lb : 1 / 2 ≤ ‖u‖ := hu_re.trans (Complex.re_le_norm u); have hu_ub : ‖u‖ ≤ 2 * x := by
    have h1 := norm_add_le (x : ℂ) (u - (x : ℂ))
    rw [add_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1; linarith
  have hexp_lb : 1 / 2 ≤ ‖Complex.exp u - 1‖ := by
    have htri : ‖Complex.exp u‖ - 1 ≤ ‖Complex.exp u - 1‖ := by
      simpa only [norm_one] using norm_sub_norm_le (Complex.exp u) 1
    have hge : 3 / 2 ≤ ‖Complex.exp u‖ := by
      rw [Complex.norm_exp]
      exact (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2)).trans
        (Real.exp_le_exp.mpr hu_re)
    linarith
  have h_u3 : ‖u ^ 3‖⁻¹ ≤ 8 := by
    rw [norm_pow]; have hp : (1 / 8 : ℝ) ≤ ‖u‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hu_lb 3; linarith
    exact ((inv_le_inv₀ (by positivity) (by norm_num)).mpr hp).trans (by norm_num)
  have h_exp_neg : ‖Complex.exp (-u)‖ ≤ Real.exp (1 / 2) * Real.exp (-x) := by
    rw [Complex.norm_exp, Complex.neg_re, show Real.exp (1 / 2) * Real.exp (-x) =
      Real.exp (-(x - 1 / 2)) by rw [← Real.exp_add]; ring_nf]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_bracket : ‖1 / (Complex.exp u - 1) - 1 / u + 1 / 2 - u / 12‖ ≤ 5 + x := by
    have h1 : ‖1 / (Complex.exp u - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one, one_div]
      exact ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hexp_lb).trans (by norm_num)
    have h2 : ‖1 / u‖ ≤ 2 := by
      rw [norm_div, norm_one, one_div]
      exact ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hu_lb).trans (by norm_num)
    have h3 : ‖u / 12‖ ≤ x := by rw [norm_div, show ‖(12 : ℂ)‖ = 12 by norm_num]; linarith
    have h4 := (norm_sub_le (1 / (Complex.exp u - 1) - 1 / u + 1 / 2) (u / 12)).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h4; linarith
  have hx_mul : x * Real.exp (-x) ≤ 2 * Real.exp (-x / 2) := by
    have h1 : x * Real.exp (-(1 / 2) * x) ≤ 2 := by
      simpa [Nat.factorial] using
        pow_mul_exp_neg_mul_le (a := 1 / 2) (x := x) (by norm_num) (by linarith) 1
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq'
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hx_exp : Real.exp (-x) ≤ Real.exp (-x / 2) := Real.exp_le_exp.mpr (by linarith)
  rw [kernelFC, norm_mul, norm_div, div_eq_mul_inv]
  have h_pre : ‖Complex.exp (-u)‖ * ‖u ^ 3‖⁻¹ ≤ 8 * Real.exp (1 / 2) * Real.exp (-x) :=
    (mul_le_mul h_exp_neg h_u3 (by positivity) (by positivity)).trans_eq (by ring)
  calc (‖Complex.exp (-u)‖ * ‖u ^ 3‖⁻¹) * ‖1 / (Complex.exp u - 1) - 1 / u + 1 / 2 - u / 12‖
      ≤ 8 * Real.exp (1 / 2) * (5 * Real.exp (-x) + x * Real.exp (-x)) :=
        (mul_le_mul h_pre h_bracket (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ 8 * Real.exp (1 / 2) * (5 * Real.exp (-x / 2) + 2 * Real.exp (-x / 2)) := by gcongr
    _ = 56 * Real.exp (1 / 2) * Real.exp (-x / 2) := by ring
private lemma exists_bound_iteratedDeriv_kernelF (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → |iteratedDeriv m kernelF x| ≤ C * Real.exp (-x / 2) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) ↦
      (contDiffAt_iteratedDeriv m (contDiffAt_kernelF hx.1)).continuousAt.continuousWithinAt)
  let C : ℝ := max ((m.factorial : ℝ) * 2 ^ m * (56 * Real.exp (1 / 2)))
    (max (max B 0 * Real.exp (1 / 2)) 1)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩; rcases le_or_gt x 1 with hx1 | hx1
  · have hx_exp : 1 ≤ Real.exp (1 / 2) * Real.exp (-x / 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    exact ((by simpa [Real.norm_eq_abs] using hB x ⟨hx, hx1⟩ : _ ≤ B).trans (le_max_left _ _)).trans
      (((le_mul_of_one_le_right (le_max_right _ _) hx_exp).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
          (Real.exp_pos _).le))
  · have hsub : Metric.closedBall (x : ℂ) (1 / 2) ⊆ {u : ℂ | 1 / 4 < u.re} := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, ← neg_sub, norm_neg] at hu
      have hre := Complex.re_le_norm ((x : ℂ) - u)
      rw [Complex.sub_re, Complex.ofReal_re] at hre; change 1 / 4 < u.re; linarith
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
      (by norm_num : (0 : ℝ) < 1 / 2)
      ((differentiableOn_kernelFC.mono (Metric.closure_ball_subset_closedBall.trans
        hsub)).diffContOnCl)
      fun u hu ↦ norm_kernelFC_le_on_closedBall hx1.le (Metric.sphere_subset_closedBall hu)
    rw [show |iteratedDeriv m kernelF x| = ‖iteratedDeriv m kernelFC (x : ℂ)‖ by
      rw [← iteratedDeriv_kernelF_eq_kernelFC m (by linarith), Complex.norm_real, Real.norm_eq_abs]]
    exact (hcauchy.trans_eq (by rw [one_div, inv_pow, div_inv_eq_mul]; ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
private lemma contDiffAt_expSum {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) :
    ContDiffAt ℝ ∞ (expSum c lam) x := by
  rw [funext (expSum_def c lam)]; exact ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul
    ((((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).contDiffAt).comp x
      ((contDiffAt_const (c := -lam j)).mul
        (Complex.ofRealCLM.contDiff.contDiffAt : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ)) x)))
private lemma iteratedDeriv_expSum {p : ℕ} (m : ℕ) (c lam : Fin p → ℂ) (x : ℝ) :
    iteratedDeriv m (expSum c lam) x =
      ∑ j : Fin p, c j * (-lam j) ^ m * Complex.exp (-lam j * (x : ℂ)) := by
  induction m generalizing c with
  | zero => simp [expSum_def]
  | succ m ih =>
    rw [iteratedDeriv_succ', funext (deriv_expSum_eq c lam),
      show (fun t : ℝ ↦ ∑ j : Fin p, c j * (-lam j) * Complex.exp (-lam j * (t : ℂ))) =
          expSum (fun j ↦ c j * (-lam j)) lam by ext t; simp [expSum_def], ih]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
private lemma contDiffAt_ofReal_kernelF {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ (kernelF t : ℂ)) x :=
  (Complex.ofRealCLM.contDiff.contDiffAt : ContDiffAt ℝ ∞ (fun r : ℝ ↦ (r : ℂ)) (kernelF x)).comp
    x (contDiffAt_kernelF hx)
private lemma exists_bound_iteratedDeriv_diff {p : ℕ} (c lam : Fin p → ℂ)
    (hlam : ∀ j : Fin p, 0 < (lam j).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv m (fun t : ℝ ↦ (kernelF t : ℂ) - expSum c lam t) x‖ ≤
        C * Real.exp (-δ * x) := by
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ j : Fin p, δ ≤ (lam j).re := by
    by_cases hp : 0 < p
    · let S := Finset.univ.inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun j : Fin p ↦ (lam j).re)
      exact ⟨min (1 / 2) S, lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hlam j),
        min_le_left _ _, fun j ↦ (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))⟩
    · exact ⟨1 / 2, by norm_num, le_rfl, fun j ↦ absurd j.isLt (by omega)⟩
  obtain ⟨δ, hδ_pos, hδ_half, hδ_lam⟩ := hδ_ex; refine ⟨δ, hδ_pos, fun m ↦ ?_⟩
  obtain ⟨Ck, hCk_pos, hCk⟩ := exists_bound_iteratedDeriv_kernelF m
  let Ce : ℝ := ∑ j : Fin p, ‖c j‖ * ‖lam j‖ ^ m
  refine ⟨Ck + Ce + 1, by positivity, fun x hx ↦ ?_⟩
  have hk_bd : ‖iteratedDeriv m (fun t : ℝ ↦ (kernelF t : ℂ)) x‖ ≤ Ck * Real.exp (-δ * x) := by
    rw [iteratedDeriv_ofReal_of_eventually_contDiffAt m (eventually_contDiffAt_kernelF hx),
      Complex.norm_real, Real.norm_eq_abs]
    exact (hCk x hx).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      hCk_pos.le)
  have he_bd : ‖iteratedDeriv m (expSum c lam) x‖ ≤ Ce * Real.exp (-δ * x) := by
    rw [iteratedDeriv_expSum]
    exact ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_cexp_neg_mul_ofReal])).trans
      ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hδ_lam j])) (by positivity)).trans_eq
        (Finset.sum_mul _ _ _).symm)
  rw [show (fun t : ℝ ↦ (kernelF t : ℂ) - expSum c lam t) =
      (fun t : ℝ ↦ (kernelF t : ℂ)) - expSum c lam from rfl,
    iteratedDeriv_sub ((contDiffAt_ofReal_kernelF hx).of_le (by simp))
      ((contDiffAt_expSum c lam x).of_le (by simp))]
  exact ((norm_sub_le _ _).trans (add_le_add hk_bd he_bd)).trans
    (by nlinarith [Real.exp_pos (-δ * x)])
private lemma contDiffAt_ofReal_pow (d : ℕ) (x : ℝ) : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ d) x :=
  (Complex.ofRealCLM.contDiff.contDiffAt : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ)) x).pow d
private lemma iteratedDeriv_ofReal_pow (d i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun t : ℝ ↦ (t : ℂ) ^ d) x = (d.descFactorial i : ℂ) * (x : ℂ) ^ (d - i) := by
  have hcomp : (fun t : ℝ ↦ (t : ℂ) ^ d) = fun t : ℝ ↦ (((t ^ d : ℝ) : ℂ)) := by ext t; simp
  have hcd : ∀ y : ℝ, ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ d) y := fun y ↦ contDiffAt_id.pow d
  rw [hcomp, iteratedDeriv_ofReal_of_eventually_contDiffAt i (Eventually.of_forall hcd),
    iteratedDeriv_pow]; push_cast; rfl
private lemma exists_bound_iteratedDeriv_pow_mul {h : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hh_cd : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ ∞ h x)
    (hh_bd : ∀ k : ℕ, ∃ C > 0, ∀ x : ℝ, 0 ≤ x → ‖iteratedDeriv k h x‖ ≤ C * Real.exp (-δ * x))
    (d m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv m (fun t : ℝ ↦ (t : ℂ) ^ d * h t) x‖ ≤ C * Real.exp (-(δ / 2) * x) := by
  choose Ck hCk_pos hCk using hh_bd
  let A : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (d.descFactorial i : ℝ) *
    Ck (m - i) * (((d - i).factorial : ℝ) / (δ / 2) ^ (d - i))
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ by have := hCk_pos (m - i); positivity
  refine ⟨A + 1, by linarith, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_fun_mul ((contDiffAt_ofReal_pow d x).of_le (by simp))
    ((hh_cd x hx).of_le (by simp))]
  calc ‖∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) *
        iteratedDeriv i (fun t : ℝ ↦ (t : ℂ) ^ d) x * iteratedDeriv (m - i) h x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (d.descFactorial i : ℝ) *
          (x ^ (d - i) * ‖iteratedDeriv (m - i) h x‖) :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          rw [iteratedDeriv_ofReal_pow, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
            Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
          ring)
    _ ≤ A * Real.exp (-(δ / 2) * x) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 := pow_mul_exp_neg_mul_le (half_pos hδ) hx (d - i)
        have hexp : Real.exp (-δ * x) = Real.exp (-(δ / 2) * x) * Real.exp (-(δ / 2) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : x ^ (d - i) * ‖iteratedDeriv (m - i) h x‖ ≤ Ck (m - i) *
            (((d - i).factorial : ℝ) / (δ / 2) ^ (d - i)) * Real.exp (-(δ / 2) * x) :=
          ((mul_le_mul_of_nonneg_left (hCk (m - i) x hx) (pow_nonneg hx _)).trans_eq
            (by rw [hexp]; ring)).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (hCk_pos (m - i)).le) (Real.exp_pos _).le)
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    _ ≤ (A + 1) * Real.exp (-(δ / 2) * x) := by nlinarith [Real.exp_pos (-(δ / 2) * x)]
private lemma norm_laplace_le_of_iteratedDeriv_zero {ψ : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hψ_cd : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ ∞ ψ x)
    (hψ_bd : ∀ k : ℕ, ∃ C > 0, ∀ x : ℝ, 0 ≤ x → ‖iteratedDeriv k ψ x‖ ≤ C * Real.exp (-δ * x))
    {M : ℕ} (hψ_zero : ∀ k : ℕ, k < M → iteratedDeriv k ψ 0 = 0) :
    ∃ K : ℝ, ∀ w : ℂ, 1 / 2 ≤ w.re →
      ‖∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * ψ x‖ ≤
        K * ‖w ^ (-((M + 1 : ℕ) : ℤ))‖ := by
  choose Ck hCk_pos hCk using hψ_bd
  have hpt (w : ℂ) (hw : 1 / 2 ≤ w.re) (k : ℕ) {x : ℝ} (hx : 0 < x) :
      ‖Complex.exp (-w * (x : ℂ)) * iteratedDeriv k ψ x‖ ≤
        Ck k * (x ^ 0 * Real.exp (-(δ * x))) := by
    rw [norm_mul, norm_cexp_neg_mul_ofReal, pow_zero, one_mul, ← neg_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))).trans
      (hCk k x hx.le)
  have hint_iter (w : ℂ) (hw : 1 / 2 ≤ w.re) (k : ℕ) :
      IntegrableOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * iteratedDeriv k ψ x) (Set.Ioi 0) := by
    have hc : ContinuousOn (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * iteratedDeriv k ψ x)
        (Set.Ioi 0) := fun x (hx : 0 < x) ↦ ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousAt.mul
      (contDiffAt_iteratedDeriv k (hψ_cd x hx.le)).continuousAt).continuousWithinAt
    exact ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (b := δ) hδ).const_mul (Ck k)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hpt w hw k hx)
  have hibp_step (w : ℂ) (hw : 1 / 2 ≤ w.re) (k : ℕ) :
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * iteratedDeriv k ψ x = w⁻¹ *
        (iteratedDeriv k ψ 0 + ∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (-w * (x : ℂ)) * iteratedDeriv (k + 1) ψ x) := by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw; norm_num at hw
    have hinf : Tendsto (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * iteratedDeriv k ψ x)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ht : Tendsto (fun x : ℝ ↦ Ck k * Real.exp (-(δ * x))) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def, id_eq] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul
            (Ck k)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simpa [← neg_mul] using hpt w hw k hx
    have hibp := laplace_ibp_Ioi (fun x hx ↦ by rw [iteratedDeriv_succ]; exact
        ((contDiffAt_iteratedDeriv k (hψ_cd x hx.le)).differentiableAt (by simp)).hasDerivAt)
      (hint_iter w hw k) (hint_iter w hw (k + 1)) ((contDiffAt_iteratedDeriv k
      (hψ_cd 0 le_rfl)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hinf
    rw [← hibp, inv_mul_cancel_left₀ hw0]
  refine ⟨‖iteratedDeriv M ψ 0‖ + Ck (M + 1) / δ, fun w hw ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw; norm_num at hw
  have hiter_eq : ∀ k ≤ M, ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * ψ x =
      w ^ (-(k : ℤ)) *
        ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * iteratedDeriv k ψ x := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk), hibp_step w hw k, hψ_zero k hk, zero_add,
        ← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hw0]; congr 2; omega
  have hfull : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * ψ x =
      w ^ (-((M + 1 : ℕ) : ℤ)) * (iteratedDeriv M ψ 0 +
        ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * iteratedDeriv (M + 1) ψ x) := by
    rw [hiter_eq M le_rfl, hibp_step w hw M, ← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hw0]
    congr 2; omega
  have hint_bd : ‖∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * iteratedDeriv (M + 1) ψ x‖ ≤
      Ck (M + 1) / δ := by
    have hle : ‖∫ x in Set.Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * iteratedDeriv (M + 1) ψ x‖ ≤
        ∫ x in Set.Ioi (0 : ℝ), Ck (M + 1) * (x ^ 0 * Real.exp (-(δ * x))) := by
      refine norm_integral_le_of_norm_le
        ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (b := δ) hδ).const_mul (Ck (M + 1))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hpt w hw (M + 1) hx
    refine hle.trans_eq ?_; rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hδ]
    simp [Nat.factorial_zero, pow_one, div_eq_mul_inv]
  rw [hfull, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add le_rfl hint_bd))
    (norm_nonneg _)
private lemma isBigO_laplace_pow_mul_diff_infty {p N₂ : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re)
    (hder : ∀ l : ℕ, l < N₂ →
      iteratedDeriv l (expSum c lam) 0 = ((iteratedDeriv l kernelF 0 : ℝ) : ℂ)) (d : ℕ) :
    (fun z : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ d * ((kernelF x : ℂ) - expSum c lam x)) =O[
        Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}]
      fun z : ℂ ↦ z ^ (-((N₂ + d + 1 : ℕ) : ℤ)) := by
  let g : ℝ → ℂ := fun t ↦ (kernelF t : ℂ) - expSum c lam t
  have hg_cd : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ ∞ g x := fun x hx ↦
    (contDiffAt_ofReal_kernelF hx).sub (contDiffAt_expSum c lam x)
  have hg_zero : ∀ l : ℕ, l < N₂ → iteratedDeriv l g 0 = 0 := fun l hl ↦ by
    rw [show g = (fun t : ℝ ↦ (kernelF t : ℂ)) - expSum c lam from rfl,
      iteratedDeriv_sub ((contDiffAt_ofReal_kernelF le_rfl).of_le (by simp))
        ((contDiffAt_expSum c lam 0).of_le (by simp)),
      iteratedDeriv_ofReal_of_eventually_contDiffAt l (eventually_contDiffAt_kernelF le_rfl),
      hder l hl, sub_self]
  obtain ⟨δ, hδ, hg_bd⟩ := exists_bound_iteratedDeriv_diff c lam hlam
  have hψ_zero : ∀ k : ℕ, k < N₂ + d →
      iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ d * g t) 0 = 0 := fun k hk ↦ by
    rw [iteratedDeriv_fun_mul ((contDiffAt_ofReal_pow d 0).of_le (by simp))
      ((hg_cd 0 le_rfl).of_le (by simp))]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); by_cases hid : i = d
    · subst hid; rw [hg_zero (k - i) (by omega), mul_zero]
    · rw [iteratedDeriv_ofReal_pow, Complex.ofReal_zero,
        show (d.descFactorial i : ℂ) * (0 : ℂ) ^ (d - i) = 0 by
          rcases lt_or_gt_of_ne hid with hlt | hgt
          · rw [zero_pow (by omega), mul_zero]
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul],
        mul_zero, zero_mul]
  obtain ⟨K, hK⟩ := norm_laplace_le_of_iteratedDeriv_zero (half_pos hδ)
    (fun x hx ↦ (contDiffAt_ofReal_pow d x).mul (hg_cd x hx))
    (fun k ↦ exists_bound_iteratedDeriv_pow_mul hδ hg_cd hg_bd d k) hψ_zero
  have hO_sub : (fun z : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ d * g x) =O[
        Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}]
      fun z : ℂ ↦ (z - 1) ^ (-((N₂ + d + 1 : ℕ) : ℤ)) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : 3 / 2 ≤ z.re)
    rw [show ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ d * g x =
        ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(z - 1) * (x : ℂ)) * ((x : ℂ) ^ d * g x) from
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring]
    exact hK (z - 1) (by rw [Complex.sub_re, Complex.one_re]; linarith)
  have hO_z : (fun z : ℂ ↦ (z - 1) ^ (-((N₂ + d + 1 : ℕ) : ℤ))) =O[
        Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}]
      fun z : ℂ ↦ z ^ (-((N₂ + d + 1 : ℕ) : ℤ)) := by
    refine IsBigO.of_bound ((2 : ℝ) ^ (N₂ + d + 1)) ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.tendsto_comap.eventually_ge_atTop (2 : ℝ))] with
      z (hz : 2 ≤ ‖z‖)
    have hz1_lb : ‖z‖ / 2 ≤ ‖z - 1‖ := by
      have htri : ‖z‖ - 1 ≤ ‖z - 1‖ := by simpa only [norm_one] using norm_sub_norm_le z 1
      linarith
    have hinv : ‖z - 1‖⁻¹ ≤ 2 * ‖z‖⁻¹ := by
      simpa [div_eq_mul_inv, inv_inv] using
        ((inv_le_inv₀ (by linarith : 0 < ‖z - 1‖) (by positivity)).mpr hz1_lb).trans_eq (by ring)
    rw [norm_zpow, norm_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact (pow_le_pow_left₀ (by positivity) hinv _).trans_eq (mul_pow 2 _ _)
  exact hO_sub.trans hO_z

/-- **Remark 1 (`logGamma` as $\|z\| \to \infty$ in $\mathrm{Re}(z) \ge 3/2$)**: when
$\mathrm{Re}(\lambda_j) > 0$ and $\phi$ matches the first $N_2$ Taylor derivatives at $0$
($l < N_2$), $\log \Gamma(z) - \log \widehat{\Gamma}(z) = O(z^{-N_2 - 2})$. -/
theorem isBigO_logGamma_sub_approxLogGamma_infty {p N₂ : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re)
    (hder : ∀ l : ℕ, l < N₂ →
      iteratedDeriv l (expSum c lam) 0 = ((iteratedDeriv l kernelF 0 : ℝ) : ℂ)) :
    (fun z : ℂ ↦ TauCeti.logGamma z - approxLogGamma c lam z) =O[
        Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}]
      fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ)) := by
  have hstep : (fun z : ℂ ↦ z ^ (-((N₂ + 2 + 1 : ℕ) : ℤ))) =O[
      Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}]
      fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.tendsto_comap.eventually_ge_atTop (1 : ℝ))] with
      z (hz : 1 ≤ ‖z‖)
    rw [one_mul, norm_zpow, norm_zpow, zpow_neg, zpow_neg, zpow_natCast,
      show (N₂ : ℤ) + 2 = ((N₂ + 2 : ℕ) : ℤ) by omega, zpow_natCast, ← inv_pow, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hz) (by omega)
  refine ((isBigO_laplace_pow_mul_diff_infty hlam hder 2).trans hstep).congr' ?_ EventuallyEq.rfl
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : 3 / 2 ≤ z.re)
  rw [logGamma_sub_approxLogGamma_eq c lam hlam (by linarith)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [eta1_def]; ring

/-- **Remark 1 (`logBarnesG` as $\|z\| \to \infty$ in $\mathrm{Re}(z) \ge 3/2$)**: when
$\mathrm{Re}(\lambda_j) > 0$ and $\phi$ matches the first $N_2$ Taylor derivatives at $0$
($l < N_2$), $\log G(z) - \log \widehat{G}(z) = O(z^{-N_2 - 2})$. -/
theorem isBigO_logBarnesG_sub_approxLogBarnesG_infty {p N₂ : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re)
    (hder : ∀ l : ℕ, l < N₂ →
      iteratedDeriv l (expSum c lam) 0 = ((iteratedDeriv l kernelF 0 : ℝ) : ℂ)) :
    (fun z : ℂ ↦ Complex.logBarnesG z - approxLogBarnesG c lam z) =O[
        Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}]
      fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ)) := by
  have hlin : (fun z : ℂ ↦ z - 1) =O[
      Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}] fun z : ℂ ↦ z := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.tendsto_comap.eventually_ge_atTop (1 : ℝ))] with
      z (hz : 1 ≤ ‖z‖)
    exact (norm_sub_le z 1).trans (by rw [norm_one]; linarith)
  have h2_mul : (fun z : ℂ ↦ (z - 1) * ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) ^ 2 * ((kernelF x : ℂ) - expSum c lam x)) =O[
      Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}]
      fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ)) := by
    refine (hlin.mul (isBigO_laplace_pow_mul_diff_infty hlam hder 2)).congr' EventuallyEq.rfl ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.tendsto_comap.eventually_ge_atTop (1 : ℝ))] with
      z (hz : 1 ≤ ‖z‖)
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show z * z ^ (-((N₂ + 2 + 1 : ℕ) : ℤ)) =
      z ^ (1 : ℤ) * z ^ (-((N₂ + 2 + 1 : ℕ) : ℤ)) by simp, ← zpow_add₀ hz0,
      show (1 : ℤ) + -((N₂ + 2 + 1 : ℕ) : ℤ) = -(N₂ + 2 : ℤ) by omega]
  have h1' : (fun z : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(z - 1) * (x : ℂ)) * (x : ℂ) * ((kernelF x : ℂ) - expSum c lam x)) =O[
      Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}]
      fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ)) :=
    (isBigO_laplace_pow_mul_diff_infty hlam hder 1).congr'
      (Eventually.of_forall fun _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [pow_one])
      (Eventually.of_forall fun z ↦ show z ^ (-((N₂ + 1 + 1 : ℕ) : ℤ)) = z ^ (-(N₂ + 2 : ℤ)) by
        rw [show -((N₂ + 1 + 1 : ℕ) : ℤ) = -(N₂ + 2 : ℤ) by omega])
  refine (h1'.add h2_mul).congr' ?_ EventuallyEq.rfl
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : 3 / 2 ≤ z.re)
  exact (logBarnesG_sub_approxLogBarnesG_eq_raw c lam hlam (by linarith)).symm
private lemma tendsto_ofReal_comap_norm_inf_re :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) Filter.atTop
      (Filter.comap norm Filter.atTop ⊓ 𝓟 {z : ℂ | 3 / 2 ≤ z.re}) := by
  refine tendsto_inf.mpr ⟨Filter.tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · refine tendsto_atTop_mono (fun x ↦ ?_) tendsto_id
    dsimp only [Function.comp_apply, id_eq]
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self x
  · filter_upwards [eventually_ge_atTop (3 / 2 : ℝ)] with x hx; simpa using hx

/-- **Remark 1 (`logGamma` along the positive real axis as $x \to +\infty$)**: when
$\mathrm{Re}(\lambda_j) > 0$ and $\phi$ matches the first $N_2$ Taylor derivatives at $0$
($l < N_2$), $\log \Gamma(x) - \log \widehat{\Gamma}(x) = O(x^{-N_2 - 2})$ as $x \to +\infty$. -/
theorem isBigO_logGamma_sub_approxLogGamma_atTop {p N₂ : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re)
    (hder : ∀ l : ℕ, l < N₂ →
      iteratedDeriv l (expSum c lam) 0 = ((iteratedDeriv l kernelF 0 : ℝ) : ℂ)) :
    (fun x : ℝ ↦ TauCeti.logGamma x - approxLogGamma c lam x) =O[Filter.atTop]
      fun x : ℝ ↦ (x : ℂ) ^ (-(N₂ + 2 : ℤ)) :=
  (isBigO_logGamma_sub_approxLogGamma_infty hlam hder).comp_tendsto tendsto_ofReal_comap_norm_inf_re

/-- **Remark 1 (`logBarnesG` along the positive real axis as $x \to +\infty$)**: when
$\mathrm{Re}(\lambda_j) > 0$ and $\phi$ matches the first $N_2$ Taylor derivatives at $0$
($l < N_2$), $\log G(x) - \log \widehat{G}(x) = O(x^{-N_2 - 2})$ as $x \to +\infty$. -/
theorem isBigO_logBarnesG_sub_approxLogBarnesG_atTop {p N₂ : ℕ} {c lam : Fin p → ℂ}
    (hlam : ∀ j : Fin p, 0 < (lam j).re)
    (hder : ∀ l : ℕ, l < N₂ →
      iteratedDeriv l (expSum c lam) 0 = ((iteratedDeriv l kernelF 0 : ℝ) : ℂ)) :
    (fun x : ℝ ↦ Complex.logBarnesG x - approxLogBarnesG c lam x) =O[Filter.atTop]
      fun x : ℝ ↦ (x : ℂ) ^ (-(N₂ + 2 : ℤ)) :=
  (isBigO_logBarnesG_sub_approxLogBarnesG_infty hlam hder).comp_tendsto
    tendsto_ofReal_comap_norm_inf_re

end Papers.arxiv_2109_12061
