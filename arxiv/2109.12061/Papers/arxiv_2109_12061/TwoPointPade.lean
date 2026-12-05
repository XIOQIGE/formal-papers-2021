module

/- Source paper attribution (adapted work):
   Adapted from Alexey Kuznetsov (https://arxiv.org/abs/2109.12061); copyright (c) 2021 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# General Two-Point Padé Approximation for Exponential Sums

Formalization of the general two-point Padé approximation theory from Section 3 of Alexey Kuznetsov,
*Computing the Barnes $G$-function and the gamma function in the entire complex plane*
(`arXiv:2109.12061v2`, `Barnes_G_function_revision2.tex`,
lines 395–496).

## Main declarations

* `expSum`, `expSumLaplace`, `expSumPhi`: finite exponential sums $\phi(x) = \sum_{j=0}^{p-1} c_j
  e^{-\lambda_j x}$, Laplace transform $\Psi(z) = \sum_{j=0}^{p-1} c_j / (z + \lambda_j)$, and
  negative derivative $\Phi(z) = \sum_{j=0}^{p-1} c_j / (z + \lambda_j)^2$.
* `integral_exp_neg_mul_expSum`, `integrableOn_pow_mul_expSum`, `integral_pow_mul_expSum`,
  `iteratedDeriv_expSum_zero`: exact Laplace transform, half-line moments, and derivatives at $0$.
* `hasSum_expSumLaplace_zero`, `hasSum_expSumLaplace_infty`: series expansions of $\Psi(z)$ near $z
  = 0$ and $z = \infty$.
* `padeNum`, `padeDenom`, `twoPointPadeMatrix`, `twoPointPadeRhs`, `twoPointPadeVec`: rational
  approximant $P(z)/Q(z)$ and the $2p \times 2p$ two-point Padé linear system $A x = y$.
* `twoPointPadeMatrix_mulVec_eq_iff`, `twoPointPade_zero_asymp_iff`, `twoPointPade_infty_asymp_iff`:
  exact equivalence between $A x = y$, the scalar Padé equations, and the asymptotic expansions at
  $0$ and $\infty$.
* `pade_eq_expSumLaplace`, `expSum_moments_and_derivs_of_twoPointPade`: partial-fraction recovery of
  `expSumLaplace c lam` and proof that `expSum c lam` matches the prescribed moments $\mu_n$ ($n <
  N_1$) and derivatives $\alpha_l$ ($l < N_2$).
* `hasDerivAt_expSumLaplace`, `expSumPhi_eq_integral`, `hasDerivAt_expSumPhi`,
  `deriv_expSumPhi_eq_integral`, `expSumPhi_isBigO_zero`, `expSumPhi_isBigO_infty`,
  `twoPointPade_witness_fin_one`: Remark 1 properties of $\Phi = -\Psi'$ and a non-vacuity witness
  at $p = 1$, $N_1 = N_2 = 1$, $c = ![1]$, $\lambda = ![1]$.

## Source correspondence

`Barnes_G_function_revision2.tex` (Section 3, lines 395–496):
* ``, ``: `expSum`, `expSumLaplace`,
  `integral_exp_neg_mul_expSum`, `hasSum_expSumLaplace_zero`, `hasSum_expSumLaplace_infty`.
* ``, ``: `integrableOn_pow_mul_expSum`,
  `integral_pow_mul_expSum`, `iteratedDeriv_expSum_zero`.
* ``, ``, ``,
  ``: `padeNum`, `padeDenom`, `twoPointPade_zero_asymp_iff`,
  `twoPointPade_infty_asymp_iff`.
* ``, ``: `twoPointPadeMatrix`, `twoPointPadeRhs`,
  `twoPointPadeVec`, `twoPointPadeMatrix_mulVec_eq_iff`, `pade_eq_expSumLaplace`,
  `expSum_moments_and_derivs_of_twoPointPade`.
* `` and Remark 1: `expSumPhi`, `hasDerivAt_expSumLaplace`, `expSumPhi_eq_integral`,
  `hasDerivAt_expSumPhi`, `deriv_expSumPhi_eq_integral`, `expSumPhi_isBigO_zero`,
  `expSumPhi_isBigO_infty`, `twoPointPade_witness_fin_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2109_12061

/-! ### 1. Exponential sums, Laplace transform, moments, and derivatives -/

/-- Finite exponential sum $\phi(x) = \sum_{j=0}^{p-1} c_j e^{-\lambda_j x}$ for $x \in \mathbb{R}$
and complex coefficients $c_j, \lambda_j \in \mathbb{C}$. -/
def expSum {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin p, c j * Complex.exp (-lam j * (x : ℂ))

/-- Definitional equation for `Papers.arxiv_2109_12061.expSum`. -/
theorem expSum_def {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) :
    expSum c lam x = ∑ j : Fin p, c j * Complex.exp (-lam j * (x : ℂ)) := rfl

@[simp, grind =]
theorem expSum_zero {p : ℕ} (c lam : Fin p → ℂ) :
    expSum c lam 0 = ∑ j : Fin p, c j := by simp [expSum_def]

/-- Continuity of `Papers.arxiv_2109_12061.expSum`. -/
theorem continuous_expSum {p : ℕ} (c lam : Fin p → ℂ) : Continuous (expSum c lam) := by
  rw [funext (expSum_def c lam)]; fun_prop

/-- Laplace transform $\Psi(z) = \sum_{j=0}^{p-1} \frac{c_j}{z + \lambda_j}$ of `expSum c lam`. -/
def expSumLaplace {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin p, c j / (z + lam j)

/-- Definitional equation for `Papers.arxiv_2109_12061.expSumLaplace`. -/
theorem expSumLaplace_def {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) :
    expSumLaplace c lam z = ∑ j : Fin p, c j / (z + lam j) := rfl

private lemma hasDerivAt_cexp_const_mul_ofReal (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ))) (a * Complex.exp (a * (x : ℂ))) x := by
  have hid : HasDerivAt (fun z : ℂ ↦ a * z) a (x : ℂ) := by
    convert (hasDerivAt_id (x : ℂ)).const_mul a using 1
    · ext z; simp
    · simp
  have hC := (Complex.hasDerivAt_exp (a * (x : ℂ))).comp (x : ℂ) hid
  simpa only [Function.comp_def, mul_comm] using hC.comp_ofReal

private lemma integrableOn_pow_mul_cexp_neg_mul_Ioi (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ n * Complex.exp (-a * (x : ℂ))) (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n ha).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hx),
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, neg_mul]

private lemma integral_pow_mul_cexp_neg_mul_Ioi (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * Complex.exp (-a * (x : ℂ)) =
      (n.factorial : ℂ) * a ^ (-(n + 1 : ℤ)) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  induction n with
  | zero =>
    have h0 := integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq] at h0
    simpa [one_div] using h0
  | succ n ih =>
    let F : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (n + 1) * Complex.exp (-a * (x : ℂ))
    let f1 : ℝ → ℂ := fun x ↦ ((n + 1 : ℕ) : ℂ) * ((x : ℂ) ^ n * Complex.exp (-a * (x : ℂ)))
    let f2 : ℝ → ℂ := fun x ↦ a * ((x : ℂ) ^ (n + 1) * Complex.exp (-a * (x : ℂ)))
    have hFderiv (x : ℝ) : HasDerivAt F (f1 x - f2 x) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ n) x := by
        simpa only [Function.comp_def, mul_one, Nat.add_sub_cancel] using
          (hasDerivAt_pow (n + 1) (x : ℂ)).comp_ofReal
      convert hp.mul (hasDerivAt_cexp_const_mul_ofReal (-a) x) using 1
      simp only [f1, f2]; ring
    have hinterval (T : ℝ) :
        ((n + 1 : ℕ) : ℂ) * (∫ x in (0 : ℝ)..T, (x : ℂ) ^ n * Complex.exp (-a * (x : ℂ))) -
          a * (∫ x in (0 : ℝ)..T, (x : ℂ) ^ (n + 1) * Complex.exp (-a * (x : ℂ))) = F T := by
      have h1 : IntervalIntegrable f1 volume 0 T :=
        (by fun_prop : Continuous f1).intervalIntegrable 0 T
      have h2 : IntervalIntegrable f2 volume 0 T :=
        (by fun_prop : Continuous f2).intervalIntegrable 0 T
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hFderiv x) (h1.sub h2)
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hsub
      simpa [F] using hsub
    have ht1 := (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_pow_mul_cexp_neg_mul_Ioi n ha) tendsto_id).const_mul ((n + 1 : ℕ) : ℂ)
    have ht2 := (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_pow_mul_cexp_neg_mul_Ioi (n + 1) ha) tendsto_id).const_mul a
    have hlimR : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hev : (fun T : ℝ ↦ ‖F T‖) =ᶠ[atTop]
          fun T : ℝ ↦ T ^ ((n + 1 : ℕ) : ℝ) * Real.exp (-a.re * T) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT,
          Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_natCast]
      exact (tendsto_congr' hev).mpr (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ ha)
    have heq0 := tendsto_nhds_unique ((ht1.sub ht2).congr hinterval) hlimR
    have hrec : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (n + 1) * Complex.exp (-a * (x : ℂ)) =
        ((n + 1 : ℕ) : ℂ) *
          (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * Complex.exp (-a * (x : ℂ))) / a := by
      rw [← (sub_eq_zero.mp heq0).symm, mul_div_cancel_left₀ _ ha0]
    have hpow : a ^ (-(n + 1 : ℤ)) / a = a ^ (-(((n + 1 : ℕ) : ℤ) + 1)) := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ ha0]
      exact congrArg (a ^ ·) (by omega)
    rw [hrec, ih, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc ((n + 1 : ℕ) : ℂ),
      mul_div_assoc (n.factorial : ℂ), hpow, ← mul_assoc]

/-- Integrability of the Laplace integrand $x \mapsto e^{-zx} \phi(x)$ on $(0, \infty)$ when
$\mathrm{Re}(z + \lambda_j) > 0$ for all $j$. -/
theorem integrableOn_exp_neg_mul_expSum {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : ∀ j : Fin p, 0 < (z + lam j).re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * expSum c lam x) (Set.Ioi 0) := by
  have hsum : IntegrableOn
      (fun x : ℝ ↦ ∑ j : Fin p, c j * Complex.exp (-(z + lam j) * (x : ℂ))) (Set.Ioi 0) :=
    integrable_finsetSum Finset.univ fun j _ ↦ by
      simpa only [pow_zero, one_mul] using
        (integrableOn_pow_mul_cexp_neg_mul_Ioi 0 (hz j)).const_mul (c j)
  refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [expSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm (Complex.exp (-z * (x : ℂ))) (c j), mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Exact Laplace transform identity: for $\mathrm{Re}(z + \lambda_j) > 0$ for all $j$,
$\int_0^\infty e^{-zx} \phi(x)\,dx = \Psi(z)$. -/
theorem integral_exp_neg_mul_expSum {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : ∀ j : Fin p, 0 < (z + lam j).re) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * expSum c lam x =
      expSumLaplace c lam z := by
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * expSum c lam x =
      ∫ x in Set.Ioi (0 : ℝ), ∑ j : Fin p, c j * Complex.exp (-(z + lam j) * (x : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [expSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (Complex.exp (-z * (x : ℂ))) (c j), mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hcongr, integral_finsetSum _ fun j _ ↦ by
    simpa only [pow_zero, one_mul] using
      (integrableOn_pow_mul_cexp_neg_mul_Ioi 0 (hz j)).const_mul (c j), expSumLaplace_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  have hval := integral_pow_mul_cexp_neg_mul_Ioi 0 (hz j)
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
    zpow_neg, zpow_one] at hval
  rw [hval, div_eq_mul_inv]

/-- Integrability of the $n$-th moment integrand $x \mapsto x^n \phi(x)$ on $(0, \infty)$ when
$\mathrm{Re}(\lambda_j) > 0$ for all $j$. -/
theorem integrableOn_pow_mul_expSum {p : ℕ} (c lam : Fin p → ℂ)
    (hlam : ∀ j : Fin p, 0 < (lam j).re) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ n * expSum c lam x) (Set.Ioi 0) := by
  have hsum : IntegrableOn
      (fun x : ℝ ↦ ∑ j : Fin p, c j * ((x : ℂ) ^ n * Complex.exp (-lam j * (x : ℂ))))
      (Set.Ioi 0) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrableOn_pow_mul_cexp_neg_mul_Ioi n (hlam j)).const_mul (c j)
  refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [expSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact $n$-th moment formula on $(0, \infty)$ for $\mathrm{Re}(\lambda_j) > 0$:
$\int_0^\infty x^n \phi(x)\,dx = n! \sum_{j=0}^{p-1} c_j \lambda_j^{-n-1}$. -/
theorem integral_pow_mul_expSum {p : ℕ} (c lam : Fin p → ℂ)
    (hlam : ∀ j : Fin p, 0 < (lam j).re) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * expSum c lam x =
      (n.factorial : ℂ) * ∑ j : Fin p, c j * (lam j) ^ (-(n + 1 : ℤ)) := by
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * expSum c lam x =
      ∫ x in Set.Ioi (0 : ℝ),
        ∑ j : Fin p, c j * ((x : ℂ) ^ n * Complex.exp (-lam j * (x : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [expSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcongr, integral_finsetSum _ fun j _ ↦
    (integrableOn_pow_mul_cexp_neg_mul_Ioi n (hlam j)).const_mul (c j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_pow_mul_cexp_neg_mul_Ioi n (hlam j)]
  ring

private lemma hasDerivAt_expSum {p : ℕ} (c lam : Fin p → ℂ) (x : ℝ) :
    HasDerivAt (expSum c lam) (expSum (fun j ↦ c j * (-lam j)) lam x) x := by
  have hsum : HasDerivAt (fun y : ℝ ↦ ∑ j : Fin p, c j * Complex.exp (-lam j * (y : ℂ)))
      (∑ j : Fin p, c j * (-lam j) * Complex.exp (-lam j * (x : ℂ))) x :=
    HasDerivAt.fun_sum fun j _ ↦ by
      simpa only [mul_assoc] using (hasDerivAt_cexp_const_mul_ofReal (-lam j) x).const_mul (c j)
  rw [funext (expSum_def c lam), expSum_def]
  exact hsum

private lemma iteratedDeriv_expSum {p : ℕ} (n : ℕ) (c lam : Fin p → ℂ) (x : ℝ) :
    iteratedDeriv n (expSum c lam) x =
      ∑ j : Fin p, c j * (-lam j) ^ n * Complex.exp (-lam j * (x : ℂ)) := by
  induction n generalizing c with
  | zero => simp [expSum_def]
  | succ n ih =>
    rw [iteratedDeriv_succ', funext fun y ↦ (hasDerivAt_expSum c lam y).deriv, ih]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring

/-- Exact $n$-th derivative of `expSum c lam` at $0$:
$\phi^{(n)}(0) = (-1)^n \sum_{j=0}^{p-1} c_j \lambda_j^n$. -/
theorem iteratedDeriv_expSum_zero {p : ℕ} (c lam : Fin p → ℂ) (n : ℕ) :
    iteratedDeriv n (expSum c lam) 0 = (-1 : ℂ) ^ n * ∑ j : Fin p, c j * (lam j) ^ n := by
  rw [iteratedDeriv_expSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show -lam j = (-1 : ℂ) * lam j by ring, mul_pow]
  ring

/-! ### 2. Series expansions around $z = 0$ and $z = \infty$ -/

private lemma geom_term_zero (c₀ z lam₀ : ℂ) (n : ℕ) :
    z ^ n * ((-1 : ℂ) ^ n * (c₀ * lam₀ ^ (-(n + 1 : ℤ)))) =
      (c₀ / lam₀) * (-z / lam₀) ^ n := by
  rw [div_pow, show -z = (-1 : ℂ) * z by ring, mul_pow, zpow_neg,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ', mul_inv]
  ring

private lemma geom_term_infty (c₀ z lam₀ : ℂ) (n : ℕ) :
    z ^ (-(n + 1 : ℤ)) * ((-1 : ℂ) ^ n * (c₀ * lam₀ ^ n)) =
      (c₀ / z) * (-lam₀ / z) ^ n := by
  rw [div_pow, show -lam₀ = (-1 : ℂ) * lam₀ by ring, mul_pow, zpow_neg,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ', mul_inv]
  ring

private lemma add_ne_zero_of_norm_lt {z w : ℂ} (h : ‖z‖ < ‖w‖) : z + w ≠ 0 := fun h0 ↦ by
  have h1 : ‖-w‖ < ‖w‖ := eq_neg_of_add_eq_zero_left h0 ▸ h
  rw [norm_neg] at h1
  exact lt_irrefl _ h1

/-- Taylor series expansion of $\Psi(z) = \sum_{j=0}^{p-1} \frac{c_j}{z + \lambda_j}$ around
$z = 0$, valid when $\lVert z \rVert < \lVert \lambda_j \rVert$ for every $j$. -/
theorem hasSum_expSumLaplace_zero {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : ∀ j : Fin p, ‖z‖ < ‖lam j‖) :
    HasSum
      (fun n : ℕ ↦ z ^ n * ((-1 : ℂ) ^ n * ∑ j : Fin p, c j * (lam j) ^ (-(n + 1 : ℤ))))
      (expSumLaplace c lam z) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p)),
      HasSum (fun n : ℕ ↦ z ^ n * ((-1 : ℂ) ^ n * (c j * (lam j) ^ (-(n + 1 : ℤ)))))
        (c j / (z + lam j)) := fun j _ ↦ by
    have hlam0 : lam j ≠ 0 := norm_pos_iff.mp ((norm_nonneg z).trans_lt (hz j))
    have hnorm : ‖-z / lam j‖ < 1 := by
      rw [norm_div, norm_neg]; exact (div_lt_one (norm_pos_iff.mpr hlam0)).mpr (hz j)
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (c j / lam j)
    have hzlam := add_ne_zero_of_norm_lt (hz j)
    have hsum : (c j / lam j) * (1 - (-z / lam j))⁻¹ = c j / (z + lam j) := by
      rw [show 1 - (-z / lam j) = (z + lam j) / lam j by field_simp [hlam0]; ring, inv_div]
      field_simp [hlam0, hzlam]
    rw [hsum] at hgeom
    exact hgeom.congr_fun fun n ↦ geom_term_zero (c j) z (lam j) n ▸ rfl
  rw [expSumLaplace_def]
  exact (hasSum_sum hterm).congr_fun fun n ↦ by simp only [Finset.mul_sum]

/-- Laurent series expansion of $\Psi(z) = \sum_{j=0}^{p-1} \frac{c_j}{z + \lambda_j}$ around
$z = \infty$, valid when $\lVert \lambda_j \rVert < \lVert z \rVert$ for every $j$. -/
theorem hasSum_expSumLaplace_infty {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : ∀ j : Fin p, ‖lam j‖ < ‖z‖) :
    HasSum
      (fun n : ℕ ↦ z ^ (-(n + 1 : ℤ)) * ((-1 : ℂ) ^ n * ∑ j : Fin p, c j * (lam j) ^ n))
      (expSumLaplace c lam z) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p)),
      HasSum (fun n : ℕ ↦ z ^ (-(n + 1 : ℤ)) * ((-1 : ℂ) ^ n * (c j * (lam j) ^ n)))
        (c j / (z + lam j)) := fun j _ ↦ by
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg (lam j)).trans_lt (hz j))
    have hnorm : ‖-lam j / z‖ < 1 := by
      rw [norm_div, norm_neg]; exact (div_lt_one (norm_pos_iff.mpr hz0)).mpr (hz j)
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (c j / z)
    have hzlam : z + lam j ≠ 0 := add_comm z (lam j) ▸ add_ne_zero_of_norm_lt (hz j)
    have hsum : (c j / z) * (1 - (-lam j / z))⁻¹ = c j / (z + lam j) := by
      rw [show 1 - (-lam j / z) = (z + lam j) / z by field_simp [hz0]; ring, inv_div]
      field_simp [hz0, hzlam]
    rw [hsum] at hgeom
    exact hgeom.congr_fun fun n ↦ geom_term_infty (c j) z (lam j) n ▸ rfl
  rw [expSumLaplace_def]
  exact (hasSum_sum hterm).congr_fun fun n ↦ by simp only [Finset.mul_sum]

/-! ### 3. Two-point Padé polynomials, linear system, and asymptotic equivalences -/

/-- Numerator polynomial $P(z) = \sum_{j=0}^{p-1} a_j z^j$ of the two-point Padé approximant. -/
def padeNum {p : ℕ} (a : Fin p → ℂ) : Polynomial ℂ :=
  ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)

/-- Definitional equation for `Papers.arxiv_2109_12061.padeNum`. -/
theorem padeNum_def {p : ℕ} (a : Fin p → ℂ) :
    padeNum a = ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ) := rfl

@[simp, grind =]
theorem coeff_padeNum {p : ℕ} (a : Fin p → ℂ) (k : ℕ) :
    (padeNum a).coeff k = if hk : k < p then a ⟨k, hk⟩ else 0 := by
  rw [padeNum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < p
  · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin p)]
    · simp
    · intro j _ hj; simp [show k ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
    · simp
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show k ≠ (j : ℕ) from fun h ↦ hk (h ▸ j.isLt)]

/-- Evaluation of `Papers.arxiv_2109_12061.padeNum`. -/
theorem eval_padeNum {p : ℕ} (a : Fin p → ℂ) (z : ℂ) :
    (padeNum a).eval z = ∑ j : Fin p, a j * z ^ (j : ℕ) := by
  simp [padeNum_def, Polynomial.eval_finsetSum]

/-- Denominator polynomial $Q(z) = z^p + \sum_{j=0}^{p-1} b_j z^j$ of the two-point Padé
approximant. -/
def padeDenom {p : ℕ} (b : Fin p → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ p + ∑ j : Fin p, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)

/-- Definitional equation for `Papers.arxiv_2109_12061.padeDenom`. -/
theorem padeDenom_def {p : ℕ} (b : Fin p → ℂ) :
    padeDenom b = Polynomial.X ^ p + ∑ j : Fin p, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ) :=
  rfl

@[simp, grind =]
theorem coeff_padeDenom {p : ℕ} (b : Fin p → ℂ) (k : ℕ) :
    (padeDenom b).coeff k = if hk : k < p then b ⟨k, hk⟩ else if k = p then 1 else 0 := by
  have hsum := coeff_padeNum b k
  rw [padeNum_def] at hsum
  rw [padeDenom_def, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum]
  by_cases hk : k < p
  · simp [hk, hk.ne]
  · simp [hk, eq_comm]

/-- Evaluation of `Papers.arxiv_2109_12061.padeDenom`. -/
theorem eval_padeDenom {p : ℕ} (b : Fin p → ℂ) (z : ℂ) :
    (padeDenom b).eval z = z ^ p + ∑ j : Fin p, b j * z ^ (j : ℕ) := by
  simp [padeDenom_def, Polynomial.eval_finsetSum]

private lemma degree_tail_padeDenom_lt {p : ℕ} (b : Fin p → ℂ) :
    (∑ j : Fin p, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)).degree < (p : WithBot ℕ) :=
  (Polynomial.degree_sum_le Finset.univ _).trans_lt <|
    (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr fun j _ ↦
      (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (b j)).trans_lt (Nat.cast_lt.mpr j.isLt)

/-- `Papers.arxiv_2109_12061.padeDenom b` is monic. -/
theorem padeDenom_monic {p : ℕ} (b : Fin p → ℂ) : (padeDenom b).Monic := by
  simpa only [padeDenom_def] using Polynomial.monic_X_pow_add (degree_tail_padeDenom_lt b)

/-- `Papers.arxiv_2109_12061.padeDenom b` has degree $p$. -/
theorem natDegree_padeDenom {p : ℕ} (b : Fin p → ℂ) : (padeDenom b).natDegree = p := by
  rw [padeDenom_def, Polynomial.natDegree_add_eq_left_of_degree_lt]
  · exact Polynomial.natDegree_X_pow (R := ℂ) (n := p)
  · simpa only [Polynomial.degree_X_pow (R := ℂ)] using degree_tail_padeDenom_lt b

/-- `Papers.arxiv_2109_12061.padeDenom b` is nonzero. -/
theorem padeDenom_ne_zero {p : ℕ} (b : Fin p → ℂ) : padeDenom b ≠ 0 :=
  (padeDenom_monic b).ne_zero

/-- The $2p \times 2p$ matrix $A$ for the two-point Padé linear system $A x = y$ (0-indexed). -/
def twoPointPadeMatrix (p N₁ N₂ : ℕ) (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ) :
    Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ :=
  Matrix.of fun i m ↦
    Fin.addCases
      (fun k ↦ Fin.addCases
        (fun j ↦ if (k : ℕ) = (j : ℕ) then 1 else 0)
        (fun j ↦ if (j : ℕ) ≤ (k : ℕ) then -β ((k : ℕ) - (j : ℕ)) else 0)
        (m.cast (two_mul p)))
      (fun l ↦ Fin.addCases
        (fun j ↦ if (l : ℕ) < p ∧ (j : ℕ) = p - 1 - (l : ℕ) then 1 else 0)
        (fun j ↦ if p ≤ (l : ℕ) + (j : ℕ) then -α ((l : ℕ) + (j : ℕ) - p) else 0)
        (m.cast (two_mul p)))
      (i.cast hN.symm)

/-- Definitional equation for `Papers.arxiv_2109_12061.twoPointPadeMatrix`. -/
theorem twoPointPadeMatrix_def (p N₁ N₂ : ℕ) (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ) :
    twoPointPadeMatrix p N₁ N₂ hN α β = Matrix.of fun i m ↦
      Fin.addCases
        (fun k ↦ Fin.addCases
          (fun j ↦ if (k : ℕ) = (j : ℕ) then 1 else 0)
          (fun j ↦ if (j : ℕ) ≤ (k : ℕ) then -β ((k : ℕ) - (j : ℕ)) else 0)
          (m.cast (two_mul p)))
        (fun l ↦ Fin.addCases
          (fun j ↦ if (l : ℕ) < p ∧ (j : ℕ) = p - 1 - (l : ℕ) then 1 else 0)
          (fun j ↦ if p ≤ (l : ℕ) + (j : ℕ) then -α ((l : ℕ) + (j : ℕ) - p) else 0)
          (m.cast (two_mul p)))
        (i.cast hN.symm) := rfl

private lemma fin_cast_cast {a b : ℕ} (hab : a = b) (x : Fin a) :
    (x.cast hab).cast hab.symm = x := rfl

@[simp, grind =]
theorem twoPointPadeMatrix_castAdd_castAdd {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ)
    (k : Fin N₁) (j : Fin p) :
    twoPointPadeMatrix p N₁ N₂ hN α β ((Fin.castAdd N₂ k).cast hN)
        ((Fin.castAdd p j).cast (two_mul p).symm) =
      if (k : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [twoPointPadeMatrix_def, Matrix.of_apply, fin_cast_cast, fin_cast_cast,
    Fin.addCases_left, Fin.addCases_left]

@[simp, grind =]
theorem twoPointPadeMatrix_castAdd_natAdd {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ)
    (k : Fin N₁) (j : Fin p) :
    twoPointPadeMatrix p N₁ N₂ hN α β ((Fin.castAdd N₂ k).cast hN)
        ((j.addNat p).cast (two_mul p).symm) =
      if (j : ℕ) ≤ (k : ℕ) then -β ((k : ℕ) - (j : ℕ)) else 0 := by
  rw [← Fin.natAdd_eq_addNat, twoPointPadeMatrix_def, Matrix.of_apply, fin_cast_cast, fin_cast_cast,
    Fin.addCases_left, Fin.addCases_right]

@[simp, grind =]
theorem twoPointPadeMatrix_natAdd_castAdd {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ)
    (l : Fin N₂) (j : Fin p) :
    twoPointPadeMatrix p N₁ N₂ hN α β ((Fin.natAdd N₁ l).cast hN)
        ((Fin.castAdd p j).cast (two_mul p).symm) =
      if (l : ℕ) < p ∧ (j : ℕ) = p - 1 - (l : ℕ) then 1 else 0 := by
  rw [twoPointPadeMatrix_def, Matrix.of_apply, fin_cast_cast, fin_cast_cast,
    Fin.addCases_right, Fin.addCases_left]

@[simp, grind =]
theorem twoPointPadeMatrix_natAdd_natAdd {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ)
    (l : Fin N₂) (j : Fin p) :
    twoPointPadeMatrix p N₁ N₂ hN α β ((Fin.natAdd N₁ l).cast hN)
        ((j.addNat p).cast (two_mul p).symm) =
      if p ≤ (l : ℕ) + (j : ℕ) then -α ((l : ℕ) + (j : ℕ) - p) else 0 := by
  rw [← Fin.natAdd_eq_addNat, twoPointPadeMatrix_def, Matrix.of_apply, fin_cast_cast, fin_cast_cast,
    Fin.addCases_right, Fin.addCases_right]

/-- Right-hand side vector $y \in \mathbb{C}^{2p}$ for the two-point Padé linear system. -/
def twoPointPadeRhs (p N₁ N₂ : ℕ) (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ) : Fin (2 * p) → ℂ :=
  Fin.addCases (fun k ↦ if p ≤ (k : ℕ) then β ((k : ℕ) - p) else 0) (fun l ↦ α (l : ℕ)) ∘
    Fin.cast hN.symm

/-- Definitional equation for `Papers.arxiv_2109_12061.twoPointPadeRhs`. -/
theorem twoPointPadeRhs_def (p N₁ N₂ : ℕ) (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ) :
    twoPointPadeRhs p N₁ N₂ hN α β =
      Fin.addCases (fun k ↦ if p ≤ (k : ℕ) then β ((k : ℕ) - p) else 0) (fun l ↦ α (l : ℕ)) ∘
        Fin.cast hN.symm := rfl

@[simp, grind =]
theorem twoPointPadeRhs_castAdd {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ) (k : Fin N₁) :
    twoPointPadeRhs p N₁ N₂ hN α β ((Fin.castAdd N₂ k).cast hN) =
      if p ≤ (k : ℕ) then β ((k : ℕ) - p) else 0 := by
  rw [twoPointPadeRhs_def, Function.comp_apply, fin_cast_cast, Fin.addCases_left]

@[simp, grind =]
theorem twoPointPadeRhs_natAdd {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p) (α β : ℕ → ℂ) (l : Fin N₂) :
    twoPointPadeRhs p N₁ N₂ hN α β ((Fin.natAdd N₁ l).cast hN) = α (l : ℕ) := by
  rw [twoPointPadeRhs_def, Function.comp_apply, fin_cast_cast, Fin.addCases_right]

/-- Unknown vector $x = [a_0, \dots, a_{p-1}, b_0, \dots, b_{p-1}]^T \in \mathbb{C}^{2p}$ for the
two-point Padé linear system. -/
def twoPointPadeVec {p : ℕ} (a b : Fin p → ℂ) : Fin (2 * p) → ℂ :=
  Fin.addCases a b ∘ Fin.cast (two_mul p)

/-- Definitional equation for `Papers.arxiv_2109_12061.twoPointPadeVec`. -/
theorem twoPointPadeVec_def {p : ℕ} (a b : Fin p → ℂ) :
    twoPointPadeVec a b = Fin.addCases a b ∘ Fin.cast (two_mul p) := rfl

@[simp, grind =]
theorem twoPointPadeVec_castAdd {p : ℕ} (a b : Fin p → ℂ) (j : Fin p) :
    twoPointPadeVec a b ((Fin.castAdd p j).cast (two_mul p).symm) = a j := by
  rw [twoPointPadeVec_def, Function.comp_apply, fin_cast_cast, Fin.addCases_left]

@[simp, grind =]
theorem twoPointPadeVec_natAdd {p : ℕ} (a b : Fin p → ℂ) (j : Fin p) :
    twoPointPadeVec a b ((j.addNat p).cast (two_mul p).symm) = b j := by
  rw [← Fin.natAdd_eq_addNat, twoPointPadeVec_def, Function.comp_apply, fin_cast_cast]
  exact Fin.addCases_right _

private lemma sum_eq_ite_a_left {p : ℕ} (a : Fin p → ℂ) (k : ℕ) :
    (∑ j : Fin p, (if k = (j : ℕ) then (1 : ℂ) else 0) * a j) =
      if hk : k < p then a ⟨k, hk⟩ else 0 := by
  by_cases hkp : k < p
  · rw [dite_eq_left hkp, Finset.sum_eq_single (⟨k, hkp⟩ : Fin p)]
    · simp
    · intro j _ hj; simp [show k ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
    · simp
  · rw [dite_eq_right hkp]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show k ≠ (j : ℕ) from fun h ↦ hkp (h ▸ j.isLt)]

private lemma sum_eq_ite_a_rev {p : ℕ} (a : Fin p → ℂ) (l : ℕ) :
    (∑ j : Fin p, (if l < p ∧ (j : ℕ) = p - 1 - l then (1 : ℂ) else 0) * a j) =
      if hl : l < p then a (⟨l, hl⟩ : Fin p).rev else 0 := by
  by_cases hlp : l < p
  · rw [dite_eq_left hlp, Finset.sum_eq_single (⟨l, hlp⟩ : Fin p).rev]
    · rw [ite_eq_left ⟨hlp, by rw [Fin.val_rev]; dsimp; omega⟩, one_mul]
    · intro j _ hj
      have hne : (j : ℕ) ≠ p - 1 - l := fun hval ↦ hj (by ext; rw [Fin.val_rev]; dsimp; omega)
      simp [hlp, hne]
    · simp
  · rw [dite_eq_right hlp]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hlp]

/-- Equivalence between the matrix equation `A.mulVec (twoPointPadeVec a b) = y` and the two
systems of scalar linear equations at $0$ and $\infty$. -/
theorem twoPointPadeMatrix_mulVec_eq_iff {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p)
    (a b : Fin p → ℂ) (α β : ℕ → ℂ) :
    (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b) =
        twoPointPadeRhs p N₁ N₂ hN α β ↔
      (∀ k : ℕ, k < N₁ →
        (if hk : k < p then a ⟨k, hk⟩ else 0) =
          (if p ≤ k then β (k - p) else 0) +
            ∑ j : Fin p, if (j : ℕ) ≤ k then b j * β (k - (j : ℕ)) else 0) ∧
      (∀ l : ℕ, l < N₂ →
        (if hl : l < p then a (⟨l, hl⟩ : Fin p).rev else 0) =
          α l + ∑ j : Fin p, if p ≤ l + (j : ℕ) then b j * α (l + (j : ℕ) - p) else 0) := by
  have hmulVec (i : Fin (2 * p)) :
      (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b) i =
        (∑ j : Fin p,
          twoPointPadeMatrix p N₁ N₂ hN α β i ((Fin.castAdd p j).cast (two_mul p).symm) * a j) +
        (∑ j : Fin p,
          twoPointPadeMatrix p N₁ N₂ hN α β i ((j.addNat p).cast (two_mul p).symm) * b j) := by
    rw [Matrix.mulVec_apply_eq_sum, ← Equiv.sum_comp (finCongr (two_mul p).symm), Fin.sum_univ_add]
    simp [finCongr_apply]
  have hrow_iff :
      (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b) =
          twoPointPadeRhs p N₁ N₂ hN α β ↔
        (∀ k : Fin N₁,
          (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b)
              ((Fin.castAdd N₂ k).cast hN) =
            twoPointPadeRhs p N₁ N₂ hN α β ((Fin.castAdd N₂ k).cast hN)) ∧
        (∀ l : Fin N₂,
          (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b)
              ((Fin.natAdd N₁ l).cast hN) =
            twoPointPadeRhs p N₁ N₂ hN α β ((Fin.natAdd N₁ l).cast hN)) := by
    rw [funext_iff, ← (finCongr hN).forall_congr_right, Fin.forall_fin_add]; simp
  rw [hrow_iff]
  refine and_congr ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩ ⟨fun h l hl ↦ ?_, fun h l ↦ ?_⟩
  · have hk' := h ⟨k, hk⟩
    rw [hmulVec] at hk'
    simp only [twoPointPadeMatrix_castAdd_castAdd, twoPointPadeMatrix_castAdd_natAdd,
      twoPointPadeRhs_castAdd, sum_eq_ite_a_left] at hk'
    have hright : (∑ j : Fin p, (if (j : ℕ) ≤ k then -β (k - (j : ℕ)) else 0) * b j) =
        -∑ j : Fin p, if (j : ℕ) ≤ k then b j * β (k - (j : ℕ)) else 0 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hright] at hk'
    exact eq_add_of_sub_eq hk'
  · rw [hmulVec]
    simp only [twoPointPadeMatrix_castAdd_castAdd, twoPointPadeMatrix_castAdd_natAdd,
      twoPointPadeRhs_castAdd, sum_eq_ite_a_left, h (k : ℕ) k.isLt]
    have hright :
        (∑ j : Fin p, (if (j : ℕ) ≤ (k : ℕ) then -β ((k : ℕ) - (j : ℕ)) else 0) * b j) =
          -∑ j : Fin p, if (j : ℕ) ≤ (k : ℕ) then b j * β ((k : ℕ) - (j : ℕ)) else 0 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hright]; ring
  · have hl' := h ⟨l, hl⟩
    rw [hmulVec] at hl'
    simp only [twoPointPadeMatrix_natAdd_castAdd, twoPointPadeMatrix_natAdd_natAdd,
      twoPointPadeRhs_natAdd, sum_eq_ite_a_rev] at hl'
    have hright : (∑ j : Fin p,
          (if p ≤ l + (j : ℕ) then -α (l + (j : ℕ) - p) else 0) * b j) =
        -∑ j : Fin p, if p ≤ l + (j : ℕ) then b j * α (l + (j : ℕ) - p) else 0 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hright] at hl'
    exact eq_add_of_sub_eq hl'
  · rw [hmulVec]
    simp only [twoPointPadeMatrix_natAdd_castAdd, twoPointPadeMatrix_natAdd_natAdd,
      twoPointPadeRhs_natAdd, sum_eq_ite_a_rev, h (l : ℕ) l.isLt]
    have hright : (∑ j : Fin p,
          (if p ≤ (l : ℕ) + (j : ℕ) then -α ((l : ℕ) + (j : ℕ) - p) else 0) * b j) =
        -∑ j : Fin p, if p ≤ (l : ℕ) + (j : ℕ) then b j * α ((l : ℕ) + (j : ℕ) - p) else 0 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hright]; ring

private lemma isBigO_nhdsNE_iff_nhds {f g : ℂ → ℂ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) :
    f =O[𝓝[≠] 0] g ↔ f =O[𝓝 0] g := by
  refine ⟨fun hO ↦ ?_, fun hO ↦ hO.mono nhdsWithin_le_nhds⟩
  obtain ⟨c, hc⟩ := hO.bound
  refine IsBigO.of_bound (max c 0) ?_
  have hc' : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖f z‖ ≤ max c 0 * ‖g z‖ :=
    hc.mono fun z hz ↦ hz.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg _))
  have hlim : Tendsto (fun z : ℂ ↦ max c 0 * ‖g z‖ - ‖f z‖) (𝓝[≠] 0)
      (𝓝 (max c 0 * ‖g 0‖ - ‖f 0‖)) :=
    (((hg.norm.const_mul (max c 0)).sub hf.norm).tendsto).mono_left nhdsWithin_le_nhds
  have h0 : ‖f 0‖ ≤ max c 0 * ‖g 0‖ :=
    sub_nonneg.mp (ge_of_tendsto hlim (hc'.mono fun z hz ↦ sub_nonneg.mpr hz))
  rw [eventually_nhdsWithin_iff] at hc'
  filter_upwards [hc'] with z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact h0
  · exact hz hz0

private lemma isBigO_of_mul_isBigO_nhdsNE {f g : ℂ → ℂ}
    (h : (fun u : ℂ ↦ u * f u) =O[𝓝[≠] 0] (fun u : ℂ ↦ u * g u)) :
    f =O[𝓝[≠] 0] g := by
  obtain ⟨c, hc⟩ := h.bound
  refine IsBigO.of_bound (max c 0) ?_
  filter_upwards [hc, self_mem_nhdsWithin] with u hu hu0
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  simp only [norm_mul] at hu
  exact le_of_mul_le_mul_left
    (hu.trans (mul_le_mul_of_nonneg_right (le_max_left c 0)
        (mul_nonneg hu_pos.le (norm_nonneg _))) |>.trans_eq (by ring))
    hu_pos

private lemma eq_zero_of_poly_isBigO_pow {R : Polynomial ℂ} {M : ℕ}
    (hdeg : ∀ k : ℕ, M ≤ k → R.coeff k = 0)
    (hO : (fun z : ℂ ↦ R.eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M)) : R = 0 := by
  induction M generalizing R with
  | zero => ext k; exact hdeg k (Nat.zero_le k)
  | succ M ih =>
    have ht0 : Tendsto (fun z : ℂ ↦ z ^ (M + 1)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow (M + 1)).continuousAt (x := (0 : ℂ)).tendsto
    have hR0 : R.eval 0 = 0 :=
      tendsto_nhds_unique R.continuous.continuousAt.tendsto (hO.trans_tendsto ht0)
    obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero R ▸ hR0)
    have hQdeg : ∀ k : ℕ, M ≤ k → Q.coeff k = 0 := fun k hk ↦ by
      simpa only [Polynomial.coeff_X_mul] using hdeg (k + 1) (Nat.succ_le_succ hk)
    have hQ_NE : (fun z : ℂ ↦ Q.eval z) =O[𝓝[≠] 0] (fun z : ℂ ↦ z ^ M) :=
      isBigO_of_mul_isBigO_nhdsNE <|
        (hO.mono nhdsWithin_le_nhds).congr'
          (Eventually.of_forall fun z ↦ by simp [Polynomial.eval_mul, Polynomial.eval_X])
          (Eventually.of_forall fun z ↦ by simp [pow_succ'])
    have hQ_O : (fun z : ℂ ↦ Q.eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) :=
      (isBigO_nhdsNE_iff_nhds Q.continuous.continuousAt
        ((continuous_pow M).continuousAt (x := (0 : ℂ)))).mp hQ_NE
    rw [ih hQdeg hQ_O, mul_zero]

private lemma poly_isBigO_pow_iff {R : Polynomial ℂ} (M : ℕ) :
    (fun z : ℂ ↦ R.eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) ↔ ∀ k : ℕ, k < M → R.coeff k = 0 := by
  have hdvd_O : ∀ S : Polynomial ℂ, Polynomial.X ^ M ∣ S →
      (fun z : ℂ ↦ S.eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) := by
    rintro S ⟨T, rfl⟩
    have hT : (fun z : ℂ ↦ T.eval z) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
      T.continuous.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℂ)
    have hmul : (fun z : ℂ ↦ z ^ M * T.eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) := by
      simpa only [mul_one] using (isBigO_refl (fun z : ℂ ↦ z ^ M) (𝓝 0)).mul hT
    exact hmul.congr' (Eventually.of_forall fun z ↦ by simp) EventuallyEq.rfl
  constructor
  · intro hO k hk
    let T : Polynomial ℂ := ∑ j ∈ Finset.range M, Polynomial.C (R.coeff j) * Polynomial.X ^ j
    have hrem_O : (fun z : ℂ ↦ (R - T).eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) :=
      hdvd_O _ (Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ by
        rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
        simp [Finset.mem_range.mpr hj])
    have hT_O : (fun z : ℂ ↦ T.eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) :=
      (hO.sub hrem_O).congr' (Eventually.of_forall fun z ↦ by simp) EventuallyEq.rfl
    have hTdeg : ∀ j : ℕ, M ≤ j → T.coeff j = 0 := fun j hj ↦ by
      rw [Polynomial.finsetSum_coeff]; simp [show ¬ j < M by omega]
    have hkT : T.coeff k = 0 := by rw [eq_zero_of_poly_isBigO_pow hTdeg hT_O, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hkT
    simpa [hk] using hkT
  · exact fun hzero ↦ hdvd_O R (Polynomial.X_pow_dvd_iff.mpr hzero)

private lemma poly_div_isBigO_iff {P Q B : Polynomial ℂ} {M : ℕ} (hQ0 : Q.eval 0 ≠ 0) :
    (fun z : ℂ ↦ (P - Q * B).eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) ↔
      (fun z : ℂ ↦ P.eval z / Q.eval z - B.eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) := by
  have hQ_O : (fun z : ℂ ↦ Q.eval z) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
    Q.continuous.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℂ)
  have hQinv_O : (fun z : ℂ ↦ (Q.eval z)⁻¹) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
    (Q.continuous.continuousAt.inv₀ hQ0).norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℂ)
  have hev_ne : ∀ᶠ z : ℂ in 𝓝 0, Q.eval z ≠ 0 := Q.continuous.continuousAt.eventually_ne hQ0
  refine ⟨fun hO ↦ ?_, fun hO ↦ ?_⟩
  · have hq : (fun z : ℂ ↦ (Q.eval z)⁻¹ * (P - Q * B).eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ M) := by
      simpa only [one_mul] using hQinv_O.mul hO
    refine hq.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev_ne] with z hz
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]; field_simp [hz]
  · have hq : (fun z : ℂ ↦ Q.eval z * (P.eval z / Q.eval z - B.eval z)) =O[𝓝 0]
        (fun z : ℂ ↦ z ^ M) := by simpa only [one_mul] using hQ_O.mul hO
    refine hq.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev_ne] with z hz
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]; field_simp [hz]

/-- Equivalence between the first system of linear Padé equations (`linear_equations1`) and the
asymptotic expansion at $z = 0$, when $Q(0) \neq 0$. -/
theorem twoPointPade_zero_asymp_iff {p N₁ : ℕ} (a b : Fin p → ℂ) (β : ℕ → ℂ)
    (hb0 : (padeDenom b).eval 0 ≠ 0) :
    (∀ k : ℕ, k < N₁ →
      (if hk : k < p then a ⟨k, hk⟩ else 0) =
        (if p ≤ k then β (k - p) else 0) +
          ∑ j : Fin p, if (j : ℕ) ≤ k then b j * β (k - (j : ℕ)) else 0) ↔
      (fun z : ℂ ↦ (padeNum a).eval z / (padeDenom b).eval z -
          ∑ k ∈ Finset.range N₁, β k * z ^ k) =O[𝓝 0]
        (fun z : ℂ ↦ z ^ N₁) := by
  let P := padeNum a
  let Q := padeDenom b
  let B : Polynomial ℂ := ∑ k ∈ Finset.range N₁, Polynomial.C (β k) * Polynomial.X ^ k
  have hB_eval : ∀ z : ℂ, B.eval z = ∑ k ∈ Finset.range N₁, β k * z ^ k := fun z ↦ by
    simp [B, Polynomial.eval_finsetSum]
  have hB_coeff : ∀ k : ℕ, B.coeff k = if k < N₁ then β k else 0 := fun k ↦ by
    rw [Polynomial.finsetSum_coeff]; simp
  simp_rw [← hB_eval]
  rw [← poly_div_isBigO_iff (P := P) (Q := Q) (B := B) hb0, poly_isBigO_pow_iff N₁]
  refine forall₂_congr fun k hk ↦ ?_
  have hQB : (Q * B).coeff k =
      (if p ≤ k then β (k - p) else 0) +
        ∑ j : Fin p, if (j : ℕ) ≤ k then b j * β (k - (j : ℕ)) else 0 := by
    rw [show Q = Polynomial.X ^ p + ∑ j : Fin p, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ) from
        padeDenom_def b,
      add_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    congr 1
    · split_ifs with hpk
      · rw [hB_coeff, ite_eq_left (by omega)]
      · rfl
    · rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hjk
      · rw [hB_coeff, ite_eq_left (by omega)]
      · simp
  rw [Polynomial.coeff_sub, sub_eq_zero, coeff_padeNum, hQB]

private lemma inv_zpow_neg_succ (u : ℂ) (l : ℕ) : (u⁻¹) ^ (-(l + 1 : ℤ)) = u * u ^ l := by
  rw [zpow_neg, show (l : ℤ) + 1 = ((l + 1 : ℕ) : ℤ) by omega, zpow_natCast, inv_pow, inv_inv,
    pow_succ']

/-- Equivalence between the second system of linear Padé equations (`linear_equations2`) and the
asymptotic expansion at $z = \infty$. -/
theorem twoPointPade_infty_asymp_iff {p N₂ : ℕ} (a b : Fin p → ℂ) (α : ℕ → ℂ) :
    (∀ l : ℕ, l < N₂ →
      (if hl : l < p then a (⟨l, hl⟩ : Fin p).rev else 0) =
        α l + ∑ j : Fin p, if p ≤ l + (j : ℕ) then b j * α (l + (j : ℕ) - p) else 0) ↔
      (fun z : ℂ ↦ (padeNum a).eval z / (padeDenom b).eval z -
          ∑ l ∈ Finset.range N₂, α l * z ^ (-(l + 1 : ℤ))) =O[Filter.comap norm Filter.atTop]
        (fun z : ℂ ↦ z ^ (-(N₂ + 1 : ℤ))) := by
  let P_rev : Polynomial ℂ :=
    ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (p - 1 - (j : ℕ))
  let Q_rev : Polynomial ℂ :=
    1 + ∑ j : Fin p, Polynomial.C (b j) * Polynomial.X ^ (p - (j : ℕ))
  let A : Polynomial ℂ := ∑ l ∈ Finset.range N₂, Polynomial.C (α l) * Polynomial.X ^ l
  have hP_rev_eval (u : ℂ) (hu : u ≠ 0) :
      u ^ p * (padeNum a).eval u⁻¹ = u * P_rev.eval u := by
    rw [eval_padeNum, Finset.mul_sum]
    simp only [P_rev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) < p := j.isLt
    have hpow : u ^ p = u ^ (p - 1 - (j : ℕ)) * u * u ^ (j : ℕ) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [hpow, inv_pow]; field_simp [hu]
  have hQ_rev_eval (u : ℂ) (hu : u ≠ 0) :
      u ^ p * (padeDenom b).eval u⁻¹ = Q_rev.eval u := by
    rw [eval_padeDenom, mul_add, Finset.mul_sum]
    simp only [Q_rev, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    congr 1
    · rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero p hu)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j : ℕ) < p := j.isLt
      rw [show u ^ p = u ^ (p - (j : ℕ)) * u ^ (j : ℕ) by rw [← pow_add]; congr 1; omega, inv_pow]
      field_simp [hu]
  have hA_eval (u : ℂ) :
      ∑ l ∈ Finset.range N₂, α l * (u⁻¹) ^ (-(l + 1 : ℤ)) = u * A.eval u := by
    simp only [A, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [inv_zpow_neg_succ]; ring
  have hQrev0 : Q_rev.eval 0 = 1 := by
    simp only [Q_rev, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, add_eq_left]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (by have := j.isLt; omega), mul_zero]
  have hQrev0_ne : Q_rev.eval 0 ≠ 0 := hQrev0.symm ▸ one_ne_zero
  have hA_coeff : ∀ l : ℕ, A.coeff l = if l < N₂ then α l else 0 := fun l ↦ by
    rw [Polynomial.finsetSum_coeff]; simp
  have hPrev_coeff : ∀ l : ℕ, P_rev.coeff l =
      if hl : l < p then a (⟨l, hl⟩ : Fin p).rev else 0 := fun l ↦ by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hlp : l < p
    · rw [dite_eq_left hlp, Finset.sum_eq_single (⟨l, hlp⟩ : Fin p).rev]
      · rw [ite_eq_left (by rw [Fin.val_rev]; dsimp; omega)]
      · intro j _ hj
        have hne : l ≠ p - 1 - (j : ℕ) := fun h ↦
          hj (by ext; rw [Fin.val_rev]; dsimp; have := j.isLt; omega)
        simp [hne]
      · simp
    · rw [dite_eq_right hlp]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show l ≠ p - 1 - (j : ℕ) by have := j.isLt; omega]
  have hcont_quot : ContinuousAt (fun u : ℂ ↦ P_rev.eval u / Q_rev.eval u - A.eval u) 0 :=
    (P_rev.continuous.continuousAt.div Q_rev.continuous.continuousAt hQrev0_ne).sub
      A.continuous.continuousAt
  have h_nhds_eq_comap :
      (fun u : ℂ ↦ P_rev.eval u / Q_rev.eval u - A.eval u) =O[𝓝 0] (fun u : ℂ ↦ u ^ N₂) ↔
        (fun z : ℂ ↦ (padeNum a).eval z / (padeDenom b).eval z -
            ∑ l ∈ Finset.range N₂, α l * z ^ (-(l + 1 : ℤ))) =O[Filter.comap norm Filter.atTop]
          (fun z : ℂ ↦ z ^ (-(N₂ + 1 : ℤ))) := by
    rw [← isBigO_nhdsNE_iff_nhds hcont_quot ((continuous_pow N₂).continuousAt (x := (0 : ℂ))),
      comap_norm_atTop]
    have hmul_u :
        (fun u : ℂ ↦ P_rev.eval u / Q_rev.eval u - A.eval u) =O[𝓝[≠] 0] (fun u : ℂ ↦ u ^ N₂) ↔
          (fun u : ℂ ↦ u * (P_rev.eval u / Q_rev.eval u - A.eval u)) =O[𝓝[≠] 0]
            (fun u : ℂ ↦ u * u ^ N₂) :=
      ⟨fun h ↦ (isBigO_refl (fun u : ℂ ↦ u) (𝓝[≠] 0)).mul h, isBigO_of_mul_isBigO_nhdsNE⟩
    rw [hmul_u]
    have hev_z0 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z⁻¹ ≠ 0 :=
      (tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦
        inv_ne_zero (norm_pos_iff.mp hz)
    refine ⟨fun h ↦ (h.comp_tendsto tendsto_inv₀_cobounded').congr' ?_ ?_,
      fun h ↦ (h.comp_tendsto tendsto_inv₀_nhdsNE_zero).congr' ?_ ?_⟩
    · filter_upwards [hev_z0] with z hz
      dsimp only [Function.comp_apply]
      have hp := hP_rev_eval z⁻¹ hz
      have hq := hQ_rev_eval z⁻¹ hz
      rw [inv_inv] at hp hq
      have h1 : (padeNum a).eval z / (padeDenom b).eval z =
          z⁻¹ * P_rev.eval z⁻¹ / Q_rev.eval z⁻¹ := by
        rw [← hp, ← hq, mul_div_mul_left _ _ (pow_ne_zero p hz)]
      have h2 : ∑ l ∈ Finset.range N₂, α l * z ^ (-(l + 1 : ℤ)) = z⁻¹ * A.eval z⁻¹ := by
        simpa only [inv_inv] using hA_eval z⁻¹
      rw [h1, h2]; ring
    · filter_upwards [hev_z0] with z _
      dsimp only [Function.comp_apply]
      rw [zpow_neg, show (N₂ : ℤ) + 1 = ((N₂ + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ',
        mul_inv, inv_pow]
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
      dsimp only [Function.comp_apply]
      have h1 : (padeNum a).eval u⁻¹ / (padeDenom b).eval u⁻¹ =
          u * P_rev.eval u / Q_rev.eval u := by
        rw [← hP_rev_eval u hu, ← hQ_rev_eval u hu, mul_div_mul_left _ _ (pow_ne_zero p hu)]
      rw [h1, hA_eval u]; ring
    · filter_upwards [self_mem_nhdsWithin] with u _
      dsimp only [Function.comp_apply]
      exact inv_zpow_neg_succ u N₂
  rw [← h_nhds_eq_comap, ← poly_div_isBigO_iff (P := P_rev) (Q := Q_rev) (B := A) hQrev0_ne,
    poly_isBigO_pow_iff N₂]
  refine forall₂_congr fun l hl ↦ ?_
  have hQA : (Q_rev * A).coeff l =
      α l + ∑ j : Fin p, if p ≤ l + (j : ℕ) then b j * α (l + (j : ℕ) - p) else 0 := by
    rw [show Q_rev = 1 + ∑ j : Fin p, Polynomial.C (b j) * Polynomial.X ^ (p - (j : ℕ)) from rfl,
      add_mul, one_mul, Polynomial.coeff_add, hA_coeff l, ite_eq_left hl,
      Finset.sum_mul, Polynomial.finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have hj : (j : ℕ) < p := j.isLt
    by_cases hcond : p ≤ l + (j : ℕ)
    · rw [ite_eq_left hcond, ite_eq_left (by omega : p - (j : ℕ) ≤ l),
        show l - (p - (j : ℕ)) = l + (j : ℕ) - p by omega, hA_coeff, ite_eq_left (by omega)]
    · rw [ite_eq_right hcond, ite_eq_right (by omega : ¬ (p - (j : ℕ) ≤ l)), mul_zero]
  rw [Polynomial.coeff_sub, sub_eq_zero, hPrev_coeff l, hQA]

/-- Partial-fraction bridge: when $Q(z) = \prod_{j=0}^{p-1} (z + \lambda_j)$ has distinct roots
$-\lambda_j$ and $c_j = P(-\lambda_j) / Q'(-\lambda_j)$, the rational approximant $P(z)/Q(z)$
equals $\Psi(z) = \sum_{j=0}^{p-1} c_j / (z + \lambda_j)$ away from the poles. -/
theorem pade_eq_expSumLaplace {p : ℕ} {a b c lam : Fin p → ℂ}
    (hQ : padeDenom b = ∏ j : Fin p, (Polynomial.X + Polynomial.C (lam j)))
    (hlam_inj : Function.Injective lam)
    (hc : ∀ j : Fin p,
      c j = (padeNum a).eval (-lam j) / (Polynomial.derivative (padeDenom b)).eval (-lam j))
    {z : ℂ} (hz : ∀ j : Fin p, z + lam j ≠ 0) :
    (padeNum a).eval z / (padeDenom b).eval z = expSumLaplace c lam z := by
  classical
  have hQderiv (j : Fin p) :
      (Polynomial.derivative (padeDenom b)).eval (-lam j) =
        ∏ i ∈ Finset.univ.erase j, (-lam j + lam i) := by
    rw [hQ, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single j]
    · simp [Polynomial.eval_prod]
    · intro k _ hkj
      have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
      rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero hmem (by simp), zero_mul]
    · simp
  have hQderiv_ne (j : Fin p) :
      (Polynomial.derivative (padeDenom b)).eval (-lam j) ≠ 0 := by
    rw [hQderiv j, Finset.prod_ne_zero_iff]
    exact fun i hi hzero ↦ (Finset.mem_erase.mp hi).1
      (hlam_inj (eq_neg_of_add_eq_zero_left hzero |>.symm |> neg_inj.mp))
  let R : Polynomial ℂ :=
    ∑ j : Fin p,
      Polynomial.C (c j) * ∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam i))
  have hPR_eq : padeNum a = R := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [padeNum_def, R]
    · have hPR_deg : (padeNum a - R).natDegree < p := by
        refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · rw [padeNum_def]
          refine (Polynomial.natDegree_sum_le Finset.univ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          exact ⟨hp, fun j _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.isLt⟩
        · refine (Polynomial.natDegree_sum_le Finset.univ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨hp, fun j _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans_lt
            ((Polynomial.natDegree_prod_le _ _).trans_lt ?_)⟩
          have hcard : (Finset.univ.erase j : Finset (Fin p)).card = p - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
          calc ∑ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (lam i)).natDegree
              = ∑ _i ∈ Finset.univ.erase j, 1 := Finset.sum_congr rfl fun i _ ↦
                Polynomial.natDegree_X_add_C (lam i)
            _ = p - 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
            _ < p := Nat.sub_lt hp one_pos
      have hPR_roots (j : Fin p) : (padeNum a - R).eval (-lam j) = 0 := by
        rw [Polynomial.eval_sub, sub_eq_zero]
        have hReval : R.eval (-lam j) = c j * ∏ i ∈ Finset.univ.erase j, (-lam j + lam i) := by
          simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
          exact Finset.sum_eq_single j
            (fun k _ hkj ↦ by
              rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩)
                (by simp), mul_zero])
            (by simp)
        rw [hReval, ← hQderiv j, hc j, div_mul_cancel₀ _ (hQderiv_ne j)]
      by_contra hne
      have hsub_ne : padeNum a - R ≠ 0 := sub_ne_zero.mpr hne
      let S : Finset ℂ := Finset.univ.image (fun j : Fin p ↦ -lam j)
      have hS_card : S.card = p := by
        dsimp only [S]
        rw [Finset.card_image_of_injective _ (fun i j h ↦ hlam_inj (neg_inj.mp h)), Finset.card_fin]
      have hS_sub : S.val ⊆ (padeNum a - R).roots := fun w hw ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hw)
        exact (Polynomial.mem_roots hsub_ne).mpr (hPR_roots j)
      have hle : S.card ≤ (padeNum a - R).natDegree :=
        (Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)).trans
          (Polynomial.card_roots' _)
      omega
  have hQeval : (padeDenom b).eval z = ∏ j : Fin p, (z + lam j) := by
    rw [hQ, Polynomial.eval_prod]; simp
  rw [hPR_eq, show R.eval z = ∑ j : Fin p, c j * ∏ i ∈ Finset.univ.erase j, (z + lam i) by
    simp [R, Polynomial.eval_finsetSum, Polynomial.eval_prod], expSumLaplace_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hQeval, ← Finset.mul_prod_erase Finset.univ (fun i ↦ z + lam i) (Finset.mem_univ j)]
  field_simp [hz j, (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz i :
    (∏ i ∈ Finset.univ.erase j, (z + lam i)) ≠ 0)]

private lemma inv_one_sub_sub_geom_sum {w : ℂ} (hw : 1 - w ≠ 0) (n : ℕ) :
    (1 - w)⁻¹ - ∑ k ∈ Finset.range n, w ^ k = w ^ n * (1 - w)⁻¹ := by
  have hmul : ((1 - w)⁻¹ - ∑ k ∈ Finset.range n, w ^ k) * (1 - w) = w ^ n := by
    rw [sub_mul, inv_mul_cancel₀ hw, geom_sum_mul_neg]; ring
  rw [← hmul, mul_assoc, mul_inv_cancel₀ hw, mul_one]

private lemma one_sub_sq_mul_sum_succ_mul_pow (w : ℂ) (m : ℕ) :
    (1 - w) ^ 2 * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℂ) * w ^ k =
      1 - ((m + 1 : ℕ) : ℂ) * w ^ m + (m : ℂ) * w ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm]; push_cast; simp only [pow_succ]; ring

private lemma inv_one_sub_sq_sub_sum {w : ℂ} (hw : 1 - w ≠ 0) (m : ℕ) :
    (1 - w)⁻¹ ^ 2 - ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℂ) * w ^ k =
      w ^ m * ((m : ℂ) * (1 - w)⁻¹ + (1 - w)⁻¹ ^ 2) := by
  have hsq : (1 - w) ^ 2 * (1 - w)⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]
  have heq : (1 - w) ^ 2 * ((1 - w)⁻¹ ^ 2 - ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℂ) * w ^ k) =
      w ^ m * ((m : ℂ) * (1 - w) + 1) := by
    rw [mul_sub, hsq, one_sub_sq_mul_sum_succ_mul_pow]; push_cast; rw [pow_succ]; ring
  rw [← mul_right_inj' (pow_ne_zero 2 hw), heq]; field_simp [hw]

private lemma tendsto_div_add_cobounded (lam₀ : ℂ) :
    Tendsto (fun z : ℂ ↦ z / (z + lam₀)) (Bornology.cobounded ℂ) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ ↦ (1 + lam₀ * z⁻¹)⁻¹) (Bornology.cobounded ℂ)
      (𝓝 ((1 + lam₀ * 0)⁻¹)) :=
    (((tendsto_inv₀_cobounded (α := ℂ)).const_mul _).const_add 1).inv₀ (by simp)
  simp only [mul_zero, add_zero, inv_one] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖lam₀‖] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hzlam : z + lam₀ ≠ 0 := add_comm z lam₀ ▸ add_ne_zero_of_norm_lt hz
  field_simp [hz0, hzlam]

private lemma eventually_forall_norm_lt_comap {p : ℕ} (lam : Fin p → ℂ) :
    ∀ᶠ z : ℂ in Filter.comap norm Filter.atTop, ∀ j : Fin p, ‖lam j‖ < ‖z‖ :=
  eventually_all.mpr fun j ↦ Filter.tendsto_comap.eventually_gt_atTop ‖lam j‖

/-- Main two-point Padé correspondence: if $a, b$ solve the $2p \times 2p$ linear system with
$\beta_n = \frac{(-1)^n}{n!} \mu_n$, and the denominator factors over simple roots $-\lambda_j$
with $\mathrm{Re}(\lambda_j) > 0$, then the exponential sum $\phi(x) = \sum c_j e^{-\lambda_j x}$
with partial-fraction weights $c_j = P(-\lambda_j)/Q'(-\lambda_j)$ matches the first $N_1$ moments
$\mu_n$ ($n < N_1$) and the first $N_2$ derivatives at zero $\alpha_l$ ($l < N_2$). -/
theorem expSum_moments_and_derivs_of_twoPointPade {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p)
    {a b c lam : Fin p → ℂ} {α β μ : ℕ → ℂ}
    (hQ : padeDenom b = ∏ j : Fin p, (Polynomial.X + Polynomial.C (lam j)))
    (hlam_inj : Function.Injective lam)
    (hlam_re : ∀ j : Fin p, 0 < (lam j).re)
    (hc : ∀ j : Fin p,
      c j = (padeNum a).eval (-lam j) / (Polynomial.derivative (padeDenom b)).eval (-lam j))
    (hβ : ∀ n : ℕ, β n = (-1 : ℂ) ^ n / (n.factorial : ℂ) * μ n)
    (hsol : (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b) =
      twoPointPadeRhs p N₁ N₂ hN α β) :
    (∀ n : ℕ, n < N₁ →
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ n * expSum c lam x = μ n) ∧
    (∀ l : ℕ, l < N₂ → iteratedDeriv l (expSum c lam) 0 = α l) := by
  have ⟨hEq1, hEq2⟩ := (twoPointPadeMatrix_mulVec_eq_iff hN a b α β).mp hsol
  have hlam_ne : ∀ j : Fin p, lam j ≠ 0 := fun j h ↦
    lt_irrefl 0 ((h ▸ hlam_re j).trans_eq Complex.zero_re)
  have hQ0 : (padeDenom b).eval 0 ≠ 0 := by
    rw [hQ, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlam_ne j
  have hAsymp0 := (twoPointPade_zero_asymp_iff a b β hQ0).mp hEq1
  have hAsympInfty := (twoPointPade_infty_asymp_iff a b α).mp hEq2
  constructor
  · let γ : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * ∑ j : Fin p, c j * (lam j) ^ (-(n + 1 : ℤ))
    have hnear0 : ∀ᶠ z : ℂ in 𝓝 0, ∀ j : Fin p, ‖z‖ < ‖lam j‖ :=
      eventually_all.mpr fun j ↦
        (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.eventually_lt_const
          (by simpa using norm_pos_iff.mpr (hlam_ne j))
    have hexp_rem0 :
        (fun z : ℂ ↦ expSumLaplace c lam z - ∑ n ∈ Finset.range N₁, γ n * z ^ n) =O[𝓝 0]
          (fun z : ℂ ↦ z ^ N₁) := by
      have hterm (j : Fin p) :
          (fun z : ℂ ↦ (-1 : ℂ) ^ N₁ * c j / ((lam j) ^ N₁ * (z + lam j))) =O[𝓝 0]
            (fun _ : ℂ ↦ (1 : ℂ)) :=
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.add continuousAt_const))
          (mul_ne_zero (pow_ne_zero N₁ (hlam_ne j))
            (by simpa using hlam_ne j))).norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℂ)
      have htot : (fun z : ℂ ↦
          ∑ j : Fin p, (-1 : ℂ) ^ N₁ * c j / ((lam j) ^ N₁ * (z + lam j))) =O[𝓝 0]
            (fun _ : ℂ ↦ (1 : ℂ)) := by
        simpa using IsBigO.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
      have hsum_O :
          (fun z : ℂ ↦ z ^ N₁ *
              ∑ j : Fin p, (-1 : ℂ) ^ N₁ * c j / ((lam j) ^ N₁ * (z + lam j))) =O[𝓝 0]
            (fun z : ℂ ↦ z ^ N₁) := by
        simpa only [mul_one] using (isBigO_refl (fun z : ℂ ↦ z ^ N₁) (𝓝 0)).mul htot
      refine hsum_O.congr' ?_ EventuallyEq.rfl
      filter_upwards [hnear0] with z hz
      have hexp_split :
          ∑ n ∈ Finset.range N₁, γ n * z ^ n =
            ∑ j : Fin p, ∑ n ∈ Finset.range N₁, (c j / lam j) * (-z / lam j) ^ n := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [γ, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm _ (z ^ n), geom_term_zero]
      rw [expSumLaplace_def, hexp_split, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzlam := add_ne_zero_of_norm_lt (hz j)
      have h1w : 1 - (-z / lam j) = (z + lam j) / lam j := by field_simp [hlam_ne j]; ring
      have h1w_ne : 1 - (-z / lam j) ≠ 0 := h1w ▸ div_ne_zero hzlam (hlam_ne j)
      have hcj : (c j / lam j) * (1 - (-z / lam j))⁻¹ = c j / (z + lam j) := by
        rw [h1w, inv_div]; field_simp [hlam_ne j, hzlam]
      calc z ^ N₁ * ((-1 : ℂ) ^ N₁ * c j / ((lam j) ^ N₁ * (z + lam j)))
          = (c j / lam j) * ((-z / lam j) ^ N₁ * (1 - (-z / lam j))⁻¹) := by
              rw [h1w, inv_div, div_pow, show -z = (-1 : ℂ) * z by ring, mul_pow]
              field_simp [hlam_ne j, hzlam]
        _ = c j / (z + lam j) - ∑ n ∈ Finset.range N₁, (c j / lam j) * (-z / lam j) ^ n := by
              rw [← inv_one_sub_sub_geom_sum h1w_ne N₁, mul_sub, hcj, Finset.mul_sum]
    have hpade_eq_near0 :
        ∀ᶠ z : ℂ in 𝓝 0, (padeNum a).eval z / (padeDenom b).eval z = expSumLaplace c lam z :=
      hnear0.mono fun z hz ↦
        pade_eq_expSumLaplace hQ hlam_inj hc fun j ↦ add_ne_zero_of_norm_lt (hz j)
    have h1 : (fun z : ℂ ↦ expSumLaplace c lam z - ∑ n ∈ Finset.range N₁, β n * z ^ n) =O[𝓝 0]
        (fun z : ℂ ↦ z ^ N₁) :=
      hAsymp0.congr' (hpade_eq_near0.mono fun z hz ↦ by simp [hz]) EventuallyEq.rfl
    let D : Polynomial ℂ := ∑ n ∈ Finset.range N₁, Polynomial.C (β n - γ n) * Polynomial.X ^ n
    have hD_eval : (fun z : ℂ ↦ D.eval z) =O[𝓝 0] (fun z : ℂ ↦ z ^ N₁) :=
      (hexp_rem0.sub h1).congr' (Eventually.of_forall fun z ↦ by
        simp only [D, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by ring) EventuallyEq.rfl
    have hD_coeff := (poly_isBigO_pow_iff N₁).mp hD_eval
    intro n hn
    have hn0 : D.coeff n = 0 := hD_coeff n hn
    rw [Polynomial.finsetSum_coeff] at hn0
    simp only [Polynomial.coeff_C_mul_X_pow] at hn0
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hn), sub_eq_zero] at hn0
    rw [integral_pow_mul_expSum c lam hlam_re n]
    have hβn : (-1 : ℂ) ^ n * ∑ j : Fin p, c j * (lam j) ^ (-(n + 1 : ℤ)) =
        (-1 : ℂ) ^ n / (n.factorial : ℂ) * μ n := hn0.symm.trans (hβ n)
    have hsign : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hcancel := mul_left_cancel₀ hsign
      (hβn.trans (by ring : (-1 : ℂ) ^ n / (n.factorial : ℂ) * μ n =
        (-1 : ℂ) ^ n * (μ n / (n.factorial : ℂ))))
    rw [hcancel, mul_div_cancel₀ _ hfac]
  · let δ : ℕ → ℂ := fun l ↦ (-1 : ℂ) ^ l * ∑ j : Fin p, c j * (lam j) ^ l
    have hnearInfty := eventually_forall_norm_lt_comap lam
    have hexp_remInfty :
        (fun z : ℂ ↦
            expSumLaplace c lam z - ∑ l ∈ Finset.range N₂, δ l * z ^ (-(l + 1 : ℤ))) =O[
          Filter.comap norm Filter.atTop] (fun z : ℂ ↦ z ^ (-(N₂ + 1 : ℤ))) := by
      have hterm (j : Fin p) :
          (fun z : ℂ ↦ (-1 : ℂ) ^ N₂ * c j * (lam j) ^ N₂ * (z / (z + lam j))) =O[
            Filter.comap norm Filter.atTop] (fun _ : ℂ ↦ (1 : ℂ)) := by
        rw [comap_norm_atTop]
        exact ((tendsto_div_add_cobounded (lam j)).const_mul
          ((-1 : ℂ) ^ N₂ * c j * (lam j) ^ N₂)).norm.isBoundedUnder_le.isBigO_const
          (one_ne_zero' ℂ)
      have htot : (fun z : ℂ ↦
          ∑ j : Fin p, (-1 : ℂ) ^ N₂ * c j * (lam j) ^ N₂ * (z / (z + lam j))) =O[
            Filter.comap norm Filter.atTop] (fun _ : ℂ ↦ (1 : ℂ)) := by
        simpa using IsBigO.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
      have hsum_O :
          (fun z : ℂ ↦ z ^ (-(N₂ + 1 : ℤ)) *
              ∑ j : Fin p, (-1 : ℂ) ^ N₂ * c j * (lam j) ^ N₂ * (z / (z + lam j))) =O[
            Filter.comap norm Filter.atTop] (fun z : ℂ ↦ z ^ (-(N₂ + 1 : ℤ))) := by
        simpa only [mul_one] using
          (isBigO_refl (fun z : ℂ ↦ z ^ (-(N₂ + 1 : ℤ))) (Filter.comap norm Filter.atTop)).mul htot
      refine hsum_O.congr' ?_ EventuallyEq.rfl
      filter_upwards [hnearInfty] with z hz
      have hexp_split :
          ∑ l ∈ Finset.range N₂, δ l * z ^ (-(l + 1 : ℤ)) =
            ∑ j : Fin p, ∑ l ∈ Finset.range N₂, (c j / z) * (-lam j / z) ^ l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [δ, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_comm _ (z ^ (-(l + 1 : ℤ))), geom_term_infty]
      rw [expSumLaplace_def, hexp_split, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg (lam j)).trans_lt (hz j))
      have hzlam : z + lam j ≠ 0 := add_comm z (lam j) ▸ add_ne_zero_of_norm_lt (hz j)
      have h1w : 1 - (-lam j / z) = (z + lam j) / z := by field_simp [hz0]; ring
      have h1w_ne : 1 - (-lam j / z) ≠ 0 := h1w ▸ div_ne_zero hzlam hz0
      have hcj : (c j / z) * (1 - (-lam j / z))⁻¹ = c j / (z + lam j) := by
        rw [h1w, inv_div]; field_simp [hz0, hzlam]
      calc z ^ (-(N₂ + 1 : ℤ)) * ((-1 : ℂ) ^ N₂ * c j * (lam j) ^ N₂ * (z / (z + lam j)))
          = (c j / z) * ((-lam j / z) ^ N₂ * (1 - (-lam j / z))⁻¹) := by
              rw [h1w, inv_div, div_pow, show -lam j = (-1 : ℂ) * lam j by ring, mul_pow, zpow_neg,
                show (N₂ : ℤ) + 1 = ((N₂ + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ']
              field_simp [hz0, hzlam]
        _ = c j / (z + lam j) - ∑ l ∈ Finset.range N₂, (c j / z) * (-lam j / z) ^ l := by
              rw [← inv_one_sub_sub_geom_sum h1w_ne N₂, mul_sub, hcj, Finset.mul_sum]
    have hpade_eq_nearInfty :
        ∀ᶠ z : ℂ in Filter.comap norm Filter.atTop,
          (padeNum a).eval z / (padeDenom b).eval z = expSumLaplace c lam z := by
      filter_upwards [hnearInfty] with z hz
      exact pade_eq_expSumLaplace hQ hlam_inj hc fun j ↦
        add_comm z (lam j) ▸ add_ne_zero_of_norm_lt (hz j)
    have h1 : (fun z : ℂ ↦
        expSumLaplace c lam z - ∑ l ∈ Finset.range N₂, α l * z ^ (-(l + 1 : ℤ))) =O[
          Filter.comap norm Filter.atTop] (fun z : ℂ ↦ z ^ (-(N₂ + 1 : ℤ))) :=
      hAsympInfty.congr' (hpade_eq_nearInfty.mono fun z hz ↦ by simp [hz]) EventuallyEq.rfl
    have hdiff_O :
        (fun z : ℂ ↦ ∑ l ∈ Finset.range N₂, (α l - δ l) * z ^ (-(l + 1 : ℤ))) =O[
          Filter.comap norm Filter.atTop] (fun z : ℂ ↦ z ^ (-(N₂ + 1 : ℤ))) := by
      refine (hexp_remInfty.sub h1).congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    let D : Polynomial ℂ := ∑ l ∈ Finset.range N₂, Polynomial.C (α l - δ l) * Polynomial.X ^ l
    have hD_NE : (fun u : ℂ ↦ u * D.eval u) =O[𝓝[≠] 0] (fun u : ℂ ↦ u * u ^ N₂) := by
      rw [comap_norm_atTop] at hdiff_O
      refine (hdiff_O.comp_tendsto tendsto_inv₀_nhdsNE_zero).congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u _
        simp only [Function.comp_apply, D, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [inv_zpow_neg_succ]; ring
      · filter_upwards [self_mem_nhdsWithin] with u _
        exact inv_zpow_neg_succ u N₂
    have hD_O : (fun u : ℂ ↦ D.eval u) =O[𝓝 0] (fun u : ℂ ↦ u ^ N₂) :=
      (isBigO_nhdsNE_iff_nhds D.continuous.continuousAt
        ((continuous_pow N₂).continuousAt (x := (0 : ℂ)))).mp (isBigO_of_mul_isBigO_nhdsNE hD_NE)
    have hD_coeff := (poly_isBigO_pow_iff N₂).mp hD_O
    intro l hl
    have hl0 : D.coeff l = 0 := hD_coeff l hl
    rw [Polynomial.finsetSum_coeff] at hl0
    simp only [Polynomial.coeff_C_mul_X_pow] at hl0
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hl), sub_eq_zero] at hl0
    rw [iteratedDeriv_expSum_zero]
    exact hl0.symm

/-! ### 4. Remark 1 properties of $\Phi(z) = -\Psi'(z)$ and concrete witness -/

/-- Auxiliary rational function $\Phi(z) = \sum_{j=0}^{p-1} \frac{c_j}{(z + \lambda_j)^2}$
satisfying $\Phi(z) = -\Psi'(z)$. -/
def expSumPhi {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin p, c j / (z + lam j) ^ 2

/-- Definitional equation for `Papers.arxiv_2109_12061.expSumPhi`. -/
theorem expSumPhi_def {p : ℕ} (c lam : Fin p → ℂ) (z : ℂ) :
    expSumPhi c lam z = ∑ j : Fin p, c j / (z + lam j) ^ 2 := rfl

/-- Derivative relation $\Psi'(z) = -\Phi(z)$ whenever $z + \lambda_j \neq 0$ for all $j$. -/
theorem hasDerivAt_expSumLaplace {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : ∀ j : Fin p, z + lam j ≠ 0) :
    HasDerivAt (expSumLaplace c lam) (-expSumPhi c lam z) z := by
  have hsum : HasDerivAt (fun w : ℂ ↦ ∑ j : Fin p, c j / (w + lam j))
      (∑ j : Fin p, -(c j / (z + lam j) ^ 2)) z :=
    HasDerivAt.fun_sum fun j _ ↦ by
      have hden : HasDerivAt (fun w : ℂ ↦ w + lam j) 1 z := (hasDerivAt_id z).add_const (lam j)
      convert (hden.inv (hz j)).const_mul (c j) using 1
      · ext w; simp [div_eq_mul_inv]
      · simp [div_eq_mul_inv]
  rw [funext (expSumLaplace_def c lam), expSumPhi_def, ← Finset.sum_neg_distrib]
  exact hsum

/-- Integral representation $\Phi(z) = \int_0^\infty e^{-zx} x \phi(x)\,dx$ when
$\mathrm{Re}(z + \lambda_j) > 0$ for all $j$. -/
theorem expSumPhi_eq_integral {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : ∀ j : Fin p, 0 < (z + lam j).re) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) * expSum c lam x =
      expSumPhi c lam z := by
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) * expSum c lam x =
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ 1 * expSum c (fun j ↦ z + lam j) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [expSum_def, pow_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← show Complex.exp (-z * (x : ℂ)) * Complex.exp (-lam j * (x : ℂ)) =
        Complex.exp (-(z + lam j) * (x : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]
    ring
  rw [hcongr, integral_pow_mul_expSum c (fun j ↦ z + lam j) hz 1]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, expSumPhi_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -((1 : ℤ) + 1) = -((2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Complex derivative formula $\Phi'(z) = -2 \sum_{j=0}^{p-1} \frac{c_j}{(z + \lambda_j)^3}$
whenever $z + \lambda_j \neq 0$ for all $j$. -/
theorem hasDerivAt_expSumPhi {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : ∀ j : Fin p, z + lam j ≠ 0) :
    HasDerivAt (expSumPhi c lam) (-2 * ∑ j : Fin p, c j / (z + lam j) ^ 3) z := by
  have hsum : HasDerivAt (fun w : ℂ ↦ ∑ j : Fin p, c j / (w + lam j) ^ 2)
      (∑ j : Fin p, -2 * (c j / (z + lam j) ^ 3)) z :=
    HasDerivAt.fun_sum fun j _ ↦ by
      have hden : HasDerivAt (fun w : ℂ ↦ w + lam j) 1 z := (hasDerivAt_id z).add_const (lam j)
      have hpow : HasDerivAt (fun w : ℂ ↦ (w + lam j) ^ 2) (2 * (z + lam j)) z := by
        convert hden.mul hden using 1
        · ext w; dsimp only [Pi.mul_apply]; ring
        · ring
      convert (hpow.inv (pow_ne_zero 2 (hz j))).const_mul (c j) using 1
      · ext w; simp [div_eq_mul_inv]
      · field_simp [hz j]
  rw [funext (expSumPhi_def c lam), Finset.mul_sum]; exact hsum

/-- Integral formula for the derivative of $\Phi$ when $\mathrm{Re}(z + \lambda_j) > 0$ for all $j$:
$\Phi'(z) = -\int_0^\infty e^{-zx} x^2 \phi(x)\,dx$. -/
theorem deriv_expSumPhi_eq_integral {p : ℕ} (c lam : Fin p → ℂ) {z : ℂ}
    (hz : ∀ j : Fin p, 0 < (z + lam j).re) :
    deriv (expSumPhi c lam) z =
      -∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x := by
  rw [(hasDerivAt_expSumPhi c lam fun j h ↦
    lt_irrefl 0 ((h ▸ hz j).trans_eq Complex.zero_re)).deriv]
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x =
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ 2 * expSum c (fun j ↦ z + lam j) x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [expSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← show Complex.exp (-z * (x : ℂ)) * Complex.exp (-lam j * (x : ℂ)) =
          Complex.exp (-(z + lam j) * (x : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]
      ring
  rw [hcongr, integral_pow_mul_expSum c (fun j ↦ z + lam j) hz 2]
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  rw [show ∑ j : Fin p, c j * (z + lam j) ^ (-(2 + 1 : ℤ)) =
      ∑ j : Fin p, c j / (z + lam j) ^ 3 from Finset.sum_congr rfl fun j _ ↦ by
    rw [show -(2 + 1 : ℤ) = -((3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv]]
  ring

/-- Remark 1 Taylor expansion at $0$: under the two-point Padé solution hypotheses, $\Phi(z)$
matches the first $N_1 - 1$ terms of the Taylor series at $z = 0$ determined by $\mu_{k+1}$. -/
theorem expSumPhi_isBigO_zero {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p)
    {a b c lam : Fin p → ℂ} {α β μ : ℕ → ℂ}
    (hQ : padeDenom b = ∏ j : Fin p, (Polynomial.X + Polynomial.C (lam j)))
    (hlam_inj : Function.Injective lam)
    (hlam_re : ∀ j : Fin p, 0 < (lam j).re)
    (hc : ∀ j : Fin p,
      c j = (padeNum a).eval (-lam j) / (Polynomial.derivative (padeDenom b)).eval (-lam j))
    (hβ : ∀ n : ℕ, β n = (-1 : ℂ) ^ n / (n.factorial : ℂ) * μ n)
    (hsol : (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b) =
      twoPointPadeRhs p N₁ N₂ hN α β) :
    (fun z : ℂ ↦ expSumPhi c lam z -
        ∑ k ∈ Finset.range (N₁ - 1), ((-1 : ℂ) ^ k / (k.factorial : ℂ) * μ (k + 1)) * z ^ k) =O[
      𝓝 0] (fun z : ℂ ↦ z ^ (N₁ - 1)) := by
  have ⟨hmom, _⟩ := expSum_moments_and_derivs_of_twoPointPade hN hQ hlam_inj hlam_re hc hβ hsol
  have hlam_ne : ∀ j : Fin p, lam j ≠ 0 := fun j h ↦
    lt_irrefl 0 ((h ▸ hlam_re j).trans_eq Complex.zero_re)
  have hmom' (k : ℕ) (hk : k < N₁ - 1) :
      ((k + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ k * ∑ j : Fin p, c j * (lam j) ^ (-(k + 2 : ℤ)) =
        (-1 : ℂ) ^ k / (k.factorial : ℂ) * μ (k + 1) := by
    have hmk := hmom (k + 1) (by omega)
    rw [integral_pow_mul_expSum c lam hlam_re (k + 1),
      show -(((k + 1 : ℕ) : ℤ) + 1) = -(k + 2 : ℤ) by omega,
      Nat.factorial_succ, Nat.cast_mul] at hmk
    rw [← hmk]
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hfac]
  have hterm (j : Fin p) :
      (fun z : ℂ ↦ c j / (z + lam j) ^ 2 - ∑ k ∈ Finset.range (N₁ - 1),
          (((k + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ k * c j * (lam j) ^ (-(k + 2 : ℤ))) * z ^ k) =O[𝓝 0]
        (fun z : ℂ ↦ z ^ (N₁ - 1)) := by
    let w : ℂ → ℂ := fun z ↦ -z / lam j
    let Rj : ℂ → ℂ := fun z ↦ c j * (-1 : ℂ) ^ (N₁ - 1) / (lam j) ^ (N₁ - 1 + 2) *
      (((N₁ - 1 : ℕ) : ℂ) * (lam j / (z + lam j)) + (lam j / (z + lam j)) ^ 2)
    have hq : ContinuousAt (fun z : ℂ ↦ lam j / (z + lam j)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by simpa using hlam_ne j)
    have hRj_O : Rj =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
      (continuousAt_const.mul ((continuousAt_const.mul hq).add
        (hq.pow 2))).norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℂ)
    have hmul_O : (fun z : ℂ ↦ z ^ (N₁ - 1) * Rj z) =O[𝓝 0] (fun z : ℂ ↦ z ^ (N₁ - 1)) := by
      simpa only [mul_one] using (isBigO_refl (fun z : ℂ ↦ z ^ (N₁ - 1)) (𝓝 0)).mul hRj_O
    refine hmul_O.congr' ?_ EventuallyEq.rfl
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually_ne
      (by simpa using hlam_ne j)] with z hzlam
    have h1w : 1 - w z = (z + lam j) / lam j := by dsimp only [w]; field_simp [hlam_ne j]; ring
    have h1w_ne : 1 - w z ≠ 0 := h1w ▸ div_ne_zero hzlam (hlam_ne j)
    have h1w_inv : (1 - w z)⁻¹ = lam j / (z + lam j) := by rw [h1w, inv_div]
    have hterm_eq : ∑ k ∈ Finset.range (N₁ - 1),
          (((k + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ k * c j * (lam j) ^ (-(k + 2 : ℤ))) * z ^ k =
        (c j / (lam j) ^ 2) * ∑ k ∈ Finset.range (N₁ - 1), ((k + 1 : ℕ) : ℂ) * w z ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [w]; rw [div_pow, show -z = (-1 : ℂ) * z by ring, mul_pow, zpow_neg,
        show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega, zpow_natCast,
        show k + 2 = 2 + k by omega, pow_add, mul_inv]; ring
    have hmain : c j / (z + lam j) ^ 2 = (c j / (lam j) ^ 2) * (1 - w z)⁻¹ ^ 2 := by
      rw [h1w_inv]; field_simp [hlam_ne j, hzlam]
    have hw_pow : w z ^ (N₁ - 1) = (-1 : ℂ) ^ (N₁ - 1) * z ^ (N₁ - 1) / (lam j) ^ (N₁ - 1) := by
      dsimp only [w]; rw [div_pow, show -z = (-1 : ℂ) * z by ring, mul_pow]
    rw [hmain, hterm_eq, ← mul_sub, inv_one_sub_sq_sub_sum h1w_ne (N₁ - 1), h1w_inv, hw_pow]
    dsimp only [Rj]; rw [pow_add (lam j) (N₁ - 1) 2]; field_simp [hlam_ne j]
  refine (IsBigO.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).congr'
    (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  rw [Finset.sum_apply, Finset.sum_sub_distrib, ← expSumPhi_def]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← hmom' k (Finset.mem_range.mp hk)]
  simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Remark 1 asymptotic expansion at $\infty$: under the two-point Padé solution hypotheses,
$\Phi(z)$ matches the first $N_2 + 1$ asymptotic terms at $z = \infty$ (starting at $0 \cdot z^{-1}$
followed by $(m + 1) \alpha_m z^{-(m+2)}$ for $m < N_2$). -/
theorem expSumPhi_isBigO_infty {p N₁ N₂ : ℕ} (hN : N₁ + N₂ = 2 * p)
    {a b c lam : Fin p → ℂ} {α β μ : ℕ → ℂ}
    (hQ : padeDenom b = ∏ j : Fin p, (Polynomial.X + Polynomial.C (lam j)))
    (hlam_inj : Function.Injective lam)
    (hlam_re : ∀ j : Fin p, 0 < (lam j).re)
    (hc : ∀ j : Fin p,
      c j = (padeNum a).eval (-lam j) / (Polynomial.derivative (padeDenom b)).eval (-lam j))
    (hβ : ∀ n : ℕ, β n = (-1 : ℂ) ^ n / (n.factorial : ℂ) * μ n)
    (hsol : (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b) =
      twoPointPadeRhs p N₁ N₂ hN α β) :
    (fun z : ℂ ↦ expSumPhi c lam z -
        ∑ m ∈ Finset.range N₂, ((m + 1 : ℕ) : ℂ) * α m * z ^ (-(m + 2 : ℤ))) =O[
      Filter.comap norm Filter.atTop] (fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ))) := by
  have ⟨_, hder⟩ := expSum_moments_and_derivs_of_twoPointPade hN hQ hlam_inj hlam_re hc hβ hsol
  have hder' (m : ℕ) (hm : m < N₂) :
      ((m + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m * ∑ j : Fin p, c j * (lam j) ^ m =
        ((m + 1 : ℕ) : ℂ) * α m := by
    have hdm := hder m hm; rw [iteratedDeriv_expSum_zero] at hdm; rw [mul_assoc, hdm]
  have hnearInfty := eventually_forall_norm_lt_comap lam
  have hterm (j : Fin p) :
      (fun z : ℂ ↦ c j / (z + lam j) ^ 2 - ∑ m ∈ Finset.range N₂,
          (((m + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m * c j * (lam j) ^ m) * z ^ (-(m + 2 : ℤ))) =O[
        Filter.comap norm Filter.atTop] (fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ))) := by
    let w : ℂ → ℂ := fun z ↦ -lam j / z
    let Rj : ℂ → ℂ := fun z ↦ c j * (-1 : ℂ) ^ N₂ * (lam j) ^ N₂ *
      ((N₂ : ℂ) * (z / (z + lam j)) + (z / (z + lam j)) ^ 2)
    have hRj_O : Rj =O[Filter.comap norm Filter.atTop] (fun _ : ℂ ↦ (1 : ℂ)) := by
      rw [comap_norm_atTop]
      have hlim_q := tendsto_div_add_cobounded (lam j)
      exact (((hlim_q.const_mul (N₂ : ℂ)).add (hlim_q.pow 2)).const_mul
        _).norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℂ)
    have hmul_O :
        (fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ)) * Rj z) =O[Filter.comap norm Filter.atTop]
          (fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ))) := by
      simpa only [mul_one] using
        (isBigO_refl (fun z : ℂ ↦ z ^ (-(N₂ + 2 : ℤ))) (Filter.comap norm Filter.atTop)).mul hRj_O
    refine hmul_O.congr' ?_ EventuallyEq.rfl
    filter_upwards [hnearInfty] with z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg (lam j)).trans_lt (hz j))
    have hzlam : z + lam j ≠ 0 := add_comm z (lam j) ▸ add_ne_zero_of_norm_lt (hz j)
    have h1w : 1 - w z = (z + lam j) / z := by dsimp only [w]; field_simp [hz0]; ring
    have h1w_ne : 1 - w z ≠ 0 := h1w ▸ div_ne_zero hzlam hz0
    have h1w_inv : (1 - w z)⁻¹ = z / (z + lam j) := by rw [h1w, inv_div]
    have hterm_eq : ∑ m ∈ Finset.range N₂,
          (((m + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m * c j * (lam j) ^ m) * z ^ (-(m + 2 : ℤ)) =
        (c j / z ^ 2) * ∑ m ∈ Finset.range N₂, ((m + 1 : ℕ) : ℂ) * w z ^ m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [w]; rw [div_pow, show -lam j = (-1 : ℂ) * lam j by ring, mul_pow, zpow_neg,
        show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by omega, zpow_natCast,
        show m + 2 = 2 + m by omega, pow_add, mul_inv]; ring
    have hmain : c j / (z + lam j) ^ 2 = (c j / z ^ 2) * (1 - w z)⁻¹ ^ 2 := by
      rw [h1w_inv]; field_simp [hz0, hzlam]
    have hw_pow : w z ^ N₂ = (-1 : ℂ) ^ N₂ * (lam j) ^ N₂ / z ^ N₂ := by
      dsimp only [w]; rw [div_pow, show -lam j = (-1 : ℂ) * lam j by ring, mul_pow]
    rw [hmain, hterm_eq, ← mul_sub, inv_one_sub_sq_sub_sum h1w_ne N₂, h1w_inv, hw_pow]
    dsimp only [Rj]; rw [zpow_neg, show (N₂ : ℤ) + 2 = ((N₂ + 2 : ℕ) : ℤ) by omega, zpow_natCast,
      show N₂ + 2 = 2 + N₂ by omega, pow_add, mul_inv]; ring
  refine (IsBigO.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).congr'
    (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  rw [Finset.sum_apply, Finset.sum_sub_distrib, ← expSumPhi_def]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← hder' m (Finset.mem_range.mp hm)]
  simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Concrete intended-domain non-vacuity witness for the two-point Padé theory at $p = 1$,
$N_1 = 1$, $N_2 = 1$, $c = ![1]$, $\lambda = ![1]$, $a = ![1]$, $b = ![1]$. -/
theorem twoPointPade_witness_fin_one :
    let p := 1; let N₁ := 1; let N₂ := 1; let hN : N₁ + N₂ = 2 * p := rfl
    let c : Fin 1 → ℂ := ![1]; let lam : Fin 1 → ℂ := ![1]
    let a : Fin 1 → ℂ := ![1]; let b : Fin 1 → ℂ := ![1]
    let α : ℕ → ℂ := fun _ ↦ 1; let μ : ℕ → ℂ := fun _ ↦ 1
    let β : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n / (n.factorial : ℂ) * μ n
    (padeDenom b = ∏ j : Fin 1, (Polynomial.X + Polynomial.C (lam j))) ∧
      Function.Injective lam ∧ (∀ j : Fin 1, 0 < (lam j).re) ∧
      (∀ j : Fin 1,
        c j = (padeNum a).eval (-lam j) / (Polynomial.derivative (padeDenom b)).eval (-lam j)) ∧
      (padeDenom b).eval 0 ≠ 0 ∧
      (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b) =
        twoPointPadeRhs p N₁ N₂ hN α β ∧
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ 0 * expSum c lam x = μ 0) ∧
      (iteratedDeriv 0 (expSum c lam) 0 = α 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(0 : ℂ) * (x : ℂ)) * expSum c lam x =
        expSumLaplace c lam 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(0 : ℂ) * (x : ℂ)) * (x : ℂ) * expSum c lam x =
        expSumPhi c lam 0) ∧
      (deriv (expSumPhi c lam) 0 = -∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-(0 : ℂ) * (x : ℂ)) * (x : ℂ) ^ 2 * expSum c lam x) := by
  intro p N₁ N₂ hN c lam a b α μ β
  have hQ : padeDenom b = ∏ j : Fin 1, (Polynomial.X + Polynomial.C (lam j)) := by
    simp [padeDenom_def, b, lam]
  have hinj : Function.Injective lam := fun i j _ ↦ Subsingleton.elim i j
  have hre : ∀ j : Fin 1, 0 < (lam j).re := fun j ↦ by fin_cases j; simp [lam]
  have hc : ∀ j : Fin 1,
      c j = (padeNum a).eval (-lam j) / (Polynomial.derivative (padeDenom b)).eval (-lam j) := by
    intro j; fin_cases j; simp [c, a, lam, hQ, eval_padeNum]
  have hsol : (twoPointPadeMatrix p N₁ N₂ hN α β).mulVec (twoPointPadeVec a b) =
      twoPointPadeRhs p N₁ N₂ hN α β := by
    rw [twoPointPadeMatrix_mulVec_eq_iff]
    exact ⟨fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; simp [a, b, β, μ],
      fun l hl ↦ by rw [Nat.lt_one_iff.mp hl]; simp [a, α]⟩
  have hmom_der := expSum_moments_and_derivs_of_twoPointPade hN hQ hinj hre hc (fun _ ↦ rfl) hsol
  have hz0 : ∀ j : Fin 1, 0 < ((0 : ℂ) + lam j).re := fun j ↦ by simpa only [zero_add] using hre j
  exact ⟨hQ, hinj, hre, hc, by simp [hQ, lam], hsol, hmom_der.1 0 (by omega),
    hmom_der.2 0 (by omega), integral_exp_neg_mul_expSum c lam hz0, expSumPhi_eq_integral c lam hz0,
    deriv_expSumPhi_eq_integral c lam hz0⟩

end Papers.arxiv_2109_12061

end
