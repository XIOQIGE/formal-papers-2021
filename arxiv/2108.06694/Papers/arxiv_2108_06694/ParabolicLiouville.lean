module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mania and R. Tevzadze, "Martingale
   Transformations of Brownian Motion with Application to Functional Equations",
   arXiv:2108.06694v1, https://arxiv.org/abs/2108.06694. Original paper copyright (c) 2021
   M. Mania and R. Tevzadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2108_06694.GaussianHeat
public import Papers.arxiv_2108_06694.HeatPolynomial

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Parabolic Liouville Theorem, Heat-Polynomial Coefficient ODEs, and Exponential Mixtures

This module develops three components of M. Mania and R. Tevzadze,
*Martingale Transformations of Brownian Motion with Application to Functional Equations*
(`arXiv:2108.06694v1`):

1. **Parabolic Liouville theorem for backward heat convolutions**: any spatially smooth
   $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfying
   $u(t, x) = \mathrm{backwardHeatConv}\,(u(t + r))\,r\,x$ ($t > 0$, $r > 0$) and
   $(\partial_x u(t, x))^2 \le C (1 + t + x^2)^m$ has vanishing $(m + 2)$-nd spatial derivative on
   $(0, \infty) \times \mathbb{R}$ and coincides on $(0, \infty) \times \mathbb{R}$ with a
   backward heat polynomial of degree at most $m + 1$.
2. **Coefficient ODE system for backward heat polynomials**: for differentiable coefficients
   $a_0, \dots, a_n : \mathbb{R} \to \mathbb{R}$, $f(t, x) = \sum_{k=0}^n a_k(t) x^{n - k}$ solves
   $\partial_t f + \frac{1}{2} \partial_{xx} f = 0$ iff $a_0' = 0$, $a_1' = 0$ ($1 \le n$), and
   $a_k'(t) = -\frac{(n - k + 2)(n - k + 1)}{2} a_{k - 2}(t)$ ($2 \le k \le n$).
3. **Exponential martingale mixtures**: for any Borel probability measure $\nu$ on $\mathbb{R}$,
   $f_\nu(t, x) = \int_{\mathbb{R}} e^{\sigma x - \frac{\sigma^2}{2} t}\,d\nu(\sigma)$ is strictly
   positive and jointly continuous on $(0, \infty) \times \mathbb{R}$, has unit expectation and is
   an $\mathcal{F}$-martingale along any filtered pre-Brownian motion $W$, yet need not equal
   $P(t, x) + c(t)$ for any backward heat polynomial $P$.

## Main declarations

* `Papers.arxiv_2108_06694.iteratedDeriv_eq_zero_of_backwardHeat_of_sq_deriv_le`,
  `exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_sq_deriv_le`,
  `eq_sum_scaledHermite_of_backwardHeat_of_sq_deriv_le`.
* `Papers.arxiv_2108_06694.backwardHeat_sum_pow_iff_deriv_coeff`,
  `deriv_coeff_of_backwardHeat_sum_pow`,
  `coeff_eq_integral_of_backwardHeat_sum_pow`,
  `backwardHeat_sum_pow_degree_three_odd_index_counterexample`.
* `Papers.arxiv_2108_06694.expMartingaleMixture`, `expMartingaleMixture_def`,
  `expMartingaleMixture_apply`, `integrable_exp_quad_of_pos`, `expMartingaleMixture_zero_zero`,
  `expMartingaleMixture_pos_of_pos`, `continuousOn_uncurry_expMartingaleMixture`,
  `integrable_expMartingaleMixture_eval`,
  `integral_expMartingaleMixture_eval`, `martingale_expMartingaleMixture`,
  `martingale_expMartingaleMixture_sub_integral`,
  `exists_expMartingaleMixture_not_isHeatPolynomial`.

## Source correspondence

* `main.tex` (`arXiv:2108.06694v1`):
  * Section 4 (Theorem 5, Eqs. (45)–(46), lines 782–785; Remark 4, lines 808–812):
    `iteratedDeriv_eq_zero_of_backwardHeat_of_sq_deriv_le`,
    `exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_sq_deriv_le`,
    `eq_sum_scaledHermite_of_backwardHeat_of_sq_deriv_le`.
  * Section 4, Remark 3 (lines 803–805): `expMartingaleMixture`, `expMartingaleMixture_def`,
    `expMartingaleMixture_apply`, `integrable_exp_quad_of_pos`, `expMartingaleMixture_zero_zero`,
    `expMartingaleMixture_pos_of_pos`, `continuousOn_uncurry_expMartingaleMixture`,
    `integrable_expMartingaleMixture_eval`,
    `integral_expMartingaleMixture_eval`,
    `martingale_expMartingaleMixture`,
    `martingale_expMartingaleMixture_sub_integral`,
    `exists_expMartingaleMixture_not_isHeatPolynomial`.
  * Appendix (lines 1034–1057): `backwardHeat_sum_pow_iff_deriv_coeff`,
    `deriv_coeff_of_backwardHeat_sum_pow`, `coeff_eq_integral_of_backwardHeat_sum_pow`,
    `backwardHeat_sum_pow_degree_three_odd_index_counterexample`.

## Formalization notes

* Statement discrepancy in the Appendix (`main.tex`, `arXiv:2108.06694v1`, lines 1037 and 1044):
  for $f(t, x) = \sum_{k=0}^n a_k(t) x^{n - k}$, the odd-index equations are printed as
  $a_{2j + 1}'(t) = -\frac{(n - 2j + 3)(n - 2j + 2)}{2} a_{2j - 1}(t)$ with index range
  $0 < 2j + 1 \le n$ on line 1037 (which over-includes $j = 0$, where $a_{2j - 1} = a_{-1}$,
  tightened to $1 < 2j + 1 \le n$ in the integrated display on line 1044). Since $a_{2j - 1}(t)$
  multiplies $x^{n - 2j + 1}$, differentiating twice in $x$ brings down $(n - 2j + 1)(n - 2j)$,
  yielding $a_k'(t) = -\frac{(n - k + 2)(n - k + 1)}{2} a_{k - 2}(t)$ for all $2 \le k \le n$
  (matching $a_3'(t) = -a_1(t)$ on line 1053; see
  `Papers.arxiv_2108_06694.backwardHeat_sum_pow_degree_three_odd_index_counterexample`, which
  exhibits the backward-heat solution $f(t, x) = x^2 - t$ with $a_1 = 1$, $a_3(t) = -t$, and
  $a_3'(0) = -1 \ne -6$).
-/
public section
noncomputable section
open Filter MeasureTheory Polynomial ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2108_06694
/-! ### 1. Parabolic Liouville Theorem for Backward Heat Convolutions -/
section ParabolicLiouville
private lemma sq_le_add_sq_of_mem_uIcc {x y w : ℝ} (hw : w ∈ uIcc x y) :
    w ^ 2 ≤ x ^ 2 + y ^ 2 := by
  rw [mem_uIcc] at hw
  rcases hw with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases le_or_gt 0 w <;> nlinarith [sq_nonneg x, sq_nonneg y]
private lemma abs_deriv_le_of_sq_deriv_le {f : ℝ → ℝ} {C B : ℝ} {m : ℕ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hsq : ∀ w : ℝ, (deriv f w) ^ 2 ≤ C * (1 + B + w ^ 2) ^ m)
    (w : ℝ) : |deriv f w| ≤ √C * (1 + B + w ^ 2) ^ ((m : ℝ) / 2) := by
  have hbase : 0 ≤ 1 + B + w ^ 2 := by nlinarith [sq_nonneg w]
  have hrhs_nn : 0 ≤ √C * (1 + B + w ^ 2) ^ ((m : ℝ) / 2) :=
    mul_nonneg (Real.sqrt_nonneg C) (Real.rpow_nonneg hbase _)
  have hrhs_sq : (√C * (1 + B + w ^ 2) ^ ((m : ℝ) / 2)) ^ 2 = C * (1 + B + w ^ 2) ^ m := by
    rw [mul_pow, Real.sq_sqrt hC, ← Real.rpow_two ((1 + B + w ^ 2) ^ ((m : ℝ) / 2)),
      ← Real.rpow_mul hbase, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hle : |deriv f w| ^ 2 ≤ (√C * (1 + B + w ^ 2) ^ ((m : ℝ) / 2)) ^ 2 := by
    rw [sq_abs, hrhs_sq]; exact hsq w
  nlinarith [abs_nonneg (deriv f w)]
private lemma abs_sub_le_of_sq_deriv_le {f : ℝ → ℝ} {C s : ℝ} {m : ℕ}
    (hf : Differentiable ℝ f) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hsq : ∀ w : ℝ, (deriv f w) ^ 2 ≤ C * (1 + s + w ^ 2) ^ m) (x y : ℝ) :
    |f y - f x| ≤ √C * (1 + s + x ^ 2 + y ^ 2) ^ ((m : ℝ) / 2) * |y - x| := by
  have hbound : ∀ w ∈ uIcc x y, ‖deriv f w‖ ≤ √C * (1 + s + x ^ 2 + y ^ 2) ^ ((m : ℝ) / 2) :=
    fun w hw ↦ by
      rw [Real.norm_eq_abs]; exact (abs_deriv_le_of_sq_deriv_le hC hs hsq w).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by nlinarith [sq_nonneg w])
          (by linarith [sq_le_add_sq_of_mem_uIcc hw]) (by positivity)) (Real.sqrt_nonneg C))
  simpa only [Real.norm_eq_abs] using (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ hf w) hbound left_mem_uIcc right_mem_uIcc

private lemma integrable_gaussianReal_of_le_one_add_sq_pow {g : ℝ → ℝ} (hg : Continuous g)
    (v : ℝ≥0) {A B : ℝ} (hB : 0 ≤ B) (d : ℕ)
    (hbd : ∀ y : ℝ, |g y| ≤ A + B * (1 + y ^ 2) ^ d) :
    Integrable g (gaussianReal 0 v) := by
  have hpow_int : Integrable (fun y : ℝ ↦ |y| ^ (2 * d)) (gaussianReal 0 v) := by
    rcases eq_or_ne (2 * d) 0 with h0 | hk
    · simpa only [h0, pow_zero] using integrable_const (1 : ℝ)
    · simpa only [id_eq, Real.norm_eq_abs] using
        (memLp_id_gaussianReal' (μ := 0) (v := v) ((2 * d : ℕ) : ℝ≥0)
          ENNReal.coe_ne_top).integrable_norm_pow hk
  have hdom : Integrable (fun y : ℝ ↦ A + B * (2 : ℝ) ^ d * (1 + |y| ^ (2 * d)))
      (gaussianReal 0 v) :=
    (integrable_const A).add (((integrable_const (1 : ℝ)).add hpow_int).const_mul _)
  refine hdom.mono' hg.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : (1 + y ^ 2) ^ d ≤ (2 : ℝ) ^ d * (1 + |y| ^ (2 * d)) := by
    rcases le_or_gt |y| 1 with hy | hy
    · have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
      calc (1 + y ^ 2) ^ d ≤ (2 : ℝ) ^ d * 1 := by
            simpa using pow_le_pow_left₀ (by positivity) (by linarith) d
        _ ≤ (2 : ℝ) ^ d * (1 + |y| ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have hy2 : 1 ≤ y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
      calc (1 + y ^ 2) ^ d ≤ (2 * y ^ 2) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = (2 : ℝ) ^ d * |y| ^ (2 * d) := by rw [mul_pow, pow_mul, ← sq_abs]
        _ ≤ (2 : ℝ) ^ d * (1 + |y| ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact (hbd y).trans (by linarith [mul_le_mul_of_nonneg_left h1 hB])

private lemma integrable_u_gaussianReal_of_sq_deriv_le {f : ℝ → ℝ} {C s : ℝ} {m : ℕ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hsq : ∀ w : ℝ, (deriv f w) ^ 2 ≤ C * (1 + s + w ^ 2) ^ m) (T : ℝ≥0) :
    Integrable f (gaussianReal 0 T) := by
  refine integrable_gaussianReal_of_le_one_add_sq_pow hf.continuous T (A := |f 0|)
    (B := √C * (1 + s) ^ m) (by positivity) (m + 1) fun y ↦ ?_
  have hinc := abs_sub_le_of_sq_deriv_le (hf.differentiable (by simp)) hC hs hsq 0 y
  simp only [sq, zero_mul, add_zero, sub_zero] at hinc
  have h1 : (1 + s + y * y) ^ ((m : ℝ) / 2) ≤ (1 + s + y ^ 2) ^ m := by
    rw [← sq, ← Real.rpow_natCast (1 + s + y ^ 2) m]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg y])
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h2 : (1 + s + y ^ 2) ^ m * |y| ≤ (1 + s) ^ m * (1 + y ^ 2) ^ (m + 1) := by
    have hs1 : 1 + s + y ^ 2 ≤ (1 + s) * (1 + y ^ 2) := by nlinarith [sq_nonneg y]
    have hy1 : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    calc (1 + s + y ^ 2) ^ m * |y|
        ≤ ((1 + s) * (1 + y ^ 2)) ^ m * (1 + y ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hs1 m) hy1 (abs_nonneg y) (by positivity)
      _ = (1 + s) ^ m * (1 + y ^ 2) ^ (m + 1) := by rw [mul_pow, pow_succ]; ring
  have habs : |f y| ≤ |f 0| + |f y - f 0| := by
    simpa only [add_sub_cancel] using abs_add_le (f 0) (f y - f 0)
  have h3 : (1 + s + y * y) ^ ((m : ℝ) / 2) * |y| ≤ (1 + s) ^ m * (1 + y ^ 2) ^ (m + 1) :=
    (mul_le_mul_of_nonneg_right h1 (abs_nonneg y)).trans h2
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg C)
  linarith

private lemma integral_affine_scale {r : ℝ} (hr : 0 < r) (x : ℝ) (h : ℝ → ℝ) :
    ∫ y : ℝ, h y = √r * ∫ q : ℝ, h (x + √r * q) := by
  have hsr_pos : 0 < √r := Real.sqrt_pos.mpr hr
  have hscale := Measure.integral_comp_mul_left (fun w : ℝ ↦ h (x + w)) (√r)
  rw [smul_eq_mul, abs_inv, abs_of_pos hsr_pos] at hscale
  rw [(integral_add_left_eq_self (fun y ↦ h y) x).symm, hscale, ← mul_assoc,
    mul_inv_cancel₀ hsr_pos.ne', one_mul]

private lemma sqrt_mul_gaussianPDFReal_scale {r : ℝ} (hr : 0 < r) (x q : ℝ) :
    √r * gaussianPDFReal x r.toNNReal (x + √r * q) = gaussianPDFReal 0 1 q := by
  have hsr_pos : 0 < √r := Real.sqrt_pos.mpr hr
  rw [congrFun (gaussianPDFReal_def x r.toNNReal) (x + √r * q), Real.coe_toNNReal r hr.le,
    congrFun (gaussianPDFReal_def 0 1) q]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp : -(x + √r * q - x) ^ 2 / (2 * r) = -q ^ 2 / 2 := by
    rw [show x + √r * q - x = √r * q by ring, mul_pow, Real.sq_sqrt hr.le]; field_simp [hr.ne']
  rw [hexp, Real.sqrt_mul (by positivity) r, mul_inv]
  field_simp [hsr_pos.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']

private lemma integrable_hermite_poly_majorant (m : ℕ) (K : ℝ) :
    Integrable (fun q : ℝ ↦ K * |Polynomial.aeval q (Polynomial.hermite (m + 2))| * |q| *
      (2 + 2 * q ^ 2) ^ m * gaussianPDFReal 0 1 q) volume := by
  let ψ : ℝ → ℝ := fun q ↦
    K * |Polynomial.aeval q (Polynomial.hermite (m + 2))| * |q| * (2 + 2 * q ^ 2) ^ m
  have hψ_cont : Continuous ψ := (((continuous_const.mul
    (Polynomial.hermite (m + 2)).differentiable_aeval.continuous.abs).mul continuous_abs).mul
    ((continuous_const.add (continuous_const.mul (continuous_pow 2))).pow m))
  let Hsum : ℝ := ∑ j ∈ Finset.range (m + 3), |((Polynomial.hermite (m + 2)).coeff j : ℝ)|
  have hHsum_nn : 0 ≤ Hsum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hInt : Integrable ψ (gaussianReal 0 2) := by
    refine integrable_gaussianReal_of_le_one_add_sq_pow hψ_cont 2 (A := 0)
      (B := |K| * Hsum * (2 : ℝ) ^ m) (by positivity) (2 * m + 3) fun q ↦ ?_
    dsimp [ψ]; rw [zero_add, abs_mul, abs_mul, abs_mul, abs_abs, abs_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 + 2 * q ^ 2) ^ m)]
    have hbase : 1 ≤ 1 + q ^ 2 := le_add_of_nonneg_right (sq_nonneg q)
    have hq1 : |q| ≤ 1 + q ^ 2 := by nlinarith [sq_nonneg (|q| - 1), sq_abs q]
    have hH_le : |Polynomial.aeval q (Polynomial.hermite (m + 2))| ≤
        Hsum * (1 + q ^ 2) ^ (m + 2) := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_hermite, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj; simp only [Algebra.smul_def, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (abs_nonneg q) hq1 j).trans (pow_le_pow_right₀ hbase (by omega)))
        (abs_nonneg _)
    calc |K| * |Polynomial.aeval q (Polynomial.hermite (m + 2))| * |q| * (2 + 2 * q ^ 2) ^ m
        ≤ |K| * (Hsum * (1 + q ^ 2) ^ (m + 2)) * (1 + q ^ 2) *
            ((2 : ℝ) ^ m * (1 + q ^ 2) ^ m) := by
          rw [show 2 + 2 * q ^ 2 = 2 * (1 + q ^ 2) by ring, mul_pow]; gcongr
      _ = |K| * Hsum * (2 : ℝ) ^ m * (1 + q ^ 2) ^ (2 * m + 3) := by
          rw [show 2 * m + 3 = m + 2 + 1 + m by omega, pow_add, pow_succ]; ring
  have hpdf := integrable_gaussianPDFReal_mul_of_integrable_gaussianReal
    (T := 2) (by norm_num) hψ_cont.measurable hInt (t := 1) zero_lt_one (by norm_num) 0
  rw [show Real.toNNReal (((2 : ℝ≥0) : ℝ) - 1) = 1 by norm_num] at hpdf
  exact hpdf.congr (Eventually.of_forall fun q ↦ by dsimp [ψ]; ring)

private lemma iteratedDeriv_succ_sub_const (k : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv (k + 1) (fun z ↦ f z - c) x = iteratedDeriv (k + 1) f x := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ',
    show deriv (fun z ↦ f z - c) = deriv f from funext fun _ ↦ deriv_sub_const c]

private lemma iteratedDeriv_eq_scaled_increment_integral (m : ℕ) {u : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (h_semigroup : ∀ t > 0, ∀ r > 0, ∀ x : ℝ, u t x = backwardHeatConv (u (t + r)) r x)
    (h_grad : ∀ t > 0, ∀ x : ℝ, (deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : ℝ) :
    iteratedDeriv (m + 2) (u t) x =
      ∫ q : ℝ, (√r)⁻¹ ^ (m + 2) * Polynomial.aeval q (Polynomial.hermite (m + 2)) *
        gaussianPDFReal 0 1 q * (u (t + r) (x + √r * q) - u (t + r) x) := by
  have htr : 0 < t + r := by linarith
  let T : ℝ≥0 := (t + r).toNNReal
  have hT_coe : (T : ℝ) = t + r := Real.coe_toNNReal (t + r) htr.le
  have hT_pos : 0 < T := NNReal.coe_pos.mp (hT_coe.symm ▸ htr)
  have htT : t < (T : ℝ) := by linarith
  have hTt : (T : ℝ) - t = r := by linarith
  have hu_meas : Measurable (u (t + r)) := (h_smooth (t + r) htr).continuous.measurable
  have hu_int : Integrable (u (t + r)) (gaussianReal 0 T) :=
    integrable_u_gaussianReal_of_sq_deriv_le (h_smooth (t + r) htr) hC htr.le
      (h_grad (t + r) htr) T
  let g : ℝ → ℝ := fun y ↦ u (t + r) y - u (t + r) x
  have hg_meas : Measurable g := hu_meas.sub measurable_const
  have hg_int : Integrable g (gaussianReal 0 T) := hu_int.sub (integrable_const (u (t + r) x))
  have hconv_eq : (fun z : ℝ ↦ backwardHeatConv g ((T : ℝ) - t) z) =
      fun z : ℝ ↦ u t z - u (t + r) x := by
    ext z
    have hz1 := integrable_gaussianPDFReal_mul_of_integrable_gaussianReal hT_pos hu_meas hu_int
      ht htT z
    rw [backwardHeatConv_apply]; simp_rw [g, mul_sub]
    rw [integral_sub hz1 ((integrable_gaussianPDFReal z _).mul_const _), integral_mul_const, hTt,
      integral_gaussianPDFReal_eq_one z (Real.toNNReal_pos.mpr hr).ne', one_mul,
      ← backwardHeatConv_apply, ← h_semigroup t ht r hr z]
  have hid := iteratedDeriv_backwardHeatConv_space hT_pos hg_meas hg_int ht htT (m + 2) x
  rw [hconv_eq, iteratedDeriv_succ_sub_const (m + 1) (u t) (u (t + r) x) x, hTt] at hid
  rw [hid, integral_affine_scale hr x, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only [g]
  have hsr_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  rw [iteratedDeriv_gaussianPDFReal_mean hr (m + 2) x (x + √r * q),
    show (x + √r * q - x) / √r = q by field_simp [hsr_ne]; ring,
    ← sqrt_mul_gaussianPDFReal_scale hr x q]
  ring

/-- **Parabolic Liouville vanishing-derivative theorem**: if `u : ℝ → ℝ → ℝ` on `(0, ∞) × ℝ` is
spatially smooth, satisfies `u t x = backwardHeatConv (u (t + r)) r x` for all `t > 0`, `r > 0`,
and obeys `(deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m`, then `iteratedDeriv (m + 2) (u t) = 0`
for every `t > 0`. -/
theorem iteratedDeriv_eq_zero_of_backwardHeat_of_sq_deriv_le (m : ℕ) {u : ℝ → ℝ → ℝ} {C : ℝ}
    (h_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (h_semigroup : ∀ t > 0, ∀ r > 0, ∀ x : ℝ, u t x = backwardHeatConv (u (t + r)) r x)
    (h_grad : ∀ t > 0, ∀ x : ℝ, (deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m) :
    ∀ t > 0, iteratedDeriv (m + 2) (u t) = 0 := by
  have hC : 0 ≤ C := by
    have h10 := h_grad 1 zero_lt_one 0
    have hpow : (0 : ℝ) < (1 + 1 + (0 : ℝ) ^ 2) ^ m := by positivity
    by_contra! hneg; nlinarith [sq_nonneg (deriv (u 1) 0), mul_neg_of_neg_of_pos hneg hpow]
  intro t ht; ext x; rw [Pi.zero_apply]
  let Φ : ℝ → ℝ := fun q ↦
    √C * |Polynomial.aeval q (Polynomial.hermite (m + 2))| * |q| *
      (2 + 2 * q ^ 2) ^ m * gaussianPDFReal 0 1 q
  have hΦ_int : Integrable Φ volume := integrable_hermite_poly_majorant m √C
  have hbound_atTop : ∀ᶠ r : ℝ in atTop,
      |iteratedDeriv (m + 2) (u t) x| ≤ (√r)⁻¹ * ∫ q : ℝ, Φ q := by
    filter_upwards [eventually_ge_atTop (max 1 (1 + t + 3 * x ^ 2))] with r hr_ge
    have hr : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr_ge)
    have hr_xt : 1 + t + 3 * x ^ 2 ≤ r := (le_max_right _ _).trans hr_ge
    have htr : 0 < t + r := by linarith
    have hsr_pos : 0 < √r := Real.sqrt_pos.mpr hr
    let H : ℝ → ℝ := fun q ↦
      (√r)⁻¹ ^ (m + 2) * Polynomial.aeval q (Polynomial.hermite (m + 2)) *
        gaussianPDFReal 0 1 q * (u (t + r) (x + √r * q) - u (t + r) x)
    have hH_meas : AEStronglyMeasurable H volume :=
      ((((continuous_const.mul
        (Polynomial.hermite (m + 2)).differentiable_aeval.continuous).measurable.mul
        (measurable_gaussianPDFReal 0 1)).mul
        ((((h_smooth (t + r) htr).continuous.comp
          (continuous_const.add (continuous_const.mul continuous_id))).sub
          continuous_const).measurable))).aestronglyMeasurable
    have hH_le : ∀ q : ℝ, ‖H q‖ ≤ (√r)⁻¹ * Φ q := fun q ↦ by
      rw [Real.norm_eq_abs]; dsimp [H, Φ]
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hsr_pos.le) (m + 2)),
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 q)]
      have hinc := abs_sub_le_of_sq_deriv_le ((h_smooth (t + r) htr).differentiable (by simp))
        hC htr.le (h_grad (t + r) htr) x (x + √r * q)
      rw [show x + √r * q - x = √r * q by ring, abs_mul, abs_of_pos hsr_pos] at hinc
      have hquad : 1 + (t + r) + x ^ 2 + (x + √r * q) ^ 2 ≤ r * (2 + 2 * q ^ 2) := by
        have hr2 : (√r * q) ^ 2 = r * q ^ 2 := by rw [mul_pow, Real.sq_sqrt hr.le]
        nlinarith [sq_nonneg (x - √r * q)]
      have hrpow_le : (1 + (t + r) + x ^ 2 + (x + √r * q) ^ 2) ^ ((m : ℝ) / 2) ≤
          (√r) ^ m * (2 + 2 * q ^ 2) ^ m := by
        have hrm : r ^ ((m : ℝ) / 2) = (√r) ^ m := by
          rw [← Real.rpow_natCast (√r) m, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]; congr 1; ring
        have hqm : (2 + 2 * q ^ 2) ^ ((m : ℝ) / 2) ≤ (2 + 2 * q ^ 2) ^ m := by
          rw [← Real.rpow_natCast (2 + 2 * q ^ 2) m]
          exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg q])
            (by linarith [Nat.cast_nonneg (α := ℝ) m])
        exact ((Real.rpow_le_rpow (by positivity) hquad (by positivity)).trans_eq
          (Real.mul_rpow hr.le (by positivity))).trans
          (hrm ▸ mul_le_mul_of_nonneg_left hqm (by positivity))
      have hinc' : |u (t + r) (x + √r * q) - u (t + r) x| ≤
          √C * ((√r) ^ m * (2 + 2 * q ^ 2) ^ m) * (√r * |q|) :=
        hinc.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_le (Real.sqrt_nonneg C)) (by positivity))
      have hsr_cancel : (√r)⁻¹ ^ (m + 2) * (√r) ^ m * √r = (√r)⁻¹ := by
        rw [inv_pow]; field_simp [hsr_pos.ne']; rw [← pow_add]
      have hker_nn : 0 ≤ (√r)⁻¹ ^ (m + 2) * |Polynomial.aeval q (Polynomial.hermite (m + 2))| *
          gaussianPDFReal 0 1 q :=
        mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (gaussianPDFReal_nonneg 0 1 q)
      exact (mul_le_mul_of_nonneg_left hinc' hker_nn).trans_eq
        (by nth_rw 2 [← hsr_cancel]; ring)
    have hH_norm_int : Integrable (fun q ↦ ‖H q‖) volume :=
      (hΦ_int.const_mul (√r)⁻¹).mono' hH_meas.norm
        (Eventually.of_forall fun q ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hH_le q)
    rw [iteratedDeriv_eq_scaled_increment_integral m hC h_smooth h_semigroup h_grad ht hr x]
    calc |∫ q : ℝ, H q| = ‖∫ q : ℝ, H q‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ q : ℝ, ‖H q‖ := norm_integral_le_integral_norm H
      _ ≤ ∫ q : ℝ, (√r)⁻¹ * Φ q := integral_mono hH_norm_int (hΦ_int.const_mul _) hH_le
      _ = (√r)⁻¹ * ∫ q : ℝ, Φ q := integral_const_mul _ _
  have htend : Tendsto (fun r : ℝ ↦ (√r)⁻¹ * ∫ q : ℝ, Φ q) atTop (𝓝 (0 * ∫ q : ℝ, Φ q)) :=
    (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).mul_const (∫ q : ℝ, Φ q)
  rw [zero_mul] at htend
  exact abs_nonpos_iff.mp (ge_of_tendsto htend hbound_atTop)

/-- **Parabolic Liouville heat-polynomial classification**: if `u : ℝ → ℝ → ℝ` on `(0, ∞) × ℝ` is
spatially smooth, temporally differentiable, solves `∂_t u + (1 / 2) ∂_{xx} u = 0`, satisfies
`u t x = backwardHeatConv (u (t + r)) r x`, and obeys
`(deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m`, then `u` agrees on `(0, ∞) × ℝ` with a backward
heat polynomial of degree at most `m + 1`. -/
theorem exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_sq_deriv_le (m : ℕ)
    {u : ℝ → ℝ → ℝ} {C : ℝ}
    (h_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (h_diff_t : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (h_pde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ u s x) t + (1 / 2 : ℝ) * deriv (deriv (u t)) x = 0)
    (h_semigroup : ∀ t > 0, ∀ r > 0, ∀ x : ℝ, u t x = backwardHeatConv (u (t + r)) r x)
    (h_grad : ∀ t > 0, ∀ x : ℝ, (deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m) :
    ∃ P : ℝ → ℝ → ℝ, IsHeatPolynomialOfDegreeLE (m + 1) P ∧
      ∀ t > 0, ∀ x : ℝ, u t x = P t x :=
  exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_iteratedDeriv_eq_zero (m + 1) h_smooth
    (iteratedDeriv_eq_zero_of_backwardHeat_of_sq_deriv_le m h_smooth h_semigroup h_grad)
    h_diff_t h_pde

/-- **Space-time Hermite expansion under polynomial spatial-gradient growth**: under the hypotheses
of `exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_sq_deriv_le`, `u` admits an explicit
expansion $\sum_{k=0}^{m+1} c_k \mathcal{H}_k(t, x)$ on `(0, ∞) × ℝ`. -/
theorem eq_sum_scaledHermite_of_backwardHeat_of_sq_deriv_le (m : ℕ)
    {u : ℝ → ℝ → ℝ} {C : ℝ}
    (h_smooth : ∀ t > 0, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (h_diff_t : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (h_pde : ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ u s x) t + (1 / 2 : ℝ) * deriv (deriv (u t)) x = 0)
    (h_semigroup : ∀ t > 0, ∀ r > 0, ∀ x : ℝ, u t x = backwardHeatConv (u (t + r)) r x)
    (h_grad : ∀ t > 0, ∀ x : ℝ, (deriv (u t) x) ^ 2 ≤ C * (1 + t + x ^ 2) ^ m) :
    ∃ coeff : Fin (m + 2) → ℝ,
      ∀ t > 0, ∀ x : ℝ, u t x = ∑ k : Fin (m + 2), coeff k * scaledHermite k t x :=
  eq_sum_scaledHermite_of_backwardHeat_of_iteratedDeriv_eq_zero (m + 1) h_smooth
    (iteratedDeriv_eq_zero_of_backwardHeat_of_sq_deriv_le m h_smooth h_semigroup h_grad)
    h_diff_t h_pde

end ParabolicLiouville

/-! ### 2. Coefficient ODE System for Backward Heat Polynomials -/

section CoefficientODE

private noncomputable def sumPowPoly (c : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j t) * Polynomial.X ^ (n - j)

private lemma eval_sumPowPoly (c : ℕ → ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    (sumPowPoly c n t).eval x = ∑ j ∈ Finset.range (n + 1), c j t * x ^ (n - j) := by
  simp [sumPowPoly, Polynomial.eval_finsetSum]

private lemma coeff_sumPowPoly_of_le (c : ℕ → ℝ → ℝ) {n m : ℕ} (hm : m ≤ n) (t : ℝ) :
    (sumPowPoly c n t).coeff m = c (n - m) t := by
  rw [sumPowPoly, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
  have heq : (∑ j ∈ Finset.range (n + 1), if m = n - j then c j t else 0) =
      ∑ j ∈ Finset.range (n + 1), if j = n - m then c j t else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [show (m = n - j) ↔ (j = n - m) by omega]
  rw [heq, Finset.sum_ite_eq' (Finset.range (n + 1)) (n - m) (fun j ↦ c j t)]
  simp [Finset.mem_range, show n - m < n + 1 by omega]

private lemma coeff_sumPowPoly_of_gt (c : ℕ → ℝ → ℝ) {n m : ℕ} (hm : n < m) (t : ℝ) :
    (sumPowPoly c n t).coeff m = 0 := by
  rw [sumPowPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; simp [show m ≠ n - j by omega]

private lemma heat_sumPow_eq_eval_poly (n : ℕ) {a : ℕ → ℝ → ℝ}
    (ha : ∀ k ≤ n, Differentiable ℝ (a k)) (t x : ℝ) :
    deriv (fun s ↦ ∑ k ∈ Finset.range (n + 1), a k s * x ^ (n - k)) t +
      (1 / 2 : ℝ) * deriv (deriv (fun y ↦ ∑ k ∈ Finset.range (n + 1), a k t * y ^ (n - k))) x =
      (sumPowPoly (fun k s ↦ deriv (a k) s) n t +
        Polynomial.C (1 / 2 : ℝ) * (sumPowPoly a n t).derivative.derivative).eval x := by
  have hdt : HasDerivAt (fun s ↦ ∑ k ∈ Finset.range (n + 1), a k s * x ^ (n - k))
      (∑ k ∈ Finset.range (n + 1), deriv (a k) t * x ^ (n - k)) t :=
    HasDerivAt.fun_sum fun k hk ↦
      (ha k (by rw [Finset.mem_range] at hk; omega) t).hasDerivAt.mul_const _
  have hdx1 : deriv (fun y ↦ ∑ k ∈ Finset.range (n + 1), a k t * y ^ (n - k)) =
      fun y ↦ (sumPowPoly a n t).derivative.eval y := by
    ext y; simp_rw [← eval_sumPowPoly]; exact (sumPowPoly a n t).deriv
  have hdx2 : deriv (deriv (fun y ↦ ∑ k ∈ Finset.range (n + 1), a k t * y ^ (n - k))) x =
      (sumPowPoly a n t).derivative.derivative.eval x := by
    rw [hdx1]; exact (sumPowPoly a n t).derivative.deriv
  rw [hdt.deriv, hdx2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_sumPowPoly]

private lemma coeff_heatResidualPoly (n : ℕ) (a : ℕ → ℝ → ℝ) (t : ℝ) (m : ℕ) :
    (sumPowPoly (fun k s ↦ deriv (a k) s) n t +
        Polynomial.C (1 / 2 : ℝ) * (sumPowPoly a n t).derivative.derivative).coeff m =
      (sumPowPoly (fun k s ↦ deriv (a k) s) n t).coeff m +
        (1 / 2 : ℝ) * ((sumPowPoly a n t).coeff (m + 2) *
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
    Polynomial.coeff_derivative]; push_cast; ring

/-- **Coefficient ODE characterization of polynomial backward heat solutions**: for differentiable
coefficients `a k : ℝ → ℝ` (`k ≤ n`), `f t x = ∑ k ∈ Finset.range (n + 1), a k t * x ^ (n - k)`
satisfies `∂_t f + (1 / 2) ∂_{xx} f = 0` on `ℝ × ℝ` iff `deriv (a 0) = 0`, `deriv (a 1) = 0`
(`1 ≤ n`), and `deriv (a k) t = -(((n - k + 2) * (n - k + 1) / 2) * a (k - 2) t)` (`2 ≤ k ≤ n`). -/
theorem backwardHeat_sum_pow_iff_deriv_coeff (n : ℕ) {a : ℕ → ℝ → ℝ}
    (ha : ∀ k ≤ n, Differentiable ℝ (a k)) :
    (∀ t x : ℝ,
      deriv (fun s ↦ ∑ k ∈ Finset.range (n + 1), a k s * x ^ (n - k)) t +
        (1 / 2 : ℝ) * deriv (deriv (fun y ↦ ∑ k ∈ Finset.range (n + 1),
          a k t * y ^ (n - k))) x = 0) ↔
      (∀ t : ℝ, deriv (a 0) t = 0) ∧ (1 ≤ n → ∀ t : ℝ, deriv (a 1) t = 0) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ n → ∀ t : ℝ,
        deriv (a k) t = -((((n - k + 2 : ℕ) * (n - k + 1 : ℕ) : ℝ) / 2) * a (k - 2) t)) := by
  let Q : ℝ → ℝ[X] := fun t ↦ sumPowPoly (fun k s ↦ deriv (a k) s) n t +
    Polynomial.C (1 / 2 : ℝ) * (sumPowPoly a n t).derivative.derivative
  have hQ_zero_iff : (∀ t x : ℝ,
      deriv (fun s ↦ ∑ k ∈ Finset.range (n + 1), a k s * x ^ (n - k)) t +
        (1 / 2 : ℝ) * deriv (deriv (fun y ↦ ∑ k ∈ Finset.range (n + 1),
          a k t * y ^ (n - k))) x = 0) ↔ ∀ t : ℝ, Q t = 0 := by
    refine ⟨fun h t ↦ Polynomial.funext fun x ↦ ?_, fun h t x ↦ ?_⟩
    · rw [Polynomial.eval_zero, ← heat_sumPow_eq_eval_poly n ha t x]; exact h t x
    · rw [heat_sumPow_eq_eval_poly n ha t x]
      change (Q t).eval x = 0; rw [h t, Polynomial.eval_zero]
  rw [hQ_zero_iff]; constructor
  · intro hQ
    refine ⟨fun t ↦ ?_, fun hn t ↦ ?_, fun k hk2 hkn t ↦ ?_⟩
    · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff n) (hQ t)
      rw [Polynomial.coeff_zero, coeff_heatResidualPoly, coeff_sumPowPoly_of_le _ le_rfl,
        Nat.sub_self, coeff_sumPowPoly_of_gt _ (by omega)] at hc; linarith
    · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (n - 1)) (hQ t)
      rw [Polynomial.coeff_zero, coeff_heatResidualPoly, coeff_sumPowPoly_of_le _ (by omega),
        show n - (n - 1) = 1 by omega, coeff_sumPowPoly_of_gt _ (by omega)] at hc; linarith
    · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (n - k)) (hQ t)
      rw [Polynomial.coeff_zero, coeff_heatResidualPoly, coeff_sumPowPoly_of_le _ (by omega),
        show n - (n - k) = k by omega, coeff_sumPowPoly_of_le _ (by omega),
        show n - (n - k + 2) = k - 2 by omega] at hc; push_cast at hc ⊢; linarith
  · rintro ⟨h0, h1, hk⟩ t; ext m; rw [Polynomial.coeff_zero, coeff_heatResidualPoly]
    rcases lt_or_ge n m with hgt | hle
    · rw [coeff_sumPowPoly_of_gt _ hgt, coeff_sumPowPoly_of_gt _ (by omega)]; ring
    · rw [coeff_sumPowPoly_of_le _ hle]
      rcases eq_or_ne (n - m) 0 with hk0 | hk0
      · rw [hk0, h0 t, show m = n by omega, coeff_sumPowPoly_of_gt _ (by omega)]; ring
      · rcases eq_or_ne (n - m) 1 with hk1 | hk1
        · rw [hk1, h1 (by omega) t, coeff_sumPowPoly_of_gt _ (by omega)]; ring
        · have hode := hk (n - m) (by omega) (by omega) t
          rw [coeff_sumPowPoly_of_le _ (show m + 2 ≤ n by omega),
            show n - (m + 2) = n - m - 2 by omega]
          rw [show n - (n - m) + 2 = m + 2 by omega,
            show n - (n - m) + 1 = m + 1 by omega] at hode
          push_cast at hode ⊢; linarith

/-- Pointwise forward form of `backwardHeat_sum_pow_iff_deriv_coeff`. -/
theorem deriv_coeff_of_backwardHeat_sum_pow (n : ℕ) {a : ℕ → ℝ → ℝ}
    (ha : ∀ k ≤ n, Differentiable ℝ (a k))
    (hf : ∀ t x : ℝ,
      deriv (fun s ↦ ∑ k ∈ Finset.range (n + 1), a k s * x ^ (n - k)) t +
        (1 / 2 : ℝ) * deriv (deriv (fun y ↦ ∑ k ∈ Finset.range (n + 1),
          a k t * y ^ (n - k))) x = 0)
    (t : ℝ) :
    deriv (a 0) t = 0 ∧ (1 ≤ n → deriv (a 1) t = 0) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ n →
        deriv (a k) t = -((((n - k + 2 : ℕ) * (n - k + 1 : ℕ) : ℝ) / 2) * a (k - 2) t)) := by
  obtain ⟨h0, h1, hk⟩ := (backwardHeat_sum_pow_iff_deriv_coeff n ha).mp hf
  exact ⟨h0 t, fun hn ↦ h1 hn t, fun k hk2 hkn ↦ hk k hk2 hkn t⟩

/-- **Integrated recursive representation of backward heat polynomial coefficients**: under the
hypotheses of `deriv_coeff_of_backwardHeat_sum_pow`, `a 0 t = a 0 0`, `a 1 t = a 1 0` (`1 ≤ n`),
and `a k t = -(((n - k + 2) * (n - k + 1) / 2) * ∫ s in 0..t, a (k - 2) s) + a k 0`
for `2 ≤ k ≤ n`. -/
theorem coeff_eq_integral_of_backwardHeat_sum_pow (n : ℕ) {a : ℕ → ℝ → ℝ}
    (ha : ∀ k ≤ n, Differentiable ℝ (a k))
    (hf : ∀ t x : ℝ,
      deriv (fun s ↦ ∑ k ∈ Finset.range (n + 1), a k s * x ^ (n - k)) t +
        (1 / 2 : ℝ) * deriv (deriv (fun y ↦ ∑ k ∈ Finset.range (n + 1),
          a k t * y ^ (n - k))) x = 0)
    (t : ℝ) :
    a 0 t = a 0 0 ∧ (1 ≤ n → a 1 t = a 1 0) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ n →
        a k t = -((((n - k + 2 : ℕ) * (n - k + 1 : ℕ) : ℝ) / 2) *
          ∫ s in (0 : ℝ)..t, a (k - 2) s) + a k 0) := by
  obtain ⟨h0, h1, hk⟩ := (backwardHeat_sum_pow_iff_deriv_coeff n ha).mp hf
  refine ⟨is_const_of_deriv_eq_zero (ha 0 (by omega)) h0 t 0,
    fun hn ↦ is_const_of_deriv_eq_zero (ha 1 hn) (h1 hn) t 0, fun k hk2 hkn ↦ ?_⟩
  let α : ℝ := -(((n - k + 2 : ℕ) * (n - k + 1 : ℕ) : ℝ) / 2)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (a k) (α * a (k - 2) s) s := fun s _ ↦ by
    have hd := (ha k hkn s).hasDerivAt; rwa [hk k hk2 hkn s, ← neg_mul] at hd
  have hint : IntervalIntegrable (fun s ↦ α * a (k - 2) s) volume 0 t :=
    (continuous_const.mul (ha (k - 2) (by omega)).continuous).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc; dsimp [α] at hftc; linarith

/-- **Degree-`3` odd-index benchmark for `deriv_coeff_of_backwardHeat_sum_pow`**: for `n = 3` and
`f(t, x) = x^2 - t` (`a 1 = 1`, `a 3 (t) = -t`), `deriv (a 3) 0 = -1 =
-(((3 - 3 + 2) * (3 - 3 + 1) / 2) * a 1 0)`, whereas the shifted numerator
`-(((3 - 2 * 1 + 3) * (3 - 2 * 1 + 2) / 2) * a 1 0)` evaluates to `-6 ≠ deriv (a 3) 0`. -/
theorem backwardHeat_sum_pow_degree_three_odd_index_counterexample :
    ∃ a : ℕ → ℝ → ℝ, (∀ k ≤ 3, Differentiable ℝ (a k)) ∧
      (∀ t x : ℝ,
        deriv (fun s ↦ ∑ k ∈ Finset.range 4, a k s * x ^ (3 - k)) t +
          (1 / 2 : ℝ) * deriv (deriv (fun y ↦ ∑ k ∈ Finset.range 4,
            a k t * y ^ (3 - k))) x = 0) ∧
      a 1 0 = 1 ∧ deriv (a 3) 0 = -1 ∧
      deriv (a 3) 0 ≠ -((((3 - 2 * 1 + 3 : ℕ) * (3 - 2 * 1 + 2 : ℕ) : ℝ) / 2) * a 1 0) := by
  let a : ℕ → ℝ → ℝ := fun k ↦
    if k = 1 then fun _ ↦ 1 else if k = 3 then fun t ↦ -t else fun _ ↦ 0
  have ha : ∀ k ≤ 3, Differentiable ℝ (a k) := fun k hk ↦ by
    interval_cases k <;> dsimp [a] <;> fun_prop
  have hd3 : ∀ t : ℝ, deriv (a 3) t = -1 := fun t ↦ by
    change deriv (fun s : ℝ ↦ -s) t = -1; simp
  refine ⟨a, ha, ?_, rfl, hd3 0, by rw [hd3 0]; dsimp [a]; norm_num⟩
  rw [backwardHeat_sum_pow_iff_deriv_coeff 3 ha]
  refine ⟨fun t ↦ by dsimp [a]; simp, fun _ t ↦ by dsimp [a]; simp, fun k hk2 hk3 t ↦ ?_⟩
  interval_cases k
  · dsimp [a]; simp
  · rw [hd3 t]; dsimp [a]; norm_num

end CoefficientODE

/-! ### 3. Exponential Martingale Mixtures over Probability Measures -/

section ExpMartingaleMixture

/-- **Exponential martingale mixture** associated with a Borel measure `ν` on `ℝ`:
$f_\nu(t, x) = \int_{\mathbb{R}} \exp(\sigma x - \frac{\sigma^2}{2} t)\,d\nu(\sigma)$. -/
noncomputable def expMartingaleMixture (ν : Measure ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ σ : ℝ, Real.exp (σ * x - σ ^ 2 / 2 * (t : ℝ)) ∂ν

/-- Unfolding identity for `expMartingaleMixture`. -/
theorem expMartingaleMixture_def (ν : Measure ℝ) :
    expMartingaleMixture ν =
      fun (t : ℝ≥0) (x : ℝ) ↦ ∫ σ : ℝ, Real.exp (σ * x - σ ^ 2 / 2 * (t : ℝ)) ∂ν := by
  unfold expMartingaleMixture; rfl

/-- Evaluation formula for `expMartingaleMixture`. -/
theorem expMartingaleMixture_apply (ν : Measure ℝ) (t : ℝ≥0) (x : ℝ) :
    expMartingaleMixture ν t x = ∫ σ : ℝ, Real.exp (σ * x - σ ^ 2 / 2 * (t : ℝ)) ∂ν := by
  unfold expMartingaleMixture; rfl

private lemma quad_exponent_le_of_pos {t : ℝ} (ht : 0 < t) (x σ : ℝ) :
    σ * x - σ ^ 2 / 2 * t ≤ x ^ 2 / (2 * t) := by
  have hsq : 0 ≤ (x - σ * t) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : x ^ 2 / (2 * t) - (σ * x - σ ^ 2 / 2 * t) = (x - σ * t) ^ 2 / (2 * t) := by
    field_simp [ht.ne']; ring
  linarith

/-- For every probability measure `ν` on `ℝ`, `0 < t`, and `x : ℝ`, the exponential martingale
kernel `σ ↦ exp(σ * x - σ ^ 2 / 2 * t)` is `ν`-integrable. -/
theorem integrable_exp_quad_of_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    Integrable (fun σ : ℝ ↦ Real.exp (σ * x - σ ^ 2 / 2 * (t : ℝ))) ν := by
  have ht_real : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  refine (integrable_const (Real.exp (x ^ 2 / (2 * (t : ℝ))))).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun σ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (quad_exponent_le_of_pos ht_real x σ)

/-- At `(t, x) = (0, 0)`, `expMartingaleMixture ν 0 0 = 1` for every probability measure `ν`. -/
theorem expMartingaleMixture_zero_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    expMartingaleMixture ν 0 0 = 1 := by simp [expMartingaleMixture_apply]

/-- For every probability measure `ν` on `ℝ`, `0 < t`, and `x : ℝ`,
`0 < expMartingaleMixture ν t x`. -/
theorem expMartingaleMixture_pos_of_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) : 0 < expMartingaleMixture ν t x := by
  rw [expMartingaleMixture_apply]
  have hsupp : Function.support (fun σ : ℝ ↦ Real.exp (σ * x - σ ^ 2 / 2 * (t : ℝ))) = univ :=
    eq_univ_iff_forall.mpr fun σ ↦ (Real.exp_pos _).ne'
  rw [integral_pos_iff_support_of_nonneg (fun σ ↦ (Real.exp_pos _).le)
      (integrable_exp_quad_of_pos ν ht x), hsupp, measure_univ]
  exact zero_lt_one

/-- For every probability measure `ν` on `ℝ`, `(t, x) ↦ expMartingaleMixture ν t x` is jointly
continuous on `{p : ℝ≥0 × ℝ | 0 < p.1}`. -/
theorem continuousOn_uncurry_expMartingaleMixture (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ContinuousOn (Function.uncurry (expMartingaleMixture ν)) {p : ℝ≥0 × ℝ | 0 < p.1} := by
  rw [(isOpen_lt continuous_const continuous_fst).continuousOn_iff]
  intro p₀ hp₀; change 0 < p₀.1 at hp₀
  let t₁ : ℝ≥0 := p₀.1 / 2
  have ht₁_real : 0 < (t₁ : ℝ) := NNReal.coe_pos.mpr (half_pos hp₀)
  let M : ℝ := |p₀.2| + 1
  have hU_open : IsOpen {p : ℝ≥0 × ℝ | t₁ < p.1 ∧ |p.2| < M} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hU_nhds : {p : ℝ≥0 × ℝ | t₁ < p.1 ∧ |p.2| < M} ∈ 𝓝 p₀ :=
    hU_open.mem_nhds ⟨half_lt_self hp₀, by dsimp [M]; linarith⟩
  rw [show Function.uncurry (expMartingaleMixture ν) =
      fun p : ℝ≥0 × ℝ ↦ ∫ σ : ℝ, Real.exp (σ * p.2 - σ ^ 2 / 2 * (p.1 : ℝ)) ∂ν from
    funext fun ⟨_, _⟩ ↦ rfl]
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun _ : ℝ ↦ Real.exp (M ^ 2 / (2 * (t₁ : ℝ))))
    (Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).continuousAt)
  filter_upwards [hU_nhds] with p ⟨ht_gt, hx_lt⟩
  refine Eventually.of_forall fun σ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have ht_le : (t₁ : ℝ) ≤ (p.1 : ℝ) := NNReal.coe_le_coe.mpr ht_gt.le
  have hx_sq : p.2 ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
  have hM_div : p.2 ^ 2 / (2 * (t₁ : ℝ)) ≤ M ^ 2 / (2 * (t₁ : ℝ)) :=
    div_le_div_of_nonneg_right hx_sq (by positivity)
  nlinarith [sq_nonneg σ, quad_exponent_le_of_pos ht₁_real p.2 σ]

end ExpMartingaleMixture
section FilteredExpMixture
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}
private lemma expMartingaleMixture_eval_eq_integral (ν : Measure ℝ) (t : ℝ≥0) (ω : Ω) :
    expMartingaleMixture ν t (W t ω) = ∫ σ : ℝ, exponentialMartingale σ W t ω ∂ν := by
  rw [expMartingaleMixture_apply]; refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
  dsimp only; rw [exponentialMartingale_def]; congr 1; ring
private lemma integrable_prod_exponentialMartingale_restrict
    (hWF : IsFilteredPreBrownianReal ℱ W P) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (t : ℝ≥0) {A : Set Ω} :
    Integrable (fun p : ℝ × Ω ↦ exponentialMartingale p.1 W t p.2) (ν.prod (P.restrict A)) := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  have hWt_meas : Measurable (W t) := (hWF.adapted t).mono (ℱ.le t) le_rfl
  have h_joint_meas : Measurable (fun p : ℝ × Ω ↦ exponentialMartingale p.1 W t p.2) := by
    rw [show (fun p : ℝ × Ω ↦ exponentialMartingale p.1 W t p.2) =
      fun p : ℝ × Ω ↦ Real.exp (p.1 * W t p.2 - p.1 ^ 2 * (t : ℝ) / 2) from
      funext fun p ↦ exponentialMartingale_def p.1 W t p.2]
    exact Real.measurable_exp.comp ((measurable_fst.mul (hWt_meas.comp measurable_snd)).sub
      (((measurable_fst.pow_const 2).mul_const (t : ℝ)).div_const 2))
  rw [integrable_prod_iff h_joint_meas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun σ ↦ (hWF.integrable_exponentialMartingale σ t).integrableOn, ?_⟩
  refine (integrable_const (1 : ℝ)).mono'
    h_joint_meas.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun σ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    show (fun ω : Ω ↦ ‖exponentialMartingale σ W t ω‖) = exponentialMartingale σ W t from
      funext fun ω ↦ by rw [Real.norm_eq_abs, abs_of_pos (exponentialMartingale_pos σ W t ω)]]
  have hle := setIntegral_le_integral (hWF.integrable_exponentialMartingale σ t)
    (Eventually.of_forall fun ω ↦ (exponentialMartingale_pos σ W t ω).le) (s := A)
  rwa [hWF.integral_exponentialMartingale σ t] at hle

/-- For any `ℱ`-filtered pre-Brownian motion `W`, probability measure `ν` on `ℝ`, and `t : ℝ≥0`,
`ω ↦ expMartingaleMixture ν t (W t ω)` is `P`-integrable. -/
theorem integrable_expMartingaleMixture_eval (hWF : IsFilteredPreBrownianReal ℱ W P)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ≥0) :
    Integrable (fun ω ↦ expMartingaleMixture ν t (W t ω)) P := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  have hprod := integrable_prod_exponentialMartingale_restrict hWF ν t (A := univ)
  rw [Measure.restrict_univ] at hprod
  exact hprod.swap.integral_prod_left.congr
    (Eventually.of_forall fun ω ↦ (expMartingaleMixture_eval_eq_integral ν t ω).symm)

/-- For any `ℱ`-filtered pre-Brownian motion `W`, probability measure `ν` on `ℝ`, and `t : ℝ≥0`,
`∫ ω, expMartingaleMixture ν t (W t ω) ∂P = 1`. -/
theorem integral_expMartingaleMixture_eval (hWF : IsFilteredPreBrownianReal ℱ W P)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ≥0) :
    ∫ ω, expMartingaleMixture ν t (W t ω) ∂P = 1 := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  have hprod := integrable_prod_exponentialMartingale_restrict hWF ν t (A := univ)
  rw [Measure.restrict_univ] at hprod
  simp_rw [expMartingaleMixture_eval_eq_integral ν t]
  rw [← integral_prod_symm _ hprod, integral_prod _ hprod]
  simp [hWF.integral_exponentialMartingale]

/-- **Exponential martingale mixture theorem**: for any `ℱ`-filtered pre-Brownian motion `W` and
probability measure `ν` on `ℝ`, `(t, ω) ↦ expMartingaleMixture ν t (W t ω)` is an `ℱ`-martingale
under `P`. -/
theorem martingale_expMartingaleMixture (hWF : IsFilteredPreBrownianReal ℱ W P)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Martingale (fun t ω ↦ expMartingaleMixture ν t (W t ω)) ℱ P := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  have hadapt : StronglyAdapted ℱ (fun t ω ↦ expMartingaleMixture ν t (W t ω)) := fun t ↦ by
    have hK_cont : Continuous
        (Function.uncurry fun x σ : ℝ ↦ Real.exp (σ * x - σ ^ 2 / 2 * (t : ℝ))) := by fun_prop
    exact (hK_cont.stronglyMeasurable.integral_prod_right.measurable.comp
      (hWF.adapted t)).stronglyMeasurable
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (integrable_expMartingaleMixture_eval hWF ν t)
    (fun A _ _ ↦ (integrable_expMartingaleMixture_eval hWF ν s).integrableOn)
    (fun A hA _ ↦ ?_) (hadapt s).aestronglyMeasurable).symm
  have hprod_s := integrable_prod_exponentialMartingale_restrict hWF ν s (A := A)
  have hprod_t := integrable_prod_exponentialMartingale_restrict hWF ν t (A := A)
  simp_rw [expMartingaleMixture_eval_eq_integral ν]
  rw [← integral_prod_symm _ hprod_s, integral_prod _ hprod_s,
    ← integral_prod_symm _ hprod_t, integral_prod _ hprod_t]
  exact integral_congr_ae (Eventually.of_forall fun σ ↦
    (hWF.martingale_exponentialMartingale σ).setIntegral_eq hst hA)

/-- Centered form of `martingale_expMartingaleMixture`. -/
theorem martingale_expMartingaleMixture_sub_integral (hWF : IsFilteredPreBrownianReal ℱ W P)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Martingale (fun t ω ↦ expMartingaleMixture ν t (W t ω) -
      ∫ ω', expMartingaleMixture ν t (W t ω') ∂P) ℱ P := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  have heq : (fun t ω ↦ expMartingaleMixture ν t (W t ω) -
      ∫ ω', expMartingaleMixture ν t (W t ω') ∂P) =
      (fun t ω ↦ expMartingaleMixture ν t (W t ω)) - fun _ _ ↦ (1 : ℝ) := by
    ext t ω; simp only [Pi.sub_apply, integral_expMartingaleMixture_eval hWF ν t]
  rw [heq]
  exact (martingale_expMartingaleMixture hWF ν).sub (martingale_const ℱ P (1 : ℝ))

end FilteredExpMixture
section SeparationWitness

private lemma expMartingaleMixture_dirac_one (t : ℝ≥0) (x : ℝ) :
    expMartingaleMixture (Measure.dirac (1 : ℝ)) t x = Real.exp (x - (t : ℝ) / 2) := by
  rw [expMartingaleMixture_apply, integral_dirac]; congr 1; ring

private lemma iteratedDeriv_scaledHermite_eq_zero_of_lt {j m : ℕ} (hjm : j < m) (t : ℝ) :
    iteratedDeriv m (scaledHermite j t) = 0 := by
  induction j generalizing m with
  | zero =>
    rcases m with _ | m'; · omega
    rw [iteratedDeriv_succ', show deriv (scaledHermite 0 t) = 0 from
      funext fun x ↦ by rw [funext (scaledHermite_zero t), deriv_const]; rfl]
    ext; simp
  | succ j ih =>
    rcases m with _ | m'; · omega
    rw [iteratedDeriv_succ', funext (deriv_scaledHermite_right j t)]
    ext x; simp [iteratedDeriv_const_mul_field, congrFun (ih (m := m') (by omega)) x]

private lemma iteratedDeriv_isHeatPolynomialOfDegreeLE_eq_zero {n : ℕ} {P_poly : ℝ → ℝ → ℝ}
    (hP : IsHeatPolynomialOfDegreeLE n P_poly) (t : ℝ) :
    iteratedDeriv (n + 1) (P_poly t) = 0 := by
  obtain ⟨coeff, hcoeff⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n P_poly).mp hP
  ext x
  have hterm_cd (k : Fin (n + 1)) :
      ContDiffAt ℝ (n + 1) (fun y ↦ coeff k * scaledHermite k t y) x :=
    (contDiff_const.mul ((contDiff_scaledHermite k).comp
      (contDiff_const.prodMk contDiff_id))).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [Pi.zero_apply, show P_poly t = fun y ↦ ∑ k : Fin (n + 1), coeff k * scaledHermite k t y from
    funext (hcoeff t), iteratedDeriv_fun_sum fun k _ ↦ hterm_cd k]
  exact Finset.sum_eq_zero fun k _ ↦ by
    simp [iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_scaledHermite_eq_zero_of_lt k.2 t) x]

/-- **Non-polynomial separation theorem for exponential martingale mixtures**: on the canonical
filtered Wiener space `(gluedWienerNaturalFiltration, gluedWienerProcess, stdWienerInfinitePi)`,
`ν = Measure.dirac 1` yields a jointly continuous exponential martingale mixture with unit
expectation and pathwise continuous centered martingale trajectories that admits no decomposition
`P_poly t x + c t` on `(0, ∞) × ℝ` with a backward heat polynomial `P_poly`. -/
theorem exists_expMartingaleMixture_not_isHeatPolynomial :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      Continuous (Function.uncurry (expMartingaleMixture ν)) ∧
      (∀ ω, Continuous (fun t : ℝ≥0 ↦ expMartingaleMixture ν t (gluedWienerProcess t ω) -
        ∫ ω', expMartingaleMixture ν t (gluedWienerProcess t ω') ∂stdWienerInfinitePi)) ∧
      (∀ t : ℝ≥0, Integrable
        (fun ω ↦ expMartingaleMixture ν t (gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      (∀ t : ℝ≥0,
        ∫ ω, expMartingaleMixture ν t (gluedWienerProcess t ω) ∂stdWienerInfinitePi = 1) ∧
      Martingale (fun t ω ↦ expMartingaleMixture ν t (gluedWienerProcess t ω))
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      Martingale (fun t ω ↦ expMartingaleMixture ν t (gluedWienerProcess t ω) -
        ∫ ω', expMartingaleMixture ν t (gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      ¬ ∃ (P_poly : ℝ → ℝ → ℝ) (c : ℝ≥0 → ℝ), IsHeatPolynomial P_poly ∧
          ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, expMartingaleMixture ν t x = P_poly (t : ℝ) x + c t := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ)
  have hWF := isFilteredPreBrownianReal_gluedWienerProcess
  have hcont_uncurry : Continuous (Function.uncurry (expMartingaleMixture ν)) := by
    rw [show Function.uncurry (expMartingaleMixture ν) =
      fun p : ℝ≥0 × ℝ ↦ Real.exp (p.2 - (p.1 : ℝ) / 2) from
      funext fun ⟨t, x⟩ ↦ expMartingaleMixture_dirac_one t x]
    fun_prop
  refine ⟨ν, inferInstance, hcont_uncurry, ?_,
    integrable_expMartingaleMixture_eval hWF ν, integral_expMartingaleMixture_eval hWF ν,
    martingale_expMartingaleMixture hWF ν, martingale_expMartingaleMixture_sub_integral hWF ν, ?_⟩
  · intro ω
    rw [show (fun t : ℝ≥0 ↦ expMartingaleMixture ν t (gluedWienerProcess t ω) -
        ∫ ω', expMartingaleMixture ν t (gluedWienerProcess t ω') ∂stdWienerInfinitePi) =
        fun t : ℝ≥0 ↦ Function.uncurry (expMartingaleMixture ν) (t, gluedWienerProcess t ω) - 1
      from funext fun t ↦ by rw [integral_expMartingaleMixture_eval hWF ν t]; rfl]
    exact (hcont_uncurry.comp (continuous_id.prodMk (continuous_gluedWienerProcess ω))).sub
      continuous_const
  · rintro ⟨P_poly, c, hP, heq⟩
    obtain ⟨n, hn⟩ := isHeatPolynomial_iff_exists_isHeatPolynomialOfDegreeLE.mp hP
    have hfun : (fun x : ℝ ↦ Real.exp (-1 / 2 : ℝ) * Real.exp x) =
        fun x : ℝ ↦ P_poly 1 x - (-c 1) := funext fun x ↦ by
      have hx := heq 1 one_pos x; rw [expMartingaleMixture_dirac_one, NNReal.coe_one] at hx
      have hexp : Real.exp (-1 / 2 : ℝ) * Real.exp x = Real.exp (x - (1 : ℝ) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hexp_iter : ∀ k : ℕ, iteratedDeriv k Real.exp = Real.exp := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
    have hlhs : iteratedDeriv (n + 1) (fun x : ℝ ↦ Real.exp (-1 / 2 : ℝ) * Real.exp x) 0 =
        Real.exp (-1 / 2 : ℝ) := by
      rw [iteratedDeriv_const_mul_field, congrFun (hexp_iter (n + 1)) 0, Real.exp_zero, mul_one]
    have hrhs : iteratedDeriv (n + 1) (fun x : ℝ ↦ P_poly 1 x - (-c 1)) 0 = 0 := by
      rw [iteratedDeriv_succ_sub_const n (P_poly 1) (-c 1) 0,
        congrFun (iteratedDeriv_isHeatPolynomialOfDegreeLE_eq_zero hn 1) 0, Pi.zero_apply]
    rw [hfun] at hlhs
    exact (Real.exp_pos (-1 / 2 : ℝ)).ne' (hlhs.symm.trans hrhs)

end SeparationWitness
end Papers.arxiv_2108_06694

end
end
