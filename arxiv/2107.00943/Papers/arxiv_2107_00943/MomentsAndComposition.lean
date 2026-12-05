module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Yakubovich, "Discrete orthogonal
   polynomials associated with Macdonald function", arXiv:2107.00943,
   https://arxiv.org/abs/2107.00943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_00943.MacdonaldOrthoBasic
public import Mathlib.Combinatorics.Enumerative.Stirling

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Moments, Composition Orthogonality, and Laguerre Integral Equivalence

Formalization of Section 2 (Part A) of Semyon Yakubovich, *Discrete orthogonal polynomials
associated with Macdonald function* (`main.tex`, `lines 195–335`),
establishing closed-form formulas for the power and factorial moments of $\omega_k^\nu(t, \lambda)$
via Stirling numbers of the second kind (**Lemma 1**), the Euler operational identities for
$(x D)^n$ and $(D x)^m$, composition orthogonality with respect to $e^{\lambda x}$ (**Theorem 1**),
the generalized Laguerre integral orthogonality equivalence (**Corollary 1**), and the Charlier
Weyl-integral representation of the discrete inner product.

## Main declarations

- **Power & factorial moments (`(2.1)`–`(2.4)`, Lemma 1)**:
  `macdonaldPowerMoment`, `macdonaldFactorialMoment`, `macdonaldFactorialMoment_eq`,
  `macdonaldPowerMoment_eq_sum_stirlingSecond`.
- **Euler differential operators & operational identities (`(2.6)`, `(2.13)`)**:
  `eulerOp`, `coEulerOp`, `polyEulerOp`, `polyNegCoEulerOp`,
  `iterate_eulerOp_eq_sum_stirlingSecond`, `iterate_coEulerOp_eq_sum_stirlingSecond`,
  `iterate_eulerOp_exp_mul`.
- **Composition orthogonality (`(2.7)`–`(2.8)`, Theorem 1)**:
  `tsum_macdonaldOrthoPoly_mul_pow_eq_zero_iff_integral_eulerOp`,
  `integral_exp_neg_div_mul_polyEulerOp_iterate_eulerOp_eq_zero`,
  `tsum_macdonaldOrthoPoly_mul_ascPochhammer_eq_zero_iff_integral_eulerOp`,
  `integral_exp_neg_div_mul_polyEulerOp_pow_mul_exp_eq_zero`.
- **Generalized Laguerre orthogonality & Charlier composition (`(2.10)`–`(2.16)`, Corollary 1)**:
  `laguerreOrthKernel`, `integral_exp_neg_div_mul_polyEulerOp_eq_polyNegCoEulerOp`,
  `iteratedDeriv_exp_neg_div_mul_rpow`, `polyNegCoEulerOp_exp_neg_div_mul_rpow`,
  `integral_exp_neg_div_mul_polyEulerOp_iterate_eulerOp_eq_laguerre`,
  `tsum_macdonaldOrthoPoly_mul_pow_eq_zero_iff_integral_laguerreOrthKernel`,
  `tsum_macdonaldOrthoPoly_mul_ascPochhammer_eq_zero_iff_integral_laguerreOrthKernel`,
  `integral_exp_neg_mul_laguerreOrthKernel_mul_rpow_eq_zero`,
  `discreteInner_eq_tsum_iterate_weylRightIntegral`,
  `tsum_macdonaldOrthoPoly_mul_iterate_weylRightIntegral_eq_ite`.

## Source correspondence

`main.tex` (`arXiv:2107.00943`, Section 2, `lines 195–335`):
- Eqs. `(2.1)`–`(2.4)` & **Lemma 1**: `macdonaldPowerMoment`, `macdonaldFactorialMoment`,
  `macdonaldFactorialMoment_eq`, `macdonaldPowerMoment_eq_sum_stirlingSecond`.
- Eqs. `(2.6)` & `(2.13)`: `iterate_eulerOp_eq_sum_stirlingSecond`,
  `iterate_coEulerOp_eq_sum_stirlingSecond`.
- Eqs. `(2.7)`–`(2.8)` & **Theorem 1**:
  `tsum_macdonaldOrthoPoly_mul_pow_eq_zero_iff_integral_eulerOp`,
  `integral_exp_neg_div_mul_polyEulerOp_iterate_eulerOp_eq_zero`,
  `tsum_macdonaldOrthoPoly_mul_ascPochhammer_eq_zero_iff_integral_eulerOp`,
  `integral_exp_neg_div_mul_polyEulerOp_pow_mul_exp_eq_zero`.
- Eqs. `(2.10)`–`(2.14)` & **Corollary 1**: `laguerreOrthKernel`,
  `integral_exp_neg_div_mul_polyEulerOp_eq_polyNegCoEulerOp`,
  `integral_exp_neg_div_mul_polyEulerOp_iterate_eulerOp_eq_laguerre`,
  `tsum_macdonaldOrthoPoly_mul_pow_eq_zero_iff_integral_laguerreOrthKernel`,
  `tsum_macdonaldOrthoPoly_mul_ascPochhammer_eq_zero_iff_integral_laguerreOrthKernel`,
  `integral_exp_neg_mul_laguerreOrthKernel_mul_rpow_eq_zero`.
- Eq. `(2.16)`: `discreteInner_eq_tsum_iterate_weylRightIntegral`,
  `tsum_macdonaldOrthoPoly_mul_iterate_weylRightIntegral_eq_ite`.

## Formalization notes

None.
-/

public section

open Filter Set MeasureTheory Asymptotics Real Polynomial
open scoped Topology ContDiff Real

namespace Papers.arxiv_2107_00943

/-! ### Power & factorial moments `(2.1)`–`(2.2)` and Lemma 1 `(2.3)`–`(2.4)` -/

/-- Algebraic power moment $\mu_n = \sum_{k=0}^\infty \rho_{k+\nu+1}(t) \lambda^k k^n / k!$
(Eq. `(2.1)`). -/
@[expose] noncomputable def macdonaldPowerMoment (ν t lam : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, macdonaldKernel ((k : ℝ) + ν + 1) t * lam ^ k * (k : ℝ) ^ n / (k.factorial : ℝ)

theorem macdonaldPowerMoment_def (ν t lam : ℝ) (n : ℕ) :
    macdonaldPowerMoment ν t lam n =
      ∑' k : ℕ, macdonaldKernel ((k : ℝ) + ν + 1) t * lam ^ k * (k : ℝ) ^ n /
        (k.factorial : ℝ) := rfl

/-- Expresses `macdonaldPowerMoment ν t lam n` in terms of `macdonaldWeight ν t lam`. -/
theorem macdonaldPowerMoment_eq_tsum_macdonaldWeight (ν t lam : ℝ) (n : ℕ) :
    macdonaldPowerMoment ν t lam n = ∑' k : ℕ, (k : ℝ) ^ n * macdonaldWeight ν t lam k :=
  tsum_congr fun k ↦ by rw [macdonaldWeight_def]; ring

/-- Factorial moment $\gamma_n = \sum_{k=n}^\infty \rho_{k+\nu+1}(t) \lambda^k / (k - n)!$,
indexed by $k \mapsto k + n$ on $\mathbb{N}$ (Eq. `(2.2)`). -/
@[expose] noncomputable def macdonaldFactorialMoment (ν t lam : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, macdonaldKernel (((k + n : ℕ) : ℝ) + ν + 1) t * lam ^ (k + n) / (k.factorial : ℝ)

theorem macdonaldFactorialMoment_def (ν t lam : ℝ) (n : ℕ) :
    macdonaldFactorialMoment ν t lam n =
      ∑' k : ℕ, macdonaldKernel (((k + n : ℕ) : ℝ) + ν + 1) t * lam ^ (k + n) /
        (k.factorial : ℝ) := rfl

private lemma macdonaldWeight_nonneg {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 ≤ lam)
    (k : ℕ) : 0 ≤ macdonaldWeight ν t lam k := by
  rw [macdonaldWeight_def]
  have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_nonneg (mul_nonneg (macdonaldKernel_pos hord ht).le (pow_nonneg hlam0 k))
    (Nat.cast_nonneg _)

private lemma summable_norm_eval_mul_macdonaldWeight {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (Q : ℝ[X]) :
    Summable (fun k : ℕ ↦ |Q.eval (k : ℝ)| * macdonaldWeight ν t lam k) := by
  have hmaj : Summable (fun k : ℕ ↦ ∑ r ∈ Finset.range (Q.natDegree + 1),
      |Q.coeff r| * ((k : ℝ) ^ r * macdonaldWeight ν t lam k)) :=
    summable_sum fun r _ ↦ (summable_pow_mul_macdonaldWeight hν ht hlam0 hlam1 r).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (abs_nonneg _) (macdonaldWeight_nonneg hν ht hlam0 k)) (fun k ↦ ?_) hmaj
  rw [Q.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (k : ℝ) ^ i| *
        macdonaldWeight ν t lam k
      ≤ (∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i * (k : ℝ) ^ i|) *
          macdonaldWeight ν t lam k :=
        mul_le_mul_of_nonneg_right
          (Finset.abs_sum_le_sum_abs (fun i ↦ Q.coeff i * (k : ℝ) ^ i) _)
          (macdonaldWeight_nonneg hν ht hlam0 k)
    _ = ∑ r ∈ Finset.range (Q.natDegree + 1),
          |Q.coeff r| * ((k : ℝ) ^ r * macdonaldWeight ν t lam k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) r), mul_assoc]

private lemma summable_eval_mul_macdonaldWeight' {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (Q : ℝ[X]) :
    Summable (fun k : ℕ ↦ Q.eval (k : ℝ) * macdonaldWeight ν t lam k) := by
  refine (summable_norm_eval_mul_macdonaldWeight hν ht hlam0 hlam1 Q).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (macdonaldWeight_nonneg hν ht hlam0 k)]

private lemma descFactorial_div_factorial_add (k n : ℕ) :
    (((k + n).descFactorial n : ℕ) : ℝ) / ((k + n).factorial : ℝ) = 1 / (k.factorial : ℝ) := by
  have h1 : (k + n).descFactorial n * k.factorial = (k + n).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n k)
    rw [Nat.add_sub_cancel_right] at hc
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm n.factorial]
    exact hc
  have h1' : (((k + n).descFactorial n : ℕ) : ℝ) * (k.factorial : ℝ) = ((k + n).factorial : ℝ) := by
    exact_mod_cast h1
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (k + n).factorial_ne_zero)
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero), one_mul, h1']

/-- Expresses `macdonaldFactorialMoment ν t lam n` as the falling-factorial moment
`∑' k : ℕ, (k.descFactorial n : ℝ) * macdonaldWeight ν t lam k` for `-1 < ν`, `0 ≤ t`,
`0 ≤ lam < 1`. -/
theorem macdonaldFactorialMoment_eq_tsum_descFactorial {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (n : ℕ) :
    macdonaldFactorialMoment ν t lam n =
      ∑' k : ℕ, (k.descFactorial n : ℝ) * macdonaldWeight ν t lam k := by
  have hsum : Summable (fun k : ℕ ↦ (k.descFactorial n : ℝ) * macdonaldWeight ν t lam k) := by
    have heq : (fun k : ℕ ↦ (k.descFactorial n : ℝ) * macdonaldWeight ν t lam k) =
        fun k : ℕ ↦ (descPochhammer ℝ n).eval (k : ℝ) * macdonaldWeight ν t lam k :=
      funext fun k ↦ by rw [descPochhammer_eval_eq_descFactorial]
    rw [heq]; exact summable_eval_mul_macdonaldWeight' hν ht hlam0 hlam1 (descPochhammer ℝ n)
  rw [← hsum.sum_add_tsum_nat_add n]
  have hzero : ∑ k ∈ Finset.range n, (k.descFactorial n : ℝ) * macdonaldWeight ν t lam k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), Nat.cast_zero, zero_mul]
  rw [hzero, zero_add, macdonaldFactorialMoment_def]
  refine tsum_congr fun k ↦ ?_
  rw [macdonaldWeight_def, mul_div_assoc, div_eq_mul_one_div,
    ← descFactorial_div_factorial_add k n]; ring

private lemma tsum_eval_mul_macdonaldWeight_eq_integral {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (Q : ℝ[X]) :
    ∑' k : ℕ, Q.eval (k : ℝ) * macdonaldWeight ν t lam k =
      ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
        ∑' k : ℕ, Q.eval (k : ℝ) * ((lam * x) ^ k / (k.factorial : ℝ)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (Q.eval (k : ℝ) * (lam ^ k / (k.factorial : ℝ))) *
      (Real.exp (-t / x - x) * x ^ ((k : ℝ) + ν))
  have hord : ∀ k : ℕ, 0 < (k : ℝ) + ν + 1 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint_ker : ∀ k : ℕ,
      IntegrableOn (fun x : ℝ ↦ Real.exp (-t / x - x) * x ^ ((k : ℝ) + ν)) (Ioi (0 : ℝ)) :=
    fun k ↦ by simpa [add_sub_cancel_right] using integrableOn_macdonaldKernel_integrand (hord k) ht
  have hker : ∀ k : ℕ, ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ((k : ℝ) + ν) =
      macdonaldKernel ((k : ℝ) + ν + 1) t := fun k ↦ by
    rw [macdonaldKernel_eq_integral (hord k) ht, add_sub_cancel_right]
  have hF_val : ∀ k : ℕ, ∫ x, F k x ∂μ₀ = Q.eval (k : ℝ) * macdonaldWeight ν t lam k := fun k ↦ by
    dsimp only [F, μ₀]
    rw [integral_const_mul, hker k, macdonaldWeight_def]; ring
  have hF_norm : ∀ k : ℕ, ∫ x, ‖F k x‖ ∂μ₀ = |Q.eval (k : ℝ)| * macdonaldWeight ν t lam k := by
    intro k
    have heq : ∫ x, ‖F k x‖ ∂μ₀ =
        (|Q.eval (k : ℝ)| * (lam ^ k / (k.factorial : ℝ))) *
          ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ((k : ℝ) + ν) := by
      dsimp only [F, μ₀]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (pow_nonneg hlam0 k) (Nat.cast_nonneg _)),
        abs_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg hx.le _))]
    rw [heq, hker k, macdonaldWeight_def]; ring
  have hsum_norm : Summable (fun k : ℕ ↦
      ∫ x, ‖(Q.eval (k : ℝ) * (lam ^ k / (k.factorial : ℝ))) *
        (Real.exp (-t / x - x) * x ^ ((k : ℝ) + ν))‖ ∂μ₀) := by
    rw [funext hF_norm]; exact summable_norm_eval_mul_macdonaldWeight hν ht hlam0 hlam1 Q
  have hswap := integral_tsum_of_summable_integral_norm
    (fun k ↦ MeasureTheory.Integrable.const_mul (hint_ker k) _) hsum_norm
  rw [tsum_congr hF_val] at hswap
  rw [hswap]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [rpow_add hx, rpow_natCast, mul_pow]; ring

private lemma descFactorial_add_mul_pow_div_factorial (k n : ℕ) (y : ℝ) :
    (((k + n).descFactorial n : ℕ) : ℝ) * (y ^ (k + n) / ((k + n).factorial : ℝ)) =
      y ^ n * (y ^ k / (k.factorial : ℝ)) := by
  rw [← mul_div_assoc, mul_comm _ (y ^ (k + n)), mul_div_assoc,
    descFactorial_div_factorial_add k n, pow_add]; ring

private lemma summable_descFactorial_mul_pow_div_factorial (n : ℕ) (y : ℝ) :
    Summable (fun k : ℕ ↦ (k.descFactorial n : ℝ) * (y ^ k / (k.factorial : ℝ))) := by
  rw [← summable_nat_add_iff n,
    funext fun k ↦ descFactorial_add_mul_pow_div_factorial k n y]
  exact (Real.summable_pow_div_factorial y).mul_left (y ^ n)

private lemma tsum_descFactorial_mul_pow_div_factorial (n : ℕ) (y : ℝ) :
    ∑' k : ℕ, (k.descFactorial n : ℝ) * (y ^ k / (k.factorial : ℝ)) = y ^ n * Real.exp y := by
  rw [← (summable_descFactorial_mul_pow_div_factorial n y).sum_add_tsum_nat_add n]
  have hzero : ∑ k ∈ Finset.range n, (k.descFactorial n : ℝ) * (y ^ k / (k.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), Nat.cast_zero, zero_mul]
  rw [hzero, zero_add, tsum_congr fun k ↦ descFactorial_add_mul_pow_div_factorial k n y,
    tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma mul_pos_image_Ioi' {c : ℝ} (hc : 0 < c) :
    (fun u : ℝ ↦ c * u) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨u, hu, hxu⟩ ↦ hxu ▸ mul_pos hc hu,
    fun hx ↦ ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩⟩

private lemma integral_exp_neg_div_sub_mul_rpow {μ t lam : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    (hlam1 : lam < 1) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - (1 - lam) * x) * x ^ (μ - 1) =
      macdonaldKernel μ (t * (1 - lam)) / (1 - lam) ^ μ := by
  have hc : 0 < 1 - lam := sub_pos.mpr hlam1
  have hcinv : 0 < (1 - lam)⁻¹ := inv_pos.mpr hc
  conv_lhs => rw [← mul_pos_image_Ioi' hcinv]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦
      (((hasDerivAt_id' u).const_mul (1 - lam)⁻¹).congr_deriv (mul_one _)).hasDerivWithinAt)
    (mul_right_injective₀ hcinv.ne').injOn]
  have hcongr : ∫ u in Ioi (0 : ℝ), |(1 - lam)⁻¹| •
      (Real.exp (-t / ((1 - lam)⁻¹ * u) - (1 - lam) * ((1 - lam)⁻¹ * u)) *
        ((1 - lam)⁻¹ * u) ^ (μ - 1)) =
      (1 - lam) ^ (-μ) * ∫ u in Ioi (0 : ℝ), Real.exp (-(t * (1 - lam)) / u - u) * u ^ (μ - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [smul_eq_mul, abs_of_pos hcinv, mul_rpow hcinv.le hu.le, inv_rpow hc.le]
    have hexp : -t / ((1 - lam)⁻¹ * u) - (1 - lam) * ((1 - lam)⁻¹ * u) =
        -(t * (1 - lam)) / u - u := by field_simp [hc.ne', hu.ne']
    have hpow : (1 - lam)⁻¹ * ((1 - lam) ^ (μ - 1))⁻¹ = (1 - lam) ^ (-μ) := by
      rw [← rpow_neg hc.le, ← rpow_neg_one, ← rpow_add hc]; congr 1; ring
    rw [hexp]
    linear_combination Real.exp (-(t * (1 - lam)) / u - u) * u ^ (μ - 1) * hpow
  rw [hcongr, ← macdonaldKernel_eq_integral hμ (mul_nonneg ht hc.le), rpow_neg hc.le,
    inv_mul_eq_div]

/-- **Lemma 1**, Eq. `(2.4)`: closed-form formula for the factorial moment
$\gamma_n = \lambda^n \rho_{\nu + n + 1}(t(1 - \lambda)) / (1 - \lambda)^{\nu + n + 1}$. -/
theorem macdonaldFactorialMoment_eq {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (n : ℕ) :
    macdonaldFactorialMoment ν t lam n =
      lam ^ n * macdonaldKernel (ν + (n : ℝ) + 1) (t * (1 - lam)) /
        (1 - lam) ^ (ν + (n : ℝ) + 1) := by
  rw [macdonaldFactorialMoment_eq_tsum_descFactorial hν ht hlam0.le hlam1 n]
  have heq : ∑' k : ℕ, (k.descFactorial n : ℝ) * macdonaldWeight ν t lam k =
      ∑' k : ℕ, (descPochhammer ℝ n).eval (k : ℝ) * macdonaldWeight ν t lam k :=
    tsum_congr fun k ↦ by rw [descPochhammer_eval_eq_descFactorial]
  rw [heq, tsum_eval_mul_macdonaldWeight_eq_integral hν ht hlam0.le hlam1 (descPochhammer ℝ n)]
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
      ∑' k : ℕ, (descPochhammer ℝ n).eval (k : ℝ) * ((lam * x) ^ k / (k.factorial : ℝ)) =
      lam ^ n * ∫ x in Ioi (0 : ℝ),
        Real.exp (-t / x - (1 - lam) * x) * x ^ ((ν + (n : ℝ) + 1) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hinner : ∑' k : ℕ, (descPochhammer ℝ n).eval (k : ℝ) *
        ((lam * x) ^ k / (k.factorial : ℝ)) = (lam * x) ^ n * Real.exp (lam * x) := by
      simpa [descPochhammer_eval_eq_descFactorial] using
        tsum_descFactorial_mul_pow_div_factorial n (lam * x)
    rw [hinner, mul_pow]
    have hexp : Real.exp (-t / x - x) * Real.exp (lam * x) = Real.exp (-t / x - (1 - lam) * x) := by
      rw [← exp_add]; congr 1; ring
    have hpow : x ^ ν * x ^ n = x ^ ((ν + (n : ℝ) + 1) - 1) := by
      rw [← rpow_natCast x n, ← rpow_add hx]; congr 1; ring
    rw [← hexp, ← hpow]; ring
  have hord : 0 < ν + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [hcongr, integral_exp_neg_div_sub_mul_rpow hord ht hlam1, mul_div_assoc]

private lemma pow_eq_sum_stirlingSecond_real (k n : ℕ) :
    (k : ℝ) ^ n = ∑ j ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n j : ℝ) * (k.descFactorial j : ℝ) := by
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n

/-- **Lemma 1**, Eq. `(2.3)`: closed-form formula for the algebraic power moment
$\mu_n = \sum_{j=0}^n S(n, j) \lambda^j \rho_{\nu + j + 1}(t(1 - \lambda)) /
(1 - \lambda)^{\nu + j + 1}$. -/
theorem macdonaldPowerMoment_eq_sum_stirlingSecond {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    macdonaldPowerMoment ν t lam n =
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) *
        (lam ^ j * macdonaldKernel (ν + (j : ℝ) + 1) (t * (1 - lam)) /
          (1 - lam) ^ (ν + (j : ℝ) + 1)) := by
  rw [macdonaldPowerMoment_eq_tsum_macdonaldWeight]
  have hfun : (fun k : ℕ ↦ (k : ℝ) ^ n * macdonaldWeight ν t lam k) =
      fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) * ((k.descFactorial j : ℝ) * macdonaldWeight ν t lam k) := by
    ext k
    rw [pow_eq_sum_stirlingSecond_real, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left, ← macdonaldFactorialMoment_eq_tsum_descFactorial hν ht hlam0.le hlam1 j,
      macdonaldFactorialMoment_eq hν ht hlam0 hlam1 j]
  · intro j _
    have heq : (fun k : ℕ ↦ (Nat.stirlingSecond n j : ℝ) *
        ((k.descFactorial j : ℝ) * macdonaldWeight ν t lam k)) =
        fun k : ℕ ↦ (Nat.stirlingSecond n j : ℝ) *
          ((descPochhammer ℝ j).eval (k : ℝ) * macdonaldWeight ν t lam k) := by
      ext k; rw [descPochhammer_eval_eq_descFactorial]
    rw [heq]
    exact (summable_eval_mul_macdonaldWeight' hν ht hlam0.le hlam1 (descPochhammer ℝ j)).mul_left _

/-! ### Euler differential operators and operational identities `(2.6)` & `(2.13)` -/

/-- Euler differential operator $(x D) f(x) = x f'(x)$. -/
@[expose] noncomputable def eulerOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv f x

theorem eulerOp_def (f : ℝ → ℝ) (x : ℝ) : eulerOp f x = x * deriv f x := rfl

/-- Adjoint Euler differential operator $(D x) f(x) = \frac{d}{dx}(x f(x))$. -/
@[expose] noncomputable def coEulerOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ y * f y) x

theorem coEulerOp_def (f : ℝ → ℝ) (x : ℝ) : coEulerOp f x = deriv (fun y ↦ y * f y) x := rfl

/-- Polynomial differential operator $P(x D) f(x) = \sum_{m=0}^{\deg P} c_m (x D)^m f(x)$. -/
@[expose] noncomputable def polyEulerOp (P : ℝ[X]) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (eulerOp^[m] f x)

theorem polyEulerOp_def (P : ℝ[X]) (f : ℝ → ℝ) (x : ℝ) :
    polyEulerOp P f x =
      ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (eulerOp^[m] f x) := rfl

/-- Alternating adjoint polynomial differential operator
$P(-D x) f(x) = \sum_{m=0}^{\deg P} (-1)^m c_m (D x)^m f(x)$. -/
@[expose] noncomputable def polyNegCoEulerOp (P : ℝ[X]) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (P.natDegree + 1), (-1 : ℝ) ^ m * P.coeff m * (coEulerOp^[m] f x)

theorem polyNegCoEulerOp_def (P : ℝ[X]) (f : ℝ → ℝ) (x : ℝ) :
    polyNegCoEulerOp P f x =
      ∑ m ∈ Finset.range (P.natDegree + 1), (-1 : ℝ) ^ m * P.coeff m * (coEulerOp^[m] f x) := rfl

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} {n j : ℕ}
    (hf : ContDiffAt ℝ n f x) (hj : j < n) :
    DifferentiableAt ℝ (iteratedDeriv j f) x := by
  have h := (hf.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
    (m := j) (Nat.cast_lt.mpr hj) (by simp [uniqueDiffOn_univ])).differentiableAt
    Filter.univ_mem
  rwa [iteratedDerivWithin_univ] at h

/-- Equation `(2.6)`: operational expansion $(x D)^n f(x) = \sum_{j=0}^n S(n, j) x^j D^j f(x)$. -/
theorem iterate_eulerOp_eq_sum_stirlingSecond {f : ℝ → ℝ} {x : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f x) :
    eulerOp^[n] f x =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) * x ^ j * iteratedDeriv j f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', eulerOp_def]
    have hev : eulerOp^[n] f =ᶠ[𝓝 x] fun y ↦
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) * y ^ j * iteratedDeriv j f y := by
      filter_upwards [hf.eventually (by simp)] with y hy
      exact ih (hy.of_le (Nat.cast_le.mpr (Nat.le_succ n)))
    have hderiv_term : ∀ j ∈ Finset.range (n + 1),
        HasDerivAt (fun y : ℝ ↦ (Nat.stirlingSecond n j : ℝ) * y ^ j * iteratedDeriv j f y)
          ((Nat.stirlingSecond n j : ℝ) *
            ((j : ℝ) * x ^ (j - 1) * iteratedDeriv j f x +
              x ^ j * iteratedDeriv (j + 1) f x)) x := by
      intro j hj
      have hd1 := (hasDerivAt_pow j x).const_mul (Nat.stirlingSecond n j : ℝ)
      have hd2 : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv_of_contDiffAt hf (Finset.mem_range.mp hj)).hasDerivAt
      refine (hd1.mul hd2).congr_deriv ?_; ring
    rw [((HasDerivAt.fun_sum hderiv_term).congr_of_eventuallyEq hev).deriv, Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        x * ((Nat.stirlingSecond n j : ℝ) *
          ((j : ℝ) * x ^ (j - 1) * iteratedDeriv j f x +
            x ^ j * iteratedDeriv (j + 1) f x)) =
        (∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) * (j : ℝ) * x ^ j * iteratedDeriv j f x) +
        (∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) * x ^ (j + 1) * iteratedDeriv (j + 1) f x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases j with
      | zero => simp; ring
      | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring
    have hsum1 : ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) * (j : ℝ) * x ^ j * iteratedDeriv j f x =
        ∑ j ∈ Finset.range n,
          (Nat.stirlingSecond n (j + 1) : ℝ) * ((j : ℝ) + 1) *
            x ^ (j + 1) * iteratedDeriv (j + 1) f x := by
      rw [Finset.sum_range_succ']; simp [push_cast]
    rw [hsplit, hsum1, Finset.sum_range_succ _ n, Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ _ n]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero,
      Nat.stirlingSecond_self, Nat.cast_one, one_mul]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ]; push_cast; ring

/-- Equation `(2.13)`: operational expansion
$(D x)^m f(x) = \sum_{k=0}^m S(m + 1, k + 1) x^k D^k f(x)$. -/
theorem iterate_coEulerOp_eq_sum_stirlingSecond {f : ℝ → ℝ} {x : ℝ} (m : ℕ)
    (hf : ContDiffAt ℝ (m + 1) f x) :
    coEulerOp^[m] f x =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * x ^ k * iteratedDeriv k f x := by
  induction m generalizing x with
  | zero => simp [Nat.stirlingSecond_self]
  | succ m ih =>
    rw [Function.iterate_succ_apply', coEulerOp_def]
    have hev : (fun y ↦ y * (coEulerOp^[m] f y)) =ᶠ[𝓝 x] fun y ↦
        ∑ k ∈ Finset.range (m + 1),
          (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * y ^ (k + 1) * iteratedDeriv k f y := by
      filter_upwards [hf.eventually (by simp)] with y hy
      rw [ih (hy.of_le (Nat.cast_le.mpr (Nat.le_succ (m + 1)))), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    have hderiv_term : ∀ k ∈ Finset.range (m + 1),
        HasDerivAt (fun y : ℝ ↦
            (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * y ^ (k + 1) * iteratedDeriv k f y)
          ((Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
            (((k : ℝ) + 1) * x ^ k * iteratedDeriv k f x +
              x ^ (k + 1) * iteratedDeriv (k + 1) f x)) x := by
      intro k hk
      have hd1 : HasDerivAt (fun y : ℝ ↦
            (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * y ^ (k + 1))
          ((Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * (((k : ℝ) + 1) * x ^ k)) x := by
        simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) x).const_mul
          (Nat.stirlingSecond (m + 1) (k + 1) : ℝ)
      have hd2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv_of_contDiffAt hf
          (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))).hasDerivAt
      refine (hd1.mul hd2).congr_deriv ?_; ring
    rw [((HasDerivAt.fun_sum hderiv_term).congr_of_eventuallyEq hev).deriv]
    have hsplit : ∑ k ∈ Finset.range (m + 1), (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
        (((k : ℝ) + 1) * x ^ k * iteratedDeriv k f x +
          x ^ (k + 1) * iteratedDeriv (k + 1) f x) =
        (∑ k ∈ Finset.range (m + 1),
          (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) *
            x ^ k * iteratedDeriv k f x) +
        (∑ k ∈ Finset.range (m + 1),
          (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum1 : ∑ k ∈ Finset.range (m + 1),
        (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) *
          x ^ k * iteratedDeriv k f x =
        (∑ k ∈ Finset.range m,
          (Nat.stirlingSecond (m + 1) (k + 2) : ℝ) * ((k : ℝ) + 2) *
            x ^ (k + 1) * iteratedDeriv (k + 1) f x) +
        (Nat.stirlingSecond (m + 1) 1 : ℝ) * x ^ 0 * iteratedDeriv 0 f x := by
      rw [Finset.sum_range_succ']
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      · simp
    rw [hsplit, hsum1, Finset.sum_range_succ _ m, Finset.sum_range_succ' _ (m + 1),
      Finset.sum_range_succ _ m]
    have hst1 : Nat.stirlingSecond (m + 2) 1 = Nat.stirlingSecond (m + 1) 1 := by
      rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero]; ring
    simp only [hst1, Nat.stirlingSecond_self, Nat.cast_one, one_mul]
    have hmid : (∑ k ∈ Finset.range m,
          (Nat.stirlingSecond (m + 1) (k + 2) : ℝ) * ((k : ℝ) + 2) *
            x ^ (k + 1) * iteratedDeriv (k + 1) f x) +
        (∑ k ∈ Finset.range m,
          (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * x ^ (k + 1) * iteratedDeriv (k + 1) f x) =
        ∑ k ∈ Finset.range m,
          (Nat.stirlingSecond (m + 1 + 1) (k + 1 + 1) : ℝ) *
            x ^ (k + 1) * iteratedDeriv (k + 1) f x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.stirlingSecond_succ_succ (m + 1) (k + 1)]; push_cast; ring
    linear_combination hmid

/-- Action of $(x D)^j$ on $y \mapsto e^{\lambda y}$:
$(x D)^j (e^{\lambda x}) = e^{\lambda x} \sum_{i=0}^j S(j, i) (\lambda x)^i$. -/
theorem iterate_eulerOp_exp_mul (lam : ℝ) (j : ℕ) (x : ℝ) :
    eulerOp^[j] (fun y ↦ Real.exp (lam * y)) x =
      Real.exp (lam * x) *
        ∑ i ∈ Finset.range (j + 1), (Nat.stirlingSecond j i : ℝ) * (lam * x) ^ i := by
  have hcd : ContDiff ℝ j (fun y ↦ Real.exp (lam * y)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  rw [iterate_eulerOp_eq_sum_stirlingSecond j hcd.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [congrFun (iteratedDeriv_exp_const_mul i lam) x, mul_pow]; ring

private lemma iterate_eulerOp_exp_mul_eq_tsum (lam : ℝ) (j : ℕ) (x : ℝ) :
    eulerOp^[j] (fun y ↦ Real.exp (lam * y)) x =
      ∑' k : ℕ, (k : ℝ) ^ j * ((lam * x) ^ k / (k.factorial : ℝ)) := by
  rw [iterate_eulerOp_exp_mul, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      Real.exp (lam * x) * ((Nat.stirlingSecond j i : ℝ) * (lam * x) ^ i) =
        ∑' k : ℕ, (Nat.stirlingSecond j i : ℝ) *
          ((k.descFactorial i : ℝ) * ((lam * x) ^ k / (k.factorial : ℝ))) := fun i _ ↦ by
    rw [tsum_mul_left, tsum_descFactorial_mul_pow_div_factorial i (lam * x)]; ring
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum]
  · refine tsum_congr fun k ↦ ?_
    rw [pow_eq_sum_stirlingSecond_real, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · exact fun i _ ↦ (summable_descFactorial_mul_pow_div_factorial i (lam * x)).mul_left _

private lemma summable_pow_mul_pow_div_factorial (y : ℝ) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * (y ^ k / (k.factorial : ℝ))) := by
  have hfun : (fun k : ℕ ↦ (k : ℝ) ^ m * (y ^ k / (k.factorial : ℝ))) =
      fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1), (Nat.stirlingSecond m i : ℝ) *
        ((k.descFactorial i : ℝ) * (y ^ k / (k.factorial : ℝ))) := by
    ext k
    rw [pow_eq_sum_stirlingSecond_real, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  exact summable_sum fun i _ ↦ (summable_descFactorial_mul_pow_div_factorial i y).mul_left _

private lemma polyEulerOp_iterate_eulerOp_exp_mul (P : ℝ[X]) (lam : ℝ) (j : ℕ) (x : ℝ) :
    polyEulerOp P (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x =
      ∑' k : ℕ, P.eval (k : ℝ) * (k : ℝ) ^ j * ((lam * x) ^ k / (k.factorial : ℝ)) := by
  rw [polyEulerOp_def]
  have hterm : ∀ m ∈ Finset.range (P.natDegree + 1),
      P.coeff m * (eulerOp^[m] (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x) =
        ∑' k : ℕ, P.coeff m * (k : ℝ) ^ m * (k : ℝ) ^ j *
          ((lam * x) ^ k / (k.factorial : ℝ)) := fun m _ ↦ by
    rw [← Function.iterate_add_apply, iterate_eulerOp_exp_mul_eq_tsum, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum]
  · exact tsum_congr fun k ↦ by rw [P.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
  · intro m _
    have heq : (fun k : ℕ ↦ P.coeff m * (k : ℝ) ^ m * (k : ℝ) ^ j *
        ((lam * x) ^ k / (k.factorial : ℝ))) =
        fun k : ℕ ↦ P.coeff m * ((k : ℝ) ^ (m + j) * ((lam * x) ^ k / (k.factorial : ℝ))) :=
      funext fun k ↦ by rw [pow_add]; ring
    rw [heq]; exact (summable_pow_mul_pow_div_factorial (lam * x) (m + j)).mul_left _

private lemma iteratedDeriv_finset_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ → ℝ) {x : ℝ} (j : ℕ) (hf : ∀ i ∈ s, ContDiffAt ℝ j (f i) x) :
    iteratedDeriv j (fun y ↦ ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * iteratedDeriv j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, ContDiffAt ℝ j (f i) x := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul ha')
        (ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul (hs' i hi)),
      iteratedDeriv_const_mul (c a) ha', ih hs']

private lemma iterate_eulerOp_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ)
    {x : ℝ} (m : ℕ) (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) x) :
    eulerOp^[m] (fun y ↦ ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * (eulerOp^[m] (f i) x) := by
  classical
  rw [iterate_eulerOp_eq_sum_stirlingSecond m
    (ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul (hf i hi))]
  have hterm : ∀ i ∈ s, c i * (eulerOp^[m] (f i) x) =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m j : ℝ) * x ^ j * (c i * iteratedDeriv j (f i) x) := fun i hi ↦ by
    rw [iterate_eulerOp_eq_sum_stirlingSecond m (hf i hi), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [iteratedDeriv_finset_sum_const_mul s c f j
    (fun i hi ↦ (hf i hi).of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))),
    Finset.mul_sum]

private lemma lam_pow_mul_polyEulerOp_pow_mul_exp (P : ℝ[X]) (lam : ℝ) (j : ℕ) (x : ℝ) :
    lam ^ j * polyEulerOp P (fun y ↦ y ^ j * Real.exp (lam * y)) x =
      ∑' k : ℕ, P.eval (k : ℝ) * (k.descFactorial j : ℝ) * ((lam * x) ^ k / (k.factorial : ℝ)) := by
  have hrepr : (fun y : ℝ ↦ lam ^ j * (y ^ j * Real.exp (lam * y))) =
      fun y : ℝ ↦ ∑ r ∈ Finset.range (j + 1),
        (descPochhammer ℝ j).coeff r * (eulerOp^[r] (fun z ↦ Real.exp (lam * z)) y) := by
    ext y
    have h1 : lam ^ j * (y ^ j * Real.exp (lam * y)) = (lam * y) ^ j * Real.exp (lam * y) := by
      rw [mul_pow]; ring
    rw [h1, ← tsum_descFactorial_mul_pow_div_factorial j (lam * y)]
    have h2 : (fun k : ℕ ↦ (k.descFactorial j : ℝ) * ((lam * y) ^ k / (k.factorial : ℝ))) =
        fun k : ℕ ↦ ∑ r ∈ Finset.range (j + 1), (descPochhammer ℝ j).coeff r *
          ((k : ℝ) ^ r * ((lam * y) ^ k / (k.factorial : ℝ))) := by
      ext k
      rw [← descPochhammer_eval_eq_descFactorial,
        (descPochhammer ℝ j).eval_eq_sum_range'
          (Nat.lt_succ_of_le (descPochhammer_natDegree ℝ j).le),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h2, Summable.tsum_finsetSum]
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [tsum_mul_left, iterate_eulerOp_exp_mul_eq_tsum]
    · exact fun r _ ↦ (summable_pow_mul_pow_div_factorial (lam * y) r).mul_left _
  have hcd_exp : ∀ r : ℕ, ContDiff ℝ ⊤ (eulerOp^[r] (fun z ↦ Real.exp (lam * z))) := fun r ↦ by
    rw [funext (iterate_eulerOp_exp_mul lam r)]
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_const.mul contDiff_id).pow i))
  have hstep : ∀ m : ℕ,
      lam ^ j * (eulerOp^[m] (fun y ↦ y ^ j * Real.exp (lam * y)) x) =
        ∑' k : ℕ, (k : ℝ) ^ m * (k.descFactorial j : ℝ) *
          ((lam * x) ^ k / (k.factorial : ℝ)) := by
    intro m
    have hlin1 : eulerOp^[m] (fun y ↦ lam ^ j * (y ^ j * Real.exp (lam * y))) x =
        lam ^ j * eulerOp^[m] (fun y ↦ y ^ j * Real.exp (lam * y)) x := by
      simpa using iterate_eulerOp_sum ({0} : Finset ℕ) (fun _ ↦ lam ^ j)
        (fun _ y ↦ y ^ j * Real.exp (lam * y)) (x := x) m
        (fun _ _ ↦ ((contDiff_id.pow j).mul
          (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt)
    rw [← hlin1, hrepr, iterate_eulerOp_sum _ _ _ (x := x) m
      (fun r _ ↦ ((hcd_exp r).of_le le_top).contDiffAt)]
    have hterm : ∀ r ∈ Finset.range (j + 1),
        (descPochhammer ℝ j).coeff r *
          (eulerOp^[m] (eulerOp^[r] (fun z ↦ Real.exp (lam * z))) x) =
          ∑' k : ℕ, (descPochhammer ℝ j).coeff r * (k : ℝ) ^ r * (k : ℝ) ^ m *
            ((lam * x) ^ k / (k.factorial : ℝ)) := fun r _ ↦ by
      rw [← Function.iterate_add_apply, iterate_eulerOp_exp_mul_eq_tsum, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [pow_add]; ring
    rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum]
    · refine tsum_congr fun k ↦ ?_
      have hev := (descPochhammer ℝ j).eval_eq_sum_range'
        (Nat.lt_succ_of_le (descPochhammer_natDegree ℝ j).le) (k : ℝ)
      rw [descPochhammer_eval_eq_descFactorial] at hev
      rw [hev]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · intro r _
      have heq : (fun k : ℕ ↦ (descPochhammer ℝ j).coeff r * (k : ℝ) ^ r * (k : ℝ) ^ m *
          ((lam * x) ^ k / (k.factorial : ℝ))) =
          fun k : ℕ ↦ (descPochhammer ℝ j).coeff r *
            ((k : ℝ) ^ (r + m) * ((lam * x) ^ k / (k.factorial : ℝ))) :=
        funext fun k ↦ by rw [pow_add]; ring
      rw [heq]; exact (summable_pow_mul_pow_div_factorial (lam * x) (r + m)).mul_left _
  rw [polyEulerOp_def, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range (P.natDegree + 1),
      lam ^ j * (P.coeff m * (eulerOp^[m] (fun y ↦ y ^ j * Real.exp (lam * y)) x)) =
        ∑' k : ℕ, P.coeff m * (k : ℝ) ^ m * (k.descFactorial j : ℝ) *
          ((lam * x) ^ k / (k.factorial : ℝ)) := fun m _ ↦ by
    rw [← mul_assoc, mul_comm (lam ^ j), mul_assoc, hstep m, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum]
  · refine tsum_congr fun k ↦ ?_
    rw [P.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
  · intro m _
    have heq : (fun k : ℕ ↦ P.coeff m * (k : ℝ) ^ m * (k.descFactorial j : ℝ) *
        ((lam * x) ^ k / (k.factorial : ℝ))) =
        fun k : ℕ ↦ ∑ r ∈ Finset.range (j + 1),
          (P.coeff m * (descPochhammer ℝ j).coeff r) *
            ((k : ℝ) ^ (m + r) * ((lam * x) ^ k / (k.factorial : ℝ))) := by
      ext k
      have hev := (descPochhammer ℝ j).eval_eq_sum_range'
        (Nat.lt_succ_of_le (descPochhammer_natDegree ℝ j).le) (k : ℝ)
      rw [descPochhammer_eval_eq_descFactorial] at hev
      rw [hev, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_add]; ring
    rw [heq]
    exact summable_sum fun r _ ↦
      (summable_pow_mul_pow_div_factorial (lam * x) (m + r)).mul_left _

/-! ### Theorem 1 `(2.7)`–`(2.8)`: composition orthogonality -/

private lemma tsum_eval_mul_macdonaldWeight_mul_pow_eq_integral {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (P : ℝ[X]) (j : ℕ) :
    ∑' k : ℕ, P.eval (k : ℝ) * macdonaldWeight ν t lam k * (k : ℝ) ^ j =
      ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
        polyEulerOp P (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x := by
  have heq : ∑' k : ℕ, P.eval (k : ℝ) * macdonaldWeight ν t lam k * (k : ℝ) ^ j =
      ∑' k : ℕ, (P * X ^ j).eval (k : ℝ) * macdonaldWeight ν t lam k :=
    tsum_congr fun k ↦ by simp [eval_mul, eval_pow]; ring
  rw [heq, tsum_eval_mul_macdonaldWeight_eq_integral hν ht hlam0 hlam1 (P * X ^ j)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [polyEulerOp_iterate_eulerOp_exp_mul]
  congr 1
  exact tsum_congr fun k ↦ by simp [eval_mul, eval_pow]

/-- **Theorem 1**, Eq. `(2.7)`: equivalence between discrete monomial orthogonality `(1.12)` and
composition orthogonality with respect to $e^{\lambda x}$ under $e^{-t/x - x} x^\nu dx$. -/
theorem tsum_macdonaldOrthoPoly_mul_pow_eq_zero_iff_integral_eulerOp {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    (∀ j < n, ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      macdonaldWeight ν t lam k * (k : ℝ) ^ j = 0) ↔
      ∀ j < n, ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
        polyEulerOp (macdonaldOrthoPoly ν t lam n)
          (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x = 0 := by
  have _ := hn
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [← tsum_eval_mul_macdonaldWeight_mul_pow_eq_integral hν ht.le hlam0.le hlam1]
    exact h j hj
  · rw [tsum_eval_mul_macdonaldWeight_mul_pow_eq_integral hν ht.le hlam0.le hlam1]
    exact h j hj

/-- Unconditional composition orthogonality `(2.7)` for `macdonaldOrthoPoly ν t lam n`. -/
theorem integral_exp_neg_div_mul_polyEulerOp_iterate_eulerOp_eq_zero {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j < n) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
      polyEulerOp (macdonaldOrthoPoly ν t lam n)
        (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x = 0 := by
  rw [← tsum_eval_mul_macdonaldWeight_mul_pow_eq_integral hν ht.le hlam0.le hlam1,
    macdonaldOrthoPoly_def]
  exact tsum_eval_discreteOrthoPoly_mul_weight_mul_pow_eq_zero
    (isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1) hj

private lemma tsum_eval_mul_macdonaldWeight_mul_ascPochhammer_eq_integral {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (P : ℝ[X]) (j : ℕ) :
    ∑' k : ℕ, P.eval (k : ℝ) * macdonaldWeight ν t lam k *
      (ascPochhammer ℝ j).eval (-(k : ℝ)) =
      (-1 : ℝ) ^ j * lam ^ j *
        ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
          polyEulerOp P (fun y ↦ y ^ j * Real.exp (lam * y)) x := by
  have heq : ∑' k : ℕ, P.eval (k : ℝ) * macdonaldWeight ν t lam k *
      (ascPochhammer ℝ j).eval (-(k : ℝ)) =
      (-1 : ℝ) ^ j *
        ∑' k : ℕ, (P * descPochhammer ℝ j).eval (k : ℝ) * macdonaldWeight ν t lam k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [ascPochhammer_eval_neg_eq_descPochhammer, eval_mul]; ring
  rw [heq, tsum_eval_mul_macdonaldWeight_eq_integral hν ht hlam0.le hlam1 (P * descPochhammer ℝ j)]
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
      ∑' k : ℕ, (P * descPochhammer ℝ j).eval (k : ℝ) * ((lam * x) ^ k / (k.factorial : ℝ)) =
      lam ^ j * ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
        polyEulerOp P (fun y ↦ y ^ j * Real.exp (lam * y)) x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hinner : ∑' k : ℕ, (P * descPochhammer ℝ j).eval (k : ℝ) *
        ((lam * x) ^ k / (k.factorial : ℝ)) =
        lam ^ j * polyEulerOp P (fun y ↦ y ^ j * Real.exp (lam * y)) x := by
      rw [lam_pow_mul_polyEulerOp_pow_mul_exp P lam j x]
      exact tsum_congr fun k ↦ by rw [eval_mul, descPochhammer_eval_eq_descFactorial]
    rw [hinner]; ring
  rw [hcongr]; ring

/-- **Theorem 1**, Eq. `(2.8)`: equivalence between discrete rising-Pochhammer orthogonality
`(1.13)` and composition orthogonality on $x^j e^{\lambda x}$. -/
theorem tsum_macdonaldOrthoPoly_mul_ascPochhammer_eq_zero_iff_integral_eulerOp {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    (∀ j < n, ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      macdonaldWeight ν t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0) ↔
      ∀ j < n, ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
        polyEulerOp (macdonaldOrthoPoly ν t lam n)
          (fun y ↦ y ^ j * Real.exp (lam * y)) x = 0 := by
  have _ := hn
  have hne : ∀ j : ℕ, (-1 : ℝ) ^ j * lam ^ j ≠ 0 := fun j ↦
    mul_ne_zero (pow_ne_zero j (by norm_num)) (pow_ne_zero j hlam0.ne')
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have h0 := h j hj
    rw [tsum_eval_mul_macdonaldWeight_mul_ascPochhammer_eq_integral hν ht.le hlam0 hlam1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hne j)
  · rw [tsum_eval_mul_macdonaldWeight_mul_ascPochhammer_eq_integral hν ht.le hlam0 hlam1,
      h j hj, mul_zero]

/-- Unconditional composition orthogonality `(2.8)` for `macdonaldOrthoPoly ν t lam n`. -/
theorem integral_exp_neg_div_mul_polyEulerOp_pow_mul_exp_eq_zero {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j < n) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
      polyEulerOp (macdonaldOrthoPoly ν t lam n)
        (fun y ↦ y ^ j * Real.exp (lam * y)) x = 0 := by
  have hne : (-1 : ℝ) ^ j * lam ^ j ≠ 0 :=
    mul_ne_zero (pow_ne_zero j (by norm_num)) (pow_ne_zero j hlam0.ne')
  have h0 := tsum_eval_discreteOrthoPoly_mul_weight_mul_ascPochhammer_eq_zero
    (isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1) hj
  rw [← macdonaldOrthoPoly_def] at h0
  rw [tsum_eval_mul_macdonaldWeight_mul_ascPochhammer_eq_integral hν ht.le hlam0 hlam1] at h0
  exact (mul_eq_zero.mp h0).resolve_left hne

/-! ### Corollary 1 `(2.10)`–`(2.14)` and Charlier composition `(2.16)` -/

/-- Generalized Laguerre integral kernel $f_n(x; t, \lambda)$ associated with a polynomial $P$
(Eq. `(2.11)`). -/
@[expose] noncomputable def laguerreOrthKernel (ν t : ℝ) (P : ℝ[X]) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (P.natDegree + 1),
    ∑ k ∈ Finset.range (m + 1),
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k + m) * P.coeff m * (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
          (x ^ i * (k.factorial : ℝ) / (i.factorial : ℝ)) *
          (genLaguerre (-ν - 1) (k - i)).eval (t / x)

theorem laguerreOrthKernel_def (ν t : ℝ) (P : ℝ[X]) (x : ℝ) :
    laguerreOrthKernel ν t P x =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        ∑ k ∈ Finset.range (m + 1),
          ∑ i ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (k + m) * P.coeff m * (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
              (x ^ i * (k.factorial : ℝ) / (i.factorial : ℝ)) *
              (genLaguerre (-ν - 1) (k - i)).eval (t / x) := rfl

private lemma genLaguerre_deriv_step (α : ℝ) (r : ℕ) (u : ℝ) :
    u * (derivative (genLaguerre α r)).eval u =
      ((r : ℝ) + 1) * (genLaguerre α (r + 1)).eval u +
        (u - α - 1 - (r : ℝ)) * (genLaguerre α r).eval u := by
  cases r with
  | zero =>
    rw [genLaguerre_zero, derivative_one, genLaguerre_one]
    simp only [Nat.cast_zero, zero_add, eval_zero, mul_zero, one_mul, eval_sub, eval_C, eval_X,
      eval_one, sub_zero]
    ring
  | succ m =>
    have hd := congrArg (fun p : ℝ[X] ↦ p.eval u) (X_mul_derivative_genLaguerre_succ α m)
    have hr := congrArg (fun p : ℝ[X] ↦ p.eval u) (genLaguerre_mul_add_two α m)
    simp only [eval_mul, eval_X, eval_sub, eval_C] at hd hr
    push_cast at hd hr ⊢
    linear_combination hd - hr

/-- Derivative identity $D^r \{e^{-t/x} x^\nu\} = (-1)^r r! e^{-t/x} x^{\nu - r}
L_r^{(-\nu - 1)}(t / x)$ for $x > 0$ and $r \in \mathbb{N}_0$. -/
theorem iteratedDeriv_exp_neg_div_mul_rpow (ν t : ℝ) (r : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv r (fun y ↦ Real.exp (-t / y) * y ^ ν) x =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) * Real.exp (-t / x) * x ^ (ν - (r : ℝ)) *
        (genLaguerre (-ν - 1) r).eval (t / x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (fun y ↦ Real.exp (-t / y) * y ^ ν) =ᶠ[𝓝 x] fun y ↦
        (-1 : ℝ) ^ r * (r.factorial : ℝ) * Real.exp (-t / y) * y ^ (ν - (r : ℝ)) *
          (genLaguerre (-ν - 1) r).eval (t / y) := by
      filter_upwards [eventually_gt_nhds hx] with y hy using ih hy
    have hd_inv : HasDerivAt (fun y : ℝ ↦ t / y) (-t / x ^ 2) x :=
      (((hasDerivAt_inv hx.ne').const_mul t).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (div_eq_mul_inv t y).symm)).congr_deriv (by ring)
    have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-t / y))
        (Real.exp (-t / x) * (t / x ^ 2)) x := by
      have hneg : HasDerivAt (fun y : ℝ ↦ -t / y) (t / x ^ 2) x :=
        (((hasDerivAt_inv hx.ne').const_mul (-t)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ (div_eq_mul_inv (-t) y).symm)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp (-t / x)).comp x hneg
    have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (ν - (r : ℝ)))
        ((ν - (r : ℝ)) * x ^ (ν - (r : ℝ) - 1)) x :=
      hasDerivAt_rpow_const (Or.inl hx.ne')
    have hd_lag : HasDerivAt (fun y : ℝ ↦ (genLaguerre (-ν - 1) r).eval (t / y))
        ((derivative (genLaguerre (-ν - 1) r)).eval (t / x) * (-t / x ^ 2)) x :=
      ((genLaguerre (-ν - 1) r).hasDerivAt (t / x)).comp x hd_inv
    have hd_prod : HasDerivAt (fun y : ℝ ↦
        (-1 : ℝ) ^ r * (r.factorial : ℝ) * Real.exp (-t / y) * y ^ (ν - (r : ℝ)) *
          (genLaguerre (-ν - 1) r).eval (t / y))
        ((-1 : ℝ) ^ r * (r.factorial : ℝ) *
          (((Real.exp (-t / x) * (t / x ^ 2)) * x ^ (ν - (r : ℝ)) +
            Real.exp (-t / x) * ((ν - (r : ℝ)) * x ^ (ν - (r : ℝ) - 1))) *
            (genLaguerre (-ν - 1) r).eval (t / x) +
            (Real.exp (-t / x) * x ^ (ν - (r : ℝ))) *
              ((derivative (genLaguerre (-ν - 1) r)).eval (t / x) * (-t / x ^ 2)))) x := by
      have h1 := ((hd_exp.mul hd_pow).mul hd_lag).const_mul ((-1 : ℝ) ^ r * (r.factorial : ℝ))
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · dsimp only [Pi.mul_apply]; ring
      · dsimp only [Pi.mul_apply]
    rw [(hd_prod.congr_of_eventuallyEq hev).deriv]
    have hp1 : x ^ (ν - (r : ℝ)) = x ^ (ν - ((r + 1 : ℕ) : ℝ)) * x := by
      have hexp : ν - (r : ℝ) = (ν - ((r + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
      rw [hexp, rpow_add hx, rpow_one]
    have hp2 : x ^ (ν - (r : ℝ) - 1) = x ^ (ν - ((r + 1 : ℕ) : ℝ)) := by
      congr 1; push_cast; ring
    have hstep := genLaguerre_deriv_step (-ν - 1) r (t / x)
    have hfac : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hp1, hp2, pow_succ, hfac]
    have halg :
        ((t / x ^ 2) * x + (ν - (r : ℝ))) * (genLaguerre (-ν - 1) r).eval (t / x) +
          x * ((derivative (genLaguerre (-ν - 1) r)).eval (t / x) * (-t / x ^ 2)) =
        -((r : ℝ) + 1) * (genLaguerre (-ν - 1) (r + 1)).eval (t / x) := by
      have h1 : (t / x ^ 2) * x = t / x := by field_simp [hx.ne']
      have h2 : x * ((derivative (genLaguerre (-ν - 1) r)).eval (t / x) * (-t / x ^ 2)) =
          -((t / x) * (derivative (genLaguerre (-ν - 1) r)).eval (t / x)) := by
        field_simp [hx.ne']
      rw [h1, h2, hstep]; ring
    calc (-1 : ℝ) ^ r * (r.factorial : ℝ) *
          (((Real.exp (-t / x) * (t / x ^ 2)) * (x ^ (ν - ((r + 1 : ℕ) : ℝ)) * x) +
            Real.exp (-t / x) * ((ν - (r : ℝ)) * x ^ (ν - ((r + 1 : ℕ) : ℝ)))) *
            (genLaguerre (-ν - 1) r).eval (t / x) +
            (Real.exp (-t / x) * (x ^ (ν - ((r + 1 : ℕ) : ℝ)) * x)) *
              ((derivative (genLaguerre (-ν - 1) r)).eval (t / x) * (-t / x ^ 2)))
        = (-1 : ℝ) ^ r * (r.factorial : ℝ) * Real.exp (-t / x) * x ^ (ν - ((r + 1 : ℕ) : ℝ)) *
            (((t / x ^ 2) * x + (ν - (r : ℝ))) * (genLaguerre (-ν - 1) r).eval (t / x) +
              x * ((derivative (genLaguerre (-ν - 1) r)).eval (t / x) * (-t / x ^ 2))) := by
          ring
      _ = _ := by rw [halg]; ring

private lemma contDiffOn_exp_neg_div_mul_rpow (ν t : ℝ) :
    ContDiffOn ℝ ⊤ (fun y : ℝ ↦ Real.exp (-t / y) * y ^ ν) (Ioi 0) :=
  (Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_const.div contDiffOn_id fun _ (hy : 0 < _) ↦ hy.ne')).mul
    (fun _ (hy : 0 < _) ↦ (contDiffAt_rpow_const_of_ne hy.ne').contDiffWithinAt)

private lemma contDiffOn_exp_neg_div_sub_mul_rpow (ν t : ℝ) :
    ContDiffOn ℝ ⊤ (fun y : ℝ ↦ Real.exp (-t / y - y) * y ^ ν) (Ioi 0) := by
  have heq : (fun y : ℝ ↦ Real.exp (-t / y - y) * y ^ ν) =
      fun y : ℝ ↦ Real.exp (-y) * (Real.exp (-t / y) * y ^ ν) :=
    funext fun y ↦ by rw [sub_eq_add_neg, add_comm, exp_add]; ring
  rw [heq]
  exact ((Real.contDiff_exp.comp contDiff_neg).contDiffOn).mul (contDiffOn_exp_neg_div_mul_rpow ν t)

/-- Evaluation of $P(-D x)\{e^{-t/x - x} x^\nu\} = e^{-t/x - x} x^\nu f_n(x; t, \lambda)$
for $x > 0$ (Eq. `(2.11)` / `(2.13)`). -/
theorem polyNegCoEulerOp_exp_neg_div_mul_rpow (ν t : ℝ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    polyNegCoEulerOp P (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x =
      Real.exp (-t / x - x) * x ^ ν * laguerreOrthKernel ν t P x := by
  rw [polyNegCoEulerOp_def, laguerreOrthKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcd : ContDiffAt ℝ (m + 1) (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x :=
    ((contDiffOn_exp_neg_div_sub_mul_rpow ν t).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le le_top
  rw [iterate_coEulerOp_eq_sum_stirlingSecond m hcd, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfn : (fun y : ℝ ↦ Real.exp (-t / y - y) * y ^ ν) =
      fun y : ℝ ↦ Real.exp (-y) * (Real.exp (-t / y) * y ^ ν) :=
    funext fun y ↦ by rw [sub_eq_add_neg, add_comm, exp_add]; ring
  have hcd1 : ContDiffAt ℝ k (fun y : ℝ ↦ Real.exp (-y)) x :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  have hcd2 : ContDiffAt ℝ k (fun y : ℝ ↦ Real.exp (-t / y) * y ^ ν) x :=
    ((contDiffOn_exp_neg_div_mul_rpow ν t).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le le_top
  rw [hfn, iteratedDeriv_fun_mul hcd1 hcd2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hd_exp : iteratedDeriv i (fun y : ℝ ↦ Real.exp (-y)) x = (-1 : ℝ) ^ i * Real.exp (-x) := by
    simpa using congrFun (iteratedDeriv_exp_const_mul i (-1)) x
  rw [hd_exp, iteratedDeriv_exp_neg_div_mul_rpow ν t (k - i) hx]
  have hchoose : (k.choose i : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) / (i.factorial : ℝ) := by
    have hc : k.choose i * (k - i).factorial * i.factorial = k.factorial := by
      rw [mul_comm (k.choose i * _), ← mul_assoc, mul_comm (i.factorial)]
      exact Nat.choose_mul_factorial_mul_factorial hik
    have hc' : (k.choose i : ℝ) * ((k - i).factorial : ℝ) * (i.factorial : ℝ) =
        (k.factorial : ℝ) := by exact_mod_cast hc
    rw [eq_div_iff (Nat.cast_ne_zero.mpr i.factorial_ne_zero)]; exact hc'
  have hpow_x : x ^ k * x ^ (ν - ((k - i : ℕ) : ℝ)) = x ^ ν * x ^ i := by
    rw [← rpow_natCast x k, ← rpow_natCast x i, ← rpow_add hx, ← rpow_add hx]
    congr 1; rw [Nat.cast_sub hik]; ring
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i) = (-1 : ℝ) ^ (k + m) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hexp_prod : Real.exp (-x) * Real.exp (-t / x) = Real.exp (-t / x - x) := by
    rw [← exp_add]; congr 1; ring
  calc (-1 : ℝ) ^ m * P.coeff m *
        ((Nat.stirlingSecond (m + 1) (k + 1) : ℝ) * x ^ k *
          ((k.choose i : ℝ) * ((-1 : ℝ) ^ i * Real.exp (-x)) *
            ((-1 : ℝ) ^ (k - i) * ((k - i).factorial : ℝ) * Real.exp (-t / x) *
              x ^ (ν - ((k - i : ℕ) : ℝ)) * (genLaguerre (-ν - 1) (k - i)).eval (t / x))))
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i)) *
          (Real.exp (-x) * Real.exp (-t / x)) * (x ^ k * x ^ (ν - ((k - i : ℕ) : ℝ))) *
          ((k.choose i : ℝ) * ((k - i).factorial : ℝ)) *
          P.coeff m * (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
          (genLaguerre (-ν - 1) (k - i)).eval (t / x) := by ring
    _ = _ := by rw [hsign, hexp_prod, hpow_x, hchoose]; ring

private lemma tendsto_finset_sum_zero' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : Filter ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_rpow_mul_exp_sub_nhdsGT_zero (β : ℝ) {t lam : ℝ} (ht : 0 < t)
    (hlam1 : lam < 1) :
    Tendsto (fun x : ℝ ↦ x ^ β * Real.exp (-t / x - (1 - lam) * x)) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < 1 - lam := sub_pos.mpr hlam1
  refine squeeze_zero_norm' ?_
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-β) t ht).comp tendsto_inv_nhdsGT_zero)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos hx _) (exp_pos _)),
    inv_rpow hx.le, ← rpow_neg hx.le, neg_neg]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg hx.le _)
  rw [div_eq_mul_inv]; linarith [mul_pos hc hx]

private lemma tendsto_rpow_mul_exp_sub_atTop (β : ℝ) {t lam : ℝ} (ht : 0 < t)
    (hlam1 : lam < 1) :
    Tendsto (fun x : ℝ ↦ x ^ β * Real.exp (-t / x - (1 - lam) * x)) atTop (𝓝 0) := by
  have hc : 0 < 1 - lam := sub_pos.mpr hlam1
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β (1 - lam) hc)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos hx _) (exp_pos _))]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg hx.le _)
  rw [neg_div]; linarith [div_nonneg ht.le hx.le]

private lemma integrableOn_rpow_mul_exp_sub {β t lam : ℝ} (ht : 0 < t) (hlam1 : lam < 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ β * Real.exp (-t / x - (1 - lam) * x)) (Ioi (0 : ℝ)) := by
  have hc : 0 < 1 - lam := sub_pos.mpr hlam1
  have hcinv : 0 < (1 - lam)⁻¹ := inv_pos.mpr hc
  rw [← mul_pos_image_Ioi' hcinv]
  refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦
      (((hasDerivAt_id' u).const_mul (1 - lam)⁻¹).congr_deriv (mul_one _)).hasDerivWithinAt)
    (mul_right_injective₀ hcinv.ne').injOn
    (fun x : ℝ ↦ x ^ β * Real.exp (-t / x - (1 - lam) * x))).mpr ?_
  have hint := MeasureTheory.Integrable.const_mul
    (integrableOn_macdonaldKernel_integrand_of_pos (β + 1) (mul_pos ht hc))
    ((1 - lam) ^ (-(β + 1)))
  refine MeasureTheory.IntegrableOn.congr_fun hint (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_of_pos hcinv, mul_rpow hcinv.le hu.le, inv_rpow hc.le, add_sub_cancel_right]
  have hexp : -t / ((1 - lam)⁻¹ * u) - (1 - lam) * ((1 - lam)⁻¹ * u) =
      -(t * (1 - lam)) / u - u := by field_simp [hc.ne', hu.ne']
  have hpow : (1 - lam)⁻¹ * ((1 - lam) ^ β)⁻¹ = (1 - lam) ^ (-(β + 1)) := by
    rw [← rpow_neg hc.le, ← rpow_neg_one, ← rpow_add hc]; congr 1; ring
  rw [hexp, ← hpow]; ring

private lemma integrableOn_finset_sum_Ioi' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    IntegrableOn (fun x : ℝ ↦ ∑ i ∈ s, f i x) (Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_rpow_mul_exp_neg_div_sub (γ t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ γ * Real.exp (-t / y - y))
      ((γ * x ^ (γ - 1) - x ^ γ + t * x ^ (γ - 2)) * Real.exp (-t / x - x)) x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ γ) (γ * x ^ (γ - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_inv : HasDerivAt (fun y : ℝ ↦ -t / y - y) (t / x ^ 2 - 1) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -t / y) (t / x ^ 2) x :=
      (((hasDerivAt_inv hx.ne').const_mul (-t)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (div_eq_mul_inv (-t) y).symm)).congr_deriv (by ring)
    exact (h1.sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-t / y - y))
      (Real.exp (-t / x - x) * (t / x ^ 2 - 1)) x :=
    (Real.hasDerivAt_exp _).comp x hd_inv
  refine (hd1.mul hd2).congr_deriv ?_
  have hp0 : x ^ γ = x ^ (γ - 2) * x ^ 2 := by
    have hexp : γ = (γ - 2) + 2 := by ring
    conv_lhs => rw [hexp, rpow_add hx, rpow_two]
  rw [hp0]; field_simp [hx.ne']; ring

private lemma reindex_finset_prod_rpow (S : Finset (ℕ × ℕ)) (cb : ℕ × ℕ → ℝ × ℝ) :
    ∃ (N : ℕ) (c β : ℕ → ℝ), ∀ (x E : ℝ),
      ∑ p ∈ S, (cb p).1 * (x ^ (cb p).2 * E) =
        ∑ n ∈ Finset.range N, c n * (x ^ (β n) * E) := by
  let e := S.equivFin
  refine ⟨S.card,
    fun n ↦ if hn : n < S.card then (cb (e.symm ⟨n, hn⟩).1).1 else 0,
    fun n ↦ if hn : n < S.card then (cb (e.symm ⟨n, hn⟩).1).2 else 0,
    fun x E ↦ ?_⟩
  rw [← Finset.sum_coe_sort S,
    ← Equiv.sum_comp e.symm (fun i : S ↦ (cb i.1).1 * (x ^ (cb i.1).2 * E)),
    Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n < S.card <;> simp [hn]

private lemma exists_rpow_sum_coEulerOp (ν t : ℝ) (r : ℕ) :
    ∃ (N : ℕ) (c β : ℕ → ℝ),
      ∀ x : ℝ, 0 < x →
        coEulerOp^[r] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x =
          ∑ n ∈ Finset.range N, c n * (x ^ (β n) * Real.exp (-t / x - x)) := by
  induction r with
  | zero => exact ⟨1, fun _ ↦ 1, fun _ ↦ ν, fun x _ ↦ by simp [mul_comm]⟩
  | succ r ih =>
    obtain ⟨N, c, β, hih⟩ := ih
    obtain ⟨N', c', β', hreindex⟩ := reindex_finset_prod_rpow (Finset.range N ×ˢ Finset.range 3)
      (fun p ↦ (if p.2 = 0 then c p.1 * (β p.1 + 1) else if p.2 = 1 then -c p.1 else c p.1 * t,
        if p.2 = 0 then β p.1 else if p.2 = 1 then β p.1 + 1 else β p.1 - 1))
    refine ⟨N', c', β', fun x hx ↦ ?_⟩
    rw [Function.iterate_succ_apply', coEulerOp_def]
    have hev : (fun y ↦ y * coEulerOp^[r] (fun z ↦ Real.exp (-t / z - z) * z ^ ν) y) =ᶠ[𝓝 x]
        fun y ↦ ∑ k ∈ Finset.range N, c k * (y ^ (β k + 1) * Real.exp (-t / y - y)) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [hih y hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hy1 : y * y ^ (β k) = y ^ (β k + 1) := by rw [add_comm, rpow_add hy, rpow_one]
      linear_combination c k * Real.exp (-t / y - y) * hy1
    have hderiv_sum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range N) ↦
      (hasDerivAt_rpow_mul_exp_neg_div_sub (β k + 1) t hx).const_mul (c k)
    rw [(hderiv_sum.congr_of_eventuallyEq hev).deriv,
      ← hreindex x (Real.exp (-t / x - x)), Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, one_ne_zero, Nat.reduceEqDiff, add_sub_cancel_right,
      show ∀ b : ℝ, b + 1 - 2 = b - 1 by intro b; ring]
    ring

private lemma exists_rpow_sum_coEulerOp_mul_eulerOp (ν t lam : ℝ) (r s : ℕ) :
    ∃ (N : ℕ) (c β : ℕ → ℝ),
      ∀ x : ℝ, 0 < x →
        coEulerOp^[r] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
          eulerOp^[s] (fun y ↦ Real.exp (lam * y)) x =
          ∑ n ∈ Finset.range N, c n * (x ^ (β n) * Real.exp (-t / x - (1 - lam) * x)) := by
  obtain ⟨N₀, c₀, β₀, hr⟩ := exists_rpow_sum_coEulerOp ν t r
  obtain ⟨N', c', β', hreindex⟩ := reindex_finset_prod_rpow
    (Finset.range N₀ ×ˢ Finset.range (s + 1))
    (fun p ↦ (c₀ p.1 * ((Nat.stirlingSecond s p.2 : ℝ) * lam ^ p.2), β₀ p.1 + (p.2 : ℝ)))
  refine ⟨N', c', β', fun x hx ↦ ?_⟩
  rw [hr x hx, iterate_eulerOp_exp_mul lam s x, Finset.sum_mul,
    ← hreindex x (Real.exp (-t / x - (1 - lam) * x)), Finset.sum_product]
  refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  have hexp : Real.exp (-t / x - x) * Real.exp (lam * x) = Real.exp (-t / x - (1 - lam) * x) := by
    rw [← exp_add]; congr 1; ring
  have hpow : x ^ (β₀ k) * x ^ j = x ^ (β₀ k + (j : ℝ)) := by
    rw [← rpow_natCast x j, ← rpow_add hx]
  rw [mul_pow, ← hpow, ← hexp]; ring

private lemma differentiableAt_iterate_coEulerOp_exp_neg_div_sub_mul_rpow (ν t : ℝ) (r : ℕ)
    {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ
      (coEulerOp^[r] (fun y : ℝ ↦ Real.exp (-t / y - y) * y ^ ν)) x := by
  have hev : coEulerOp^[r] (fun y : ℝ ↦ Real.exp (-t / y - y) * y ^ ν) =ᶠ[𝓝 x]
      fun y : ℝ ↦ ∑ k ∈ Finset.range (r + 1),
        (Nat.stirlingSecond (r + 1) (k + 1) : ℝ) * y ^ k *
          iteratedDeriv k (fun z : ℝ ↦ Real.exp (-t / z - z) * z ^ ν) y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hcd : ContDiffAt ℝ (r + 1) (fun z : ℝ ↦ Real.exp (-t / z - z) * z ^ ν) y :=
      ((contDiffOn_exp_neg_div_sub_mul_rpow ν t).contDiffAt (isOpen_Ioi.mem_nhds hy)).of_le le_top
    exact iterate_coEulerOp_eq_sum_stirlingSecond r hcd
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  refine (differentiableAt_const _ |>.mul (differentiableAt_id.pow k)).mul ?_
  have hcd : ContDiffAt ℝ (k + 1) (fun z : ℝ ↦ Real.exp (-t / z - z) * z ^ ν) x :=
    ((contDiffOn_exp_neg_div_sub_mul_rpow ν t).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le le_top
  exact differentiableAt_iteratedDeriv_of_contDiffAt hcd (Nat.lt_succ_self k)

private lemma differentiableAt_iterate_eulerOp_exp_mul (lam : ℝ) (s : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (eulerOp^[s] (fun y ↦ Real.exp (lam * y))) x := by
  rw [funext (iterate_eulerOp_exp_mul lam s)]
  exact ((Real.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)) x).mul
    (DifferentiableAt.fun_sum fun i _ ↦
      differentiableAt_const _ |>.mul ((differentiableAt_const _ |>.mul differentiableAt_id).pow i))

private lemma ibp_eulerOp_step {u v : ℝ → ℝ}
    (hu : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ v x)
    (hint1 : IntegrableOn (fun x ↦ u x * eulerOp v x) (Ioi (0 : ℝ)))
    (hint2 : IntegrableOn (fun x ↦ coEulerOp u x * v x) (Ioi (0 : ℝ)))
    (hlim0 : Tendsto (fun x ↦ x * u x * v x) (𝓝[>] 0) (𝓝 0))
    (hlimTop : Tendsto (fun x ↦ x * u x * v x) atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), u x * eulerOp v x = - ∫ x in Ioi (0 : ℝ), coEulerOp u x * v x := by
  have hint_prod : IntegrableOn
      (fun x ↦ deriv ((fun y : ℝ ↦ y) * u) x * v x + ((fun y : ℝ ↦ y) * u) x * deriv v x)
      (Ioi (0 : ℝ)) := by
    convert hint2.add hint1 using 2 with x
    change deriv (fun y ↦ y * u y) x * v x + (x * u x) * deriv v x =
      coEulerOp u x * v x + u x * eulerOp v x
    rw [coEulerOp_def, eulerOp_def]; ring
  have hibp := integral_Ioi_deriv_mul_eq_sub
    (fun x hx ↦ (differentiableAt_id.mul (hu x hx)).hasDerivAt)
    (fun x hx ↦ (hv x hx).hasDerivAt)
    hint_prod hlim0 hlimTop
  rw [sub_self] at hibp
  have hibp' : ∫ x in Ioi (0 : ℝ), (coEulerOp u x * v x + u x * eulerOp v x) = 0 := by
    convert hibp using 2
    ext x
    change coEulerOp u x * v x + u x * eulerOp v x =
      deriv (fun y ↦ y * u y) x * v x + (x * u x) * deriv v x
    rw [coEulerOp_def, eulerOp_def]; ring
  rw [integral_add hint2 hint1] at hibp'
  linarith

private lemma ibp_iterate_eulerOp_aux (ν : ℝ) {t lam : ℝ} (ht : 0 < t) (hlam : lam < 1)
    (r s : ℕ) :
    ∫ x in Ioi (0 : ℝ),
      coEulerOp^[r] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
        eulerOp^[s] (fun y ↦ Real.exp (lam * y)) x =
    (-1 : ℝ) ^ s * ∫ x in Ioi (0 : ℝ),
      coEulerOp^[r + s] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
        Real.exp (lam * x) := by
  have hint_rs : ∀ a b : ℕ, IntegrableOn (fun x : ℝ ↦
      coEulerOp^[a] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
        eulerOp^[b] (fun y ↦ Real.exp (lam * y)) x) (Ioi (0 : ℝ)) := by
    intro a b
    obtain ⟨N, c, β, hrepr⟩ := exists_rpow_sum_coEulerOp_mul_eulerOp ν t lam a b
    refine (integrableOn_finset_sum_Ioi' (Finset.range N)
      (fun n x ↦ c n * (x ^ (β n) * Real.exp (-t / x - (1 - lam) * x)))
      fun n _ ↦ (integrableOn_rpow_mul_exp_sub (β := β n) ht hlam).const_mul (c n)).congr_fun
      (fun x (hx : 0 < x) ↦ (hrepr x hx).symm) measurableSet_Ioi
  have hlim_pt : ∀ (N : ℕ) (c β : ℕ → ℝ) (x : ℝ), 0 < x →
      x * ∑ n ∈ Finset.range N, c n * (x ^ (β n) * Real.exp (-t / x - (1 - lam) * x)) =
        ∑ n ∈ Finset.range N, c n * (x ^ (β n + 1) * Real.exp (-t / x - (1 - lam) * x)) := by
    intro N c β x hx
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hx1 : x * x ^ (β n) = x ^ (β n + 1) := by rw [add_comm, rpow_add hx, rpow_one]
    linear_combination c n * Real.exp (-t / x - (1 - lam) * x) * hx1
  have hlim0_rs : ∀ a b : ℕ, Tendsto (fun x : ℝ ↦
      x * coEulerOp^[a] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
        eulerOp^[b] (fun y ↦ Real.exp (lam * y)) x) (𝓝[>] 0) (𝓝 0) := by
    intro a b
    obtain ⟨N, c, β, hrepr⟩ := exists_rpow_sum_coEulerOp_mul_eulerOp ν t lam a b
    rw [tendsto_congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [mul_assoc, hrepr x hx, hlim_pt N c β x hx])]
    exact tendsto_finset_sum_zero' (Finset.range N) fun n _ ↦ by
      simpa using (tendsto_rpow_mul_exp_sub_nhdsGT_zero (β n + 1) ht hlam).const_mul (c n)
  have hlimTop_rs : ∀ a b : ℕ, Tendsto (fun x : ℝ ↦
      x * coEulerOp^[a] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
        eulerOp^[b] (fun y ↦ Real.exp (lam * y)) x) atTop (𝓝 0) := by
    intro a b
    obtain ⟨N, c, β, hrepr⟩ := exists_rpow_sum_coEulerOp_mul_eulerOp ν t lam a b
    rw [tendsto_congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
      rw [mul_assoc, hrepr x hx, hlim_pt N c β x hx])]
    exact tendsto_finset_sum_zero' (Finset.range N) fun n _ ↦ by
      simpa using (tendsto_rpow_mul_exp_sub_atTop (β n + 1) ht hlam).const_mul (c n)
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    have h1 : eulerOp^[s + 1] (fun y ↦ Real.exp (lam * y)) =
        eulerOp (eulerOp^[s] (fun y ↦ Real.exp (lam * y))) := Function.iterate_succ_apply' _ _ _
    have h2 : coEulerOp^[r + 1] (fun y : ℝ ↦ Real.exp (-t / y - y) * y ^ ν) =
        coEulerOp (coEulerOp^[r] (fun y : ℝ ↦ Real.exp (-t / y - y) * y ^ ν)) :=
      Function.iterate_succ_apply' _ _ _
    have hstep : ∫ x in Ioi (0 : ℝ),
        coEulerOp^[r] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
          eulerOp^[s + 1] (fun y ↦ Real.exp (lam * y)) x =
        - ∫ x in Ioi (0 : ℝ),
          coEulerOp^[r + 1] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
            eulerOp^[s] (fun y ↦ Real.exp (lam * y)) x := by
      rw [h1, h2]
      exact ibp_eulerOp_step
        (fun x hx ↦ differentiableAt_iterate_coEulerOp_exp_neg_div_sub_mul_rpow ν t r hx)
        (fun x _ ↦ differentiableAt_iterate_eulerOp_exp_mul lam s x)
        (by simpa [h1] using hint_rs r (s + 1))
        (by simpa [h2] using hint_rs (r + 1) s)
        (hlim0_rs r s) (hlimTop_rs r s)
    rw [hstep, ih (r + 1), pow_succ, show r + 1 + s = r + (s + 1) by omega]; ring

private lemma ibp_iterate_eulerOp (ν : ℝ) {t lam : ℝ} (ht : 0 < t) (hlam : lam < 1)
    (m j : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
      eulerOp^[m] (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x =
    (-1 : ℝ) ^ m * ∫ x in Ioi (0 : ℝ),
      coEulerOp^[m] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
        eulerOp^[j] (fun y ↦ Real.exp (lam * y)) x := by
  have h1 := ibp_iterate_eulerOp_aux ν ht hlam 0 (m + j)
  have h2 := ibp_iterate_eulerOp_aux ν ht hlam m j
  simp only [Function.iterate_zero, id_eq, zero_add] at h1
  rw [← Function.iterate_add_apply, h1, h2, pow_add]; ring

/-- Equation `(2.12)`: integration by parts shifting $P(x D)$ onto $e^{-t/x - x} x^\nu$ as
$P(-D x)$. -/
theorem integral_exp_neg_div_mul_polyEulerOp_eq_polyNegCoEulerOp {ν t lam : ℝ} (ht : 0 < t)
    (hlam : lam < 1) (P : ℝ[X]) (j : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
      polyEulerOp P (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x =
    ∫ x in Ioi (0 : ℝ),
      polyNegCoEulerOp P (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
        eulerOp^[j] (fun y ↦ Real.exp (lam * y)) x := by
  have hint_m : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ Real.exp (-t / x - x) * x ^ ν *
      eulerOp^[m] (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x) (Ioi (0 : ℝ)) := by
    intro m
    obtain ⟨N, c, β, hrepr⟩ := exists_rpow_sum_coEulerOp_mul_eulerOp ν t lam 0 (m + j)
    refine (integrableOn_finset_sum_Ioi' (Finset.range N)
      (fun n x ↦ c n * (x ^ (β n) * Real.exp (-t / x - (1 - lam) * x)))
      fun n _ ↦ (integrableOn_rpow_mul_exp_sub (β := β n) ht hlam).const_mul (c n)).congr_fun
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have h0 := hrepr x hx
    simp only [Function.iterate_zero, id_eq] at h0
    rw [← Function.iterate_add_apply, h0]
  have hint_co : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦
      coEulerOp^[m] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
        eulerOp^[j] (fun y ↦ Real.exp (lam * y)) x) (Ioi (0 : ℝ)) := by
    intro m
    obtain ⟨N, c, β, hrepr⟩ := exists_rpow_sum_coEulerOp_mul_eulerOp ν t lam m j
    refine (integrableOn_finset_sum_Ioi' (Finset.range N)
      (fun n x ↦ c n * (x ^ (β n) * Real.exp (-t / x - (1 - lam) * x)))
      fun n _ ↦ (integrableOn_rpow_mul_exp_sub (β := β n) ht hlam).const_mul (c n)).congr_fun
      (fun x (hx : 0 < x) ↦ (hrepr x hx).symm) measurableSet_Ioi
  have h1 : (fun x : ℝ ↦ Real.exp (-t / x - x) * x ^ ν *
      polyEulerOp P (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x) =
      fun x : ℝ ↦ ∑ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * (Real.exp (-t / x - x) * x ^ ν *
          eulerOp^[m] (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x) :=
    funext fun x ↦ by
      rw [polyEulerOp_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (fun x : ℝ ↦ polyNegCoEulerOp P (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
      eulerOp^[j] (fun y ↦ Real.exp (lam * y)) x) =
      fun x : ℝ ↦ ∑ m ∈ Finset.range (P.natDegree + 1),
        ((-1 : ℝ) ^ m * P.coeff m) *
          (coEulerOp^[m] (fun y ↦ Real.exp (-t / y - y) * y ^ ν) x *
            eulerOp^[j] (fun y ↦ Real.exp (lam * y)) x) :=
    funext fun x ↦ by
      rw [polyNegCoEulerOp_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, MeasureTheory.integral_finsetSum _ (fun m _ ↦ (hint_m m).const_mul _),
    MeasureTheory.integral_finsetSum _ (fun m _ ↦ (hint_co m).const_mul _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, ibp_iterate_eulerOp ν ht hlam m j]; ring

/-- Equation `(2.14)`: rewrites the composition-orthogonality integral in terms of
`laguerreOrthKernel` and Stirling numbers of the second kind. -/
theorem integral_exp_neg_div_mul_polyEulerOp_iterate_eulerOp_eq_laguerre {ν t lam : ℝ}
    (ht : 0 < t) (hlam : lam < 1) (P : ℝ[X]) (j : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-t / x - x) * x ^ ν *
      polyEulerOp P (eulerOp^[j] (fun y ↦ Real.exp (lam * y))) x =
    ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
      laguerreOrthKernel ν t P x * x ^ ν *
      ∑ i ∈ Finset.range (j + 1), (Nat.stirlingSecond j i : ℝ) * (lam * x) ^ i := by
  rw [integral_exp_neg_div_mul_polyEulerOp_eq_polyNegCoEulerOp ht hlam P j]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [polyNegCoEulerOp_exp_neg_div_mul_rpow ν t P hx, iterate_eulerOp_exp_mul lam j x]
  have hexp : Real.exp (-t / x - x) * Real.exp (lam * x) = Real.exp (-(1 - lam) * x - t / x) := by
    rw [← exp_add]; congr 1; ring
  rw [← hexp]; ring

private lemma integrableOn_laguerreOrthKernel_mul_rpow {ν t lam : ℝ} (ht : 0 < t)
    (hlam : lam < 1) (P : ℝ[X]) (i : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 - lam) * x - t / x) *
      laguerreOrthKernel ν t P x * x ^ (ν + (i : ℝ))) (Ioi (0 : ℝ)) := by
  let coeff4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun m k r d ↦
    (-1 : ℝ) ^ (k + m) * P.coeff m * (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
      ((k.factorial : ℝ) / (r.factorial : ℝ)) *
      (genLaguerre (-ν - 1) (k - r)).coeff d * t ^ d
  refine (integrableOn_finset_sum_Ioi' (Finset.range (P.natDegree + 1)) _ fun m _ ↦
    integrableOn_finset_sum_Ioi' (Finset.range (m + 1)) _ fun k _ ↦
      integrableOn_finset_sum_Ioi' (Finset.range (k + 1)) _ fun r _ ↦
        integrableOn_finset_sum_Ioi' (Finset.range ((genLaguerre (-ν - 1) (k - r)).natDegree + 1))
          _ fun d _ ↦ (integrableOn_rpow_mul_exp_sub
            (β := ν + (i : ℝ) + (r : ℝ) - (d : ℝ)) ht hlam).const_mul (coeff4 m k r d)).congr_fun
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [laguerreOrthKernel_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr (M := ℝ) rfl fun m _ ↦ Finset.sum_congr (M := ℝ) rfl fun k _ ↦
    Finset.sum_congr (M := ℝ) rfl fun r _ ↦ ?_
  rw [(genLaguerre (-ν - 1) (k - r)).eval_eq_sum_range]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr (M := ℝ) rfl fun d _ ↦ ?_
  have hpow : x ^ r * (t / x) ^ d * x ^ (ν + (i : ℝ)) =
      t ^ d * x ^ (ν + (i : ℝ) + (r : ℝ) - (d : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, ← rpow_natCast x r, ← rpow_natCast x d, ← rpow_neg hx.le]
    calc x ^ (r : ℝ) * (t ^ d * x ^ (-(d : ℝ))) * x ^ (ν + (i : ℝ))
        = t ^ d * (x ^ (ν + (i : ℝ)) * x ^ (r : ℝ) * x ^ (-(d : ℝ))) := by ring
      _ = t ^ d * x ^ (ν + (i : ℝ) + (r : ℝ) - (d : ℝ)) := by
        rw [← rpow_add hx, ← rpow_add hx]; ring
  have hexp : Real.exp (-(1 - lam) * x - t / x) = Real.exp (-t / x - (1 - lam) * x) := by
    congr 1; ring
  dsimp only [coeff4]
  symm
  calc Real.exp (-(1 - lam) * x - t / x) *
        ((-1 : ℝ) ^ (k + m) * P.coeff m * (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
          (x ^ r * (k.factorial : ℝ) / (r.factorial : ℝ)) *
          ((genLaguerre (-ν - 1) (k - r)).coeff d * (t / x) ^ d)) * x ^ (ν + (i : ℝ))
      = (-1 : ℝ) ^ (k + m) * P.coeff m * (Nat.stirlingSecond (m + 1) (k + 1) : ℝ) *
          ((k.factorial : ℝ) / (r.factorial : ℝ)) *
          (genLaguerre (-ν - 1) (k - r)).coeff d *
          (x ^ r * (t / x) ^ d * x ^ (ν + (i : ℝ))) *
          Real.exp (-(1 - lam) * x - t / x) := by ring
    _ = _ := by rw [hpow, hexp]; ring

private lemma integral_laguerreOrthKernel_iff_stirling_sum {ν t lam : ℝ} (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (P : ℝ[X]) (n : ℕ) :
    (∀ j < n, ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
      laguerreOrthKernel ν t P x * x ^ ν *
      ∑ i ∈ Finset.range (j + 1), (Nat.stirlingSecond j i : ℝ) * (lam * x) ^ i = 0) ↔
    ∀ j < n, ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
      laguerreOrthKernel ν t P x * x ^ (ν + (j : ℝ)) = 0 := by
  let I : ℕ → ℝ := fun i ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
    laguerreOrthKernel ν t P x * x ^ (ν + (i : ℝ))
  have hrel : ∀ j : ℕ, ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
      laguerreOrthKernel ν t P x * x ^ ν *
      ∑ i ∈ Finset.range (j + 1), (Nat.stirlingSecond j i : ℝ) * (lam * x) ^ i =
      ∑ i ∈ Finset.range (j + 1), (Nat.stirlingSecond j i : ℝ) * lam ^ i * I i := by
    intro j
    have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
        laguerreOrthKernel ν t P x * x ^ ν *
        ∑ i ∈ Finset.range (j + 1), (Nat.stirlingSecond j i : ℝ) * (lam * x) ^ i =
        ∫ x in Ioi (0 : ℝ), ∑ i ∈ Finset.range (j + 1),
          ((Nat.stirlingSecond j i : ℝ) * lam ^ i) *
            (Real.exp (-(1 - lam) * x - t / x) * laguerreOrthKernel ν t P x *
              x ^ (ν + (i : ℝ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : x ^ ν * x ^ i = x ^ (ν + (i : ℝ)) := by rw [← rpow_natCast x i, ← rpow_add hx]
      rw [mul_pow, ← hpow]; ring
    rw [hcongr, MeasureTheory.integral_finsetSum _ (fun i _ ↦
      (integrableOn_laguerreOrthKernel_mul_rpow ht hlam1 P i).const_mul _)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  simp_rw [hrel]
  refine ⟨fun h j ↦ ?_, fun h j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_⟩
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hj0 := h j hj
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
        rw [show I i = 0 from ih i (Finset.mem_range.mp hi)
          (lt_trans (Finset.mem_range.mp hi) hj), mul_zero],
        zero_add, Nat.stirlingSecond_self, Nat.cast_one, one_mul] at hj0
      exact (mul_eq_zero.mp hj0).resolve_left (pow_ne_zero j hlam0.ne')
  · rw [show I i = 0 from h i (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj),
      mul_zero]

/-- **Corollary 1** (equivalence with `(1.12)`): discrete monomial orthogonality of
$P_n^\nu(x; t, \lambda)$ is equivalent to generalized Laguerre integral orthogonality `(2.10)`. -/
theorem tsum_macdonaldOrthoPoly_mul_pow_eq_zero_iff_integral_laguerreOrthKernel {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    (∀ j < n, ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      macdonaldWeight ν t lam k * (k : ℝ) ^ j = 0) ↔
      ∀ j < n, ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
        laguerreOrthKernel ν t (macdonaldOrthoPoly ν t lam n) x * x ^ (ν + (j : ℝ)) = 0 := by
  rw [tsum_macdonaldOrthoPoly_mul_pow_eq_zero_iff_integral_eulerOp hν ht hlam0 hlam1 hn]
  simp_rw [integral_exp_neg_div_mul_polyEulerOp_iterate_eulerOp_eq_laguerre ht hlam1]
  exact integral_laguerreOrthKernel_iff_stirling_sum ht hlam0 hlam1 _ n

/-- **Corollary 1**, Eq. `(2.10)`: generalized Laguerre integral orthogonality
$\int_0^\infty e^{-(1 - \lambda)x - t/x} f_n(x; t, \lambda) x^{\nu + j} dx = 0$ for $j < n$. -/
theorem integral_exp_neg_mul_laguerreOrthKernel_mul_rpow_eq_zero {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j < n) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
      laguerreOrthKernel ν t (macdonaldOrthoPoly ν t lam n) x * x ^ (ν + (j : ℝ)) = 0 := by
  refine (tsum_macdonaldOrthoPoly_mul_pow_eq_zero_iff_integral_laguerreOrthKernel hν ht hlam0 hlam1
    (by omega : 1 ≤ n)).mp (fun _ hi ↦ ?_) j hj
  rw [macdonaldOrthoPoly_def]
  exact tsum_eval_discreteOrthoPoly_mul_weight_mul_pow_eq_zero
    (isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1) hi

/-- **Corollary 1** (equivalence with `(1.13)`): discrete rising-Pochhammer orthogonality of
$P_n^\nu(x; t, \lambda)$ is equivalent to generalized Laguerre integral orthogonality `(2.10)`. -/
theorem tsum_macdonaldOrthoPoly_mul_ascPochhammer_eq_zero_iff_integral_laguerreOrthKernel
    {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ j < n, ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      macdonaldWeight ν t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0) ↔
      ∀ j < n, ∫ x in Ioi (0 : ℝ), Real.exp (-(1 - lam) * x - t / x) *
        laguerreOrthKernel ν t (macdonaldOrthoPoly ν t lam n) x * x ^ (ν + (j : ℝ)) = 0 := by
  have _ := hn
  refine ⟨fun _ j hj ↦
    integral_exp_neg_mul_laguerreOrthKernel_mul_rpow_eq_zero hν ht hlam0 hlam1 hj,
    fun _ j hj ↦ ?_⟩
  rw [macdonaldOrthoPoly_def]
  exact tsum_eval_discreteOrthoPoly_mul_weight_mul_ascPochhammer_eq_zero
    (isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1) hj

/-- Charlier-type composition representation of `discreteInner (macdonaldWeight ν t lam)` via
iterated right-sided Weyl fractional integrals $(\lambda I_-)^k \{\rho_{\nu + 1}(t)\} / k!$
for $0 < t$ (Eq. `(2.16)`). -/
theorem discreteInner_eq_tsum_iterate_weylRightIntegral (ν lam : ℝ) {t : ℝ} (ht : 0 < t)
    (P Q : ℝ[X]) :
    discreteInner (macdonaldWeight ν t lam) P Q =
      ∑' k : ℕ, P.eval (k : ℝ) * Q.eval (k : ℝ) *
        (((fun f ↦ lam • weylRightIntegral 1 f)^[k] (macdonaldKernel (ν + 1))) t /
          (k.factorial : ℝ)) := by
  rw [discreteInner_def]
  refine tsum_congr fun k ↦ ?_
  rw [iterate_smul_weylRightIntegral_one_macdonaldKernel ν lam k ht, macdonaldWeight_def]
  ring

/-- Equation `(2.16)`: Charlier-type composition orthonormality of $P_n^\nu(x; t, \lambda)$ with
respect to $(\lambda I_-)^k \{\rho_{\nu + 1}(t)\} / k!$ on $-1 < \nu$, $0 < t$,
$0 < \lambda < 1$. -/
theorem tsum_macdonaldOrthoPoly_mul_iterate_weylRightIntegral_eq_ite {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n m : ℕ) :
    ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      (macdonaldOrthoPoly ν t lam m).eval (k : ℝ) *
      (((fun f ↦ lam • weylRightIntegral 1 f)^[k] (macdonaldKernel (ν + 1))) t /
        (k.factorial : ℝ)) =
      if n = m then 1 else 0 := by
  rw [← discreteInner_eq_tsum_iterate_weylRightIntegral ν lam ht,
    discreteInner_macdonaldOrthoPoly hν ht.le hlam0 hlam1 n m]

end Papers.arxiv_2107_00943

end
