module

/- Source paper attribution (adapted work):
Dae San Kim, Hye Kyung Kim, Taekyun Kim, Hyunseok Lee, and Seongho Park,
"Multi-Lah numbers and multi-Stirling numbers of the first kind", arXiv:2106.10917 (2021-06-21),
https://arxiv.org/abs/2106.10917. Copyright (c) 2021 the authors.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.LahBell
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Analytic.InfiniteSum

/-!
# Preliminaries on Lah Numbers, Higher-Order Bernoulli Numbers, and $1 - e^{-X}$

Section 1 preliminaries, exponential substitution series $1 - e^{-X}$, and analytic disk and
substitution helpers for `arXiv:2106.10917` (D. S. Kim, H. K. Kim, T. Kim, H. Lee, S. Park),
scoped inside `Papers.arxiv_2106_10917` and reusing canonical `PaperLib` carriers (`Stirling`,
`StirlingGenerating`, `LahBell`, `GeneratingKernel`, `HigherOrderBernoulli`).

## Main declarations

- Section 1 recalls: `ascPochhammer_eq_sum_lahNumber_descPochhammer_eq1`,
  `descPochhammer_eq_sum_signed_lahNumber_ascPochhammer_inv1`,
  `descPochhammer_eq_sum_signedStirlingFirst_eq4`,
  `X_pow_eq_sum_stirlingSecond_descPochhammer_eq5`, `stirlingSecondPow_eq6`,
  `stirlingFirstPow_eq7`.
- Unsigned Lah Eq. (3) & Eq. (2): `lahNumber_eq_choose_mul_factorial_div`,
  `factorial_smul_lahPow`, `lahPow_eq_inv_factorial_smul`,
  `hasSum_lahNumber_div_factorial_complex`, `hasSum_lahNumber_div_factorial_real`.
- Higher-order Bernoulli analytic EGFs: `hasSum_higherOrderBernoulli_div_factorial_complex`,
  `hasSum_higherOrderBernoulli_div_factorial_complex_of_ne_zero`,
  `hasSum_higherOrderBernoulli_div_factorial_real`,
  `hasSum_higherOrderBernoulli_div_factorial_real_of_ne_zero`.
- Formal substitution series: `oneSubExpNeg`, `oneSubExpNegDivX`,
  `oneSubExpNeg_pow_eq_factorial_smul`, `coeff_oneSubExpNeg_pow`,
  `oneSubExpNegDivX_mul_rescale_bernoulliPowerSeries`,
  `oneSubExpNeg_pow_mul_rescale_higherOrderBernoulli`.
- Analytic disk/substitution helpers & witness: `norm_one_sub_exp_neg_lt_one`,
  `one_sub_exp_neg_ne_zero`, `abs_one_sub_exp_neg_lt_one`, `hasSum_add_of_zero_lt`,
  `real_hasSum_div_factorial_of_complex`, `exists_radius_between_norm_and_log_two`,
  `mem_eball_zero_of_norm_lt`, `hasFPowerSeriesOnBall_subst_oneSubExpNeg_of_summable`,
  `exists_preliminaries_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10917

open Finset
open scoped Polynomial PowerSeries NNReal ENNReal

/-! ### Section 1 Pochhammer--Stirling--Lah recalls (Eqs. (1), inv (1), (4)--(7)) -/

/-- Equation (1): rising factorial in terms of falling factorials via unsigned Lah numbers,
$\langle x \rangle_n = \sum_{k=0}^n L(n, k) (x)_k$. -/
theorem ascPochhammer_eq_sum_lahNumber_descPochhammer_eq1 (R : Type*) [Ring R] (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), (Nat.lahNumber n k : R) • descPochhammer R k :=
  _root_.ascPochhammer_eq_sum_lahNumber_descPochhammer R n

/-- Inverse of Equation (1): falling factorial in terms of rising factorials via signed Lah
numbers, $(x)_n = \sum_{k=0}^n (-1)^{n - k} L(n, k) \langle x \rangle_k$. -/
theorem descPochhammer_eq_sum_signed_lahNumber_ascPochhammer_inv1
    (R : Type*) [Ring R] (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (Nat.lahNumber n k : ℤ)) • ascPochhammer R k :=
  _root_.descPochhammer_eq_sum_signed_lahNumber_ascPochhammer R n

/-- Equation (4): falling factorial in terms of monomials via signed Stirling numbers of the first
kind, $(x)_n = \sum_{k=0}^n S_1(n, k) x^k$. -/
theorem descPochhammer_eq_sum_signedStirlingFirst_eq4 (R : Type*) [Ring R] (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • (Polynomial.X : R[X]) ^ k :=
  _root_.descPochhammer_eq_sum_signedStirlingFirst R n

/-- Equation (5): monomials in terms of falling factorials via Stirling numbers of the second kind,
$x^n = \sum_{k=0}^n S_2(n, k) (x)_k$. -/
theorem X_pow_eq_sum_stirlingSecond_descPochhammer_eq5 (R : Type*) [Ring R] (n : ℕ) :
    (Polynomial.X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) • descPochhammer R k :=
  _root_.X_pow_eq_sum_stirlingSecond_descPochhammer R n

/-- Equation (6): formal exponential generating series for Stirling numbers of the second kind,
$\sum_{n=k}^{\infty} S_2(n, k) \frac{X^n}{n!} = \frac{1}{k!} (e^X - 1)^k$. -/
theorem stirlingSecondPow_eq6 {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    PowerSeries.stirlingSecondPow R k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.exp R - 1) ^ k :=
  PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow k

/-- Equation (7): formal exponential generating series for signed Stirling numbers of the first
kind, $\sum_{n=k}^{\infty} S_1(n, k) \frac{X^n}{n!} = \frac{1}{k!} (\log(1 + X))^k$. -/
theorem stirlingFirstPow_eq7 {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    PowerSeries.stirlingFirstPow R k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.log R) ^ k :=
  PowerSeries.stirlingFirstPow_eq_inv_factorial_smul_log_pow k

/-! ### Unsigned Lah closed formula Eq. (3) and generating series Eq. (2) -/

/-- Equation (3): closed factorial-binomial formula for unsigned Lah numbers in any
characteristic-zero field, $L(n, k) = \binom{n - 1}{k - 1} \frac{n!}{k!}$ for $n, k \ge 1$. -/
theorem lahNumber_eq_choose_mul_factorial_div {R : Type*} [Field R] [CharZero R]
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Nat.lahNumber n k : R) =
      ((n - 1).choose (k - 1) : R) * (n.factorial : R) / (k.factorial : R) := by
  have hk0 : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk0, mul_comm (Nat.lahNumber n k : R) (k.factorial : R)]
  exact_mod_cast (Nat.factorial_mul_lahNumber hn hk).trans (mul_comm _ _)

private lemma invOneSubPow_one_sub_one_eq_X_mul {R : Type*} [CommRing R] :
    ((PowerSeries.invOneSubPow R 1 : R⟦X⟧) - 1) =
      PowerSeries.X * (PowerSeries.invOneSubPow R 1).val := by
  ext n
  cases n <;> simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

private lemma invOneSubPow_one_pow_eq {R : Type*} [CommRing R] (d : ℕ) :
    (PowerSeries.invOneSubPow R 1).val ^ d = (PowerSeries.invOneSubPow R d).val := by
  induction d with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ _ ih => rw [pow_succ, ih, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]

/-- Cleared-factorial identity $k!\, L_k(X) = X^k (1 - X)^{-k}$ on `PowerSeries.lahPow`. -/
theorem factorial_smul_lahPow {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (k.factorial : R) • PowerSeries.lahPow R k =
      PowerSeries.X ^ k * (PowerSeries.invOneSubPow R k).val := by
  rw [← PowerSeries.invOneSubPow_one_sub_one_pow_eq_factorial_smul_lahPow,
    invOneSubPow_one_sub_one_eq_X_mul, mul_pow, invOneSubPow_one_pow_eq]

/-- Equation (2): formal exponential generating series
$\sum_{n=0}^{\infty} \frac{L(n, k)}{n!} X^n = \frac{1}{k!} \left(\frac{X}{1 - X}\right)^k$ over
any commutative $\mathbb{Q}$-algebra $R$. -/
theorem lahPow_eq_inv_factorial_smul {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    PowerSeries.lahPow R k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (PowerSeries.X * (PowerSeries.invOneSubPow R 1).val) ^ k := by
  rw [PowerSeries.lahPow_eq_inv_factorial_smul_pow, invOneSubPow_one_sub_one_eq_X_mul]

/-- Complex exponential generating series
$\sum_{n=0}^{\infty} L(n, k) \frac{z^n}{n!} = \frac{1}{k!} \left(\frac{z}{1 - z}\right)^k$ on
the open unit disk $\|z\| < 1$. -/
theorem hasSum_lahNumber_div_factorial_complex (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.lahNumber n k : ℂ) * z ^ n / (n.factorial : ℂ))
      ((z / (1 - z)) ^ k / (k.factorial : ℂ)) := by
  cases k with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
    cases n <;> simp [Nat.lahNumber_succ_zero]
  | succ k =>
    have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact hz
    have hbin : HasSum (fun n : ℕ ↦ (Nat.choose (k + n) k : ℂ) * z ^ n)
        (1 / (1 - z) ^ (k + 1)) :=
      ((Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero k).hasSum_sub hmem).congr_fun
        fun n ↦ by simp [mul_comm]
    have hmul := hbin.mul_left (z ^ (k + 1) / ((k + 1).factorial : ℂ))
    rw [show z ^ (k + 1) / ((k + 1).factorial : ℂ) * (1 / (1 - z) ^ (k + 1)) =
        (z / (1 - z)) ^ (k + 1) / ((k + 1).factorial : ℂ) from by rw [div_pow]; ring] at hmul
    refine (hasSum_nat_add_iff' (k + 1)).mp ?_
    rw [Finset.sum_eq_zero (fun i hi ↦ by
      simp [Nat.lahNumber_eq_zero_of_lt (Finset.mem_range.mp hi)]), sub_zero]
    refine hmul.congr_fun fun n ↦ ?_
    have hlah := lahNumber_eq_choose_mul_factorial_div (R := ℂ)
      (by omega : 1 ≤ n + (k + 1)) (by omega : 1 ≤ k + 1)
    have hfac : ((n + (k + 1)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hlah, show n + (k + 1) - 1 = k + n by omega, Nat.add_sub_cancel, pow_add]
    field_simp [hfac]

/-- Real exponential generating series
$\sum_{n=0}^{\infty} L(n, k) \frac{t^n}{n!} = \frac{1}{k!} \left(\frac{t}{1 - t}\right)^k$ on
$(-1, 1)$. -/
theorem hasSum_lahNumber_div_factorial_real (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.lahNumber n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((t / (1 - t)) ^ k / (k.factorial : ℝ)) := by
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (abs_lt.mp ht).2.ne'
  have hdiv : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp
    ring
  simpa [hdiv] using Real.hasSum_lahNumber_div_factorial k ht

/-! ### Higher-order Bernoulli analytic generating series -/

/-- Shift `HasSum` to `n ↦ f (n + d)` when the first `d` terms vanish. -/
theorem hasSum_add_of_zero_lt {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] {f : ℕ → F} {L : F} {d : ℕ}
    (hf : HasSum f L) (h0 : ∀ i < d, f i = 0) :
    HasSum (fun n : ℕ ↦ f (n + d)) L := by
  rw [hasSum_nat_add_iff (g := L) d,
    Finset.sum_eq_zero (fun i hi ↦ h0 i (Finset.mem_range.mp hi)), add_zero]
  exact hf

/-- Transfer a complex factorial exponential generating series `HasSum` to `ℝ`. -/
theorem real_hasSum_div_factorial_of_complex {a : ℕ → ℚ} {t L_re : ℝ} {L_C : ℂ}
    (hC : HasSum (fun n : ℕ ↦ (a n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ)) L_C)
    (hL : L_C = (L_re : ℂ)) :
    HasSum (fun n : ℕ ↦ (a n : ℝ) * t ^ n / (n.factorial : ℝ)) L_re := by
  refine ((Complex.hasSum_re hC).congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (a n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((a n : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hterm, Complex.ofReal_re]
  · rw [hL, Complex.ofReal_re]

private lemma taylorSeries_bernoulliGenKernel_zero :
    TauCeti.taylorSeries (Bernoulli.bernoulliGenKernel 0) 0 = bernoulliPowerSeries ℂ := by
  have ha : AnalyticAt ℂ (Bernoulli.bernoulliGenKernel 0) 0 :=
    Bernoulli.analyticAt_bernoulliGenKernel 0 (by simp [Real.pi_pos])
  ext n
  rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    Bernoulli.iteratedDeriv_bernoulliGenKernel_zero, bernoulliPowerSeries,
    PowerSeries.coeff_mk, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero, eq_ratCast]
  simp only [eq_ratCast]; push_cast; ring

/-- Complex exponential generating series
$\sum_{n=0}^{\infty} B_n^{(r)} \frac{z^n}{n!} = g(0, z)^r$ on the open disk $\|z\| < 2\pi$, where
$g(0, z)$ is `Bernoulli.bernoulliGenKernel 0 z`. -/
theorem hasSum_higherOrderBernoulli_div_factorial_complex (r : ℕ) {z : ℂ}
    (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (higherOrderBernoulli r n : ℂ) * z ^ n / (n.factorial : ℂ))
      ((Bernoulli.bernoulliGenKernel 0 z) ^ r) := by
  have ha : AnalyticAt ℂ (Bernoulli.bernoulliGenKernel 0) 0 :=
    Bernoulli.analyticAt_bernoulliGenKernel 0 (by simp [Real.pi_pos])
  have har : AnalyticAt ℂ ((Bernoulli.bernoulliGenKernel 0) ^ r) 0 := ha.pow r
  have hts : TauCeti.taylorSeries ((Bernoulli.bernoulliGenKernel 0) ^ r) 0 =
      PowerSeries.higherOrderBernoulli ℂ r := by
    rw [TauCeti.taylorSeries_pow ha r, taylorSeries_bernoulliGenKernel_zero,
      PowerSeries.higherOrderBernoulli_eq_pow]
  have hdiff : DifferentiableOn ℂ ((Bernoulli.bernoulliGenKernel 0) ^ r)
      (Metric.ball (0 : ℂ) (2 * Real.pi)) :=
    ((Bernoulli.differentiableOn_bernoulliGenKernel 0).pow r).mono fun w hw ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hw
  refine (Complex.hasSum_taylorSeries_on_ball hdiff (mem_ball_zero_iff.mpr hz)).congr_fun
    fun n ↦ ?_
  have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n ((Bernoulli.bernoulliGenKernel 0) ^ r) 0 =
      (higherOrderBernoulli r n : ℂ) / (n.factorial : ℂ) := by
    have h1 := har.hasFPowerSeriesAt.coeff_taylorSeries n
    rw [FormalMultilinearSeries.coeff_ofScalars, hts, PowerSeries.coeff_higherOrderBernoulli,
      eq_ratCast] at h1
    push_cast at h1
    rw [← div_eq_inv_mul, h1]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff]; ring

/-- Away from $z = 0$ on $\|z\| < 2\pi$, the complex exponential generating series of
`higherOrderBernoulli r` sums to $\left(\frac{z}{e^z - 1}\right)^r$. -/
theorem hasSum_higherOrderBernoulli_div_factorial_complex_of_ne_zero (r : ℕ) {z : ℂ}
    (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (higherOrderBernoulli r n : ℂ) * z ^ n / (n.factorial : ℂ))
      ((z / (Complex.exp z - 1)) ^ r) := by
  simpa [Bernoulli.bernoulliGenKernel_of_ne_zero 0 hz0] using
    hasSum_higherOrderBernoulli_div_factorial_complex r hz

/-- Real exponential generating series of the Bernoulli numbers of order $r$ on $(-2\pi, 2\pi)$,
evaluating to $1$ at $t = 0$ and $\left(\frac{t}{e^t - 1}\right)^r$ for $t \ne 0$. -/
theorem hasSum_higherOrderBernoulli_div_factorial_real (r : ℕ) {t : ℝ}
    (ht : |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (higherOrderBernoulli r n : ℝ) * t ^ n / (n.factorial : ℝ))
      (if t = 0 then 1 else (t / (Real.exp t - 1)) ^ r) := by
  have hC := hasSum_higherOrderBernoulli_div_factorial_complex r
    (by simpa using ht : ‖(t : ℂ)‖ < 2 * Real.pi)
  refine real_hasSum_div_factorial_of_complex hC ?_
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht0C : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    rw [ite_eq_right ht0, Bernoulli.bernoulliGenKernel_of_ne_zero 0 ht0C]
    push_cast; simp

/-- For nonzero real $t$ with $\lvert t \rvert < 2\pi$, the exponential generating series of
`higherOrderBernoulli r` sums to $\left(\frac{t}{e^t - 1}\right)^r$. -/
theorem hasSum_higherOrderBernoulli_div_factorial_real_of_ne_zero (r : ℕ) {t : ℝ}
    (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (higherOrderBernoulli r n : ℝ) * t ^ n / (n.factorial : ℝ))
      ((t / (Real.exp t - 1)) ^ r) := by
  simpa [ht0] using hasSum_higherOrderBernoulli_div_factorial_real r ht

/-! ### Formal substitution series `1 - e^{-X}` and reciprocal Bernoulli relation -/

/-- The formal substitution power series $1 - e^{-X} \in R\llbracket X \rrbracket$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def oneSubExpNeg (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)

/-- The shifted substitution series $\frac{1 - e^{-X}}{X} \in R\llbracket X \rrbracket$. -/
noncomputable def oneSubExpNegDivX (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (oneSubExpNeg R)

/-- Definitional unfolding of `oneSubExpNeg`. -/
theorem oneSubExpNeg_def {R : Type*} [CommRing R] [Algebra ℚ R] :
    oneSubExpNeg R = 1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R) := by
  rw [oneSubExpNeg]

/-- Coefficient of $X^n$ in `oneSubExpNeg R`. -/
theorem coeff_oneSubExpNeg {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (oneSubExpNeg R) =
      if n = 0 then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) / (n.factorial : ℚ)) := by
  cases n with
  | zero =>
    rw [oneSubExpNeg_def, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_exp]
    simp
  | succ n =>
    simp only [oneSubExpNeg_def, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      zero_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Nat.add_sub_cancel]
    have hpow : (-1 : R) ^ (n + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (n + 1)) := by simp
    rw [hpow, ← map_mul, ← map_neg, pow_succ']
    congr 1; ring

/-- Constant term of `oneSubExpNeg R`. -/
@[simp]
theorem constantCoeff_oneSubExpNeg {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (oneSubExpNeg R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oneSubExpNeg]; simp

/-- Linear coefficient of `oneSubExpNeg R`. -/
@[simp]
theorem coeff_one_oneSubExpNeg {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.coeff 1 (oneSubExpNeg R) = 1 := by
  rw [coeff_oneSubExpNeg]; simp

/-- Substitutability of `oneSubExpNeg R`. -/
theorem hasSubst_oneSubExpNeg {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.HasSubst (oneSubExpNeg R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_oneSubExpNeg

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `oneSubExpNeg`. -/
@[simp]
theorem map_oneSubExpNeg {R : Type*} [CommRing R] [Algebra ℚ R]
    {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (oneSubExpNeg R) = oneSubExpNeg S := by
  rw [oneSubExpNeg_def, map_sub, map_one, ← PowerSeries.rescale_map, map_neg, map_one,
    PowerSeries.map_exp, oneSubExpNeg_def]

/-- Power formula $(1 - e^{-X})^m = m!\, (-1)^m S_2(m)(-X)$ for `oneSubExpNeg`. -/
theorem oneSubExpNeg_pow_eq_factorial_smul {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) :
    (oneSubExpNeg R) ^ m =
      (m.factorial : R) •
        ((-1 : R) ^ m • PowerSeries.rescale (-1 : R) (PowerSeries.stirlingSecondPow R m)) := by
  have hneg : oneSubExpNeg R = -PowerSeries.rescale (-1 : R) (PowerSeries.exp R - 1) := by
    rw [oneSubExpNeg_def, map_sub, map_one, neg_sub]
  have hpowC : (-1 : R⟦X⟧) ^ m = PowerSeries.C ((-1 : R) ^ m) := by
    rw [map_pow, map_neg, map_one]
  have hresC :
      PowerSeries.rescale (-1 : R) (PowerSeries.C (m.factorial : R)) =
        PowerSeries.C (m.factorial : R) := by
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]
  rw [hneg, neg_pow, ← map_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    PowerSeries.smul_eq_C_mul, map_mul, hresC, ← PowerSeries.smul_eq_C_mul, hpowC,
    ← PowerSeries.smul_eq_C_mul, smul_comm]

/-- Coefficient formula for powers of $1 - e^{-X}$:
$[X^l] (1 - e^{-X})^m = \frac{m!\, (-1)^{m - l} \genfrac{\{}{\}}{0pt}{}{l}{m}}{l!}$ for all
$m, l \in \mathbb{N}$. -/
theorem coeff_oneSubExpNeg_pow {R : Type*} [CommRing R] [Algebra ℚ R] (m l : ℕ) :
    PowerSeries.coeff l ((oneSubExpNeg R) ^ m) =
      algebraMap ℚ R
        ((m.factorial : ℚ) * (-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) *
          (Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) := by
  rw [oneSubExpNeg_pow_eq_factorial_smul, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, smul_eq_mul]
  have hfac : (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) := by simp
  have hpow : (-1 : R) ^ m * (-1 : R) ^ l = algebraMap ℚ R ((-1 : ℚ) ^ (m + l)) := by
    rw [← pow_add]; simp
  have hzpow : (-1 : ℚ) ^ ((m : ℤ) - (l : ℤ)) = (-1 : ℚ) ^ (m + l) := by
    rw [show (m : ℤ) - (l : ℤ) = ((m + l : ℕ) : ℤ) - 2 * (l : ℤ) by omega,
      zpow_sub₀ (by norm_num), zpow_mul, zpow_ofNat,
      show (-1 : ℚ) ^ 2 = 1 by norm_num, one_zpow, div_one, zpow_natCast]
  rw [← mul_assoc ((-1 : R) ^ m), hpow, ← mul_assoc, hfac, ← map_mul, ← map_mul, hzpow]
  congr 1; ring

/-- Coefficients of $(1 - e^{-X})^m$ vanish below degree $m$. -/
theorem coeff_oneSubExpNeg_pow_eq_zero_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {m l : ℕ} (h : l < m) :
    PowerSeries.coeff l ((oneSubExpNeg R) ^ m) = 0 := by
  rw [coeff_oneSubExpNeg_pow, Nat.stirlingSecond_eq_zero_of_lt h]; simp

/-- Definitional unfolding of `oneSubExpNegDivX`. -/
theorem oneSubExpNegDivX_def {R : Type*} [CommRing R] [Algebra ℚ R] :
    oneSubExpNegDivX R = PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (oneSubExpNeg R) := by
  rw [oneSubExpNegDivX]

/-- Coefficient of $X^n$ in `oneSubExpNegDivX R`. -/
@[simp, grind =]
theorem coeff_oneSubExpNegDivX {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (oneSubExpNegDivX R) = PowerSeries.coeff (n + 1) (oneSubExpNeg R) := by
  rw [oneSubExpNegDivX_def, PowerSeries.coeff_mk]

/-- Factorization $1 - e^{-X} = X \cdot \frac{1 - e^{-X}}{X}$. -/
theorem oneSubExpNeg_eq_X_mul_divX {R : Type*} [CommRing R] [Algebra ℚ R] :
    oneSubExpNeg R = PowerSeries.X * oneSubExpNegDivX R := by
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const (oneSubExpNeg R)]
  rw [constantCoeff_oneSubExpNeg, map_zero, add_zero, oneSubExpNegDivX_def]

/-- Constant term of `oneSubExpNegDivX R`. -/
@[simp]
theorem constantCoeff_oneSubExpNegDivX {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (oneSubExpNegDivX R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oneSubExpNegDivX, zero_add,
    coeff_one_oneSubExpNeg]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `oneSubExpNegDivX`. -/
@[simp]
theorem map_oneSubExpNegDivX {R : Type*} [CommRing R] [Algebra ℚ R]
    {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (oneSubExpNegDivX R) = oneSubExpNegDivX S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_oneSubExpNegDivX, coeff_oneSubExpNegDivX,
    ← PowerSeries.coeff_map, map_oneSubExpNeg]

/-- Multiplicative inverse identity
$\frac{1 - e^{-X}}{X} \cdot \frac{-X}{e^{-X} - 1} = 1$ in $R\llbracket X \rrbracket$. -/
theorem oneSubExpNegDivX_mul_rescale_bernoulliPowerSeries
    {R : Type*} [CommRing R] [Algebra ℚ R] :
    oneSubExpNegDivX R * PowerSeries.rescale (-1 : R) (bernoulliPowerSeries R) = 1 := by
  refine PowerSeries.mul_X_cancel ?_
  calc
    (oneSubExpNegDivX R * PowerSeries.rescale (-1 : R) (bernoulliPowerSeries R)) * PowerSeries.X
        = oneSubExpNeg R * PowerSeries.rescale (-1 : R) (bernoulliPowerSeries R) := by
          rw [oneSubExpNeg_eq_X_mul_divX]; ring
    _ = -PowerSeries.rescale (-1 : R) (bernoulliPowerSeries R * (PowerSeries.exp R - 1)) := by
          rw [oneSubExpNeg_def, map_mul, map_sub, map_one]; ring
    _ = 1 * PowerSeries.X := by
          rw [_root_.bernoulliPowerSeries_mul_exp_sub_one, PowerSeries.rescale_neg_one_X]; ring

/-- Higher-order inverse identity
$(1 - e^{-X})^r \cdot \mathrm{rescale}(-1)(\mathcal{B}^{(r)}) = X^r$ in
$R\llbracket X \rrbracket$. -/
theorem oneSubExpNeg_pow_mul_rescale_higherOrderBernoulli
    {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    (oneSubExpNeg R) ^ r *
        PowerSeries.rescale (-1 : R) (PowerSeries.higherOrderBernoulli R r) =
      PowerSeries.X ^ r := by
  rw [oneSubExpNeg_eq_X_mul_divX, PowerSeries.higherOrderBernoulli_eq_pow, map_pow, mul_pow,
    mul_assoc, ← mul_pow, oneSubExpNegDivX_mul_rescale_bernoulliPowerSeries, one_pow, mul_one]

/-! ### Disk bounds and analytic substitution helpers -/

/-- For $\lVert t \rVert < \log 2$, $\lVert 1 - e^{-t} \rVert < 1$. -/
theorem norm_one_sub_exp_neg_lt_one {t : ℂ} (ht : ‖t‖ < Real.log 2) :
    ‖1 - Complex.exp (-t)‖ < 1 := by
  have hbound := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-t) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    norm_neg] at hbound
  rw [norm_sub_rev]
  have hexp : Real.exp ‖t‖ < 2 := (Real.exp_lt_exp.mpr ht).trans_eq (Real.exp_log two_pos)
  linarith

/-- For $0 < \lVert t \rVert < \log 2$, $1 - e^{-t} \ne 0$. -/
theorem one_sub_exp_neg_ne_zero {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < Real.log 2) :
    1 - Complex.exp (-t) ≠ 0 := by
  have hlog : Real.log 2 < 2 * Real.pi := by
    have h1 : Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos two_pos (by norm_num)
    linarith [Real.pi_gt_three]
  have hne : Complex.exp (-t) - 1 ≠ 0 :=
    Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi (neg_ne_zero.mpr ht0)
      (by simpa [norm_neg] using ht.trans hlog)
  exact fun h0 ↦ hne (by linear_combination -h0)

/-- For $\lvert t \rvert < \log 2$, $\lvert 1 - e^{-t} \rvert < 1$. -/
theorem abs_one_sub_exp_neg_lt_one {t : ℝ} (ht : |t| < Real.log 2) :
    |1 - Real.exp (-t)| < 1 := by
  have hC := norm_one_sub_exp_neg_lt_one (t := (t : ℂ)) (by simpa using ht)
  have hcast : ‖1 - Complex.exp (-(t : ℂ))‖ = |1 - Real.exp (-t)| := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rwa [← hcast]

/-- Choose an intermediate radius $R \in (\lVert t \rVert, \log 2)$ with $0 < e^R - 1 < 1$. -/
theorem exists_radius_between_norm_and_log_two {t : ℂ} (ht : ‖t‖ < Real.log 2) :
    ∃ R : ℝ≥0, 0 < R ∧ ‖t‖ < (R : ℝ) ∧ (R : ℝ) < Real.log 2 ∧
      0 < Real.exp (R : ℝ) - 1 ∧ Real.exp (R : ℝ) - 1 < 1 := by
  let Rval : ℝ := (‖t‖ + Real.log 2) / 2
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR0 : 0 < Rval := by dsimp only [Rval]; linarith [norm_nonneg t]
  have htR : ‖t‖ < Rval := by dsimp only [Rval]; linarith
  have hRlog : Rval < Real.log 2 := by dsimp only [Rval]; linarith
  have hexp0 : 0 < Real.exp Rval - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hR0)
  have hexp2 : Real.exp Rval < 2 := (Real.exp_lt_exp.mpr hRlog).trans_eq (Real.exp_log two_pos)
  have hexp1 : Real.exp Rval - 1 < 1 := by linarith
  exact ⟨⟨Rval, hR0.le⟩, hR0, htR, hRlog, hexp0, hexp1⟩

/-- Convert a strict norm bound $\lVert t \rVert < R$ into membership in `Metric.eball 0 R`. -/
theorem mem_eball_zero_of_norm_lt {t : ℂ} {R : ℝ≥0} (htR : ‖t‖ < (R : ℝ)) :
    t ∈ Metric.eball (0 : ℂ) R := by
  rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
  exact_mod_cast htR

/-- Analytic composition power series on `Metric.eball 0 R` for substituting $1 - e^{-z}$ into
any rational power series $\sum_n c_n X^n$ satisfying $\sum_n |c_n| (e^R - 1)^n < \infty$. -/
theorem hasFPowerSeriesOnBall_subst_oneSubExpNeg_of_summable (c : ℕ → ℚ) {R : ℝ≥0}
    (hR0 : 0 < R) (hsum_c : Summable fun n : ℕ ↦ |(c n : ℝ)| * (Real.exp (R : ℝ) - 1) ^ n) :
    HasFPowerSeriesOnBall
      (fun z : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * (1 - Complex.exp (-z)) ^ n)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        PowerSeries.coeff m ((PowerSeries.mk fun n ↦ (c n : ℂ)).subst (oneSubExpNeg ℂ)))
      0 R := by
  let g : ℕ → ℂ → ℂ := fun n z ↦ (c n : ℂ) * (1 - Complex.exp (-z)) ^ n
  let p : ℕ → FormalMultilinearSeries ℂ ℂ ℂ := fun n ↦
    FormalMultilinearSeries.ofScalars ℂ fun m ↦
      (c n : ℂ) * PowerSeries.coeff m ((oneSubExpNeg ℂ) ^ n)
  have hp_norm (n m : ℕ) : ‖p n m‖ =
      |(c n : ℝ)| * ((n.factorial : ℝ) * (Nat.stirlingSecond m n : ℝ) / (m.factorial : ℝ)) := by
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, Complex.norm_ratCast,
      coeff_oneSubExpNeg_pow, eq_ratCast]
    push_cast
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
  have hm_hasSum (n : ℕ) :
      HasSum (fun m : ℕ ↦ ‖p n m‖ * (R : ℝ) ^ m)
        (|(c n : ℝ)| * (Real.exp (R : ℝ) - 1) ^ n) := by
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine ((Real.hasSum_stirlingSecond_div_factorial n (R : ℝ)).mul_left
      (|(c n : ℝ)| * (n.factorial : ℝ))).congr_fun (fun m ↦ by rw [hp_norm]; ring) |>.trans_eq
      (by field_simp [hn0])
  have hp_hasSum (n : ℕ) (z : ℂ) :
      HasSum (fun m : ℕ ↦ p n m (fun _ ↦ z)) (g n (0 + z)) := by
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine ((Complex.hasSum_stirlingSecond_div_factorial n (-z)).mul_left
      ((c n : ℂ) * (-1 : ℂ) ^ n * (n.factorial : ℂ))).congr_fun (fun m ↦ ?_) |>.trans_eq ?_
    · rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        coeff_oneSubExpNeg_pow, eq_ratCast]
      push_cast
      have hzpow : (-1 : ℂ) ^ ((n : ℤ) - (m : ℤ)) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ m := by
        rw [show (n : ℤ) - (m : ℤ) = ((n + m : ℕ) : ℤ) - 2 * (m : ℤ) by omega,
          zpow_sub₀ (by norm_num), zpow_mul, zpow_ofNat,
          show (-1 : ℂ) ^ 2 = 1 by norm_num, one_zpow, div_one, zpow_natCast, pow_add]
      rw [hzpow, neg_pow]; ring
    · rw [zero_add]; dsimp only [g]
      rw [← show (-1 : ℂ) ^ n * (Complex.exp (-z) - 1) ^ n = (1 - Complex.exp (-z)) ^ n from by
        rw [← mul_pow]; congr 1; ring]
      field_simp [hn0]
  have hg (n : ℕ) : HasFPowerSeriesOnBall (g n) (p n) 0 R :=
    ⟨(p n).le_radius_of_summable_norm (hm_hasSum n).summable, ENNReal.coe_pos.mpr hR0,
      fun {y} _ ↦ hp_hasSum n y⟩
  have hsum : Summable fun ki : ℕ × ℕ ↦ ‖p ki.2 ki.1‖ * (R : ℝ) ^ ki.1 :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp
      ((summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg R.2 _)).mpr
        ⟨fun n ↦ (hm_hasSum n).summable, hsum_c.congr fun n ↦ (hm_hasSum n).tsum_eq.symm⟩)
  have hts := TauCeti.hasFPowerSeriesOnBall_tsum hR0 hg hsum
  have hp_eq : (fun m : ℕ ↦ ∑' n : ℕ, p n m) =
      FormalMultilinearSeries.ofScalars ℂ fun m ↦
        PowerSeries.coeff m ((PowerSeries.mk fun n ↦ (c n : ℂ)).subst (oneSubExpNeg ℂ)) := by
    funext m
    have hlt : ∀ {n}, n ∉ Finset.range (m + 1) → m < n := fun hn ↦
      Nat.lt_of_not_ge fun hle ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hsupp : ∀ n ∉ Finset.range (m + 1), p n m = 0 := fun n hn ↦ by
      simp [p, coeff_oneSubExpNeg_pow_eq_zero_of_lt (hlt hn)]
    have hcoeff :
        PowerSeries.coeff m ((PowerSeries.mk fun n ↦ (c n : ℂ)).subst (oneSubExpNeg ℂ)) =
          ∑ n ∈ Finset.range (m + 1),
            (c n : ℂ) * PowerSeries.coeff m ((oneSubExpNeg ℂ) ^ n) := by
      rw [PowerSeries.coeff_subst' hasSubst_oneSubExpNeg]
      refine (finsum_eq_sum_of_support_subset _ fun n hn ↦ by_contra fun hnot ↦
        (Function.mem_support.mp hn)
          (by simp [coeff_oneSubExpNeg_pow_eq_zero_of_lt (hlt hnot)])).trans
        (Finset.sum_congr rfl fun n _ ↦ by simp)
    rw [tsum_eq_sum hsupp]
    simp only [p, FormalMultilinearSeries.ofScalars]
    rw [hcoeff, Finset.sum_smul]
  rwa [hp_eq] at hts

/-! ### Concrete witnesses and non-vacuity -/

/-- Concrete witness on $\mathbb{Q}$ verifying nontriviality of `ℚ⟦X⟧`, unsigned Lah value
$L(3, 2) = 6$, higher-order Bernoulli values $B_1^{(2)} = -1$ and $B_2^{(2)} = 5 / 6$, and the
degree-$2$ coefficient of $(1 - e^{-X})^2$. -/
theorem exists_preliminaries_witness :
    Nontrivial (PowerSeries ℚ) ∧
      Nat.lahNumber 3 2 = 6 ∧
      PowerSeries.coeff 3 (PowerSeries.lahPow ℚ 2) = 1 ∧
      higherOrderBernoulli 2 1 = -1 ∧
      higherOrderBernoulli 2 2 = 5 / 6 ∧
      PowerSeries.coeff 2 ((oneSubExpNeg ℚ) ^ 2) = 1 := by
  refine ⟨inferInstance, by decide, ?_, ?_, higherOrderBernoulli_two_two, ?_⟩
  · rw [PowerSeries.coeff_lahPow, show Nat.lahNumber 3 2 = 6 by decide]; norm_num [Nat.factorial]
  · rw [higherOrderBernoulli_one_right]; norm_num
  · rw [coeff_oneSubExpNeg_pow]; simp [Nat.stirlingSecond]

end Papers.arxiv_2106_10917
