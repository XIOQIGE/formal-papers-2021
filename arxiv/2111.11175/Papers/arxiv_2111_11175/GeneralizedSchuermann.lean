module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Grassberger, "On Generalized
   Sch\"urmann Entropy Estimators", arXiv:2111.11175 (v1), https://arxiv.org/abs/2111.11175.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11175.DigammaAndPoisson
public import Papers.arxiv_2111_11175.MultinomialMarginals
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Generalized Schürmann Entropy Estimators and Zero-Bias Theorem

Formalization of the one-parameter Schürmann sequence $G_n(a)$ and integral residual $g_n(a)$,
their recursions and specializations, exact Poisson and binomial expectations, and the main
Zero-Bias and Finite-Variance Theorem for the binomial-exact generalized Schürmann estimator
$\hat{H}_{\mathrm{opt}}$ from Peter Grassberger, *On Generalized Schürmann Entropy Estimators*
(`arXiv:2111.11175v1`).

## Main declarations

* `schuermannSeq_one_param`, `schuermannSeq_zero_param`: specializations $G_n(1) = G_n$ and
  $G_n(0) = \psi(n)$ (line 230).
* `schuermannResidual_one`, `schuermannResidual_succ_eq`, `schuermannResidual_eq_sum`,
  `schuermannSeq_one`, `schuermannSeq_succ_eq`: base values and recurrences for $g_n(a)$ and
  $G_n(a)$ (Eqs. (17), (21)–(22)).
* `poissonExpectation_sub_digamma_schuermannSeq`, `poissonExpectation_mul_schuermannSeq`,
  `poissonExpectation_schuermannPoissonEstimator`, `poissonBias_schuermannPoissonEstimator_nonpos`,
  `poissonBias_schuermannPoissonEstimator_neg`: Poisson expectations and negative asymptotic bias
  of $\hat{H}_{\mathrm{Schuermann}}$ (Eqs. (18)–(20)).
* `boxExpectation_sub_digamma_schuermannSeq_integral`,
  `boxExpectation_sub_digamma_schuermannSeq_subst`,
  `tendsto_boxExpectation_sub_digamma_schuermannSeq`, `boxExpectation_mul_schuermannSeq`: exact
  binomial expectations and Poisson limit for $n G_n(a)$ (Eqs. (23)–(26)).
* `multinomialExpectation_generalizedSchuermannEstimator`,
  `multinomialBias_generalizedSchuermannEstimator`, `memLp_generalizedSchuermannEstimator`,
  `multinomialVariance_generalizedSchuermannEstimator_fin`,
  `multinomialBias_generalizedSchuermannEstimator_optimal_eq_zero`,
  `exists_zero_bias_finite_variance_generalizedSchuermann`,
  `multinomialBias_grassbergerG_corrected_uniform_two`: exact bias formula, $L^2$ finiteness,
  unbiasedness at $a_i^* = (1 - p_i) / p_i$, the Zero-Bias and Finite-Variance Theorem, and the
  uniform binary specialization (Eqs. (27)–(28)).

## Source correspondence

* Lines 25–27, 225–330, 462–466, Equations (17)–(28) in
  `schuermann.tex` (`arXiv:2111.11175v1`).

## Formalization Notes

* Line 322 of `schuermann.tex` writes $g_{n+1}(a) = g_n(a) + (-a)^n / n$; directly from Eq. (22),
  `schuermannResidual_succ_eq` proves $g_{n+1}(a) = g_n(a) - (-a)^n / n$, and
  `not_schuermannResidual_succ_add_at_one` refutes the plus sign at $a = 1, n = 1$.
-/

public section

noncomputable section

open Asymptotics Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2111_11175

private instance {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex NNReal ι) :
    IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure N p) :=
  TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N p

/-! ### Section 1: Specializations and Recursions of $g_n(a)$ and $G_n(a)$ (Eqs. (17), (21)–(22)) -/

private lemma intervalIntegrable_pow_div_add_one_of_gt {a : ℝ} (ha : -1 < a) (j : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ j / (x + 1)) volume 0 a := by
  refine ContinuousOn.intervalIntegrable ?_
  exact (continuousOn_pow j).div (continuousOn_id.add continuousOn_const) fun x hx ↦ by
    rcases Set.mem_uIcc.mp hx with ⟨h0, _⟩ | ⟨ha', _⟩ <;> linarith

/-- Specialization at $a = 1$: $G_n(1) = G_n$ for every $n \in \mathbb{N}$
(`schuermann.tex` line 230). -/
theorem schuermannSeq_one_param (n : ℕ) : schuermannSeq 1 n = grassbergerSeq n := by
  rcases n with _ | m <;> simp [schuermannSeq_succ, schuermannResidual_succ, grassbergerSeq_succ]

/-- Specialization at $a = 0$: $G_n(0) = \psi(n)$ for every integer $n \ge 1$
(`schuermann.tex` line 230). -/
theorem schuermannSeq_zero_param {n : ℕ} (hn : 1 ≤ n) :
    schuermannSeq 0 n = Real.digamma (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [schuermannSeq_succ, schuermannResidual_succ, intervalIntegral.integral_same, mul_zero,
    add_zero]

/-- Initial value of the Schürmann integral residual: $g_1(a) = -\ln(1 + a)$ for all $a > -1$
(Eq. (22), line 322). -/
theorem schuermannResidual_one {a : ℝ} (ha : -1 < a) :
    schuermannResidual a 1 = -Real.log (1 + a) := by
  rw [schuermannResidual_succ a 0]
  simp only [pow_zero]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun y : ℝ ↦ Real.log (y + 1)) ((1 : ℝ) / (x + 1)) x := fun x hx ↦ by
    have hx1 : x + 1 ≠ 0 := by
      rcases Set.mem_uIcc.mp hx with ⟨h0, _⟩ | ⟨ha', _⟩ <;> linarith
    exact ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).add_const 1)).congr_deriv
      (by rw [mul_one, ← one_div])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by simpa using intervalIntegrable_pow_div_add_one_of_gt ha 0)]
  simp only [zero_add, Real.log_one, sub_zero, add_comm a 1]
  ring

/-- Recurrence for the Schürmann integral residual:
$g_{n+1}(a) = g_n(a) - (-a)^n / n$ for $a \ge 0$ and $n \ge 1$
(correcting the $+ (-a)^n / n$ sign on line 322 of `schuermann.tex`). -/
theorem schuermannResidual_succ_eq {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    schuermannResidual a (n + 1) = schuermannResidual a n - (-a) ^ n / (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one]
  rw [schuermannResidual_succ a (k + 1), schuermannResidual_succ a k]
  have ha1 : -1 < a := by linarith
  have hsum_int :
      (∫ x in (0 : ℝ)..a, x ^ (k + 1) / (x + 1)) +
        (∫ x in (0 : ℝ)..a, x ^ k / (x + 1)) = a ^ (k + 1) / (((k + 1 : ℕ) : ℝ)) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_pow_div_add_one_of_gt ha1 (k + 1))
      (intervalIntegrable_pow_div_add_one_of_gt ha1 k)]
    have hcongr : ∀ x ∈ uIcc (0 : ℝ) a, x ^ (k + 1) / (x + 1) + x ^ k / (x + 1) = x ^ k :=
      fun x hx ↦ by
        rw [uIcc_of_le ha] at hx
        field_simp [(by linarith [hx.1] : x + 1 ≠ 0)]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_pow]
    norm_num
  set I₁ := ∫ x in (0 : ℝ)..a, x ^ (k + 1) / (x + 1)
  set I₀ := ∫ x in (0 : ℝ)..a, x ^ k / (x + 1)
  have hI₁ : I₁ = a ^ (k + 1) / (((k + 1 : ℕ) : ℝ)) - I₀ := by linarith [hsum_int]
  rw [hI₁, show (-a) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * a ^ (k + 1) by
    rw [neg_eq_neg_one_mul, mul_pow], pow_succ']
  ring

/-- Counterexample showing $g_2(1) \ne g_1(1) + (-1)^1 / 1$ (line 322 of `schuermann.tex`). -/
theorem not_schuermannResidual_succ_add_at_one :
    schuermannResidual 1 (1 + 1) ≠ schuermannResidual 1 1 + (-1 : ℝ) ^ 1 / (1 : ℝ) := by
  rw [schuermannResidual_succ_eq (by norm_num) le_rfl]; norm_num

/-- Finite alternating-series expansion
$g_n(a) = -\ln(1 + a) - \sum_{k=1}^{n-1} (-a)^k / k$ for $a \ge 0$ and $n \ge 1$. -/
theorem schuermannResidual_eq_sum {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    schuermannResidual a n = -Real.log (1 + a) - ∑ k ∈ Finset.Ico 1 n, (-a) ^ k / (k : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, sub_zero, schuermannResidual_one (by linarith : -1 < a)]
  | succ k hk ih =>
    rw [schuermannResidual_succ_eq ha hk, ih, Finset.sum_Ico_succ_top hk]; ring

/-- First term of the Schürmann sequence: $G_1(a) = -\gamma - \ln(1 + a)$ for $a > -1$
(Eqs. (17), (21)–(22)). -/
theorem schuermannSeq_one {a : ℝ} (ha : -1 < a) :
    schuermannSeq a 1 = -Real.eulerMascheroniConstant - Real.log (1 + a) := by
  rw [schuermannSeq_succ a 0, Nat.zero_add, Nat.cast_one, digamma_one_eq_neg_gamma,
    schuermannResidual_one ha]
  ring

/-- Recurrence for the Schürmann sequence:
$G_{n+1}(a) = G_n(a) + \frac{1 - (-a)^n}{n}$ for $a \ge 0$ and $n \ge 1$
(Eqs. (17), (21)–(22)). -/
theorem schuermannSeq_succ_eq {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    schuermannSeq a (n + 1) = schuermannSeq a n + (1 - (-a) ^ n) / (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one]
  rw [schuermannSeq_succ a (k + 1), schuermannSeq_succ a k,
    digamma_succ_nat (k + 1) (by omega),
    schuermannResidual_succ_eq ha (by omega : 1 ≤ k + 1)]
  ring

/-! ### Section 2: Poisson Identities for $G_n(a)$ and $\hat{H}_{\mathrm{Schuermann}}$
(Eqs. (18)–(20)) -/

private lemma integral_zero_a_exp_neg_mul_div {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    (∫ x in (0 : ℝ)..a, Real.exp (-x * z) / (x + 1)) =
      Real.exp z * (Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z)) := by
  rw [expIntegralE1_eq_integral_Ioi_one hz,
    expIntegralE1_eq_integral_Ioi_one (mul_pos (by linarith) hz)]
  have hint_full : IntegrableOn (fun u : ℝ ↦ Real.exp (-z * u) / u) (Ioi (1 : ℝ)) := by
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) / u) (1 : ℝ) hz).mpr
      (by simpa [mul_one] using Real.integrableOn_exp_neg_div_Ioi hz)
    refine IntegrableOn.congr_fun (hcomp.mul_const z) (fun u hu ↦ ?_) measurableSet_Ioi
    change Real.exp (-(z * u)) / (z * u) * z = Real.exp (-z * u) / u
    rw [show -(z * u) = -z * u by ring]; field_simp [hz.ne', (lt_trans zero_lt_one hu).ne']
  have hshift : (∫ t in Ioi (1 : ℝ), Real.exp (-((1 + a) * z) * t) / t) =
      ∫ u in Ioi (1 + a), Real.exp (-z * u) / u := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-z * u) / u) (1 : ℝ) (by linarith : 0 < 1 + a)
    rw [mul_one] at hcomp
    have hcongr : (∫ t in Ioi (1 : ℝ), Real.exp (-((1 + a) * z) * t) / t) =
        (1 + a) * ∫ t in Ioi (1 : ℝ), Real.exp (-z * ((1 + a) * t)) / ((1 + a) * t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [show -((1 + a) * z) * t = -z * ((1 + a) * t) by ring]
      field_simp [(by linarith : 1 + a ≠ 0), (lt_trans zero_lt_one ht).ne']
    rw [hcongr, hcomp, smul_eq_mul, mul_inv_cancel_left₀ (by linarith)]
  have hsplit : (∫ u in Ioi (1 : ℝ), Real.exp (-z * u) / u) =
      (∫ u in Ioc (1 : ℝ) (1 + a), Real.exp (-z * u) / u) +
        ∫ u in Ioi (1 + a), Real.exp (-z * u) / u := by
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (1 : ℝ) ≤ 1 + a),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self)
        (hint_full.mono_set (Ioi_subset_Ioi (by linarith)))]
  have hsub_eq : (∫ x in (0 : ℝ)..a, Real.exp (-x * z) / (x + 1)) =
      Real.exp z * ∫ u in Ioc (1 : ℝ) (1 + a), Real.exp (-z * u) / u := by
    rw [← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ 1 + a)]
    have hcomp := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ Real.exp (-z * u) / u)
      (a := (0 : ℝ)) (b := a) (1 : ℝ)
    rw [zero_add, add_comm a 1] at hcomp; rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_div_assoc', ← Real.exp_add, show z + -z * (x + 1) = -x * z by ring]
  rw [hshift, hsplit] at *; linarith

private lemma poisson_residual_term_eq {a z : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) *
        (schuermannSeq a (n + 1) - Real.digamma ((n + 1 : ℕ) : ℝ))) *
      (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) =
    (-z * Real.exp (-z)) *
      ∫ x in Ioc (0 : ℝ) a, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1) := by
  rw [schuermannSeq_succ, add_sub_cancel_left, schuermannResidual_succ,
    ← intervalIntegral.integral_of_le ha]
  have hpull : (∫ x in (0 : ℝ)..a, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) =
      ((-z) ^ n / ((n.factorial : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..a, x ^ n / (x + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [mul_pow]; ring
  rw [hpull, Nat.factorial_succ, Nat.cast_mul, pow_succ', pow_succ', neg_eq_neg_one_mul, mul_pow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]; ring

private lemma integrableOn_poisson_series_term {a z : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1))
      (Ioc (0 : ℝ) a) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ha]
  exact ((((continuous_const.mul continuous_id).pow n).div_const _).continuousOn).div
    (continuousOn_id.add continuousOn_const) fun x hx ↦ by linarith [hx.1]

private lemma norm_integral_poisson_series_term_le {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) (n : ℕ) :
    (∫ x in Ioc (0 : ℝ) a, ‖((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)‖) ≤
      a * ((z * a) ^ n / ((n.factorial : ℕ) : ℝ)) := by
  have hnorm : (∫ x in Ioc (0 : ℝ) a,
      ‖((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)‖) ≤
      ∫ _ in Ioc (0 : ℝ) a, (z * a) ^ n / ((n.factorial : ℕ) : ℝ) := by
    refine setIntegral_mono_on (integrableOn_poisson_series_term ha n).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_mul, abs_neg,
      abs_of_pos hz, abs_of_pos hx.1, abs_of_pos (by linarith [hx.1] : 0 < x + 1),
      abs_of_nonneg (Nat.cast_nonneg _), mul_pow, mul_pow]
    have hnum : z ^ n * x ^ n ≤ z ^ n * a ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 n) (pow_nonneg hz.le n)
    exact (div_le_self (div_nonneg (mul_nonneg (pow_nonneg hz.le _) (pow_nonneg hx.1.le _))
      (Nat.cast_nonneg _)) (by linarith [hx.1])).trans
      (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _))
  exact hnorm.trans_eq (by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ha, smul_eq_mul])

private lemma summable_poisson_sub_digamma_schuermannSeq {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) *
          (schuermannSeq a (n + 1) - Real.digamma ((n + 1 : ℕ) : ℝ))) *
        (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) := by
  have hsumm_int : Summable (fun n : ℕ ↦
      ∫ x in Ioc (0 : ℝ) a, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (z * a)).mul_left a) fun n ↦
      (norm_integral_le_integral_norm _).trans (norm_integral_poisson_series_term_le ha hz n)
  exact (hsumm_int.mul_left (-z * Real.exp (-z))).congr fun n ↦ (poisson_residual_term_eq ha n).symm

/-- Exact Poisson expectation of the Schürmann residual $n(G_n(a) - \psi(n))$:
$\mathbb{E}_{\mathrm{Poisson}(z)}[n(G_n(a) - \psi(n))] = -z(E_1(z) - E_1((1+a)z))$
for $a \ge 0$ and $z > 0$ (Eq. (18)). -/
theorem poissonExpectation_sub_digamma_schuermannSeq {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    poissonExpectation z (fun n ↦ (n : ℝ) * (schuermannSeq a n - Real.digamma (n : ℝ))) =
      -z * (Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z)) := by
  rw [poissonExpectation_def]
  have hsumm_int : Summable (fun n : ℕ ↦
      ∫ x in Ioc (0 : ℝ) a, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (z * a)).mul_left a) fun n ↦
      (norm_integral_le_integral_norm _).trans (norm_integral_poisson_series_term_le ha hz n)
  have hsum_int :
      (∑' n : ℕ, ∫ x in Ioc (0 : ℝ) a, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) =
        ∫ x in Ioc (0 : ℝ) a, ∑' n : ℕ, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1) :=
    MeasureTheory.integral_tsum_of_summable_integral_norm (integrableOn_poisson_series_term ha)
      (((Real.summable_pow_div_factorial (z * a)).mul_left a).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (norm_integral_poisson_series_term_le ha hz))
  have hI_val : (∫ x in Ioc (0 : ℝ) a, ∑' n : ℕ,
      ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) =
      Real.exp z * (Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z)) := by
    have hpt : ∀ x ∈ Ioc (0 : ℝ) a, (∑' n : ℕ,
        ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) = Real.exp (-x * z) / (x + 1) :=
      fun x _ ↦ by
        rw [tsum_div_const]
        have h0 : (∑' n : ℕ, (-x * z) ^ n / ((n.factorial : ℕ) : ℝ)) = Real.exp (-x * z) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        simpa [mul_comm] using congrArg (· / (x + 1)) h0
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpt,
      ← intervalIntegral.integral_of_le ha, integral_zero_a_exp_neg_mul_div ha hz]
  rw [tsum_congr (poisson_residual_term_eq ha),
    hsumm_int.tsum_mul_left (-z * Real.exp (-z)), hsum_int, hI_val]
  have he1 : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (-z * (Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z))) * he1

private lemma summable_poisson_mul_digamma_of_pos {z : ℝ} (hz : 0 < z) :
    Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * Real.digamma ((n + 1 : ℕ) : ℝ)) *
        (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) := by
  have hs1 : Summable (fun n : ℕ ↦
      ((|Real.eulerMascheroniConstant| + 1) * z * Real.exp (-z)) *
        (z ^ n / ((n.factorial : ℕ) : ℝ))) :=
    (Real.summable_pow_div_factorial z).mul_left _
  have hs2 : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else
        (z ^ 2 * Real.exp (-z)) * (z ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    exact ((Real.summable_pow_div_factorial z).mul_left (z ^ 2 * Real.exp (-z))).congr
      fun m ↦ by simp
  refine Summable.of_norm_bounded (hs1.add hs2) fun n ↦ ?_
  have hb := digamma_nat_bounds (n + 1) (by omega)
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n))]
  have habs : |Real.digamma ((n + 1 : ℕ) : ℝ)| ≤
      |Real.eulerMascheroniConstant| + ((n + 1 : ℕ) : ℝ) := by
    have hb1 : -Real.eulerMascheroniConstant ≤ Real.digamma ((n + 1 : ℕ) : ℝ) := hb.1
    have hb2 : Real.digamma ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := hb.2
    have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hgam1 := neg_abs_le Real.eulerMascheroniConstant
    have hgam2 := le_abs_self Real.eulerMascheroniConstant
    rw [abs_le, neg_add]
    exact ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)), abs_of_pos (Real.exp_pos (-z)),
    abs_of_nonneg (div_nonneg (pow_nonneg hz.le _) (Nat.cast_nonneg _))]
  have hfac : ((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) =
      z * (z ^ n / ((n.factorial : ℕ) : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  calc ((n + 1 : ℕ) : ℝ) * |Real.digamma ((n + 1 : ℕ) : ℝ)| *
        (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)
    _ ≤ ((n + 1 : ℕ) : ℝ) * (|Real.eulerMascheroniConstant| + ((n + 1 : ℕ) : ℝ)) *
          (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) := by
        gcongr
    _ = (|Real.eulerMascheroniConstant| + 1) * z * Real.exp (-z) *
          (z ^ n / ((n.factorial : ℕ) : ℝ)) +
        (n : ℝ) * z * Real.exp (-z) * (z ^ n / ((n.factorial : ℕ) : ℝ)) := by
        have h1 : ((n + 1 : ℕ) : ℝ) * (|Real.eulerMascheroniConstant| + ((n + 1 : ℕ) : ℝ)) *
            (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) =
            (|Real.eulerMascheroniConstant| + ((n + 1 : ℕ) : ℝ)) *
              (((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ))) *
              Real.exp (-z) := by ring
        rw [h1, hfac, Nat.cast_add, Nat.cast_one]; ring
    _ = ((|Real.eulerMascheroniConstant| + 1) * z * Real.exp (-z)) *
          (z ^ n / ((n.factorial : ℕ) : ℝ)) +
        if n = 0 then (0 : ℝ) else
          (z ^ 2 * Real.exp (-z)) * (z ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ)) := by
        rcases n with _ | k
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]

/-- Exact Poisson expectation of $n G_n(a)$:
$\mathbb{E}_{\mathrm{Poisson}(z)}[n G_n(a)] = z \ln z + z E_1((1 + a)z)$
for all $a \ge 0$ and $z > 0$ (Eq. (19)). -/
theorem poissonExpectation_mul_schuermannSeq {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    poissonExpectation z (fun n ↦ (n : ℝ) * schuermannSeq a n) =
      z * Real.log z + z * Real.expIntegralE1 ((1 + a) * z) := by
  have h1 := poissonExpectation_mul_digamma hz
  have h2 := poissonExpectation_sub_digamma_schuermannSeq ha hz
  rw [poissonExpectation_def] at h1 h2 ⊢
  have hsplit :
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * schuermannSeq a (n + 1)) *
        (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) =
      fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) * Real.digamma ((n + 1 : ℕ) : ℝ)) *
            (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) +
          (((n + 1 : ℕ) : ℝ) *
              (schuermannSeq a (n + 1) - Real.digamma ((n + 1 : ℕ) : ℝ))) *
            (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) :=
    funext fun n ↦ by ring
  rw [hsplit, (summable_poisson_mul_digamma_of_pos hz).tsum_add
    (summable_poisson_sub_digamma_schuermannSeq ha hz), h1, h2]
  ring

/-- Poisson-asymptotic bias identity for $\hat{H}_{\mathrm{Schuermann}}$: replacing each box's
binomial expectation by its Poisson expectation at $z_i = p_i N$ yields
$-\frac{1}{N} \sum_i (p_i N) E_1((1 + a_i) p_i N)$ (Eqs. (19)–(20)). -/
theorem poissonExpectation_schuermannPoissonEstimator {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) (p : StdSimplex NNReal ι) {a : ι → ℝ} (ha : ∀ i : ι, 0 ≤ a i) :
    (Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι,
        poissonExpectation ((p.weights i : ℝ) * (N : ℝ))
          (fun n ↦ (n : ℝ) * schuermannSeq (a i) n)) -
      shannonEntropyBoxes p =
        -((N : ℝ))⁻¹ * ∑ i : ι,
          ((p.weights i : ℝ) * (N : ℝ)) *
            Real.expIntegralE1 ((1 + a i) * ((p.weights i : ℝ) * (N : ℝ))) := by
  rw [shannonEntropyBoxes_eq_log_sub p hN]
  have hterm : ∀ i : ι,
      poissonExpectation ((p.weights i : ℝ) * (N : ℝ))
          (fun n ↦ (n : ℝ) * schuermannSeq (a i) n) -
        ((p.weights i : ℝ) * (N : ℝ)) * Real.log ((p.weights i : ℝ) * (N : ℝ)) =
      ((p.weights i : ℝ) * (N : ℝ)) *
        Real.expIntegralE1 ((1 + a i) * ((p.weights i : ℝ) * (N : ℝ))) := fun i ↦ by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (p.weights i)) with hpi | hpi
    · simp [← hpi, poissonExpectation_def]
    · have hzi : 0 < (p.weights i : ℝ) * (N : ℝ) := mul_pos hpi (Nat.cast_pos.mpr hN)
      rw [poissonExpectation_mul_schuermannSeq (ha i) hzi]; ring
  have hsum :
      (∑ i : ι, poissonExpectation ((p.weights i : ℝ) * (N : ℝ))
        (fun n ↦ (n : ℝ) * schuermannSeq (a i) n)) -
      (∑ i : ι, ((p.weights i : ℝ) * (N : ℝ)) * Real.log ((p.weights i : ℝ) * (N : ℝ))) =
      ∑ i : ι, ((p.weights i : ℝ) * (N : ℝ)) *
        Real.expIntegralE1 ((1 + a i) * ((p.weights i : ℝ) * (N : ℝ))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hterm i
  linear_combination -((N : ℝ))⁻¹ * hsum

/-- Nonpositivity of the Poisson-asymptotic bias of $\hat{H}_{\mathrm{Schuermann}}$ for every
$N \ge 1$, simplex $p$, and $a_i \ge 0$ (Eqs. (19)–(20)). -/
theorem poissonBias_schuermannPoissonEstimator_nonpos {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) (p : StdSimplex NNReal ι) {a : ι → ℝ} (ha : ∀ i : ι, 0 ≤ a i) :
    (Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι,
        poissonExpectation ((p.weights i : ℝ) * (N : ℝ))
          (fun n ↦ (n : ℝ) * schuermannSeq (a i) n)) -
      shannonEntropyBoxes p ≤ 0 := by
  rw [poissonExpectation_schuermannPoissonEstimator hN p ha]
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (Finset.sum_nonneg fun i _ ↦ ?_)
  rcases eq_or_lt_of_le (NNReal.coe_nonneg (p.weights i)) with hpi | hpi
  · simp [← hpi]
  · have hzi : 0 < (p.weights i : ℝ) * (N : ℝ) := mul_pos hpi (Nat.cast_pos.mpr hN)
    exact mul_nonneg hzi.le
      (Real.expIntegralE1_pos (mul_pos (by linarith [ha i]) hzi)).le

/-- Strict negativity of the Poisson-asymptotic bias of $\hat{H}_{\mathrm{Schuermann}}$ for every
$N \ge 1$, simplex $p$, and $a_i \ge 0$ (Eqs. (19)–(20)). -/
theorem poissonBias_schuermannPoissonEstimator_neg {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) (p : StdSimplex NNReal ι) {a : ι → ℝ} (ha : ∀ i : ι, 0 ≤ a i) :
    (Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι,
        poissonExpectation ((p.weights i : ℝ) * (N : ℝ))
          (fun n ↦ (n : ℝ) * schuermannSeq (a i) n)) -
      shannonEntropyBoxes p < 0 := by
  have hex : ∃ i : ι, 0 < (p.weights i : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hzero : ∀ i : ι, (p.weights i : ℝ) = 0 :=
      fun i ↦ le_antisymm (hnot i) (NNReal.coe_nonneg (p.weights i))
    have htot : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    simp [hzero] at htot
  rcases hex with ⟨i₀, hi₀⟩
  rw [poissonExpectation_schuermannPoissonEstimator hN p ha]
  have hN_inv_pos : (0 : ℝ) < ((N : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos hN_inv_pos) ?_
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ ((p.weights i : ℝ) * (N : ℝ)) *
      Real.expIntegralE1 ((1 + a i) * ((p.weights i : ℝ) * (N : ℝ))) := fun i _ ↦ by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (p.weights i)) with hpi | hpi
    · simp [← hpi]
    · have hzi : 0 < (p.weights i : ℝ) * (N : ℝ) := mul_pos hpi (Nat.cast_pos.mpr hN)
      exact mul_nonneg hzi.le (Real.expIntegralE1_pos (mul_pos (by linarith [ha i]) hzi)).le
  have hzi₀ : 0 < (p.weights i₀ : ℝ) * (N : ℝ) := mul_pos hi₀ (Nat.cast_pos.mpr hN)
  exact Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀,
    mul_pos hzi₀ (Real.expIntegralE1_pos (mul_pos (by linarith [ha i₀]) hzi₀))⟩

/-! ### Section 3: Binomial Identities for $G_n(a)$ (Eqs. (23)–(26)) -/

private lemma intervalIntegral_finset_sum_local {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∑ i ∈ s, ∫ x in a..b, f i x) = ∫ x in a..b, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [show (∑ j ∈ s, f j) = fun x ↦ ∑ j ∈ s, f j x from by ext x; simp] at hadd
    rw [← hadd]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change f i x + ∑ j ∈ s, f j x = ∑ j ∈ insert i s, f j x; rw [Finset.sum_insert hi]

/-- Exact binomial expectation of the Schürmann residual in integral form:
$\mathbb{E}_{N,p}[n(G_n(a) - \psi(n))] = -pN \int_0^a \frac{(1 - (1 + x)p)^{N-1}}{x + 1}\,dx$
for $N \ge 1$, $p \in \mathbb{R}$, and $a \ge 0$ (Eq. (23)). -/
theorem boxExpectation_sub_digamma_schuermannSeq_integral
    {N : ℕ} (hN : 1 ≤ N) {p a : ℝ} (ha : 0 ≤ a) :
    boxExpectation N p (fun n ↦ (n : ℝ) * (schuermannSeq a n - Real.digamma (n : ℝ))) =
      -(p * N) * ∫ x in (0 : ℝ)..a, (1 - (1 + x) * p) ^ (N - 1) / (x + 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [Nat.succ_sub_one, boxExpectation_def]
  have ha1 : -1 < a := by linarith
  have hterm_int : ∀ n ∈ Finset.Icc 1 (M + 1),
      ((n : ℝ) * (schuermannSeq a n - Real.digamma (n : ℝ))) *
        ((M + 1).choose n : ℝ) * p ^ n * (1 - p) ^ (M + 1 - n) =
      ∫ x in (0 : ℝ)..a,
        ((n : ℝ) * (-1 : ℝ) ^ n * ((M + 1).choose n : ℝ) * p ^ n * (1 - p) ^ (M + 1 - n)) *
          (x ^ (n - 1) / (x + 1)) := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [schuermannSeq_succ, add_sub_cancel_left, schuermannResidual_succ, Nat.succ_sub_one,
      intervalIntegral.integral_const_mul (𝕜 := ℝ)]
    simp only [pow_succ']; ring
  rw [Finset.sum_congr rfl hterm_int,
    intervalIntegral_finset_sum_local (Finset.Icc 1 (M + 1)) _ (fun n _ ↦
      (intervalIntegrable_pow_div_add_one_of_gt ha1 (n - 1)).const_mul _),
    ← intervalIntegral.integral_const_mul (𝕜 := ℝ)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hre :
      (∑ n ∈ Finset.Icc 1 (M + 1),
        ((n : ℝ) * (-1 : ℝ) ^ n * ((M + 1).choose n : ℝ) * p ^ n * (1 - p) ^ (M + 1 - n)) *
          (x ^ (n - 1) / (x + 1))) =
      -(p * ((M + 1 : ℕ) : ℝ)) *
        ((∑ m ∈ Finset.range (M + 1),
          (M.choose m : ℝ) * (-p * x) ^ m * (1 - p) ^ (M - m)) / (x + 1)) := by
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_bij (s := Finset.Icc 1 (M + 1)) (t := Finset.range (M + 1))
      (fun n _ ↦ n - 1)
      (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega))
      (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by
        rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
      (fun n hn ↦ ?_)
    rw [Finset.mem_Icc] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_sub_add_right]
    have habs : ((M + 1 : ℕ) : ℝ) * (M.choose m : ℝ) =
        ((M + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq M m
    rw [pow_succ', pow_succ', neg_eq_neg_one_mul, mul_pow, mul_pow, one_pow, mul_one, mul_one]
    have h1 : (((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) * (-1 : ℝ) ^ m) * ((M + 1).choose (m + 1) : ℝ) *
        (p * p ^ m) * (1 - p) ^ (M - m)) * (x ^ m / (x + 1)) =
        -(p * (((M + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
          ((M.choose m : ℝ)⁻¹ * (M.choose m : ℝ)) *
          (((-1) ^ m * (p ^ m * x ^ m)) * (1 - p) ^ (M - m) * (x + 1)⁻¹)) := by
      by_cases hch : (M.choose m : ℝ) = 0
      · exfalso; exact (Nat.choose_pos (by omega)).ne' (Nat.cast_eq_zero.mp hch)
      · rw [inv_mul_cancel₀ hch]; ring
    rw [h1, ← habs]; field_simp; rw [neg_pow]; ring
  have hbinom : (∑ m ∈ Finset.range (M + 1),
      (M.choose m : ℝ) * (-p * x) ^ m * (1 - p) ^ (M - m)) = (1 - (1 + x) * p) ^ M := by
    have hb := add_pow (-p * x) (1 - p) M
    rw [show -p * x + (1 - p) = 1 - (1 + x) * p by ring] at hb
    rw [hb]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hre, hbinom]

/-- Substituted binomial expectation of the Schürmann residual:
$\mathbb{E}_{N,p}[n(G_n(a) - \psi(n))] = -pN \int_{1 - (1 + a)p}^{1 - p} \frac{t^{N-1}}{1 - t}\,dt$
for $N \ge 1$, $p > 0$, and $a \ge 0$ (Eq. (25)). -/
theorem boxExpectation_sub_digamma_schuermannSeq_subst
    {N : ℕ} (hN : 1 ≤ N) {p a : ℝ} (hp₀ : 0 < p) (ha : 0 ≤ a) :
    boxExpectation N p (fun n ↦ (n : ℝ) * (schuermannSeq a n - Real.digamma (n : ℝ))) =
      -(p * N) * ∫ t in (1 - (1 + a) * p)..(1 - p), t ^ (N - 1) / (1 - t) := by
  rw [boxExpectation_sub_digamma_schuermannSeq_integral hN ha]
  congr 1
  have hsub := intervalIntegral.mul_integral_comp_sub_mul
    (f := fun t : ℝ ↦ t ^ (N - 1) / (1 - t)) (a := (0 : ℝ)) (b := a) (c := p) (d := 1 - p)
  rw [mul_zero, sub_zero, show (1 - p) - p * a = 1 - (1 + a) * p by ring] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [show (1 - p) - p * x = 1 - (1 + x) * p by ring,
    show 1 - (1 - (1 + x) * p) = p * (x + 1) by ring]
  field_simp [hp₀.ne']

/-- Poisson limit of the binomial expectation of the Schürmann residual:
$\mathbb{E}_{N, z/N}[n(G_n(a) - \psi(n))] \to -z(E_1(z) - E_1((1 + a)z))$
as $N \to \infty$ for $a \ge 0$ and $z > 0$ (Eq. (24), line 262). -/
theorem tendsto_boxExpectation_sub_digamma_schuermannSeq {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    Filter.Tendsto
      (fun N : ℕ ↦ boxExpectation N (z / (N : ℝ))
        (fun n ↦ (n : ℝ) * (schuermannSeq a n - Real.digamma (n : ℝ))))
      Filter.atTop (nhds (-z * (Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z)))) := by
  have hpt : ∀ x : ℝ, x ∈ Ioc (0 : ℝ) a →
      Tendsto (fun N : ℕ ↦ (1 - (1 + x) * (z / (N : ℝ))) ^ (N - 1) / (x + 1))
        atTop (𝓝 (Real.exp (-((1 + x) * z)) / (x + 1))) := by
    intro x _
    set w : ℝ := (1 + x) * z
    have hfac : Tendsto (fun N : ℕ ↦ (1 + (-w) / (N : ℝ))⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have h0 := (tendsto_const_nhds (x := -w)).div_atTop tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).inv₀ (by norm_num)
    have hpow_sub : Tendsto (fun N : ℕ ↦ (1 - w / (N : ℝ)) ^ (N - 1))
        atTop (𝓝 (Real.exp (-w))) := by
      refine (by simpa using (Real.tendsto_one_add_div_pow_exp (-w)).mul hfac :
        Tendsto (fun N : ℕ ↦ (1 + (-w) / (N : ℝ)) ^ N * (1 + (-w) / (N : ℝ))⁻¹)
          atTop (𝓝 (Real.exp (-w)))).congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil w + 1)] with N hN
      have hNw : w < (N : ℝ) :=
        (Nat.le_ceil w).trans_lt (by exact_mod_cast (by omega : Nat.ceil w < N))
      have hN1 : 1 ≤ N := by omega
      have hne : 1 - w / (N : ℝ) ≠ 0 :=
        sub_ne_zero.mpr ((div_lt_one (Nat.cast_pos.mpr hN1)).mpr hNw).ne'
      rw [show 1 + (-w) / (N : ℝ) = 1 - w / (N : ℝ) by ring,
        show (1 - w / (N : ℝ)) ^ N = (1 - w / (N : ℝ)) ^ (N - 1) * (1 - w / (N : ℝ)) by
          rw [← pow_succ, Nat.sub_add_cancel hN1], mul_assoc, mul_inv_cancel₀ hne, mul_one]
    refine (hpow_sub.div_const (x + 1)).congr fun N ↦ ?_
    rw [show (1 + x) * (z / (N : ℝ)) = w / (N : ℝ) by simp only [w]; ring]
  set M₀ : ℕ := Nat.ceil ((1 + a) * z) + 1
  have hlim_shift : Tendsto (fun k : ℕ ↦
      ∫ x in Ioc (0 : ℝ) a, (1 - (1 + x) * (z / ((k + M₀ : ℕ) : ℝ))) ^ (k + M₀ - 1) / (x + 1))
      atTop (𝓝 (∫ x in Ioc (0 : ℝ) a, Real.exp (-((1 + x) * z)) / (x + 1))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (fun k ↦ (by fun_prop : Measurable fun x : ℝ ↦
        (1 - (1 + x) * (z / ((k + M₀ : ℕ) : ℝ))) ^ (k + M₀ - 1) / (x + 1)).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun k ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        (hpt x hx).comp (tendsto_add_atTop_nat M₀))
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hNpos : (0 : ℝ) < ((k + M₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hleN : (1 + a) * z ≤ ((k + M₀ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((1 + a) * z) ≤ k + M₀))
    have hnum_nonneg : 0 ≤ 1 - (1 + x) * (z / ((k + M₀ : ℕ) : ℝ)) := by
      rw [sub_nonneg, ← mul_div_assoc, div_le_one hNpos]
      exact (mul_le_mul_of_nonneg_right (by linarith [hx.2]) hz.le).trans hleN
    have hnum_le : 1 - (1 + x) * (z / ((k + M₀ : ℕ) : ℝ)) ≤ 1 := by
      linarith [mul_nonneg (by linarith [hx.1] : 0 ≤ 1 + x) (div_nonneg hz.le hNpos.le)]
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hnum_nonneg _) (by linarith [hx.1]))]
    exact (div_le_self (pow_nonneg hnum_nonneg _) (by linarith [hx.1])).trans
      (pow_le_one₀ hnum_nonneg hnum_le)
  have hlim_int : Tendsto (fun N : ℕ ↦
      ∫ x in (0 : ℝ)..a, (1 - (1 + x) * (z / (N : ℝ))) ^ (N - 1) / (x + 1))
      atTop (𝓝 (Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z))) := by
    have hval : (∫ x in Ioc (0 : ℝ) a, Real.exp (-((1 + x) * z)) / (x + 1)) =
        Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z) := by
      rw [← intervalIntegral.integral_of_le ha]
      have hcongr : (∫ x in (0 : ℝ)..a, Real.exp (-((1 + x) * z)) / (x + 1)) =
          Real.exp (-z) * ∫ x in (0 : ℝ)..a, Real.exp (-x * z) / (x + 1) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [mul_div_assoc', ← Real.exp_add, show -z + -x * z = -((1 + x) * z) by ring]
      rw [hcongr, integral_zero_a_exp_neg_mul_div ha hz]
      have he1 : Real.exp (-z) * Real.exp z = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination (Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z)) * he1
    rw [hval] at hlim_shift
    exact ((tendsto_add_atTop_iff_nat M₀).mp hlim_shift).congr
      fun N ↦ (intervalIntegral.integral_of_le ha).symm
  refine (tendsto_const_nhds.mul hlim_int).congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil z + 1)] with N hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rw [boxExpectation_sub_digamma_schuermannSeq_integral hN1 ha, div_mul_cancel₀ _ hNpos.ne']

/-- Exact binomial expectation of $n G_n(a)$:
$\mathbb{E}_{N,p}[n G_n(a)] = pN\ln(pN) + pN[\psi(N) - \ln N] +
pN\int_0^{1 - (1 + a)p} \frac{x^{N-1}}{1 - x}\,dx$
for all $N \ge 1$, $0 \le p \le 1$, and $a \ge 0$ (Eq. (26)). -/
theorem boxExpectation_mul_schuermannSeq
    {N : ℕ} (hN : 1 ≤ N) {p a : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ha : 0 ≤ a) :
    boxExpectation N p (fun n ↦ (n : ℝ) * schuermannSeq a n) =
      (p * N) * Real.log (p * N) + (p * N) * (Real.digamma (N : ℝ) - Real.log (N : ℝ)) +
        (p * N) * ∫ x in (0 : ℝ)..(1 - (1 + a) * p), x ^ (N - 1) / (1 - x) := by
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · rw [boxExpectation_def, Finset.sum_eq_zero fun n hn ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hn).1; omega)]; ring]; ring
  have hsplit :
      boxExpectation N p (fun n ↦ (n : ℝ) * schuermannSeq a n) =
        boxExpectation N p (fun n ↦ (n : ℝ) * Real.digamma (n : ℝ)) +
          boxExpectation N p (fun n ↦ (n : ℝ) * (schuermannSeq a n - Real.digamma (n : ℝ))) := by
    simp only [boxExpectation_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_sub :
      (∫ x in (0 : ℝ)..(1 - p), x ^ (N - 1) / (1 - x)) -
        (∫ t in (1 - (1 + a) * p)..(1 - p), t ^ (N - 1) / (1 - t)) =
        ∫ x in (0 : ℝ)..(1 - (1 + a) * p), x ^ (N - 1) / (1 - x) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (N - 1) / (1 - x)) (Set.Iio 1) :=
      (continuousOn_pow (N - 1)).div (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
    have huIcc : ∀ {b c : ℝ}, b < 1 → c < 1 → Set.uIcc b c ⊆ Set.Iio 1 := fun hb hc x hx ↦ by
      rcases Set.mem_uIcc.mp hx with ⟨_, h⟩ | ⟨_, h⟩
      · exact lt_of_le_of_lt h hc
      · exact lt_of_le_of_lt h hb
    have h1_lt : 1 - (1 + a) * p < 1 := by linarith [mul_pos (by linarith : 0 < 1 + a) hp_pos]
    have h2_lt : 1 - p < 1 := by linarith
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := 1 - (1 + a) * p) (c := 1 - p)
      (hcont.mono (huIcc zero_lt_one h1_lt)).intervalIntegrable
      (hcont.mono (huIcc h1_lt h2_lt)).intervalIntegrable
    linarith
  rw [hsplit, boxExpectation_mul_digamma hN hp₀ hp₁,
    boxExpectation_sub_digamma_schuermannSeq_subst hN hp_pos ha]
  linear_combination (p * N) * hint_sub

/-! ### Section 4: Generalized Schürmann Estimator and Zero-Bias & Finite-Variance Theorem
(Eqs. (27)–(28)) -/

private lemma generalizedSchuermannEstimator_eq_add_box {ι : Type*} [Fintype ι]
    (N : ℕ) (a : ι → ℝ) (n : ι → ℕ) :
    generalizedSchuermannEstimator N a n =
      (Real.digamma (N : ℝ) - Real.log (N : ℝ)) +
        generalizedBoxEstimator N (fun i ↦ schuermannSeq (a i)) n := by
  rw [generalizedSchuermannEstimator_def, generalizedBoxEstimator_def]; ring

/-- Multinomial expectation of the generalized Schürmann estimator $\hat{H}_{\mathrm{opt}}$
expressed via single-box binomial expectations. -/
theorem multinomialExpectation_generalizedSchuermannEstimator_eq {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (a : ι → ℝ) :
    multinomialExpectation N p (generalizedSchuermannEstimator N a) =
      Real.digamma (N : ℝ) -
        ((N : ℝ))⁻¹ * ∑ i : ι,
          boxExpectation N (p.weights i : ℝ) (fun m ↦ (m : ℝ) * schuermannSeq (a i) m) := by
  rw [multinomialExpectation_def]
  simp_rw [generalizedSchuermannEstimator_eq_add_box N a]
  rw [integral_add (integrable_const _)
    (TauCeti.Probability.integrable_multinomialMeasure _ N p),
    integral_const, probReal_univ, one_smul]
  have hbox := multinomialExpectation_generalizedBoxEstimator N p (fun i ↦ schuermannSeq (a i))
  rw [multinomialExpectation_def] at hbox
  rw [hbox]; ring

/-- Exact multinomial expectation of $\hat{H}_{\mathrm{opt}}$:
$\mathbb{E}[\hat{H}_{\mathrm{opt}}] = H(p) -
\sum_i p_i \int_0^{1 - (1 + a_i) p_i} \frac{x^{N-1}}{1 - x}\,dx$
for all $N \ge 1$, $p$, and $a_i \ge 0$ (Eqs. (26)–(27)). -/
theorem multinomialExpectation_generalizedSchuermannEstimator {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (p : StdSimplex NNReal ι) {a : ι → ℝ} (ha : ∀ i : ι, 0 ≤ a i) :
    multinomialExpectation N p (generalizedSchuermannEstimator N a) =
      shannonEntropyBoxes p -
        ∑ i : ι, (p.weights i : ℝ) *
          ∫ x in (0 : ℝ)..(1 - (1 + a i) * (p.weights i : ℝ)), x ^ (N - 1) / (1 - x) := by
  have hN_pos : 0 < N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
  have hsum_p : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hp_le : ∀ i : ι, (p.weights i : ℝ) ≤ 1 := fun i ↦
    hsum_p ▸ Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg (p.weights j)) (Finset.mem_univ i)
  rw [multinomialExpectation_generalizedSchuermannEstimator_eq,
    shannonEntropyBoxes_eq_log_sub p hN_pos]
  have hbox_sum :
      (∑ i : ι, boxExpectation N (p.weights i : ℝ) (fun m ↦ (m : ℝ) * schuermannSeq (a i) m)) =
      (∑ i : ι, ((p.weights i : ℝ) * (N : ℝ)) * Real.log ((p.weights i : ℝ) * (N : ℝ))) +
        (N : ℝ) * (Real.digamma (N : ℝ) - Real.log (N : ℝ)) +
        (N : ℝ) * ∑ i : ι, (p.weights i : ℝ) *
          ∫ x in (0 : ℝ)..(1 - (1 + a i) * (p.weights i : ℝ)), x ^ (N - 1) / (1 - x) := by
    simp_rw [boxExpectation_mul_schuermannSeq hN (NNReal.coe_nonneg _) (hp_le _) (ha _),
      Finset.sum_add_distrib]
    have hs1 :
        (∑ i : ι, ((p.weights i : ℝ) * (N : ℝ)) * (Real.digamma (N : ℝ) - Real.log (N : ℝ))) =
        (N : ℝ) * (Real.digamma (N : ℝ) - Real.log (N : ℝ)) := by
      have hfactor : ∀ i : ι,
          ((p.weights i : ℝ) * (N : ℝ)) * (Real.digamma (N : ℝ) - Real.log (N : ℝ)) =
            ((N : ℝ) * (Real.digamma (N : ℝ) - Real.log (N : ℝ))) * (p.weights i : ℝ) :=
        fun _ ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum, hsum_p, mul_one]
    have hs2 :
        (∑ i : ι, ((p.weights i : ℝ) * (N : ℝ)) *
          ∫ x in (0 : ℝ)..(1 - (1 + a i) * (p.weights i : ℝ)), x ^ (N - 1) / (1 - x)) =
        (N : ℝ) * ∑ i : ι, (p.weights i : ℝ) *
          ∫ x in (0 : ℝ)..(1 - (1 + a i) * (p.weights i : ℝ)), x ^ (N - 1) / (1 - x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2]
  rw [hbox_sum]; field_simp [hN_ne]; ring

/-- Exact multinomial bias of the generalized Schürmann estimator $\hat{H}_{\mathrm{opt}}$:
$\Delta[\hat{H}_{\mathrm{opt}}] = -\sum_i p_i \int_0^{1 - (1 + a_i) p_i} \frac{x^{N-1}}{1 - x}\,dx$
for all $N \ge 1$, $p$, and $a_i \ge 0$ (Eqs. (26)–(27)). -/
theorem multinomialBias_generalizedSchuermannEstimator {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (p : StdSimplex NNReal ι) {a : ι → ℝ} (ha : ∀ i : ι, 0 ≤ a i) :
    multinomialBias N p (generalizedSchuermannEstimator N a) =
      -∑ i : ι, (p.weights i : ℝ) *
        ∫ x in (0 : ℝ)..(1 - (1 + a i) * (p.weights i : ℝ)), x ^ (N - 1) / (1 - x) := by
  rw [multinomialBias_def, multinomialExpectation_generalizedSchuermannEstimator hN p ha]; ring

/-- Square-integrability of $\hat{H}_{\mathrm{opt}}$ under `multinomialMeasure N p` for any
sample size $N$, simplex $p$, and parameter vector $a$. -/
theorem memLp_generalizedSchuermannEstimator {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (a : ι → ℝ) :
    MeasureTheory.MemLp (generalizedSchuermannEstimator N a) 2
      (TauCeti.Probability.multinomialMeasure N p) := by
  have heq : generalizedSchuermannEstimator N a =
      fun n ↦ (Real.digamma (N : ℝ) - Real.log (N : ℝ)) +
        generalizedBoxEstimator N (fun i ↦ schuermannSeq (a i)) n :=
    funext (generalizedSchuermannEstimator_eq_add_box N a)
  rw [heq]
  exact (memLp_const _).add (memLp_generalizedBoxEstimator N p (fun i ↦ schuermannSeq (a i)))

/-- Finiteness of the variance of $\hat{H}_{\mathrm{opt}}$ under `multinomialMeasure N p` for any
sample size $N$, simplex $p$, and parameter vector $a$. -/
theorem multinomialVariance_generalizedSchuermannEstimator_fin {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (a : ι → ℝ) :
    ProbabilityTheory.evariance (generalizedSchuermannEstimator N a)
      (TauCeti.Probability.multinomialMeasure N p) < ⊤ :=
  multinomialVariance_fin N p (generalizedSchuermannEstimator N a)

/-- Exact unbiasedness of $\hat{H}_{\mathrm{opt}}$ at the bias-optimal parameter vector
$a_i^*(p) = (1 - p_i) / p_i$ when all box weights are strictly positive (Eq. (28)). -/
theorem multinomialBias_generalizedSchuermannEstimator_optimal_eq_zero {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (p : StdSimplex NNReal ι) (hp : ∀ i : ι, 0 < (p.weights i : ℝ)) :
    multinomialBias N p (generalizedSchuermannEstimator N (optimalSchuermannParam p)) = 0 := by
  have hsum_p : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hp_le : ∀ i : ι, (p.weights i : ℝ) ≤ 1 := fun i ↦
    hsum_p ▸ Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg (p.weights j)) (Finset.mem_univ i)
  have ha_nonneg : ∀ i : ι, 0 ≤ optimalSchuermannParam p i := fun i ↦ by
    rw [optimalSchuermannParam_def]
    exact div_nonneg (sub_nonneg.mpr (hp_le i)) (hp i).le
  rw [multinomialBias_generalizedSchuermannEstimator hN p ha_nonneg, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hlim : 1 - (1 + optimalSchuermannParam p i) * (p.weights i : ℝ) = 0 := by
    rw [optimalSchuermannParam_def]
    field_simp [(hp i).ne']; ring
  rw [hlim, intervalIntegral.integral_same, mul_zero]

/-- **Zero-Bias and Finite-Variance Theorem**: for every sample size $N \ge 1$ and every discrete
probability distribution $p$ on a finite alphabet $\iota$ (including distributions with zero-weight
boxes), there exists a nonnegative parameter choice $a_i \ge 0$ for which the generalized
Schürmann estimator $\hat{H}_{\mathrm{opt}}$ is identically unbiased
($\Delta[\hat{H}_{\mathrm{opt}}] = 0$), square-integrable ($L^2$), and has finite variance
(`schuermann.tex` lines 25–27, 279–291, 462–466). -/
theorem exists_zero_bias_finite_variance_generalizedSchuermann {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (p : StdSimplex NNReal ι) :
    ∃ a : ι → ℝ,
      (∀ i : ι, 0 ≤ a i) ∧
      multinomialBias N p (generalizedSchuermannEstimator N a) = 0 ∧
      MeasureTheory.MemLp (generalizedSchuermannEstimator N a) 2
        (TauCeti.Probability.multinomialMeasure N p) ∧
      ProbabilityTheory.evariance (generalizedSchuermannEstimator N a)
        (TauCeti.Probability.multinomialMeasure N p) < ⊤ := by
  have hsum_p : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hp_le : ∀ i : ι, (p.weights i : ℝ) ≤ 1 := fun i ↦
    hsum_p ▸ Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg (p.weights j)) (Finset.mem_univ i)
  let a : ι → ℝ := fun i ↦ if p.weights i = 0 then 0 else optimalSchuermannParam p i
  have ha_nonneg : ∀ i : ι, 0 ≤ a i := fun i ↦ by
    dsimp [a]
    split_ifs with hpi
    · exact le_rfl
    · rw [optimalSchuermannParam_def]
      exact div_nonneg (sub_nonneg.mpr (hp_le i)) (NNReal.coe_nonneg (p.weights i))
  refine ⟨a, ha_nonneg, ?_, memLp_generalizedSchuermannEstimator N p a,
    multinomialVariance_generalizedSchuermannEstimator_fin N p a⟩
  rw [multinomialBias_generalizedSchuermannEstimator hN p ha_nonneg, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hpi : p.weights i = 0
  · simp [hpi]
  · have hpi_pos : 0 < (p.weights i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hpi)
    have hlim : 1 - (1 + a i) * (p.weights i : ℝ) = 0 := by
      simp only [a, hpi, ↓reduceIte, optimalSchuermannParam_def]
      field_simp [hpi_pos.ne']; ring
    rw [hlim, intervalIntegral.integral_same, mul_zero]

/-- Two-box uniform specialization: for two boxes with $p_0 = p_1 = 1/2$ and $a_0 = a_1 = 1$
(the $\psi(N)$-corrected Grassberger estimator), the bias vanishes identically for every
sample size $N \ge 1$ (`schuermann.tex` lines 293–295). -/
theorem multinomialBias_grassbergerG_corrected_uniform_two
    {N : ℕ} (hN : 1 ≤ N) (p : StdSimplex NNReal (Fin 2))
    (hp : ∀ i : Fin 2, (p.weights i : ℝ) = 1 / 2) :
    multinomialBias N p (generalizedSchuermannEstimator N (fun _ : Fin 2 ↦ (1 : ℝ))) = 0 := by
  rw [multinomialBias_generalizedSchuermannEstimator hN p (fun _ ↦ by norm_num), neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hp i, show (1 : ℝ) - (1 + 1) * (1 / 2) = 0 by norm_num,
    intervalIntegral.integral_same, mul_zero]

end Papers.arxiv_2111_11175
