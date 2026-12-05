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

public import Papers.arxiv_2111_11175.Defs
public import Papers.arxiv_2111_11175.DigammaAndPoisson
public import Papers.arxiv_2111_11175.MultinomialMarginals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Asymptotic Variance Blow-Up, Benchmarks, and Mutual Information Identities

Formalization of the sign alternation and exponential growth of $g_n(a)$ and $G_n(a)$ for $a > 1$,
the single-box variance lower bound and asymptotic variance blow-up when $p_i a_i^2 > 1$, the
binary and ternary analytical benchmarks (Figs. 1–2 and the $N = 3$ uniform bit test), and the
binary mutual information identities (Fig. 3) from Peter Grassberger,
*On Generalized Schürmann Entropy Estimators* (`arXiv:2111.11175v1`).

## Main declarations

* `sign_schuermannResidual_pos`, `schuermannResidual_even_pos`, `schuermannResidual_odd_neg`,
  `abs_schuermannResidual_ge`, `tendsto_abs_schuermannResidual_atTop`, `abs_schuermannSeq_ge`,
  `tendsto_abs_schuermannSeq_atTop`: sign alternation and exponential divergence of $g_n(a)$ and
  $G_n(a)$ for $a > 1$ (`schuermann.tex` lines 324–327).
* `multinomialVariance_ge_singleton`, `multinomialVariance_generalizedSchuermann_ge_single_box`,
  `tendsto_multinomialVariance_generalizedSchuermann_atTop`,
  `multinomialExpectation_generalizedSchuermann_optimal`,
  `tendsto_multinomialVariance_optimalSchuermann_atTop`: singleton variance bound, zero-bias
  expectation at $a_i^*$, and exponential variance blow-up when $p_i a_i^2 > 1$ (lines 309–310,
  327–330, 374–378).
* `shannonEntropyBits`, `uniformBinarySimplex`, `asymmetricBinarySimplex`,
  `asymmetricTernarySimplex`: Shannon entropy in bits and benchmark probability simplices.
* `shannonEntropyBits_uniform_binary`, `optimalSchuermannParam_uniform_binary`,
  `naiveEntropy_uniform_binary_three`, `naiveEntropy_uniform_binary_three_bounds`,
  `optimalSchuermannParam_asymmetric_binary`, `shannonEntropyBits_asymmetric_binary_bounds`,
  `asymmetric_binary_variance_blowup_cond`, `optimalSchuermannParam_asymmetric_ternary`,
  `shannonEntropyBits_asymmetric_ternary_bounds`: analytical benchmark identities and numerical
  bounds (lines 297–303, 336–383, Figs. 1–2).
* `mutualInfoRV_eq_shannonEntropy_sub_condEntropy`, `shannonEntropyRVReal_uniform_bool`,
  `mutualInfoRV_uniform_bool_bounds`, `mutualInfoRV_uniform_bool_eq_zero_iff`: binary mutual
  information decomposition and zero-information characterization (lines 389–461, Fig. 3).

## Source correspondence

* Lines 297–461 and Figures 1–3 in `schuermann.tex`
  (`arXiv:2111.11175v1`).

## Formalization Notes

* In the caption of Figure 2 (line 360 of `schuermann.tex`), the bias-optimal parameter for
  $p_1 = 0.25$ is printed as $a_1^* = 2.5$; from Eq. (28) ($a_i^* = (1 - p_i) / p_i$), the exact
  value is $a_1^* = (1 - 1/4) / (1/4) = 3$, proved in
  `optimalSchuermannParam_asymmetric_ternary` and
  `not_optimalSchuermannParam_asymmetric_ternary_one_eq_five_halves`.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2111_11175

private instance {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex NNReal ι) :
    IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure N p) :=
  TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N p

/-! ### Section 1: Sign Alternation and Exponential Growth of $g_n(a)$ and $G_n(a)$ -/

private lemma integral_pow_div_add_one_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 < ∫ x in (0 : ℝ)..a, x ^ m / (x + 1) := by
  refine intervalIntegral.integral_pos ha ?_ ?_ ⟨a, right_mem_Icc.mpr ha.le, ?_⟩
  · exact (continuousOn_pow m).div (continuousOn_id.add continuousOn_const)
      fun x hx ↦ by linarith [hx.1]
  · intro x hx
    exact div_nonneg (pow_nonneg hx.1.le m) (by linarith [hx.1])
  · exact div_pos (pow_pos ha m) (by linarith)

/-- Sign alternation of the Schürmann integral residual: $(-1)^n g_n(a) > 0$ for all $a > 0$
and $n \ge 1$ (`schuermann.tex` lines 324–325). -/
theorem sign_schuermannResidual_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    0 < (-1 : ℝ) ^ n * schuermannResidual a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [schuermannResidual_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]
  exact integral_pow_div_add_one_pos ha m

/-- Even-indexed residuals are strictly positive: $g_{2k}(a) > 0$ for $a > 0$ and $k \ge 1$. -/
theorem schuermannResidual_even_pos {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    0 < schuermannResidual a (2 * k) := by
  have h := sign_schuermannResidual_pos ha (by omega : 1 ≤ 2 * k)
  rwa [pow_mul, neg_one_sq, one_pow, one_mul] at h

/-- Odd-indexed residuals are strictly negative: $g_{2k+1}(a) < 0$ for $a > 0$ and $k \ge 0$. -/
theorem schuermannResidual_odd_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    schuermannResidual a (2 * k + 1) < 0 := by
  have h := sign_schuermannResidual_pos ha (by omega : 1 ≤ 2 * k + 1)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at h
  linarith

/-- Exponential lower bound $|g_n(a)| \ge \frac{a^n}{n(a + 1)}$ for all $a > 0$ and $n \ge 1$. -/
theorem abs_schuermannResidual_ge {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    a ^ n / ((n : ℝ) * (a + 1)) ≤ |schuermannResidual a n| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [schuermannResidual_succ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (integral_pow_div_add_one_pos ha m)]
  have hlow : (∫ x in (0 : ℝ)..a, x ^ m / (a + 1)) ≤ ∫ x in (0 : ℝ)..a, x ^ m / (x + 1) := by
    refine intervalIntegral.integral_mono_on ha.le ?_ ?_ fun x hx ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ha.le]
      exact (continuousOn_pow m).div_const (a + 1)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ha.le]
      exact (continuousOn_pow m).div (continuousOn_id.add continuousOn_const)
        fun y hy ↦ by linarith [hy.1]
    · exact div_le_div_of_nonneg_left (pow_nonneg hx.1 m) (by linarith [hx.1]) (by linarith [hx.2])
  have hval : (∫ x in (0 : ℝ)..a, x ^ m / (a + 1)) =
      a ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (a + 1)) := by
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
      div_div]
    push_cast; ring
  exact hval ▸ hlow

private lemma nat_sub_pow_le_factorial_mul_choose :
    ∀ k n : ℕ, (n - k) ^ (k + 1) ≤ (k + 1).factorial * n.choose (k + 1)
  | 0, n => by simp
  | j + 1, n => by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ, pow_succ']
    have hih : (n - j) ^ (j + 1) ≤ n.descFactorial (j + 1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact nat_sub_pow_le_factorial_mul_choose j n
    have hsub : (n - (j + 1)) ^ (j + 1) ≤ (n - j) ^ (j + 1) :=
      Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.le_succ j) n) (j + 1)
    exact Nat.mul_le_mul_left _ (hsub.trans hih)

private lemma tendsto_pow_div_nat_pow_atTop {r : ℝ} (hr : 1 < r) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ r ^ n / (n : ℝ) ^ k) atTop atTop := by
  set δ : ℝ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr
  have hlin : Tendsto (fun n : ℕ ↦
      (δ ^ (k + 1) / ((2 : ℝ) ^ k * ((k + 1).factorial : ℝ))) * ((n - k : ℕ) : ℝ))
      atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    exact tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat k)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
  have hchoose_le : ((n.choose (k + 1) : ℕ) : ℝ) * δ ^ (k + 1) ≤ r ^ n := by
    have hpow := add_pow δ 1 n
    rw [show δ + 1 = r by ring] at hpow
    rw [hpow]
    have hmem : k + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum (f := fun j ↦ δ ^ j * 1 ^ (n - j) * (n.choose j : ℝ))
      (fun j _ ↦ by positivity) hmem
    simpa only [one_pow, mul_one] using (mul_comm _ _).trans_le hterm
  have hn_le : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n - k) := by omega
    exact_mod_cast hnat
  have hpow_le : (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k := by
    calc (n : ℝ) ^ k ≤ (2 * ((n - k : ℕ) : ℝ)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le k
      _ = (2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k := mul_pow _ _ _
  have hprod_le : ((n - k : ℕ) : ℝ) ^ (k + 1) ≤
      ((k + 1).factorial : ℝ) * ((n.choose (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast nat_sub_pow_le_factorial_mul_choose k n
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos hnk_pos]
  calc δ ^ (k + 1) * ((n - k : ℕ) : ℝ) * (n : ℝ) ^ k
    _ ≤ δ ^ (k + 1) * ((n - k : ℕ) : ℝ) * ((2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (2 : ℝ) ^ k * (δ ^ (k + 1) * ((n - k : ℕ) : ℝ) ^ (k + 1)) := by rw [pow_succ']; ring
    _ ≤ (2 : ℝ) ^ k * (δ ^ (k + 1) * (((k + 1).factorial : ℝ) * ((n.choose (k + 1) : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)
    _ = ((k + 1).factorial : ℝ) * (((n.choose (k + 1) : ℕ) : ℝ) * δ ^ (k + 1)) * (2 : ℝ) ^ k := by
        ring
    _ ≤ ((k + 1).factorial : ℝ) * r ^ n * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hchoose_le (Nat.cast_nonneg _)) (by positivity)
    _ = r ^ n * ((2 : ℝ) ^ k * ((k + 1).factorial : ℝ)) := by ring

/-- Exponential divergence $|g_n(a)| \to \infty$ as $n \to \infty$ for every $a > 1$
(`schuermann.tex` lines 324–325). -/
theorem tendsto_abs_schuermannResidual_atTop {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ ↦ |schuermannResidual a n|) atTop atTop := by
  have ha0 : 0 < a := by linarith
  have hdiv : Tendsto (fun n : ℕ ↦ (a + 1)⁻¹ * (a ^ n / (n : ℝ) ^ 1)) atTop atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr (by linarith)) (tendsto_pow_div_nat_pow_atTop ha 1)
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc (a + 1)⁻¹ * (a ^ n / (n : ℝ) ^ 1)
    _ = a ^ n / ((n : ℝ) * (a + 1)) := by
        rw [pow_one, inv_mul_eq_div, div_div, mul_comm]
    _ ≤ |schuermannResidual a n| := abs_schuermannResidual_ge ha0 hn

/-- Exponential lower bound $|G_n(a)| \ge \frac{a^n}{n(a + 1)} - \ln n$ for all $a > 0$
and $n \ge 1$ (`schuermann.tex` lines 325–327). -/
theorem abs_schuermannSeq_ge {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    a ^ n / ((n : ℝ) * (a + 1)) - Real.log (n : ℝ) ≤ |schuermannSeq a n| := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [schuermannSeq_succ a 0, schuermannResidual_succ a 0]
    simp only [Nat.zero_add, Nat.cast_one, pow_one, pow_zero, one_mul, Real.log_one, sub_zero,
      digamma_one_eq_neg_gamma]
    have hint : (∫ x in (0 : ℝ)..a, (1 : ℝ) / (x + 1)) = Real.log (a + 1) := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) a,
          HasDerivAt (fun y : ℝ ↦ Real.log (y + 1)) ((1 : ℝ) / (x + 1)) x := fun x hx ↦ by
        rw [uIcc_of_le ha.le] at hx
        exact ((Real.hasDerivAt_log (by linarith [hx.1] : x + 1 ≠ 0)).comp x
          ((hasDerivAt_id x).add_const 1)).congr_deriv (by rw [mul_one, ← one_div])
      have hint_int : IntervalIntegrable (fun x : ℝ ↦ (1 : ℝ) / (x + 1)) volume 0 a := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ha.le]
        exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
          fun x hx ↦ by linarith [hx.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
      simp
    rw [hint]
    have hlog_nonneg : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
    have hγ_pos : 0 < Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    rw [abs_of_nonpos (by linarith)]
    have h1sub := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < a + 1)
    have heq : a / (a + 1) = 1 - (a + 1)⁻¹ := by field_simp [(by linarith : a + 1 ≠ 0)]; ring
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [schuermannSeq_succ a m]
    have hdig_bounds := digamma_nat_bounds (m + 1) hn
    have hdig_nonneg : 0 ≤ Real.digamma ((m + 1 : ℕ) : ℝ) := by
      rw [digamma_nat_eq_harmonic (m + 1) hn]
      have h1mem : 1 ∈ Finset.Ico 1 (m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, hn2⟩
      have h1le := Finset.single_le_sum (f := fun k : ℕ ↦ ((k : ℝ))⁻¹)
        (fun k _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k)) h1mem
      simp only [Nat.cast_one, inv_one] at h1le
      linarith [Real.eulerMascheroniConstant_lt_two_thirds]
    have habs_dig : |Real.digamma ((m + 1 : ℕ) : ℝ)| ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg hdig_nonneg]
      exact hdig_bounds.2
    have hrev : |schuermannResidual a (m + 1)| - |Real.digamma ((m + 1 : ℕ) : ℝ)| ≤
        |Real.digamma ((m + 1 : ℕ) : ℝ) + schuermannResidual a (m + 1)| := by
      simpa [add_comm] using
        abs_sub_abs_le_abs_sub (schuermannResidual a (m + 1)) (-Real.digamma ((m + 1 : ℕ) : ℝ))
    linarith [abs_schuermannResidual_ge ha hn]

/-- Exponential divergence $|G_n(a)| \to \infty$ as $n \to \infty$ for every $a > 1$
(`schuermann.tex` lines 325–327). -/
theorem tendsto_abs_schuermannSeq_atTop {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ ↦ |schuermannSeq a n|) atTop atTop := by
  have ha0 : 0 < a := by linarith
  have hmain : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ((a + 1)⁻¹ * (a ^ n / (n : ℝ) ^ 2) - 1)) atTop atTop := by
    refine Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop ?_
    exact ((Tendsto.const_mul_atTop (inv_pos.mpr (by linarith))
      (tendsto_pow_div_nat_pow_atTop ha 2)).atTop_add tendsto_const_nhds)
  refine tendsto_atTop_mono' atTop ?_ hmain
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
  have halg : (n : ℝ) * ((a + 1)⁻¹ * (a ^ n / (n : ℝ) ^ 2) - 1) =
      a ^ n / ((n : ℝ) * (a + 1)) - (n : ℝ) := by
    field_simp [hn_pos.ne', (by linarith : a + 1 ≠ 0)]
  linarith [abs_schuermannSeq_ge ha0 hn]

/-! ### Section 2: Singleton Variance Bound and Exponential Blow-Up ($p_i a_i^2 > 1$) -/

/-- Singleton lower bound on multinomial variance: for any sample statistic $F$ and count vector
$k$, $\mathbb{P}(k)(F(k) - \mathbb{E}[F])^2 \le \mathrm{Var}[F]$. -/
theorem multinomialVariance_ge_singleton {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (F : (ι → ℕ) → ℝ) (k : ι → ℕ) :
    (TauCeti.Probability.multinomialMeasure N p).real {k} *
      (F k - ∫ m, F m ∂TauCeti.Probability.multinomialMeasure N p) ^ 2 ≤
        multinomialVariance N p F := by
  let μ := TauCeti.Probability.multinomialMeasure N p
  rw [multinomialVariance_def, variance_eq_integral
    (TauCeti.Probability.integrable_multinomialMeasure F N p).1.aemeasurable]
  have hint : Integrable (fun m ↦ (F m - ∫ x, F x ∂μ) ^ 2) μ :=
    TauCeti.Probability.integrable_multinomialMeasure _ N p
  have hset := setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (s := {k})
  rwa [MeasureTheory.integral_singleton, smul_eq_mul] at hset

/-- Single-box all-in-one-cell lower bound on the variance of $\hat{H}_{\mathrm{opt}}$:
$p_i^N (g_N(a_i) + \mathbb{E}[\hat{H}_{\mathrm{opt}}])^2 \le \mathrm{Var}[\hat{H}_{\mathrm{opt}}]$
for $N \ge 1$ (`schuermann.tex` lines 327–330). -/
theorem multinomialVariance_generalizedSchuermann_ge_single_box {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (p : StdSimplex NNReal ι) (a : ι → ℝ) (i : ι) :
    (p.weights i : ℝ) ^ N *
      (schuermannResidual (a i) N +
        multinomialExpectation N p (generalizedSchuermannEstimator N a)) ^ 2 ≤
      multinomialVariance N p (generalizedSchuermannEstimator N a) := by
  classical
  let k : ι → ℕ := Pi.single i N
  have hsum : ∑ j : ι, k j = N := by simp [k]
  have hprob : (TauCeti.Probability.multinomialMeasure N p).real {k} = (p.weights i : ℝ) ^ N := by
    rw [multinomialMeasure_real_singleton_eq, ite_eq_left_iff.mpr fun hnot ↦ (hnot hsum).elim]
    have hprod : (∏ j : ι, (p.weights j : ℝ) ^ k j / ((k j).factorial : ℝ)) =
        (p.weights i : ℝ) ^ N / (N.factorial : ℝ) := by
      rw [Finset.prod_eq_single i]
      · simp [k]
      · intro j _ hji
        simp [k, hji]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
    rw [hprod]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]
  have heval : generalizedSchuermannEstimator N a k = -schuermannResidual (a i) N := by
    rw [generalizedSchuermannEstimator_def]
    have hsum_est : (∑ j : ι, (k j : ℝ) * schuermannSeq (a j) (k j)) =
        (N : ℝ) * schuermannSeq (a i) N := by
      rw [Finset.sum_eq_single i]
      · simp [k]
      · intro j _ hji
        simp [k, hji]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [hsum_est, schuermannSeq_succ]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]
    ring
  have hbound := multinomialVariance_ge_singleton N p (generalizedSchuermannEstimator N a) k
  rw [hprob, heval, ← multinomialExpectation_def] at hbound
  have hsq : (-schuermannResidual (a i) N -
      multinomialExpectation N p (generalizedSchuermannEstimator N a)) ^ 2 =
      (schuermannResidual (a i) N +
        multinomialExpectation N p (generalizedSchuermannEstimator N a)) ^ 2 := by ring
  rwa [hsq] at hbound

/-- Exponential variance blow-up: if $p_i > 0$, $a_i > 1$, $p_i a_i^2 > 1$, and the sequence of
expectations $\mathbb{E}_{N,p}[\hat{H}_{\mathrm{opt}}]$ is bounded in $N$, then
$\mathrm{Var}_{N,p}[\hat{H}_{\mathrm{opt}}] \to \infty$ as $N \to \infty$
(`schuermann.tex` lines 309–310, 327–330, 374–378). -/
theorem tendsto_multinomialVariance_generalizedSchuermann_atTop {ι : Type*} [Fintype ι]
    (p : StdSimplex NNReal ι) (a : ι → ℝ) (i : ι)
    (hpi : 0 < (p.weights i : ℝ)) (hai : 1 < a i)
    (hblow : 1 < (p.weights i : ℝ) * (a i) ^ 2)
    (hE : ∃ C : ℝ, ∀ N : ℕ,
      |multinomialExpectation N p (generalizedSchuermannEstimator N a)| ≤ C) :
    Tendsto (fun N : ℕ ↦ multinomialVariance N p (generalizedSchuermannEstimator N a))
      atTop atTop := by
  classical
  rcases hE with ⟨C, hC⟩
  have ha0 : 0 < a i := by linarith
  have hratio : Tendsto (fun N : ℕ ↦ (a i) ^ N / (N : ℝ) ^ 1) atTop atTop :=
    tendsto_pow_div_nat_pow_atTop hai 1
  have hev_large : ∀ᶠ N : ℕ in atTop,
      2 * (|C| + 1) * (a i + 1) ≤ (a i) ^ N / (N : ℝ) ^ 1 :=
    hratio.eventually (eventually_ge_atTop _)
  set c₀ : ℝ := (4 * (a i + 1) ^ 2)⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (by positivity)
  have hgrow : Tendsto (fun N : ℕ ↦
      c₀ * (((p.weights i : ℝ) * (a i) ^ 2) ^ N / (N : ℝ) ^ 2)) atTop atTop :=
    Tendsto.const_mul_atTop hc₀ (tendsto_pow_div_nat_pow_atTop hblow 2)
  refine tendsto_atTop_mono' atTop ?_ hgrow
  filter_upwards [eventually_ge_atTop 1, hev_large] with N hN hbig
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hres_ge : 2 * (|C| + 1) ≤ (a i) ^ N / ((N : ℝ) * (a i + 1)) := by
    rw [pow_one] at hbig
    rw [le_div_iff₀ (mul_pos hN_pos (by linarith))]
    linarith [show 2 * (|C| + 1) * ((N : ℝ) * (a i + 1)) =
      2 * (|C| + 1) * (a i + 1) * (N : ℝ) by ring,
      (le_div_iff₀ hN_pos).mp hbig]
  have habs_res : (a i) ^ N / ((N : ℝ) * (a i + 1)) ≤ |schuermannResidual (a i) N| :=
    abs_schuermannResidual_ge ha0 hN
  have hEN_abs : |multinomialExpectation N p (generalizedSchuermannEstimator N a)| ≤ |C| :=
    (hC N).trans (le_abs_self C)
  have hdiff_ge : (1 / 2 : ℝ) * ((a i) ^ N / ((N : ℝ) * (a i + 1))) ≤
      |schuermannResidual (a i) N +
        multinomialExpectation N p (generalizedSchuermannEstimator N a)| := by
    have htri : |schuermannResidual (a i) N| -
        |multinomialExpectation N p (generalizedSchuermannEstimator N a)| ≤
        |schuermannResidual (a i) N +
          multinomialExpectation N p (generalizedSchuermannEstimator N a)| := by
      simpa using abs_sub_abs_le_abs_sub (schuermannResidual (a i) N)
        (-multinomialExpectation N p (generalizedSchuermannEstimator N a))
    linarith
  have hsq_ge : ((1 / 2 : ℝ) * ((a i) ^ N / ((N : ℝ) * (a i + 1)))) ^ 2 ≤
      (schuermannResidual (a i) N +
        multinomialExpectation N p (generalizedSchuermannEstimator N a)) ^ 2 := by
    have h0 : 0 ≤ (1 / 2 : ℝ) * ((a i) ^ N / ((N : ℝ) * (a i + 1))) := by positivity
    have habs_eq : |(1 / 2 : ℝ) * ((a i) ^ N / ((N : ℝ) * (a i + 1)))| =
        (1 / 2 : ℝ) * ((a i) ^ N / ((N : ℝ) * (a i + 1))) := abs_of_nonneg h0
    simpa [sq_abs, habs_eq] using sq_le_sq.mpr (by linarith)
  have halg : c₀ * (((p.weights i : ℝ) * (a i) ^ 2) ^ N / (N : ℝ) ^ 2) =
      (p.weights i : ℝ) ^ N * ((1 / 2 : ℝ) * ((a i) ^ N / ((N : ℝ) * (a i + 1)))) ^ 2 := by
    simp only [c₀, mul_pow, ← pow_mul, mul_comm 2 N]
    field_simp [hN_pos.ne', (by linarith : a i + 1 ≠ 0)]
    rw [mul_comm N 2, pow_mul]; ring
  calc c₀ * (((p.weights i : ℝ) * (a i) ^ 2) ^ N / (N : ℝ) ^ 2)
    _ = (p.weights i : ℝ) ^ N * ((1 / 2 : ℝ) * ((a i) ^ N / ((N : ℝ) * (a i + 1)))) ^ 2 := halg
    _ ≤ (p.weights i : ℝ) ^ N * (schuermannResidual (a i) N +
          multinomialExpectation N p (generalizedSchuermannEstimator N a)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge (pow_nonneg hpi.le N)
    _ ≤ multinomialVariance N p (generalizedSchuermannEstimator N a) :=
        multinomialVariance_generalizedSchuermann_ge_single_box hN p a i

private lemma intervalIntegral_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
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

private lemma boxExpectation_mul_schuermannResidual {N : ℕ} (hN : 1 ≤ N)
    {p a : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ha : 0 ≤ a) :
    boxExpectation N p (fun n ↦ (n : ℝ) * schuermannResidual a n) =
      -(p * (N : ℝ)) * ∫ u in (1 - (1 + a) * p)..(1 - p), u ^ (N - 1) / (1 - u) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [Nat.succ_sub_one, boxExpectation_def]
  have hterm : ∀ n ∈ Finset.Icc 1 (M + 1),
      ((n : ℝ) * schuermannResidual a n) * ((M + 1).choose n : ℝ) * p ^ n *
        (1 - p) ^ (M + 1 - n) =
      ∫ x in (0 : ℝ)..a,
        ((n : ℝ) * (-1 : ℝ) ^ n * ((M + 1).choose n : ℝ) * p ^ n * (1 - p) ^ (M + 1 - n)) *
          (x ^ (n - 1) / (x + 1)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [schuermannResidual_succ, intervalIntegral.integral_const_mul (𝕜 := ℝ)]
    simp only [Nat.succ_sub_one, pow_succ']; ring
  rw [Finset.sum_congr rfl hterm, intervalIntegral_sum]
  · have hint_congr : ∀ x ∈ uIcc (0 : ℝ) a,
        (∑ n ∈ Finset.Icc 1 (M + 1),
          ((n : ℝ) * (-1 : ℝ) ^ n * ((M + 1).choose n : ℝ) * p ^ n * (1 - p) ^ (M + 1 - n)) *
            (x ^ (n - 1) / (x + 1))) =
        (-p * ((M + 1 : ℕ) : ℝ)) * ((1 - p - p * x) ^ M / (x + 1)) := fun x _ ↦ by
      have hre : (∑ n ∈ Finset.Icc 1 (M + 1),
          ((n : ℝ) * (-1 : ℝ) ^ n * ((M + 1).choose n : ℝ) * p ^ n * (1 - p) ^ (M + 1 - n)) *
            (x ^ (n - 1) / (x + 1))) =
          (-p * ((M + 1 : ℕ) : ℝ)) * (1 / (x + 1)) *
            ∑ m ∈ Finset.range (M + 1),
              (-p * x) ^ m * (1 - p) ^ (M - m) * (M.choose m : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_bij (s := Finset.Icc 1 (M + 1)) (t := Finset.range (M + 1))
          (g := fun m ↦ (-p * ((M + 1 : ℕ) : ℝ)) * (1 / (x + 1)) *
            ((-p * x) ^ m * (1 - p) ^ (M - m) * (M.choose m : ℝ)))
          (fun n _ ↦ n - 1)
          (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega))
          (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by
            rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
          (fun n hn ↦ ?_)]
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_sub_add_right]
        have habs : ((M + 1 : ℕ) : ℝ) * (M.choose m : ℝ) =
            ((M + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq M m
        rw [pow_succ, pow_succ, show (-p * x) ^ m = (-1 : ℝ) ^ m * p ^ m * x ^ m by
          rw [show -p * x = (-1 : ℝ) * p * x by ring, mul_pow, mul_pow]]
        calc (((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ m * (-1 : ℝ)) *
              ((M + 1).choose (m + 1) : ℝ) * (p ^ m * p) * (1 - p) ^ (M - m)) *
              (x ^ m / (x + 1))
          _ = (-p * (((M + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ))) * (1 / (x + 1)) *
                ((-1 : ℝ) ^ m * p ^ m * x ^ m * (1 - p) ^ (M - m)) := by ring
          _ = (-p * ((M + 1 : ℕ) : ℝ)) * (1 / (x + 1)) *
                ((-1 : ℝ) ^ m * p ^ m * x ^ m * (1 - p) ^ (M - m) * (M.choose m : ℝ)) := by
              rw [← habs]; ring
      rw [hre, ← add_pow (-p * x) (1 - p) M]
      rw [show -p * x + (1 - p) = 1 - p - p * x by ring]
      ring
    rw [intervalIntegral.integral_congr hint_congr, intervalIntegral.integral_const_mul (𝕜 := ℝ)]
    have hcomp := intervalIntegral.mul_integral_comp_sub_mul
      (f := fun u : ℝ ↦ u ^ M / (1 - u)) (a := (0 : ℝ)) (b := a) (c := p) (d := 1 - p)
    rw [mul_zero, sub_zero, show 1 - p - p * a = 1 - (1 + a) * p by ring] at hcomp
    have hsub : (∫ x in (0 : ℝ)..a, (1 - p - p * x) ^ M / (x + 1)) =
        ∫ u in (1 - (1 + a) * p)..(1 - p), u ^ M / (1 - u) := by
      rw [← hcomp, ← intervalIntegral.integral_const_mul (𝕜 := ℝ)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show 1 - (1 - p - p * x) = p * (x + 1) by ring]
      field_simp [hp₀.ne']
    rw [hsub]; ring
  · intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ha]
    exact continuousOn_const.mul ((continuousOn_pow m).div
      (continuousOn_id.add continuousOn_const) fun x hx ↦ by linarith [hx.1])

/-- Zero-bias expectation theorem at the bias-optimal parameter $a_i^* = (1 - p_i) / p_i$:
$\mathbb{E}_{N,p}[\hat{H}_{\mathrm{opt}}(a^*)] = H(p)$ for all $N \ge 1$ when $p_i > 0$ for all $i$
(Eqs. (27)–(28)). -/
theorem multinomialExpectation_generalizedSchuermann_optimal {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (p : StdSimplex NNReal ι)
    (hp : ∀ j : ι, 0 < (p.weights j : ℝ)) :
    multinomialExpectation N p
        (generalizedSchuermannEstimator N (optimalSchuermannParam p)) =
      shannonEntropyBoxes p := by
  have hsum_p : ∑ j : ι, (p.weights j : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_ne_zero.mpr (by omega))
  have hbox : ∀ j : ι,
      boxExpectation N (p.weights j : ℝ)
        (fun m ↦ (m : ℝ) * schuermannSeq (optimalSchuermannParam p j) m) =
      ((p.weights j : ℝ) * (N : ℝ)) * Real.log ((p.weights j : ℝ) * (N : ℝ)) +
        ((p.weights j : ℝ) * (N : ℝ)) * (Real.digamma (N : ℝ) - Real.log (N : ℝ)) := fun j ↦ by
    have hpj₀ : 0 < (p.weights j : ℝ) := hp j
    have hle1 : (p.weights j : ℝ) ≤ 1 := by
      have h := (p.multinomialCellProbability j).2.2
      rwa [StdSimplex.coe_multinomialCellProbability] at h
    rcases eq_or_lt_of_le hle1 with heq1 | hpj₁
    · have hbox1 : ∀ f : ℕ → ℝ, boxExpectation N 1 f = f N := fun f ↦ by
        rw [boxExpectation_def, Finset.sum_eq_single N]
        · simp
        · intro n hn _; simp [zero_pow (by have := (Finset.mem_Icc.mp hn).2; omega : N - n ≠ 0)]
        · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩))
      rw [heq1, hbox1, optimalSchuermannParam_def, heq1, sub_self, zero_div]
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [schuermannSeq_succ, schuermannResidual_succ, intervalIntegral.integral_same, mul_zero,
        add_zero]
      push_cast; ring
    · have haj : 0 ≤ optimalSchuermannParam p j := by
        rw [optimalSchuermannParam_def]
        exact div_nonneg (sub_nonneg.mpr hpj₁.le) hpj₀.le
      have hsplit : boxExpectation N (p.weights j : ℝ)
          (fun m ↦ (m : ℝ) * schuermannSeq (optimalSchuermannParam p j) m) =
          boxExpectation N (p.weights j : ℝ) (fun m ↦ (m : ℝ) * Real.digamma (m : ℝ)) +
            boxExpectation N (p.weights j : ℝ)
              (fun m ↦ (m : ℝ) * schuermannResidual (optimalSchuermannParam p j) m) := by
        simp only [boxExpectation_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [schuermannSeq_succ]; ring
      rw [hsplit, boxExpectation_mul_digamma hN hpj₀.le hpj₁.le,
        boxExpectation_mul_schuermannResidual hN hpj₀ hpj₁ haj, optimalSchuermannParam_def]
      have hlim0 :
          1 - (1 + (1 - (p.weights j : ℝ)) / (p.weights j : ℝ)) * (p.weights j : ℝ) = 0 := by
        field_simp [hpj₀.ne']; ring
      rw [hlim0]; ring
  have hest : generalizedSchuermannEstimator (ι := ι) N (optimalSchuermannParam p) =
      fun n ↦ (Real.digamma (N : ℝ) - Real.log (N : ℝ)) +
        generalizedBoxEstimator N (fun j m ↦ schuermannSeq (optimalSchuermannParam p j) m) n := by
    ext n; rw [generalizedSchuermannEstimator_def, generalizedBoxEstimator_def]; ring
  rw [hest, multinomialExpectation_def,
    integral_add (integrable_const _) (TauCeti.Probability.integrable_multinomialMeasure _ N p),
    integral_const, probReal_univ, one_smul, ← multinomialExpectation_def,
    multinomialExpectation_generalizedBoxEstimator]
  simp_rw [hbox, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_p, one_mul]
  rw [shannonEntropyBoxes_eq_log_sub p (by omega : 0 < N)]
  field_simp [hN_ne]; ring

/-- Exponential variance blow-up at the bias-optimal parameter $a_i^* = (1 - p_i) / p_i$ when
$p_i (a_i^*)^2 > 1$ (`schuermann.tex` lines 309–310, 374–378). -/
theorem tendsto_multinomialVariance_optimalSchuermann_atTop {ι : Type*} [Fintype ι]
    (p : StdSimplex NNReal ι) (i : ι)
    (hp : ∀ j : ι, 0 < (p.weights j : ℝ))
    (hblow : 1 < (p.weights i : ℝ) * (optimalSchuermannParam p i) ^ 2) :
    Tendsto
      (fun N : ℕ ↦
        multinomialVariance N p (generalizedSchuermannEstimator N (optimalSchuermannParam p)))
      atTop atTop := by
  have hpi : 0 < (p.weights i : ℝ) := hp i
  have hpi_le : (p.weights i : ℝ) ≤ 1 := by
    have h := (p.multinomialCellProbability i).2.2
    rwa [StdSimplex.coe_multinomialCellProbability] at h
  have hai : 1 < optimalSchuermannParam p i := by
    by_contra hle
    push Not at hle
    have hai0 : 0 ≤ optimalSchuermannParam p i := by
      rw [optimalSchuermannParam_def]
      exact div_nonneg (sub_nonneg.mpr hpi_le) hpi.le
    have hsq : (optimalSchuermannParam p i) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  refine tendsto_multinomialVariance_generalizedSchuermann_atTop p (optimalSchuermannParam p) i
    hpi hai hblow ⟨|shannonEntropyBoxes p| +
      |multinomialExpectation 0 p
        (generalizedSchuermannEstimator 0 (optimalSchuermannParam p))|, fun N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · linarith [abs_nonneg (shannonEntropyBoxes p)]
  · rw [multinomialExpectation_generalizedSchuermann_optimal hN p hp]
    linarith [abs_nonneg (multinomialExpectation 0 p
      (generalizedSchuermannEstimator 0 (optimalSchuermannParam p)))]

/-! ### Section 3: Binary and Ternary Analytical Benchmarks (Figs. 1–2) -/

/-- Shannon entropy measured in bits: $H_{\mathrm{bits}}(p) = H(p) / \ln 2$. -/
def shannonEntropyBits {ι : Type*} [Fintype ι] (p : StdSimplex NNReal ι) : ℝ :=
  shannonEntropyBoxes p / Real.log 2

/-- Defining formula for `shannonEntropyBits`. -/
theorem shannonEntropyBits_def {ι : Type*} [Fintype ι] (p : StdSimplex NNReal ι) :
    shannonEntropyBits p = shannonEntropyBoxes p / Real.log 2 := (rfl)

/-- Uniform binary probability simplex $(1/2, 1/2)$ (`schuermann.tex` line 298). -/
def uniformBinarySimplex : StdSimplex NNReal (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

@[simp]
theorem uniformBinarySimplex_weights (i : Fin 2) :
    (uniformBinarySimplex.weights i : ℝ) = 1 / 2 := by
  fin_cases i <;> simp [uniformBinarySimplex]

/-- Asymmetric binary probability simplex $(3/4, 1/4)$ (Fig. 1, line 337). -/
def asymmetricBinarySimplex : StdSimplex NNReal (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![3 / 4, 1 / 4]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

@[simp]
theorem asymmetricBinarySimplex_weights_zero :
    (asymmetricBinarySimplex.weights 0 : ℝ) = 3 / 4 := by
  simp [asymmetricBinarySimplex]

@[simp]
theorem asymmetricBinarySimplex_weights_one :
    (asymmetricBinarySimplex.weights 1 : ℝ) = 1 / 4 := by
  simp [asymmetricBinarySimplex]

/-- Asymmetric ternary probability simplex $(5/8, 1/4, 1/8)$ (Fig. 2, line 355). -/
def asymmetricTernarySimplex : StdSimplex NNReal (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![5 / 8, 1 / 4, 1 / 8]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

@[simp]
theorem asymmetricTernarySimplex_weights_zero :
    (asymmetricTernarySimplex.weights 0 : ℝ) = 5 / 8 := by
  simp [asymmetricTernarySimplex]

@[simp]
theorem asymmetricTernarySimplex_weights_one :
    (asymmetricTernarySimplex.weights 1 : ℝ) = 1 / 4 := by
  simp [asymmetricTernarySimplex]

@[simp]
theorem asymmetricTernarySimplex_weights_two :
    (asymmetricTernarySimplex.weights 2 : ℝ) = 1 / 8 := by
  simp [asymmetricTernarySimplex]

/-- Exact Shannon entropy of the uniform binary distribution is $1$ bit. -/
theorem shannonEntropyBits_uniform_binary :
    shannonEntropyBits uniformBinarySimplex = 1 := by
  rw [shannonEntropyBits_def, shannonEntropyBoxes_def, Fin.sum_univ_two]
  simp only [uniformBinarySimplex_weights, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]; ring

/-- Bias-optimal parameters for the uniform binary distribution are $a_0^* = a_1^* = 1$
(`schuermann.tex` line 294). -/
theorem optimalSchuermannParam_uniform_binary (i : Fin 2) :
    optimalSchuermannParam uniformBinarySimplex i = 1 := by
  rw [optimalSchuermannParam_def, uniformBinarySimplex_weights]; norm_num

/-- Exact expected value of the naive entropy estimator (in bits) for $N = 3$ trials from the
uniform binary distribution: $\mathbb{E}[\hat{H}_{\mathrm{naive}}] / \ln 2 =
\frac{3 \ln 3 - 2 \ln 2}{4 \ln 2} \approx 0.68872$ (`schuermann.tex` lines 297–300). -/
theorem naiveEntropy_uniform_binary_three :
    multinomialExpectation 3 uniformBinarySimplex (naiveEntropyEstimator 3) / Real.log 2 =
      (3 * Real.log 3 - 2 * Real.log 2) / (4 * Real.log 2) := by
  have hnaive : naiveEntropyEstimator (ι := Fin 2) 3 =
      generalizedBoxEstimator 3 (fun _ m ↦ Real.log (m : ℝ)) := by
    ext n; rw [naiveEntropyEstimator_def, generalizedBoxEstimator_def]
  rw [hnaive, multinomialExpectation_generalizedBoxEstimator, Fin.sum_univ_two]
  simp only [uniformBinarySimplex_weights, boxExpectation_def]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, or_self,
    not_false_eq_true, Finset.sum_insert]
  norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]; ring

/-- Tight rational bounds $11 / 16 < \mathbb{E}[\hat{H}_{\mathrm{naive}}] / \ln 2 < 6888 / 10000$
for the $N = 3$ uniform bit benchmark (`schuermann.tex` line 300). -/
theorem naiveEntropy_uniform_binary_three_bounds :
    (11 / 16 : ℝ) <
        multinomialExpectation 3 uniformBinarySimplex (naiveEntropyEstimator 3) / Real.log 2 ∧
      multinomialExpectation 3 uniformBinarySimplex (naiveEntropyEstimator 3) / Real.log 2 <
        (6888 / 10000 : ℝ) := by
  rw [naiveEntropy_uniform_binary_three]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow_pow : Real.log ((2 : ℝ) ^ 19) < Real.log ((3 : ℝ) ^ 12) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have hhigh_pow : Real.log (((3 : ℝ) ^ 147) ^ 2) < Real.log (((2 : ℝ) ^ 233) ^ 2) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlow_pow
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hhigh_pow
  push_cast at hlow_pow hhigh_pow
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- Bias-optimal parameters for the asymmetric binary distribution $(3/4, 1/4)$ are
$a_0^* = 1/3$ and $a_1^* = 3$ (Fig. 1, lines 340, 372, 374). -/
theorem optimalSchuermannParam_asymmetric_binary :
    optimalSchuermannParam asymmetricBinarySimplex 0 = 1 / 3 ∧
      optimalSchuermannParam asymmetricBinarySimplex 1 = 3 := by
  simp only [optimalSchuermannParam_def, asymmetricBinarySimplex_weights_zero,
    asymmetricBinarySimplex_weights_one]
  constructor <;> norm_num

/-- Exact Shannon entropy of $(3/4, 1/4)$ satisfies $0.8112 < H_{\mathrm{bits}} < 0.8113$,
matching $0.811278\ldots$ bits (Fig. 1, line 343). -/
theorem shannonEntropyBits_asymmetric_binary_bounds :
    (8112 / 10000 : ℝ) < shannonEntropyBits asymmetricBinarySimplex ∧
      shannonEntropyBits asymmetricBinarySimplex < (8113 / 10000 : ℝ) := by
  have hval : shannonEntropyBits asymmetricBinarySimplex =
      (8 * Real.log 2 - 3 * Real.log 3) / (4 * Real.log 2) := by
    rw [shannonEntropyBits_def, shannonEntropyBoxes_def, Fin.sum_univ_two]
    simp only [asymmetricBinarySimplex_weights_zero, asymmetricBinarySimplex_weights_one]
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [hlog34, hlog14]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]; ring
  rw [hval]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow_pow : Real.log (((3 : ℝ) ^ 153) ^ 2) <
      Real.log ((2 : ℝ) ^ 242 * (2 : ℝ) ^ 243) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have hhigh_pow : Real.log ((2 : ℝ) ^ 189 * (2 : ℝ) ^ 190 * (2 : ℝ) ^ 190) <
      Real.log ((3 : ℝ) ^ 179 * (3 : ℝ) ^ 180) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlow_pow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hhigh_pow
  push_cast at hlow_pow hhigh_pow
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- Variance blow-up condition $p_1 (a_1^*)^2 = (1/4) \cdot 3^2 = 9/4 > 1$ for the asymmetric
binary distribution $(3/4, 1/4)$ (`schuermann.tex` lines 374–376). -/
theorem asymmetric_binary_variance_blowup_cond :
    1 < (asymmetricBinarySimplex.weights 1 : ℝ) *
      (optimalSchuermannParam asymmetricBinarySimplex 1) ^ 2 := by
  rw [asymmetricBinarySimplex_weights_one, optimalSchuermannParam_asymmetric_binary.2]
  norm_num

/-- Bias-optimal parameters for the asymmetric ternary distribution $(5/8, 1/4, 1/8)$ are
$a_0^* = 3/5$, $a_1^* = 3$, and $a_2^* = 7$ (Fig. 2, lines 358–360). -/
theorem optimalSchuermannParam_asymmetric_ternary :
    optimalSchuermannParam asymmetricTernarySimplex 0 = 3 / 5 ∧
      optimalSchuermannParam asymmetricTernarySimplex 1 = 3 ∧
      optimalSchuermannParam asymmetricTernarySimplex 2 = 7 := by
  simp only [optimalSchuermannParam_def, asymmetricTernarySimplex_weights_zero,
    asymmetricTernarySimplex_weights_one, asymmetricTernarySimplex_weights_two]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Correction to the Figure 2 caption (line 360 of `schuermann.tex`): for $p_1 = 1/4$,
$a_1^* = (1 - 1/4)/(1/4) = 3 \ne 5/2$, while the paper's parameter line $a_2 = 1 + 4(a_1 - 1)$
passes through $(5/2, 7)$. -/
theorem not_optimalSchuermannParam_asymmetric_ternary_one_eq_five_halves :
    optimalSchuermannParam asymmetricTernarySimplex 1 ≠ 5 / 2 ∧
      (1 + 4 * ((5 / 2 : ℝ) - 1) = optimalSchuermannParam asymmetricTernarySimplex 2) := by
  rw [optimalSchuermannParam_asymmetric_ternary.2.1, optimalSchuermannParam_asymmetric_ternary.2.2]
  constructor <;> norm_num

/-- Exact Shannon entropy of $(5/8, 1/4, 1/8)$ satisfies $1.2987 < H_{\mathrm{bits}} < 1.2988$,
matching $1.29879\ldots$ bits (Fig. 2, line 362). -/
theorem shannonEntropyBits_asymmetric_ternary_bounds :
    (12987 / 10000 : ℝ) < shannonEntropyBits asymmetricTernarySimplex ∧
      shannonEntropyBits asymmetricTernarySimplex < (12988 / 10000 : ℝ) := by
  have hval : shannonEntropyBits asymmetricTernarySimplex =
      (22 * Real.log 2 - 5 * Real.log 5) / (8 * Real.log 2) := by
    rw [shannonEntropyBits_def, shannonEntropyBoxes_def, Fin.sum_univ_three]
    simp only [asymmetricTernarySimplex_weights_zero, asymmetricTernarySimplex_weights_one,
      asymmetricTernarySimplex_weights_two]
    have hlog58 : Real.log (5 / 8 : ℝ) = Real.log 5 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hlog18 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [hlog58, hlog14, hlog18]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]; ring
  rw [hval]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow_pow : Real.log ((5 : ℝ) ^ 205) < Real.log (((2 : ℝ) ^ 238) ^ 2) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have hhigh_pow : Real.log (((2 : ℝ) ^ 229) ^ 8) <
      Real.log ((5 : ℝ) ^ 200 * (5 : ℝ) ^ 200 * (5 : ℝ) ^ 200 * (5 : ℝ) ^ 189) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at hlow_pow
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hhigh_pow
  push_cast at hlow_pow hhigh_pow
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-! ### Section 4: Mutual Information Identities for Binary $Y$ (Fig. 3) -/

/-- Mutual information decomposition $I(X : Y) = H(Y) - H(Y \mid X)$ in natural units
(`schuermann.tex` line 430). -/
theorem mutualInfoRV_eq_shannonEntropy_sub_condEntropy
    {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (mutualInfoRV X Y P).toReal = shannonEntropyRVReal Y P - condEntropyRVReal Y X P := by
  rw [mutualInfoRV_comm hX hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hX]

/-- Shannon entropy of a uniformly distributed binary random variable $Y : \Omega \to \mathrm{Bool}$
equals $\ln 2$ (`schuermann.tex` lines 394–395, 430). -/
theorem shannonEntropyRVReal_uniform_bool
    {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Bool} {P : Measure Ω}
    (hY : AEMeasurable Y P)
    (hY_true : P.real (Y ⁻¹' {true}) = 1 / 2)
    (hY_false : P.real (Y ⁻¹' {false}) = 1 / 2) :
    shannonEntropyRVReal Y P = Real.log 2 := by
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool]
  have htrue : (P.map Y).real {true} = 1 / 2 := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton true)]
    exact hY_true
  have hfalse : (P.map Y).real {false} = 1 / 2 := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton false)]
    exact hY_false
  simp only [htrue, hfalse, Real.negMulLog_def, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- Mutual information in bits between any discrete random variable $X$ and a uniform binary
variable $Y$ lies in $[0, 1]$ (`schuermann.tex` lines 430, 453). -/
theorem mutualInfoRV_uniform_bool_bounds
    {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Ω → α} {Y : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hY_true : P.real (Y ⁻¹' {true}) = 1 / 2)
    (hY_false : P.real (Y ⁻¹' {false}) = 1 / 2) :
    0 ≤ (mutualInfoRV X Y P).toReal / Real.log 2 ∧
      (mutualInfoRV X Y P).toReal / Real.log 2 ≤ 1 := by
  have := Fintype.ofFinite α
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨div_nonneg ENNReal.toReal_nonneg hlog2.le, ?_⟩
  rw [mutualInfoRV_eq_shannonEntropy_sub_condEntropy hX hY,
    shannonEntropyRVReal_uniform_bool hY hY_true hY_false, div_le_one hlog2]
  linarith [condEntropyRVReal_nonneg Y X P]

/-- Vanishing mutual information characterization for a uniform binary variable $Y$:
$I(X : Y) = 0 \iff H(Y \mid X) = \ln 2$ (`schuermann.tex` line 453). -/
theorem mutualInfoRV_uniform_bool_eq_zero_iff
    {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Ω → α} {Y : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hY_true : P.real (Y ⁻¹' {true}) = 1 / 2)
    (hY_false : P.real (Y ⁻¹' {false}) = 1 / 2) :
    (mutualInfoRV X Y P).toReal = 0 ↔ condEntropyRVReal Y X P = Real.log 2 := by
  rw [mutualInfoRV_eq_shannonEntropy_sub_condEntropy hX hY,
    shannonEntropyRVReal_uniform_bool hY hY_true hY_false, sub_eq_zero, eq_comm]

/-- Vanishing mutual information in bits: $I(X : Y) = 0 \iff H(Y \mid X) / \ln 2 = 1$
(`schuermann.tex` line 453). -/
theorem mutualInfoRV_uniform_bool_eq_zero_iff_bits
    {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Ω → α} {Y : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hY_true : P.real (Y ⁻¹' {true}) = 1 / 2)
    (hY_false : P.real (Y ⁻¹' {false}) = 1 / 2) :
    (mutualInfoRV X Y P).toReal = 0 ↔ condEntropyRVReal Y X P / Real.log 2 = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mutualInfoRV_uniform_bool_eq_zero_iff hX hY hY_true hY_false, div_eq_one_iff_eq hlog2]

end Papers.arxiv_2111_11175
