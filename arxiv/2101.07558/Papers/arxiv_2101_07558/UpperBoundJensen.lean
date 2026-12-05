module

public import Papers.arxiv_2101_07558.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeldBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sums of Consecutive Prime Squares: Jensen–Rosser Bound and Cutoff

This module proves the two foundational ingredients for the $x \ge 5000$ upper bound on
`consecPrimeSqCount` ($\mathrm{scp}(x)$) in Tongsomporn, Wananiyakul, and Steuding
(`arXiv:2101.07558v1`):

1. Convexity of $t \mapsto (t \log t)^2$ on $[1, \infty)$ combined with the zero-indexed Rosser
   lower bound `Nat.mul_log_le_nth_prime` (proved under standard Lean axioms) to establish the
   sharp fixed-length upper bound `consecPrimeSqLenCount_lt_jensen_rosser` for $\mathrm{scp}_m(x)$.
2. An elementary sieve lower bound on the first $28$ primes combined with the convexity estimate to
   establish the vanishing threshold `consecPrimeSqLenCount_eq_zero_of_four_mul_lt`, showing
   $\mathrm{scp}_m(x) = 0$ whenever $m > 4 x^{1/3} (\log x)^{-2/3}$ and $x \ge 5000$.

It also provides shared numerical logarithm, exponential, and scale lemmas in
`Papers.arxiv_2101_07558.UpperBoundAux` consumed by `Papers.arxiv_2101_07558.UpperBound`.

## Main declarations

- `consecPrimeSqLenCount_lt_jensen_rosser`: fixed-length upper bound
  $\mathrm{scp}_m(x) < \frac{\sqrt{x/m}}{\log\sqrt{x/m} - \log\log\sqrt{x/m}} - \frac{m - 1}{2}$
  whenever $1 \le m$, $1 \le \mathrm{scp}_m(x)$, and $e < \sqrt{x/m}$.
- `consecPrimeSqLenCount_eq_zero_of_four_mul_lt`: vanishing of $\mathrm{scp}_m(x)$ for all
  $x \ge 5000$ and $m > 4 x^{1/3} (\log x)^{-2/3}$.

## Source correspondence

- `main.tex` (`arXiv:2101.07558v1`), Section 2 fixed-length counting
  bound (`up1`) and length-cutoff vanishing (`Mx`): `consecPrimeSqLenCount_lt_jensen_rosser` and
  `consecPrimeSqLenCount_eq_zero_of_four_mul_lt`.

## Formalization Notes

- In `arXiv:2101.07558v1` (Section 2), display `up1` reverses its final inequality for $m \ge 2$
  and $x > m$, and substituting `Mx` into $\frac{1}{12} M^3 (\log M)^2$ falls below $x$ at
  $x = 5000$ and for all sufficiently large $x$. The repaired fixed-length bound
  `consecPrimeSqLenCount_lt_jensen_rosser` and tighter vanishing threshold
  `consecPrimeSqLenCount_eq_zero_of_four_mul_lt` replace those intermediate steps in
  `Papers.arxiv_2101_07558.UpperBound`.
-/

public section

namespace Papers.arxiv_2101_07558

namespace UpperBoundAux

/-! ### 1. Numerical Logarithm, Exponential, and Scale Helpers -/

private lemma log_two_gt : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
private lemma log_two_lt : Real.log 2 ≤ 693148 / 1000000 := by linarith [Real.log_two_lt_d9]

/-- Explicit lower bound `1.09860 ≤ Real.log 3`. -/
lemma log_three_gt : (109860 / 100000 : ℝ) ≤ Real.log 3 := by
  have hlo := Real.sum_range_le_log_div (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo; norm_num at hlo
  rw [show (3 : ℝ) = 2 * ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_gt]

/-- Explicit upper bound `Real.log 3 ≤ 1.09864`. -/
lemma log_three_lt : Real.log 3 ≤ 109864 / 100000 := by
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hhi; norm_num at hhi
  rw [show (3 : ℝ) = 2 * ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt]

/-- Explicit lower bound `(13591 / 5000) ^ k ≤ Real.exp k` for natural numbers `k`. -/
lemma exp_nat_gt_pow (k : ℕ) : (13591 / 5000 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k

/-- Explicit upper bound `Real.exp k ≤ (27183 / 10000) ^ k` for natural numbers `k`. -/
lemma exp_nat_le_pow (k : ℕ) : Real.exp k ≤ (27183 / 10000 : ℝ) ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k

private lemma log_lt_div_of_pow_lt {a : ℝ} {b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ b < (13591 / 5000 : ℝ) ^ k) : Real.log a < (k : ℝ) / b := by
  have hexp : Real.exp (b * Real.log a) < Real.exp k := by
    rw [Real.exp_nat_mul, Real.exp_log ha]; exact h.trans_le (exp_nat_gt_pow k)
  exact (lt_div_iff₀' (by exact_mod_cast hb)).mpr (Real.exp_lt_exp.mp hexp)

private lemma div_lt_log_of_pow_gt {a : ℝ} {b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (27183 / 10000 : ℝ) ^ k < a ^ b) : (k : ℝ) / b < Real.log a := by
  have hexp : Real.exp k < Real.exp (b * Real.log a) := by
    rw [Real.exp_nat_mul, Real.exp_log ha]; exact (exp_nat_le_pow k).trans_lt h
  exact (div_lt_iff₀' (by exact_mod_cast hb)).mpr (Real.exp_lt_exp.mp hexp)

/-- Explicit lower bound `17 / 2 < Real.log 5000`. -/
lemma log_5000_gt : (17 / 2 : ℝ) < Real.log 5000 := by
  simpa using div_lt_log_of_pow_gt (a := 5000) (b := 2) (k := 17) (by norm_num) (by decide)
    (by norm_num)

private lemma log_5000_lt : Real.log 5000 < 43 / 5 := by
  simpa using log_lt_div_of_pow_lt (a := 5000) (b := 5) (k := 43) (by norm_num) (by decide)
    (by norm_num)

/-- Explicit upper bound `Real.log 11 < 12 / 5`. -/
lemma log_11_lt : Real.log 11 < 12 / 5 := by
  simpa using log_lt_div_of_pow_lt (a := 11) (b := 5) (k := 12) (by norm_num) (by decide)
    (by norm_num)

/-- Logarithm of a 3-smooth rational `2 ^ p * 3 ^ q`. -/
lemma log_two_zpow_mul_three_zpow (p q : ℤ) :
    Real.log ((2 : ℝ) ^ p * (3 : ℝ) ^ q) = p * Real.log 2 + q * Real.log 3 := by
  rw [Real.log_mul (zpow_ne_zero p (by norm_num)) (zpow_ne_zero q (by norm_num)),
    Real.log_zpow, Real.log_zpow]

/-- Monotonicity of `a ↦ a / (Real.log a) ^ 2` on `[8, ∞)`. -/
lemma div_log_sq_mono {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) :
    a / (Real.log a) ^ 2 ≤ b / (Real.log b) ^ 2 := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  set u := Real.log a; set v := Real.log b
  have hu2 : 2 < u := by
    have ha8 : (2 : ℝ) ^ (3 : ℕ) ≤ a := by norm_num; exact ha
    have hlog8 : 3 * Real.log 2 ≤ u := by
      simpa [Real.log_pow] using Real.log_le_log (by norm_num) ha8
    linarith [log_two_gt]
  have huv : u ≤ v := Real.log_le_log ha_pos hab
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hexp : v / u ≤ Real.exp ((v - u) / 2) := by
    have hlin : v / u ≤ 1 + (v - u) / 2 := (div_le_iff₀ hu_pos).mpr (by nlinarith)
    exact hlin.trans (by linarith [Real.add_one_le_exp ((v - u) / 2)])
  have hsq : (v / u) ^ 2 ≤ (Real.exp ((v - u) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hexp 2
  have hexp_sq : (Real.exp ((v - u) / 2)) ^ 2 = b / a := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((v - u) / 2) = v - u by push_cast; ring,
      Real.exp_sub, Real.exp_log hb_pos, Real.exp_log ha_pos]
  rw [hexp_sq, div_pow, div_le_div_iff₀ (sq_pos_of_pos hu_pos) ha_pos] at hsq
  rw [div_le_div_iff₀ (sq_pos_of_pos hu_pos) (sq_pos_of_pos hv_pos)]
  linarith

/-- Characteristic block-length scale `x ^ (1 / 3) * (Real.log x) ^ (-2 / 3)` used in the
`x ≥ 5000` upper-bound analysis. -/
noncomputable def lenScale (x : ℝ) : ℝ :=
  x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)

/-- Unfolding lemma for `lenScale`. -/
lemma lenScale_def (x : ℝ) : lenScale x = x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ) := by
  rw [lenScale]

/-- Positivity of `lenScale x` for `x ≥ 5000`. -/
lemma lenScale_pos {x : ℝ} (hx : 5000 ≤ x) : 0 < lenScale x := by
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := lt_trans (by norm_num)
    (log_5000_gt.trans_le (Real.log_le_log (by norm_num) hx))
  exact mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos hL_pos _)

/-- Cube identity `(lenScale x) ^ 3 = x / (Real.log x) ^ 2` for `x ≥ 5000`. -/
lemma lenScale_pow_three {x : ℝ} (hx : 5000 ≤ x) :
    (lenScale x) ^ 3 = x / (Real.log x) ^ 2 := by
  have hx_nn : 0 ≤ x := by linarith
  have hL_pos : 0 < Real.log x := lt_trans (by norm_num)
    (log_5000_gt.trans_le (Real.log_le_log (by norm_num) hx))
  rw [lenScale, mul_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_natCast ((Real.log x) ^ (-2 / 3 : ℝ)) 3,
    ← Real.rpow_mul hx_nn, ← Real.rpow_mul hL_pos.le,
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    show (-2 / 3 : ℝ) * (3 : ℕ) = -(2 : ℕ) by norm_num, Real.rpow_one,
    Real.rpow_neg hL_pos.le, Real.rpow_natCast, div_eq_mul_inv]

/-- Square identity `(lenScale x) ^ 2 = x ^ (2 / 3) / (Real.log x) ^ (4 / 3)` for `x ≥ 5000`. -/
lemma lenScale_sq {x : ℝ} (hx : 5000 ≤ x) :
    (lenScale x) ^ 2 = x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ) := by
  have hx_nn : 0 ≤ x := by linarith
  have hL_pos : 0 < Real.log x := lt_trans (by norm_num)
    (log_5000_gt.trans_le (Real.log_le_log (by norm_num) hx))
  rw [lenScale, mul_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2,
    ← Real.rpow_natCast ((Real.log x) ^ (-2 / 3 : ℝ)) 2,
    ← Real.rpow_mul hx_nn, ← Real.rpow_mul hL_pos.le,
    show (1 / 3 : ℝ) * (2 : ℕ) = (2 / 3 : ℝ) by norm_num,
    show (-2 / 3 : ℝ) * (2 : ℕ) = -(4 / 3 : ℝ) by norm_num,
    Real.rpow_neg hL_pos.le, ← div_eq_mul_inv]

/-- Identity `(Real.sqrt (lenScale x)) ^ 3 = Real.sqrt x / Real.log x` for `x ≥ 5000`. -/
lemma sqrt_lenScale_pow_three {x : ℝ} (hx : 5000 ≤ x) :
    (Real.sqrt (lenScale x)) ^ 3 = Real.sqrt x / Real.log x := by
  have hM_pos := lenScale_pos hx
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := lt_trans (by norm_num)
    (log_5000_gt.trans_le (Real.log_le_log (by norm_num) hx))
  have hsq : ((Real.sqrt (lenScale x)) ^ 3) ^ 2 = (Real.sqrt x / Real.log x) ^ 2 := by
    rw [show ((Real.sqrt (lenScale x)) ^ 3) ^ 2 = ((Real.sqrt (lenScale x)) ^ 2) ^ 3 by ring,
      Real.sq_sqrt hM_pos.le, lenScale_pow_three hx, div_pow, Real.sq_sqrt hx_pos.le]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-- Logarithm identity `Real.log (lenScale x) = Real.log x / 3 - 2 * Real.log (Real.log x) / 3`. -/
lemma log_lenScale {x : ℝ} (hx : 5000 ≤ x) :
    Real.log (lenScale x) = Real.log x / 3 - 2 * Real.log (Real.log x) / 3 := by
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := lt_trans (by norm_num)
    (log_5000_gt.trans_le (Real.log_le_log (by norm_num) hx))
  simp only [lenScale]
  rw [Real.log_mul (Real.rpow_pos_of_pos hx_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne',
    Real.log_rpow hx_pos, Real.log_rpow hL_pos]
  ring

private lemma c_lt_lenScale_of_log_lt {x a c u : ℝ} (hx5 : 5000 ≤ x) (ha8 : 8 ≤ a)
    (hax : a ≤ x) (hlog : Real.log a < u) (hc : c ^ 3 * u ^ 2 ≤ a) :
    c < lenScale x := by
  have hM_pos := lenScale_pos hx5
  have hlog_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have h3 : c ^ 3 < (lenScale x) ^ 3 := by
    rw [lenScale_pow_three hx5]
    refine lt_of_lt_of_le ?_ (div_log_sq_mono ha8 hax)
    rw [lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
    by_cases hc0 : c ≤ 0
    · have : c ^ 3 ≤ 0 := by
        rcases eq_or_lt_of_le hc0 with rfl | hneg
        · norm_num
        · exact (Odd.pow_neg (by decide) hneg).le
      linarith [mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg (Real.log a))]
    · push Not at hc0
      have hsq : (Real.log a) ^ 2 < u ^ 2 := pow_lt_pow_left₀ hlog hlog_pos.le (by decide)
      exact (mul_lt_mul_of_pos_left hsq (pow_pos hc0 3)).trans_le hc
  by_contra hle
  linarith [pow_le_pow_left₀ hM_pos.le (not_lt.mp hle) 3]

/-- Lower bound `4 < lenScale x` for all `x ≥ 5000`. -/
lemma four_lt_lenScale {x : ℝ} (hx : 5000 ≤ x) : 4 < lenScale x :=
  c_lt_lenScale_of_log_lt hx (by norm_num) hx log_5000_lt (by norm_num)

/-! ### 2. Convexity of $(t \log t)^2$ and Fixed-Length Counting Helpers -/

private noncomputable def sqMulLog (t : ℝ) : ℝ := (t * Real.log t) ^ 2
private noncomputable def sqMulLogDeriv (t : ℝ) : ℝ := 2 * t * Real.log t * (Real.log t + 1)

private lemma hasDerivAt_sqMulLog {t : ℝ} (ht : 0 < t) :
    HasDerivAt sqMulLog (sqMulLogDeriv t) t := by
  have hd : HasDerivAt (fun s ↦ s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  exact (hd.pow 2).congr_deriv (by simp only [sqMulLogDeriv]; field_simp [ht.ne']; ring)

private lemma monotoneOn_sqMulLogDeriv : MonotoneOn sqMulLogDeriv (Set.Ici 1) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha_pos hab
  exact mul_le_mul (mul_le_mul (by linarith) hlog_le hlog_nn (by linarith)) (by linarith)
    (by linarith) (mul_nonneg (by linarith) (hlog_nn.trans hlog_le))

private lemma sqMulLog_sub_ge_of_lt {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) :
    sqMulLogDeriv p * (q - p) ≤ sqMulLog q - sqMulLog p ∧
      sqMulLog q - sqMulLog p ≤ sqMulLogDeriv q * (q - p) := by
  have hcont : ContinuousOn sqMulLog (Set.Icc p q) := fun s hs ↦
    (hasDerivAt_sqMulLog (lt_of_lt_of_le zero_lt_one (hp.trans hs.1))).continuousAt
      |>.continuousWithinAt
  have hdiff : ∀ s ∈ Set.Ioo p q, HasDerivAt sqMulLog (sqMulLogDeriv s) s := fun s hs ↦
    hasDerivAt_sqMulLog (lt_of_lt_of_le zero_lt_one (hp.trans hs.1.le))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope sqMulLog sqMulLogDeriv hpq hcont hdiff
  have hc1 := monotoneOn_sqMulLogDeriv hp (hp.trans hc.1.le) hc.1.le
  have hc2 := monotoneOn_sqMulLogDeriv (hp.trans hc.1.le) (hp.trans hpq.le) hc.2.le
  rw [eq_div_iff (sub_ne_zero.mpr hpq.ne')] at hslope
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sqMulLog_tangent_le {a t : ℝ} (ha : 1 ≤ a) (ht : 1 ≤ t) :
    sqMulLog a + sqMulLogDeriv a * (t - a) ≤ sqMulLog t := by
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · linarith [(sqMulLog_sub_ge_of_lt ht hlt).2]
  · simp
  · linarith [(sqMulLog_sub_ge_of_lt ha hgt).1]

private lemma two_mul_sum_range_cast (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add]; push_cast; linarith

private lemma mul_sqMulLog_midpoint_le_sum {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (m : ℝ) * sqMulLog ((N : ℝ) + ((m : ℝ) - 1) / 2) ≤
      ∑ j ∈ Finset.range m, sqMulLog ((N + j : ℕ) : ℝ) := by
  set u : ℝ := (N : ℝ) + ((m : ℝ) - 1) / 2
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : 1 ≤ u := by simp only [u]; linarith
  have hsum_tan : ∑ j ∈ Finset.range m, (sqMulLog u + sqMulLogDeriv u * (((N + j : ℕ) : ℝ) - u)) ≤
      ∑ j ∈ Finset.range m, sqMulLog ((N + j : ℕ) : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ sqMulLog_tangent_le hu
      (by exact_mod_cast (show 1 ≤ N + j by omega))
  have hzero : ∑ j ∈ Finset.range m, (((N + j : ℕ) : ℝ) - u) = 0 := by
    have hrew : ∀ j : ℕ, ((N + j : ℕ) : ℝ) - u = (j : ℝ) - ((m : ℝ) - 1) / 2 := fun j ↦ by
      simp only [u]; push_cast; ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [two_mul_sum_range_cast m]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, hzero, mul_zero, add_zero] at hsum_tan
  exact hsum_tan

private lemma sqMulLog_le_nth_prime_sq {N j : ℕ} (hN : 1 ≤ N) :
    sqMulLog ((N + j : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime (N - 1 + j) : ℝ) ^ 2 := by
  have hrosser := Nat.mul_log_le_nth_prime (N - 1 + j)
  rw [show ((N - 1 + j : ℕ) + 1 : ℝ) = ((N + j : ℕ) : ℝ) by
    exact_mod_cast (show (N - 1 + j) + 1 = N + j by omega)] at hrosser
  exact pow_le_pow_left₀
    (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + j))))
    hrosser 2

private lemma mul_sqMulLog_midpoint_le_consecPrimeSqSum {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (m : ℝ) * sqMulLog ((N : ℝ) + ((m : ℝ) - 1) / 2) ≤ (consecPrimeSqSum (N - 1) m : ℝ) := by
  rw [consecPrimeSqSum_def, Nat.cast_sum]
  exact (mul_sqMulLog_midpoint_le_sum hN hm).trans
    (Finset.sum_le_sum fun j _ ↦ by simpa using sqMulLog_le_nth_prime_sq (j := j) hN)

private lemma lt_div_log_sub_log_log {u Y : ℝ} (hu : 1 ≤ u) (hY : Real.exp 1 < Y)
    (hle : u * Real.log u ≤ Y) :
    u < Y / (Real.log Y - Real.log (Real.log Y)) := by
  have hY_pos : 0 < Y := lt_trans (Real.exp_pos 1) hY
  have hLY : 1 < Real.log Y := (Real.lt_log_iff_exp_lt hY_pos).mpr hY
  have hLLY_pos : 0 < Real.log (Real.log Y) := Real.log_pos hLY
  set D := Real.log Y - Real.log (Real.log Y)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one
    (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hLY)])
  set u_star := Y / D
  have hustar_pos : 0 < u_star := div_pos hY_pos hD_pos
  have hlog_D_lt : Real.log D < Real.log (Real.log Y) :=
    Real.log_lt_log hD_pos (by simp only [D]; linarith)
  have hlog_ustar : D < Real.log u_star := by
    rw [show u_star = Y / D from rfl, Real.log_div hY_pos.ne' hD_pos.ne']
    simp only [D]; linarith
  have hgt : Y < u_star * Real.log u_star := by
    calc Y = u_star * D := (div_mul_cancel₀ Y hD_pos.ne').symm
      _ < u_star * Real.log u_star := mul_lt_mul_of_pos_left hlog_ustar hustar_pos
  by_contra hnotlt
  have hustar_le : u_star ≤ u := not_lt.mp hnotlt
  linarith [mul_le_mul hustar_le (Real.log_le_log hustar_pos hustar_le)
    (hD_pos.trans hlog_ustar).le (zero_le_one.trans hu)]

/-! ### 3. Initial Prime Square Sum Lower Bounds via Elementary Sieve -/

private def isSmallPrimeCand (n : ℕ) : Bool :=
  n == 2 || n == 3 || n == 5 || n == 7 ||
    (decide (11 ≤ n) && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0)

private lemma isSmallPrimeCand_of_prime {p : ℕ} (hp : p.Prime) : isSmallPrimeCand p = true := by
  have hdiv : ∀ d : ℕ, 1 < d → p = d ∨ p % d ≠ 0 := fun d hd ↦ by
    by_cases hpd : p = d
    · exact Or.inl hpd
    · exact Or.inr fun h0 ↦ by
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  unfold isSmallPrimeCand
  by_cases hp11 : 11 ≤ p
  · have h2 : p % 2 = 1 := by have := (hdiv 2 (by decide)).resolve_left (by omega); omega
    simp [hp11, h2, (hdiv 3 (by decide)).resolve_left (by omega),
      (hdiv 5 (by decide)).resolve_left (by omega),
      (hdiv 7 (by decide)).resolve_left (by omega)]
  · have hnot : ∀ n : ℕ, 2 ≤ n → n < 11 → n ≠ 2 → n ≠ 3 → n ≠ 5 → n ≠ 7 → ¬ n.Prime := by
      decide
    by_cases e2 : p = 2
    · simp [e2]
    · by_cases e3 : p = 3
      · simp [e3]
      · by_cases e5 : p = 5
        · simp [e5]
        · by_cases e7 : p = 7
          · simp [e7]
          · exact absurd hp (hnot p hp.two_le (by omega) e2 e3 e5 e7)

private def first28Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]

private def candCount (n : ℕ) : ℕ := ((List.range n).filter isSmallPrimeCand).length

private lemma count_prime_le_candCount (n : ℕ) : Nat.count Nat.Prime n ≤ candCount n := by
  rw [Nat.count_eq_card_filter_range, candCount]
  have hnodup : ((List.range n).filter isSmallPrimeCand).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [Finset.mem_filter] at hm
  rw [List.mem_toFinset, List.mem_filter, List.mem_range]
  exact ⟨Finset.mem_range.mp hm.1, isSmallPrimeCand_of_prime hm.2⟩

private lemma first28Primes_le_nth_prime {k : ℕ} (hk : k < 28) :
    first28Primes[k]'hk ≤ Nat.nth Nat.Prime k := by
  have hc : ∀ i : Fin 28, candCount (first28Primes[i.1]'i.2) ≤ i.1 := by decide
  have hcnt : Nat.count Nat.Prime (first28Primes[k]'hk) ≤ k :=
    (count_prime_le_candCount _).trans (hc ⟨k, hk⟩)
  by_contra hlt
  have h1 : Nat.nth Nat.Prime k < first28Primes[k]'hk := Nat.lt_of_not_ge hlt
  have h2 : k < Nat.count Nat.Prime (first28Primes[k]'hk) :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr h1
  omega

private lemma sum_first28Primes_le_consecPrimeSqSum {m : ℕ} (hm : m ≤ 28) :
    ((first28Primes.take m).map (fun p ↦ p ^ 2)).sum ≤ consecPrimeSqSum 0 m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk28 : k < 28 := Nat.lt_of_succ_le hm
    have hk_len : k < first28Primes.length := by simpa [first28Primes] using hk28
    rw [consecPrimeSqSum_succ, zero_add, List.take_succ_eq_append_getElem hk_len,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    exact Nat.add_le_add (ih hk28.le) (Nat.pow_le_pow_left (first28Primes_le_nth_prime hk28) 2)

private lemma consecPrimeSqSum_zero_17_ge : 16756 ≤ consecPrimeSqSum 0 17 :=
  (by decide : 16756 ≤ ((first28Primes.take 17).map (fun p ↦ p ^ 2)).sum).trans
    (sum_first28Primes_le_consecPrimeSqSum (by decide))

private lemma consecPrimeSqSum_zero_22_ge : 41577 ≤ consecPrimeSqSum 0 22 :=
  (by decide : 41577 ≤ ((first28Primes.take 22).map (fun p ↦ p ^ 2)).sum).trans
    (sum_first28Primes_le_consecPrimeSqSum (by decide))

private lemma consecPrimeSqSum_zero_28_ge : 98055 ≤ consecPrimeSqSum 0 28 :=
  (by decide : 98055 ≤ ((first28Primes.take 28).map (fun p ↦ p ^ 2)).sum).trans
    (sum_first28Primes_le_consecPrimeSqSum (by decide))

private lemma four_mul_lenScale_gt_21 {x : ℝ} (hx : 15000 ≤ x) : 21 < 4 * lenScale x := by
  have hlog : Real.log (15000 : ℝ) < 10 := by
    simpa using log_lt_div_of_pow_lt (a := 15000) (b := 1) (k := 10) (by norm_num) (by decide)
      (by norm_num)
  have h := c_lt_lenScale_of_log_lt (by linarith) (by norm_num) hx hlog
    (c := 21 / 4) (by norm_num)
  linarith

private lemma four_mul_lenScale_gt_27 {x : ℝ} (hx : 35000 ≤ x) : 27 < 4 * lenScale x := by
  have hlog : Real.log (35000 : ℝ) < 21 / 2 := by
    simpa using log_lt_div_of_pow_lt (a := 35000) (b := 2) (k := 21) (by norm_num) (by decide)
      (by norm_num)
  have h := c_lt_lenScale_of_log_lt (by linarith) (by norm_num) hx hlog
    (c := 27 / 4) (by norm_num)
  linarith

private lemma lenCount_eq_zero_of_four_mul_lt {x : ℝ} (hx : 5000 ≤ x) {m : ℕ}
    (hm_scale : 4 * lenScale x < (m : ℝ)) : consecPrimeSqLenCount m x = 0 := by
  have hM4 := four_lt_lenScale hx
  have hm17 : 17 ≤ m := by
    have h16 : (16 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast (show 16 < m by exact_mod_cast h16)
  have hm1 : 1 ≤ m := by omega
  rw [consecPrimeSqLenCount_eq_zero_iff hm1]
  by_cases hL11 : 11 ≤ Real.log x
  · set L := Real.log x; set M0 := lenScale x
    have hM0_pos : 0 < M0 := lenScale_pos hx
    set u : ℝ := (1 : ℝ) + ((m : ℝ) - 1) / 2
    have hu_gt : 2 * M0 < u := by simp only [u]; linarith
    have hlog_L : Real.log L ≤ Real.log 11 + (L - 11) / 11 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < L / 11 by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at h; linarith
    have hlog_u : L / 4 < Real.log u := by
      have hlog_2M0 : L / 4 < Real.log (2 * M0) := by
        rw [Real.log_mul (by norm_num) hM0_pos.ne', log_lenScale hx]
        linarith [log_two_gt, log_11_lt]
      exact hlog_2M0.trans (Real.log_lt_log (by positivity) hu_gt)
    have hulog_gt : M0 * L / 2 < u * Real.log u := by
      linarith [_root_.mul_lt_mul'' hu_gt hlog_u (by positivity) (by linarith)]
    have hsq_gt : (M0 * L / 2) ^ 2 < sqMulLog u :=
      pow_lt_pow_left₀ hulog_gt (by positivity) (by decide)
    have hmul_gt : x < (m : ℝ) * sqMulLog u := by
      have hx_eq : (4 * M0) * (M0 * L / 2) ^ 2 = x := by
        have h3 := lenScale_pow_three hx
        calc (4 * M0) * (M0 * L / 2) ^ 2 = M0 ^ 3 * L ^ 2 := by ring
          _ = (x / L ^ 2) * L ^ 2 := by rw [h3]
          _ = x := div_mul_cancel₀ x (pow_ne_zero 2 (by linarith))
      nlinarith [_root_.mul_lt_mul'' hm_scale hsq_gt (by positivity) (by positivity)]
    exact hmul_gt.trans_le (by
      simpa only [Nat.cast_one, Nat.sub_self, u] using
        mul_sqMulLog_midpoint_le_consecPrimeSqSum (N := 1) le_rfl hm1)
  · push Not at hL11
    have hx60 : x < 60000 := by
      have hexp11 : x < Real.exp 11 := (Real.log_lt_iff_lt_exp (by linarith)).mp hL11
      linarith [exp_nat_le_pow 11, show (27183 / 10000 : ℝ) ^ 11 < 60000 by norm_num]
    have hmono := (strictMono_consecPrimeSqSum_right 0).monotone
    by_cases hx15 : x < 15000
    · exact lt_of_lt_of_le (b := 16756) (by linarith)
        (by exact_mod_cast consecPrimeSqSum_zero_17_ge.trans (hmono hm17))
    · by_cases hx35 : x < 35000
      · have hm22 : 22 ≤ m := by
          have h21 : (21 : ℝ) < (m : ℝ) := (four_mul_lenScale_gt_21 (by linarith)).trans hm_scale
          exact_mod_cast (show 21 < m by exact_mod_cast h21)
        exact lt_of_lt_of_le (b := 41577) (by linarith)
          (by exact_mod_cast consecPrimeSqSum_zero_22_ge.trans (hmono hm22))
      · have hm28 : 28 ≤ m := by
          have h27 : (27 : ℝ) < (m : ℝ) := (four_mul_lenScale_gt_27 (by linarith)).trans hm_scale
          exact_mod_cast (show 27 < m by exact_mod_cast h27)
        exact lt_of_lt_of_le (b := 98055) (by linarith)
          (by exact_mod_cast consecPrimeSqSum_zero_28_ge.trans (hmono hm28))

end UpperBoundAux

/-- Jensen–Rosser upper bound on the fixed-length counting function: for every positive block
length `1 ≤ m` and real threshold `x` with `1 ≤ consecPrimeSqLenCount m x` and
`Real.exp 1 < Real.sqrt (x / m)`, the count `consecPrimeSqLenCount m x` is strictly less than
$\frac{\sqrt{x/m}}{\log\sqrt{x/m} - \log\log\sqrt{x/m}} - \frac{m - 1}{2}$. -/
theorem consecPrimeSqLenCount_lt_jensen_rosser {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hN : 1 ≤ consecPrimeSqLenCount m x) (hY : Real.exp 1 < Real.sqrt (x / m)) :
    (consecPrimeSqLenCount m x : ℝ) <
      Real.sqrt (x / m) /
        (Real.log (Real.sqrt (x / m)) - Real.log (Real.log (Real.sqrt (x / m)))) -
      ((m : ℝ) - 1) / 2 := by
  set u : ℝ := (consecPrimeSqLenCount m x : ℝ) + ((m : ℝ) - 1) / 2
  have hN_ge : (1 : ℝ) ≤ consecPrimeSqLenCount m x := by exact_mod_cast hN
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hu : 1 ≤ u := by simp only [u]; linarith
  have hsum_le_x : (m : ℝ) * UpperBoundAux.sqMulLog u ≤ x :=
    (UpperBoundAux.mul_sqMulLog_midpoint_le_consecPrimeSqSum hN hm).trans
      (consecPrimeSqSum_sandwich_of_lenCount_pos hm hN).2.1
  have hsq_le : (u * Real.log u) ^ 2 ≤ x / m :=
    (le_div_iff₀ hm_pos).mpr
      (by simpa only [UpperBoundAux.sqMulLog, mul_comm (m : ℝ)] using hsum_le_x)
  have hulog_nn : 0 ≤ u * Real.log u := mul_nonneg (zero_le_one.trans hu) (Real.log_nonneg hu)
  have hulog_le : u * Real.log u ≤ Real.sqrt (x / m) := by
    rw [← Real.sqrt_sq hulog_nn]; exact Real.sqrt_le_sqrt hsq_le
  have hlt := UpperBoundAux.lt_div_log_sub_log_log hu hY hulog_le
  simp only [u] at hlt; linarith

/-- For every real threshold `x ≥ 5000` and every natural number `m` strictly exceeding
`4 * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)`, there are no sums of `m` consecutive prime
squares at most `x`. -/
theorem consecPrimeSqLenCount_eq_zero_of_four_mul_lt {x : ℝ} (hx : 5000 ≤ x) {m : ℕ}
    (hm : 4 * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ) < (m : ℝ)) :
    consecPrimeSqLenCount m x = 0 :=
  UpperBoundAux.lenCount_eq_zero_of_four_mul_lt hx
    (by simpa only [UpperBoundAux.lenScale, mul_assoc] using hm)

end Papers.arxiv_2101_07558
