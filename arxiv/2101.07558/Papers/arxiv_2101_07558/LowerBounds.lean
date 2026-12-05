module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2101_07558.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeldBounds
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sums of Consecutive Prime Squares: Lower Bounds, Length Cutoff, and Integral Estimates

Explicit prime-counting inequalities, the lower bound of the main theorem, fixed-length counting
estimates, Rosser's strict prime lower bound, validity of the length cutoff $M(x)$, and power-sum
integral comparisons for Tongsomporn, Wananiyakul, and Steuding (`arXiv:2101.07558v1`).

All bounds in this module—including the imported Rosser--Schoenfeld prime-counting and $n$-th prime
bounds (`Nat.div_log_mul_le_primeCounting_floor`, `Nat.primeCounting_floor_le_125506_mul_div_log`,
`Nat.mul_log_le_nth_prime`), the prime-counting lower bound on $[17, 59)$, the strict upgrade
$p_n > (n + 1)\log(n + 1)$ via transcendence of $\log(n + 1)$ over $\mathbb{Q}$, the cutoff
bound $x < \sum_{j=0}^{M(x)-1} p_j^2$ for all $x > 1$, and the power-sum integral comparison—are
proved unconditionally under standard Lean axioms.

## Main declarations

- `div_log_lt_primeCounting_floor`, `primeCounting_floor_lt_12551_mul_div_log`: explicit
  two-sided bounds $\frac{N}{\log N} < \pi(\lfloor N \rfloor_+)$ (for $N \ge 17$) and
  $\pi(\lfloor N \rfloor_+) < 1.2551 \frac{N}{\log N}$ (for $N > 1$).
- `two_mul_rpow_half_div_log_lt_primeCounting_sqrt`,
  `two_mul_rpow_half_div_log_lt_consecPrimeSqCount`: lower bounds
  $2 \frac{x^{1/2}}{\log x} < \pi(\lfloor \sqrt{x} \rfloor_+) \le \mathrm{scp}(x)$ for $x \ge 289$.
- `consecPrimeSqLenCount_le_primeCounting_sqrt_div`,
  `consecPrimeSqLenCount_lt_12551_div_half_log`: valid prefix of the fixed-length upper bound
  $\mathrm{scp}_m(x) \le \pi(\lfloor \sqrt{x/m} \rfloor_+) <
  1.2551 \frac{\sqrt{x/m}}{\frac{1}{2}\log(x/m)}$ for $m \ge 1$ and $x > m$.
- `mul_log_lt_nth_prime`, `mul_log_lt_nth_prime_sub_one`,
  `sum_mul_log_sq_lt_consecPrimeSqSum_zero`, `sum_ceil_sqrt_le_sum_Icc_mul_log_sq`,
  `quarter_log_sq_mul_sum_sq_le_sum_ceil_sqrt`,
  `one_twelfth_mul_cube_mul_log_sq_le_sum_mul_log_sq`: strict Rosser inequality and initial
  prime square sum lower bounds.
- `five_le_consecPrimeSqLenCutoff`, `lt_consecPrimeSqSum_zero_consecPrimeSqLenCutoff`,
  `consecPrimeSqLenCount_eq_zero_of_ge_cutoff`, `consecPrimeSqCount_le_sum_cutoff`:
  validity of the length cutoff $M(x) = \lfloor 108^{1/3} x^{1/3} (\log x)^{-2/3} \rfloor$ and
  reduction $\mathrm{scp}(x) \le \sum_{1 \le m \le M(x)} \mathrm{scp}_m(x)$ for all $x > 1$.
- `sum_Icc_rpow_neg_lt_one_add_integral`, `one_add_integral_rpow_neg_eq_div`,
  `sum_Icc_rpow_neg_lt_div`, `sum_Icc_rpow_neg_le_div`: integral upper bounds for
  $\sum_{1 \le m \le M} m^{-\alpha}$.

## Source correspondence

- `main.tex` (`arXiv:2101.07558v1`), display `dusa`:
  `div_log_lt_primeCounting_floor`, `primeCounting_floor_lt_12551_mul_div_log`.
- `main.tex` (`arXiv:2101.07558v1`), main theorem lower bound:
  `two_mul_rpow_half_div_log_lt_primeCounting_sqrt`,
  `two_mul_rpow_half_div_log_lt_consecPrimeSqCount`.
- `main.tex` (`arXiv:2101.07558v1`), display `up1` (first two
  inequalities): `consecPrimeSqLenCount_le_primeCounting_sqrt_div`,
  `consecPrimeSqLenCount_lt_12551_div_half_log`.
- `main.tex` (`arXiv:2101.07558v1`), Rosser prime bound and initial
  square-sum chain: `mul_log_lt_nth_prime`, `mul_log_lt_nth_prime_sub_one`,
  `sum_mul_log_sq_lt_consecPrimeSqSum_zero`, `sum_ceil_sqrt_le_sum_Icc_mul_log_sq`,
  `quarter_log_sq_mul_sum_sq_le_sum_ceil_sqrt`,
  `one_twelfth_mul_cube_mul_log_sq_le_sum_mul_log_sq`.
- `main.tex` (`arXiv:2101.07558v1`), display `Mx` and finite-length
  reduction: `five_le_consecPrimeSqLenCutoff`,
  `lt_consecPrimeSqSum_zero_consecPrimeSqLenCutoff`,
  `consecPrimeSqLenCount_eq_zero_of_ge_cutoff`, `consecPrimeSqCount_le_sum_cutoff`.
- `main.tex` (`arXiv:2101.07558v1`), power-sum integral estimate:
  `sum_Icc_rpow_neg_lt_one_add_integral`, `one_add_integral_rpow_neg_eq_div`,
  `sum_Icc_rpow_neg_lt_div`, `sum_Icc_rpow_neg_le_div`.

## Formalization Notes

- Display `up1` in `arXiv:2101.07558v1` appends a third inequality replacing $\frac{1}{2}\log(x/m)$
  by $\frac{1}{2}\log x$ in the denominator, which reverses the inequality for $m \ge 2$ and
  $x > m$; this module formalizes the two valid prefix inequalities of `up1`.
- Substituting `Mx` directly into $\frac{1}{12} M^3 (\log M)^2$ falls below $x$ at $x = 5000$ and
  for all sufficiently large $x$, because $\log M = \frac{1}{3}\log x - \frac{2}{3}\log\log x +
  O(1) < \frac{1}{3}\log x$ together with floor truncation; however, truncating
  $\sum_{2 \le n \le M} (n \log n)^2$ at $n \ge M/2$ (for $x \ge 200$) together with
  $\sum_{j=0}^4 p_j^2 = 208$ (0-indexed, $p_0 = 2$, for $1 < x < 200$) establishes
  $x < \sum_{j=0}^{M(x)-1} p_j^2$ (`lt_consecPrimeSqSum_zero_consecPrimeSqLenCutoff`) directly
  for the paper's unmodified formula `Mx` across all $x > 1$.
- The finite-length reduction before the integral estimate writes equality where multi-length
  collisions give $\le$ (`consecPrimeSqCount_le_sum_cutoff`).
-/

public section

namespace Papers.arxiv_2101_07558

section PrimeCountingBounds

private lemma div_log_le_div_log {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlogx_gt1 : 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt hx0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogy_pos : 0 < Real.log y :=
    lt_trans zero_lt_one (hlogx_gt1.trans_le (Real.log_le_log hx0 hxy))
  rw [div_le_div_iff₀ (lt_trans zero_lt_one hlogx_gt1) hlogy_pos]
  have hsub := Real.log_le_sub_one_of_pos (_root_.div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub hx0.le
  rw [show x * (y / x - 1) = y - x by field_simp [hx0.ne']] at hmul
  nlinarith

private lemma div_log_lt_primeCounting_on_Ico {a b k : ℕ} {N : ℝ}
    (haN : (a : ℝ) ≤ N) (hNb : N < (b : ℝ))
    (ha3 : 3 ≤ a := by decide)
    (hpi : k ≤ a.primeCounting := by decide)
    (hpow : 68 ^ b < 25 ^ b * b ^ k := by decide) :
    N / Real.log N < ((Nat.floor N).primeCounting : ℝ) := by
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hb1 : (1 : ℝ) < b := by linarith
  have hexp_le : Real.exp (b : ℝ) ≤ (68 / 25 : ℝ) ^ b := by
    rw [← mul_one (b : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) b
  have hpowR : (68 / 25 : ℝ) ^ b < (b : ℝ) ^ k := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    have hcast : (68 : ℝ) ^ b < (25 : ℝ) ^ b * (b : ℝ) ^ k := by exact_mod_cast hpow
    linarith
  have hlog_lt := Real.log_lt_log (Real.exp_pos (b : ℝ)) (hexp_le.trans_lt hpowR)
  rw [Real.log_exp, Real.log_pow] at hlog_lt
  have hb_div : (b : ℝ) / Real.log (b : ℝ) < (k : ℝ) :=
    (div_lt_iff₀ (Real.log_pos hb1)).mpr hlog_lt
  have hN_lt : N / Real.log N < (k : ℝ) :=
    (div_log_le_div_log (haR.trans haN) hNb.le).trans_lt hb_div
  have hk_le : k ≤ (Nat.floor N).primeCounting :=
    hpi.trans (Nat.monotone_primeCounting (Nat.le_floor haN))
  exact hN_lt.trans_le (Nat.cast_le.mpr hk_le)

/-- Explicit prime-counting lower bound: for every real number `N ≥ 17`,
`N / Real.log N < ((Nat.floor N).primeCounting : ℝ)`. -/
theorem div_log_lt_primeCounting_floor {N : ℝ} (hN : 17 ≤ N) :
    N / Real.log N < ((Nat.floor N).primeCounting : ℝ) := by
  by_cases h59 : 59 ≤ N
  · have hrs := Nat.div_log_mul_le_primeCounting_floor h59
    have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
    have hdiv_pos : 0 < N / Real.log N := _root_.div_pos (by linarith : (0 : ℝ) < N) hlog_pos
    have hextra : 1 < 1 + 1 / (2 * Real.log N) := by
      have : 0 < 1 / (2 * Real.log N) := by positivity
      linarith
    exact (lt_mul_of_one_lt_right hdiv_pos hextra).trans_le hrs
  · push Not at h59
    by_cases h19 : N < 19
    · exact div_log_lt_primeCounting_on_Ico (a := 17) (b := 19) (k := 7) (by norm_num; linarith) h19
    · by_cases h23 : N < 23
      · exact div_log_lt_primeCounting_on_Ico (a := 19) (b := 23) (k := 8)
          (by norm_num; linarith) h23
      · by_cases h29 : N < 29
        · exact div_log_lt_primeCounting_on_Ico (a := 23) (b := 29) (k := 9)
            (by norm_num; linarith) h29
        · by_cases h35 : N < 35
          · exact div_log_lt_primeCounting_on_Ico (a := 29) (b := 35) (k := 10)
              (by norm_num; linarith) h35
          · by_cases h40 : N < 40
            · exact div_log_lt_primeCounting_on_Ico (a := 35) (b := 40) (k := 11)
                (by norm_num; linarith) h40
            · by_cases h45 : N < 45
              · exact div_log_lt_primeCounting_on_Ico (a := 40) (b := 45) (k := 12)
                  (by norm_num; linarith) h45
              · by_cases h53 : N < 53
                · exact div_log_lt_primeCounting_on_Ico (a := 45) (b := 53) (k := 14)
                    (by norm_num; linarith) h53
                · exact div_log_lt_primeCounting_on_Ico (a := 53) (b := 59) (k := 16)
                    (by norm_num; linarith) h59

/-- Explicit prime-counting upper bound: for every real number `N > 1`,
`((Nat.floor N).primeCounting : ℝ) < (12551 / 10000 : ℝ) * (N / Real.log N)`. -/
theorem primeCounting_floor_lt_12551_mul_div_log {N : ℝ} (hN : 1 < N) :
    ((Nat.floor N).primeCounting : ℝ) < (12551 / 10000 : ℝ) * (N / Real.log N) := by
  have hle := Nat.primeCounting_floor_le_125506_mul_div_log hN
  rw [mul_div_assoc] at hle
  have hdiv_pos : 0 < N / Real.log N :=
    _root_.div_pos (by linarith : (0 : ℝ) < N) (Real.log_pos hN)
  exact hle.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hdiv_pos)

end PrimeCountingBounds

section MainLowerBound

/-- Lower bound on the count of prime squares below `x`: for every `x ≥ 289`,
`2 * (x ^ (1 / 2 : ℝ) / Real.log x) < ((Nat.floor (Real.sqrt x)).primeCounting : ℝ)`. -/
theorem two_mul_rpow_half_div_log_lt_primeCounting_sqrt {x : ℝ} (hx : 289 ≤ x) :
    2 * (x ^ (1 / 2 : ℝ) / Real.log x) < ((Nat.floor (Real.sqrt x)).primeCounting : ℝ) := by
  have hsqrt17 : (17 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hlt := div_log_lt_primeCounting_floor hsqrt17
  have heq : Real.sqrt x / Real.log (Real.sqrt x) = 2 * (x ^ (1 / 2 : ℝ) / Real.log x) := by
    rw [Real.log_sqrt (by linarith : 0 ≤ x), Real.sqrt_eq_rpow]
    ring
  rwa [heq] at hlt

/-- Lower bound on `consecPrimeSqCount`: for every real number `x ≥ 289`,
`2 * (x ^ (1 / 2 : ℝ) / Real.log x) < (consecPrimeSqCount x : ℝ)`. -/
theorem two_mul_rpow_half_div_log_lt_consecPrimeSqCount {x : ℝ} (hx : 289 ≤ x) :
    2 * (x ^ (1 / 2 : ℝ) / Real.log x) < (consecPrimeSqCount x : ℝ) :=
  (two_mul_rpow_half_div_log_lt_primeCounting_sqrt hx).trans_le
    (Nat.cast_le.mpr (primeCounting_sqrt_le_consecPrimeSqCount x))

end MainLowerBound

section FixedLengthPrefixBounds

/-- For every positive block length `1 ≤ m` and real threshold `x`, the fixed-length count
`consecPrimeSqLenCount m x` is at most `(Nat.floor (Real.sqrt (x / m))).primeCounting`. -/
theorem consecPrimeSqLenCount_le_primeCounting_sqrt_div {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    consecPrimeSqLenCount m x ≤ (Nat.floor (Real.sqrt (x / m))).primeCounting := by
  set n := consecPrimeSqLenCount m x
  rcases n.eq_zero_or_pos with hn0 | hn
  · rw [hn0]
    exact Nat.zero_le _
  · obtain ⟨h1, h2, -, -⟩ := consecPrimeSqSum_sandwich_of_lenCount_pos hm hn
    have hmul_le : (m : ℝ) * (Nat.nth Nat.Prime (n - 1) : ℝ) ^ 2 ≤ x :=
      (by exact_mod_cast h1 : (m : ℝ) * (Nat.nth Nat.Prime (n - 1) : ℝ) ^ 2 ≤
        (consecPrimeSqSum (n - 1) m : ℝ)).trans h2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsq_le : (Nat.nth Nat.Prime (n - 1) : ℝ) ^ 2 ≤ x / m := by
      rw [le_div_iff₀ hm_pos, mul_comm]
      exact hmul_le
    have hp_le_sqrt : (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ Real.sqrt (x / m) :=
      Real.le_sqrt_of_sq_le hsq_le
    have hp_le_floor : Nat.nth Nat.Prime (n - 1) ≤ Nat.floor (Real.sqrt (x / m)) :=
      Nat.le_floor hp_le_sqrt
    have hp_prime : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
    have hpi_p : (Nat.nth Nat.Prime (n - 1)).primeCounting = n := by
      rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ,
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
      simp only [hp_prime, ↓reduceIte]
      omega
    rw [← hpi_p]
    exact Nat.monotone_primeCounting hp_le_floor

/-- Explicit upper bound on `consecPrimeSqLenCount m x` for `1 ≤ m` and `(m : ℝ) < x`:
`(consecPrimeSqLenCount m x : ℝ) <
(12551 / 10000 : ℝ) * (Real.sqrt (x / m) / ((1 / 2 : ℝ) * Real.log (x / m)))`. -/
theorem consecPrimeSqLenCount_lt_12551_div_half_log {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hxm : (m : ℝ) < x) :
    (consecPrimeSqLenCount m x : ℝ) <
      (12551 / 10000 : ℝ) * (Real.sqrt (x / m) / ((1 / 2 : ℝ) * Real.log (x / m))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv_gt1 : 1 < x / m := (one_lt_div hm_pos).mpr hxm
  have hsqrt_gt1 : 1 < Real.sqrt (x / m) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hdiv_gt1
  have hle : (consecPrimeSqLenCount m x : ℝ) ≤
      ((Nat.floor (Real.sqrt (x / m))).primeCounting : ℝ) :=
    Nat.cast_le.mpr (consecPrimeSqLenCount_le_primeCounting_sqrt_div hm x)
  have hlt := primeCounting_floor_lt_12551_mul_div_log hsqrt_gt1
  have hlog : Real.log (Real.sqrt (x / m)) = (1 / 2 : ℝ) * Real.log (x / m) := by
    rw [Real.log_sqrt (by positivity)]
    ring
  rw [hlog] at hlt
  exact hle.trans_lt hlt

end FixedLengthPrefixBounds

section RosserAndSquareSums

private lemma six_mul_sum_Icc_sq (m : ℕ) :
    6 * ∑ n ∈ Finset.Icc 1 m, (n : ℝ) ^ 2 = (m : ℝ) * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add]
    push_cast at ih ⊢
    linarith

private lemma sum_Icc_split_sq {k M : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    (∑ n ∈ Finset.Icc 1 (k - 1), (n : ℝ) ^ 2) + ∑ n ∈ Finset.Icc k M, (n : ℝ) ^ 2 =
      ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ 2 := by
  have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc k M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 (k - 1) ∪ Finset.Icc k M = Finset.Icc 1 M := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- Strict zero-indexed Rosser lower bound: for every `n : ℕ`,
`(n + 1 : ℝ) * Real.log (n + 1 : ℝ) < (Nat.nth Nat.Prime n : ℝ)`. -/
theorem mul_log_lt_nth_prime (n : ℕ) :
    (n + 1 : ℝ) * Real.log (n + 1 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Nat.nth_prime_zero_eq_two]
  · refine lt_of_le_of_ne (Nat.mul_log_le_nth_prime n) fun heq ↦ ?_
    have hirr : Irrational (Real.log ((n + 1 : ℕ) : ℝ)) :=
      (Real.transcendental_rat_log_natCast (by omega : 2 ≤ n + 1)).irrational
    apply hirr
    refine ⟨(Nat.nth Nat.Prime n : ℚ) / ((n + 1 : ℕ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff (by positivity)]
    linarith

/-- Strict one-indexed Rosser lower bound: for every `n ≥ 1`,
`(n : ℝ) * Real.log n < (Nat.nth Nat.Prime (n - 1) : ℝ)`. -/
theorem mul_log_lt_nth_prime_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n < (Nat.nth Nat.Prime (n - 1) : ℝ) := by
  have h := mul_log_lt_nth_prime (n - 1)
  have hcast : ((n - 1 : ℕ) + 1 : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  rwa [hcast] at h

/-- For every `M ≥ 1`, the sum of squares of the first `M` primes strictly exceeds
`∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * Real.log n) ^ 2`. -/
theorem sum_mul_log_sq_lt_consecPrimeSqSum_zero {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * Real.log n) ^ 2 < (consecPrimeSqSum 0 M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [Nat.nth_prime_zero_eq_two]
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), consecPrimeSqSum_succ, Nat.zero_add]
      have hterm := mul_log_lt_nth_prime k
      have hnn : 0 ≤ (k + 1 : ℝ) * Real.log (k + 1 : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      have hsq : ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) ^ 2 < (Nat.nth Nat.Prime k : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hterm hnn (by decide)
      push_cast
      exact _root_.add_lt_add (ih hk) hsq

/-- Truncating `∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * Real.log n) ^ 2` to indices `n ≥ ⌈√M⌉₊` does
not increase the sum whenever `M ≥ 4`. -/
theorem sum_ceil_sqrt_le_sum_Icc_mul_log_sq {M : ℕ} (hM : 4 ≤ M) :
    ∑ n ∈ Finset.Icc (Nat.ceil (Real.sqrt M)) M, ((n : ℝ) * Real.log n) ^ 2 ≤
      ∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * Real.log n) ^ 2 := by
  have hsqrt : (2 : ℝ) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 2 ^ 2 ≤ M by omega))
  have h2 : 2 ≤ Nat.ceil (Real.sqrt M) := Nat.lt_ceil.mpr (by norm_num; linarith)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left h2)
    fun _ _ _ ↦ sq_nonneg _

/-- Lower bound on the truncated `((n : ℝ) * Real.log n) ^ 2` sum for `M ≥ 4` obtained by
bounding `Real.log n` below by `(1 / 2) * Real.log M` for every `n ≥ ⌈√M⌉₊`. -/
theorem quarter_log_sq_mul_sum_sq_le_sum_ceil_sqrt {M : ℕ} (hM : 4 ≤ M) :
    ((1 / 2 : ℝ) * Real.log M) ^ 2 *
        ∑ n ∈ Finset.Icc (Nat.ceil (Real.sqrt M)) M, (n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc (Nat.ceil (Real.sqrt M)) M, ((n : ℝ) * Real.log n) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn_ge : Real.sqrt M ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
  have hM_pos : (0 : ℝ) < M := by positivity
  have hlog_ge : (1 / 2 : ℝ) * Real.log M ≤ Real.log n := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr hM_pos) hn_ge
    rw [Real.log_sqrt hM_pos.le] at h
    linarith
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log M :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M)))
  have hsq : ((1 / 2 : ℝ) * Real.log M) ^ 2 ≤ (Real.log n) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_ge 2
  calc
    ((1 / 2 : ℝ) * Real.log M) ^ 2 * (n : ℝ) ^ 2
        ≤ (Real.log n) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = ((n : ℝ) * Real.log n) ^ 2 := by ring

/-- Explicit cubic-logarithmic lower bound on `∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * Real.log n) ^ 2`
for every `M ≥ 4`. -/
theorem one_twelfth_mul_cube_mul_log_sq_le_sum_mul_log_sq {M : ℕ} (hM : 4 ≤ M) :
    (1 / 12 : ℝ) * (M : ℝ) ^ 3 * (Real.log M) ^ 2 ≤
      ∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * Real.log n) ^ 2 := by
  set k := Nat.ceil (Real.sqrt M)
  set s := Real.sqrt M
  have hs2 : 2 ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 2 ^ 2 ≤ M by omega))
  have hs_sq : s ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
  have hk2 : 2 ≤ k := Nat.lt_ceil.mpr (by norm_num; linarith)
  have hkM : k ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have hu_le : ((k - 1 : ℕ) : ℝ) ≤ s := (Nat.lt_ceil.mp (by omega : k - 1 < k)).le
  have hsplit := sum_Icc_split_sq (by omega : 1 ≤ k) hkM
  have hsumM := six_mul_sum_Icc_sq M
  have hsumk := six_mul_sum_Icc_sq (k - 1)
  set u := ((k - 1 : ℕ) : ℝ)
  have h6 : 2 * (M : ℝ) ^ 3 ≤ 6 * ∑ n ∈ Finset.Icc k M, (n : ℝ) ^ 2 := by
    have hdiff : 6 * ∑ n ∈ Finset.Icc k M, (n : ℝ) ^ 2 =
        (M : ℝ) * (M + 1) * (2 * M + 1) - u * (u + 1) * (2 * u + 1) := by linarith
    have hu1 : u * (u + 1) ≤ s * (s + 1) :=
      mul_le_mul hu_le (by linarith) (by positivity) (by linarith)
    have hu_poly : u * (u + 1) * (2 * u + 1) ≤ s * (s + 1) * (2 * s + 1) :=
      mul_le_mul hu1 (by linarith) (by positivity) (by positivity)
    have hs_id : s ^ 2 * (s ^ 2 + 1) * (2 * s ^ 2 + 1) - s * (s + 1) * (2 * s + 1) -
        2 * (s ^ 2) ^ 3 = s * ((s - 2) * (3 * s ^ 2 + 4 * s + 6) + 11) := by ring
    have hs_pos : 0 ≤ s * ((s - 2) * (3 * s ^ 2 + 4 * s + 6) + 11) := by positivity
    rw [hdiff, ← hs_sq]
    linarith
  have hquarter : (1 / 12 : ℝ) * (M : ℝ) ^ 3 * (Real.log M) ^ 2 ≤
      ((1 / 2 : ℝ) * Real.log M) ^ 2 * ∑ n ∈ Finset.Icc k M, (n : ℝ) ^ 2 := by
    have hlog_sq_nn : 0 ≤ (Real.log M) ^ 2 := sq_nonneg _
    nlinarith
  exact hquarter.trans ((quarter_log_sq_mul_sum_sq_le_sum_ceil_sqrt hM).trans
    (sum_ceil_sqrt_le_sum_Icc_mul_log_sq hM))

end RosserAndSquareSums

section CutoffValidity

private lemma log_le_div_exp_one {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (_root_.div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

private lemma cutoff_arg_cube {x : ℝ} (hx : 1 < x) :
    ((108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)) ^ 3 =
      108 * x / (Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have h108 : ((108 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 108 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hxp : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hlp : ((Real.log x) ^ (-2 / 3 : ℝ)) ^ (3 : ℕ) = ((Real.log x) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le,
      show (-2 / 3 : ℝ) * (3 : ℕ) = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
      ← sq]
  calc
    ((108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)) ^ 3
        = ((108 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) * (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) *
            ((Real.log x) ^ (-2 / 3 : ℝ)) ^ (3 : ℕ) := by ring
    _ = 108 * x * ((Real.log x) ^ 2)⁻¹ := by rw [h108, hxp, hlp]
    _ = 108 * x / (Real.log x) ^ 2 := by ring

/-- For every real threshold `x > 1`, the length cutoff `consecPrimeSqLenCutoff x` is at least
`5`. -/
theorem five_le_consecPrimeSqLenCutoff {x : ℝ} (hx : 1 < x) :
    5 ≤ consecPrimeSqLenCutoff x := by
  rw [consecPrimeSqLenCutoff_def]
  set y := (108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hy_nn : 0 ≤ y := by positivity
  have hlog_le : Real.log x * Real.exp 1 ≤ 2 * Real.sqrt x := by
    have h := log_le_div_exp_one (Real.sqrt_pos.mpr hx0)
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le
    rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne', Real.log_sqrt hx0.le] at hmul
    linarith
  have hsq : (Real.log x) ^ 2 * (Real.exp 1) ^ 2 ≤ 4 * x := by
    have h1 : (Real.log x * Real.exp 1) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_le 2
    have h2 : (2 * Real.sqrt x) ^ 2 = 4 * x := by
      rw [mul_pow, Real.sq_sqrt hx0.le]
      ring
    linarith [show (Real.log x * Real.exp 1) ^ 2 = (Real.log x) ^ 2 * (Real.exp 1) ^ 2 by ring]
  have he2 : (27 / 10 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
  have h125 : (5 : ℝ) ^ 3 ≤ y ^ 3 := by
    rw [cutoff_arg_cube hx, le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    have hm := mul_le_mul_of_nonneg_left he2 (sq_nonneg (Real.log x))
    nlinarith
  exact Nat.le_floor (le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hy_nn h125)

private lemma consecPrimeSqSum_zero_five : consecPrimeSqSum 0 5 = 208 := by
  have hp4 : Nat.nth Nat.Prime 4 = 11 := by
    have hc : Nat.count Nat.Prime 11 = 4 := by decide
    rw [← hc, Nat.nth_count (by decide)]
  rw [show (5 : ℕ) = 4 + 1 from rfl, consecPrimeSqSum_succ,
    show (4 : ℕ) = 3 + 1 from rfl, consecPrimeSqSum_succ,
    show (3 : ℕ) = 2 + 1 from rfl, consecPrimeSqSum_succ,
    show (2 : ℕ) = 1 + 1 from rfl, consecPrimeSqSum_succ,
    consecPrimeSqSum_one, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add,
    Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven, hp4]
  norm_num

/-- For every real threshold `x > 1`, the sum of squares of the first `consecPrimeSqLenCutoff x`
primes strictly exceeds `x`. -/
theorem lt_consecPrimeSqSum_zero_consecPrimeSqLenCutoff {x : ℝ} (hx : 1 < x) :
    x < (consecPrimeSqSum 0 (consecPrimeSqLenCutoff x) : ℝ) := by
  set M := consecPrimeSqLenCutoff x
  by_cases hx200 : x < 200
  · have h5 : 5 ≤ M := five_le_consecPrimeSqLenCutoff hx
    have hle : consecPrimeSqSum 0 5 ≤ consecPrimeSqSum 0 M :=
      (strictMono_consecPrimeSqSum_right 0).monotone h5
    have h208 : (208 : ℝ) ≤ (consecPrimeSqSum 0 M : ℝ) := by
      rw [consecPrimeSqSum_zero_five] at hle
      exact_mod_cast hle
    linarith
  · push Not at hx200
    have hx0 : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    set y := (108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)
    have hy_nn : 0 ≤ y := by positivity
    have hy_cube : y ^ 3 = 108 * x / (Real.log x) ^ 2 := cutoff_arg_cube hx
    have hlog_sixth : Real.log x * Real.exp 1 ≤ 6 * x ^ (1 / 6 : ℝ) := by
      have h := log_le_div_exp_one (Real.rpow_pos_of_pos hx0 (1 / 6 : ℝ))
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le
      rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne', Real.log_rpow hx0] at hmul
      linarith
    have hlog_sq_le : (Real.log x) ^ 2 * (Real.exp 1) ^ 2 ≤ 36 * x ^ (1 / 3 : ℝ) := by
      have h1 : (Real.log x * Real.exp 1) ^ 2 ≤ (6 * x ^ (1 / 6 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlog_sixth 2
      have h2 : (6 * x ^ (1 / 6 : ℝ)) ^ 2 = 36 * x ^ (1 / 3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hx0.le]
        norm_num
      linarith [show (Real.log x * Real.exp 1) ^ 2 = (Real.log x) ^ 2 * (Real.exp 1) ^ 2 by ring]
    have hy3_ge : 3 * (Real.exp 1) ^ 2 * x ^ (2 / 3 : ℝ) ≤ y ^ 3 := by
      rw [hy_cube, le_div_iff₀ (sq_pos_of_pos hlog_pos)]
      have hprod : x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
        rw [← Real.rpow_add hx0]
        norm_num
      have hm := mul_le_mul_of_nonneg_left hlog_sq_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hx0.le (2 / 3 : ℝ)))
      calc
        3 * (Real.exp 1) ^ 2 * x ^ (2 / 3 : ℝ) * (Real.log x) ^ 2
            = 3 * x ^ (2 / 3 : ℝ) * ((Real.log x) ^ 2 * (Real.exp 1) ^ 2) := by ring
        _ ≤ 3 * x ^ (2 / 3 : ℝ) * (36 * x ^ (1 / 3 : ℝ)) := hm
        _ = 108 * (x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) := by ring
        _ = 108 * x := by rw [hprod]
    have h9 : 9 ≤ M := by
      have hy9 : (9 : ℝ) ^ 9 ≤ y ^ 9 := by
        have hc := pow_le_pow_left₀ (by positivity) hy3_ge 3
        have hrpow : (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          norm_num [sq]
        have he6 : (271 / 100 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
        have hx2 : (200 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx200 2
        have hstep : 27 * (Real.exp 1) ^ 6 * x ^ 2 ≤ y ^ 9 := by
          calc
            27 * (Real.exp 1) ^ 6 * x ^ 2
                = (3 * (Real.exp 1) ^ 2 * x ^ (2 / 3 : ℝ)) ^ 3 := by
                    rw [mul_pow, mul_pow, hrpow]
                    ring
            _ ≤ (y ^ 3) ^ 3 := hc
            _ = y ^ 9 := by ring
        have hnum : (9 : ℝ) ^ 9 ≤ 27 * (271 / 100 : ℝ) ^ 6 * (200 : ℝ) ^ 2 := by norm_num
        have hmon : 27 * (271 / 100 : ℝ) ^ 6 * (200 : ℝ) ^ 2 ≤
            27 * (Real.exp 1) ^ 6 * x ^ 2 := by
          gcongr
        exact hnum.trans (hmon.trans hstep)
      have h9y : (9 : ℝ) ≤ y := le_of_pow_le_pow_left₀ (by decide : 9 ≠ 0) hy_nn hy9
      simpa only [M, consecPrimeSqLenCutoff_def] using Nat.le_floor h9y
    have hy_lt : y < (M : ℝ) + 1 := by
      simpa only [M, consecPrimeSqLenCutoff_def] using Nat.lt_floor_add_one y
    have hM9 : (9 : ℝ) ≤ M := by exact_mod_cast h9
    have hMy : (9 / 10 : ℝ) * y ≤ M := by linarith
    have hM3 : (729 / 1000 : ℝ) * y ^ 3 ≤ (M : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) hMy 3
      linarith [show ((9 / 10 : ℝ) * y) ^ 3 = (729 / 1000 : ℝ) * y ^ 3 by ring]
    have hMhalf_ge : x ^ (2 / 9 : ℝ) ≤ (M : ℝ) / 2 := by
      have hcube : (x ^ (2 / 9 : ℝ)) ^ (3 : ℕ) ≤ ((M : ℝ) / 2) ^ (3 : ℕ) := by
        have hlhs : (x ^ (2 / 9 : ℝ)) ^ (3 : ℕ) = x ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          norm_num
        have he2 : (27 / 10 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
        have h1 : x ^ (2 / 3 : ℝ) ≤
            (729 / 8000 : ℝ) * (3 * (Real.exp 1) ^ 2 * x ^ (2 / 3 : ℝ)) := by
          have hxr_nn : 0 ≤ x ^ (2 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
          nlinarith
        rw [hlhs]
        calc
          x ^ (2 / 3 : ℝ)
              ≤ (729 / 8000 : ℝ) * (3 * (Real.exp 1) ^ 2 * x ^ (2 / 3 : ℝ)) := h1
          _ ≤ (729 / 8000 : ℝ) * y ^ 3 := mul_le_mul_of_nonneg_left hy3_ge (by norm_num)
          _ = (1 / 8 : ℝ) * ((729 / 1000 : ℝ) * y ^ 3) := by ring
          _ ≤ (1 / 8 : ℝ) * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hM3 (by norm_num)
          _ = ((M : ℝ) / 2) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hcube
    have hlog_Mhalf : (2 / 9 : ℝ) * Real.log x ≤ Real.log ((M : ℝ) / 2) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hMhalf_ge
      rwa [Real.log_rpow hx0] at h
    set k := (M + 1) / 2
    have hk2 : 2 ≤ k := by omega
    have hkM : k ≤ M := by omega
    have hsplit := sum_Icc_split_sq (by omega : 1 ≤ k) hkM
    have hsumM := six_mul_sum_Icc_sq M
    have hsumk := six_mul_sum_Icc_sq (k - 1)
    have hu_le : 2 * ((k - 1 : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
      have hnat : 2 * (k - 1) + 1 ≤ M := by omega
      have hcast : (2 : ℝ) * ((k - 1 : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hnat
      linarith
    have h24 : 7 * (M : ℝ) ^ 3 ≤ 24 * ∑ n ∈ Finset.Icc k M, (n : ℝ) ^ 2 := by
      set u := ((k - 1 : ℕ) : ℝ)
      have hdiff : 6 * ∑ n ∈ Finset.Icc k M, (n : ℝ) ^ 2 =
          (M : ℝ) * (M + 1) * (2 * M + 1) - u * (u + 1) * (2 * u + 1) := by linarith
      have hu_poly : 4 * (u * (u + 1) * (2 * u + 1)) ≤ (M : ℝ) * ((M : ℝ) ^ 2 - 1) := by
        have h1 : 2 * u ≤ (M : ℝ) - 1 := hu_le
        have h2 : 2 * (u + 1) ≤ (M : ℝ) + 1 := by linarith
        have h3 : 2 * u + 1 ≤ (M : ℝ) := by linarith
        have hprod1 : (2 * u) * (2 * (u + 1)) ≤ ((M : ℝ) - 1) * ((M : ℝ) + 1) :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
        have hprod2 := mul_le_mul hprod1 h3 (by positivity) (by nlinarith)
        linarith
      nlinarith
    have htrunc_sub : ∑ n ∈ Finset.Icc k M, ((n : ℝ) * Real.log n) ^ 2 ≤
        ∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * Real.log n) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hk2)
        fun _ _ _ ↦ sq_nonneg _
    have htrunc_lb : (Real.log ((M : ℝ) / 2)) ^ 2 * ∑ n ∈ Finset.Icc k M, (n : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Icc k M, ((n : ℝ) * Real.log n) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hMn : M ≤ 2 * n := by
        have hkn : k ≤ n := (Finset.mem_Icc.mp hn).1
        omega
      have hhalf_le : (M : ℝ) / 2 ≤ (n : ℝ) := by
        have hcast : (M : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hMn
        linarith
      have hlog_n : Real.log ((M : ℝ) / 2) ≤ Real.log n :=
        Real.log_le_log (by linarith) hhalf_le
      have hsq : (Real.log ((M : ℝ) / 2)) ^ 2 ≤ (Real.log n) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlog_n 2
      calc
        (Real.log ((M : ℝ) / 2)) ^ 2 * (n : ℝ) ^ 2
            ≤ (Real.log n) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = ((n : ℝ) * Real.log n) ^ 2 := by ring
    have hlog_sq_ge : (4 / 81 : ℝ) * (Real.log x) ^ 2 ≤ (Real.log ((M : ℝ) / 2)) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hlog_Mhalf 2
      linarith [show ((2 / 9 : ℝ) * Real.log x) ^ 2 = (4 / 81 : ℝ) * (Real.log x) ^ 2 by ring]
    have hx_le : x ≤ ∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * Real.log n) ^ 2 := by
      have hcomb1 : (4 / 81 : ℝ) * (Real.log x) ^ 2 * ((7 / 24 : ℝ) * (M : ℝ) ^ 3) ≤
          (Real.log ((M : ℝ) / 2)) ^ 2 * ∑ n ∈ Finset.Icc k M, (n : ℝ) ^ 2 :=
        mul_le_mul hlog_sq_ge (by linarith) (by positivity) (sq_nonneg _)
      have hcomb2 : (4 / 81 : ℝ) * (Real.log x) ^ 2 *
            ((7 / 24 : ℝ) * ((729 / 1000 : ℝ) * y ^ 3)) ≤
          (4 / 81 : ℝ) * (Real.log x) ^ 2 * ((7 / 24 : ℝ) * (M : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM3 (by norm_num)) (by positivity)
      have heval : (4 / 81 : ℝ) * (Real.log x) ^ 2 *
          ((7 / 24 : ℝ) * ((729 / 1000 : ℝ) * y ^ 3)) = (1134 / 1000 : ℝ) * x := by
        rw [hy_cube]
        field_simp [hlog_pos.ne']
        ring
      linarith [hcomb2.trans (hcomb1.trans (htrunc_lb.trans htrunc_sub))]
    exact hx_le.trans_lt (sum_mul_log_sq_lt_consecPrimeSqSum_zero (by omega : 1 ≤ M))

/-- For every `x > 1` and block length `m ≥ consecPrimeSqLenCutoff x`, no sum of `m` consecutive
prime squares is at most `x`. -/
theorem consecPrimeSqLenCount_eq_zero_of_ge_cutoff {x : ℝ} (hx : 1 < x) {m : ℕ}
    (hm : consecPrimeSqLenCutoff x ≤ m) :
    consecPrimeSqLenCount m x = 0 := by
  have h5 : 5 ≤ consecPrimeSqLenCutoff x := five_le_consecPrimeSqLenCutoff hx
  rw [consecPrimeSqLenCount_eq_zero_iff (by omega : 1 ≤ m)]
  exact (lt_consecPrimeSqSum_zero_consecPrimeSqLenCutoff hx).trans_le
    (Nat.cast_le.mpr ((strictMono_consecPrimeSqSum_right 0).monotone hm))

/-- For every real threshold `x > 1`, `consecPrimeSqCount x` is bounded above by the sum of
`consecPrimeSqLenCount m x` over `1 ≤ m ≤ consecPrimeSqLenCutoff x`. -/
theorem consecPrimeSqCount_le_sum_cutoff {x : ℝ} (hx : 1 < x) :
    consecPrimeSqCount x ≤
      ∑ m ∈ Finset.Icc 1 (consecPrimeSqLenCutoff x), consecPrimeSqLenCount m x :=
  consecPrimeSqCount_le_sum_consecPrimeSqLenCount fun _ hm ↦
    consecPrimeSqLenCount_eq_zero_of_ge_cutoff hx hm.le

end CutoffValidity

section PowerSumIntegral

private lemma intervalIntegrable_rpow_neg_of_pos {α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) MeasureTheory.volume a b := by
  refine (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl ?_).intervalIntegrable
  rw [Set.uIcc_of_le hab] at hu
  dsimp only [id_eq]
  linarith [hu.1]

private lemma rpow_neg_anti {α u v : ℝ} (hα0 : 0 < α) (hu : 0 < u) (huv : u ≤ v) :
    v ^ (-α) ≤ u ^ (-α) := by
  rw [Real.rpow_neg hv_pos.le, Real.rpow_neg hu.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hu α) (Real.rpow_le_rpow hu.le huv hα0.le)
where
  hv_pos : 0 < v := lt_of_lt_of_le hu huv

private lemma rpow_neg_lt_unit_integral {α : ℝ} (hα0 : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-α) < ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-α) := by
  set a : ℝ := (k : ℝ)
  set m : ℝ := a + 1 / 2
  set b : ℝ := ((k + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr hk
  have hm_eq : m = a + 1 / 2 := rfl
  have hb_eq : b = a + 1 := by simp [a, b]
  have ham : a ≤ m := by linarith
  have hmb : m ≤ b := by linarith
  have hm_pos : 0 < m := by linarith
  have hb_pos : 0 < b := by linarith
  have hint1 := intervalIntegrable_rpow_neg_of_pos (α := α) ha_pos ham
  have hint2 := intervalIntegrable_rpow_neg_of_pos (α := α) hm_pos hmb
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have h1 : (1 / 2 : ℝ) * m ^ (-α) ≤ ∫ u in a..m, u ^ (-α) := by
    have hm_int := intervalIntegral.integral_mono_on ham intervalIntegrable_const hint1
      fun u hu ↦ rpow_neg_anti hα0 (lt_of_lt_of_le ha_pos hu.1) hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul, show m - a = 1 / 2 by linarith] at hm_int
    exact hm_int
  have h2 : (1 / 2 : ℝ) * b ^ (-α) ≤ ∫ u in m..b, u ^ (-α) := by
    have hm_int := intervalIntegral.integral_mono_on hmb intervalIntegrable_const hint2
      fun u hu ↦ rpow_neg_anti hα0 (lt_of_lt_of_le hm_pos hu.1) hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul, show b - m = 1 / 2 by linarith] at hm_int
    exact hm_int
  have hstrict : b ^ (-α) < m ^ (-α) := by
    rw [Real.rpow_neg hb_pos.le, Real.rpow_neg hm_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hm_pos α)
      (Real.rpow_lt_rpow hm_pos.le (by linarith) hα0)
  linarith

/-- For every `α > 0` and integer `M ≥ 2`, the finite power sum `∑ m ∈ Finset.Icc 1 M, m ^ (-α)` is
strictly bounded above by `1 + ∫ u in (1 : ℝ)..M, u ^ (-α)`. -/
theorem sum_Icc_rpow_neg_lt_one_add_integral {α : ℝ} (hα0 : 0 < α) {M : ℕ} (hM : 2 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-α) < 1 + ∫ u in (1 : ℝ)..M, u ^ (-α) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hM) with rfl | hk2
    · rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
      simp only [Nat.cast_one, Real.one_rpow]
      have h1 := rpow_neg_lt_unit_integral (α := α) hα0 (le_refl 1)
      norm_num at h1 ⊢
      linarith
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hunit := rpow_neg_lt_unit_integral hα0 (by omega : 1 ≤ k)
      have hint1 := intervalIntegrable_rpow_neg_of_pos (α := α) zero_lt_one
        (Nat.one_le_cast.mpr (by omega : 1 ≤ k))
      have hint2 := intervalIntegrable_rpow_neg_of_pos (α := α) (by positivity)
        (Nat.cast_le.mpr (Nat.le_succ k))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      linarith [ih hk2]

/-- Evaluation of `1 + ∫ u in (1 : ℝ)..M, u ^ (-α)` for every `α ≠ 1` and integer `M ≥ 1`. -/
theorem one_add_integral_rpow_neg_eq_div {α : ℝ} (hα1 : α ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    1 + ∫ u in (1 : ℝ)..M, u ^ (-α) = ((M : ℝ) ^ (1 - α) - α) / (1 - α) := by
  have hne : -α ≠ -1 := fun h ↦ hα1 (neg_inj.mp h)
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (M : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hM), Set.mem_Icc]
    intro h
    linarith [h.1]
  rw [integral_rpow (Or.inr ⟨hne, h0⟩), show -α + 1 = 1 - α by ring, Real.one_rpow]
  have hsub_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  field_simp [hsub_ne]
  ring

/-- Strict closed-form upper bound on `∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-α)` for `0 < α < 1` and
`M ≥ 2`. -/
theorem sum_Icc_rpow_neg_lt_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {M : ℕ} (hM : 2 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-α) < ((M : ℝ) ^ (1 - α) - α) / (1 - α) := by
  rw [← one_add_integral_rpow_neg_eq_div hα1.ne (by omega)]
  exact sum_Icc_rpow_neg_lt_one_add_integral hα0 hM

/-- Non-strict closed-form upper bound on `∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-α)` for `0 < α < 1`
and `M ≥ 1` (with equality at `M = 1`). -/
theorem sum_Icc_rpow_neg_le_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-α) ≤ ((M : ℝ) ^ (1 - α) - α) / (1 - α) := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
    rw [div_self (sub_ne_zero.mpr hα1.ne.symm)]
  · exact (sum_Icc_rpow_neg_lt_div hα0 hα1 hM2).le

end PowerSumIntegral

end Papers.arxiv_2101_07558
