module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph P. S. Kung, "Inconsequential results
   on the Merino-Welsh conjecture for Tutte polynomials", arXiv:2105.01825,
   https://arxiv.org/abs/2105.01825, DOI: https://doi.org/10.1016/j.aam.2025.102866. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Binomial Growth Estimates and Density Thresholds

Formalizes the elementary real-analytic and binomial growth lemmas from Section 2 of Kung
(`arXiv:2105.01825`), covering the logarithmic density threshold, the falling-factorial gap
recurrence, the small-rank table (including the `r = 13` discrepancy and `r = 4` gap), and the
exact boundary behavior of `2^{n - r} ≥ 2 \binom{n}{r}`.

## Main declarations

- `Papers.arxiv_2105_01825.densityThreshold`: the logarithmic threshold
  `⌈r (log₂ r + log₂ log₂ r + log₂ log₂ log₂ r)⌉₊`.
- `Papers.arxiv_2105_01825.binomGapReal`, `Papers.arxiv_2105_01825.binomGap`: the
  forward-difference gap functions `f(x, r) = 2^{x - r} - 2 \binom{x}{r}` on `ℝ` and on `ℕ`.
- `Papers.arxiv_2105_01825.binomGapReal_forward_lt`,
  `Papers.arxiv_2105_01825.binomGap_forward_lt`,
  `Papers.arxiv_2105_01825.binomGapReal_add_one_pos`,
  `Papers.arxiv_2105_01825.binomGap_add_one_pos`,
  `Papers.arxiv_2105_01825.two_mul_choose_le_two_pow_sub_of_base`,
  `Papers.arxiv_2105_01825.two_mul_choose_lt_two_pow_sub_of_base`:
  forward-difference growth `f(x + 1, r) > 2 f(x, r)` beyond `2r`, strict positivity step from
  `f(x, r) ≥ 0`, and non-strict/strict upward propagation from a base value.
- `Papers.arxiv_2105_01825.sectionTwoTable`,
  `Papers.arxiv_2105_01825.sectionTwoTable_valid_except_13`,
  `Papers.arxiv_2105_01825.sectionTwoTable_r13_counterexample`,
  `Papers.arxiv_2105_01825.sectionTwoTable_r13_repaired`,
  `Papers.arxiv_2105_01825.table_r4_exceeds_threshold`,
  `Papers.arxiv_2105_01825.table_r5_exceeds_threshold`:
  explicit verification of Kung's Section 2 table (`r ≤ 16`) and threshold comparisons.
- `Papers.arxiv_2105_01825.logb_mul_logb_logb_ge`,
  `Papers.arxiv_2105_01825.two_pow_add_one_le_factorial`: analytic bound for `x ≥ 16` proving
  `(log₂ x)(log₂ log₂ x) ≥ log₂ x + log₂ log₂ x + log₂ log₂ log₂ x + 1` and factorial bound
  `2^{r + 1} ≤ r!` for `r ≥ 5`.
- `Papers.arxiv_2105_01825.not_two_mul_choose_le_two_pow_sub_at_four`,
  `Papers.arxiv_2105_01825.two_mul_choose_le_two_pow_sub`:
  explicit counterexamples at `(r = 4, n ∈ {12, 13, 14, 15})` and the sharp repaired proposition
  for `5 ≤ r ∨ (r = 4 ∧ 16 ≤ n)`.

## Source correspondence

In `main.tex` (Section 2, ``):
- `` (Proposition 2.2): `not_two_mul_choose_le_two_pow_sub_at_four`,
  `two_mul_choose_le_two_pow_sub`.
- Lemma 2.3 (`n > 2r`, `f(n + 1, r) > 2 f(n, r)` and `f(n, r) ≥ 0 → f(n + 1, r) > 0`):
  `binomGapReal_forward_lt`, `binomGap_forward_lt`, `binomGapReal_add_one_pos`,
  `binomGap_add_one_pos`, `two_mul_choose_le_two_pow_sub_of_base`,
  `two_mul_choose_lt_two_pow_sub_of_base`.
- Section 2 Table (`r = 1..16`), asymptotic bound, and factorial bound (`main.tex:135–169`):
  `sectionTwoTable`, `sectionTwoTable_valid_except_13`, `sectionTwoTable_r13_counterexample`,
  `sectionTwoTable_r13_repaired`, `logb_mul_logb_logb_ge`, `two_pow_add_one_le_factorial`.

## Formalization Notes
- Proposition 2.2 (``, `main.tex:94–96`) fails at `r = 4` for `n ∈ {12, 13, 14, 15}`,
  where `densityThreshold 4 = 12` yet `2 ^ (n - 4) < 2 * Nat.choose n 4`.
- The prose claim `n_r ≤ ⌈r(log r + log log r + log log log r)⌉` (`main.tex:135–136`) fails for
  table entries `n_4 = 16 > 12` and `n_5 = 21 > 20`.
- Table entry `n_13 = 54` (`main.tex:145`) satisfies `2 ^ (54 - 13) < 2 * Nat.choose 54 13`;
  the minimal integer achieving the inequality at `r = 13` is `55`.
-/

public section

namespace Papers.arxiv_2105_01825

/-! ### 1. The Logarithmic Density Threshold and Exact Real Bounds -/

section DensityThreshold

/-- The logarithmic rank density threshold `⌈r (log₂ r + log₂ log₂ r + log₂ log₂ log₂ r)⌉₊`. -/
noncomputable def densityThreshold (r : ℕ) : ℕ :=
  Nat.ceil ((r : ℝ) * (Real.logb 2 r + Real.logb 2 (Real.logb 2 r) +
    Real.logb 2 (Real.logb 2 (Real.logb 2 r))))

/-- Unfolded definition of `densityThreshold`. -/
theorem densityThreshold_def (r : ℕ) :
    densityThreshold r =
      Nat.ceil ((r : ℝ) * (Real.logb 2 r + Real.logb 2 (Real.logb 2 r) +
        Real.logb 2 (Real.logb 2 (Real.logb 2 r)))) := by rfl

private lemma logb_two_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

private lemma logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, logb_two_two_pow]
  norm_num

private lemma logb_two_eight : Real.logb 2 (8 : ℝ) = 3 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, logb_two_two_pow]
  norm_num

private lemma logb_two_sixteen : Real.logb 2 (16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, logb_two_two_pow]
  norm_num

/-- Exact threshold evaluation at `r = 4`: `densityThreshold 4 = 12`. -/
@[simp] theorem densityThreshold_four : densityThreshold 4 = 12 := by
  rw [densityThreshold_def]
  have h4 : Real.logb 2 (4 : ℕ) = 2 := by
    simpa using logb_two_four
  have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have h1 : Real.logb 2 1 = 0 := Real.logb_one
  rw [h4, h2, h1]
  norm_num

private lemma lt_logb_two_of_pow_lt (x : ℝ) {p q : ℕ} (hq : 0 < q) (hx : 0 < x)
    (hpow : (2 : ℝ) ^ p < x ^ q) : (p : ℝ) / q < Real.logb 2 x := by
  rw [Real.lt_logb_iff_rpow_lt one_lt_two hx]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_pos_of_pos two_pos _).le hx.le hqpos,
    ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hqpos.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact hpow

private lemma logb_two_lt_of_lt_pow (x : ℝ) {p q : ℕ} (hq : 0 < q) (hx : 0 < x)
    (hpow : x ^ q < (2 : ℝ) ^ p) : Real.logb 2 x < (p : ℝ) / q := by
  rw [Real.logb_lt_iff_lt_rpow one_lt_two hx]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← Real.rpow_lt_rpow_iff hx.le (Real.rpow_pos_of_pos two_pos _).le hqpos,
    ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hqpos.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact hpow

private lemma logb_two_sum_gt_three_point_eight_at_five :
    (19 : ℝ) / 5 < Real.logb 2 5 + Real.logb 2 (Real.logb 2 5) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 5)) := by
  have h5 : (58 : ℝ) / 25 < Real.logb 2 5 := by
    simpa using lt_logb_two_of_pow_lt 5 (p := 58) (q := 25) (by omega) (by norm_num) (by norm_num)
  have h5_2 : (23 : ℝ) / 19 < Real.logb 2 (Real.logb 2 5) := by
    have hpow : (23 : ℝ) / 19 < Real.logb 2 (58 / 25) := by
      simpa using lt_logb_two_of_pow_lt (58 / 25) (p := 23) (q := 19)
        (by omega) (by norm_num) (by norm_num)
    exact lt_trans hpow (Real.logb_lt_logb one_lt_two (by norm_num) h5)
  have h5_3 : (3 : ℝ) / 11 < Real.logb 2 (Real.logb 2 (Real.logb 2 5)) := by
    have hpow : (3 : ℝ) / 11 < Real.logb 2 (23 / 19) := by
      simpa using lt_logb_two_of_pow_lt (23 / 19) (p := 3) (q := 11)
        (by omega) (by norm_num) (by norm_num)
    exact lt_trans hpow (Real.logb_lt_logb one_lt_two (by norm_num) h5_2)
  linarith

private lemma logb_two_sum_le_four_at_five :
    Real.logb 2 5 + Real.logb 2 (Real.logb 2 5) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 5)) ≤ 4 := by
  have h5 : Real.logb 2 5 < 7 / 3 := by
    simpa using logb_two_lt_of_lt_pow 5 (p := 7) (q := 3) (by omega) (by norm_num) (by norm_num)
  have hpos5 : 0 < Real.logb 2 5 := Real.logb_pos one_lt_two (by norm_num)
  have h5_2 : Real.logb 2 (Real.logb 2 5) < 5 / 4 := by
    have hpow : Real.logb 2 (7 / 3) < 5 / 4 := by
      simpa using logb_two_lt_of_lt_pow (7 / 3) (p := 5) (q := 4)
        (by omega) (by norm_num) (by norm_num)
    exact lt_trans (Real.logb_lt_logb one_lt_two hpos5 h5) hpow
  have hpos5_2 : 0 < Real.logb 2 (Real.logb 2 5) := by
    refine Real.logb_pos one_lt_two ?_
    have h1 : (58 : ℝ) / 25 < Real.logb 2 5 := by
      simpa using lt_logb_two_of_pow_lt 5 (p := 58) (q := 25) (by omega) (by norm_num) (by norm_num)
    linarith
  have h5_3 : Real.logb 2 (Real.logb 2 (Real.logb 2 5)) < 1 / 3 := by
    have hpow : Real.logb 2 (5 / 4) < 1 / 3 := by
      simpa using logb_two_lt_of_lt_pow (5 / 4) (p := 1) (q := 3)
        (by omega) (by norm_num) (by norm_num)
    exact lt_trans (Real.logb_lt_logb one_lt_two hpos5_2 h5_2) hpow
  linarith

/-- Exact threshold evaluation at `r = 5`: `densityThreshold 5 = 20`. -/
@[simp] theorem densityThreshold_five : densityThreshold 5 = 20 := by
  rw [densityThreshold_def]
  have hlo : (19 : ℝ) < (5 : ℕ) * (Real.logb 2 (5 : ℕ) + Real.logb 2 (Real.logb 2 (5 : ℕ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (5 : ℕ)))) := by
    have h := logb_two_sum_gt_three_point_eight_at_five
    push_cast
    linarith
  have hhi : (5 : ℕ) * (Real.logb 2 (5 : ℕ) + Real.logb 2 (Real.logb 2 (5 : ℕ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (5 : ℕ)))) ≤ 20 := by
    have h := logb_two_sum_le_four_at_five
    push_cast
    linarith
  have hc_le : Nat.ceil ((5 : ℕ) * (Real.logb 2 (5 : ℕ) + Real.logb 2 (Real.logb 2 (5 : ℕ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (5 : ℕ))))) ≤ 20 :=
    Nat.ceil_le.mpr (by simpa using hhi)
  have hc_lt : 19 < Nat.ceil ((5 : ℕ) * (Real.logb 2 (5 : ℕ) + Real.logb 2 (Real.logb 2 (5 : ℕ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (5 : ℕ))))) :=
    Nat.lt_ceil.mpr (by simpa using hlo)
  omega

private lemma logb_two_sum_mono {x y : ℝ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 x + Real.logb 2 (Real.logb 2 x) + Real.logb 2 (Real.logb 2 (Real.logb 2 x)) ≤
      Real.logb 2 y + Real.logb 2 (Real.logb 2 y) + Real.logb 2 (Real.logb 2 (Real.logb 2 y)) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.logb 2 x ≤ Real.logb 2 y := Real.logb_le_logb_of_le one_lt_two hx0 hxy
  have hx1 : 2 ≤ Real.logb 2 x :=
    logb_two_four.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) hx)
  have h2 : Real.logb 2 (Real.logb 2 x) ≤ Real.logb 2 (Real.logb 2 y) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) h1
  have hx2 : 1 ≤ Real.logb 2 (Real.logb 2 x) := by
    have h2' : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
    exact h2'.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) hx1)
  have h3 : Real.logb 2 (Real.logb 2 (Real.logb 2 x)) ≤
      Real.logb 2 (Real.logb 2 (Real.logb 2 y)) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) h2
  linarith

/-- Lower bound `2r < densityThreshold r` for all `r ≥ 4`. -/
theorem two_mul_lt_densityThreshold {r : ℕ} (hr : 4 ≤ r) : 2 * r < densityThreshold r := by
  rw [densityThreshold_def]
  have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h4sum : (3 : ℝ) ≤ Real.logb 2 (4 : ℝ) + Real.logb 2 (Real.logb 2 (4 : ℝ)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (4 : ℝ))) := by
    rw [logb_two_four, Real.logb_self_eq_one one_lt_two, Real.logb_one]
    norm_num
  have hsum : (3 : ℝ) ≤ Real.logb 2 r + Real.logb 2 (Real.logb 2 r) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 r)) :=
    h4sum.trans (logb_two_sum_mono (x := (4 : ℝ)) le_rfl hr4)
  refine Nat.lt_ceil.mpr ?_
  push_cast
  nlinarith

end DensityThreshold

/-! ### 2. Falling-Factorial Gap Function and Forward-Difference Lemma -/

section BinomGap

/-- Falling-factorial binomial coefficient `x (x - 1) ⋯ (x - r + 1) / r!` extended to `x : ℝ`. -/
private noncomputable def realFallChoose (x : ℝ) (r : ℕ) : ℝ :=
  (∏ i ∈ Finset.range r, (x - (i : ℝ))) / (r.factorial : ℝ)

private lemma realFallChoose_natCast (n r : ℕ) :
    realFallChoose (n : ℝ) r = (Nat.choose n r : ℝ) := by
  have hdesc : (n.descFactorial r : ℝ) = ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
      by_cases hnr : n < r
      · have hprod0 : (∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hnr) ?_
          simp
        rw [hprod0]
        ring
      · have hle : r ≤ n := by omega
        rw [Nat.cast_sub hle]
        ring
  have hfact : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [realFallChoose, div_eq_iff hfact, ← hdesc, mul_comm, ← Nat.cast_mul,
    Nat.descFactorial_eq_factorial_mul_choose]

private lemma realFallChoose_step_add_one (x : ℝ) (r : ℕ) :
    realFallChoose (x + 1) (r + 1) - realFallChoose x (r + 1) = realFallChoose x r := by
  have hprod_shift :
      ∏ i ∈ Finset.range (r + 1), (x + 1 - (i : ℝ)) =
        (x + 1) * ∏ i ∈ Finset.range r, (x - (i : ℝ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  have hprod_self :
      ∏ i ∈ Finset.range (r + 1), (x - (i : ℝ)) =
        (∏ i ∈ Finset.range r, (x - (i : ℝ))) * (x - (r : ℝ)) :=
    Finset.prod_range_succ _ r
  have hrpos : ((r + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hfact : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [realFallChoose, realFallChoose, realFallChoose, hprod_shift, hprod_self, hfact]
  field_simp
  push_cast
  ring

private lemma realFallChoose_pos {x : ℝ} {r : ℕ} (hx : (r : ℝ) < x) :
    0 < realFallChoose x r := by
  rw [realFallChoose]
  refine div_pos (Finset.prod_pos fun i hi ↦ ?_) (by exact_mod_cast Nat.factorial_pos r)
  have hir : (i : ℝ) < (r : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
  linarith

private lemma realFallChoose_lt_succ {x : ℝ} {r : ℕ} (hx : (2 * (r + 1) : ℝ) < x) :
    realFallChoose x r < realFallChoose x (r + 1) := by
  have hpos : 0 < realFallChoose x r := realFallChoose_pos (by
    have : (r : ℝ) ≤ (2 * (r + 1) : ℝ) := by
      norm_cast
      omega
    linarith)
  have hmul : realFallChoose x (r + 1) = realFallChoose x r * ((x - (r : ℝ)) / (r + 1 : ℝ)) := by
    rw [realFallChoose, realFallChoose, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [hmul, lt_mul_iff_one_lt_right hpos, lt_div_iff₀ (by positivity)]
  linarith

/-- Real-variable gap function `f(x, r) = 2^{x - r} - 2 \binom{x}{r}` extending `n ↦ x` to `ℝ`. -/
noncomputable def binomGapReal (x : ℝ) (r : ℕ) : ℝ :=
  (2 : ℝ) ^ (x - (r : ℝ)) - 2 * ((∏ i ∈ Finset.range r, (x - (i : ℝ))) / (r.factorial : ℝ))

/-- Integer gap function `f(n, r) = 2^{n - r} - 2 \binom{n}{r}` on natural numbers `n, r`. -/
def binomGap (n r : ℕ) : ℤ :=
  (2 : ℤ) ^ (n - r) - 2 * Nat.choose n r

/-- Unfolded definition of `binomGapReal`. -/
theorem binomGapReal_def (x : ℝ) (r : ℕ) :
    binomGapReal x r = (2 : ℝ) ^ (x - (r : ℝ)) -
      2 * ((∏ i ∈ Finset.range r, (x - (i : ℝ))) / (r.factorial : ℝ)) := by rfl

private lemma binomGapReal_eq_realFallChoose (x : ℝ) (r : ℕ) :
    binomGapReal x r = (2 : ℝ) ^ (x - (r : ℝ)) - 2 * realFallChoose x r := rfl

/-- Unfolded definition of `binomGap`. -/
theorem binomGap_def (n r : ℕ) :
    binomGap n r = (2 : ℤ) ^ (n - r) - 2 * Nat.choose n r := by rfl

/-- On natural numbers `n ≥ r`, `(binomGap n r : ℝ)` coincides with `binomGapReal n r`. -/
theorem binomGapReal_natCast {n r : ℕ} (hr : r ≤ n) :
    binomGapReal (n : ℝ) r = (binomGap n r : ℝ) := by
  rw [binomGapReal_eq_realFallChoose, binomGap, ← Nat.cast_sub hr, Real.rpow_natCast,
    realFallChoose_natCast]
  push_cast
  ring

/-- Real-variable forward-difference growth: if `r ≥ 1` and `x > 2r`, then
`f(x + 1, r) > 2 f(x, r)`. -/
theorem binomGapReal_forward_lt {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (2 * r : ℝ) < x) :
    2 * binomGapReal x r < binomGapReal (x + 1) r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hpow : (2 : ℝ) ^ ((x + 1) - ((r' + 1 : ℕ) : ℝ)) =
      2 * (2 : ℝ) ^ (x - ((r' + 1 : ℕ) : ℝ)) := by
    rw [show (x + 1) - ((r' + 1 : ℕ) : ℝ) = (x - ((r' + 1 : ℕ) : ℝ)) + 1 by ring,
      Real.rpow_add two_pos, Real.rpow_one, mul_comm]
  have hdiff := realFallChoose_step_add_one x r'
  have hlt : realFallChoose x r' < realFallChoose x (r' + 1) :=
    realFallChoose_lt_succ (by simpa [Nat.cast_add, Nat.cast_one] using hx)
  rw [binomGapReal_eq_realFallChoose, binomGapReal_eq_realFallChoose, hpow]
  linarith

/-- Natural-number forward-difference growth: if `r ≥ 1` and `n > 2r`, then
`2 * binomGap n r < binomGap (n + 1) r`. -/
theorem binomGap_forward_lt {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < n) :
    2 * binomGap n r < binomGap (n + 1) r := by
  have h1 : r ≤ n := by omega
  have h2 : r ≤ n + 1 := by omega
  have hreal := binomGapReal_forward_lt hr (by exact_mod_cast hn : (2 * r : ℝ) < (n : ℝ))
  rw [binomGapReal_natCast h1, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    binomGapReal_natCast h2] at hreal
  exact_mod_cast hreal

/-- Real-variable strict positivity step: if `r ≥ 1`, `x > 2r`, and `0 ≤ binomGapReal x r`, then
`0 < binomGapReal (x + 1) r`. -/
theorem binomGapReal_add_one_pos {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (2 * r : ℝ) < x)
    (h0 : 0 ≤ binomGapReal x r) : 0 < binomGapReal (x + 1) r := by
  have hlt := binomGapReal_forward_lt hr hx
  linarith

/-- Natural-number strict positivity step: if `r ≥ 1`, `n > 2r`, and `0 ≤ binomGap n r`, then
`0 < binomGap (n + 1) r`. -/
theorem binomGap_add_one_pos {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r < n) (h0 : 0 ≤ binomGap n r) :
    0 < binomGap (n + 1) r := by
  have hlt := binomGap_forward_lt hr hn
  linarith

/-- If `r ≥ 1`, `n₀ > 2r`, and `2 * Nat.choose n₀ r ≤ 2 ^ (n₀ - r)`, then
`2 * Nat.choose n r ≤ 2 ^ (n - r)` for all `n ≥ n₀`. -/
theorem two_mul_choose_le_two_pow_sub_of_base {n₀ n r : ℕ} (hr : 1 ≤ r) (hn₀ : 2 * r < n₀)
    (hbase : 2 * Nat.choose n₀ r ≤ 2 ^ (n₀ - r)) (hle : n₀ ≤ n) :
    2 * Nat.choose n r ≤ 2 ^ (n - r) := by
  have hnonneg : ∀ m, n₀ ≤ m → 0 ≤ binomGap m r := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [binomGap_def]
      have hcast : (2 * Nat.choose n₀ r : ℤ) ≤ (2 : ℤ) ^ (n₀ - r) := by exact_mod_cast hbase
      omega
    | succ k hk ih =>
      have hlt := binomGap_forward_lt hr (by omega : 2 * r < k)
      linarith
  have hm := hnonneg n hle
  rw [binomGap_def] at hm
  have hcast : (2 * Nat.choose n r : ℤ) ≤ (2 : ℤ) ^ (n - r) := by omega
  exact_mod_cast hcast

/-- If `r ≥ 1`, `n₀ > 2r`, and `2 * Nat.choose n₀ r ≤ 2 ^ (n₀ - r)`, then
`2 * Nat.choose n r < 2 ^ (n - r)` for all `n > n₀`. -/
theorem two_mul_choose_lt_two_pow_sub_of_base {n₀ n r : ℕ} (hr : 1 ≤ r) (hn₀ : 2 * r < n₀)
    (hbase : 2 * Nat.choose n₀ r ≤ 2 ^ (n₀ - r)) (hlt : n₀ < n) :
    2 * Nat.choose n r < 2 ^ (n - r) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hle := two_mul_choose_le_two_pow_sub_of_base hr hn₀ hbase (by omega : n₀ ≤ k)
  have h0 : 0 ≤ binomGap k r := by
    rw [binomGap_def]
    have hcast : (2 * Nat.choose k r : ℤ) ≤ (2 : ℤ) ^ (k - r) := by exact_mod_cast hle
    omega
  have hpos := binomGap_add_one_pos hr (by omega : 2 * r < k) h0
  rw [binomGap_def] at hpos
  have hcast : (2 * Nat.choose (k + 1) r : ℤ) < (2 : ℤ) ^ (k + 1 - r) := by omega
  exact_mod_cast hcast

end BinomGap

/-! ### 3. Section 2 Small-Rank Table and `r = 13` / `r = 4` Discrepancies -/

section SmallTable

private lemma two_mul_choose_le_two_pow_iff {n r k : ℕ} :
    2 * Nat.choose n r ≤ 2 ^ k ↔ 2 * n.descFactorial r ≤ r.factorial * 2 ^ k := by
  have hpos : 0 < r.factorial := Nat.factorial_pos r
  constructor <;> intro h
  · have h1 := Nat.mul_le_mul_left r.factorial h
    rwa [Nat.mul_left_comm r.factorial 2 _, ← Nat.descFactorial_eq_factorial_mul_choose] at h1
  · refine Nat.le_of_mul_le_mul_left ?_ hpos
    rwa [Nat.mul_left_comm r.factorial 2 _, ← Nat.descFactorial_eq_factorial_mul_choose]

private lemma two_pow_lt_two_mul_choose_iff {n r k : ℕ} :
    2 ^ k < 2 * Nat.choose n r ↔ r.factorial * 2 ^ k < 2 * n.descFactorial r := by
  have hpos : 0 < r.factorial := Nat.factorial_pos r
  rw [← Nat.mul_lt_mul_left hpos, ← Nat.mul_left_comm,
    Nat.descFactorial_eq_factorial_mul_choose]

/-- The 16 pairs `(r, n_r)` listed in the small-rank density table (`1 ≤ r ≤ 16`). -/
def sectionTwoTable : List (ℕ × ℕ) :=
  [(1, 4), (2, 8), (3, 12), (4, 16), (5, 21), (6, 25), (7, 29), (8, 33),
   (9, 37), (10, 42), (11, 46), (12, 50), (13, 54), (14, 59), (15, 64), (16, 68)]

/-- Unfolded definition of `sectionTwoTable`. -/
theorem sectionTwoTable_def :
    sectionTwoTable =
      [(1, 4), (2, 8), (3, 12), (4, 16), (5, 21), (6, 25), (7, 29), (8, 33),
       (9, 37), (10, 42), (11, 46), (12, 50), (13, 54), (14, 59), (15, 64), (16, 68)] := by rfl

private theorem table_entry_5_20 : 2 * Nat.choose 20 5 ≤ 2 ^ (20 - 5) := by
  rw [two_mul_choose_le_two_pow_iff]
  norm_num [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Nat.factorial_succ]

/-- Every entry `(r, n_r)` in `sectionTwoTable` with `r ≠ 13` satisfies
`2 * Nat.choose n_r r ≤ 2 ^ (n_r - r)`. -/
theorem sectionTwoTable_valid_except_13 :
    ∀ p ∈ sectionTwoTable, p.1 ≠ 13 → 2 * Nat.choose p.2 p.1 ≤ 2 ^ (p.2 - p.1) := by
  intro p hp hne
  simp only [sectionTwoTable, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try exact absurd rfl hne
  all_goals
    rw [two_mul_choose_le_two_pow_iff]
    norm_num [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Nat.factorial_succ]

/-- The table entry `(13, 54)` fails the binomial inequality:
`2 ^ (54 - 13) < 2 * Nat.choose 54 13`. -/
theorem sectionTwoTable_r13_counterexample :
    2 ^ (54 - 13) < 2 * Nat.choose 54 13 := by
  rw [two_pow_lt_two_mul_choose_iff]
  norm_num [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Nat.factorial_succ]

/-- Repair of the `r = 13` table entry: at `n = 55`, `2 * Nat.choose 55 13 ≤ 2 ^ (55 - 13)`. -/
theorem sectionTwoTable_r13_repaired :
    2 * Nat.choose 55 13 ≤ 2 ^ (55 - 13) := by
  rw [two_mul_choose_le_two_pow_iff]
  norm_num [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Nat.factorial_succ]

/-- At `r = 4`, the table entry `16` strictly exceeds `densityThreshold 4 = 12`. -/
theorem table_r4_exceeds_threshold : densityThreshold 4 < 16 := by
  rw [densityThreshold_four]
  omega

/-- At `r = 5`, the table entry `21` strictly exceeds `densityThreshold 5 = 20`. -/
theorem table_r5_exceeds_threshold : densityThreshold 5 < 21 := by
  rw [densityThreshold_five]
  omega

private lemma nat_le_ceil_of_pred_lt {n : ℕ} {x : ℝ} (h : (n : ℝ) - 1 < x) : n ≤ Nat.ceil x := by
  by_cases hn : n = 0
  · subst hn
    exact Nat.zero_le _
  · have hm : ((n - 1 : ℕ) : ℝ) < x := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
      simpa using h
    have hlt := Nat.lt_ceil.mpr hm
    omega

private lemma eight_to_fifteen_le_threshold {r n₀ : ℕ} (hr : 8 ≤ r)
    (hn : (n₀ : ℝ) - 1 < (r : ℝ) * 4.5) : n₀ ≤ densityThreshold r := by
  rw [densityThreshold_def]
  refine nat_le_ceil_of_pred_lt ?_
  have hr_real : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog1 : (3 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
    logb_two_eight.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) hr_real)
  have hlog2 : (1.5 : ℝ) ≤ Real.logb 2 (Real.logb 2 (r : ℝ)) := by
    have h3 : (3 : ℝ) / 2 < Real.logb 2 3 := by
      simpa using lt_logb_two_of_pow_lt 3 (p := 3) (q := 2) (by omega) (by norm_num) (by norm_num)
    have hle := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 3) hlog1
    linarith
  have hlog3 : 0 ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 (r : ℝ))) :=
    Real.logb_nonneg one_lt_two (by linarith)
  have hsum : (4.5 : ℝ) ≤ Real.logb 2 r + Real.logb 2 (Real.logb 2 r) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 r)) := by linarith
  have hmul : (r : ℝ) * 4.5 ≤ (r : ℝ) * (Real.logb 2 r + Real.logb 2 (Real.logb 2 r) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 r))) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

private lemma six_le_densityThreshold_base :
    ∀ {r n₀ : ℕ}, (r, n₀) ∈ [(6, 25), (7, 29), (8, 33), (9, 37), (10, 42),
      (11, 46), (12, 50), (13, 55), (14, 59), (15, 64)] → n₀ ≤ densityThreshold r := by
  intro r n₀ hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [densityThreshold_def]
    have h1 : (18 : ℝ) / 7 < Real.logb 2 (6 : ℝ) := by
      simpa using lt_logb_two_of_pow_lt 6 (p := 18) (q := 7) (by omega) (by norm_num) (by norm_num)
    have h2 : (5 : ℝ) / 4 < Real.logb 2 (Real.logb 2 (6 : ℝ)) := by
      have hpow : (5 : ℝ) / 4 < Real.logb 2 (18 / 7) := by
        simpa using lt_logb_two_of_pow_lt (18 / 7) (p := 5) (q := 4)
          (by omega) (by norm_num) (by norm_num)
      exact lt_trans hpow (Real.logb_lt_logb one_lt_two (by norm_num) h1)
    have h3 : (1 : ℝ) / 4 < Real.logb 2 (Real.logb 2 (Real.logb 2 (6 : ℝ))) := by
      have hpow : (1 : ℝ) / 4 < Real.logb 2 (5 / 4) := by
        simpa using lt_logb_two_of_pow_lt (5 / 4) (p := 1) (q := 4)
          (by omega) (by norm_num) (by norm_num)
      exact lt_trans hpow (Real.logb_lt_logb one_lt_two (by norm_num) h2)
    refine nat_le_ceil_of_pred_lt ?_
    push_cast
    linarith
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [densityThreshold_def]
    have h1 : (8 : ℝ) / 3 < Real.logb 2 (7 : ℝ) := by
      simpa using lt_logb_two_of_pow_lt 7 (p := 8) (q := 3) (by omega) (by norm_num) (by norm_num)
    have h2 : (4 : ℝ) / 3 < Real.logb 2 (Real.logb 2 (7 : ℝ)) := by
      have hpow : (4 : ℝ) / 3 < Real.logb 2 (8 / 3) := by
        simpa using lt_logb_two_of_pow_lt (8 / 3) (p := 4) (q := 3)
          (by omega) (by norm_num) (by norm_num)
      exact lt_trans hpow (Real.logb_lt_logb one_lt_two (by norm_num) h1)
    have h3 : 0 < Real.logb 2 (Real.logb 2 (Real.logb 2 (7 : ℝ))) :=
      Real.logb_pos one_lt_two (by linarith)
    refine nat_le_ceil_of_pred_lt ?_
    push_cast
    linarith
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact eight_to_fifteen_le_threshold (by omega) (by norm_num)

end SmallTable

/-! ### 4. Analytic Bound for `r ≥ 16` and Repaired Density Proposition -/

section AnalyticGrowth

private noncomputable def logIterGap (u : ℝ) : ℝ :=
  u * Real.logb 2 u - (u + Real.logb 2 u + Real.logb 2 (Real.logb 2 u) + 1)

private lemma hasDerivAt_logb_two {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Real.logb 2) ((t * Real.log 2)⁻¹) t := by
  have h : Real.logb 2 = fun y ↦ Real.log y / Real.log 2 := rfl
  rw [h]
  convert (Real.hasDerivAt_log ht.ne').div_const (Real.log 2) using 1
  have hlog2pos : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [ht.ne', hlog2pos]

private lemma logIterGap_nonneg {u : ℝ} (hu : 4 ≤ u) : 0 ≤ logIterGap u := by
  have hu0 : ∀ t : ℝ, 4 ≤ t → 0 < t := fun t ht ↦ by linarith
  have hlog_ge2 : ∀ t : ℝ, 4 ≤ t → 2 ≤ Real.logb 2 t := fun t ht ↦
    logb_two_four.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) ht)
  have hderiv : ∀ t ∈ interior (Set.Ici (4 : ℝ)),
      HasDerivWithinAt logIterGap
        (Real.logb 2 t + (Real.log 2)⁻¹ - 1 - (t * Real.log 2)⁻¹ -
          (Real.logb 2 t * Real.log 2)⁻¹ * (t * Real.log 2)⁻¹)
        (interior (Set.Ici (4 : ℝ))) t := fun t ht ↦ by
    rw [interior_Ici] at ht
    have ht4 : 4 ≤ t := ht.le
    have ht0 : 0 < t := hu0 t ht4
    have hlt2 : 2 ≤ Real.logb 2 t := hlog_ge2 t ht4
    have hlt0 : 0 < Real.logb 2 t := by linarith
    have hd_log := hasDerivAt_logb_two ht0
    have hd_mul : HasDerivAt (fun y ↦ y * Real.logb 2 y)
        (1 * Real.logb 2 t + t * (t * Real.log 2)⁻¹) t :=
      (hasDerivAt_id t).mul hd_log
    have hd_loglog : HasDerivAt (fun y ↦ Real.logb 2 (Real.logb 2 y))
        ((Real.logb 2 t * Real.log 2)⁻¹ * (t * Real.log 2)⁻¹) t :=
      (hasDerivAt_logb_two hlt0).comp t hd_log
    have hd_rhs : HasDerivAt
        (fun y ↦ y + Real.logb 2 y + Real.logb 2 (Real.logb 2 y) + 1)
        (1 + (t * Real.log 2)⁻¹ + (Real.logb 2 t * Real.log 2)⁻¹ * (t * Real.log 2)⁻¹ + 0) t :=
      (((hasDerivAt_id t).add hd_log).add hd_loglog).add (hasDerivAt_const t 1)
    have hfull : HasDerivWithinAt logIterGap
        (1 * Real.logb 2 t + t * (t * Real.log 2)⁻¹ -
          (1 + (t * Real.log 2)⁻¹ + (Real.logb 2 t * Real.log 2)⁻¹ * (t * Real.log 2)⁻¹ + 0))
        (interior (Set.Ici (4 : ℝ))) t := (hd_mul.sub hd_rhs).hasDerivWithinAt
    convert hfull using 1
    have hlog2pos : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [ht0.ne', hlog2pos]
    ring
  have hcont : ContinuousOn logIterGap (Set.Ici (4 : ℝ)) := by
    intro t ht
    have ht4 : 4 ≤ t := ht
    have ht0 : 0 < t := hu0 t ht4
    have hlt0 : 0 < Real.logb 2 t := by have := hlog_ge2 t ht4; linarith
    have hd_log := hasDerivAt_logb_two ht0
    have hd_mul : HasDerivAt (fun y ↦ y * Real.logb 2 y) _ t := (hasDerivAt_id t).mul hd_log
    have hd_loglog := (hasDerivAt_logb_two hlt0).comp t hd_log
    exact ((hd_mul.sub (((hasDerivAt_id t).add hd_log).add
      hd_loglog |>.add (hasDerivAt_const t 1))).continuousAt).continuousWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ici (4 : ℝ)),
      0 ≤ Real.logb 2 t + (Real.log 2)⁻¹ - 1 - (t * Real.log 2)⁻¹ -
        (Real.logb 2 t * Real.log 2)⁻¹ * (t * Real.log 2)⁻¹ := fun t ht ↦ by
    rw [interior_Ici] at ht
    have ht4 : 4 ≤ t := ht.le
    have hlog2_lo : (0.5 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog2_hi : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlt2 : 2 ≤ Real.logb 2 t := hlog_ge2 t ht4
    have hinv_gt1 : 1 < (Real.log 2)⁻¹ := (one_lt_inv₀ (by linarith)).mpr hlog2_hi
    have htlog : (2 : ℝ) ≤ t * Real.log 2 := by nlinarith
    have hinv_tlog : (t * Real.log 2)⁻¹ ≤ (1 : ℝ) / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) htlog
    have hllog : (1 : ℝ) ≤ Real.logb 2 t * Real.log 2 := by nlinarith
    have hinv_llog : (Real.logb 2 t * Real.log 2)⁻¹ ≤ 1 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hllog |>.trans_eq (by norm_num)
    have hinv_prod : (Real.logb 2 t * Real.log 2)⁻¹ * (t * Real.log 2)⁻¹ ≤ 1 * (1 / 2) :=
      mul_le_mul hinv_llog hinv_tlog (by positivity) (by norm_num)
    linarith
  have hmono : MonotoneOn logIterGap (Set.Ici (4 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 4) hcont hderiv hnonneg
  have h4zero : logIterGap 4 = 0 := by
    rw [logIterGap, logb_two_four, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  linarith

/-- Analytic inequality for `x ≥ 16`:
`log₂ x + log₂ log₂ x + log₂ log₂ log₂ x + 1 ≤ (log₂ x) (log₂ log₂ x)`. -/
theorem logb_mul_logb_logb_ge {x : ℝ} (hx : 16 ≤ x) :
    Real.logb 2 x + Real.logb 2 (Real.logb 2 x) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 x)) + 1 ≤
      Real.logb 2 x * Real.logb 2 (Real.logb 2 x) := by
  have hu : 4 ≤ Real.logb 2 x :=
    logb_two_sixteen.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) hx)
  have hg := logIterGap_nonneg hu
  rw [logIterGap] at hg
  linarith

/-- Factorial bound `2 ^ (r + 1) ≤ r!` for all `r ≥ 5`. -/
theorem two_pow_add_one_le_factorial {r : ℕ} (hr : 5 ≤ r) :
    2 ^ (r + 1) ≤ r.factorial := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [Nat.factorial_succ]
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ]
    have hk2 : 2 ≤ k + 1 := by omega
    calc 2 ^ (k + 1) * 2 ≤ k.factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ k.factorial * (k + 1) := Nat.mul_le_mul_left k.factorial hk2
      _ = (k + 1) * k.factorial := mul_comm _ _

private lemma two_mul_choose_le_two_pow_sub_of_ge_sixteen {r n : ℕ} (hr : 16 ≤ r)
    (hn : densityThreshold r ≤ n) : 2 * Nat.choose n r ≤ 2 ^ (n - r) := by
  set n₀ := densityThreshold r
  have hrpos : 1 ≤ r := by omega
  have h2r : 2 * r < n₀ := two_mul_lt_densityThreshold (by omega)
  refine two_mul_choose_le_two_pow_sub_of_base hrpos h2r ?_ hn
  set S : ℝ :=
    Real.logb 2 r + Real.logb 2 (Real.logb 2 r) + Real.logb 2 (Real.logb 2 (Real.logb 2 r))
  have hr16 : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hS : S + 1 ≤ Real.logb 2 r * Real.logb 2 (Real.logb 2 r) :=
    logb_mul_logb_logb_ge hr16
  have hn0_lt : (n₀ : ℝ) < (r : ℝ) * (S + 1) := by
    have hceil : (n₀ : ℝ) < (r : ℝ) * S + 1 := by
      have hSpos : 0 ≤ (r : ℝ) * S := by
        have h4 : (3 : ℝ) ≤ Real.logb 2 (4 : ℝ) + Real.logb 2 (Real.logb 2 (4 : ℝ)) +
            Real.logb 2 (Real.logb 2 (Real.logb 2 (4 : ℝ))) := by
          rw [logb_two_four, Real.logb_self_eq_one one_lt_two, Real.logb_one]
          norm_num
        have hposS : 0 ≤ S := by
          have := h4.trans (logb_two_sum_mono (x := (4 : ℝ)) (y := (r : ℝ)) le_rfl (by linarith))
          linarith
        positivity
      exact Nat.ceil_lt_add_one hSpos
    have h1r : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hn0_le_prod : (n₀ : ℝ) ≤ (r : ℝ) * (Real.logb 2 r * Real.logb 2 (Real.logb 2 r)) := by
    have : (r : ℝ) * (S + 1) ≤ (r : ℝ) * (Real.logb 2 r * Real.logb 2 (Real.logb 2 r)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    linarith
  have hrS_le_n0 : (r : ℝ) * S ≤ (n₀ : ℝ) := Nat.le_ceil ((r : ℝ) * S)
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlogr_pos : 0 < Real.logb 2 (r : ℝ) := Real.logb_pos one_lt_two (by linarith)
  have hloglogr_pos : 0 < Real.logb 2 (Real.logb 2 (r : ℝ)) := by
    have h4 : (2 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
      logb_two_four.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith))
    exact Real.logb_pos one_lt_two (by linarith)
  have hrpow_id : (2 : ℝ) ^ S = (r : ℝ) * (Real.logb 2 r * Real.logb 2 (Real.logb 2 r)) := by
    dsimp [S]
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos,
      Real.rpow_logb two_pos one_lt_two.ne' hr_pos,
      Real.rpow_logb two_pos one_lt_two.ne' hlogr_pos,
      Real.rpow_logb two_pos one_lt_two.ne' hloglogr_pos, mul_assoc]
  have hpow_ge_nr : (n₀ : ℝ) ^ r ≤ (2 : ℝ) ^ (n₀ : ℝ) := by
    have h1 : (n₀ : ℝ) ^ r ≤ ((r : ℝ) * (Real.logb 2 r * Real.logb 2 (Real.logb 2 r))) ^ r :=
      pow_le_pow_left₀ (by positivity) hn0_le_prod r
    have h2 : ((r : ℝ) * (Real.logb 2 r * Real.logb 2 (Real.logb 2 r))) ^ r =
        (2 : ℝ) ^ ((r : ℝ) * S) := by
      rw [← hrpow_id, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm S (r : ℝ)]
    have h3 : (2 : ℝ) ^ ((r : ℝ) * S) ≤ (2 : ℝ) ^ (n₀ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_lt_two.le hrS_le_n0
    linarith
  have hpow_sub : (n₀ : ℝ) ^ r / (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (n₀ - r) := by
    rw [div_le_iff₀ (by positivity), ← pow_add, Nat.sub_add_cancel (by omega : r ≤ n₀)]
    simpa only [← Real.rpow_natCast] using hpow_ge_nr
  have hfact : (2 : ℝ) ^ (r + 1) ≤ (r.factorial : ℝ) := by
    exact_mod_cast two_pow_add_one_le_factorial (by omega)
  have hchoose_le : (2 * Nat.choose n₀ r : ℝ) ≤ (n₀ : ℝ) ^ r / (2 : ℝ) ^ r := by
    have hch : (Nat.choose n₀ r : ℝ) ≤ (n₀ : ℝ) ^ r / (r.factorial : ℝ) :=
      Nat.choose_le_pow_div r n₀
    have h2div : 2 * ((n₀ : ℝ) ^ r / (r.factorial : ℝ)) ≤ (n₀ : ℝ) ^ r / (2 : ℝ) ^ r := by
      rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos r) (by positivity)]
      calc 2 * (n₀ : ℝ) ^ r * (2 : ℝ) ^ r = (n₀ : ℝ) ^ r * (2 : ℝ) ^ (r + 1) := by
            rw [pow_succ]; ring
        _ ≤ (n₀ : ℝ) ^ r * (r.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hfact (by positivity)
    linarith
  exact_mod_cast hchoose_le.trans hpow_sub

end AnalyticGrowth

/-! ### 5. Repaired Density Binomial Proposition and `r = 4` Counterexamples -/

section Proposition22

/-- Counterexamples showing the unguarded `r = 4` density bound fails at `n ∈ {12, 13, 14, 15}`:
`densityThreshold 4 = 12 ≤ n` yet `2 ^ (n - 4) < 2 * Nat.choose n 4`. -/
theorem not_two_mul_choose_le_two_pow_sub_at_four :
    ∀ n ∈ ({12, 13, 14, 15} : Finset ℕ),
      densityThreshold 4 ≤ n ∧ 2 ^ (n - 4) < 2 * Nat.choose n 4 := by
  intro n hn
  rw [densityThreshold_four]
  fin_cases hn
  · exact ⟨by omega, by decide⟩
  · exact ⟨by omega, by decide⟩
  · exact ⟨by omega, by decide⟩
  · exact ⟨by omega, by decide⟩

/-- Repaired exponential-vs-binomial inequality: whenever `r ≥ 5` (or `r = 4` and `n ≥ 16`) and
`densityThreshold r ≤ n`, one has `2 * Nat.choose n r ≤ 2 ^ (n - r)`. -/
theorem two_mul_choose_le_two_pow_sub {r n : ℕ} (hr : 5 ≤ r ∨ (r = 4 ∧ 16 ≤ n))
    (hn : densityThreshold r ≤ n) : 2 * Nat.choose n r ≤ 2 ^ (n - r) := by
  rcases hr with hr5 | ⟨rfl, hn16⟩
  · by_cases hr16 : 16 ≤ r
    · exact two_mul_choose_le_two_pow_sub_of_ge_sixteen hr16 hn
    · have hbase_cases : ∀ k ∈ Finset.Icc 5 15,
          ∃ n₀ : ℕ, 2 * k < n₀ ∧ n₀ ≤ densityThreshold k ∧
            2 * Nat.choose n₀ k ≤ 2 ^ (n₀ - k) := by
        intro k hk
        fin_cases hk
        · exact ⟨20, by omega, by rw [densityThreshold_five], table_entry_5_20⟩
        · exact ⟨25, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (6, 25) (by simp [sectionTwoTable]) (by decide)⟩
        · exact ⟨29, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (7, 29) (by simp [sectionTwoTable]) (by decide)⟩
        · exact ⟨33, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (8, 33) (by simp [sectionTwoTable]) (by decide)⟩
        · exact ⟨37, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (9, 37) (by simp [sectionTwoTable]) (by decide)⟩
        · exact ⟨42, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (10, 42) (by simp [sectionTwoTable]) (by decide)⟩
        · exact ⟨46, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (11, 46) (by simp [sectionTwoTable]) (by decide)⟩
        · exact ⟨50, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (12, 50) (by simp [sectionTwoTable]) (by decide)⟩
        · exact ⟨55, by omega, six_le_densityThreshold_base (by simp), sectionTwoTable_r13_repaired⟩
        · exact ⟨59, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (14, 59) (by simp [sectionTwoTable]) (by decide)⟩
        · exact ⟨64, by omega, six_le_densityThreshold_base (by simp),
            sectionTwoTable_valid_except_13 (15, 64) (by simp [sectionTwoTable]) (by decide)⟩
      obtain ⟨n₀, h2r, hn₀, hok⟩ := hbase_cases r (Finset.mem_Icc.mpr ⟨hr5, by omega⟩)
      exact two_mul_choose_le_two_pow_sub_of_base (by omega) h2r hok (hn₀.trans hn)
  · exact two_mul_choose_le_two_pow_sub_of_base (by omega) (by omega : 2 * 4 < 16)
      (sectionTwoTable_valid_except_13 (4, 16) (by simp [sectionTwoTable]) (by decide)) hn16

end Proposition22

end Papers.arxiv_2105_01825
