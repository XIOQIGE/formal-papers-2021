module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauseer, "Proof of
   the Bessenrodt--Ono inequality by Induction", arXiv:2108.00191v1,
   https://arxiv.org/abs/2108.00191, DOI: https://doi.org/10.1007/s40993-021-00301-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DArcais
public import Papers.arxiv_2108_00191.TwoColoredAndTuran
import Mathlib.Analysis.Complex.Exponential

/-!
# D'Arcais Recurrence Decomposition, Low-Index Polynomials, and Positivity Above Three

Euler--D'Arcais `L + R` recurrence decomposition for `Polynomial.dArcaisBessenrodtOno ℝ a b`,
closed forms and monotonicity of low-index D'Arcais and Bessenrodt--Ono polynomials, positivity of
`(dArcaisBessenrodtOno ℝ a b).eval x` for `a, b ≥ 1` and `x > 3`, Turán boundary clauses (`b = 0`
and `(6, 4)`) at `x ≥ 3`, and conditional colored-partition log-concavity consequences for
`arXiv:2108.00191v1`.

## Main declarations

- `Papers.arxiv_2108_00191.dArcaisLeftSum`, `Papers.arxiv_2108_00191.dArcaisRightTerm`,
  `Papers.arxiv_2108_00191.dArcaisRightSum`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_eq_mul_add`,
  `Papers.arxiv_2108_00191.neg_mul_eval_dArcais_mul_one_add_log_lt_dArcaisLeftSum`: `L + R`
  decomposition.
- `Papers.arxiv_2108_00191.dArcais_four`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOno_one_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOno_two_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOno_three_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOno_two_two`, evaluations at `9 / 5`, monotonicity on
  `[9 / 5, ∞)`, and positivity above `2` and `9 / 5`.
- `Papers.arxiv_2108_00191.two_mul_sq_mul_one_add_log_lt_sum_three_pow`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_three_lt`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_three_lt`: positivity on `(3, ∞)`.
- `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_zero_right_nonneg`,
  `Papers.arxiv_2108_00191.dArcaisTuranLargestRoot_six_four_lt_three`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_six_four_lt`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_two_six_four_gt`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_turan_le_of_heimNeuhauserConjecture`,
  `Papers.arxiv_2108_00191.card_coloredPartition_turan_le_of_heimNeuhauserConjecture`.

## Source correspondence

Source file: `main.tex` (`arXiv:2108.00191v1`):
- ``: `Papers.arxiv_2108_00191.weightedPartitionCount_six_four_lt`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_two_six_four_gt`,
  `Papers.arxiv_2108_00191.weightedPartitionCount_turan_le_of_heimNeuhauserConjecture`,
  `Papers.arxiv_2108_00191.card_coloredPartition_turan_le_of_heimNeuhauserConjecture`.
- ``, ``:
  `Papers.arxiv_2108_00191.eval_dArcaisTuranDelta_zero_right_nonneg`,
  `Papers.arxiv_2108_00191.dArcaisTuranLargestRoot_six_four_lt_three`.
- ``, ``, ``:
  `Papers.arxiv_2108_00191.dArcaisLeftSum`, `Papers.arxiv_2108_00191.dArcaisRightTerm`,
  `Papers.arxiv_2108_00191.dArcaisRightSum`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_eq_mul_add`,
  `Papers.arxiv_2108_00191.neg_mul_eval_dArcais_mul_one_add_log_lt_dArcaisLeftSum`.
- ``, ``: `Papers.arxiv_2108_00191.dArcais_four`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOno_one_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOno_two_two`,
  `Papers.arxiv_2108_00191.two_mul_sq_mul_one_add_log_lt_sum_three_pow`,
  `Papers.arxiv_2108_00191.eval_dArcais_seven_lt_two_mul_sq_mul_one_add_log_eight`,
  `Papers.arxiv_2108_00191.two_mul_sq_mul_one_add_log_lt_eval_dArcais_of_nine_le`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_pos_of_three_lt`,
  `Papers.arxiv_2108_00191.eval_dArcais_add_lt_mul_of_three_lt`.
- Section 3.3: `Papers.arxiv_2108_00191.dArcaisBessenrodtOno_two_one`,
  `Papers.arxiv_2108_00191.dArcaisBessenrodtOno_three_one`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_one_one_nine_fifths`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_one_nine_fifths`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_three_one_nine_fifths`,
  `Papers.arxiv_2108_00191.monotoneOn_eval_dArcaisBessenrodtOno_one_one`,
  `Papers.arxiv_2108_00191.monotoneOn_eval_dArcaisBessenrodtOno_two_one`,
  `Papers.arxiv_2108_00191.monotoneOn_eval_dArcaisBessenrodtOno_three_one`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_one_pos_of_two_lt`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_three_one_pos_of_two_lt`,
  `Papers.arxiv_2108_00191.eval_dArcaisBessenrodtOno_two_two_pos_of_nine_fifths_le`.

## Formalization Notes

All proposition, conjecture-boundary, and colored-partition statements in this module hold verbatim
as stated in `arXiv:2108.00191v1`. In the proof of the Section 3.1 proposition (`main.tex` lines
610–615), the inline remark that Eq. `` is positive for `a ≥ 8` requires `a ≥ 9`
(since `a = 8` evaluates `P_7(x)` rather than `P_8(3) = 810`; see
`eval_dArcais_seven_lt_two_mul_sq_mul_one_add_log_eight` and
`two_mul_sq_mul_one_add_log_lt_eval_dArcais_of_nine_le`), while Eq. `` (`a ≥ 12`) and
`eval_dArcaisBessenrodtOno_pos_of_three_lt` hold verbatim.
-/

public section

open scoped Nat

namespace Papers.arxiv_2108_00191

open Polynomial Combinatorics

/-! ### Section 1: General D'Arcais `L + R` Recurrence Decomposition -/

/-- The **left recurrence sum** `L(a, b, x)` in the Euler--D'Arcais decomposition
`(dArcaisBessenrodtOno ℝ a b).eval x = x * (L(a, b, x) + R(a, b, x))`. -/
noncomputable def dArcaisLeftSum (a b : ℕ) (x : ℝ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 b,
    ((ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ)) * (dArcais ℝ (b - k)).eval x

/-- Definitional unfolding of `dArcaisLeftSum`. -/
theorem dArcaisLeftSum_def (a b : ℕ) (x : ℝ) :
    dArcaisLeftSum a b x = -∑ k ∈ Finset.Icc 1 b,
      ((ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ)) *
        (dArcais ℝ (b - k)).eval x := by rfl

/-- At `b = 0`, `dArcaisLeftSum a 0 x = 0`. -/
@[simp, grind =]
theorem dArcaisLeftSum_zero_right (a : ℕ) (x : ℝ) : dArcaisLeftSum a 0 x = 0 := by
  simp [dArcaisLeftSum_def]

/-- The `k`-th summand `f_k(a, b, x)` of the **right recurrence sum** in the Euler--D'Arcais
decomposition. -/
noncomputable def dArcaisRightTerm (a b k : ℕ) (x : ℝ) : ℝ :=
  (ArithmeticFunction.sigma 1 k : ℝ) *
    ((dArcais ℝ (a - k)).eval x * (dArcais ℝ b).eval x / (a : ℝ) -
      (dArcais ℝ (a + b - k)).eval x / ((a + b : ℕ) : ℝ))

/-- Definitional unfolding of `dArcaisRightTerm`. -/
theorem dArcaisRightTerm_def (a b k : ℕ) (x : ℝ) :
    dArcaisRightTerm a b k x = (ArithmeticFunction.sigma 1 k : ℝ) *
      ((dArcais ℝ (a - k)).eval x * (dArcais ℝ b).eval x / (a : ℝ) -
        (dArcais ℝ (a + b - k)).eval x / ((a + b : ℕ) : ℝ)) := by rfl

/-- At `k = 0`, `dArcaisRightTerm a b 0 x = 0`. -/
@[simp, grind =]
theorem dArcaisRightTerm_zero (a b : ℕ) (x : ℝ) : dArcaisRightTerm a b 0 x = 0 := by
  simp [dArcaisRightTerm_def]

/-- The **right recurrence sum** `R(a, b, x) = ∑ k ∈ Finset.Icc 1 a, dArcaisRightTerm a b k x` in
the Euler--D'Arcais decomposition of `(dArcaisBessenrodtOno ℝ a b).eval x`. -/
noncomputable def dArcaisRightSum (a b : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 a, dArcaisRightTerm a b k x

/-- Definitional unfolding of `dArcaisRightSum`. -/
theorem dArcaisRightSum_def (a b : ℕ) (x : ℝ) :
    dArcaisRightSum a b x = ∑ k ∈ Finset.Icc 1 a, dArcaisRightTerm a b k x := by rfl

/-- At `a = 0`, `dArcaisRightSum 0 b x = 0`. -/
@[simp, grind =]
theorem dArcaisRightSum_zero_left (b : ℕ) (x : ℝ) : dArcaisRightSum 0 b x = 0 := by
  simp [dArcaisRightSum_def]

/-- For `1 ≤ a`, `1 ≤ b`, and every `x : ℝ`, `(dArcaisBessenrodtOno ℝ a b).eval x` factors as
`x * (dArcaisLeftSum a b x + dArcaisRightSum a b x)`. -/
theorem eval_dArcaisBessenrodtOno_eq_mul_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℝ) :
    (dArcaisBessenrodtOno ℝ a b).eval x = x * (dArcaisLeftSum a b x + dArcaisRightSum a b x) := by
  rw [eval_dArcaisBessenrodtOno, eval_dArcais_of_one_le ha x,
    eval_dArcais_of_one_le (by omega : 1 ≤ a + b) x]
  have hsplit : Finset.Icc 1 (a + b) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (a + b) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    rw [Finset.mem_Icc] at h1 h2; omega)]
  have hshift : (∑ k ∈ Finset.Icc (a + 1) (a + b),
        (ArithmeticFunction.sigma 1 k : ℝ) * (dArcais ℝ (a + b - k)).eval x) =
      ∑ j ∈ Finset.Icc 1 b,
        (ArithmeticFunction.sigma 1 (j + a) : ℝ) * (dArcais ℝ (b - j)).eval x := by
    refine Finset.sum_bij (fun k _ ↦ k - a) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ _ ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · rw [Finset.mem_Icc] at hj; exact ⟨j + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hk
      rw [show k - a + a = k by omega, show a + b - k = b - (k - a) by omega]
  rw [hshift, dArcaisLeftSum_def, dArcaisRightSum_def]
  simp only [dArcaisRightTerm_def]
  rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  have hsum : ∑ k ∈ Finset.Icc 1 a,
        (x / (a : ℝ) * ((ArithmeticFunction.sigma 1 k : ℝ) * (dArcais ℝ (a - k)).eval x) *
            (dArcais ℝ b).eval x - x / ((a + b : ℕ) : ℝ) *
            ((ArithmeticFunction.sigma 1 k : ℝ) * (dArcais ℝ (a + b - k)).eval x)) =
      x * ∑ k ∈ Finset.Icc 1 a, (ArithmeticFunction.sigma 1 k : ℝ) *
        ((dArcais ℝ (a - k)).eval x * (dArcais ℝ b).eval x / (a : ℝ) -
          (dArcais ℝ (a + b - k)).eval x / ((a + b : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hleft : ∑ j ∈ Finset.Icc 1 b, x / ((a + b : ℕ) : ℝ) *
        ((ArithmeticFunction.sigma 1 (j + a) : ℝ) * (dArcais ℝ (b - j)).eval x) =
      x * ∑ j ∈ Finset.Icc 1 b, (ArithmeticFunction.sigma 1 (j + a) : ℝ) / ((a + b : ℕ) : ℝ) *
        (dArcais ℝ (b - j)).eval x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Strict logarithmic lower bound on `dArcaisLeftSum`: for `1 ≤ a`, `1 ≤ b`, and `1 ≤ x`,
`-(b : ℝ) * (dArcais ℝ b).eval x * (1 + Real.log (a + b)) < dArcaisLeftSum a b x`. -/
theorem neg_mul_eval_dArcais_mul_one_add_log_lt_dArcaisLeftSum {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 1 ≤ x) :
    -(b : ℝ) * (dArcais ℝ b).eval x * (1 + Real.log ((a + b : ℕ) : ℝ)) < dArcaisLeftSum a b x := by
  have hab_pos : 0 < a + b := by omega
  have hx_pos : 0 < x := by linarith
  have hlt : ∑ k ∈ Finset.Icc 1 b,
        ((ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ)) *
          (dArcais ℝ (b - k)).eval x <
      ∑ _k ∈ Finset.Icc 1 b, (dArcais ℝ b).eval x * (1 + Real.log ((a + b : ℕ) : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hb) fun k hk ↦ ?_
    have hk_bds := Finset.mem_Icc.mp hk
    have hka_pos : 0 < k + a := by omega
    have hsig := ArithmeticFunction.sigma_one_lt_mul_one_add_log (by omega : 1 < k + a)
    have hlog_le : Real.log ((k + a : ℕ) : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + a ≤ a + b))
    have hlog_pos : 0 < 1 + Real.log ((a + b : ℕ) : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + b) : (1 : ℝ) ≤ (a + b : ℕ))]
    have hka_le : ((k + a : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + a ≤ a + b)
    have hdiv_lt : (ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ) <
        1 + Real.log ((a + b : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : ((k + a : ℕ) : ℝ) * (1 + Real.log ((k + a : ℕ) : ℝ)) ≤
          ((k + a : ℕ) : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hsig.trans_le (h1.trans (by nlinarith))
    exact (mul_lt_mul_of_pos_right hdiv_lt (eval_dArcais_pos hx_pos (b - k))).trans_le
      (by nlinarith [monotone_eval_dArcais_of_one_le hx (by omega : b - k ≤ b)])
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul] at hlt
  rw [dArcaisLeftSum_def]; linarith

/-! ### Section 2: Low-Index Closed Forms, Monotonicity, and Evaluations -/

/-- Closed form of the `4`-th D'Arcais polynomial over any characteristic-zero field `K`:
`P_4(X) = (1 / 24) X (X^3 + 18 X^2 + 59 X + 42)`. -/
theorem dArcais_four (K : Type*) [Field K] [CharZero K] :
    dArcais K 4 = C (1 / 24 : K) * X * (X ^ 3 + C 18 * X ^ 2 + C 59 * X + C 42) := by
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have hs4 : ArithmeticFunction.sigma 1 4 = 7 := by decide
  rw [dArcais_of_one_le K (by decide : 1 ≤ 4), show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), ArithmeticFunction.sigma_one, hs2, hs3, hs4,
    Nat.reduceSub, dArcais_three, dArcais_two, dArcais_one, dArcais_zero, Nat.cast_one,
    Nat.cast_ofNat, map_one, one_mul, mul_one, map_ofNat]
  have h1 : C (1 / 4 : K) * C (1 / 6 : K) = C (1 / 24 : K) := by rw [← C_mul]; congr 1; norm_num
  have h2 : C (1 / 4 : K) * C (1 / 2 : K) = 3 * C (1 / 24 : K) := by
    rw [← map_ofNat C, ← C_mul, ← C_mul]; congr 1; norm_num
  have h3 : C (1 / 4 : K) = 6 * C (1 / 24 : K) := by
    rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  linear_combination X ^ 2 * (X ^ 2 + 9 * X + 8) * h1 + 3 * X ^ 2 * (X + 3) * h2 +
    X * (4 * X + 7) * h3

/-- Closed form of `dArcaisBessenrodtOno K 1 1`: `P_{1, 1}(X) = (1 / 2) X (X - 3)`. -/
theorem dArcaisBessenrodtOno_one_one (K : Type*) [Field K] [CharZero K] :
    dArcaisBessenrodtOno K 1 1 = C (1 / 2 : K) * X * (X - C 3) := by
  rw [dArcaisBessenrodtOno_def, show 1 + 1 = 2 from rfl, dArcais_one, dArcais_two]
  have h : (1 : K[X]) = 2 * C (1 / 2 : K) := by
    rw [← map_one C, ← map_ofNat C, ← C_mul]; congr 1; norm_num
  simp only [map_ofNat]; linear_combination X ^ 2 * h

/-- Closed form of `dArcaisBessenrodtOno K 2 1`: `P_{2, 1}(X) = (1 / 3) X^3 - (4 / 3) X`. -/
theorem dArcaisBessenrodtOno_two_one (K : Type*) [Field K] [CharZero K] :
    dArcaisBessenrodtOno K 2 1 = C (1 / 3 : K) * X ^ 3 - C (4 / 3 : K) * X := by
  rw [dArcaisBessenrodtOno_def, show 2 + 1 = 3 from rfl, dArcais_two, dArcais_one, dArcais_three]
  have h1 : C (1 / 2 : K) = 3 * C (1 / 6 : K) := by rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  have h2 : C (1 / 3 : K) = 2 * C (1 / 6 : K) := by rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  have h3 : C (4 / 3 : K) = 8 * C (1 / 6 : K) := by rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  simp only [map_ofNat, h1, h2, h3]; ring

/-- Closed form of `dArcaisBessenrodtOno K 3 1`:
`P_{3, 1}(X) = (1 / 8) X^4 + (3 / 4) X^3 - (9 / 8) X^2 - (7 / 4) X`. -/
theorem dArcaisBessenrodtOno_three_one (K : Type*) [Field K] [CharZero K] :
    dArcaisBessenrodtOno K 3 1 =
      C (1 / 8 : K) * X ^ 4 + C (3 / 4 : K) * X ^ 3 - C (9 / 8 : K) * X ^ 2 -
        C (7 / 4 : K) * X := by
  rw [dArcaisBessenrodtOno_def, show 3 + 1 = 4 from rfl, dArcais_three, dArcais_one, dArcais_four]
  have h0 : C (1 / 6 : K) = 4 * C (1 / 24 : K) := by rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  have h1 : C (1 / 8 : K) = 3 * C (1 / 24 : K) := by rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  have h2 : C (3 / 4 : K) = 18 * C (1 / 24 : K) := by
    rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  have h3 : C (9 / 8 : K) = 27 * C (1 / 24 : K) := by
    rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  have h4 : C (7 / 4 : K) = 42 * C (1 / 24 : K) := by
    rw [← map_ofNat C, ← C_mul]; congr 1; norm_num
  simp only [map_ofNat, h0, h1, h2, h3, h4]; ring

/-- Closed form of `dArcaisBessenrodtOno K 2 2`:
`P_{2, 2}(X) = (1 / 24) X (5 X^3 + 18 X^2 - 5 X - 42)`. -/
theorem dArcaisBessenrodtOno_two_two (K : Type*) [Field K] [CharZero K] :
    dArcaisBessenrodtOno K 2 2 =
      C (1 / 24 : K) * X * (C 5 * X ^ 3 + C 18 * X ^ 2 - C 5 * X - C 42) := by
  rw [dArcaisBessenrodtOno_def, show 2 + 2 = 4 from rfl, dArcais_two, dArcais_four]
  have h : C (1 / 2 : K) * C (1 / 2 : K) = 6 * C (1 / 24 : K) := by
    rw [← map_ofNat C, ← C_mul, ← C_mul]; congr 1; norm_num
  simp only [map_ofNat]; linear_combination X ^ 2 * (X + 3) ^ 2 * h

/-- Exact evaluation `(dArcaisBessenrodtOno ℝ 1 1).eval (9 / 5) = -27 / 25`. -/
theorem eval_dArcaisBessenrodtOno_one_one_nine_fifths :
    (dArcaisBessenrodtOno ℝ 1 1).eval (9 / 5) = -27 / 25 := by
  rw [dArcaisBessenrodtOno_one_one]; simp only [eval_mul, eval_C, eval_X, eval_sub]; norm_num

/-- Exact evaluation `(dArcaisBessenrodtOno ℝ 2 1).eval (9 / 5) = -57 / 125`. -/
theorem eval_dArcaisBessenrodtOno_two_one_nine_fifths :
    (dArcaisBessenrodtOno ℝ 2 1).eval (9 / 5) = -57 / 125 := by
  rw [dArcaisBessenrodtOno_two_one]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; norm_num

/-- Exact evaluation `(dArcaisBessenrodtOno ℝ 3 1).eval (9 / 5) = -693 / 625`. -/
theorem eval_dArcaisBessenrodtOno_three_one_nine_fifths :
    (dArcaisBessenrodtOno ℝ 3 1).eval (9 / 5) = -693 / 625 := by
  rw [dArcaisBessenrodtOno_three_one]
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]; norm_num

/-- The function `x ↦ (dArcaisBessenrodtOno ℝ 1 1).eval x` is monotone nondecreasing on
`Set.Ici (9 / 5)`. -/
theorem monotoneOn_eval_dArcaisBessenrodtOno_one_one :
    MonotoneOn (fun x : ℝ ↦ (dArcaisBessenrodtOno ℝ 1 1).eval x) (Set.Ici (9 / 5)) := by
  intro x hx y hy hxy
  dsimp only
  rw [dArcaisBessenrodtOno_one_one]; simp only [eval_mul, eval_C, eval_X, eval_sub]
  rw [Set.mem_Ici] at hx hy
  suffices h0 : 0 ≤ (1 / 2 : ℝ) * y * (y - 3) - (1 / 2 : ℝ) * x * (x - 3) by linarith
  rw [show (1 / 2 : ℝ) * y * (y - 3) - (1 / 2 : ℝ) * x * (x - 3) =
      (y - x) * ((x + y - 3) / 2) by ring]
  exact mul_nonneg (by linarith) (by linarith)

/-- The function `x ↦ (dArcaisBessenrodtOno ℝ 2 1).eval x` is monotone nondecreasing on
`Set.Ici (9 / 5)`. -/
theorem monotoneOn_eval_dArcaisBessenrodtOno_two_one :
    MonotoneOn (fun x : ℝ ↦ (dArcaisBessenrodtOno ℝ 2 1).eval x) (Set.Ici (9 / 5)) := by
  intro x hx y hy hxy
  dsimp only
  rw [dArcaisBessenrodtOno_two_one]; simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rw [Set.mem_Ici] at hx hy
  suffices h0 : 0 ≤ ((1 / 3 : ℝ) * y ^ 3 - (4 / 3 : ℝ) * y) -
      ((1 / 3 : ℝ) * x ^ 3 - (4 / 3 : ℝ) * x) by linarith
  rw [show ((1 / 3 : ℝ) * y ^ 3 - (4 / 3 : ℝ) * y) - ((1 / 3 : ℝ) * x ^ 3 - (4 / 3 : ℝ) * x) =
      (y - x) * ((x ^ 2 + x * y + y ^ 2 - 4) / 3) by ring]
  exact mul_nonneg (by linarith) (by nlinarith)

/-- The function `x ↦ (dArcaisBessenrodtOno ℝ 3 1).eval x` is monotone nondecreasing on
`Set.Ici (9 / 5)`. -/
theorem monotoneOn_eval_dArcaisBessenrodtOno_three_one :
    MonotoneOn (fun x : ℝ ↦ (dArcaisBessenrodtOno ℝ 3 1).eval x) (Set.Ici (9 / 5)) := by
  intro x hx y hy hxy
  dsimp only
  rw [dArcaisBessenrodtOno_three_one]; simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow,
    eval_X]
  rw [Set.mem_Ici] at hx hy
  let u : ℝ := x - 9 / 5
  let v : ℝ := y - 9 / 5
  have hu : 0 ≤ u := sub_nonneg.mpr hx
  have hv : 0 ≤ v := sub_nonneg.mpr hy
  suffices h0 : 0 ≤ ((1 / 8 : ℝ) * y ^ 4 + (3 / 4 : ℝ) * y ^ 3 - (9 / 8 : ℝ) * y ^ 2 -
      (7 / 4 : ℝ) * y) - ((1 / 8 : ℝ) * x ^ 4 + (3 / 4 : ℝ) * x ^ 3 - (9 / 8 : ℝ) * x ^ 2 -
      (7 / 4 : ℝ) * x) by linarith
  rw [show ((1 / 8 : ℝ) * y ^ 4 + (3 / 4 : ℝ) * y ^ 3 - (9 / 8 : ℝ) * y ^ 2 - (7 / 4 : ℝ) * y) -
      ((1 / 8 : ℝ) * x ^ 4 + (3 / 4 : ℝ) * x ^ 3 - (9 / 8 : ℝ) * x ^ 2 - (7 / 4 : ℝ) * x) =
      (v - u) * (2203 / 500 + 1071 / 200 * (u + v) + 33 / 20 * (u ^ 2 + u * v + v ^ 2) +
        1 / 8 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)) by dsimp [u, v]; ring]
  exact mul_nonneg (by dsimp [u, v]; linarith) (by positivity)

/-- For every real `x > 2`, `(dArcaisBessenrodtOno ℝ 2 1).eval x > 0`. -/
theorem eval_dArcaisBessenrodtOno_two_one_pos_of_two_lt {x : ℝ} (hx : 2 < x) :
    0 < (dArcaisBessenrodtOno ℝ 2 1).eval x := by
  rw [dArcaisBessenrodtOno_two_one]; simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rw [show (1 / 3 : ℝ) * x ^ 3 - (4 / 3 : ℝ) * x = (1 / 3 : ℝ) * x * (x - 2) * (x + 2) by ring]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)

/-- For every real `x > 2`, `(dArcaisBessenrodtOno ℝ 3 1).eval x > 0`. -/
theorem eval_dArcaisBessenrodtOno_three_one_pos_of_two_lt {x : ℝ} (hx : 2 < x) :
    0 < (dArcaisBessenrodtOno ℝ 3 1).eval x := by
  rw [dArcaisBessenrodtOno_three_one]
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [show (1 / 8 : ℝ) * x ^ 4 + (3 / 4 : ℝ) * x ^ 3 - (9 / 8 : ℝ) * x ^ 2 - (7 / 4 : ℝ) * x =
      (1 / 8 : ℝ) * x * (x - 2) * (x + 1) * (x + 7) by ring]
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
    (by linarith)) (by linarith)

/-- For every real `x ≥ 9 / 5`, `(dArcaisBessenrodtOno ℝ 2 2).eval x > 0`. -/
theorem eval_dArcaisBessenrodtOno_two_two_pos_of_nine_fifths_le {x : ℝ} (hx : 9 / 5 ≤ x) :
    0 < (dArcaisBessenrodtOno ℝ 2 2).eval x := by
  rw [dArcaisBessenrodtOno_two_two]
  simp only [eval_mul, eval_C, eval_X, eval_sub, eval_add, eval_pow]
  let t : ℝ := x - 9 / 5
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have hx0 : 0 < x := by linarith
  rw [show (5 : ℝ) * x ^ 3 + 18 * x ^ 2 - 5 * x - 42 =
      5 * t ^ 3 + 45 * t ^ 2 + (542 / 5) * t + 912 / 25 by dsimp [t]; ring]
  positivity

/-! ### Section 3: Shifted-Polynomial Engine at `x_0 = 3` and Positivity for `x > 3` -/

private lemma one_add_log_24_lt : 1 + Real.log 24 < 43 / 10 := by
  have hexp1 : (173 / 100 : ℝ) < Real.exp (11 / 20) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (11 / 20 : ℝ)) (by positivity) 5
    have hnum : (173 / 100 : ℝ) < ∑ i ∈ Finset.range 5, (11 / 20 : ℝ) ^ i / (i ! : ℝ) := by
      norm_num [Finset.sum_range_succ]
    exact hnum.trans_le hsum
  have hexp6 : (24 : ℝ) < Real.exp (33 / 10) := by
    calc (24 : ℝ) < (173 / 100 : ℝ) ^ 6 := by norm_num
      _ < Real.exp (11 / 20) ^ 6 := pow_lt_pow_left₀ hexp1 (by positivity) (by omega)
      _ = Real.exp (33 / 10) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
  linarith [(Real.log_lt_iff_lt_exp (by positivity)).mpr hexp6]

private lemma cast_choose_eq_descFac_div (n k : ℕ) :
    (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k ! : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n k)
  push_cast at h
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hfac]; linarith

/-- For every integer `a ≥ 12`, `2 * a ^ 2 * (1 + log (2 * a))` is strictly dominated by the
$6$-term binomial lower bound `∑ l ∈ Icc 1 6, ((a - 2).choose (l - 1)) / l! * 3 ^ l`. -/
theorem two_mul_sq_mul_one_add_log_lt_sum_three_pow {a : ℕ} (ha : 12 ≤ a) :
    2 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      ∑ l ∈ Finset.Icc 1 6, ((a - 2).choose (l - 1) : ℝ) / (l ! : ℝ) * (3 : ℝ) ^ l := by
  let t : ℝ := (a : ℝ) - 12
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast ha)
  have ha_eq : (a : ℝ) = t + 12 := by dsimp [t]; ring
  have hlog_bound : 1 + Real.log (2 * (a : ℝ)) < 43 / 10 + t / 12 := by
    have hpos : 0 < 1 + t / 12 := by positivity
    rw [show 2 * (a : ℝ) = 24 * (1 + t / 12) by linarith, Real.log_mul (by positivity) hpos.ne']
    linarith [Real.log_le_sub_one_of_pos hpos, one_add_log_24_lt]
  have ha0 : 0 < a := by omega
  have hlhs : 2 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      2 * (t + 12) ^ 2 * (43 / 10 + t / 12) := by
    rw [← ha_eq]; exact mul_lt_mul_of_pos_left hlog_bound (by positivity)
  have hsum_eq : (∑ l ∈ Finset.Icc 1 6, ((a - 2).choose (l - 1) : ℝ) / (l ! : ℝ) * (3 : ℝ) ^ l) =
      2 * (t + 12) ^ 2 * (43 / 10 + t / 12) + (195 / 2 + 32139 / 100 * t + 5337 / 64 * t ^ 2 +
        3311 / 384 * t ^ 3 + 27 / 64 * t ^ 4 + 27 / 3200 * t ^ 5) := by
    rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
      Finset.sum_pair (by decide : (5 : ℕ) ≠ 6), Nat.reduceSub, cast_choose_eq_descFac_div,
      Nat.descFactorial_zero, Nat.descFactorial_succ, Nat.sub_zero, Nat.sub_sub]
    have hc : ∀ k ≤ 6, ((a - k : ℕ) : ℝ) = t + (12 - k : ℝ) := fun k hk ↦ by
      rw [Nat.cast_sub (by omega : k ≤ a)]; linarith
    push_cast
    rw [hc 2 (by omega), hc 3 (by omega), hc 4 (by omega), hc 5 (by omega), hc 6 (by omega)]
    norm_num [Nat.factorial]; ring
  rw [hsum_eq]
  linarith [show 0 < 195 / 2 + 32139 / 100 * t + 5337 / 64 * t ^ 2 + 3311 / 384 * t ^ 3 +
      27 / 64 * t ^ 4 + 27 / 3200 * t ^ 5 by positivity]

private def evalList : List ℕ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, u => (c : ℝ) + u * evalList cs u

private lemma evalList_nonneg (p : List ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ evalList p u := by
  induction p with
  | nil => simp [evalList]
  | cons _ _ ih => rw [evalList]; exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hu ih)

private def polyAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

private lemma evalList_polyAdd (p q : List ℕ) (u : ℝ) :
    evalList (polyAdd p q) u = evalList p u + evalList q u := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalList]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, evalList]
    | cons b bs => simp only [polyAdd, evalList, ih, Nat.cast_add]; ring

private def polyScale (c : ℕ) (p : List ℕ) : List ℕ := p.map (c * ·)

private lemma evalList_polyScale (c : ℕ) (p : List ℕ) (u : ℝ) :
    evalList (polyScale c p) u = (c : ℝ) * evalList p u := by
  induction p with
  | nil => simp [polyScale, evalList]
  | cons a as ih =>
    rw [polyScale, List.map_cons, evalList, evalList, ← polyScale, ih, Nat.cast_mul]; ring

private def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

private lemma evalList_polyMul (p q : List ℕ) (u : ℝ) :
    evalList (polyMul p q) u = evalList p u * evalList q u := by
  induction p with
  | nil => simp [polyMul, evalList]
  | cons a as ih =>
    simp only [polyMul, evalList_polyAdd, evalList_polyScale, evalList, ih, Nat.cast_zero, zero_add]
    ring

private def mulThreeAddU (p : List ℕ) : List ℕ := polyAdd (polyScale 3 p) (0 :: p)

private lemma evalList_mulThreeAddU (p : List ℕ) (u : ℝ) :
    evalList (mulThreeAddU p) u = (3 + u) * evalList p u := by
  simp only [mulThreeAddU, evalList_polyAdd, evalList_polyScale, evalList, Nat.cast_ofNat,
    Nat.cast_zero, zero_add]; ring

private def polyLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: as, [] => Nat.beq a 0 && polyLe as []
  | a :: as, b :: bs => Nat.ble a b && polyLe as bs

private lemma evalList_le_of_polyLe {p q : List ℕ} (h : polyLe p q = true) {u : ℝ} (hu : 0 ≤ u) :
    evalList p u ≤ evalList q u := by
  induction p generalizing q with
  | nil => rw [evalList]; exact evalList_nonneg q hu
  | cons a as ih =>
    cases q with
    | nil =>
      rw [polyLe, Bool.and_eq_true, Nat.beq_eq] at h
      have hle : evalList as u ≤ 0 := by simpa [evalList] using ih h.2
      simp only [evalList, h.1, Nat.cast_zero, zero_add]; nlinarith [evalList_nonneg as hu]
    | cons b bs =>
      rw [polyLe, Bool.and_eq_true, Nat.ble_eq] at h
      have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h.1
      rw [evalList, evalList]; nlinarith [ih h.2]

private def polyLtZero : List ℕ → List ℕ → Bool
  | a₀ :: as, b₀ :: bs => Nat.ble (a₀ + 1) b₀ && polyLe as bs
  | _, _ => false

private lemma evalList_lt_of_polyLtZero {p q : List ℕ} (h : polyLtZero p q = true) {u : ℝ}
    (hu : 0 ≤ u) : evalList p u < evalList q u := by
  cases p with
  | nil => cases h
  | cons a₀ as =>
    cases q with
    | nil => cases h
    | cons b₀ bs =>
      rw [polyLtZero, Bool.and_eq_true, Nat.ble_eq] at h
      have hab : (a₀ : ℝ) < (b₀ : ℝ) := by exact_mod_cast h.1
      rw [evalList, evalList]; nlinarith [evalList_le_of_polyLe h.2 hu]

private def polyLtOne : List ℕ → List ℕ → Bool
  | a₀ :: as, b₀ :: bs => Nat.ble a₀ b₀ && polyLtZero as bs
  | _, _ => false

private lemma evalList_lt_of_polyLtOne {p q : List ℕ} (h : polyLtOne p q = true) {u : ℝ}
    (hu : 0 < u) : evalList p u < evalList q u := by
  cases p with
  | nil => cases h
  | cons a₀ as =>
    cases q with
    | nil => cases h
    | cons b₀ bs =>
      rw [polyLtOne, Bool.and_eq_true, Nat.ble_eq] at h
      have h0 : (a₀ : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast h.1
      rw [evalList, evalList]
      linarith [mul_lt_mul_of_pos_left (evalList_lt_of_polyLtZero h.2 hu.le) hu]

private def shiftedTable22 : List (List ℕ) := [
  [1], [3, 1], [18, 9, 1], [132, 89, 18, 1], [1224, 990, 275, 30, 1], [12960, 12294, 4275, 665, 45,
  1], [159120, 169332, 69544, 13845, 1375, 63, 1], [2162160, 2557512, 1202586, 287539, 37170, 2548,
  84, 1], [32659200, 42072048, 22114476, 6123852, 964369, 87192, 4354, 108, 1], [536699520,
  747431856, 432492660, 135213560, 24914295, 2774793, 184590, 6990, 135, 1], [9580032000,
  14270260320, 8972820936, 3110792100, 652725170, 85815765, 7092813, 360450, 10680, 165, 1],
  [183577363200, 290972580480, 197024449248, 74722681836, 17507678760, 2640458645, 259513254,
  16493763, 659340, 15675, 198, 1], [3768784588800, 6312253104000, 4566061752768, 1874614666584,
  483346567396, 81908302410, 9292060679, 706406382, 35494503, 1142790, 22253, 234, 1],
  [82252717747200, 145033436839680, 111405857296032, 49097859163704, 13773288883068, 2582166135406,
  330920681091, 29188407677, 1762491159, 71598813, 1893177, 30719, 273, 1], [1904235414681600,
  3518533771441920, 2854589392491264, 1341244162243440, 405678831601680, 83131466418000,
  11841813631648, 1185350211045, 83396556815, 4086347265, 136723587, 3018015, 41405, 315, 1],
  [46528361687808000, 89822234027232000, 76640543865610560, 38173995848381184, 12357544754263800,
  2741412736446020, 428607049260390, 47881517566883, 3837780782550, 219862381310, 8898579690,
  249089932, 4654650, 54670, 360, 1], [1197243882971136000, 2406842232776755200,
  2151462231063187200, 1130582810869276032, 389316430902810384, 92768192488695360,
  15759327205785800, 1939364844561144, 174086848482833, 11398239790080, 540882871100, 18356026416,
  435671782, 6975360, 70900, 408, 1], [32325584840220672000, 67513855015585843200,
  63024977619547096320, 34799113027475390592, 12681335783548468656, 3224724452100504144,
  590355908948234520, 79197686731951424, 7856121114760347, 577775849306513, 31417865493300,
  1252919754476, 36116345538, 735303142, 10192860, 90508, 459, 1], [914060491593080832000,
  1978423750039435776000, 1923140829040705820160, 1111774578790475939328, 426877663715474721696,
  115208930685232729872, 22574918710329804064, 3273371199030133656, 354995122643338242,
  28930056902201169, 1771452826193193, 81128974587804, 2753020463128, 68164465446, 1202553582,
  14566212, 113934, 513, 1], [26994264231723909120000, 60436216872834608332800,
  61023264337952886113280, 36822867751241458972416, 14840501275444427444160,
  4231172363986217396880, 882314885618542208640, 137303907422402978776, 16137210506210171820,
  1441394705609063985, 98029060273737450, 5066095419358701, 197780949986880, 5773109824690,
  123991050060, 1912490106, 20407140, 141645, 570, 1], [831198538191540879360000,
  1921186508122861185024000, 2010454925866572635596800, 1262862598860227747520000,
  532475725852148720340096, 159733399035040868757600, 35273850179808713606640,
  5856060846340559549520, 740449631399631802336, 71842680238994162550, 5367014616013940955,
  308679845353222590, 13622326148075541, 458131604849100, 11612957531470, 218234827260, 2966452026,
  28086750, 174135, 630, 1], [26628394696126273290240000, 63441590383861013237760000,
  68671669933870546552934400, 44796201645634283622320640, 19703361116883289724540928,
  6197275702056723158812896, 1443169548353523781961520, 254300450459154541326080,
  34379676522002820676248, 3596444213507632589686, 292445954330099484915, 18510567417610977345,
  910654974555329913, 34670306296493441, 1013775987846510, 22505358294010, 372925582218,
  4498973976, 38042655, 211925, 693, 1], [886229613823532551372800000,
  2173036765820695223758848000, 2428661191540493361966796800, 1641736665039423230090081280,
  751356842135239903056139008, 247023598285905336828846144, 60439041530433114291743616,
  11254145746213161858916080, 1618237357063504152771488, 181364397234043841688684,
  15930941645385614203576, 1099546190918236066005, 59628104744303886063, 2534351417145468459,
  83992728149785301, 2152968625520130, 42173731697878, 620493057954, 6686000706, 50786505, 255563,
  759, 1]]

private def sigmaLoop (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => sigmaLoop m d + cond (Nat.beq (m % (d + 1)) 0) (d + 1) 0

private lemma sigmaLoop_eq (m k : ℕ) :
    sigmaLoop m k = ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ m), d := by
  induction k with
  | zero => simp [sigmaLoop]
  | succ k ih =>
    rw [sigmaLoop, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.filter_insert]
    cases h : Nat.beq (m % (k + 1)) 0
    · rw [ite_eq_right fun hdvd ↦ by
        rw [Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)] at h; cases h]; simp
    · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)),
        Finset.sum_insert (by simp), add_comm]; rfl

private lemma sigmaLoop_self {m : ℕ} (hm : 1 ≤ m) :
    sigmaLoop m m = ArithmeticFunction.sigma 1 m := by
  rw [sigmaLoop_eq, ArithmeticFunction.sigma_apply]
  refine Finset.sum_congr ?_ fun d _ ↦ (pow_one d).symm
  ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  exact ⟨fun ⟨_, hdm⟩ ↦ ⟨hdm, by omega⟩,
    fun ⟨hdm, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), Nat.le_of_dvd (by omega) hdm⟩, hdm⟩⟩

private def shiftedRecLoop (tbl : List (List ℕ)) (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => polyAdd (shiftedRecLoop tbl n k)
      (polyScale ((n - 1).descFactorial k * sigmaLoop (k + 1) (k + 1))
        (tbl.getD (n - (k + 1)) []))

private lemma evalList_shiftedRecLoop (tbl : List (List ℕ)) (n m : ℕ) (u : ℝ) :
    evalList (shiftedRecLoop tbl n m) u = ∑ k ∈ Finset.Icc 1 m,
      (((n - 1).descFactorial (k - 1) * ArithmeticFunction.sigma 1 k : ℕ) : ℝ) *
        evalList (tbl.getD (n - k) []) u := by
  induction m with
  | zero => simp [shiftedRecLoop, evalList]
  | succ k ih =>
    rw [shiftedRecLoop, evalList_polyAdd, evalList_polyScale, ih, sigmaLoop_self (Nat.succ_pos k),
      show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.add_sub_cancel, add_comm]

private def checkShiftedTable (tbl : List (List ℕ)) : ℕ → Bool
  | 0 => tbl.getD 0 [] == [1]
  | n + 1 => (tbl.getD (n + 1) [] == mulThreeAddU (shiftedRecLoop tbl (n + 1) (n + 1))) &&
      checkShiftedTable tbl n

private lemma checkShiftedTable_22 : checkShiftedTable shiftedTable22 22 = true := rfl

private lemma checkShiftedTable_at {tbl : List (List ℕ)} {N : ℕ}
    (h : checkShiftedTable tbl N = true) :
    tbl.getD 0 [] = [1] ∧
      ∀ n, 1 ≤ n → n ≤ N → tbl.getD n [] = mulThreeAddU (shiftedRecLoop tbl n n) := by
  induction N with
  | zero => exact ⟨beq_iff_eq.mp h, fun _ _ _ ↦ by omega⟩
  | succ k ih =>
    rw [checkShiftedTable, Bool.and_eq_true] at h
    obtain ⟨h0, hstep⟩ := ih h.2
    exact ⟨h0, fun n hn1 hn ↦ (eq_or_lt_of_le hn).elim (fun hEq ↦ hEq ▸ beq_iff_eq.mp h.1)
      (fun _ ↦ hstep n hn1 (by omega))⟩

private lemma descFactorial_mul_factorial_sub {m j : ℕ} (hj : j ≤ m) :
    m.descFactorial j * (m - j)! = m ! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j !), mul_assoc,
    ← mul_assoc (m.choose j), Nat.choose_mul_factorial_mul_factorial hj]

private lemma evalList_shiftedTable22 {n : ℕ} (hn : n ≤ 22) (u : ℝ) :
    evalList (shiftedTable22.getD n []) u = (n ! : ℝ) * (dArcais ℝ n).eval (3 + u) := by
  obtain ⟨h0, hstep⟩ := checkShiftedTable_at checkShiftedTable_22
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hnpos
    · rw [h0]; simp [evalList]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hstep (m + 1) (Nat.succ_pos m) hn, evalList_mulThreeAddU, evalList_shiftedRecLoop]
      have hsum : (∑ k ∈ Finset.Icc 1 (m + 1),
            (((m + 1 - 1).descFactorial (k - 1) * ArithmeticFunction.sigma 1 k : ℕ) : ℝ) *
              evalList (shiftedTable22.getD (m + 1 - k) []) u) =
          (m ! : ℝ) * ∑ k ∈ Finset.Icc 1 (m + 1),
            (ArithmeticFunction.sigma 1 k : ℝ) * (dArcais ℝ (m + 1 - k)).eval (3 + u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_bds := Finset.mem_Icc.mp hk
        rw [ih (m + 1 - k) (by omega) (by omega), Nat.add_sub_cancel]
        have hfacR : ((m.descFactorial (k - 1) : ℝ)) * (((m + 1 - k)! : ℝ)) = (m ! : ℝ) := by
          exact_mod_cast (show m + 1 - k = m - (k - 1) by omega) ▸
            descFactorial_mul_factorial_sub (by omega : k - 1 ≤ m)
        push_cast
        linear_combination (ArithmeticFunction.sigma 1 k : ℝ) *
          (dArcais ℝ (m + 1 - k)).eval (3 + u) * hfacR
      rw [hsum, mul_left_comm (3 + u), ← mul_eval_dArcais_eq_sum_Icc (m + 1) (3 + u),
        Nat.factorial_succ]
      push_cast; ring

private lemma evalList_le_sum (p : List ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    evalList p u ≤ (p.sum : ℝ) := by
  induction p with
  | nil => simp [evalList]
  | cons c cs ih =>
    rw [evalList, List.sum_cons, Nat.cast_add]
    nlinarith [evalList_nonneg cs hu0]

/-- Sharpness of `9 ≤ a` in `two_mul_sq_mul_one_add_log_lt_eval_dArcais_of_nine_le`: at `a = 8`
and `x = 301 / 100 > 3`,
`(dArcais ℝ (8 - 1)).eval (301 / 100) < 2 * 8 ^ 2 * (1 + log (8 + 8))`. -/
theorem eval_dArcais_seven_lt_two_mul_sq_mul_one_add_log_eight :
    (dArcais ℝ (8 - 1)).eval (301 / 100) <
      2 * (8 : ℝ) ^ 2 * (1 + Real.log ((8 + 8 : ℕ) : ℝ)) := by
  have hev := evalList_shiftedTable22 (n := 7) (by omega) (1 / 100)
  rw [show (3 : ℝ) + 1 / 100 = 301 / 100 by norm_num] at hev
  have hhead : shiftedTable22.getD 7 [] =
      2162160 :: [2557512, 1202586, 287539, 37170, 2548, 84, 1] := rfl
  have htail : evalList [2557512, 1202586, 287539, 37170, 2548, 84, 1] (1 / 100) ≤ 4087440 := by
    refine (evalList_le_sum _ (by norm_num) (by norm_num)).trans_eq ?_
    norm_num
  have hub : (7 ! : ℝ) * (dArcais ℝ 7).eval (301 / 100) ≤ 2162160 + (1 / 100) * 4087440 := by
    rw [← hev, hhead, evalList]
    nlinarith
  have hp7 : (dArcais ℝ (8 - 1)).eval (301 / 100) < 438 := by
    rw [show 8 - 1 = 7 from rfl]
    norm_num [Nat.factorial] at hub
    linarith
  have hexp_inv : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have hexp_step : Real.exp (1 / 10) ≤ 10 / 9 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos (1 / 10)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hexp_pow : Real.exp (26 / 10) < ((8 + 8 : ℕ) : ℝ) := by
    calc Real.exp (26 / 10) = Real.exp (1 / 10) ^ 26 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ (10 / 9 : ℝ) ^ 26 := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_step 26
      _ < ((8 + 8 : ℕ) : ℝ) := by norm_num
  have hlog : 26 / 10 < Real.log ((8 + 8 : ℕ) : ℝ) :=
    Real.log_exp (26 / 10 : ℝ) ▸ Real.log_lt_log (Real.exp_pos _) hexp_pow
  norm_num at hp7 hlog ⊢
  linarith

/-- For every integer `a ≥ 9` and every real `x ≥ 3`,
`2 * a ^ 2 * (1 + log (2 * a)) < (dArcais ℝ (a - 1)).eval x`. -/
theorem two_mul_sq_mul_one_add_log_lt_eval_dArcais_of_nine_le {a : ℕ} {x : ℝ} (ha : 9 ≤ a)
    (hx : 3 ≤ x) :
    2 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) < (dArcais ℝ (a - 1)).eval x := by
  refine lt_of_lt_of_le ?_ ((strictMonoOn_eval_dArcais (by omega : 1 ≤ a - 1)).monotoneOn
    (by positivity : (0 : ℝ) ≤ 3) (by linarith : (0 : ℝ) ≤ x) hx)
  by_cases ha12 : 12 ≤ a
  · have hbin := sum_Icc_choose_div_factorial_mul_pow_le_eval_dArcais
      (n := a - 1) (by omega) 6 (x := 3) (by positivity)
    rw [show a - 1 - 1 = a - 2 by omega] at hbin
    exact (two_mul_sq_mul_one_add_log_lt_sum_three_pow ha12).trans_le hbin
  · have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
      have hnum : (27 / 10 : ℝ) < ∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i ! : ℝ) := by
        norm_num [Finset.sum_range_succ]
      exact hnum.trans_le hsum
    rcases eq_or_lt_of_le ha with rfl | ha10
    · have hp8 : (dArcais ℝ (9 - 1)).eval 3 = 810 := by
        have hev := evalList_shiftedTable22 (n := 8) (by omega) 0
        have hhead : (shiftedTable22.getD 8 []).headD 0 = 32659200 := rfl
        have h0 : evalList (shiftedTable22.getD 8 []) 0 =
            ((shiftedTable22.getD 8 []).headD 0 : ℝ) := by
          cases shiftedTable22.getD 8 [] <;> simp [evalList]
        rw [h0, hhead, add_zero] at hev
        norm_num [Nat.factorial] at hev
        rw [show 9 - 1 = 8 from rfl]
        linarith
      have hexp3 : 2 * (9 : ℝ) < Real.exp 3 := by
        calc (2 * (9 : ℝ)) < (27 / 10 : ℝ) ^ 3 := by norm_num
          _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ hexp1 (by positivity) (by omega)
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hlog : Real.log (2 * (9 : ℝ)) < 3 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp3
      rw [hp8]
      norm_num at hlog ⊢
      linarith
    · have hp9 : (dArcais ℝ 9).eval 3 = 1479 := by
        have hev := evalList_shiftedTable22 (n := 9) (by omega) 0
        have hhead : (shiftedTable22.getD 9 []).headD 0 = 536699520 := rfl
        have h0 : evalList (shiftedTable22.getD 9 []) 0 =
            ((shiftedTable22.getD 9 []).headD 0 : ℝ) := by
          cases shiftedTable22.getD 9 [] <;> simp [evalList]
        rw [h0, hhead, add_zero] at hev
        norm_num [Nat.factorial] at hev
        linarith
      have ha11 : (a : ℝ) ≤ 11 := by exact_mod_cast (by omega : a ≤ 11)
      have hexp4 : 2 * (a : ℝ) < Real.exp 4 := by
        calc 2 * (a : ℝ) ≤ 22 := by linarith
          _ < (27 / 10 : ℝ) ^ 4 := by norm_num
          _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ hexp1 (by positivity) (by omega)
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hlog : Real.log (2 * (a : ℝ)) < 4 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp4
      have hmono := monotone_eval_dArcais_of_one_le (x := (3 : ℝ)) (by norm_num)
        (by omega : 9 ≤ a - 1)
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hsq : (a : ℝ) ^ 2 ≤ 121 := by nlinarith
      nlinarith

private def checkShiftedPair (tbl : List (List ℕ)) (a b : ℕ) : Bool :=
  polyLtOne (polyScale (a ! * b !) (tbl.getD (a + b) []))
    (polyScale ((a + b)!) (polyMul (tbl.getD a []) (tbl.getD b [])))

private def checkShiftedRow (tbl : List (List ℕ)) (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => checkShiftedPair tbl a (b + 1) && checkShiftedRow tbl a b

private def checkShiftedGrid (tbl : List (List ℕ)) : ℕ → Bool
  | 0 => true
  | a + 1 => checkShiftedRow tbl (a + 1) (a + 1) && checkShiftedGrid tbl a

private lemma checkShiftedGrid_11 : checkShiftedGrid shiftedTable22 11 = true := rfl

private lemma checkShiftedRow_sound {tbl : List (List ℕ)} {a B b : ℕ}
    (hrow : checkShiftedRow tbl a B = true) (hb1 : 1 ≤ b) (hbB : b ≤ B) :
    checkShiftedPair tbl a b = true := by
  induction B with
  | zero => omega
  | succ k ih =>
    rw [checkShiftedRow, Bool.and_eq_true] at hrow
    exact (eq_or_lt_of_le hbB).elim (fun h ↦ h ▸ hrow.1) (fun _ ↦ ih hrow.2 (by omega))

private lemma checkShiftedGrid_sound {tbl : List (List ℕ)} {A a b : ℕ}
    (hgrid : checkShiftedGrid tbl A = true) (hb1 : 1 ≤ b) (hba : b ≤ a) (haA : a ≤ A) :
    checkShiftedPair tbl a b = true := by
  induction A with
  | zero => omega
  | succ k ih =>
    rw [checkShiftedGrid, Bool.and_eq_true] at hgrid
    exact (eq_or_lt_of_le haA).elim (fun h ↦ h ▸ checkShiftedRow_sound hgrid.1 hb1 (h ▸ hba))
      (fun _ ↦ ih hgrid.2 (by omega))

private lemma eval_dArcaisBessenrodtOno_pos_of_three_lt_of_le_11 {a b : ℕ} {x : ℝ}
    (hb : 1 ≤ b) (hba : b ≤ a) (ha : a ≤ 11) (hx : 3 < x) :
    0 < (dArcaisBessenrodtOno ℝ a b).eval x := by
  have hpair := checkShiftedGrid_sound checkShiftedGrid_11 hb hba ha
  let u : ℝ := x - 3
  have hu : 0 < u := sub_pos.mpr hx
  have hlt := evalList_lt_of_polyLtOne hpair hu
  rw [evalList_polyScale, evalList_polyScale, evalList_polyMul,
    evalList_shiftedTable22 (by omega : a + b ≤ 22) u,
    evalList_shiftedTable22 (by omega : a ≤ 22) u,
    evalList_shiftedTable22 (by omega : b ≤ 22) u] at hlt
  push_cast at hlt
  have hfac_pos : 0 < (a ! : ℝ) * (b ! : ℝ) * ((a + b)! : ℝ) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr a.factorial_pos) (Nat.cast_pos.mpr b.factorial_pos))
      (Nat.cast_pos.mpr (a + b).factorial_pos)
  have hlt' : ((a ! : ℝ) * (b ! : ℝ) * ((a + b)! : ℝ)) * (dArcais ℝ (a + b)).eval (3 + u) <
      ((a ! : ℝ) * (b ! : ℝ) * ((a + b)! : ℝ)) *
        ((dArcais ℝ a).eval (3 + u) * (dArcais ℝ b).eval (3 + u)) := by linarith
  rw [eval_dArcaisBessenrodtOno, show x = 3 + u by dsimp [u]; ring, sub_pos]
  exact lt_of_mul_lt_mul_left hlt' hfac_pos.le

private lemma dArcaisRightTerm_one_gt {a b : ℕ} {x : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a)
    (hx : 0 < x)
    (ih : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
      0 < (dArcaisBessenrodtOno ℝ a' b').eval x) :
    (b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x <
      dArcaisRightTerm a b 1 x := by
  have hih := ih (a - 1) b (by omega) hb (by omega)
  rw [eval_dArcaisBessenrodtOno, sub_pos, show a - 1 + b = a + b - 1 by omega] at hih
  rw [dArcaisRightTerm_def, ArithmeticFunction.sigma_one, Nat.cast_one, one_mul]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have hprod_pos : 0 < (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x :=
    mul_pos (eval_dArcais_pos hx _) (eval_dArcais_pos hx _)
  have hdiv := div_lt_div_of_pos_right hih hab_pos
  have hident : (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x / (a : ℝ) -
        (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x / ((a + b : ℕ) : ℝ) =
      (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x *
        ((b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ))) := by
    push_cast; field_simp [ha_pos.ne', hab_pos.ne']; ring
  have hab_le : (a : ℝ) * ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by
    nlinarith [show ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) by exact_mod_cast (by omega : a + b ≤ 2 * a)]
  have hle := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg b) (mul_pos ha_pos hab_pos) hab_le) hprod_pos.le
  linarith [show (b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x =
      (dArcais ℝ (a - 1)).eval x * (dArcais ℝ b).eval x * ((b : ℝ) / (2 * (a : ℝ) ^ 2)) by ring]

private lemma dArcaisRightTerm_nonneg_of_two_le {a b k : ℕ} {x : ℝ} (hb : 1 ≤ b)
    (hk2 : 2 ≤ k) (hka : k ≤ a) (hx : 0 ≤ x)
    (ih : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
      0 < (dArcaisBessenrodtOno ℝ a' b').eval x) :
    0 ≤ dArcaisRightTerm a b k x := by
  have ha0 : 0 < a := by omega
  rw [dArcaisRightTerm_def]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  rcases eq_or_lt_of_le hka with rfl | hlt
  · rw [Nat.sub_self, show k + b - k = b by omega, dArcais_zero, eval_one, one_mul, sub_nonneg]
    exact div_le_div_of_nonneg_left (eval_dArcais_nonneg hx b) (by positivity)
      (by exact_mod_cast (by omega : k ≤ k + b))
  · have hlt_div : (dArcais ℝ (a + b - k)).eval x / ((a + b : ℕ) : ℝ) ≤
        (dArcais ℝ (a + b - k)).eval x / (a : ℝ) :=
      div_le_div_of_nonneg_left (eval_dArcais_nonneg hx _) (by positivity)
        (by exact_mod_cast (by omega : a ≤ a + b))
    have hih := (ih (a - k) b (by omega) hb (by omega)).le
    rw [eval_dArcaisBessenrodtOno, show a - k + b = a + b - k by omega, sub_nonneg] at hih
    linarith [div_le_div_of_nonneg_right hih (by positivity : (0 : ℝ) ≤ (a : ℝ))]

/-- For all integers `a ≥ 1` and `b ≥ 1` and every real `x > 3`,
`(dArcaisBessenrodtOno ℝ a b).eval x > 0`. -/
theorem eval_dArcaisBessenrodtOno_pos_of_three_lt {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 3 < x) :
    0 < (dArcaisBessenrodtOno ℝ a b).eval x := by
  suffices hsum : ∀ n : ℕ, ∀ a b : ℕ, a + b = n → 1 ≤ a → 1 ≤ b →
      0 < (dArcaisBessenrodtOno ℝ a b).eval x from hsum (a + b) a b rfl ha hb
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hEq ha hb
    wlog hba : b ≤ a generalizing a b
    · rw [dArcaisBessenrodtOno_comm]; exact this b a (by omega) hb ha (by omega)
    by_cases ha11 : a ≤ 11
    · exact eval_dArcaisBessenrodtOno_pos_of_three_lt_of_le_11 hb hba ha11 hx
    · have ha12 : 12 ≤ a := by omega
      have ha0 : 0 < a := by omega
      have hab0 : 0 < a + b := by omega
      have hx_pos : 0 < x := by linarith
      have ih' : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' + b' < a + b →
          0 < (dArcaisBessenrodtOno ℝ a' b').eval x := fun a' b' ha' hb' _ ↦
        ih (a' + b') (by omega) a' b' rfl ha' hb'
      rw [eval_dArcaisBessenrodtOno_eq_mul_add ha hb x]
      refine mul_pos hx_pos ?_
      rw [dArcaisRightSum_def, show Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hL := neg_mul_eval_dArcais_mul_one_add_log_lt_dArcaisLeftSum ha hb (by linarith)
      have hR1 := dArcaisRightTerm_one_gt (by omega) hb hba hx_pos ih'
      have hR2 : 0 ≤ ∑ k ∈ Finset.Icc 2 a, dArcaisRightTerm a b k x :=
        Finset.sum_nonneg fun k hk ↦ dArcaisRightTerm_nonneg_of_two_le hb
          (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hx_pos.le ih'
      have hlog_le : Real.log ((a + b : ℕ) : ℝ) ≤ Real.log (2 * (a : ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + b ≤ 2 * a))
      have hbin := sum_Icc_choose_div_factorial_mul_pow_le_eval_dArcais
        (n := a - 1) (by omega) 6 (x := 3) (by positivity)
      rw [show a - 1 - 1 = a - 2 by omega] at hbin
      have hmono_x : (dArcais ℝ (a - 1)).eval 3 < (dArcais ℝ (a - 1)).eval x :=
        strictMonoOn_eval_dArcais (by omega : 1 ≤ a - 1) (by norm_num : (0 : ℝ) ≤ 3) hx_pos.le hx
      have hdom : 2 * (a : ℝ) ^ 2 * (1 + Real.log ((a + b : ℕ) : ℝ)) <
          (dArcais ℝ (a - 1)).eval x :=
        ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_lt
          (two_mul_sq_mul_one_add_log_lt_sum_three_pow ha12)).trans (hbin.trans_lt hmono_x)
      have hbPb_pos : 0 < (b : ℝ) * (dArcais ℝ b).eval x :=
        mul_pos (by positivity) (eval_dArcais_pos hx_pos b)
      have ha_sq_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      have hident : (b : ℝ) * (dArcais ℝ b).eval x / (2 * (a : ℝ) ^ 2) *
            ((dArcais ℝ (a - 1)).eval x -
              2 * (a : ℝ) ^ 2 * (1 + Real.log ((a + b : ℕ) : ℝ))) =
          -(b : ℝ) * (dArcais ℝ b).eval x * (1 + Real.log ((a + b : ℕ) : ℝ)) +
            (b : ℝ) / (2 * (a : ℝ) ^ 2) * (dArcais ℝ (a - 1)).eval x *
              (dArcais ℝ b).eval x := by field_simp [ha_sq_pos.ne']; ring
      linarith [mul_pos (div_pos hbPb_pos (by positivity : (0 : ℝ) < 2 * (a : ℝ) ^ 2))
        (sub_pos.mpr hdom)]

/-- Strict log-superadditivity of the D'Arcais polynomials on `(3, ∞)`: for all integers
`a ≥ 1` and `b ≥ 1` and every real `x > 3`,
`(dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x`. -/
theorem eval_dArcais_add_lt_mul_of_three_lt {a b : ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 3 < x) :
    (dArcais ℝ (a + b)).eval x < (dArcais ℝ a).eval x * (dArcais ℝ b).eval x := by
  have h := eval_dArcaisBessenrodtOno_pos_of_three_lt ha hb hx
  rwa [eval_dArcaisBessenrodtOno, sub_pos] at h

/-! ### Section 4: Turán Boundary Clauses and Colored-Partition Consequences -/

private lemma eval_nonneg_of_pos_of_gt (p : ℝ[X]) {x₀ : ℝ}
    (h : ∀ y : ℝ, x₀ < y → 0 < p.eval y) : 0 ≤ p.eval x₀ := by
  by_contra! hneg
  let q : ℝ[X] := p.comp (C x₀ + X)
  have hq0 : q.coeff 0 < 0 := by simpa [q, coeff_zero_eq_eval_zero] using hneg
  let M : ℝ := ∑ i ∈ Finset.Icc 1 q.natDegree, |q.coeff i|
  have hM_pos : 0 < M + 1 := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    zero_lt_one
  let u : ℝ := min (1 / 2) ((-q.coeff 0) / (2 * (M + 1)))
  have hu_pos : 0 < u := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hu_bound : u * (M + 1) ≤ (-q.coeff 0) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  have heval : q.eval u = q.coeff 0 + ∑ i ∈ Finset.Icc 1 q.natDegree, q.coeff i * u ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos q.natDegree), pow_zero,
      mul_one, show Finset.Ico 1 (q.natDegree + 1) = Finset.Icc 1 q.natDegree from rfl]
  have htail : ∑ i ∈ Finset.Icc 1 q.natDegree, q.coeff i * u ^ i ≤ u * M := by
    dsimp [M]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hpow : u ^ i ≤ u := by
      simpa using pow_le_pow_of_le_one hu_pos.le ((min_le_left _ _).trans (by norm_num))
        (Finset.mem_Icc.mp hi).1
    exact ((mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hu_pos.le _)).trans
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))).trans_eq (mul_comm _ _)
  linarith [show 0 < q.eval u by simpa [q] using h (x₀ + u) (by linarith)]

/-- For every integer `a ≥ 1` and every real `x ≥ 3`, `(dArcaisTuranDelta ℝ a 0).eval x ≥ 0`. -/
theorem eval_dArcaisTuranDelta_zero_right_nonneg {a : ℕ} {x : ℝ} (ha : 1 ≤ a) (hx : 3 ≤ x) :
    0 ≤ (dArcaisTuranDelta ℝ a 0).eval x := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp
  · have heq : ∀ y : ℝ,
        (dArcaisTuranDelta ℝ a 0).eval y = (dArcaisBessenrodtOno ℝ (a - 1) 1).eval y := fun y ↦ by
      rw [eval_dArcaisTuranDelta, eval_dArcaisBessenrodtOno, Nat.zero_add, dArcais_zero, eval_one,
        mul_one, show a - 1 + 1 = a by omega]
    rw [heq]
    rcases eq_or_lt_of_le hx with rfl | hx3
    · exact eval_nonneg_of_pos_of_gt _ fun _ hy ↦
        eval_dArcaisBessenrodtOno_pos_of_three_lt (by omega) le_rfl hy
    · exact (eval_dArcaisBessenrodtOno_pos_of_three_lt (by omega) le_rfl hx3).le

private lemma checkTuranSixFour_true :
    polyLtZero
      (polyScale 5 (polyMul (shiftedTable22.getD 6 []) (shiftedTable22.getD 4 [])))
      (polyScale 6 (polyMul (shiftedTable22.getD 5 []) (shiftedTable22.getD 5 []))) = true := rfl

private lemma eval_dArcaisTuranDelta_six_four_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    0 < (dArcaisTuranDelta ℝ 6 4).eval x := by
  let u : ℝ := x - 3
  have hlt := evalList_lt_of_polyLtZero checkTuranSixFour_true (sub_nonneg.mpr hx)
  rw [evalList_polyScale, evalList_polyScale, evalList_polyMul, evalList_polyMul,
    evalList_shiftedTable22 (by omega : 6 ≤ 22) u,
    evalList_shiftedTable22 (by omega : 4 ≤ 22) u,
    evalList_shiftedTable22 (by omega : 5 ≤ 22) u] at hlt
  norm_num [Nat.factorial] at hlt
  rw [eval_dArcaisTuranDelta, show 6 - 1 = 5 from rfl, show 4 + 1 = 5 from rfl,
    show x = 3 + u by dsimp [u]; ring]; linarith

/-- The largest real root $x_{6, 4}$ of `dArcaisTuranDelta ℝ 6 4` satisfies `x_{6, 4} < 3`. -/
theorem dArcaisTuranLargestRoot_six_four_lt_three : dArcaisTuranLargestRoot 6 4 < 3 := by
  by_contra! hge
  linarith [eval_dArcaisTuranDelta_six_four_pos_of_three_le hge,
    eval_dArcaisTuranDelta_largestRoot (by omega : 4 + 1 < 6)]

/-- For every integer color count `k ≥ 3`, the `k`-colored partition numbers at `(6, 4)` satisfy
the strict Turán inequality `p_k(6) * p_k(4) < p_k(5) * p_k(5)`. -/
theorem weightedPartitionCount_six_four_lt {k : ℕ} (hk : 3 ≤ k) :
    weightedPartitionCount (fun _ ↦ k) 6 *
        weightedPartitionCount (fun _ ↦ k) 4 <
      weightedPartitionCount (fun _ ↦ k) 5 *
        weightedPartitionCount (fun _ ↦ k) 5 := by
  have hlt : dArcaisTuranLargestRoot 6 4 < (k : ℝ) :=
    dArcaisTuranLargestRoot_six_four_lt_three.trans_le (by exact_mod_cast hk)
  have hpos := eval_dArcaisTuranDelta_pos_of_largestRoot_lt (by omega : 4 + 1 < 6) hlt
  rw [eval_dArcaisTuranDelta, show 6 - 1 = 5 from rfl, show 4 + 1 = 5 from rfl,
    eval_natCast_dArcais, eval_natCast_dArcais, eval_natCast_dArcais, sub_pos] at hpos
  exact_mod_cast hpos

/-- At `k = 2` colors and `(n, m) = (6, 4)`, the Turán inequality reverses strictly:
`p_2(5) * p_2(5) < p_2(6) * p_2(4)`. -/
theorem weightedPartitionCount_two_six_four_gt :
    weightedPartitionCount (fun _ ↦ 2) 5 *
        weightedPartitionCount (fun _ ↦ 2) 5 <
      weightedPartitionCount (fun _ ↦ 2) 6 *
        weightedPartitionCount (fun _ ↦ 2) 4 := by
  rw [← weightedPartitionCompute_eq, ← weightedPartitionCompute_eq,
    ← weightedPartitionCompute_eq]
  decide

/-- Assuming `HeimNeuhauserConjecture`, for all integers `1 ≤ m < n` and `k ≥ 2` with
`(k, n, m) ≠ (2, 6, 4)`, the `k`-colored partition numbers satisfy
`p_k(n) * p_k(m) ≤ p_k(n - 1) * p_k(m + 1)`. -/
theorem weightedPartitionCount_turan_le_of_heimNeuhauserConjecture
    (h : HeimNeuhauserConjecture) {n m k : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hk : 2 ≤ k)
    (hne : (k, n, m) ≠ (2, 6, 4)) :
    weightedPartitionCount (fun _ ↦ k) n *
        weightedPartitionCount (fun _ ↦ k) m ≤
      weightedPartitionCount (fun _ ↦ k) (n - 1) *
        weightedPartitionCount (fun _ ↦ k) (m + 1) := by
  by_cases hnm : (n, m) = (6, 4)
  · injection hnm with hn6 hm4; subst hn6 hm4
    have hk2 : k ≠ 2 := fun hk2 ↦ hne (by rw [hk2])
    exact (weightedPartitionCount_six_four_lt (by omega : 3 ≤ k)).le
  · exact h.weightedPartitionCount_mul_le hm hmn hnm hk

/-- Assuming `HeimNeuhauserConjecture`, for all integers `1 ≤ m < n` and `k ≥ 2` with
`(k, n, m) ≠ (2, 6, 4)`, the cardinalities of `Combinatorics.ColoredPartition (fun _ ↦ k)` satisfy
`|CP_k(n)| * |CP_k(m)| ≤ |CP_k(n - 1)| * |CP_k(m + 1)|`. -/
theorem card_coloredPartition_turan_le_of_heimNeuhauserConjecture
    (h : HeimNeuhauserConjecture) {n m k : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hk : 2 ≤ k)
    (hne : (k, n, m) ≠ (2, 6, 4)) :
    Fintype.card (ColoredPartition (fun _ ↦ k) n) *
        Fintype.card (ColoredPartition (fun _ ↦ k) m) ≤
      Fintype.card (ColoredPartition (fun _ ↦ k) (n - 1)) *
        Fintype.card (ColoredPartition (fun _ ↦ k) (m + 1)) := by
  simp only [card_coloredPartition]
  exact weightedPartitionCount_turan_le_of_heimNeuhauserConjecture h hm hmn hk hne

end Papers.arxiv_2108_00191
