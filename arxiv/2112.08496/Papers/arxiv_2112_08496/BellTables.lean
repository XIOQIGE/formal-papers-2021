module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.BellIdentities

/-!
# Closed-Form Bell and Inverse-Derivative Tables (`Tables I–II`, `Example 2`)

This module evaluates the closed-form entries of the multinomial block polynomials
`invDerivBlockPoly` ($R_{j,i}$), inverse-derivative coefficients `invDerivCoeff` ($r_j[s]$),
and low-order Bell transformation matrices $\mathfrak{B}_1[s]$ and $\mathfrak{B}_3[s]$.

## Main declarations

- `Papers.arxiv_2112_08496.invDerivBlockPoly_tableI`: closed-form Table I evaluations of
  $R_{j, i}$ for $0 \le i \le j \le 4$.
- `Papers.arxiv_2112_08496.invDerivCoeff_tableII`: closed-form Table II evaluations of
  $r_j[s]$ for $1 \le j \le 5$.
- `Papers.arxiv_2112_08496.bellTransform_one` and
  `Papers.arxiv_2112_08496.bellTransform_three`: explicit matrix and vector evaluations for
  Example 2 (`\eqref{eq:ex:2-1}`–`\eqref{eq:ex:2-2}`) and Example 3.

## Source correspondence

Formalizes Section II.C Example 2 (`\label{ex:2}`, `\eqref{eq:ex:2-1}`–`\eqref{eq:ex:2-2}`),
Table I, and Table II of
`root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

Table I (`\label{table:A1}`, entry $j = 2, i = 2$) and Table II (`\label{table:A2}`, entry
$r_3[s]$) omit the factor of $3$ multiplying $(s^{(2)})^2$. Here `invDerivBlockPoly_tableI` and
`invDerivCoeff_tableII` prove the exact values $R_{2,2} = 3 s_2^2$ and
$r_3[s] = -s_3 / s_1^4 + 3 s_2^2 / s_1^5$. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Finset Matrix

/-! ### Explicit evaluations for Tables I–II and Example 2 (`Section II.C`) -/

section ConcreteTables

private lemma bellShift_col0_eval {R : Type*} [Field R] [CharZero R] (s : ℕ → R) :
    ∀ n : ℕ, Combinatorics.incompleteBellPoly (n + 1) 0 (bellShift s) = 0 :=
  fun n ↦ Combinatorics.incompleteBellPoly_succ_zero n (bellShift s)

private lemma bellShift_col1_eval {R : Type*} [Field R] [CharZero R] (s : ℕ → R) :
    Combinatorics.incompleteBellPoly 0 1 (bellShift s) = 0 ∧
    Combinatorics.incompleteBellPoly 1 1 (bellShift s) = 0 ∧
    Combinatorics.incompleteBellPoly 2 1 (bellShift s) = s 2 ∧
    Combinatorics.incompleteBellPoly 3 1 (bellShift s) = s 3 ∧
    Combinatorics.incompleteBellPoly 4 1 (bellShift s) = s 4 ∧
    Combinatorics.incompleteBellPoly 5 1 (bellShift s) = s 5 ∧
    Combinatorics.incompleteBellPoly 6 1 (bellShift s) = s 6 := by
  refine ⟨Combinatorics.incompleteBellPoly_zero_succ 0 _,
    by rw [Combinatorics.incompleteBellPoly_one le_rfl, bellShift_one], ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Combinatorics.incompleteBellPoly_one (by decide), bellShift_of_two_le s (by decide)]

private lemma bellShift_col2_eval {R : Type*} [Field R] [CharZero R] (s : ℕ → R) :
    Combinatorics.incompleteBellPoly 0 2 (bellShift s) = 0 ∧
    Combinatorics.incompleteBellPoly 1 2 (bellShift s) = 0 ∧
    Combinatorics.incompleteBellPoly 2 2 (bellShift s) = 0 ∧
    Combinatorics.incompleteBellPoly 3 2 (bellShift s) = 0 ∧
    Combinatorics.incompleteBellPoly 4 2 (bellShift s) = 3 * s 2 ^ 2 ∧
    Combinatorics.incompleteBellPoly 5 2 (bellShift s) = 10 * s 2 * s 3 ∧
    Combinatorics.incompleteBellPoly 6 2 (bellShift s) = 15 * s 2 * s 4 + 10 * s 3 ^ 2 := by
  have c1 := bellShift_col1_eval s
  have h42 : Combinatorics.incompleteBellPoly 4 2 (bellShift s) = 3 * s 2 ^ 2 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ 3 1 (bellShift s),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, bellShift_one, bellShift_of_two_le s (by decide)]
    norm_num [Nat.choose]; ring
  have h52 : Combinatorics.incompleteBellPoly 5 2 (bellShift s) = 10 * s 2 * s 3 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ 4 1 (bellShift s),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, bellShift_one,
      bellShift_of_two_le s (by decide), bellShift_of_two_le s (by decide)]
    norm_num [Nat.choose]; ring
  have h62 : Combinatorics.incompleteBellPoly 6 2 (bellShift s) =
      15 * s 2 * s 4 + 10 * s 3 ^ 2 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ 5 1 (bellShift s),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2.1, bellShift_one,
      bellShift_of_two_le s (by decide), bellShift_of_two_le s (by decide),
      bellShift_of_two_le s (by decide)]
    norm_num [Nat.choose]; ring
  refine ⟨Combinatorics.incompleteBellPoly_zero_succ 1 _,
    Combinatorics.incompleteBellPoly_eq_zero_of_lt (by decide) _,
    by rw [Combinatorics.incompleteBellPoly_two_two, bellShift_one, zero_pow (by decide)],
    by rw [Combinatorics.incompleteBellPoly_three_two, bellShift_one, mul_zero, zero_mul],
    h42, h52, h62⟩

/-- Closed-form evaluations of `invDerivBlockPoly` ($R_{j, i}$) matching Table I for $0 \le i
\le j \le 4$, including $R_{2,2} = 3 s_2^2$. -/
theorem invDerivBlockPoly_tableI {R : Type*} [Field R] [CharZero R] (s : ℕ → R) :
    invDerivBlockPoly 0 0 s = 1 ∧
    invDerivBlockPoly 1 0 s = 0 ∧
    invDerivBlockPoly 1 1 s = s 2 ∧
    invDerivBlockPoly 2 0 s = 0 ∧
    invDerivBlockPoly 2 1 s = s 3 ∧
    invDerivBlockPoly 2 2 s = 3 * s 2 ^ 2 ∧
    invDerivBlockPoly 3 0 s = 0 ∧
    invDerivBlockPoly 3 1 s = s 4 ∧
    invDerivBlockPoly 3 2 s = 10 * s 2 * s 3 ∧
    invDerivBlockPoly 3 3 s = 15 * s 2 ^ 3 ∧
    invDerivBlockPoly 4 0 s = 0 ∧
    invDerivBlockPoly 4 1 s = s 5 ∧
    invDerivBlockPoly 4 2 s = 15 * s 2 * s 4 + 10 * s 3 ^ 2 ∧
    invDerivBlockPoly 4 3 s = 105 * s 2 ^ 2 * s 3 ∧
    invDerivBlockPoly 4 4 s = 105 * s 2 ^ 4 := by
  simp only [invDerivBlockPoly_eq_incompleteBellPoly]
  have c1 := bellShift_col1_eval s
  have c2 := bellShift_col2_eval s
  have h43 : Combinatorics.incompleteBellPoly 4 3 (bellShift s) = 0 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ 3 2 (bellShift s),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, bellShift_one]
    ring
  have h53 : Combinatorics.incompleteBellPoly 5 3 (bellShift s) = 0 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ 4 2 (bellShift s),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, bellShift_one]
    ring
  have h63 : Combinatorics.incompleteBellPoly 6 3 (bellShift s) = 15 * s 2 ^ 3 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ 5 2 (bellShift s),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2.1, bellShift_one,
      bellShift_of_two_le s (by decide)]
    norm_num [Nat.choose]; ring
  have h73 : Combinatorics.incompleteBellPoly 7 3 (bellShift s) = 105 * s 2 ^ 2 * s 3 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ 6 2 (bellShift s),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2.1, c2.2.2.2.2.2.2,
      bellShift_one, bellShift_of_two_le s (by decide), bellShift_of_two_le s (by decide)]
    norm_num [Nat.choose]; ring
  have h84 : Combinatorics.incompleteBellPoly 8 4 (bellShift s) = 105 * s 2 ^ 4 := by
    rw [Combinatorics.incompleteBellPoly_succ_succ 7 3 (bellShift s),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [Combinatorics.incompleteBellPoly_zero_succ 2 _,
      Combinatorics.incompleteBellPoly_eq_zero_of_lt (by decide : 1 < 3) _,
      Combinatorics.incompleteBellPoly_eq_zero_of_lt (by decide : 2 < 3) _,
      Combinatorics.incompleteBellPoly_self 3 _, bellShift_one, zero_pow (by decide),
      h43, h53, h63, h73, bellShift_of_two_le s (by decide)]
    norm_num [Nat.choose]; ring
  exact ⟨Combinatorics.incompleteBellPoly_zero_zero _,
    bellShift_col0_eval s 0, c1.2.2.1,
    bellShift_col0_eval s 1, c1.2.2.2.1, c2.2.2.2.2.1,
    bellShift_col0_eval s 2, c1.2.2.2.2.1, c2.2.2.2.2.2.1, h63,
    bellShift_col0_eval s 3, c1.2.2.2.2.2.1, c2.2.2.2.2.2.2, h73, h84⟩

/-- Closed-form evaluations of `invDerivCoeff` ($r_1[s], \dots, r_5[s]$) matching Table II for
any sequence $s$ with $s_1 \ne 0$, including the repaired formula
$r_3[s] = -s_3 / s_1^4 + 3 s_2^2 / s_1^5$. -/
theorem invDerivCoeff_tableII {R : Type*} [Field R] [CharZero R]
    (s : ℕ → R) (hs1 : s 1 ≠ 0) :
    invDerivCoeff 1 s = 1 / s 1 ∧
    invDerivCoeff 2 s = -s 2 / s 1 ^ 3 ∧
    invDerivCoeff 3 s = -s 3 / s 1 ^ 4 + 3 * s 2 ^ 2 / s 1 ^ 5 ∧
    invDerivCoeff 4 s = -s 4 / s 1 ^ 5 + 10 * s 2 * s 3 / s 1 ^ 6 - 15 * s 2 ^ 3 / s 1 ^ 7 ∧
    invDerivCoeff 5 s =
      -s 5 / s 1 ^ 6 + (15 * s 2 * s 4 + 10 * s 3 ^ 2) / s 1 ^ 7 -
        105 * s 2 ^ 2 * s 3 / s 1 ^ 8 + 105 * s 2 ^ 4 / s 1 ^ 9 := by
  have ht := invDerivBlockPoly_tableI s
  have hs0 : s 1 ≠ 0 := hs1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [invDerivCoeff_def, Finset.range_one, Finset.sum_singleton, ht.1, div_eq_mul_inv]
    ring
  · rw [invDerivCoeff_def, show Finset.range 2 = {0, 1} by decide,
      Finset.sum_pair (by decide), ht.2.1, ht.2.2.1]
    simp only [pow_zero, mul_one, pow_one, mul_zero, zero_add, div_eq_mul_inv]
    ring
  · rw [invDerivCoeff_def, Finset.sum_range_succ, show Finset.range 2 = {0, 1} by decide,
      Finset.sum_pair (by decide), ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1]
    simp only [pow_zero, mul_one, pow_one, mul_zero, zero_add, div_eq_mul_inv]
    ring
  · rw [invDerivCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ,
      show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide),
      ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1]
    simp only [pow_zero, mul_one, pow_one, mul_zero, zero_add, div_eq_mul_inv]
    ring
  · rw [invDerivCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide),
      ht.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp only [pow_zero, mul_one, pow_one, mul_zero, zero_add, div_eq_mul_inv]
    ring

/-- Low-order evaluation for $n = 1$ (Example `\label{ex:4}`): $\mathfrak{B}_1[s]_{0,0} = 1$
and $\mathfrak{b}_1[s] = 0$. -/
theorem bellTransform_one (s : ℕ → ℝ) :
    bellTransformMatrix 1 s 0 0 = 1 ∧ bellTransformVec 1 s 0 = 0 := by
  refine ⟨?_, ?_⟩
  · simp [bellTransformMatrix_apply]
  · simp [bellTransformVec_apply]

/-- Low-order evaluation for $n = 3$ (Example `\label{ex:2}`,
`\eqref{eq:ex:2-1}`–`\eqref{eq:ex:2-2}`): explicit entries of $\mathfrak{B}_3[s]$ and
$\mathfrak{b}_2[s] = [0, -s_2 / s_1^3]^T$ for $s_1 \ne 0$. -/
theorem bellTransform_three (s : ℕ → ℝ) (hs1 : s 1 ≠ 0) :
    bellTransformMatrix 3 s 0 0 = 1 ∧
    bellTransformMatrix 3 s 0 1 = 0 ∧
    bellTransformMatrix 3 s 0 2 = 0 ∧
    bellTransformMatrix 3 s 1 0 = 0 ∧
    bellTransformMatrix 3 s 1 1 = 1 / s 1 ∧
    bellTransformMatrix 3 s 1 2 = 0 ∧
    bellTransformMatrix 3 s 2 0 = 0 ∧
    bellTransformMatrix 3 s 2 1 = -s 2 / s 1 ^ 3 ∧
    bellTransformMatrix 3 s 2 2 = 1 / s 1 ^ 2 ∧
    bellTransformLowerVec 3 s 0 = 0 ∧
    bellTransformLowerVec 3 s 1 = -s 2 / s 1 ^ 3 := by
  have hr := invDerivCoeff_tableII s hs1
  simp only [bellTransformMatrix_apply, bellTransformLowerVec_def, bellTransformVec_apply]
  have h10 : (¬ (1 : ℕ) ≤ 0) := by decide
  have h20 : (¬ (2 : ℕ) ≤ 0) := by decide
  have h21 : (¬ (2 : ℕ) ≤ 1) := by decide
  refine ⟨by simp, by simp [h10], by simp [h20], by simp, ?_, by simp [h21], by simp, ?_, ?_,
    by simp, ?_⟩
  · simp [Combinatorics.incompleteBellPoly_self, hr.1]
  · simp [Combinatorics.incompleteBellPoly_two_one, hr.2.1]
  · simp [Combinatorics.incompleteBellPoly_self, hr.1]
  · simp [Combinatorics.incompleteBellPoly_two_one, hr.2.1]

end ConcreteTables

end Papers.arxiv_2112_08496

end
