module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Diekema, "The orthogonal Shmaliy
   polynomials are Hahn polynomials", arXiv:2106.15455 (v1), https://arxiv.org/abs/2106.15455.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_15455.ShmaliyRecurrence
public import Papers.arxiv_2106_15455.ShmaliyTransferFunction
public import Papers.arxiv_2106_15455.OrthogonalDerivative
public import Papers.arxiv_2106_15455.OrthogonalUfirFilter

/-!
# Errata Counterexamples and Non-Vacuity Witnesses (`arXiv:2106.15455v1`)

This module provides compiling formal counterexamples on genuine carriers (`ℚ`, `ℝ`, `ℂ`) refuting
each mathematically false formula printed in `Ufir.tex`
(`arXiv:2106.15455v1`), together with concrete intended-domain joint-satisfiability witnesses for
the main theorems across Sections 2, 3, and 4.

## Main declarations

* `Papers.«arxiv-2106.15455».erratum_line_113_missing_pow`: refutes `Ufir.tex` line 113.
* `Papers.«arxiv-2106.15455».erratum_line_118_constant_x`,
  `Papers.«arxiv-2106.15455».erratum_line_118_upper_bound_n`: refutes `Ufir.tex` line 118.
* `Papers.«arxiv-2106.15455».erratum_line_131_norm_sq`: refutes `Ufir.tex` line 131.
* `Papers.«arxiv-2106.15455».erratum_line_136_recurrence`: refutes `Ufir.tex` lines 135–136.
* `Papers.«arxiv-2106.15455».erratum_line_144_h3_sign`: refutes `Ufir.tex` lines 143–144.
* `Papers.«arxiv-2106.15455».erratum_line_209_hahn_shift`: refutes `Ufir.tex` lines 201–209.
* `Papers.«arxiv-2106.15455».erratum_line_508_freq_integrals`: refutes `Ufir.tex` lines 506–510.
* `Papers.«arxiv-2106.15455».erratum_line_533_thomae_A2`,
  `Papers.«arxiv-2106.15455».erratum_line_536_thomae_A5`: refutes Appendix A `(A.2)` and `(A.5)`.
* `Papers.«arxiv-2106.15455».erratum_line_549_appendix_B_row4`,
  `Papers.«arxiv-2106.15455».erratum_line_588_appendix_B_row21`: refutes Appendix B rows 4 and 21.
* `Papers.«arxiv-2106.15455».witness_shmaliy_hahn_joint`,
  `Papers.«arxiv-2106.15455».witness_transfer_function_joint`,
  `Papers.«arxiv-2106.15455».witness_orthogonal_derivative_joint`: non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2106_15455

open Finset Polynomial MeasureTheory

section Helpers

private lemma hankel_1_2_det_ne_zero : (shmaliyHankel (K := ℚ) 1 2).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [shmaliyHankel_def, shmaliyPowerSum_def, Finset.sum_range_succ]
  norm_num

private lemma hankel_1_3_det_ne_zero : (shmaliyHankel (K := ℚ) 1 3).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [shmaliyHankel_def, shmaliyPowerSum_def, Finset.sum_range_succ]
  norm_num

private lemma hankel_2_3_det_ne_zero : (shmaliyHankel (K := ℚ) 2 3).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [shmaliyHankel_def, shmaliyPowerSum_def, Finset.sum_range_succ]
  norm_num

private lemma hankel_2_4_det_ne_zero : (shmaliyHankel (K := ℚ) 2 4).det ≠ 0 := by
  have hreal : (shmaliyHankel (K := ℝ) 2 4).det ≠ 0 := shmaliyHankel_det_ne_zero 2 4 (by omega)
  have hmap : shmaliyHankel (K := ℝ) 2 4 = (shmaliyHankel (K := ℚ) 2 4).map (algebraMap ℚ ℝ) := by
    ext i j
    simp [shmaliyHankel_def, shmaliyPowerSum_def]
  have hdet_map : ((shmaliyHankel (K := ℚ) 2 4).map (algebraMap ℚ ℝ)).det =
      algebraMap ℚ ℝ (shmaliyHankel (K := ℚ) 2 4).det := by
    simp [Matrix.det_apply]
  rw [hmap, hdet_map] at hreal
  exact fun h ↦ hreal (by rw [h, map_zero])

private lemma hankel_3_4_det_ne_zero : (shmaliyHankel (K := ℚ) 3 4).det ≠ 0 := by
  have hreal : (shmaliyHankel (K := ℝ) 3 4).det ≠ 0 := shmaliyHankel_det_ne_zero 3 4 (by omega)
  have hmap : shmaliyHankel (K := ℝ) 3 4 = (shmaliyHankel (K := ℚ) 3 4).map (algebraMap ℚ ℝ) := by
    ext i j
    simp [shmaliyHankel_def, shmaliyPowerSum_def]
  have hdet_map : ((shmaliyHankel (K := ℚ) 3 4).map (algebraMap ℚ ℝ)).det =
      algebraMap ℚ ℝ (shmaliyHankel (K := ℚ) 3 4).det := by
    simp [Matrix.det_apply]
  rw [hmap, hdet_map] at hreal
  exact fun h ↦ hreal (by rw [h, map_zero])

end Helpers

section ErrataCounterexamples

/-- **Counterexample to `Ufir.tex`, line 113**: omitting the $n^i$ factor in
$h_m(n, N) = \sum_{i=0}^m (-1)^i \frac{M^{(m)}_{(i+1),1}(N)}{|H_m(N)|}$ fails at
$m = 1, N = 2, n = 0$ in `ℚ` ($0 \ne 1$). -/
theorem erratum_line_113_missing_pow :
    (∑ i : Fin 2, shmaliyCoeff (K := ℚ) i.1 1 2 i.2) ≠ shmaliyPoly (K := ℚ) 1 0 2 := by
  have hsum : (∑ i : Fin 2, shmaliyCoeff (K := ℚ) i.1 1 2 i.2) =
      shmaliyPoly (K := ℚ) 1 1 2 := by
    simp [shmaliyPoly_def, Fin.sum_univ_two]
  rw [hsum, shmaliyPoly_one 2 (by omega) hankel_1_2_det_ne_zero 1,
    shmaliyPoly_one 2 (by omega) hankel_1_2_det_ne_zero 0]
  norm_num

example :
    (∑ i : Fin 2, shmaliyCoeff (K := ℚ) i.1 1 2 i.2) = 0 ∧
    shmaliyPoly (K := ℚ) 1 0 2 = 1 := by
  have hsum : (∑ i : Fin 2, shmaliyCoeff (K := ℚ) i.1 1 2 i.2) =
      shmaliyPoly (K := ℚ) 1 1 2 := by
    simp [shmaliyPoly_def, Fin.sum_univ_two]
  rw [hsum, shmaliyPoly_one 2 (by omega) hankel_1_2_det_ne_zero 1,
    shmaliyPoly_one 2 (by omega) hankel_1_2_det_ne_zero 0]
  norm_num

/-- **Counterexample 1 to `Ufir.tex`, line 118**: replacing $n^q$ with $x^q$ in
$\sum_{n=0}^{N-1} x^q h_m(n, N) = 0$ fails at $m = 1, N = 2, q = 1, x = 1$ in `ℚ` ($1 \ne 0$). -/
theorem erratum_line_118_constant_x :
    (∑ n ∈ range 2, (1 : ℚ) ^ (1 : ℕ) * shmaliyPoly (K := ℚ) 1 (n : ℚ) 2) ≠ 0 := by
  simp only [one_pow, one_mul]
  rw [shmaliyPoly_sum_eq_one 1 2 hankel_1_2_det_ne_zero]
  norm_num

/-- **Counterexample 2 to `Ufir.tex`, line 118**: taking the upper bound $1 \le q \le n$
instead of $1 \le q \le m$ fails at $m = 1, N = 3, q = 2$ in `ℚ` ($-1/3 \ne 0$). -/
theorem erratum_line_118_upper_bound_n :
    (∑ n ∈ range 3, (n : ℚ) ^ (2 : ℕ) * shmaliyPoly (K := ℚ) 1 (n : ℚ) 3) ≠ 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_add]
  rw [shmaliyPoly_one 3 (by omega) hankel_1_3_det_ne_zero 0,
    shmaliyPoly_one 3 (by omega) hankel_1_3_det_ne_zero 1,
    shmaliyPoly_one 3 (by omega) hankel_1_3_det_ne_zero 2]
  norm_num

/-- **Counterexample to `Ufir.tex`, line 131**: the first expression
$\frac{(m+1)(N-m-1)}{N(N)_{m+1}}$ for $(d_m)^2$ omits $(N - 2)_{m-1}$ (for $m \ge 2$) and
disagrees with both `shmaliyNormSq` and the discrete inner product at $m = 2, N = 4$ in `ℚ`
($1/160 \ne 1/80$). -/
theorem erratum_line_131_norm_sq :
    (((2 + 1 : ℚ) * (4 - 2 - 1)) / ((4 : ℚ) * (ascPochhammer ℚ 3).eval (4 : ℚ))) ≠
      shmaliyNormSq (K := ℚ) 2 4 ∧
    (∑ n ∈ range 4, shmaliyWeight (n : ℚ) ((4 : ℕ) : ℚ) *
      shmaliyPoly (K := ℚ) 2 (n : ℚ) 4 * shmaliyPoly (K := ℚ) 2 (n : ℚ) 4) =
      shmaliyNormSq (K := ℚ) 2 4 := by
  refine ⟨?_, shmaliy_orthogonality_self (K := ℚ) 2 4 (by decide) hankel_2_4_det_ne_zero⟩
  simp [shmaliyNormSq_def, ascPochhammer_succ_left]
  norm_num

example :
    (((2 + 1 : ℚ) * (4 - 2 - 1)) / ((4 : ℚ) * (ascPochhammer ℚ 3).eval (4 : ℚ))) = 1 / 160 ∧
    shmaliyNormSq (K := ℚ) 2 4 = 1 / 80 := by
  simp [shmaliyNormSq_def, ascPochhammer_succ_left]
  norm_num

/-- **Counterexample to `Ufir.tex`, lines 135–136**: the printed recurrence repeats
$h_{m-1}(n, N)$ in the second term instead of $h_{m-2}(n, N)$, failing at $m = 2, N = 3, n = 0$
in `ℚ` ($5/6 \ne 1$). -/
theorem erratum_line_136_recurrence :
    (2 * (((2 : ℚ) ^ 2 * (2 * 3 - 1) - (4 * (2 : ℚ) ^ 2 - 1) * 0) /
      ((2 : ℚ) * (2 * 2 - 1) * (3 + 2))) * shmaliyPoly (K := ℚ) 1 0 3 -
    (((2 * (2 : ℚ) + 1) * (3 - 2)) /
      ((2 * (2 : ℚ) - 1) * (3 + 2))) * shmaliyPoly (K := ℚ) 1 0 3) ≠
    shmaliyPoly (K := ℚ) 2 0 3 := by
  rw [shmaliyPoly_one 3 (by omega) hankel_1_3_det_ne_zero 0,
    shmaliyPoly_two 3 (by omega) hankel_2_3_det_ne_zero 0]
  norm_num

example :
    (2 * (((2 : ℚ) ^ 2 * (2 * 3 - 1) - (4 * (2 : ℚ) ^ 2 - 1) * 0) /
      ((2 : ℚ) * (2 * 2 - 1) * (3 + 2))) * shmaliyPoly (K := ℚ) 1 0 3 -
    (((2 * (2 : ℚ) + 1) * (3 - 2)) /
      ((2 * (2 : ℚ) - 1) * (3 + 2))) * shmaliyPoly (K := ℚ) 1 0 3) = 5 / 6 ∧
    shmaliyPoly (K := ℚ) 2 0 3 = 1 := by
  rw [shmaliyPoly_one 3 (by omega) hankel_1_3_det_ne_zero 0,
    shmaliyPoly_two 3 (by omega) hankel_2_3_det_ne_zero 0]
  norm_num

/-- **Counterexample to `Ufir.tex`, lines 143–144**: the printed formula for $h_3(n, N)$ has a
minus sign instead of a plus sign before the constant term $8(2N^3 - 3N^2 + 7N - 3)$, failing
at $N = 4, n = 0$ in `ℚ` ($-1 \ne 1$). -/
theorem erratum_line_144_h3_sign :
    ((120 * (2 * (4 : ℚ) - 1) * 0 ^ 2 - 140 * 0 ^ 3) / (4 * (4 + 1) * (4 + 2) * (4 + 3)) -
      (8 * (2 * (4 : ℚ) ^ 3 - 3 * 4 ^ 2 + 7 * 4 - 3) +
        20 * (6 * 4 ^ 2 - 6 * 4 + 5) * 0) / (4 * (4 + 1) * (4 + 2) * (4 + 3))) ≠
    shmaliyPoly (K := ℚ) 3 0 4 := by
  rw [shmaliyPoly_three 4 (by omega) hankel_3_4_det_ne_zero 0]
  norm_num

/-- **Counterexample to `Ufir.tex`, lines 201–209**: omitting the `- 1` shift in the argument of
$Q_m(N - n - 1; 0, 1, N - 2)$ and mis-simplifying the prefactor to
$\frac{(m + 1)(N + m + 1)}{N(N + 1)}$ (instead of
$(-1)^m \frac{(m + 1)(N - 1 - m)_m}{N(N + 1)_m}$) gives $-20/3 \ne 5/6 = h_1(0, 3)$ at
$m = 1, N = 3, n = 0$ in `ℚ` (even with the `- 1` shift fixed, line 209's prefactor evaluates to
$-25/6 \ne 5/6$). -/
theorem erratum_line_209_hahn_shift :
    (((1 + 1 : ℚ) * (3 + 1 + 1)) / ((3 : ℚ) * (3 + 1))) *
      hahnPoly 1 ((3 : ℚ) - 0) 0 1 ((3 : ℚ) - 2) ≠
    shmaliyPoly (K := ℚ) 1 0 3 := by
  rw [hahnPoly_def, terminating3F2One_eq_sum,
    shmaliyPoly_one 3 (by omega) hankel_1_3_det_ne_zero 0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, Nat.factorial_zero,
    Nat.factorial_one, zero_add]
  norm_num

example :
    (((1 + 1 : ℚ) * (3 + 1 + 1)) / ((3 : ℚ) * (3 + 1))) *
      hahnPoly 1 ((3 : ℚ) - 0) 0 1 ((3 : ℚ) - 2) = -20 / 3 ∧
    (((1 + 1 : ℚ) * (3 + 1 + 1)) / ((3 : ℚ) * (3 + 1))) *
      hahnPoly 1 ((3 : ℚ) - 0 - 1) 0 1 ((3 : ℚ) - 2) = -25 / 6 ∧
    shmaliyPoly (K := ℚ) 1 0 3 = 5 / 6 := by
  rw [shmaliyPoly_one 3 (by omega) hankel_1_3_det_ne_zero 0]
  simp only [hahnPoly_def, terminating3F2One_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.cast_one, ascPochhammer_zero, ascPochhammer_one,
    eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one, zero_add]
  norm_num

/-- **Counterexample to `Ufir.tex`, lines 506–510**: neither
$\int_0^{2\pi} H(e^{i\theta}, N, \alpha)\,d\theta$ nor
$\int_0^{2\pi} \|H(e^{i\theta}, N, \alpha)\|^2\,d\theta$ vanishes; at $N = 1, \alpha = 0$ they
equal $\pi \ne 0$ and $\pi / 2 \ne 0$. -/
theorem erratum_line_508_freq_integrals :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), hahnFilterFreqResponse θ 1 0) ≠ 0 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖hahnFilterFreqResponse θ 1 0‖ ^ 2) ≠ 0 := by
  rw [integral_hahnFilterFreqResponse_one_zero, integral_norm_sq_hahnFilterFreqResponse_one_zero]
  refine ⟨?_, ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  · exact div_ne_zero (ne_of_gt Real.pi_pos) (by norm_num)

/-- **Counterexample to Appendix A `(A.2)`, line 533**: omitting parentheses around $(c)_n(d)_n$
in the denominator fails at $n = 1, a = 1, b = 1, c = 2, d = 3$ in `ℚ` ($15/2 \ne 5/6$). -/
theorem erratum_line_533_thomae_A2 :
    (((ascPochhammer ℚ 1).eval (1 : ℚ) * (ascPochhammer ℚ 1).eval (2 + 3 - 1 - 1)) /
      (ascPochhammer ℚ 1).eval 2) * (ascPochhammer ℚ 1).eval 3 *
      terminating3F2One 1 (2 - 1) (3 - 1) (1 - 1 - 1) (2 + 3 - 1 - 1) ≠
    terminating3F2One 1 (1 : ℚ) 1 2 3 := by
  simp only [terminating3F2One_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_one, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, zero_add]
  norm_num

example :
    (((ascPochhammer ℚ 1).eval (1 : ℚ) * (ascPochhammer ℚ 1).eval (2 + 3 - 1 - 1)) /
      (ascPochhammer ℚ 1).eval 2) * (ascPochhammer ℚ 1).eval 3 *
      terminating3F2One 1 (2 - 1) (3 - 1) (1 - 1 - 1) (2 + 3 - 1 - 1) = 15 / 2 ∧
    terminating3F2One 1 (1 : ℚ) 1 2 3 = 5 / 6 := by
  simp only [terminating3F2One_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_one, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, zero_add]
  norm_num

/-- **Counterexample to Appendix A `(A.5)`, line 536**: omitting `+ 1` in the second upper
parameter $a + b - c - d - n + 1$ fails at $n = 1, a = 1, b = 1, c = 2, d = 3$ in `ℚ`
($4/3 \ne 5/6$). -/
theorem erratum_line_536_thomae_A5 :
    (-1 : ℚ) ^ (1 : ℕ) *
      (((ascPochhammer ℚ 1).eval (3 - 1) * (ascPochhammer ℚ 1).eval (3 - 1)) /
        ((ascPochhammer ℚ 1).eval 2 * (ascPochhammer ℚ 1).eval 3)) *
      terminating3F2One 1 (1 - 3 - 1) (1 + 1 - 2 - 3 - 1) (1 - 3 - 1 + 1) (1 - 3 - 1 + 1) ≠
    terminating3F2One 1 (1 : ℚ) 1 2 3 := by
  simp only [terminating3F2One_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_one, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, zero_add]
  norm_num

example :
    (-1 : ℚ) ^ (1 : ℕ) *
      (((ascPochhammer ℚ 1).eval (3 - 1) * (ascPochhammer ℚ 1).eval (3 - 1)) /
        ((ascPochhammer ℚ 1).eval 2 * (ascPochhammer ℚ 1).eval 3)) *
      terminating3F2One 1 (1 - 3 - 1) (1 + 1 - 2 - 3 - 1) (1 - 3 - 1 + 1) (1 - 3 - 1 + 1) =
      4 / 3 ∧
    terminating3F2One 1 (1 : ℚ) 1 2 3 = 5 / 6 := by
  simp only [terminating3F2One_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_one, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
    Nat.factorial_zero, Nat.factorial_one, zero_add]
  norm_num

/-- **Counterexample to Appendix B, row 4 (lines 548–549)**: omitting `- 1` in
$Q_n(x - N - \beta - 1; \beta, \alpha, -N - \alpha - \beta - 2)$ fails at
$n = 1, x = 0, \alpha = 0, \beta = 0, N = 2$ in `ℚ` ($0 \ne 1$). -/
theorem erratum_line_549_appendix_B_row4 :
    (((ascPochhammer ℚ 1).eval (-1 - 0) * (ascPochhammer ℚ 1).eval (-2 - 1 - 0 - 0 - 1)) /
      ((ascPochhammer ℚ 1).eval (0 + 1) * (ascPochhammer ℚ 1).eval (-2))) *
      hahnPoly 1 ((0 : ℚ) - 2 - 0) 0 0 (-2 - 0 - 0 - 2) ≠
    hahnPoly 1 (0 : ℚ) 0 0 2 := by
  simp only [hahnPoly_def, terminating3F2One_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.cast_one, ascPochhammer_zero, ascPochhammer_one,
    eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one, zero_add]
  norm_num

example :
    (((ascPochhammer ℚ 1).eval (-1 - 0) * (ascPochhammer ℚ 1).eval (-2 - 1 - 0 - 0 - 1)) /
      ((ascPochhammer ℚ 1).eval (0 + 1) * (ascPochhammer ℚ 1).eval (-2))) *
      hahnPoly 1 ((0 : ℚ) - 2 - 0) 0 0 (-2 - 0 - 0 - 2) = 0 ∧
    hahnPoly 1 (0 : ℚ) 0 0 2 = 1 := by
  simp only [hahnPoly_def, terminating3F2One_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.cast_one, ascPochhammer_zero, ascPochhammer_one,
    eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one, zero_add]
  norm_num

/-- **Counterexample to Appendix B, row 21 (lines 587–588)**: omitting `- 1` in
$Q_n(x - N - \beta - 1; N + \alpha + \beta + 1, -2n - \alpha - \beta - 1, n - N + x - 1)$ fails at
$n = 1, x = 0, \alpha = 0, \beta = 0, N = 2$ in `ℚ` ($2 \ne 1$). -/
theorem erratum_line_588_appendix_B_row21 :
    (-1 : ℚ) ^ (1 : ℕ) *
      (((ascPochhammer ℚ 1).eval (-2 - 1 - 0 - 0 - 1) * (ascPochhammer ℚ 1).eval (0 - 2)) /
        ((ascPochhammer ℚ 1).eval (0 + 1) * (ascPochhammer ℚ 1).eval (-2))) *
      hahnPoly 1 ((0 : ℚ) - 2 - 0) (2 + 0 + 0 + 1) (-2 * 1 - 0 - 0 - 1) (1 - 2 + 0 - 1) ≠
    hahnPoly 1 (0 : ℚ) 0 0 2 := by
  simp only [hahnPoly_def, terminating3F2One_eq_sum, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.cast_one, ascPochhammer_zero, ascPochhammer_one,
    eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one, zero_add]
  norm_num

end ErrataCounterexamples

section NonVacuityWitnesses

/-- **Intended-domain witness for Section 2**: for $m = 1, N = 3$ over `ℚ`, the Hankel matrix
$H_1(3)$ is nonsingular, $h_1(n, 3)$ takes values $5/6, 1/3, -1/6$ on $n = 0, 1, 2$, satisfies
unbiasedness $\sum_{n=0}^2 h_1(n, 3) = 1$, and satisfies weighted orthogonality with $h_0(n, 3)$ and
squared-norm value $1/18$. -/
theorem witness_shmaliy_hahn_joint :
    (shmaliyHankel (K := ℚ) 1 3).det ≠ 0 ∧
    (∑ n ∈ range 3, shmaliyPoly (K := ℚ) 1 (n : ℚ) 3) = 1 ∧
    (∑ n ∈ range 3, shmaliyWeight (n : ℚ) ((3 : ℕ) : ℚ) *
      shmaliyPoly (K := ℚ) 1 (n : ℚ) 3 * shmaliyPoly (K := ℚ) 0 (n : ℚ) 3) = 0 ∧
    (∑ n ∈ range 3, shmaliyWeight (n : ℚ) ((3 : ℕ) : ℚ) *
      shmaliyPoly (K := ℚ) 1 (n : ℚ) 3 * shmaliyPoly (K := ℚ) 1 (n : ℚ) 3) = 1 / 18 := by
  have hdet0 : (shmaliyHankel (K := ℚ) 0 3).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simp [shmaliyHankel_def, shmaliyPowerSum_def]
  refine ⟨hankel_1_3_det_ne_zero, shmaliyPoly_sum_eq_one (K := ℚ) 1 3 hankel_1_3_det_ne_zero,
    shmaliy_orthogonality_ne (K := ℚ) 1 0 3 (by decide) (by decide) (by decide)
      hankel_1_3_det_ne_zero hdet0, ?_⟩
  rw [shmaliy_orthogonality_self (K := ℚ) 1 3 (by decide) hankel_1_3_det_ne_zero]
  simp [shmaliyNormSq_def, ascPochhammer_succ_left]
  norm_num

/-- **Intended-domain witness for Section 3**: for $m = 1, N = 3, z = -1 \in \mathbb{C}$, all
hypotheses of `shmaliyTransferFn_eq_jacobiPoly_complex` hold jointly and $H_1(-1, 3) = 1 / 3$. -/
theorem witness_transfer_function_joint :
    1 + 2 ≤ (3 : ℕ) ∧ (-1 : ℂ) ≠ 0 ∧ (-1 : ℂ) ≠ 1 ∧
    shmaliyTransferFn (K := ℂ) 1 3 (-1) = 1 / 3 := by
  refine ⟨by omega, by norm_num, by norm_num, ?_⟩
  have hdet := shmaliyHankel_det_ne_zero_complex 1 3 (by omega)
  rw [shmaliyTransferFn_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [shmaliyPoly_one 3 (by omega) hdet 0,
    shmaliyPoly_one 3 (by omega) hdet 1,
    shmaliyPoly_one 3 (by omega) hdet 2]
  norm_num

/-- **Intended-domain witness for Section 4 (`orthogonal_derivative_limit`)**: for $n = 1$,
$\mu = \delta_1$, $p(X) = X$, $f(x) = x$, $x_0 = 0$, $I = [-1, 2]$, $\varepsilon = 1$, every
hypothesis of Theorem 4.1 holds jointly and $\lim_{\delta \downarrow 0} D_\delta^1[f](0) = 1$. -/
theorem witness_orthogonal_derivative_joint :
    (∀ k : ℕ, Integrable (fun ξ : ℝ ↦ |ξ| ^ k) (Measure.dirac (1 : ℝ))) ∧
    (Polynomial.X : ℝ[X]).natDegree = 1 ∧
    (∫ ξ : ℝ, (Polynomial.X.eval ξ) ^ 2 ∂(Measure.dirac (1 : ℝ))) ≠ 0 ∧
    (∀ δ : ℝ, 0 < δ →
      orthogonalDerivApprox (Measure.dirac (1 : ℝ)) Polynomial.X 1 id 0 δ = 1) := by
  refine ⟨fun k ↦ integrable_dirac (by simp), Polynomial.natDegree_X, ?_, ?_⟩
  · simp
  · intro δ hδ
    have hne : δ ≠ 0 := ne_of_gt hδ
    simp [orthogonalDerivApprox_def, integral_dirac, hne]

end NonVacuityWitnesses

end Papers.arxiv_2106_15455
