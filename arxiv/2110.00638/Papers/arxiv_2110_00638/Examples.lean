module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638,
   https://arxiv.org/abs/2110.00638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00638.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Numerical Evaluations from Section 1 Example

This module evaluates all 15 entries in the Section 1 Example table of Cyril Belardinelli,
*A short study of generalized Dirichlet Integrals via tempered distributions*, `arXiv:2110.00638`
(lines 99–110), proving both the closed-form evaluations and the corresponding improper/Lebesgue
Dirichlet integral values (plus divergence of $I(1, 2)$):
- $I(1, 1) = \frac{1}{2}\pi$, $I(1, 2)$ diverges, $I(1, 3) = \frac{1}{4}\pi$,
- $I(2, 2) = \frac{1}{2}\pi$, $I(2, 3) = \frac{3}{4}\ln 3$, $I(2, 4) = \frac{1}{4}\pi$,
- $I(3, 3) = \frac{3}{8}\pi$, $I(3, 4) = \ln 2$, $I(3, 5) = \frac{5}{32}\pi$,
- $I(4, 4) = \frac{1}{3}\pi$, $I(4, 5) = \frac{125}{96}\ln 5 - \frac{45}{32}\ln 3$,
  $I(4, 6) = \frac{1}{8}\pi$,
- $I(5, 5) = \frac{115}{384}\pi$, $I(5, 6) = \frac{27}{16}\ln 3 - 2\ln 2$,
  $I(5, 7) = \frac{77}{768}\pi$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  norm_num

private lemma log_six_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  have h6 : (6 : ℝ) = 2 * 3 := by norm_num
  rw [h6, Real.log_mul (by norm_num) (by norm_num)]

/-- Section 1 Example: $I(1, 1) = \frac{1}{2}\pi$ (closed form). -/
theorem dirichletClosedForm_one_one : dirichletClosedForm 1 1 = ((Real.pi / 2 : ℝ) : ℂ) := by
  rw [dirichletClosedForm_one_eq_ofReal_of_odd (by decide : Odd 1)]
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (1 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (1 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1]
  norm_num [Nat.choose]
  ring

/-- Section 1 Example: $I(1, 3) = \frac{1}{4}\pi$ (closed form). -/
theorem dirichletClosedForm_one_three : dirichletClosedForm 1 3 = ((Real.pi / 4 : ℝ) : ℂ) := by
  rw [dirichletClosedForm_one_eq_ofReal_of_odd (by decide : Odd 3)]
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (3 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (3 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (2 * ((2 : ℕ) : ℝ) - (3 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs3 : Real.sign (2 * ((3 : ℕ) : ℝ) - (3 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1, hs2, hs3]
  norm_num [Nat.choose]
  ring

/-- Section 1 Example: $I(2, 2) = \frac{1}{2}\pi$ (closed form). -/
theorem dirichletClosedForm_two_two : dirichletClosedForm 2 2 = ((Real.pi / 2 : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_even_parity (by omega) (by omega) (by decide : Even (2 - 2))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (2 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (2 * ((2 : ℕ) : ℝ) - (2 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs2]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(2, 3) = \frac{3}{4}\ln 3$ (closed form). -/
theorem dirichletClosedForm_two_three :
    dirichletClosedForm 2 3 = (((3 / 4 : ℝ) * Real.log 3 : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_odd_parity (by omega) (by omega) (by decide : Odd (3 - 2))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have ha0 : |2 * ((0 : ℕ) : ℝ) - (3 : ℕ)| = 3 := by norm_num
  have ha1 : |2 * ((1 : ℕ) : ℝ) - (3 : ℕ)| = 1 := by norm_num
  have ha2 : |2 * ((2 : ℕ) : ℝ) - (3 : ℕ)| = 1 := by norm_num
  have ha3 : |2 * ((3 : ℕ) : ℝ) - (3 : ℕ)| = 3 := by norm_num
  rw [ha0, ha1, ha2, ha3, Real.log_one]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(2, 4) = \frac{1}{4}\pi$ (closed form). -/
theorem dirichletClosedForm_two_four : dirichletClosedForm 2 4 = ((Real.pi / 4 : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_even_parity (by omega) (by omega) (by decide : Even (4 - 2))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (4 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (4 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs3 : Real.sign (2 * ((3 : ℕ) : ℝ) - (4 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs4 : Real.sign (2 * ((4 : ℕ) : ℝ) - (4 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1, hs3, hs4]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(3, 3) = \frac{3}{8}\pi$ (closed form). -/
theorem dirichletClosedForm_three_three :
    dirichletClosedForm 3 3 = (((3 / 8 : ℝ) * Real.pi : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_even_parity (by omega) (by omega) (by decide : Even (3 - 3))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (3 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (3 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (2 * ((2 : ℕ) : ℝ) - (3 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs3 : Real.sign (2 * ((3 : ℕ) : ℝ) - (3 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1, hs2, hs3]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(3, 4) = \ln 2$ (closed form). -/
theorem dirichletClosedForm_three_four : dirichletClosedForm 3 4 = ((Real.log 2 : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_odd_parity (by omega) (by omega) (by decide : Odd (4 - 3))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have ha0 : |2 * ((0 : ℕ) : ℝ) - (4 : ℕ)| = 4 := by norm_num
  have ha1 : |2 * ((1 : ℕ) : ℝ) - (4 : ℕ)| = 2 := by norm_num
  have ha3 : |2 * ((3 : ℕ) : ℝ) - (4 : ℕ)| = 2 := by norm_num
  have ha4 : |2 * ((4 : ℕ) : ℝ) - (4 : ℕ)| = 4 := by norm_num
  rw [ha0, ha1, ha3, ha4, log_four_eq]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(3, 5) = \frac{5}{32}\pi$ (closed form). -/
theorem dirichletClosedForm_three_five :
    dirichletClosedForm 3 5 = (((5 / 32 : ℝ) * Real.pi : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_even_parity (by omega) (by omega) (by decide : Even (5 - 3))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (5 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (5 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (2 * ((2 : ℕ) : ℝ) - (5 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs3 : Real.sign (2 * ((3 : ℕ) : ℝ) - (5 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs4 : Real.sign (2 * ((4 : ℕ) : ℝ) - (5 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs5 : Real.sign (2 * ((5 : ℕ) : ℝ) - (5 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(4, 4) = \frac{1}{3}\pi$ (closed form). -/
theorem dirichletClosedForm_four_four :
    dirichletClosedForm 4 4 = (((1 / 3 : ℝ) * Real.pi : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_even_parity (by omega) (by omega) (by decide : Even (4 - 4))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (4 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (4 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs3 : Real.sign (2 * ((3 : ℕ) : ℝ) - (4 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs4 : Real.sign (2 * ((4 : ℕ) : ℝ) - (4 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1, hs3, hs4]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(4, 5) = \frac{125}{96}\ln 5 - \frac{45}{32}\ln 3$ (closed form). -/
theorem dirichletClosedForm_four_five :
    dirichletClosedForm 4 5 =
      ((((125 / 96 : ℝ) * Real.log 5 - (45 / 32 : ℝ) * Real.log 3 : ℝ)) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_odd_parity (by omega) (by omega) (by decide : Odd (5 - 4))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have ha0 : |2 * ((0 : ℕ) : ℝ) - (5 : ℕ)| = 5 := by norm_num
  have ha1 : |2 * ((1 : ℕ) : ℝ) - (5 : ℕ)| = 3 := by norm_num
  have ha2 : |2 * ((2 : ℕ) : ℝ) - (5 : ℕ)| = 1 := by norm_num
  have ha3 : |2 * ((3 : ℕ) : ℝ) - (5 : ℕ)| = 1 := by norm_num
  have ha4 : |2 * ((4 : ℕ) : ℝ) - (5 : ℕ)| = 3 := by norm_num
  have ha5 : |2 * ((5 : ℕ) : ℝ) - (5 : ℕ)| = 5 := by norm_num
  rw [ha0, ha1, ha2, ha3, ha4, ha5, Real.log_one]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(4, 6) = \frac{1}{8}\pi$ (closed form). -/
theorem dirichletClosedForm_four_six :
    dirichletClosedForm 4 6 = (((1 / 8 : ℝ) * Real.pi : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_even_parity (by omega) (by omega) (by decide : Even (6 - 4))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (6 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (6 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (2 * ((2 : ℕ) : ℝ) - (6 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs4 : Real.sign (2 * ((4 : ℕ) : ℝ) - (6 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs5 : Real.sign (2 * ((5 : ℕ) : ℝ) - (6 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs6 : Real.sign (2 * ((6 : ℕ) : ℝ) - (6 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1, hs2, hs4, hs5, hs6]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(5, 5) = \frac{115}{384}\pi$ (closed form). -/
theorem dirichletClosedForm_five_five :
    dirichletClosedForm 5 5 = (((115 / 384 : ℝ) * Real.pi : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_even_parity (by omega) (by omega) (by decide : Even (5 - 5))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (5 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (5 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (2 * ((2 : ℕ) : ℝ) - (5 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs3 : Real.sign (2 * ((3 : ℕ) : ℝ) - (5 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs4 : Real.sign (2 * ((4 : ℕ) : ℝ) - (5 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs5 : Real.sign (2 * ((5 : ℕ) : ℝ) - (5 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(5, 6) = \frac{27}{16}\ln 3 - 2\ln 2$ (closed form). -/
theorem dirichletClosedForm_five_six :
    dirichletClosedForm 5 6 =
      ((((27 / 16 : ℝ) * Real.log 3 - 2 * Real.log 2 : ℝ)) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_odd_parity (by omega) (by omega) (by decide : Odd (6 - 5))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have ha0 : |2 * ((0 : ℕ) : ℝ) - (6 : ℕ)| = 6 := by norm_num
  have ha1 : |2 * ((1 : ℕ) : ℝ) - (6 : ℕ)| = 4 := by norm_num
  have ha2 : |2 * ((2 : ℕ) : ℝ) - (6 : ℕ)| = 2 := by norm_num
  have ha4 : |2 * ((4 : ℕ) : ℝ) - (6 : ℕ)| = 2 := by norm_num
  have ha5 : |2 * ((5 : ℕ) : ℝ) - (6 : ℕ)| = 4 := by norm_num
  have ha6 : |2 * ((6 : ℕ) : ℝ) - (6 : ℕ)| = 6 := by norm_num
  rw [ha0, ha1, ha2, ha4, ha5, ha6, log_six_eq, log_four_eq]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-- Section 1 Example: $I(5, 7) = \frac{77}{768}\pi$ (closed form). -/
theorem dirichletClosedForm_five_seven :
    dirichletClosedForm 5 7 = (((77 / 768 : ℝ) * Real.pi : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_ofReal_even_parity (by omega) (by omega) (by decide : Even (7 - 5))]
  congr 1
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Real.sign (2 * ((0 : ℕ) : ℝ) - (7 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs1 : Real.sign (2 * ((1 : ℕ) : ℝ) - (7 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (2 * ((2 : ℕ) : ℝ) - (7 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs3 : Real.sign (2 * ((3 : ℕ) : ℝ) - (7 : ℕ)) = -1 := Real.sign_of_neg (by norm_num)
  have hs4 : Real.sign (2 * ((4 : ℕ) : ℝ) - (7 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs5 : Real.sign (2 * ((5 : ℕ) : ℝ) - (7 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs6 : Real.sign (2 * ((6 : ℕ) : ℝ) - (7 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  have hs7 : Real.sign (2 * ((7 : ℕ) : ℝ) - (7 : ℕ)) = 1 := Real.sign_of_pos (by norm_num)
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  norm_num [Nat.choose, Nat.factorial]
  ring

/-! ### Explicit Integral Evaluations (`Section 1 Example`, lines 100–108) -/

/-- Section 1 Example: $I(1, 1) = \frac{1}{2}\pi$. -/
theorem improperDirichletIntegral_one_one_example :
    improperDirichletIntegral 1 1 = Real.pi / 2 :=
  improperDirichletIntegral_one_one

/-- Section 1 Example: $I(1, 2) = \int_0^\infty \frac{\sin^2 x}{x}\,\mathrm{d}x$ diverges. -/
theorem improperDirichletIntegral_one_two_diverges :
    ¬ ∃ v : ℝ, HasImproperDirichletIntegral 1 2 v :=
  improperDirichletIntegral_one_even_diverges le_rfl (by decide : Even 2)

/-- Section 1 Example: $I(1, 3) = \frac{1}{4}\pi$. -/
theorem improperDirichletIntegral_one_three :
    improperDirichletIntegral 1 3 = Real.pi / 4 := by
  have h := congrArg Complex.re
    ((improperDirichletIntegral_one_odd_eq_closedForm (by decide : Odd 3)).trans
      dirichletClosedForm_one_three)
  simpa using h

/-- Section 1 Example: $I(2, 2) = \frac{1}{2}\pi$. -/
theorem generalizedDirichletIntegral_two_two :
    generalizedDirichletIntegral 2 2 = Real.pi / 2 := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 2) (n := 2) (by omega) (by omega)).trans
      dirichletClosedForm_two_two)
  simpa using h

/-- Section 1 Example: $I(2, 3) = \frac{3}{4}\ln 3$. -/
theorem generalizedDirichletIntegral_two_three :
    generalizedDirichletIntegral 2 3 = (3 / 4 : ℝ) * Real.log 3 := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 2) (n := 3) (by omega) (by omega)).trans
      dirichletClosedForm_two_three)
  simpa only [Complex.ofReal_re] using h

/-- Section 1 Example: $I(2, 4) = \frac{1}{4}\pi$. -/
theorem generalizedDirichletIntegral_two_four :
    generalizedDirichletIntegral 2 4 = Real.pi / 4 := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 2) (n := 4) (by omega) (by omega)).trans
      dirichletClosedForm_two_four)
  simpa using h

/-- Section 1 Example: $I(3, 3) = \frac{3}{8}\pi$. -/
theorem generalizedDirichletIntegral_three_three :
    generalizedDirichletIntegral 3 3 = (3 / 8 : ℝ) * Real.pi := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 3) (n := 3) (by omega) (by omega)).trans
      dirichletClosedForm_three_three)
  simpa using h

/-- Section 1 Example: $I(3, 4) = \ln 2$. -/
theorem generalizedDirichletIntegral_three_four :
    generalizedDirichletIntegral 3 4 = Real.log 2 := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 3) (n := 4) (by omega) (by omega)).trans
      dirichletClosedForm_three_four)
  simpa only [Complex.ofReal_re] using h

/-- Section 1 Example: $I(3, 5) = \frac{5}{32}\pi$. -/
theorem generalizedDirichletIntegral_three_five :
    generalizedDirichletIntegral 3 5 = (5 / 32 : ℝ) * Real.pi := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 3) (n := 5) (by omega) (by omega)).trans
      dirichletClosedForm_three_five)
  simpa using h

/-- Section 1 Example: $I(4, 4) = \frac{1}{3}\pi$. -/
theorem generalizedDirichletIntegral_four_four :
    generalizedDirichletIntegral 4 4 = (1 / 3 : ℝ) * Real.pi := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 4) (n := 4) (by omega) (by omega)).trans
      dirichletClosedForm_four_four)
  simpa using h

/-- Section 1 Example: $I(4, 5) = \frac{125}{96}\ln 5 - \frac{45}{32}\ln 3$. -/
theorem generalizedDirichletIntegral_four_five :
    generalizedDirichletIntegral 4 5 =
      (125 / 96 : ℝ) * Real.log 5 - (45 / 32 : ℝ) * Real.log 3 := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 4) (n := 5) (by omega) (by omega)).trans
      dirichletClosedForm_four_five)
  simpa only [Complex.ofReal_re] using h

/-- Section 1 Example: $I(4, 6) = \frac{1}{8}\pi$. -/
theorem generalizedDirichletIntegral_four_six :
    generalizedDirichletIntegral 4 6 = (1 / 8 : ℝ) * Real.pi := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 4) (n := 6) (by omega) (by omega)).trans
      dirichletClosedForm_four_six)
  simpa using h

/-- Section 1 Example: $I(5, 5) = \frac{115}{384}\pi$. -/
theorem generalizedDirichletIntegral_five_five :
    generalizedDirichletIntegral 5 5 = (115 / 384 : ℝ) * Real.pi := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 5) (n := 5) (by omega) (by omega)).trans
      dirichletClosedForm_five_five)
  simpa using h

/-- Section 1 Example: $I(5, 6) = \frac{27}{16}\ln 3 - 2\ln 2$. -/
theorem generalizedDirichletIntegral_five_six :
    generalizedDirichletIntegral 5 6 =
      (27 / 16 : ℝ) * Real.log 3 - 2 * Real.log 2 := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 5) (n := 6) (by omega) (by omega)).trans
      dirichletClosedForm_five_six)
  simpa only [Complex.ofReal_re] using h

/-- Section 1 Example: $I(5, 7) = \frac{77}{768}\pi$. -/
theorem generalizedDirichletIntegral_five_seven :
    generalizedDirichletIntegral 5 7 = (77 / 768 : ℝ) * Real.pi := by
  have h := congrArg Complex.re
    ((generalizedDirichletIntegral_eq_closedForm (m := 5) (n := 7) (by omega) (by omega)).trans
      dirichletClosedForm_five_seven)
  simpa using h

/-- Counterexample witness for Remark 2.1 (`arXiv:2110.00638`, line 274): at $(m, n) = (1, 2)$,
the prefactor of the $l = 1$ ($2l = n$) term in the unified summation formula is $-1/2 < 0$,
so setting $0^0 \ln(i \cdot 0) := +\infty$ yields $-\infty$ rather than $+\infty$
(whereas $\mathrm{Re}\ln(ix) = \ln|x| \to -\infty$ as $x \to 0$ and $I(1, 2) \to +\infty$). -/
theorem remark_unified_formula_one_two_prefactor :
    (Complex.I ^ ((1 : ℤ) - (2 : ℤ) + 1) / ((2 : ℂ) ^ 2 * ((1 - 1).factorial : ℂ))) *
        (-1 : ℂ) ^ 1 * (Nat.choose 2 1 : ℂ) =
      (-1 / 2 : ℂ) := by
  norm_num [Nat.choose]

end Papers.arxiv_2110_00638
