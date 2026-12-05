module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Jose Martinelli Biglia Andrade, "A
   formula to solve sextic degree equation", arXiv:2101.02025 (v1),
   https://arxiv.org/abs/2101.02025. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02025.MilanezFormula
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalization Counterexamples for Source Equation Discrepancies

This module provides compiling counterexamples documenting three typographical and omission
discrepancies in `A_formula_to_solve_sextic_degree_equation.tex` (`arXiv:2101.02025v1`).

## Main declarations

- `Papers.arxiv_2101_02025.errata_eq13_general_a2_counterexample`: demonstrates on
  $(a_1, a_2, a_3, a_4, a_5, a_6) = (1, 3, 0, 0, -3, 0)$ (where $a_2 + a_1 a_5 = 0$) that
  omitting the shift $-\frac{a_2}{3 a_1}$ and flipping the sign of $\frac{a_2 a_3}{6 a_1^2}$
  in the second cube root produces a value that is not a root of
  `milanezPoly (a₂ / a₁) a₆ (a₃ / a₁) (a₄ / a₁)`.
- `Papers.arxiv_2101_02025.errata_eq13_compatibility_counterexample`: demonstrates on
  $(a_1, a_2, a_3, a_4, a_5, a_6) = (1, 0, 0, 0, -2, 0)$ (where $a_2 = 0$ but
  $a_2 + a_1 a_5 \neq 0$) that `milanezLiteralCPow` evaluates to $2$, which is not a root of
  `milanezPoly 0 0 0 0 = X^6`.
- `Papers.arxiv_2101_02025.errata_eq22_x5_counterexample`: demonstrates that the literal
  expression printed for $x_5$ in Equation (22) (which repeats $+\sqrt{-3/4}$ inside both cube
  roots) is not a root of `exampleSextic`.

## Source correspondence

Formalizes counterexamples to literal Equation (13) (Section 5) and literal Equation (22)
(Subsection 5.1) of `A_formula_to_solve_sextic_degree_equation.tex` (`arXiv:2101.02025v1`).

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation of these three discrepancies.
-/

public section

namespace Papers.arxiv_2101_02025

open Polynomial

private lemma neg_one_cpow_one_third_cube : ((-1 : ℂ) ^ ((1 : ℂ) / 3)) ^ 3 = -1 := by
  have hmul : (-1 : ℂ) ^ (((1 : ℂ) / 3) * (3 : ℂ)) =
      ((-1 : ℂ) ^ ((1 : ℂ) / 3)) ^ (3 : ℂ) := by
    refine Complex.cpow_mul (x := (-1 : ℂ)) (y := (1 : ℂ) / 3) (z := (3 : ℂ)) ?_ ?_
    · have hlo := (Complex.arg_mem_Ioc (-1 : ℂ)).1
      have hpi := Real.pi_pos
      simp only [Complex.mul_im, Complex.log_im, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, mul_zero, zero_add]
      linarith
    · have hhi := (Complex.arg_mem_Ioc (-1 : ℂ)).2
      have hpi := Real.pi_pos
      simp only [Complex.mul_im, Complex.log_im, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, mul_zero, zero_add]
      linarith
  rw [← Complex.cpow_natCast, show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num, ← hmul]
  norm_num

/-- Counterexample showing that for $a_2 \neq 0$, the unshifted formula `milanezLiteralCPow`
fails even when the compatibility relation $a_2 + a_1 a_5 = 0$ holds: on
$(a_1, a_2, a_3, a_4, a_5, a_6) = (1, 3, 0, 0, -3, 0)$, the literal expression is not a root
of `milanezPoly (3 / 1) 0 (0 / 1) (0 / 1)`. -/
theorem errata_eq13_general_a2_counterexample :
    (milanezPoly ((3 : ℂ) / 1) 0 ((0 : ℂ) / 1) ((0 : ℂ) / 1)).eval
      (milanezLiteralCPow 1 3 0 0 (-3) 0) ≠ 0 := by
  have hP : cardanoP 1 3 0 0 = -1 := by rw [cardanoP_def]; ring
  have hQ : cardanoQ 1 3 0 = -1 := by rw [cardanoQ_def]; ring
  have hdisc : (cardanoP 1 3 0 0) ^ 2 + (cardanoQ 1 3 0) ^ 3 = 0 := by rw [hP, hQ]; ring
  have hsqrt0 : Complex.sqrt (0 : ℂ) = 0 := sq_eq_zero_iff.mp (Complex.sq_sqrt 0)
  have hsqrt9 : Complex.sqrt (9 : ℂ) = 3 := by
    have hsq : Complex.sqrt (9 : ℂ) ^ 2 = (3 : ℂ) ^ 2 := by
      rw [Complex.sq_sqrt]; norm_num
    rcases mul_eq_zero.mp (sub_eq_zero.mpr hsq |> fun h => by
        calc (Complex.sqrt (9 : ℂ) - 3) * (Complex.sqrt (9 : ℂ) + 3)
            = Complex.sqrt (9 : ℂ) ^ 2 - 3 ^ 2 := by ring
          _ = 0 := h) with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hre_nonneg : 0 ≤ (Complex.sqrt (9 : ℂ)).re := Complex.sqrt_re_nonneg 9
      have heq : Complex.sqrt (9 : ℂ) = -3 := eq_neg_of_add_eq_zero_left h2
      have hre_val : (Complex.sqrt (9 : ℂ)).re = -3 := by rw [heq]; norm_num
      linarith
  have hlit : milanezLiteralCPow 1 3 0 0 (-3) 0 =
      2 * ((-1 : ℂ) ^ ((1 : ℂ) / 3)) + 3 := by
    rw [milanezLiteralCPow_def, hdisc]
    dsimp only
    rw [hsqrt0]
    have h9 : (-3 : ℂ) ^ 2 - 4 * 0 = 9 := by ring
    rw [h9, hsqrt9]
    have harg1 : -(3 : ℂ) ^ 3 / (27 * 1 ^ 3) + 3 * 0 / (6 * 1 ^ 2) - 0 / (2 * 1) + 0 = -1 := by
      ring
    have harg2 : -(3 : ℂ) ^ 3 / (27 * 1 ^ 3) - 3 * 0 / (6 * 1 ^ 2) - 0 / (2 * 1) - 0 = -1 := by
      ring
    rw [harg1, harg2]
    ring
  rw [hlit, eval_milanezPoly]
  norm_num
  intro heval
  set w : ℂ := (-1 : ℂ) ^ ((1 : ℂ) / 3)
  have hw3 : w ^ 3 = -1 := neg_one_cpow_one_third_cube
  have hfact : (2 * w + 3) ^ 6 + -(3 * (2 * w + 3) ^ 5) + -(9 * (2 * w + 3) ^ 4) +
      27 * (2 * w + 3) ^ 3 =
      (2 * w + 3) ^ 3 * (2 * w) ^ 2 * (2 * w + 6) := by
    ring
  rw [hfact] at heval
  have h8 : (2 * w) ^ 3 = -8 := by linear_combination 8 * hw3
  rcases mul_eq_zero.mp heval with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have h1' : (2 * w + 3) * ((2 * w + 3) * (2 * w + 3)) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h1' with hlin | hsq
      · have h27 : (2 * w) ^ 3 = -27 := by
          have : 2 * w = -3 := by linear_combination hlin
          rw [this]; norm_num
        norm_num [h8] at h27
      · rcases mul_eq_zero.mp hsq with hlin | hlin
        · have h27 : (2 * w) ^ 3 = -27 := by
            have : 2 * w = -3 := by linear_combination hlin
            rw [this]; norm_num
          norm_num [h8] at h27
        · have h27 : (2 * w) ^ 3 = -27 := by
            have : 2 * w = -3 := by linear_combination hlin
            rw [this]; norm_num
          norm_num [h8] at h27
    · have h2' : (2 * w) * (2 * w) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h2' with hlin | hlin
      · have h0 : (2 * w) ^ 3 = 0 := by rw [hlin]; norm_num
        norm_num [h8] at h0
      · have h0 : (2 * w) ^ 3 = 0 := by rw [hlin]; norm_num
        norm_num [h8] at h0
  · have h216 : (2 * w) ^ 3 = -216 := by
      have : 2 * w = -6 := by linear_combination h3
      rw [this]; norm_num
    norm_num [h8] at h216

/-- Counterexample showing that omitting the compatibility condition $a_2 + a_1 a_5 = 0$
between the cubic $a_1 x^3 + a_2 x^2 + a_3 x + a_4 = 0$ and the quadratic
$x^2 + a_5 x + a_6 = 0$ causes `milanezLiteralCPow` to fail even when $a_2 = 0$: on
$(a_1, a_2, a_3, a_4, a_5, a_6) = (1, 0, 0, 0, -2, 0)$, the literal expression evaluates to
$2$, which is not a root of `milanezPoly 0 0 0 0 = X^6`. -/
theorem errata_eq13_compatibility_counterexample :
    (milanezPoly ((0 : ℂ) / 1) 0 ((0 : ℂ) / 1) ((0 : ℂ) / 1)).eval
      (milanezLiteralCPow 1 0 0 0 (-2) 0) ≠ 0 := by
  have hP : cardanoP 1 0 0 0 = 0 := by rw [cardanoP_def]; ring
  have hQ : cardanoQ 1 0 0 = 0 := by rw [cardanoQ_def]; ring
  have hdisc : (cardanoP 1 0 0 0) ^ 2 + (cardanoQ 1 0 0) ^ 3 = 0 := by rw [hP, hQ]; ring
  have hsqrt0 : Complex.sqrt (0 : ℂ) = 0 := sq_eq_zero_iff.mp (Complex.sq_sqrt 0)
  have hsqrt4 : Complex.sqrt (4 : ℂ) = 2 := by
    have hsq : Complex.sqrt (4 : ℂ) ^ 2 = (2 : ℂ) ^ 2 := by
      rw [Complex.sq_sqrt]; norm_num
    rcases mul_eq_zero.mp (sub_eq_zero.mpr hsq |> fun h => by
        calc (Complex.sqrt (4 : ℂ) - 2) * (Complex.sqrt (4 : ℂ) + 2)
            = Complex.sqrt (4 : ℂ) ^ 2 - 2 ^ 2 := by ring
          _ = 0 := h) with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hre_nonneg : 0 ≤ (Complex.sqrt (4 : ℂ)).re := Complex.sqrt_re_nonneg 4
      have heq : Complex.sqrt (4 : ℂ) = -2 := eq_neg_of_add_eq_zero_left h2
      have hre_val : (Complex.sqrt (4 : ℂ)).re = -2 := by rw [heq]; norm_num
      linarith
  have hlit : milanezLiteralCPow 1 0 0 0 (-2) 0 = 2 := by
    rw [milanezLiteralCPow_def, hdisc]
    dsimp only
    rw [hsqrt0]
    have h4 : (-2 : ℂ) ^ 2 - 4 * 0 = 4 := by ring
    rw [h4, hsqrt4]
    have harg1 : -(0 : ℂ) ^ 3 / (27 * 1 ^ 3) + 0 * 0 / (6 * 1 ^ 2) - 0 / (2 * 1) + 0 = 0 := by
      ring
    have harg2 : -(0 : ℂ) ^ 3 / (27 * 1 ^ 3) - 0 * 0 / (6 * 1 ^ 2) - 0 / (2 * 1) - 0 = 0 := by
      ring
    rw [harg1, harg2, Complex.zero_cpow (by norm_num : ((1 : ℂ) / 3) ≠ 0)]
    ring
  rw [hlit, eval_milanezPoly]
  norm_num

/-- Counterexample showing that the literal expression printed for $x_5$ in Equation (22)
of Subsection 5.1 (which repeats $+\sqrt{-3/4}$ inside both cube roots, yielding
$\omega^2 u_0 + \omega u_0 + i\sqrt{2}$) is not a root of `exampleSextic`. -/
theorem errata_eq22_x5_counterexample :
    exampleSextic.eval
      (omega ^ 2 * exampleRadicalU + omega * exampleRadicalU +
        Complex.I * (Real.sqrt 2 : ℂ)) ≠ 0 := by
  rw [exampleSextic_eq_prod_trigRoots]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 9) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; linarith
    · have := Real.pi_pos; linarith
  have hsin_le : Real.sin (2 * Real.pi / 9) ≤ 1 := Real.sin_le_one (2 * Real.pi / 9)
  have him_lit :
      (omega ^ 2 * exampleRadicalU + omega * exampleRadicalU +
        Complex.I * (Real.sqrt 2 : ℂ)).im =
      Real.sqrt 2 - Real.sin (2 * Real.pi / 9) := by
    have hω : omega ^ 2 + omega = -1 := by linear_combination omega_quad
    have heq : omega ^ 2 * exampleRadicalU + omega * exampleRadicalU +
        Complex.I * (Real.sqrt 2 : ℂ) =
        -exampleRadicalU + Complex.I * (Real.sqrt 2 : ℂ) := by
      calc omega ^ 2 * exampleRadicalU + omega * exampleRadicalU +
            Complex.I * (Real.sqrt 2 : ℂ)
          = (omega ^ 2 + omega) * exampleRadicalU + Complex.I * (Real.sqrt 2 : ℂ) := by ring
        _ = (-1) * exampleRadicalU + Complex.I * (Real.sqrt 2 : ℂ) := by rw [hω]
        _ = -exampleRadicalU + Complex.I * (Real.sqrt 2 : ℂ) := by ring
    rw [heq, exampleRadicalU_def]
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add]
    ring
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hne : ∀ k : Fin 6,
      omega ^ 2 * exampleRadicalU + omega * exampleRadicalU +
        Complex.I * (Real.sqrt 2 : ℂ) ≠ exampleTrigRoot k := by
    intro k hk
    have him := congr_arg Complex.im hk
    rw [him_lit] at him
    fin_cases k
    · change Real.sqrt 2 - Real.sin (2 * Real.pi / 9) = (exampleTrigRoot 0).im at him
      simp only [exampleTrigRoot_0, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.im_ofNat, mul_zero, one_mul,
        zero_add] at him
      linarith
    · change Real.sqrt 2 - Real.sin (2 * Real.pi / 9) = (exampleTrigRoot 1).im at him
      simp only [exampleTrigRoot_1, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.im_ofNat, mul_zero, one_mul,
        zero_add] at him
      linarith
    · change Real.sqrt 2 - Real.sin (2 * Real.pi / 9) = (exampleTrigRoot 2).im at him
      simp only [exampleTrigRoot_2, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im, Complex.im_ofNat, mul_zero,
        one_mul, zero_add] at him
      linarith
    · change Real.sqrt 2 - Real.sin (2 * Real.pi / 9) = (exampleTrigRoot 3).im at him
      simp only [exampleTrigRoot_3, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im, Complex.im_ofNat, mul_zero,
        one_mul, zero_add] at him
      linarith
    · change Real.sqrt 2 - Real.sin (2 * Real.pi / 9) = (exampleTrigRoot 4).im at him
      simp only [exampleTrigRoot_4, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul,
        zero_add] at him
      linarith
    · change Real.sqrt 2 - Real.sin (2 * Real.pi / 9) = (exampleTrigRoot 5).im at him
      simp only [exampleTrigRoot_5, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add] at him
      linarith
  intro hzero
  simp only [mul_eq_zero, sub_eq_zero] at hzero
  rcases hzero with (((((h | h) | h) | h) | h) | h)
  · exact hne 0 h
  · exact hne 1 h
  · exact hne 2 h
  · exact hne 3 h
  · exact hne 4 h
  · exact hne 5 h

end Papers.arxiv_2101_02025

end
