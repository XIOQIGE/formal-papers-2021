module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Papers.arxiv_2110_15913.JacobiSolutions

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Jacobi Entireness, Gauge Symmetries, Operator Conjugations, and Quasi-Rational Eigenfunctions

This module formalizes the second half of Appendix A (`(1488)`–`(A.33)` and Remark A.1 / Table 1)
of Gesztesy, Piorkowski, and Stanfill (`arXiv:2110.15913v1`) under standard Lean axioms, building
on `Papers.«arxiv-2110.15913».JacobiSolutions`.

## Main declarations

* **Entireness and Schwarz reflection in `z ∈ ℂ`**:
  `ascPochhammer_jacobiParamA_mul_neg`, `ascPochhammer_jacobiParamA_mul_neg_jacobiSigma`,
  `differentiable_jacobiY1Neg`, `analyticOnNhd_jacobiY1Neg`, `differentiable_jacobiY2ZeroNeg`,
  `differentiable_jacobiY2Neg`, `analyticOnNhd_jacobiY2Neg`, `differentiable_jacobiY1Pos`,
  `analyticOnNhd_jacobiY1Pos`, `differentiable_jacobiY2ZeroPos`, `differentiable_jacobiY2Pos`,
  `analyticOnNhd_jacobiY2Pos`, together with complex conjugation symmetries `conj_jacobiY1Neg`,
  `conj_jacobiY2ZeroNeg`, `conj_jacobiY2Neg`, `conj_jacobiY1Pos`, `conj_jacobiY2ZeroPos`,
  `conj_jacobiY2Pos`.
* **Gauge symmetries and Sturm–Liouville operator conjugations**:
  `jacobiY1Neg_eq_cpow_mul_jacobiY2Neg`, `jacobiY2Neg_eq_cpow_mul_jacobiY1Neg`,
  `jacobiY1Pos_eq_cpow_mul_jacobiY2Pos`, `jacobiY2Pos_eq_cpow_mul_jacobiY1Pos`, and the three
  conjugation identities `jacobiDiffExpr_conjugate_one_add`, `jacobiDiffExpr_conjugate_one_sub`,
  `jacobiDiffExpr_conjugate_both` (together with real-power variants
  `jacobiDiffExpr_conjugate_one_add_rpow`, `jacobiDiffExpr_conjugate_one_sub_rpow`,
  `jacobiDiffExpr_conjugate_both_rpow`).
* **Remark A.1 and Table 1 quasi-rational eigensolutions**:
  `jacobiPoly_eval_eq_ordinaryHypergeometric_real`, `natDegree_jacobiPoly_lt_iff`,
  `jacobiEigenvalue`, `jacobiDiffExpr_jacobiPoly`, and the four Table 1 eigensolution theorems
  `jacobiDiffExpr_table1_first`, `jacobiDiffExpr_table1_second`, `jacobiDiffExpr_table1_third`,
  `jacobiDiffExpr_table1_fourth` (together with real-power variants
  `jacobiDiffExpr_table1_second_rpow`, `jacobiDiffExpr_table1_third_rpow`,
  `jacobiDiffExpr_table1_fourth_rpow`).

## Source correspondence

* `main.tex`, Appendix A (`\lb{sA}`, lines 1488–1580):
  - `(1488)`–`(1491)`: `ascPochhammer_jacobiParamA_mul_neg`,
    `ascPochhammer_jacobiParamA_mul_neg_jacobiSigma`, entireness of `y_{j,α,β,±1}(·, x)` on `ℂ`,
    and Schwarz reflection symmetry in `z`.
  - `(A.26)`–`(A.29)`: `jacobiY1Neg_eq_cpow_mul_jacobiY2Neg`,
    `jacobiY2Neg_eq_cpow_mul_jacobiY1Neg`, `jacobiY1Pos_eq_cpow_mul_jacobiY2Pos`,
    `jacobiY2Pos_eq_cpow_mul_jacobiY1Pos`.
  - `(A.33)`: `jacobiDiffExpr_conjugate_one_add`, `jacobiDiffExpr_conjugate_one_add_rpow`,
    `jacobiDiffExpr_conjugate_one_sub`, `jacobiDiffExpr_conjugate_one_sub_rpow`,
    `jacobiDiffExpr_conjugate_both`, `jacobiDiffExpr_conjugate_both_rpow`.
  - Remark A.1 (`\lb{rA1}`, `(1529)`, `(1535)`, `(1537)`, `(1541)`, Table 1):
    `jacobiPoly_eval_eq_ordinaryHypergeometric_real`, `natDegree_jacobiPoly_lt_iff`,
    `jacobiEigenvalue`, `jacobiDiffExpr_jacobiPoly`, and `jacobiDiffExpr_table1_first` through
    `jacobiDiffExpr_table1_fourth_rpow`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Polynomial Set
open scoped ComplexConjugate ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Entireness in `z ∈ ℂ` and Complex Conjugation Symmetry -/

/-- Explicit polynomial representation of the Pochhammer product
`(a_{μ,ν,σ})_n (a_{μ,ν,-σ})_n = ∏_{k < n} (((1 + μ + ν + 2 k)^2 - σ^2) / 4)`. -/
theorem ascPochhammer_jacobiParamA_mul_neg (μ ν σ : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (jacobiParamA μ ν σ) *
        (ascPochhammer ℂ n).eval (jacobiParamA μ ν (-σ)) =
      ∏ k ∈ Finset.range n, (((1 + μ + ν + 2 * (k : ℂ)) ^ 2 - σ ^ 2) / 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Finset.prod_range_succ]
    have hstep : (jacobiParamA μ ν σ + n) * (jacobiParamA μ ν (-σ) + n) =
        ((1 + μ + ν + 2 * (n : ℂ)) ^ 2 - σ ^ 2) / 4 := by
      simp only [jacobiParamA_apply]; ring
    linear_combination (jacobiParamA μ ν σ + n) * (jacobiParamA μ ν (-σ) + n) * ih +
      (∏ k ∈ Finset.range n, (((1 + μ + ν + 2 * (k : ℂ)) ^ 2 - σ ^ 2) / 4)) * hstep

/-- Polynomial dependence of the paired Pochhammer product on `z ∈ ℂ`:
`(a_{μ,ν,σ_{α,β}(z)})_n (a_{μ,ν,-σ_{α,β}(z)})_n =`
`∏_{k < n} (((1 + μ + ν + 2 k)^2 - (1 + α + β)^2 - 4 z) / 4)`. -/
theorem ascPochhammer_jacobiParamA_mul_neg_jacobiSigma (α β : ℝ) (μ ν : ℂ) (z : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (jacobiParamA μ ν (jacobiSigma α β z)) *
        (ascPochhammer ℂ n).eval (jacobiParamA μ ν (-jacobiSigma α β z)) =
      ∏ k ∈ Finset.range n,
        (((1 + μ + ν + 2 * (k : ℂ)) ^ 2 - ((1 + α + β : ℝ) : ℂ) ^ 2 - 4 * z) / 4) := by
  rw [ascPochhammer_jacobiParamA_mul_neg, jacobiSigma_sq]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  ring

private def jacobiPochPoly (α β : ℝ) (μ ν : ℂ) (n : ℕ) (w z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n,
    (((1 + μ + ν + 2 * w + 2 * (k : ℂ)) ^ 2 - ((1 + α + β : ℝ) : ℂ) ^ 2 - 4 * z) / 4)

private lemma jacobiPochPoly_eq (α β : ℝ) (μ ν : ℂ) (n : ℕ) (w z : ℂ) :
    (ascPochhammer ℂ n).eval (jacobiParamA μ ν (jacobiSigma α β z) + w) *
        (ascPochhammer ℂ n).eval (jacobiParamA μ ν (-jacobiSigma α β z) + w) =
      jacobiPochPoly α β μ ν n w z := by
  have h1 : jacobiParamA μ ν (jacobiSigma α β z) + w =
      jacobiParamA (μ + 2 * w) ν (jacobiSigma α β z) := by
    simp only [jacobiParamA_apply]; ring
  have h2 : jacobiParamA μ ν (-jacobiSigma α β z) + w =
      jacobiParamA (μ + 2 * w) ν (-jacobiSigma α β z) := by
    simp only [jacobiParamA_apply]; ring
  rw [h1, h2, ascPochhammer_jacobiParamA_mul_neg_jacobiSigma, jacobiPochPoly]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  ring

private lemma frobeniusLogCoeff_jacobi_eq_sum (α β : ℝ) (μ ν : ℂ) (z : ℂ) (n : ℕ) :
    frobeniusLogCoeff (jacobiParamA μ ν (jacobiSigma α β z))
        (jacobiParamA μ ν (-jacobiSigma α β z)) n =
      (∑ i ∈ Finset.range n,
        (∏ j ∈ (Finset.range n).erase i,
          (((1 + μ + ν + 2 * (j : ℂ)) ^ 2 - ((1 + α + β : ℝ) : ℂ) ^ 2 - 4 * z) / 4)) *
        (1 + μ + ν + 2 * (i : ℂ))) -
      2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
        ∏ k ∈ Finset.range n,
          (((1 + μ + ν + 2 * (k : ℂ)) ^ 2 - ((1 + α + β : ℝ) : ℂ) ^ 2 - 4 * z) / 4) := by
  have hfun : (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (jacobiParamA μ ν (jacobiSigma α β z) + w) *
      (ascPochhammer ℂ n).eval (jacobiParamA μ ν (-jacobiSigma α β z) + w)) =
      fun w ↦ jacobiPochPoly α β μ ν n w z := funext fun w ↦ jacobiPochPoly_eq α β μ ν n w z
  have hderiv : HasDerivAt (fun w : ℂ ↦ jacobiPochPoly α β μ ν n w z)
      (∑ i ∈ Finset.range n,
        (∏ j ∈ (Finset.range n).erase i,
          (((1 + μ + ν + 2 * (j : ℂ)) ^ 2 - ((1 + α + β : ℝ) : ℂ) ^ 2 - 4 * z) / 4)) *
        (1 + μ + ν + 2 * (i : ℂ))) 0 := by
    have hfac : ∀ i ∈ Finset.range n, HasDerivAt
        (fun w : ℂ ↦
          (((1 + μ + ν + 2 * w + 2 * (i : ℂ)) ^ 2 - ((1 + α + β : ℝ) : ℂ) ^ 2 - 4 * z) / 4))
        (1 + μ + ν + 2 * (i : ℂ)) 0 := fun i _ ↦ by
      have hid : HasDerivAt (fun w : ℂ ↦ 1 + μ + ν + 2 * w + 2 * (i : ℂ)) 2 0 := by
        have hlin : (fun w : ℂ ↦ 1 + μ + ν + 2 * w + 2 * (i : ℂ)) =
            fun w ↦ 2 * w + (1 + μ + ν + 2 * (i : ℂ)) := by ext w; ring
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).add_const
          (1 + μ + ν + 2 * (i : ℂ))
      have hsq : HasDerivAt (fun w : ℂ ↦ (1 + μ + ν + 2 * w + 2 * (i : ℂ)) ^ 2)
          (2 * (1 + μ + ν + 2 * (0 : ℂ) + 2 * (i : ℂ)) ^ 1 * 2) 0 :=
        hid.pow 2
      refine (((hsq.sub_const (((1 + α + β : ℝ) : ℂ) ^ 2)).sub_const (4 * z)).div_const
        4).congr_deriv ?_
      ring
    have hprod := HasDerivAt.fun_finsetProd hfac
    simpa only [jacobiPochPoly, mul_zero, add_zero, smul_eq_mul] using hprod
  rw [frobeniusLogCoeff_def, hfun, hderiv.deriv]
  have hprod_eq := ascPochhammer_jacobiParamA_mul_neg_jacobiSigma α β μ ν z n
  linear_combination -(2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹)) * hprod_eq

private lemma differentiable_jacobiPochProd (α β : ℝ) (μ ν : ℂ) (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦
      (ascPochhammer ℂ n).eval (jacobiParamA μ ν (jacobiSigma α β z)) *
        (ascPochhammer ℂ n).eval (jacobiParamA μ ν (-jacobiSigma α β z))) := by
  rw [funext fun z ↦ ascPochhammer_jacobiParamA_mul_neg_jacobiSigma α β μ ν z n]
  exact Differentiable.fun_finsetProd fun k _ ↦
    ((differentiable_const _).sub ((differentiable_const 4).mul differentiable_id)).div_const 4

private lemma differentiable_frobeniusLogCoeff_jacobi (α β : ℝ) (μ ν : ℂ) (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦
      frobeniusLogCoeff (jacobiParamA μ ν (jacobiSigma α β z))
        (jacobiParamA μ ν (-jacobiSigma α β z)) n) := by
  rw [funext fun z ↦ frobeniusLogCoeff_jacobi_eq_sum α β μ ν z n]
  refine Differentiable.sub ?_ ?_
  · exact Differentiable.fun_sum fun i _ ↦ (Differentiable.fun_finsetProd fun j _ ↦
      ((differentiable_const _).sub ((differentiable_const 4).mul differentiable_id)).div_const 4
      ).mul_const _
  · exact (Differentiable.fun_finsetProd fun k _ ↦
      ((differentiable_const _).sub ((differentiable_const 4).mul differentiable_id)).div_const 4
      ).const_mul _

private lemma norm_ascPochhammer_eval_le' (a : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval (‖a‖ + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hle : ‖a + (n : ℂ)‖ ≤ (‖a‖ + 1) + (n : ℝ) := by
      have h1 := norm_add_le a (n : ℂ); rw [Complex.norm_natCast] at h1; linarith
    exact mul_le_mul ih hle (norm_nonneg _) (ascPochhammer_pos n (‖a‖ + 1) (by positivity)).le

private lemma norm_ascPochhammer_deriv_eval_le' (a : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).derivative.eval a‖ ≤ (n : ℝ) * (ascPochhammer ℝ n).eval (‖a‖ + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul,
      derivative_add, derivative_X, derivative_natCast, add_zero, eval_one, mul_one,
      eval_add, eval_X, eval_natCast, ascPochhammer_succ_eval, Nat.cast_succ]
    have hpos := (ascPochhammer_pos n (‖a‖ + 1) (by positivity)).le
    have h1 : ‖a + (n : ℂ)‖ ≤ ‖a‖ + 1 + (n : ℝ) := by
      have h := norm_add_le a (n : ℂ); rw [Complex.norm_natCast] at h; linarith
    refine ((norm_add_le _ _).trans (by rw [norm_mul])).trans ?_
    calc ‖(ascPochhammer ℂ n).derivative.eval a‖ * ‖a + (n : ℂ)‖ + ‖(ascPochhammer ℂ n).eval a‖
        ≤ ((n : ℝ) * (ascPochhammer ℝ n).eval (‖a‖ + 1)) * (‖a‖ + 1 + (n : ℝ)) +
            (ascPochhammer ℝ n).eval (‖a‖ + 1) * (‖a‖ + 1 + (n : ℝ)) :=
          add_le_add (mul_le_mul ih h1 (norm_nonneg _) (by positivity))
            ((norm_ascPochhammer_eval_le' a n).trans
              (le_mul_of_one_le_right hpos
                (by linarith [norm_nonneg a, Nat.cast_nonneg (α := ℝ) n])))
      _ = ((n : ℝ) + 1) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) * (‖a‖ + 1 + (n : ℝ))) := by ring

private lemma norm_jacobiSigma_le (α β : ℝ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖jacobiSigma α β z‖ ≤ ‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R := by
  rw [jacobiSigma_apply]
  have hnorm : ‖((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z‖ ≤
      (‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R) ^ 2 := by
    have h1 : ‖((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z‖ ≤ ‖((1 + α + β : ℝ) : ℂ)‖ ^ 2 + 4 * R := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, norm_mul, Complex.norm_ofNat]; linarith
    have hsq : (‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R) ^ 2 =
        ‖((1 + α + β : ℝ) : ℂ)‖ ^ 2 + 4 * ‖((1 + α + β : ℝ) : ℂ)‖ * Real.sqrt R + 4 * R := by
      rw [add_sq]; ring_nf; rw [Real.sq_sqrt hR]
    nlinarith [norm_nonneg ((1 + α + β : ℝ) : ℂ), Real.sqrt_nonneg R]
  have hcp : ‖(((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z) ^ (1 / 2 : ℂ)‖ ≤
      ‖((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z‖ ^ (1 / 2 : ℝ) := by
    set w : ℂ := ((1 + α + β : ℝ) : ℂ) ^ 2 + 4 * z
    by_cases hw : w = 0
    · simp [hw]
    · rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, mul_re,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ofReal_re, ofReal_im, mul_zero, sub_zero,
        Complex.log_re, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  refine hcp.trans ((Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)).trans ?_)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

private lemma ascPochhammer_real_mono (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (ascPochhammer_pos n b (by linarith)).le

private lemma norm_jacobiPochProd_le (α β : ℝ) (μ ν : ℂ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ}
    (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval (jacobiParamA μ ν (jacobiSigma α β z)) *
        (ascPochhammer ℂ n).eval (jacobiParamA μ ν (-jacobiSigma α β z))‖ ≤
      (ascPochhammer ℝ n).eval
        (‖1 + μ + ν‖ + ‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R + 1) ^ 2 := by
  have hsig := norm_jacobiSigma_le α β hR hz
  have hp1 : ‖jacobiParamA μ ν (jacobiSigma α β z)‖ + 1 ≤
      ‖1 + μ + ν‖ + ‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R + 1 := by
    rw [jacobiParamA_apply, norm_div, Complex.norm_ofNat]
    have htri : ‖1 + μ + ν + jacobiSigma α β z‖ ≤
        ‖1 + μ + ν‖ + (‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R) :=
      (norm_add_le (1 + μ + ν) (jacobiSigma α β z)).trans (add_le_add_right hsig ‖1 + μ + ν‖)
    linarith [norm_nonneg (1 + μ + ν), Real.sqrt_nonneg R, norm_nonneg ((1 + α + β : ℝ) : ℂ)]
  have hp2 : ‖jacobiParamA μ ν (-jacobiSigma α β z)‖ + 1 ≤
      ‖1 + μ + ν‖ + ‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R + 1 := by
    rw [jacobiParamA_apply, norm_div, Complex.norm_ofNat]
    have htri : ‖1 + μ + ν + -jacobiSigma α β z‖ ≤
        ‖1 + μ + ν‖ + (‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R) :=
      (norm_add_le (1 + μ + ν) (-jacobiSigma α β z)).trans
        (by rw [norm_neg]; exact add_le_add_right hsig ‖1 + μ + ν‖)
    linarith [norm_nonneg (1 + μ + ν), Real.sqrt_nonneg R, norm_nonneg ((1 + α + β : ℝ) : ℂ)]
  rw [norm_mul, sq]
  exact mul_le_mul
    ((norm_ascPochhammer_eval_le' _ n).trans (ascPochhammer_real_mono n (by positivity) hp1))
    ((norm_ascPochhammer_eval_le' _ n).trans (ascPochhammer_real_mono n (by positivity) hp2))
    (norm_nonneg _) (ascPochhammer_pos n _ (by positivity)).le

private lemma norm_frobeniusLogCoeff_div_le' (a b : ℂ) (n : ℕ) :
    ‖frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2)‖ ≤
      4 * (n : ℝ) * ordinaryHypergeometricCoefficient (‖a‖ + 1) (‖b‖ + 1) (1 : ℝ) n := by
  have h1_eval : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := ascPochhammer_eval_one ℝ n
  have hposA := (ascPochhammer_pos n (‖a‖ + 1) (by positivity)).le
  have hharm : ‖∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹‖ ≤ (n : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range n, ‖((j : ℂ) + 1)⁻¹‖
        ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_inv, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl,
            Complex.norm_natCast]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
      _ = (n : ℝ) := by simp
  have hnum : ‖frobeniusLogCoeff a b n‖ ≤
      4 * (n : ℝ) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) * (ascPochhammer ℝ n).eval (‖b‖ + 1)) := by
    rw [frobeniusLogCoeff_eq_poly_deriv]
    have ht1 : ‖(ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval b‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) * (ascPochhammer ℝ n).eval (‖b‖ + 1)) := by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul (norm_ascPochhammer_deriv_eval_le' a n) (norm_ascPochhammer_eval_le' b n)
        (norm_nonneg _) (by positivity)
    have ht2 : ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval b‖ ≤
        (n : ℝ) * ((ascPochhammer ℝ n).eval (‖a‖ + 1) * (ascPochhammer ℝ n).eval (‖b‖ + 1)) := by
      rw [norm_mul]
      exact (mul_le_mul (norm_ascPochhammer_eval_le' a n) (norm_ascPochhammer_deriv_eval_le' b n)
        (norm_nonneg _) hposA).trans_eq (by ring)
    have ht3 : ‖2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) *
          (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b‖ ≤
        2 * (n : ℝ) *
          ((ascPochhammer ℝ n).eval (‖a‖ + 1) * (ascPochhammer ℝ n).eval (‖b‖ + 1)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hharm zero_le_two)
        (norm_ascPochhammer_eval_le' a n) (norm_nonneg _) (by positivity))
        (norm_ascPochhammer_eval_le' b n) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans (by linarith)
  have hfac_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  rw [norm_div, norm_pow, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
  simp only [ordinaryHypergeometricCoefficient, h1_eval]; field_simp [hfac_pos.ne']

private lemma norm_frobeniusLogCoeff_jacobi_le (α β : ℝ) (μ ν : ℂ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ}
    (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖frobeniusLogCoeff (jacobiParamA μ ν (jacobiSigma α β z))
        (jacobiParamA μ ν (-jacobiSigma α β z)) n / ((n ! : ℂ) ^ 2)‖ ≤
      4 * (n : ℝ) * ordinaryHypergeometricCoefficient
        (‖1 + μ + ν‖ + ‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R + 1)
        (‖1 + μ + ν‖ + ‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R + 1) (1 : ℝ) n := by
  set M : ℝ := ‖1 + μ + ν‖ + ‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R + 1
  have hsig := norm_jacobiSigma_le α β hR hz
  have h1_le : ‖jacobiParamA μ ν (jacobiSigma α β z)‖ + 1 ≤ M := by
    rw [jacobiParamA_apply, norm_div, Complex.norm_ofNat]
    have htri : ‖1 + μ + ν + jacobiSigma α β z‖ ≤
        ‖1 + μ + ν‖ + (‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R) :=
      (norm_add_le (1 + μ + ν) (jacobiSigma α β z)).trans (add_le_add_right hsig ‖1 + μ + ν‖)
    linarith [norm_nonneg (1 + μ + ν), Real.sqrt_nonneg R, norm_nonneg ((1 + α + β : ℝ) : ℂ)]
  have h2_le : ‖jacobiParamA μ ν (-jacobiSigma α β z)‖ + 1 ≤ M := by
    rw [jacobiParamA_apply, norm_div, Complex.norm_ofNat]
    have htri : ‖1 + μ + ν + -jacobiSigma α β z‖ ≤
        ‖1 + μ + ν‖ + (‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R) :=
      (norm_add_le (1 + μ + ν) (-jacobiSigma α β z)).trans
        (by rw [norm_neg]; exact add_le_add_right hsig ‖1 + μ + ν‖)
    linarith [norm_nonneg (1 + μ + ν), Real.sqrt_nonneg R, norm_nonneg ((1 + α + β : ℝ) : ℂ)]
  refine (norm_frobeniusLogCoeff_div_le' _ _ n).trans ?_
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one ℝ n]
  have hm1 := ascPochhammer_real_mono n (by positivity) h1_le
  have hm2 := ascPochhammer_real_mono n (by positivity) h2_le
  have hpb : 0 ≤ (ascPochhammer ℝ n).eval (‖jacobiParamA μ ν (-jacobiSigma α β z)‖ + 1) :=
    (ascPochhammer_pos n _ (by positivity)).le
  have hpm : 0 ≤ (ascPochhammer ℝ n).eval M := (ascPochhammer_pos n M (by positivity)).le
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfac_inv : (0 : ℝ) ≤ (n ! : ℝ)⁻¹ := by positivity
  have hprod_le : (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval _ * (ascPochhammer ℝ n).eval _ *
        (n ! : ℝ)⁻¹ ≤
      (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval M * (ascPochhammer ℝ n).eval M * (n ! : ℝ)⁻¹ :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm1 hfac_inv) hm2 hpb
      (mul_nonneg hfac_inv hpm)) le_rfl hfac_inv (mul_nonneg (mul_nonneg hfac_inv hpm) hpm)
  calc 4 * (n : ℝ) * ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval _ * (ascPochhammer ℝ n).eval _ *
        (n ! : ℝ)⁻¹)
      ≤ 4 * (n : ℝ) * ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval M * (ascPochhammer ℝ n).eval M *
          (n ! : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 4 * (n : ℝ) * ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval M * (ascPochhammer ℝ n).eval M *
        ((n ! : ℝ))⁻¹) := by field_simp [hfac_ne]

private lemma ascPochhammer_eval_ofReal' (n : ℕ) (r : ℝ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = Complex.ofReal ((ascPochhammer ℝ n).eval r) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma summable_norm_hgCoeff_complex (a b c : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n‖ * r ^ n) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((ordinaryHypergeometricSeries ℂ a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr0]

private lemma summable_euler_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * ordinaryHypergeometricCoefficient a b (1 : ℝ) n * r ^ n) := by
  have heul := (Complex.hasSum_eulerThetaOp_ball zero_lt_one
    (fun u hu ↦ hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) 1 hu)
    (z := (r : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg hr0])).summable
  refine heul.norm.congr fun n ↦ ?_
  have hc_nonneg : 0 ≤ ordinaryHypergeometricCoefficient a b (1 : ℝ) n := by
    simp only [ordinaryHypergeometricCoefficient]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (ascPochhammer_pos n a ha).le) (ascPochhammer_pos n b hb).le)
      (inv_nonneg.mpr (ascPochhammer_pos n 1 zero_lt_one).le)
  have hcast : ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) 1 n =
      Complex.ofReal (ordinaryHypergeometricCoefficient a b (1 : ℝ) n) := by
    rw [ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient, ← Complex.ofReal_one,
      ascPochhammer_eval_ofReal', ascPochhammer_eval_ofReal', ascPochhammer_eval_ofReal']
    push_cast; rfl
  rw [norm_mul, norm_mul, hcast, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hc_nonneg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]

private lemma differentiable_jacobiHG_param (α β : ℝ) (μ ν c : ℂ) {ξ : ℝ} (hξ : |ξ| < 1) :
    Differentiable ℂ (fun z : ℂ ↦
      ordinaryHypergeometric (jacobiParamA μ ν (jacobiSigma α β z))
        (jacobiParamA μ ν (-jacobiSigma α β z)) c (ξ : ℂ)) := by
  have hξ_norm : ‖(ξ : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have htsum : ∀ z : ℂ,
      ordinaryHypergeometric (jacobiParamA μ ν (jacobiSigma α β z))
          (jacobiParamA μ ν (-jacobiSigma α β z)) c (ξ : ℂ) =
        ∑' n : ℕ, ((n !⁻¹ : ℂ) * ((ascPochhammer ℂ n).eval c)⁻¹ * (ξ : ℂ) ^ n) *
          ((ascPochhammer ℂ n).eval (jacobiParamA μ ν (jacobiSigma α β z)) *
            (ascPochhammer ℂ n).eval (jacobiParamA μ ν (-jacobiSigma α β z))) := fun z ↦ by
    rw [(hasSum_ordinaryHypergeometric _ _ c hξ_norm).tsum_eq.symm]
    refine tsum_congr fun n ↦ ?_
    simp only [ordinaryHypergeometricCoefficient]; ring
  rw [funext htsum]
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  have hR0 : 0 ≤ R := by positivity
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right]; linarith
  set M : ℝ := ‖1 + μ + ν‖ + ‖((1 + α + β : ℝ) : ℂ)‖ + 2 * Real.sqrt R + 1
  have hM : 0 < M := by positivity
  let u : ℕ → ℝ := fun n ↦ ‖(n !⁻¹ : ℂ) * ((ascPochhammer ℂ n).eval c)⁻¹ * (ξ : ℂ) ^ n‖ *
    (ascPochhammer ℝ n).eval M ^ 2
  have hu : Summable u := by
    refine (summable_norm_hgCoeff_complex (M : ℂ) (M : ℂ) c (abs_nonneg ξ) hξ).congr fun n ↦ ?_
    have hmp : 0 ≤ (ascPochhammer ℝ n).eval M := (ascPochhammer_pos n M hM).le
    dsimp only [u]
    rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_ofReal' n M, norm_mul, norm_mul,
      norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hmp, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun z : ℂ ↦
      ((n !⁻¹ : ℂ) * ((ascPochhammer ℂ n).eval c)⁻¹ * (ξ : ℂ) ^ n) *
        ((ascPochhammer ℂ n).eval (jacobiParamA μ ν (jacobiSigma α β z)) *
          (ascPochhammer ℂ n).eval (jacobiParamA μ ν (-jacobiSigma α β z))))
      (Metric.ball 0 R) := fun n ↦
    ((differentiable_jacobiPochProd α β μ ν n).const_mul _).differentiableOn
  have hd_on := Complex.differentiableOn_tsum_of_summable_norm hu hf_diff Metric.isOpen_ball
    (fun n z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_jacobiPochProd_le α β μ ν hR0 hz.le n)
        (norm_nonneg _))
  exact hd_on.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY1Neg α β z x` is entire on `ℂ`. -/
theorem differentiable_jacobiY1Neg (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiY1Neg α β z x) := by
  have hξ := mapsTo_half_one_add hx
  exact differentiable_jacobiHG_param α β α β (1 + (β : ℂ)) (by rw [abs_of_pos hξ.1]; exact hξ.2)

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY1Neg α β z x` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_jacobiY1Neg (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ jacobiY1Neg α β z x) Set.univ :=
  (differentiable_jacobiY1Neg α β hx).differentiableOn.analyticOnNhd isOpen_univ

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY2ZeroNeg α z x` is entire on `ℂ`. -/
theorem differentiable_jacobiY2ZeroNeg (α : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiY2ZeroNeg α z x) := by
  have hξ := mapsTo_half_one_add hx
  have habs : |(1 + x) / 2| < 1 := by rw [abs_of_pos hξ.1]; exact hξ.2
  simp_rw [jacobiY2ZeroNeg_apply, hgW20Ln_apply]
  refine ((differentiable_jacobiHG_param α 0 α 0 1 habs).mul_const _).add ?_
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  have hR0 : 0 ≤ R := by positivity
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right]; linarith
  set M : ℝ := ‖1 + (α : ℂ) + (0 : ℂ)‖ + ‖((1 + α + 0 : ℝ) : ℂ)‖ + 2 * Real.sqrt R + 1
  let u : ℕ → ℝ := fun n ↦
    4 * (n : ℝ) * ordinaryHypergeometricCoefficient M M (1 : ℝ) n * ((1 + x) / 2) ^ n
  have hu : Summable u :=
    ((summable_euler_pos (by positivity : 0 < M) (by positivity : 0 < M)
      hξ.1.le hξ.2).mul_left 4).congr fun n ↦ by dsimp only [u]; ring
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun z : ℂ ↦
      frobeniusLogCoeff (jacobiParamA α 0 (jacobiSigma α 0 z))
        (jacobiParamA α 0 (-jacobiSigma α 0 z)) n / ((n ! : ℂ) ^ 2) *
        (((1 + x) / 2 : ℝ) : ℂ) ^ n) (Metric.ball 0 R) := fun n ↦
    (((differentiable_frobeniusLogCoeff_jacobi α 0 α 0 n).div_const _).mul_const _).differentiableOn
  have hd_on := Complex.differentiableOn_tsum_of_summable_norm hu hf_diff Metric.isOpen_ball
    (fun n z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hξ.1.le]
      exact mul_le_mul_of_nonneg_right (norm_frobeniusLogCoeff_jacobi_le α 0 α 0 hR0 hz.le n)
        (pow_nonneg hξ.1.le n))
  exact hd_on.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY2Neg α β z x` is entire on `ℂ` for all `α, β : ℝ`. -/
theorem differentiable_jacobiY2Neg (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiY2Neg α β z x) := by
  by_cases hβ : β = 0
  · subst hβ
    simpa [funext fun z ↦ jacobiY2Neg_zero α z x] using differentiable_jacobiY2ZeroNeg α hx
  · have hfun : (fun z : ℂ ↦ jacobiY2Neg α β z x) = fun z ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        ordinaryHypergeometric (jacobiParamA α (-β) (jacobiSigma α β z))
          (jacobiParamA α (-β) (-jacobiSigma α β z)) (1 - (β : ℂ)) (((1 + x) / 2 : ℝ) : ℂ) :=
      funext fun z ↦ jacobiY2Neg_of_ne_zero hβ z x
    rw [hfun]
    have hξ := mapsTo_half_one_add hx
    exact (differentiable_jacobiHG_param α β α (-β) (1 - (β : ℂ))
      (by rw [abs_of_pos hξ.1]; exact hξ.2)).const_mul _

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY2Neg α β z x` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_jacobiY2Neg (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ jacobiY2Neg α β z x) Set.univ :=
  (differentiable_jacobiY2Neg α β hx).differentiableOn.analyticOnNhd isOpen_univ

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY1Pos α β z x` is entire on `ℂ`. -/
theorem differentiable_jacobiY1Pos (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiY1Pos α β z x) := by
  simp_rw [jacobiY1Pos_eq_jacobiY1Neg]
  exact differentiable_jacobiY1Neg β α (mapsTo_neg_Ioo hx)

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY1Pos α β z x` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_jacobiY1Pos (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ jacobiY1Pos α β z x) Set.univ :=
  (differentiable_jacobiY1Pos α β hx).differentiableOn.analyticOnNhd isOpen_univ

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY2ZeroPos β z x` is entire on `ℂ`. -/
theorem differentiable_jacobiY2ZeroPos (β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiY2ZeroPos β z x) := by
  simp_rw [jacobiY2ZeroPos_eq_jacobiY2ZeroNeg]
  exact differentiable_jacobiY2ZeroNeg β (mapsTo_neg_Ioo hx)

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY2Pos α β z x` is entire on `ℂ` for all `α, β : ℝ`. -/
theorem differentiable_jacobiY2Pos (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiY2Pos α β z x) := by
  simp_rw [jacobiY2Pos_eq_jacobiY2Neg]
  exact differentiable_jacobiY2Neg β α (mapsTo_neg_Ioo hx)

/-- For fixed `x ∈ (-1, 1)`, `z ↦ jacobiY2Pos α β z x` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_jacobiY2Pos (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ jacobiY2Pos α β z x) Set.univ :=
  (differentiable_jacobiY2Pos α β hx).differentiableOn.analyticOnNhd isOpen_univ

private lemma conj_jacobiHG_param (α β μ ν c : ℝ) (z : ℂ) {ξ : ℝ} (hξ : |ξ| < 1) :
    conj (ordinaryHypergeometric (jacobiParamA (μ : ℂ) (ν : ℂ) (jacobiSigma α β z))
        (jacobiParamA (μ : ℂ) (ν : ℂ) (-jacobiSigma α β z)) (c : ℂ) (ξ : ℂ)) =
      ordinaryHypergeometric (jacobiParamA (μ : ℂ) (ν : ℂ) (jacobiSigma α β (conj z)))
        (jacobiParamA (μ : ℂ) (ν : ℂ) (-jacobiSigma α β (conj z))) (c : ℂ) (ξ : ℂ) := by
  have hξ_norm : ‖(ξ : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rw [(hasSum_ordinaryHypergeometric _ _ (c : ℂ) hξ_norm).tsum_eq.symm,
    (hasSum_ordinaryHypergeometric _ _ (c : ℂ) hξ_norm).tsum_eq.symm, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  have hpoch : ∀ z' : ℂ, ordinaryHypergeometricCoefficient
      (jacobiParamA (μ : ℂ) (ν : ℂ) (jacobiSigma α β z'))
      (jacobiParamA (μ : ℂ) (ν : ℂ) (-jacobiSigma α β z')) (c : ℂ) n * (ξ : ℂ) ^ n =
      ((n !⁻¹ : ℂ) * ((ascPochhammer ℂ n).eval (c : ℂ))⁻¹ * (ξ : ℂ) ^ n) *
        ∏ k ∈ Finset.range n,
          (((1 + (μ : ℂ) + (ν : ℂ) + 2 * (k : ℂ)) ^ 2 -
            ((1 + α + β : ℝ) : ℂ) ^ 2 - 4 * z') / 4) := fun z' ↦ by
    rw [← ascPochhammer_jacobiParamA_mul_neg_jacobiSigma α β (μ : ℂ) (ν : ℂ) z' n]
    simp only [ordinaryHypergeometricCoefficient]; ring
  rw [hpoch z, hpoch (conj z), map_mul, map_mul, map_mul, map_inv₀, map_inv₀, map_natCast,
    ascPochhammer_eval_ofReal' n c, Complex.conj_ofReal, map_pow, Complex.conj_ofReal,
    map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [map_div₀, map_sub, map_pow, map_add, map_mul, map_one, map_ofNat, map_natCast,
    Complex.conj_ofReal]

/-- Schwarz reflection symmetry `conj (jacobiY1Neg α β z x) = jacobiY1Neg α β (conj z) x`
for `x ∈ (-1, 1)`. -/
theorem conj_jacobiY1Neg (α β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    conj (jacobiY1Neg α β z x) = jacobiY1Neg α β (conj z) x := by
  have hξ := mapsTo_half_one_add hx
  rw [jacobiY1Neg_apply, jacobiY1Neg_apply]
  have hc := conj_jacobiHG_param α β α β (1 + β) z (by rw [abs_of_pos hξ.1]; exact hξ.2)
  simpa only [ofReal_add, ofReal_one] using hc

/-- Schwarz reflection symmetry `conj (jacobiY2ZeroNeg α z x) = jacobiY2ZeroNeg α (conj z) x`
for `x ∈ (-1, 1)`. -/
theorem conj_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    conj (jacobiY2ZeroNeg α z x) = jacobiY2ZeroNeg α (conj z) x := by
  have hξ := mapsTo_half_one_add hx
  have habs : |(1 + x) / 2| < 1 := by rw [abs_of_pos hξ.1]; exact hξ.2
  rw [jacobiY2ZeroNeg_apply, hgW20Ln_apply, jacobiY2ZeroNeg_apply, hgW20Ln_apply, map_add,
    map_mul, Complex.conj_ofReal, Complex.conj_tsum]
  have hF := conj_jacobiHG_param α 0 α 0 1 z habs
  simp only [ofReal_zero, ofReal_one] at hF
  rw [hF]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_div₀, map_pow, map_natCast, map_pow, Complex.conj_ofReal,
    frobeniusLogCoeff_jacobi_eq_sum α 0 (α : ℂ) 0 z n,
    frobeniusLogCoeff_jacobi_eq_sum α 0 (α : ℂ) 0 (conj z) n]
  simp only [map_sub, map_mul, map_sum, map_prod, map_div₀, map_pow, map_add, map_one,
    map_inv₀, map_ofNat, map_natCast, Complex.conj_ofReal, map_zero]

/-- Schwarz reflection symmetry `conj (jacobiY2Neg α β z x) = jacobiY2Neg α β (conj z) x`
for `x ∈ (-1, 1)`. -/
theorem conj_jacobiY2Neg (α β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    conj (jacobiY2Neg α β z x) = jacobiY2Neg α β (conj z) x := by
  by_cases hβ : β = 0
  · subst hβ
    simpa only [jacobiY2Neg_zero] using conj_jacobiY2ZeroNeg α z hx
  · rw [jacobiY2Neg_of_ne_zero hβ, jacobiY2Neg_of_ne_zero hβ, map_mul]
    have hx1 : 0 ≤ 1 + x := by linarith [hx.1]
    have hpow : conj (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ))) = ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx1, Complex.conj_ofReal]
    have hξ := mapsTo_half_one_add hx
    have hF := conj_jacobiHG_param α β α (-β) (1 - β) z (by rw [abs_of_pos hξ.1]; exact hξ.2)
    simp only [ofReal_sub, ofReal_neg, ofReal_one] at hF
    rw [hpow, hF]

/-- Schwarz reflection symmetry `conj (jacobiY1Pos α β z x) = jacobiY1Pos α β (conj z) x`
for `x ∈ (-1, 1)`. -/
theorem conj_jacobiY1Pos (α β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    conj (jacobiY1Pos α β z x) = jacobiY1Pos α β (conj z) x := by
  rw [jacobiY1Pos_eq_jacobiY1Neg, jacobiY1Pos_eq_jacobiY1Neg]
  exact conj_jacobiY1Neg β α z (mapsTo_neg_Ioo hx)

/-- Schwarz reflection symmetry `conj (jacobiY2ZeroPos β z x) = jacobiY2ZeroPos β (conj z) x`
for `x ∈ (-1, 1)`. -/
theorem conj_jacobiY2ZeroPos (β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    conj (jacobiY2ZeroPos β z x) = jacobiY2ZeroPos β (conj z) x := by
  rw [jacobiY2ZeroPos_eq_jacobiY2ZeroNeg, jacobiY2ZeroPos_eq_jacobiY2ZeroNeg]
  exact conj_jacobiY2ZeroNeg β z (mapsTo_neg_Ioo hx)

/-- Schwarz reflection symmetry `conj (jacobiY2Pos α β z x) = jacobiY2Pos α β (conj z) x`
for `x ∈ (-1, 1)`. -/
theorem conj_jacobiY2Pos (α β : ℝ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    conj (jacobiY2Pos α β z x) = jacobiY2Pos α β (conj z) x := by
  rw [jacobiY2Pos_eq_jacobiY2Neg, jacobiY2Pos_eq_jacobiY2Neg]
  exact conj_jacobiY2Neg β α z (mapsTo_neg_Ioo hx)

/-! ### 2. Gauge Symmetries and Sturm–Liouville Operator Conjugations -/

/-- Gauge identity near `x = -1`:
`y_{1,α,β,-1}(z, x) = (1 + x)^{-β} y_{2,α,-β,-1}(z + (1 + α) β, x)` for `β ≠ 0` and `-1 < x`. -/
theorem jacobiY1Neg_eq_cpow_mul_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (z : ℂ) {x : ℝ}
    (hx : -1 < x) :
    jacobiY1Neg α β z x =
      ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiY2Neg α (-β) (z + ((1 + α) * β : ℝ)) x := by
  have hx1_ne : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hpow : ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-((-β : ℝ) : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hx1_ne, ofReal_neg, neg_neg, neg_add_cancel, Complex.cpow_zero]
  rw [jacobiY2Neg_of_ne_zero (neg_ne_zero.mpr hβ), ← mul_assoc, hpow, one_mul,
    jacobiY1Neg_apply, ← jacobiSigma_neg_right]
  simp only [neg_neg, ofReal_neg, sub_neg_eq_add]

/-- Gauge identity near `x = -1`:
`y_{2,α,β,-1}(z, x) = (1 + x)^{-β} y_{1,α,-β,-1}(z + (1 + α) β, x)` for `β ≠ 0`. -/
theorem jacobiY2Neg_eq_cpow_mul_jacobiY1Neg (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (z : ℂ) (x : ℝ) :
    jacobiY2Neg α β z x =
      ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiY1Neg α (-β) (z + ((1 + α) * β : ℝ)) x := by
  rw [jacobiY2Neg_of_ne_zero hβ, jacobiY1Neg_apply, ← jacobiSigma_neg_right]
  simp only [ofReal_neg, ← sub_eq_add_neg]

/-- Gauge identity near `x = +1`:
`y_{1,α,β,+1}(z, x) = (1 - x)^{-α} y_{2,-α,β,+1}(z + (1 + β) α, x)` for `α ≠ 0` and `x < 1`. -/
theorem jacobiY1Pos_eq_cpow_mul_jacobiY2Pos {α : ℝ} (hα : α ≠ 0) (β : ℝ) (z : ℂ) {x : ℝ}
    (hx : x < 1) :
    jacobiY1Pos α β z x =
      ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
        jacobiY2Pos (-α) β (z + ((1 + β) * α : ℝ)) x := by
  rw [jacobiY1Pos_eq_jacobiY1Neg, jacobiY2Pos_eq_jacobiY2Neg,
    show (1 - x : ℝ) = 1 + (-x) by ring]
  exact jacobiY1Neg_eq_cpow_mul_jacobiY2Neg β hα z (by linarith)

/-- Gauge identity near `x = +1`:
`y_{2,α,β,+1}(z, x) = (1 - x)^{-α} y_{1,-α,β,+1}(z + (1 + β) α, x)` for `α ≠ 0`. -/
theorem jacobiY2Pos_eq_cpow_mul_jacobiY1Pos {α : ℝ} (hα : α ≠ 0) (β : ℝ) (z : ℂ) (x : ℝ) :
    jacobiY2Pos α β z x =
      ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
        jacobiY1Pos (-α) β (z + ((1 + β) * α : ℝ)) x := by
  rw [jacobiY2Pos_eq_jacobiY2Neg, jacobiY1Pos_eq_jacobiY1Neg,
    show (1 - x : ℝ) = 1 + (-x) by ring]
  exact jacobiY2Neg_eq_cpow_mul_jacobiY1Neg β hα z (-x)

private lemma contDiffOn_one_add_cpow (c : ℂ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ c) (Set.Ioo (-1) 1) := fun t ht ↦
  let f : ℝ → ℂ := fun s ↦ ((1 + s : ℝ) : ℂ)
  have hf : ContDiffAt ℝ 2 f t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t
      (contDiff_const.add contDiff_id).contDiffAt
  have hcp : ContDiffAt ℝ 2 (fun z : ℂ ↦ z ^ c) (f t) :=
    (analyticAt_id.cpow analyticAt_const
      (Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1]))).contDiffAt.restrict_scalars ℝ
  (hcp.comp t hf).contDiffWithinAt

private lemma contDiffOn_one_sub_cpow (c : ℂ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ c) (Set.Ioo (-1) 1) := fun t ht ↦
  let f : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ)
  have hf : ContDiffAt ℝ 2 f t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t
      (contDiff_const.sub contDiff_id).contDiffAt
  have hcp : ContDiffAt ℝ 2 (fun z : ℂ ↦ z ^ c) (f t) :=
    (analyticAt_id.cpow analyticAt_const
      (Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2))).contDiffAt.restrict_scalars ℝ
  (hcp.comp t hf).contDiffWithinAt

/-- Sturm–Liouville operator conjugation by `(1 + x)^β` on `(-1, 1)`:
`(1 + x)^{-β} τ_{α,-β} ((1 + x)^β y) = τ_{α,β} y + (1 + α) β y`. -/
theorem jacobiDiffExpr_conjugate_one_add (α β : ℝ) {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Set.Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiDiffExpr α (-β) (fun t ↦ ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * y t) x =
      jacobiDiffExpr α β y x + (((1 + α) * β : ℝ) : ℂ) * y x := by
  have hx_nhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have hy1 : DifferentiableAt ℝ y x := (hy.contDiffAt hx_nhds).differentiableAt (by norm_num)
  have hy2 : DifferentiableAt ℝ (deriv y) x :=
    ((hy.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).differentiableOn one_ne_zero x
      hx).differentiableAt hx_nhds
  have hp_d1 : ∀ {t : ℝ}, t ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivAt (fun s : ℝ ↦ ((1 + s : ℝ) : ℂ) ^ (β : ℂ))
        ((β : ℂ) * ((1 + t : ℝ) : ℂ) ^ ((β : ℂ) - 1)) t := fun {t} ht ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (β : ℂ))
        ((β : ℂ) * ((1 + t : ℝ) : ℂ) ^ ((β : ℂ) - 1)) (1 + t) :=
      (Complex.hasStrictDerivAt_cpow_const (c := (β : ℂ))
        (Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1]))).hasDerivAt.comp_ofReal
    have hid : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    simpa only [Function.comp_def, one_smul] using h0.scomp t hid
  have hev_dy : deriv (fun s : ℝ ↦ ((1 + s : ℝ) : ℂ) ^ (β : ℂ) * y s) =ᶠ[𝓝 x]
      fun t : ℝ ↦ ((β : ℂ) * ((1 + t : ℝ) : ℂ) ^ ((β : ℂ) - 1)) * y t +
        ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * deriv y t := by
    filter_upwards [hx_nhds] with t ht
    have hyt : DifferentiableAt ℝ y t :=
      (hy.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
    exact ((hp_d1 ht).mul hyt.hasDerivAt).deriv
  have hp_d2 : HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ ((β : ℂ) - 1))
      (((β : ℂ) - 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) - 2)) x := by
    have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ ((β : ℂ) - 1))
        (((β : ℂ) - 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) - 2)) (1 + x) := by
      simpa only [show (β : ℂ) - 1 - 1 = (β : ℂ) - 2 by ring] using
        (Complex.hasStrictDerivAt_cpow_const (c := (β : ℂ) - 1)
          (Complex.ofReal_mem_slitPlane.mpr (by linarith [hx.1]))).hasDerivAt.comp_ofReal
    have hid : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    simpa only [Function.comp_def, one_smul] using h0.scomp x hid
  have hd1 := hev_dy.self_of_nhds
  have hd2 := (((hp_d2.const_mul (β : ℂ)).mul hy1.hasDerivAt).add
    ((hp_d1 hx).mul hy2.hasDerivAt)).congr_of_eventuallyEq hev_dy |>.deriv
  have hx1_ne : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
  have hq0 : ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (β : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hx1_ne, neg_add_cancel, Complex.cpow_zero]
  have hq1 : ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) - 1) =
      ((1 + x : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hx1_ne, show -(β : ℂ) + ((β : ℂ) - 1) = -1 by ring,
      Complex.cpow_neg_one]
  have hq2 : ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) - 2) =
      (((1 + x : ℝ) : ℂ) ^ 2)⁻¹ := by
    rw [← Complex.cpow_add _ _ hx1_ne, show -(β : ℂ) + ((β : ℂ) - 2) = -(2 : ℕ) by norm_num; ring,
      Complex.cpow_neg, Complex.cpow_natCast]
  have hinv1 : ((1 + x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hx1_ne
  have h1x2 : ((1 - x ^ 2 : ℝ) : ℂ) = ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ) := by
    push_cast; ring
  have h1x2_inv1 : ((1 - x ^ 2 : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ)⁻¹ = ((1 - x : ℝ) : ℂ) := by
    rw [h1x2, mul_assoc, hinv1, mul_one]
  have h1x2_inv2 : ((1 - x ^ 2 : ℝ) : ℂ) * (((1 + x : ℝ) : ℂ) ^ 2)⁻¹ =
      ((1 - x : ℝ) : ℂ) * ((1 + x : ℝ) : ℂ)⁻¹ := by
    rw [h1x2, sq, mul_inv_rev, ← mul_assoc, mul_assoc ((1 - x : ℝ) : ℂ) ((1 + x : ℝ) : ℂ) _,
      hinv1, mul_one]
  rw [jacobiDiffExpr_apply, jacobiDiffExpr_apply, hd2, hd1]
  have hc_y : -((1 - x ^ 2 : ℝ) : ℂ) * ((β : ℂ) * ((β : ℂ) - 1) * (((1 + x : ℝ) : ℂ) ^ 2)⁻¹) +
      ((α - -β + (α + -β + 2) * x : ℝ) : ℂ) * (β : ℂ) * ((1 + x : ℝ) : ℂ)⁻¹ =
      (((1 + α) * β : ℝ) : ℂ) := by
    have ht1 : -((1 - x ^ 2 : ℝ) : ℂ) * ((β : ℂ) * ((β : ℂ) - 1) * (((1 + x : ℝ) : ℂ) ^ 2)⁻¹) =
        -((β : ℂ) * ((β : ℂ) - 1) * (((1 - x ^ 2 : ℝ) : ℂ) * (((1 + x : ℝ) : ℂ) ^ 2)⁻¹)) := by
      ring
    rw [ht1, h1x2_inv2, mul_right_comm ((α - -β + (α + -β + 2) * x : ℝ) : ℂ) (β : ℂ)
      ((1 + x : ℝ) : ℂ)⁻¹]
    push_cast
    have hnum : -((1 - (x : ℂ)) * (β : ℂ) * ((β : ℂ) - 1)) +
        ((α : ℂ) - -(β : ℂ) + ((α : ℂ) + -(β : ℂ) + 2) * (x : ℂ)) * (β : ℂ) =
        ((1 + (α : ℂ)) * (β : ℂ)) * (1 + (x : ℂ)) := by ring
    have hinv1' : (1 + (x : ℂ)) * (1 + (x : ℂ))⁻¹ = 1 := by simpa using hinv1
    calc -(β * (β - 1) * ((1 - (x : ℂ)) * (1 + (x : ℂ))⁻¹)) +
          ((α : ℂ) - -(β : ℂ) + ((α : ℂ) + -(β : ℂ) + 2) * (x : ℂ)) * (1 + (x : ℂ))⁻¹ * β
        = (-((1 - (x : ℂ)) * β * (β - 1)) +
            ((α : ℂ) - -(β : ℂ) + ((α : ℂ) + -(β : ℂ) + 2) * (x : ℂ)) * β) *
            (1 + (x : ℂ))⁻¹ := by ring
      _ = ((1 + (α : ℂ)) * β * (1 + (x : ℂ))) * (1 + (x : ℂ))⁻¹ := by rw [hnum]
      _ = (1 + (α : ℂ)) * β * ((1 + (x : ℂ)) * (1 + (x : ℂ))⁻¹) := by ring
      _ = (1 + (α : ℂ)) * β := by rw [hinv1', mul_one]
  have hc_dy : -2 * ((1 - x ^ 2 : ℝ) : ℂ) * (β : ℂ) * ((1 + x : ℝ) : ℂ)⁻¹ +
      ((α - -β + (α + -β + 2) * x : ℝ) : ℂ) =
      ((α - β + (α + β + 2) * x : ℝ) : ℂ) := by
    rw [mul_assoc (-2 : ℂ) ((1 - x ^ 2 : ℝ) : ℂ) (β : ℂ),
      mul_assoc (-2 : ℂ) _ ((1 + x : ℝ) : ℂ)⁻¹, mul_right_comm ((1 - x ^ 2 : ℝ) : ℂ) (β : ℂ) _,
      h1x2_inv1]
    push_cast; ring
  change ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
      (-((1 - x ^ 2 : ℝ) : ℂ) *
          (((β : ℂ) * (((β : ℂ) - 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) - 2)) * y x +
            (β : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) - 1) * deriv y x) +
            ((β : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) - 1) * deriv y x +
              ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * deriv (deriv y) x)) +
        ((α - -β + (α + -β + 2) * x : ℝ) : ℂ) *
          ((β : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) - 1) * y x +
            ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * deriv y x)) =
    -((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv y) x +
      ((α - β + (α + β + 2) * x : ℝ) : ℂ) * deriv y x + (((1 + α) * β : ℝ) : ℂ) * y x
  linear_combination
    (-((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv y) x +
      ((α - -β + (α + -β + 2) * x : ℝ) : ℂ) * deriv y x) * hq0 +
    (-2 * ((1 - x ^ 2 : ℝ) : ℂ) * (β : ℂ) * deriv y x +
      ((α - -β + (α + -β + 2) * x : ℝ) : ℂ) * (β : ℂ) * y x) * hq1 +
    (-((1 - x ^ 2 : ℝ) : ℂ) * (β : ℂ) * ((β : ℂ) - 1) * y x) * hq2 +
    y x * hc_y + deriv y x * hc_dy

private lemma jacobiDiffExpr_congr_Ioo (α β : ℝ) {f g : ℝ → ℂ}
    (hfg : EqOn f g (Set.Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β f x = jacobiDiffExpr α β g x := by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hfg
  have hd1 : deriv f =ᶠ[𝓝 x] deriv g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hfg).deriv_eq
  rw [jacobiDiffExpr_apply, jacobiDiffExpr_apply, hd1.deriv_eq, hev.deriv_eq]

/-- Real-power variant of `jacobiDiffExpr_conjugate_one_add` on `(-1, 1)`. -/
theorem jacobiDiffExpr_conjugate_one_add_rpow (α β : ℝ) {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Set.Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (((1 + x) ^ (-β) : ℝ) : ℂ) *
        jacobiDiffExpr α (-β) (fun t ↦ (((1 + t) ^ β : ℝ) : ℂ) * y t) x =
      jacobiDiffExpr α β y x + (((1 + α) * β : ℝ) : ℂ) * y x := by
  rw [jacobiDiffExpr_congr_Ioo α (-β) (g := fun t ↦ ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * y t)
      (fun t ht ↦ by dsimp only; rw [Complex.ofReal_cpow (by linarith [ht.1])]) hx,
    Complex.ofReal_cpow (by linarith [hx.1]), Complex.ofReal_neg]
  exact jacobiDiffExpr_conjugate_one_add α β hy hx

/-- Sturm–Liouville operator conjugation by `(1 - x)^α` on `(-1, 1)`:
`(1 - x)^{-α} τ_{-α,β} ((1 - x)^α y) = τ_{α,β} y + (1 + β) α y`. -/
theorem jacobiDiffExpr_conjugate_one_sub (α β : ℝ) {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Set.Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
        jacobiDiffExpr (-α) β (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * y t) x =
      jacobiDiffExpr α β y x + (((1 + β) * α : ℝ) : ℂ) * y x := by
  let yr : ℝ → ℂ := fun t ↦ y (-t)
  have hyr : ContDiffOn ℝ 2 yr (Set.Ioo (-1) 1) := hy.comp contDiff_neg.contDiffOn mapsTo_neg_Ioo
  have h1 := jacobiDiffExpr_conjugate_one_add β α hyr (mapsTo_neg_Ioo hx)
  have hfun : (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * y t) =
      fun t ↦ (fun s ↦ ((1 + s : ℝ) : ℂ) ^ (α : ℂ) * yr s) (-t) := by
    ext t; simp only [yr, neg_neg, show (1 - t : ℝ) = 1 + (-t) by ring]
  have hcomp := jacobiDiffExpr_comp_neg (-α) β (fun s ↦ ((1 + s : ℝ) : ℂ) ^ (α : ℂ) * yr s) x
  have hcomp2 : jacobiDiffExpr β α yr (-x) = jacobiDiffExpr α β y x := by
    have hev : (fun t ↦ yr (-t)) = y := by ext t; simp [yr]
    simpa only [hev] using (jacobiDiffExpr_comp_neg α β yr x).symm
  rw [hfun, hcomp, show (1 - x : ℝ) = 1 + (-x) by ring, h1, hcomp2]
  simp [yr]

/-- Real-power variant of `jacobiDiffExpr_conjugate_one_sub` on `(-1, 1)`. -/
theorem jacobiDiffExpr_conjugate_one_sub_rpow (α β : ℝ) {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Set.Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (((1 - x) ^ (-α) : ℝ) : ℂ) *
        jacobiDiffExpr (-α) β (fun t ↦ (((1 - t) ^ α : ℝ) : ℂ) * y t) x =
      jacobiDiffExpr α β y x + (((1 + β) * α : ℝ) : ℂ) * y x := by
  rw [jacobiDiffExpr_congr_Ioo (-α) β (g := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * y t)
      (fun t ht ↦ by dsimp only; rw [Complex.ofReal_cpow (sub_pos.mpr ht.2).le]) hx,
    Complex.ofReal_cpow (sub_pos.mpr hx.2).le, Complex.ofReal_neg]
  exact jacobiDiffExpr_conjugate_one_sub α β hy hx

/-- Joint Sturm–Liouville operator conjugation by `(1 - x)^α (1 + x)^β` on `(-1, 1)`:
`(1 - x)^{-α} (1 + x)^{-β} τ_{-α,-β} ((1 - x)^α (1 + x)^β y) = τ_{α,β} y + (α + β) y`. -/
theorem jacobiDiffExpr_conjugate_both (α β : ℝ) {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Set.Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiDiffExpr (-α) (-β)
          (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * y t) x =
      jacobiDiffExpr α β y x + ((α + β : ℝ) : ℂ) * y x := by
  let z : ℝ → ℂ := fun t ↦ ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * y t
  have hz : ContDiffOn ℝ 2 z (Set.Ioo (-1) 1) := (contDiffOn_one_add_cpow (β : ℂ)).mul hy
  have h1 := jacobiDiffExpr_conjugate_one_sub α (-β) hz hx
  have h2 := jacobiDiffExpr_conjugate_one_add α β hy hx
  have hfun : (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * y t) =
      fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * z t := by ext t; simp only [z, mul_assoc]
  have hq0 : ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (β : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by linarith [hx.1])), neg_add_cancel,
      Complex.cpow_zero]
  rw [hfun]
  calc ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiDiffExpr (-α) (-β) (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * z t) x
      = ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
          (((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
            jacobiDiffExpr (-α) (-β) (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * z t) x) := by ring
    _ = ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
          (jacobiDiffExpr α (-β) z x + (((1 + -β) * α : ℝ) : ℂ) * z x) := by rw [h1]
    _ = (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * jacobiDiffExpr α (-β) z x) +
          (((1 + -β) * α : ℝ) : ℂ) *
            (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (β : ℂ)) * y x := by
          dsimp only [z]; ring
    _ = (jacobiDiffExpr α β y x + (((1 + α) * β : ℝ) : ℂ) * y x) +
          (((1 + -β) * α : ℝ) : ℂ) * 1 * y x := by rw [h2, hq0]
    _ = jacobiDiffExpr α β y x + ((α + β : ℝ) : ℂ) * y x := by push_cast; ring

/-- Real-power variant of `jacobiDiffExpr_conjugate_both` on `(-1, 1)`. -/
theorem jacobiDiffExpr_conjugate_both_rpow (α β : ℝ) {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Set.Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (((1 - x) ^ (-α) * (1 + x) ^ (-β) : ℝ) : ℂ) *
        jacobiDiffExpr (-α) (-β)
          (fun t ↦ (((1 - t) ^ α * (1 + t) ^ β : ℝ) : ℂ) * y t) x =
      jacobiDiffExpr α β y x + ((α + β : ℝ) : ℂ) * y x := by
  rw [jacobiDiffExpr_congr_Ioo (-α) (-β)
      (g := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * y t)
      (fun t ht ↦ by
        dsimp only
        rw [ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr ht.2).le,
          Complex.ofReal_cpow (by linarith [ht.1])]) hx,
    ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hx.2).le,
    Complex.ofReal_cpow (by linarith [hx.1]), Complex.ofReal_neg, Complex.ofReal_neg]
  exact jacobiDiffExpr_conjugate_both α β hy hx

/-! ### 3. Jacobi Polynomials and Quasi-Rational Eigensolutions -/

/-- Hypergeometric representation of the classical Jacobi polynomial `P_n^{α,β}(x)`:
`P_n^{α,β}(x) = ((α + 1)_n / n!) ₂F₁(-n, n + α + β + 1; α + 1; (1 - x) / 2)`
whenever `α + 1 + k ≠ 0` for all `k < n`. -/
theorem jacobiPoly_eval_eq_ordinaryHypergeometric_real (α β : ℝ) (n : ℕ)
    (hα : ∀ k < n, α + 1 + k ≠ 0) (x : ℝ) :
    (jacobiPoly ℝ α β n).eval x =
      (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) *
        ordinaryHypergeometric (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) ((1 - x) / 2) := by
  have h1 : (n ! : ℝ) * Ring.choose (α + n) n = (ascPochhammer ℝ n).eval (α + 1) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) n
    rw [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show α + 1 + n - 1 = α + n by ring] at h
    exact h
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [jacobiPoly_eval_eq_ordinaryHypergeometric α β n hα x]
  congr 1
  field_simp [hfac]; linarith

/-- Exact degree-drop characterization for `jacobiPoly K α β n` over any field `K` of
characteristic zero: `(jacobiPoly K α β n).natDegree < n` if and only if
`∃ k ∈ Finset.Icc 1 n, -(n : K) - α - β = (k : K)`. -/
theorem natDegree_jacobiPoly_lt_iff (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).natDegree < n ↔
      ∃ k ∈ Finset.Icc 1 n, -(n : K) - α - β = (k : K) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hle : (jacobiPoly K α β n).natDegree ≤ n := natDegree_jacobiPoly_le K α β n
    have hdrop : (jacobiPoly K α β n).natDegree < n ↔ (jacobiPoly K α β n).coeff n = 0 := by
      constructor
      · exact fun hlt ↦ coeff_eq_zero_of_natDegree_lt hlt
      · intro hcn
        refine lt_of_le_of_ne hle fun hnd ↦ ?_
        have hne : jacobiPoly K α β n ≠ 0 := fun hz ↦
          hn0 (by rw [hz, natDegree_zero] at hnd; exact hnd.symm)
        exact leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff, hnd]; exact hcn)
    rw [hdrop, coeff_jacobiPoly_self, div_eq_zero_iff, or_iff_left (pow_ne_zero n two_ne_zero)]
    have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpoch : (n ! : K) * Ring.choose (α + β + 2 * n) n =
        (ascPochhammer K n).eval ((n : K) + α + β + 1) := by
      have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((n : K) + α + β + 1) n
      rw [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
        show (n : K) + α + β + 1 + n - 1 = α + β + 2 * n by ring] at h
      exact h
    rw [← mul_eq_zero_iff_left hfac, hpoch, ascPochhammer_eval_eq_zero_iff]
    constructor
    · rintro ⟨j, hj, hj_eq⟩
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩, ?_⟩
      push_cast; linear_combination -hj_eq
    · rintro ⟨k, hk, hk_eq⟩
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, by omega, ?_⟩
      rw [Nat.cast_sub hk.1, Nat.cast_one]
      linear_combination -hk_eq

/-- The polynomial Jacobi eigenvalue `λ_n^{α,β} = n (n + 1 + α + β)`. -/
def jacobiEigenvalue (α β : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1 + α + β)

/-- Definitional expansion of `jacobiEigenvalue`. -/
theorem jacobiEigenvalue_def (α β : ℝ) (n : ℕ) :
    jacobiEigenvalue α β n = (n : ℝ) * ((n : ℝ) + 1 + α + β) := rfl

@[simp, grind =]
theorem jacobiEigenvalue_apply (α β : ℝ) (n : ℕ) :
    jacobiEigenvalue α β n = (n : ℝ) * ((n : ℝ) + 1 + α + β) := rfl

private lemma contDiff_jacobiPoly_ofReal (α β : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) :=
  Complex.ofRealCLM.contDiff.comp
    (by simpa [Polynomial.aeval_def] using (jacobiPoly ℝ α β n).contDiff_aeval (𝕜 := ℝ) 2)

/-- Eigenvalue differential equation for the classical Jacobi polynomials: for all `α, β : ℝ`,
`n : ℕ`, and `x : ℝ`, `τ_{α,β} P_n^{α,β}(x) = λ_n^{α,β} P_n^{α,β}(x)`. -/
theorem jacobiDiffExpr_jacobiPoly (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiDiffExpr α β (fun t ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) x =
      (jacobiEigenvalue α β n : ℂ) * Complex.ofReal ((jacobiPoly ℝ α β n).eval x) := by
  let P : ℝ[X] := jacobiPoly ℝ α β n
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ Complex.ofReal (P.eval s)) t =
      Complex.ofReal (P.derivative.eval t) := fun t ↦
    (P.hasDerivAt t).ofReal_comp.deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ Complex.ofReal (P.eval s))) x =
      Complex.ofReal (P.derivative.derivative.eval x) := by
    rw [funext hd1]
    exact (P.derivative.hasDerivAt x).ofReal_comp.deriv
  have hode := congrArg (Polynomial.eval x) (jacobiPoly_ode ℝ α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode
  rw [jacobiDiffExpr_apply, hd2, hd1 x, jacobiEigenvalue_apply]
  exact_mod_cast (by linear_combination -hode :
    -(1 - x ^ 2) * P.derivative.derivative.eval x +
        (α - β + (α + β + 2) * x) * P.derivative.eval x =
      (n : ℝ) * ((n : ℝ) + 1 + α + β) * P.eval x)

/-- First quasi-rational eigensolution family of `τ_{α,β}`:
`τ_{α,β} P_n^{α,β}(x) = n (n + 1 + α + β) P_n^{α,β}(x)`. -/
theorem jacobiDiffExpr_table1_first (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiDiffExpr α β (fun t ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) x =
      ((n * (n + 1 + α + β) : ℝ) : ℂ) * Complex.ofReal ((jacobiPoly ℝ α β n).eval x) :=
  jacobiDiffExpr_jacobiPoly α β n x

/-- Second quasi-rational eigensolution family of `τ_{α,β}` on `(-1, 1)`:
`τ_{α,β} ((1 - x)^{-α} P_n^{-α,β}(x)) =`
`(n (n + 1 - α + β) - α (1 + β)) (1 - x)^{-α} P_n^{-α,β}(x)`. -/
theorem jacobiDiffExpr_table1_second (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β
        (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) x =
      (((n : ℝ) * ((n : ℝ) + 1 - α + β) - α * (1 + β) : ℝ) : ℂ) *
        (((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval x)) := by
  let P : ℝ[X] := jacobiPoly ℝ (-α) β n
  let w : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (P.eval t)
  have hw : ContDiffOn ℝ 2 w (Set.Ioo (-1) 1) :=
    (contDiffOn_one_sub_cpow (-(α : ℂ))).mul (contDiff_jacobiPoly_ofReal (-α) β n).contDiffOn
  have hconj := jacobiDiffExpr_conjugate_one_sub α β hw hx
  have hode := jacobiDiffExpr_jacobiPoly (-α) β n x
  have hL : jacobiDiffExpr (-α) β (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * w t) x =
      jacobiDiffExpr (-α) β (fun t ↦ Complex.ofReal (P.eval t)) x :=
    jacobiDiffExpr_congr_Ioo (-α) β (fun t ht ↦ by
      have ht_ne : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
      dsimp only [w]
      rw [← mul_assoc, ← Complex.cpow_add _ _ ht_ne, add_neg_cancel, Complex.cpow_zero, one_mul]) hx
  rw [hL] at hconj
  change ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
        jacobiDiffExpr (-α) β (fun t ↦ Complex.ofReal (P.eval t)) x =
      jacobiDiffExpr α β w x + (((1 + β) * α : ℝ) : ℂ) * w x at hconj
  rw [hode, jacobiEigenvalue_apply] at hconj
  dsimp only [w, P] at hconj ⊢
  simp only [ofReal_mul, ofReal_sub, ofReal_add, ofReal_one, ofReal_natCast, ofReal_neg] at hconj ⊢
  linear_combination -hconj

/-- Real-power variant of `jacobiDiffExpr_table1_second` on `(-1, 1)`. -/
theorem jacobiDiffExpr_table1_second_rpow (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β
        (fun t ↦ (((1 - t) ^ (-α) * (jacobiPoly ℝ (-α) β n).eval t : ℝ) : ℂ)) x =
      (((n : ℝ) * ((n : ℝ) + 1 - α + β) - α * (1 + β) : ℝ) : ℂ) *
         (((1 - x) ^ (-α) * (jacobiPoly ℝ (-α) β n).eval x : ℝ) : ℂ) := by
  rw [jacobiDiffExpr_congr_Ioo α β
      (g := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t))
      (fun t ht ↦ by
        dsimp only
        rw [ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr ht.2).le, Complex.ofReal_neg]) hx,
    ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hx.2).le, Complex.ofReal_neg]
  exact jacobiDiffExpr_table1_second α β n hx

/-- Third quasi-rational eigensolution family of `τ_{α,β}` on `(-1, 1)`:
`τ_{α,β} ((1 + x)^{-β} P_n^{α,-β}(x)) =`
`(n (n + 1 + α - β) - β (1 + α)) (1 + x)^{-β} P_n^{α,-β}(x)`. -/
theorem jacobiDiffExpr_table1_third (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β
        (fun t ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) x =
      (((n : ℝ) * ((n : ℝ) + 1 + α - β) - β * (1 + α) : ℝ) : ℂ) *
        (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval x)) := by
  let P : ℝ[X] := jacobiPoly ℝ α (-β) n
  let w : ℝ → ℂ := fun t ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * Complex.ofReal (P.eval t)
  have hw : ContDiffOn ℝ 2 w (Set.Ioo (-1) 1) :=
    (contDiffOn_one_add_cpow (-(β : ℂ))).mul (contDiff_jacobiPoly_ofReal α (-β) n).contDiffOn
  have hconj := jacobiDiffExpr_conjugate_one_add α β hw hx
  have hode := jacobiDiffExpr_jacobiPoly α (-β) n x
  have hL : jacobiDiffExpr α (-β) (fun t ↦ ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * w t) x =
      jacobiDiffExpr α (-β) (fun t ↦ Complex.ofReal (P.eval t)) x :=
    jacobiDiffExpr_congr_Ioo α (-β) (fun t ht ↦ by
      have ht_ne : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
      dsimp only [w]
      rw [← mul_assoc, ← Complex.cpow_add _ _ ht_ne, add_neg_cancel, Complex.cpow_zero, one_mul]) hx
  rw [hL] at hconj
  change ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiDiffExpr α (-β) (fun t ↦ Complex.ofReal (P.eval t)) x =
      jacobiDiffExpr α β w x + (((1 + α) * β : ℝ) : ℂ) * w x at hconj
  rw [hode, jacobiEigenvalue_apply] at hconj
  dsimp only [w, P] at hconj ⊢
  simp only [ofReal_mul, ofReal_sub, ofReal_add, ofReal_one, ofReal_natCast, ofReal_neg] at hconj ⊢
  linear_combination -hconj

/-- Real-power variant of `jacobiDiffExpr_table1_third` on `(-1, 1)`. -/
theorem jacobiDiffExpr_table1_third_rpow (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β
        (fun t ↦ (((1 + t) ^ (-β) * (jacobiPoly ℝ α (-β) n).eval t : ℝ) : ℂ)) x =
      (((n : ℝ) * ((n : ℝ) + 1 + α - β) - β * (1 + α) : ℝ) : ℂ) *
        (((1 + x) ^ (-β) * (jacobiPoly ℝ α (-β) n).eval x : ℝ) : ℂ) := by
  rw [jacobiDiffExpr_congr_Ioo α β
      (g := fun t ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t))
      (fun t ht ↦ by
        dsimp only; rw [ofReal_mul, Complex.ofReal_cpow (by linarith [ht.1]), Complex.ofReal_neg])
      hx,
    ofReal_mul, Complex.ofReal_cpow (by linarith [hx.1]), Complex.ofReal_neg]
  exact jacobiDiffExpr_table1_third α β n hx

/-- Fourth quasi-rational eigensolution family of `τ_{α,β}` on `(-1, 1)`:
`τ_{α,β} ((1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}(x)) =`
`(n (n + 1 - α - β) - (α + β)) (1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}(x)`. -/
theorem jacobiDiffExpr_table1_fourth (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β
        (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) x =
      (((n : ℝ) * ((n : ℝ) + 1 - α - β) - (α + β) : ℝ) : ℂ) *
        (((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval x)) := by
  let P : ℝ[X] := jacobiPoly ℝ (-α) (-β) n
  let w : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
    Complex.ofReal (P.eval t)
  have hw : ContDiffOn ℝ 2 w (Set.Ioo (-1) 1) :=
    ((contDiffOn_one_sub_cpow (-(α : ℂ))).mul (contDiffOn_one_add_cpow (-(β : ℂ)))).mul
      (contDiff_jacobiPoly_ofReal (-α) (-β) n).contDiffOn
  have hconj := jacobiDiffExpr_conjugate_both α β hw hx
  have hode := jacobiDiffExpr_jacobiPoly (-α) (-β) n x
  have hL : jacobiDiffExpr (-α) (-β)
      (fun t ↦ ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * ((1 + t : ℝ) : ℂ) ^ (β : ℂ) * w t) x =
      jacobiDiffExpr (-α) (-β) (fun t ↦ Complex.ofReal (P.eval t)) x :=
    jacobiDiffExpr_congr_Ioo (-α) (-β) (fun t ht ↦ by
      have h1t_ne : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
      have ht1_ne : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
      dsimp only [w]
      calc ((1 - t : ℝ) : ℂ) ^ (α : ℂ) * ((1 + t : ℝ) : ℂ) ^ (β : ℂ) *
            (((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
              Complex.ofReal (P.eval t))
          = (((1 - t : ℝ) : ℂ) ^ (α : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ))) *
              (((1 + t : ℝ) : ℂ) ^ (β : ℂ) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ))) *
              Complex.ofReal (P.eval t) := by ring
        _ = 1 * 1 * Complex.ofReal (P.eval t) := by
            rw [← Complex.cpow_add _ _ h1t_ne, add_neg_cancel, Complex.cpow_zero,
              ← Complex.cpow_add _ _ ht1_ne, add_neg_cancel, Complex.cpow_zero]
        _ = _ := by ring) hx
  rw [hL] at hconj
  change ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
        jacobiDiffExpr (-α) (-β) (fun t ↦ Complex.ofReal (P.eval t)) x =
      jacobiDiffExpr α β w x + ((α + β : ℝ) : ℂ) * w x at hconj
  rw [hode, jacobiEigenvalue_apply] at hconj
  dsimp only [w, P] at hconj ⊢
  simp only [ofReal_mul, ofReal_sub, ofReal_add, ofReal_one, ofReal_natCast, ofReal_neg] at hconj ⊢
  linear_combination -hconj

/-- Real-power variant of `jacobiDiffExpr_table1_fourth` on `(-1, 1)`. -/
theorem jacobiDiffExpr_table1_fourth_rpow (α β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiDiffExpr α β
        (fun t ↦ (((1 - t) ^ (-α) * (1 + t) ^ (-β) *
          (jacobiPoly ℝ (-α) (-β) n).eval t : ℝ) : ℂ)) x =
      (((n : ℝ) * ((n : ℝ) + 1 - α - β) - (α + β) : ℝ) : ℂ) *
        (((1 - x) ^ (-α) * (1 + x) ^ (-β) * (jacobiPoly ℝ (-α) (-β) n).eval x : ℝ) : ℂ) := by
  rw [jacobiDiffExpr_congr_Ioo α β
      (g := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t))
      (fun t ht ↦ by
        dsimp only
        rw [ofReal_mul, ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr ht.2).le,
          Complex.ofReal_cpow (by linarith [ht.1]), Complex.ofReal_neg, Complex.ofReal_neg]) hx,
    ofReal_mul, ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hx.2).le,
    Complex.ofReal_cpow (by linarith [hx.1]), Complex.ofReal_neg, Complex.ofReal_neg]
  exact jacobiDiffExpr_table1_fourth α β n hx

end Papers.arxiv_2110_15913

end
