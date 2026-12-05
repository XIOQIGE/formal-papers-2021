module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengkun Zhu, Chuanzhong Li, Yang Chen,
   "Painlev\'e V for a Jacobi unitary ensemble with random singularities", arXiv:2103.07816
   (v1), https://arxiv.org/abs/2103.07816. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07816.DomainAnalysis

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Parity, Three-Term Recurrence, and Ladder Coefficient Formulas (`arXiv:2103.07816v1`)

This module derives the parity symmetry, even-weight three-term recurrence, subleading
coefficient telescoping, and explicit partial-fraction expansions `\eqref{A}` and `\eqref{B}`
for the Chen--Ismail ladder coefficients on the regular domain `1 < |k|, α > 0`, inside
`namespace Papers.«arxiv-2103.07816»`.

## Main declarations

* `integral_Icc_neg_eq`, `integral_Icc_eq_zero_of_odd`: symmetric integral helpers on `[-1, 1]`.
* `poly_comp_neg_eq`, `poly_eval_neg`, `poly_coeff_zero_of_ne_parity`, `poly_one_eq_X`,
  `subleadingCoeff_eq_zero`, `monicRecAlpha_eq_zero`: parity of `P_n` and vanishing of `α_n`.
* `three_term_recurrence_even`, `monicRecBeta_eq_subCoeffTwo_sub`,
  `sum_monicRecBeta_eq_neg_subCoeffTwo`: Eqs. `\eqref{add-1}` and `\eqref{1.3}`.
* `integrableOn_inv_one_sub_sq_mul`, `integrableOn_pow_div_sub_sq_mul`: integrability of the
  auxiliary integrands on `[-1, 1]`.
* `auxA_sub_eq_integral`, `chenIsmailA_eq`, `auxB_sub_eq_integral`, `chenIsmailB_eq`:
  explicit ladder formulas `\eqref{A}` and `\eqref{B}` (`main.tex:193-194`).

## Source correspondence

`main.tex` (`arXiv:2103.07816v1`):
* Parity & subleading form `P_n(z; t) = z^n + p(n, t) z^{n-2} + ...` (`main.tex:131`).
* Three-term recurrence `\eqref{add-1}` (`main.tex:137`) and `\eqref{1.3}` (`main.tex:142, 147`).
* Ladder operator coefficient expansions `\eqref{A}` and `\eqref{B}` (`main.tex:193-194`).
-/

public section

open Filter MeasureTheory Set
open scoped Polynomial

namespace Papers.arxiv_2103_07816

/-! ### Even-weight parity symmetry and three-term recurrence -/

/-- Change of variables `y ↦ -y` for set integrals on `Icc (-1) 1`. -/
theorem integral_Icc_neg_eq (f : ℝ → ℝ) :
    ∫ y in Icc (-1 : ℝ) 1, f (-y) = ∫ y in Icc (-1 : ℝ) 1, f y := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_neg]
  norm_num
  rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Any odd function on `ℝ` has zero set integral on `Icc (-1) 1`. -/
theorem integral_Icc_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ y, f (-y) = -f y) :
    ∫ y in Icc (-1 : ℝ) 1, f y = 0 := by
  have h1 : ∫ y in Icc (-1 : ℝ) 1, f (-y) = ∫ y in Icc (-1 : ℝ) 1, f y :=
    integral_Icc_neg_eq f
  have h2 : ∫ y in Icc (-1 : ℝ) 1, f (-y) = -(∫ y in Icc (-1 : ℝ) 1, f y) := by
    have hfun : (fun y ↦ f (-y)) = fun y ↦ -(f y) := _root_.funext hf
    rw [hfun, MeasureTheory.integral_neg]
  linarith

private lemma coeff_comp_neg_X (p : ℝ[X]) (j : ℕ) :
    (p.comp (-Polynomial.X)).coeff j = (-1 : ℝ) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq]
    ring
  | monomial m a =>
    rw [Polynomial.monomial_comp]
    have hpow : (-Polynomial.X : ℝ[X]) ^ m = Polynomial.C ((-1 : ℝ) ^ m) * Polynomial.X ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow]
      simp
    rw [hpow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    by_cases hjm : j = m
    · subst hjm
      simp [mul_comm]
    · simp [hjm]

private lemma neg_one_pow_sq (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

/-- Parity symmetry for monic orthogonal polynomials of `singularJacobiWeight k α t` on
`[-1, 1]`: `P_n(-X) = (-1)^n * P_n(X)`. -/
theorem poly_comp_neg_eq {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    (P n).comp (-Polynomial.X) = Polynomial.C ((-1 : ℝ) ^ n) * P n := by
  let Q : ℕ → ℝ[X] := fun m ↦ Polynomial.C ((-1 : ℝ) ^ m) * (P m).comp (-Polynomial.X)
  have hQ_deg : ∀ m, (Q m).natDegree = m := by
    intro m
    have hne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hcomp_deg : ((P m).comp (-Polynomial.X)).natDegree = m := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one,
        hO.natDegree m]
    rw [Polynomial.natDegree_C_mul hne, hcomp_deg]
  have hQ_monic : ∀ m, (Q m).Monic := by
    intro m
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg m]
    simp only [Q, Polynomial.coeff_C_mul, coeff_comp_neg_X]
    have hPm1 : (P m).coeff m = 1 := by
      have h1 := (hO.monic m).coeff_natDegree
      rwa [hO.natDegree m] at h1
    rw [hPm1, mul_one, neg_one_pow_sq]
  have hOQ :
      Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) Q h := by
    refine
      { monic := hQ_monic
        natDegree := hQ_deg
        integrable := fun i j ↦ hO.integrableOn_eval_mul_eval_mul_weight (Q i) (Q j)
        integrable_mul_x := fun i j ↦ by
          have h1 := hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.X * Q i) (Q j)
          refine MeasureTheory.IntegrableOn.congr_fun h1 (fun y _ ↦ ?_) measurableSet_Icc
          simp only [Polynomial.eval_mul, Polynomial.eval_X]
        normSq_pos := hO.normSq_pos
        ortho := fun i j ↦ ?_ }
    have hfun : (fun y ↦ (Q i).eval y * (Q j).eval y * singularJacobiWeight k α t y) =
        fun y ↦ ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j) *
          ((P i).eval (-y) * (P j).eval (-y) * singularJacobiWeight k α t (-y)) := by
      ext y
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_neg, Polynomial.eval_X, singularJacobiWeight_neg]
      ring
    rw [hfun, MeasureTheory.integral_const_mul,
      integral_Icc_neg_eq (fun y ↦ (P i).eval y * (P j).eval y * singularJacobiWeight k α t y),
      hO.ortho i j]
    by_cases hij : i = j
    · subst hij
      simp [neg_one_pow_sq]
    · simp [hij]
  have hPQ := (hO.eq_of_isMonicOrthogonalOn hOQ).1
  have hPn : P n = Polynomial.C ((-1 : ℝ) ^ n) * (P n).comp (-Polynomial.X) := by
    have := congrArg (fun f : ℕ → ℝ[X] ↦ f n) hPQ
    simpa [Q] using this
  calc
    (P n).comp (-Polynomial.X)
        = Polynomial.C ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (P n).comp (-Polynomial.X) := by
      rw [neg_one_pow_sq, Polynomial.C_1, one_mul]
    _ = Polynomial.C ((-1 : ℝ) ^ n) *
          (Polynomial.C ((-1 : ℝ) ^ n) * (P n).comp (-Polynomial.X)) := by
      rw [Polynomial.C_mul, mul_assoc]
    _ = Polynomial.C ((-1 : ℝ) ^ n) * P n := by rw [← hPn]

/-- Pointwise parity of monic orthogonal polynomials: `P_n(-y) = (-1)^n * P_n(y)`. -/
theorem poly_eval_neg {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) (y : ℝ) :
    (P n).eval (-y) = (-1 : ℝ) ^ n * (P n).eval y := by
  have hcomp := congrArg (Polynomial.eval y) (poly_comp_neg_eq hO n)
  simpa [Polynomial.eval_comp] using hcomp

/-- Coefficients of `P_n` of parity opposite to `n` vanish. -/
theorem poly_coeff_zero_of_ne_parity {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    {n j : ℕ} (hpar : (-1 : ℝ) ^ n * (-1 : ℝ) ^ j = -1) :
    (P n).coeff j = 0 := by
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff j) (poly_comp_neg_eq hO n)
  rw [coeff_comp_neg_X, Polynomial.coeff_C_mul] at hcoeff
  have hmul : (P n).coeff j = -(P n).coeff j := by
    calc
      (P n).coeff j = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (P n).coeff j := by
        rw [neg_one_pow_sq, one_mul]
      _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (P n).coeff j) := by ring
      _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ j * (P n).coeff j) := by rw [hcoeff]
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ j) * (P n).coeff j := by ring
      _ = -(P n).coeff j := by rw [hpar]; ring
  linarith

/-- For the symmetric singular Jacobi weight on `[-1, 1]`, the `[z^{n-1}]` subleading coefficient
vanishes (`main.tex:131`). -/
theorem subleadingCoeff_eq_zero {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    Polynomial.subleadingCoeff P n = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Polynomial.subleadingCoeff_succ]
    refine poly_coeff_zero_of_ne_parity hO ?_
    calc
      (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by ring
      _ = -1 := by rw [neg_one_pow_sq]

/-- Explicit formula `P_1(X) = X` for the degree-1 monic orthogonal polynomial. -/
theorem poly_one_eq_X {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    P 1 = Polynomial.X := by
  have h0 : (P 1).coeff 0 = 0 := poly_coeff_zero_of_ne_parity hO (by norm_num)
  have h1 : (P 1).coeff 1 = 1 := by
    have hm := (hO.monic 1).coeff_natDegree
    rwa [hO.natDegree 1] at hm
  ext j
  rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj1
  · have : j = 0 := Nat.lt_one_iff.mp hj0
    subst this
    simp [h0]
  · simp [h1]
  · have hdeg : (P 1).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree 1]; exact hj1)
    simp [hdeg, Polynomial.coeff_X, hj1.ne]

/-- Vanishing of the diagonal recurrence coefficient `α_n = 0` on `Icc (-1) 1`. -/
theorem monicRecAlpha_eq_zero {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    Polynomial.monicRecAlpha (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h n = 0 := by
  rw [Polynomial.monicRecAlpha_def]
  have hint : ∫ y in Icc (-1 : ℝ) 1,
      y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y = 0 := by
    refine integral_Icc_eq_zero_of_odd fun y ↦ ?_
    rw [poly_eval_neg hO n y, singularJacobiWeight_neg]
    have hsq : ((-1 : ℝ) ^ n * (P n).eval y) ^ 2 = ((P n).eval y) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    rw [hsq]
    ring
  rw [hint, zero_div]

/-- Vanishing of the diagonal recurrence coefficient `α_n = 0` on `Ioo (-1) 1`. -/
theorem monicRecAlpha_Ioo_eq_zero {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    Polynomial.monicRecAlpha (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t) P h n = 0 := by
  rw [Polynomial.monicRecAlpha_def, ← setIntegral_Icc_eq_Ioo, ← Polynomial.monicRecAlpha_def]
  exact monicRecAlpha_eq_zero hO n

/-- Symmetric three-term recurrence relation (`main.tex:137`, Eq. `\eqref{add-1}`):
`X * P n = P (n + 1) + C (β_n) * P (n - 1)`. -/
theorem three_term_recurrence_even {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    Polynomial.X * P n = P (n + 1) + Polynomial.C (Polynomial.monicRecBeta h n) * P (n - 1) := by
  have hrec := hO.three_term_recurrence n
  rw [monicRecAlpha_eq_zero hO n, Polynomial.C_0, zero_mul, add_zero] at hrec
  exact hrec

/-- Recurrence-subleading identity (`main.tex:142`, Eq. `\eqref{1.3}`):
`β_n = p(n, t) - p(n + 1, t)`. -/
theorem monicRecBeta_eq_subCoeffTwo_sub {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    Polynomial.monicRecBeta h n = subCoeffTwo P n - subCoeffTwo P (n + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff m) (three_term_recurrence_even hO (m + 1))
    simp only [Nat.add_sub_cancel, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hcoeff
    have hPm1 : (P m).coeff m = 1 := by
      have hm := (hO.monic m).coeff_natDegree
      rwa [hO.natDegree m] at hm
    rw [hPm1, mul_one] at hcoeff
    have hRHS : (P (m + 2)).coeff m = subCoeffTwo P (m + 2) := (subCoeffTwo_add_two P m).symm
    have hLHS : (Polynomial.X * P (m + 1)).coeff m = subCoeffTwo P (m + 1) := by
      cases m with
      | zero => simp
      | succ r =>
        rw [Polynomial.coeff_X_mul, subCoeffTwo_add_two]
    rw [hLHS, hRHS] at hcoeff
    linarith

/-- Telescoping sum (`main.tex:147`): `∑_{j=0}^{n-1} β_j = -p(n, t)`. -/
theorem sum_monicRecBeta_eq_neg_subCoeffTwo {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, Polynomial.monicRecBeta h j = -subCoeffTwo P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, monicRecBeta_eq_subCoeffTwo_sub hO n]
    ring

/-! ### Integrability and Chen--Ismail coefficient formulas `\eqref{A}` and `\eqref{B}` -/

/-- For `1 < |k|`, `0 < α`, and any polynomial `Q`, `(1 - y^2)⁻¹ * Q(y) * w(y)` is integrable on
`[-1, 1]`. -/
theorem integrableOn_inv_one_sub_sq_mul {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    (Q : ℝ[X]) :
    IntegrableOn (fun y ↦ (1 / (1 - y ^ 2)) * Q.eval y * singularJacobiWeight k α t y)
      (Icc (-1 : ℝ) 1) := by
  have hk_gt : (1 : ℝ) < k ^ 2 := by
    have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hk0 : k ≠ 0 := by intro h0; subst h0; norm_num at hk_gt
  have hz0 : (0 : ℝ) ∈ Set.univ \ {-1, 1, -k, k} := by
    refine ⟨Set.mem_univ 0, ?_⟩
    simp [hk0, hk0.symm]
  have hK0 := (hasLadderIBP_singularJacobi hk hα t).integrable_kernel 0 hz0 Q
  have hden_cont : ContinuousOn (fun y : ℝ ↦ (y ^ 2 - k ^ 2) ^ 2) (Icc (-1 : ℝ) 1) :=
    ((continuousOn_id.pow 2).sub continuousOn_const).pow 2
  have hden_ne : ∀ y ∈ Icc (-1 : ℝ) 1, (y ^ 2 - k ^ 2) ^ 2 ≠ 0 := fun y hy ↦ by
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    exact pow_ne_zero 2 (by linarith)
  have hrest_cont :
      ContinuousOn (fun y : ℝ ↦
        (2 * t / (y ^ 2 - k ^ 2) ^ 2) * Q.eval y * singularJacobiWeight k α t y)
        (Icc (-1 : ℝ) 1) :=
    (((continuousOn_const.div hden_cont hden_ne).mul Q.continuous.continuousOn)).mul
      (continuousOn_singularJacobiWeight_regular hk hα t)
  have hrest_int :
      IntegrableOn (fun y : ℝ ↦
        (2 * t / (y ^ 2 - k ^ 2) ^ 2) * Q.eval y * singularJacobiWeight k α t y)
        (Ioo (-1 : ℝ) 1) :=
    hrest_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsum :
      IntegrableOn (fun y ↦ (2 * α)⁻¹ *
        (singularJacobiKernel k α t 0 y * Q.eval y * singularJacobiWeight k α t y +
          (2 * t / (y ^ 2 - k ^ 2) ^ 2) * Q.eval y * singularJacobiWeight k α t y))
        (Ioo (-1 : ℝ) 1) :=
    (hK0.add hrest_int).const_mul (2 * α)⁻¹
  have hIoo :
      IntegrableOn (fun y ↦ (1 / (1 - y ^ 2)) * Q.eval y * singularJacobiWeight k α t y)
        (Ioo (-1 : ℝ) 1) := by
    refine MeasureTheory.IntegrableOn.congr_fun hsum (fun y hy ↦ ?_) measurableSet_Ioo
    have hyk_ne : y ^ 2 - k ^ 2 ≠ 0 := by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
      linarith
    have h1y_ne : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    rw [singularJacobiKernel_apply]
    field_simp [hα.ne', hk0, hyk_ne, h1y_ne]
    ring
  exact (integrableOn_Icc_iff_Ioo _).mpr hIoo

/-- For `1 < |k|`, `0 < α`, `m, p : ℕ`, and any polynomial `Q`,
`(y^m / (y^2 - k^2)^p) * Q(y) * w(y)` is integrable on `[-1, 1]`. -/
theorem integrableOn_pow_div_sub_sq_mul {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    (m p : ℕ) (Q : ℝ[X]) :
    IntegrableOn
      (fun y ↦ (y ^ m / (y ^ 2 - k ^ 2) ^ p) * Q.eval y * singularJacobiWeight k α t y)
      (Icc (-1 : ℝ) 1) := by
  have hden_cont : ContinuousOn (fun y : ℝ ↦ (y ^ 2 - k ^ 2) ^ p) (Icc (-1 : ℝ) 1) :=
    ((continuousOn_id.pow 2).sub continuousOn_const).pow p
  have hden_ne : ∀ y ∈ Icc (-1 : ℝ) 1, (y ^ 2 - k ^ 2) ^ p ≠ 0 := fun y hy ↦ by
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    exact pow_ne_zero p (by linarith)
  have hcont :
      ContinuousOn (fun y : ℝ ↦
        (y ^ m / (y ^ 2 - k ^ 2) ^ p) * Q.eval y * singularJacobiWeight k α t y)
        (Icc (-1 : ℝ) 1) :=
    ((((continuousOn_id.pow m).div hden_cont hden_ne).mul Q.continuous.continuousOn)).mul
      (continuousOn_singularJacobiWeight_regular hk hα t)
  exact hcont.integrableOn_Icc

private lemma integral_x_mul_deriv_mul_poly {k α t : ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    ∫ y in Icc (-1 : ℝ) 1,
      y * (Polynomial.derivative (P n)).eval y * (P n).eval y * singularJacobiWeight k α t y =
      (n : ℝ) * h n := by
  let R : ℝ[X] := Polynomial.X * Polynomial.derivative (P n) - Polynomial.C (n : ℝ) * P n
  have hR_deg : R = 0 ∨ R.natDegree < n := by
    by_cases hR0 : R = 0
    · exact Or.inl hR0
    · refine Or.inr ?_
      have hcoeff : ∀ j, n ≤ j → R.coeff j = 0 := by
        intro j hj
        simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hj with rfl | hlt
        · cases n with
          | zero => simp
          | succ m =>
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
            have hm : (P (m + 1)).coeff (m + 1) = 1 := by
              have h1 := (hO.monic (m + 1)).coeff_natDegree
              rwa [hO.natDegree (m + 1)] at h1
            rw [hm]
            push_cast
            ring
        · have hj0 : 0 < j := lt_of_le_of_lt (Nat.zero_le n) hlt
          have hP1 : (Polynomial.X * Polynomial.derivative (P n)).coeff j = 0 := by
            obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
            have hzero : (P n).coeff (r + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree n]; exact hlt)
            simp [hzero]
          have hP2 : (P n).coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree n]; exact hlt)
          simp [hP1, hP2]
      by_contra hle
      push Not at hle
      exact (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        (by rw [Polynomial.leadingCoeff]; exact hcoeff _ hle)
  have hzero := hO.integral_eval_mul_eq_zero_of_natDegree_lt hR_deg
  have hfun :
      (fun y ↦ R.eval y * (P n).eval y * singularJacobiWeight k α t y) =
        fun y ↦ y * (Polynomial.derivative (P n)).eval y * (P n).eval y *
          singularJacobiWeight k α t y -
          (n : ℝ) * (((P n).eval y) ^ 2 * singularJacobiWeight k α t y) := by
    ext y
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hfun, MeasureTheory.integral_sub] at hzero
  · rw [MeasureTheory.integral_const_mul, hO.integral_sq_eq n] at hzero
    linarith
  · have h1 := hO.integrableOn_eval_mul_eval_mul_weight
      (Polynomial.X * Polynomial.derivative (P n)) (P n)
    refine MeasureTheory.IntegrableOn.congr_fun h1 (fun y _ ↦ ?_) measurableSet_Icc
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
  · have h2 : IntegrableOn (fun y ↦ (n : ℝ) * ((P n).eval y * (P n).eval y *
        singularJacobiWeight k α t y)) (Icc (-1 : ℝ) 1) :=
      (hO.integrable n n).const_mul (n : ℝ)
    refine MeasureTheory.IntegrableOn.congr_fun h2 (fun y _ ↦ ?_) measurableSet_Icc
    ring

/-- Exact integral representation for `a_n - (2n + 2α + 1)` (`main.tex:193`):
`a_n - (2n + 2α + 1) = (2t / h_n) ∫_{-1}^1 y^2 (y^2 - k^2)^{-2} P_n(y)^2 w(y) dy`. -/
theorem auxA_sub_eq_integral {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxA k α t P h n - (2 * (n : ℝ) + 2 * α + 1) =
      2 * t / h n *
        ∫ y in Icc (-1 : ℝ) 1,
          (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 *
            singularJacobiWeight k α t y := by
  have hL := hasLadderIBP_singularJacobi hk hα t
  have hibp := hL.ibp (Polynomial.X * P n * P n)
  have hRHS :
      ∫ y in Ioo (-1 : ℝ) 1,
          (Polynomial.derivative (Polynomial.X * P n * P n)).eval y *
            singularJacobiWeight k α t y =
        (2 * (n : ℝ) + 1) * h n := by
    rw [← setIntegral_Icc_eq_Ioo]
    have hder :
        (fun y ↦ (Polynomial.derivative (Polynomial.X * P n * P n)).eval y *
            singularJacobiWeight k α t y) =
          fun y ↦ ((P n).eval y) ^ 2 * singularJacobiWeight k α t y +
            2 * (y * (Polynomial.derivative (P n)).eval y * (P n).eval y *
              singularJacobiWeight k α t y) := by
      ext y
      simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      ring
    rw [hder, MeasureTheory.integral_add, MeasureTheory.integral_const_mul,
      hO.integral_sq_eq n, integral_x_mul_deriv_mul_poly hO n]
    · ring
    · have h1 := hO.integrable n n
      refine MeasureTheory.IntegrableOn.congr_fun h1 (fun y _ ↦ ?_) measurableSet_Icc
      ring
    · have h2 : IntegrableOn (fun y ↦ 2 * ((Polynomial.X * Polynomial.derivative (P n)).eval y *
          (P n).eval y * singularJacobiWeight k α t y)) (Icc (-1 : ℝ) 1) :=
        (hO.integrableOn_eval_mul_eval_mul_weight
          (Polynomial.X * Polynomial.derivative (P n)) (P n)).const_mul 2
      refine MeasureTheory.IntegrableOn.congr_fun h2 (fun y _ ↦ ?_) measurableSet_Icc
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
  let f₁ : ℝ → ℝ := fun y ↦
    2 * α * ((1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
  let f₂ : ℝ → ℝ := fun y ↦ 2 * α * (((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
  let f₃ : ℝ → ℝ := fun y ↦
    2 * t * ((y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
  have hint1 : IntegrableOn f₁ (Ioo (-1 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y ↦ 2 * α * ((1 / (1 - y ^ 2)) * (P n * P n).eval y *
        singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
      ((integrableOn_inv_one_sub_sq_mul hk hα t (P n * P n)).mono_set
        Ioo_subset_Icc_self).const_mul (2 * α)
    exact MeasureTheory.IntegrableOn.congr_fun h0
      (fun y _ ↦ by simp only [f₁, Polynomial.eval_mul]; ring) measurableSet_Ioo
  have hint2 : IntegrableOn f₂ (Ioo (-1 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y ↦ 2 * α * ((P n).eval y * (P n).eval y *
        singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
      ((hO.integrable n n).mono_set Ioo_subset_Icc_self).const_mul (2 * α)
    exact MeasureTheory.IntegrableOn.congr_fun h0
      (fun y _ ↦ by simp only [f₂]; ring) measurableSet_Ioo
  have hint3 : IntegrableOn f₃ (Ioo (-1 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y ↦ 2 * t * ((y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * (P n * P n).eval y *
        singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
      ((integrableOn_pow_div_sub_sq_mul hk hα t 2 2 (P n * P n)).mono_set
        Ioo_subset_Icc_self).const_mul (2 * t)
    exact MeasureTheory.IntegrableOn.congr_fun h0
      (fun y _ ↦ by simp only [f₃, Polynomial.eval_mul]; ring) measurableSet_Ioo
  have hsub12 : ∫ y in Ioo (-1 : ℝ) 1, (f₁ y - f₂ y) =
      (∫ y in Ioo (-1 : ℝ) 1, f₁ y) - ∫ y in Ioo (-1 : ℝ) 1, f₂ y :=
    MeasureTheory.integral_sub hint1 hint2
  have hsub123 : ∫ y in Ioo (-1 : ℝ) 1, (f₁ y - f₂ y - f₃ y) =
      (∫ y in Ioo (-1 : ℝ) 1, (f₁ y - f₂ y)) - ∫ y in Ioo (-1 : ℝ) 1, f₃ y :=
    MeasureTheory.integral_sub (hint1.sub hint2) hint3
  have hcongr :
      ∫ y in Ioo (-1 : ℝ) 1,
          (Polynomial.X * P n * P n).eval y * singularJacobiPotDeriv k α t y *
            singularJacobiWeight k α t y =
        ∫ y in Ioo (-1 : ℝ) 1, (f₁ y - f₂ y - f₃ y) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
      linarith
    simp only [f₁, f₂, f₃, Polynomial.eval_mul, Polynomial.eval_X, singularJacobiPotDeriv_apply]
    field_simp [h1y, hyk]
    ring
  have hLHS :
      ∫ y in Ioo (-1 : ℝ) 1,
          (Polynomial.X * P n * P n).eval y * singularJacobiPotDeriv k α t y *
            singularJacobiWeight k α t y =
        (2 * α *
          ∫ y in Icc (-1 : ℝ) 1,
            (1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y) -
          2 * α * h n -
          2 * t *
            ∫ y in Icc (-1 : ℝ) 1,
              (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 *
                singularJacobiWeight k α t y := by
    rw [hcongr, hsub123, hsub12]
    simp only [f₁, f₂, f₃, MeasureTheory.integral_const_mul, ← setIntegral_Icc_eq_Ioo,
      hO.integral_sq_eq n]
  have hcomb :
      (2 * α *
          ∫ y in Icc (-1 : ℝ) 1,
            (1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y) -
        2 * α * h n -
        2 * t *
          ∫ y in Icc (-1 : ℝ) 1,
            (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 *
              singularJacobiWeight k α t y =
        (2 * (n : ℝ) + 1) * h n :=
    hLHS.symm.trans (hibp.trans hRHS)
  set I₁ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
    (1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y
  set I₂ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
    (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y
  have hn0 : h n ≠ 0 := hO.normSq_ne_zero n
  rw [auxA_def]
  have halg : ∀ j₁ j₂ : ℝ,
      2 * α * j₁ - 2 * α * h n - 2 * t * j₂ = (2 * (n : ℝ) + 1) * h n →
      2 * α / h n * j₁ - (2 * (n : ℝ) + 2 * α + 1) = 2 * t / h n * j₂ := by
    intro j₁ j₂ hj
    field_simp [hn0]
    linarith
  exact halg I₁ I₂ hcomb

/-- Explicit Chen--Ismail formula `\eqref{A}` (`main.tex:193`):
`A_n(z) = a_n / (1 - z^2) + (a_n - 2n - 2α - 1) / (z^2 - k^2) + k^2 R_n / (z^2 - k^2)^2`. -/
theorem chenIsmailA_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) {z : ℝ} (hz : z ∈ Set.univ \ {-1, 1, -k, k}) :
    Polynomial.chenIsmailA (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
        (singularJacobiKernel k α t) P h n z =
      auxA k α t P h n / (1 - z ^ 2) +
        (auxA k α t P h n - 2 * (n : ℝ) - 2 * α - 1) / (z ^ 2 - k ^ 2) +
        k ^ 2 * auxR k α t P h n / (z ^ 2 - k ^ 2) ^ 2 := by
  have hz1 : 1 - z ^ 2 ≠ 0 := by
    intro h0
    have hsq : z ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> simp at hz
  have hzk : z ^ 2 - k ^ 2 ≠ 0 := by
    intro h0
    have hsq : z ^ 2 = k ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp at hz
  let K_even : ℝ → ℝ := fun y ↦
    2 * α / ((1 - z ^ 2) * (1 - y ^ 2)) +
      2 * t * y ^ 2 / ((z ^ 2 - k ^ 2) * (y ^ 2 - k ^ 2) ^ 2) +
      2 * t * k ^ 2 / ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2))
  let K_odd : ℝ → ℝ := fun y ↦
    2 * α * (y * z) / ((1 - z ^ 2) * (1 - y ^ 2)) -
      2 * t * (-y * z * (z ^ 2 + y ^ 2) + 2 * k ^ 2 * y * z) /
        ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2)
  let f₁ : ℝ → ℝ := fun y ↦ (1 - z ^ 2)⁻¹ * (2 * α) *
    ((1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
  let f₂ : ℝ → ℝ := fun y ↦ (z ^ 2 - k ^ 2)⁻¹ * (2 * t) *
    ((y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
  let f₃ : ℝ → ℝ := fun y ↦ (z ^ 2 - k ^ 2) ^ (-2 : ℤ) * (2 * t * k ^ 2) *
    ((1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
  have hint1 : IntegrableOn f₁ (Ioo (-1 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y ↦ (1 - z ^ 2)⁻¹ * (2 * α) * ((1 / (1 - y ^ 2)) *
        (P n * P n).eval y * singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
      ((integrableOn_inv_one_sub_sq_mul hk hα t (P n * P n)).mono_set
        Ioo_subset_Icc_self).const_mul ((1 - z ^ 2)⁻¹ * (2 * α))
    exact MeasureTheory.IntegrableOn.congr_fun h0
      (fun y _ ↦ by simp only [f₁, Polynomial.eval_mul]; ring) measurableSet_Ioo
  have hint2 : IntegrableOn f₂ (Ioo (-1 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y ↦ (z ^ 2 - k ^ 2)⁻¹ * (2 * t) *
        ((y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * (P n * P n).eval y *
          singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
      ((integrableOn_pow_div_sub_sq_mul hk hα t 2 2 (P n * P n)).mono_set
        Ioo_subset_Icc_self).const_mul ((z ^ 2 - k ^ 2)⁻¹ * (2 * t))
    exact MeasureTheory.IntegrableOn.congr_fun h0
      (fun y _ ↦ by simp only [f₂, Polynomial.eval_mul]; ring) measurableSet_Ioo
  have hint3 : IntegrableOn f₃ (Ioo (-1 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y ↦ (z ^ 2 - k ^ 2) ^ (-2 : ℤ) * (2 * t * k ^ 2) *
        ((y ^ 0 / (y ^ 2 - k ^ 2) ^ 1) * (P n * P n).eval y *
          singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
      ((integrableOn_pow_div_sub_sq_mul hk hα t 0 1 (P n * P n)).mono_set
        Ioo_subset_Icc_self).const_mul ((z ^ 2 - k ^ 2) ^ (-2 : ℤ) * (2 * t * k ^ 2))
    exact MeasureTheory.IntegrableOn.congr_fun h0
      (fun y _ ↦ by simp only [f₃, Polynomial.eval_mul, pow_zero, pow_one]; ring)
      measurableSet_Ioo
  have hKeven_int :
      IntegrableOn (fun y ↦ K_even y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
        (Ioo (-1 : ℝ) 1) := by
    refine MeasureTheory.IntegrableOn.congr_fun ((hint1.add hint2).add hint3) (fun y hy ↦ ?_)
      measurableSet_Ioo
    have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
      linarith
    dsimp only [Pi.add_apply]
    simp only [f₁, f₂, f₃, K_even, zpow_neg, zpow_two]
    field_simp [hz1, hzk, hy1, hyk]
  have hK_int :
      IntegrableOn (fun y ↦ singularJacobiKernel k α t z y * ((P n).eval y) ^ 2 *
        singularJacobiWeight k α t y) (Ioo (-1 : ℝ) 1) := by
    have h0 := (hasLadderIBP_singularJacobi hk hα t).integrable_kernel z hz (P n * P n)
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Ioo
    simp only [Polynomial.eval_mul]
    ring
  have hKodd_int :
      IntegrableOn (fun y ↦ K_odd y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
        (Ioo (-1 : ℝ) 1) := by
    refine MeasureTheory.IntegrableOn.congr_fun (hK_int.sub hKeven_int) (fun y hy ↦ ?_)
      measurableSet_Ioo
    have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
      linarith
    dsimp only [Pi.sub_apply]
    simp only [K_even, K_odd, singularJacobiKernel_apply]
    field_simp [hz1, hzk, hy1, hyk]
    ring
  have hKodd_zero :
      ∫ y in Ioo (-1 : ℝ) 1, K_odd y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y = 0 := by
    rw [← setIntegral_Icc_eq_Ioo]
    refine integral_Icc_eq_zero_of_odd fun y ↦ ?_
    rw [poly_eval_neg hO n y, singularJacobiWeight_neg]
    have hsq : ((-1 : ℝ) ^ n * (P n).eval y) ^ 2 = ((P n).eval y) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    rw [hsq]
    simp only [K_odd]
    ring
  have hsplit_int :
      ∫ y in Ioo (-1 : ℝ) 1,
          singularJacobiKernel k α t z y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y =
        ∫ y in Ioo (-1 : ℝ) 1,
          K_even y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by
    have hadd :
        ∫ y in Ioo (-1 : ℝ) 1,
            (K_even y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y +
              K_odd y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y) =
          ∫ y in Ioo (-1 : ℝ) 1,
            singularJacobiKernel k α t z y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
        obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
        linarith
      simp only [K_even, K_odd, singularJacobiKernel_apply]
      field_simp [hz1, hzk, hy1, hyk]
      ring
    rw [← hadd, MeasureTheory.integral_add hKeven_int hKodd_int, hKodd_zero, add_zero]
  have h12 : ∫ y in Ioo (-1 : ℝ) 1, (f₁ y + f₂ y) =
      (∫ y in Ioo (-1 : ℝ) 1, f₁ y) + ∫ y in Ioo (-1 : ℝ) 1, f₂ y :=
    MeasureTheory.integral_add hint1 hint2
  have h123 : ∫ y in Ioo (-1 : ℝ) 1, (f₁ y + f₂ y + f₃ y) =
      (∫ y in Ioo (-1 : ℝ) 1, (f₁ y + f₂ y)) + ∫ y in Ioo (-1 : ℝ) 1, f₃ y :=
    MeasureTheory.integral_add (hint1.add hint2) hint3
  have hcongr_even :
      ∫ y in Ioo (-1 : ℝ) 1, K_even y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y =
        ∫ y in Ioo (-1 : ℝ) 1, (f₁ y + f₂ y + f₃ y) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
      linarith
    simp only [f₁, f₂, f₃, K_even, zpow_neg, zpow_two]
    field_simp [hz1, hzk, hy1, hyk]
  have hKeven_eval :
      ∫ y in Ioo (-1 : ℝ) 1, K_even y * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y =
        ((1 - z ^ 2)⁻¹ * (2 * α) *
          ∫ y in Icc (-1 : ℝ) 1,
            (1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y) +
        ((z ^ 2 - k ^ 2)⁻¹ * (2 * t) *
          ∫ y in Icc (-1 : ℝ) 1,
            (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y) +
        (z ^ 2 - k ^ 2) ^ (-2 : ℤ) * (2 * t * k ^ 2) *
          ∫ y in Icc (-1 : ℝ) 1,
            (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by
    rw [hcongr_even, h123, h12]
    simp only [f₁, f₂, f₃, MeasureTheory.integral_const_mul, ← setIntegral_Icc_eq_Ioo]
  rw [Polynomial.chenIsmailA_def, hsplit_int, hKeven_eval]
  have hA := auxA_sub_eq_integral hk hα t hO n
  have hn0 : h n ≠ 0 := hO.normSq_ne_zero n
  rw [auxA_def] at hA
  rw [auxA_def, auxR_def]
  set I₁ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
    (1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y
  set I₂ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
    (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y
  set I₃ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
    (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y
  have halg : ∀ j₁ j₂ j₃ : ℝ,
      2 * α / h n * j₁ - (2 * (n : ℝ) + 2 * α + 1) = 2 * t / h n * j₂ →
      ((1 - z ^ 2)⁻¹ * (2 * α) * j₁ + (z ^ 2 - k ^ 2)⁻¹ * (2 * t) * j₂ +
          (z ^ 2 - k ^ 2) ^ (-2 : ℤ) * (2 * t * k ^ 2) * j₃) / h n =
        (2 * α / h n * j₁) / (1 - z ^ 2) +
          (2 * α / h n * j₁ - 2 * (n : ℝ) - 2 * α - 1) / (z ^ 2 - k ^ 2) +
          k ^ 2 * (2 * t / h n * j₃) / (z ^ 2 - k ^ 2) ^ 2 := by
    intro j₁ j₂ j₃ hj
    have hj' : 2 * α * j₁ - (2 * (n : ℝ) + 2 * α + 1) * h n = 2 * t * j₂ := by
      have hmul := congrArg (fun x : ℝ ↦ x * h n) hj
      field_simp [hn0] at hmul
      linarith
    rw [mul_assoc (z ^ 2 - k ^ 2)⁻¹ (2 * t) j₂, ← hj']
    simp only [zpow_neg, zpow_two]
    field_simp [hz1, hzk, hn0]
    ring
  exact halg I₁ I₂ I₃ hA

/-- Exact integral representation for `b_{n+1} - (n + 1)` (`main.tex:194`):
`b_{n+1} - (n + 1) = (2t / h_n) ∫_{-1}^1 y (y^2 - k^2)^{-2} P_{n+1}(y) P_n(y) w(y) dy`. -/
theorem auxB_sub_eq_integral {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxB k α t P h (n + 1) - ((n : ℝ) + 1) =
      2 * t / h n *
        ∫ y in Icc (-1 : ℝ) 1,
          (y / (y ^ 2 - k ^ 2) ^ 2) * (P (n + 1)).eval y * (P n).eval y *
            singularJacobiWeight k α t y := by
  have hL := hasLadderIBP_singularJacobi hk hα t
  have hO_oo :
      Polynomial.IsMonicOrthogonalOn (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t) P h :=
    (isMonicOrthogonalOn_Icc_iff_Ioo (singularJacobiWeight k α t) P h).mp hO
  have hibp := hL.ibp (P (n + 1) * P n)
  have hR_deg :
      Polynomial.derivative (P (n + 1)) - Polynomial.C ((n : ℝ) + 1) * P n = 0 ∨
        (Polynomial.derivative (P (n + 1)) - Polynomial.C ((n : ℝ) + 1) * P n).natDegree < n := by
    set R : ℝ[X] := Polynomial.derivative (P (n + 1)) - Polynomial.C ((n : ℝ) + 1) * P n
    by_cases hR0 : R = 0
    · exact Or.inl hR0
    · refine Or.inr ?_
      have hcoeff : ∀ j, n ≤ j → R.coeff j = 0 := by
        intro j hj
        simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
        rcases eq_or_lt_of_le hj with rfl | hlt
        · have hp1 : (P (n + 1)).coeff (n + 1) = 1 := by
            have h1 := (hO.monic (n + 1)).coeff_natDegree
            rwa [hO.natDegree (n + 1)] at h1
          have hp0 : (P n).coeff n = 1 := by
            have h1 := (hO.monic n).coeff_natDegree
            rwa [hO.natDegree n] at h1
          rw [hp1, hp0]
          ring
        · have h1 : (P (n + 1)).coeff (j + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (n + 1)]; omega)
          have h2 : (P n).coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree n]; exact hlt)
          simp [h1, h2]
      by_contra hle
      push Not at hle
      exact (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        (by rw [Polynomial.leadingCoeff]; exact hcoeff _ hle)
  have hdeg_pred :
      Polynomial.derivative (P n) = 0 ∨ (Polynomial.derivative (P n)).natDegree < n + 1 := by
    by_cases h0 : Polynomial.derivative (P n) = 0
    · exact Or.inl h0
    · exact Or.inr (lt_of_le_of_lt (Polynomial.natDegree_derivative_le (P n))
        (by rw [hO.natDegree n]; omega))
  have hRHS :
      ∫ y in Ioo (-1 : ℝ) 1,
          (Polynomial.derivative (P (n + 1) * P n)).eval y * singularJacobiWeight k α t y =
        ((n : ℝ) + 1) * h n := by
    rw [← setIntegral_Icc_eq_Ioo]
    have hfun :
        (fun y ↦ (Polynomial.derivative (P (n + 1) * P n)).eval y *
            singularJacobiWeight k α t y) =
          fun y ↦ (Polynomial.derivative (P (n + 1))).eval y * (P n).eval y *
              singularJacobiWeight k α t y +
            (Polynomial.derivative (P n)).eval y * (P (n + 1)).eval y *
              singularJacobiWeight k α t y := by
      ext y
      simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
      ring
    rw [hfun, MeasureTheory.integral_add
      (hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.derivative (P (n + 1))) (P n))
      (hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.derivative (P n)) (P (n + 1)))]
    rw [hO.integral_eval_mul_eq_zero_of_natDegree_lt hdeg_pred, add_zero]
    have hzero := hO.integral_eval_mul_eq_zero_of_natDegree_lt hR_deg
    have hsub_fun :
        (fun y ↦ (Polynomial.derivative (P (n + 1)) - Polynomial.C ((n : ℝ) + 1) * P n).eval y *
            (P n).eval y * singularJacobiWeight k α t y) =
          fun y ↦ (Polynomial.derivative (P (n + 1))).eval y * (P n).eval y *
              singularJacobiWeight k α t y -
            ((n : ℝ) + 1) * (((P n).eval y) ^ 2 * singularJacobiWeight k α t y) := by
      ext y
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [hsub_fun, MeasureTheory.integral_sub] at hzero
    · rw [MeasureTheory.integral_const_mul, hO.integral_sq_eq n] at hzero
      linarith
    · exact hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.derivative (P (n + 1))) (P n)
    · have h2 : IntegrableOn (fun y ↦ ((n : ℝ) + 1) * ((P n).eval y * (P n).eval y *
          singularJacobiWeight k α t y)) (Icc (-1 : ℝ) 1) :=
        (hO.integrable n n).const_mul ((n : ℝ) + 1)
      refine MeasureTheory.IntegrableOn.congr_fun h2 (fun y _ ↦ ?_) measurableSet_Icc
      ring
  let f₁ : ℝ → ℝ := fun y ↦ 2 * α *
    ((y / (1 - y ^ 2)) * (P (n + 1)).eval y * (P n).eval y * singularJacobiWeight k α t y)
  let f₂ : ℝ → ℝ := fun y ↦ 2 * t *
    ((y / (y ^ 2 - k ^ 2) ^ 2) * (P (n + 1)).eval y * (P n).eval y * singularJacobiWeight k α t y)
  have hint1 : IntegrableOn f₁ (Ioo (-1 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y ↦ (2 * α) * ((1 / (1 - y ^ 2)) *
        (Polynomial.X * P (n + 1) * P n).eval y * singularJacobiWeight k α t y))
        (Ioo (-1 : ℝ) 1) :=
      ((integrableOn_inv_one_sub_sq_mul hk hα t
        (Polynomial.X * P (n + 1) * P n)).mono_set Ioo_subset_Icc_self).const_mul (2 * α)
    exact MeasureTheory.IntegrableOn.congr_fun h0
      (fun y _ ↦ by simp only [f₁, Polynomial.eval_mul, Polynomial.eval_X]; ring)
      measurableSet_Ioo
  have hint2 : IntegrableOn f₂ (Ioo (-1 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y ↦ (2 * t) * ((y ^ 1 / (y ^ 2 - k ^ 2) ^ 2) *
        (P (n + 1) * P n).eval y * singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
      ((integrableOn_pow_div_sub_sq_mul hk hα t 1 2 (P (n + 1) * P n)).mono_set
        Ioo_subset_Icc_self).const_mul (2 * t)
    exact MeasureTheory.IntegrableOn.congr_fun h0
      (fun y _ ↦ by simp only [f₂, Polynomial.eval_mul, pow_one]; ring) measurableSet_Ioo
  have hsub12 : ∫ y in Ioo (-1 : ℝ) 1, (f₁ y - f₂ y) =
      (∫ y in Ioo (-1 : ℝ) 1, f₁ y) - ∫ y in Ioo (-1 : ℝ) 1, f₂ y :=
    MeasureTheory.integral_sub hint1 hint2
  have hcongr :
      ∫ y in Ioo (-1 : ℝ) 1,
          (P (n + 1) * P n).eval y * singularJacobiPotDeriv k α t y *
            singularJacobiWeight k α t y =
        ∫ y in Ioo (-1 : ℝ) 1, (f₁ y - f₂ y) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
      linarith
    simp only [f₁, f₂, Polynomial.eval_mul, singularJacobiPotDeriv_apply]
    field_simp [h1y, hyk]
  have hLHS :
      ∫ y in Ioo (-1 : ℝ) 1,
          (P (n + 1) * P n).eval y * singularJacobiPotDeriv k α t y *
            singularJacobiWeight k α t y =
        (2 * α *
          ∫ y in Icc (-1 : ℝ) 1,
            (y / (1 - y ^ 2)) * (P (n + 1)).eval y * (P n).eval y *
              singularJacobiWeight k α t y) -
          2 * t *
            ∫ y in Icc (-1 : ℝ) 1,
              (y / (y ^ 2 - k ^ 2) ^ 2) * (P (n + 1)).eval y * (P n).eval y *
                singularJacobiWeight k α t y := by
    rw [hcongr, hsub12]
    simp only [f₁, f₂, MeasureTheory.integral_const_mul, ← setIntegral_Icc_eq_Ioo]
  have hcomb :
      (2 * α *
          ∫ y in Icc (-1 : ℝ) 1,
            (y / (1 - y ^ 2)) * (P (n + 1)).eval y * (P n).eval y *
              singularJacobiWeight k α t y) -
        2 * t *
          ∫ y in Icc (-1 : ℝ) 1,
            (y / (y ^ 2 - k ^ 2) ^ 2) * (P (n + 1)).eval y * (P n).eval y *
              singularJacobiWeight k α t y =
        ((n : ℝ) + 1) * h n :=
    hLHS.symm.trans (hibp.trans hRHS)
  set I₁ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
    (y / (1 - y ^ 2)) * (P (n + 1)).eval y * (P n).eval y * singularJacobiWeight k α t y
  set I₂ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
    (y / (y ^ 2 - k ^ 2) ^ 2) * (P (n + 1)).eval y * (P n).eval y * singularJacobiWeight k α t y
  have hn0 : h n ≠ 0 := hO_oo.normSq_ne_zero n
  rw [auxB_succ]
  have halg : ∀ j₁ j₂ : ℝ,
      2 * α * j₁ - 2 * t * j₂ = ((n : ℝ) + 1) * h n →
      2 * α / h n * j₁ - ((n : ℝ) + 1) = 2 * t / h n * j₂ := by
    intro j₁ j₂ hj
    field_simp [hn0]
    linarith
  exact halg I₁ I₂ hcomb

/-- Explicit Chen--Ismail formula `\eqref{B}` (`main.tex:194`):
`B_n(z) = z b_n / (1 - z^2) + z (b_n - n) / (z^2 - k^2) + z r_n / (z^2 - k^2)^2`. -/
theorem chenIsmailB_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) {z : ℝ} (hz : z ∈ Set.univ \ {-1, 1, -k, k}) :
    Polynomial.chenIsmailB (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
        (singularJacobiKernel k α t) P h n z =
      z * auxB k α t P h n / (1 - z ^ 2) +
        z * (auxB k α t P h n - (n : ℝ)) / (z ^ 2 - k ^ 2) +
        z * auxLittleR k α t P h n / (z ^ 2 - k ^ 2) ^ 2 := by
  cases n with
  | zero =>
    simp [Polynomial.chenIsmailB_zero]
  | succ m =>
    have hz1 : 1 - z ^ 2 ≠ 0 := by
      intro h0
      have hsq : z ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> simp at hz
    have hzk : z ^ 2 - k ^ 2 ≠ 0 := by
      intro h0
      have hsq : z ^ 2 = k ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp at hz
    let K_even : ℝ → ℝ := fun y ↦
      2 * α / ((1 - z ^ 2) * (1 - y ^ 2)) -
        2 * t * (k ^ 4 - y ^ 2 * z ^ 2) / ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2)
    let K_odd : ℝ → ℝ := fun y ↦
      z / (1 - z ^ 2) * (2 * α * (y / (1 - y ^ 2))) +
        z / (z ^ 2 - k ^ 2) * (2 * t * (y / (y ^ 2 - k ^ 2) ^ 2)) +
        z / (z ^ 2 - k ^ 2) ^ 2 * (2 * t * (y / (y ^ 2 - k ^ 2)))
    let f₁ : ℝ → ℝ := fun y ↦ (z / (1 - z ^ 2)) * (2 * α) *
      ((y / (1 - y ^ 2)) * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y)
    let f₂ : ℝ → ℝ := fun y ↦ (z / (z ^ 2 - k ^ 2)) * (2 * t) *
      ((y / (y ^ 2 - k ^ 2) ^ 2) * (P (m + 1)).eval y * (P m).eval y *
        singularJacobiWeight k α t y)
    let f₃ : ℝ → ℝ := fun y ↦ (z / (z ^ 2 - k ^ 2) ^ 2) * (2 * t) *
      ((y / (y ^ 2 - k ^ 2)) * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y)
    have hint1 : IntegrableOn f₁ (Ioo (-1 : ℝ) 1) := by
      have h0 : IntegrableOn (fun y ↦ (z / (1 - z ^ 2)) * (2 * α) * ((1 / (1 - y ^ 2)) *
          (Polynomial.X * P (m + 1) * P m).eval y * singularJacobiWeight k α t y))
          (Ioo (-1 : ℝ) 1) :=
        ((integrableOn_inv_one_sub_sq_mul hk hα t
          (Polynomial.X * P (m + 1) * P m)).mono_set Ioo_subset_Icc_self).const_mul
          ((z / (1 - z ^ 2)) * (2 * α))
      exact MeasureTheory.IntegrableOn.congr_fun h0
        (fun y _ ↦ by simp only [f₁, Polynomial.eval_mul, Polynomial.eval_X]; ring)
        measurableSet_Ioo
    have hint2 : IntegrableOn f₂ (Ioo (-1 : ℝ) 1) := by
      have h0 : IntegrableOn (fun y ↦ (z / (z ^ 2 - k ^ 2)) * (2 * t) *
          ((y ^ 1 / (y ^ 2 - k ^ 2) ^ 2) * (P (m + 1) * P m).eval y *
            singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
        ((integrableOn_pow_div_sub_sq_mul hk hα t 1 2 (P (m + 1) * P m)).mono_set
          Ioo_subset_Icc_self).const_mul ((z / (z ^ 2 - k ^ 2)) * (2 * t))
      exact MeasureTheory.IntegrableOn.congr_fun h0
        (fun y _ ↦ by simp only [f₂, Polynomial.eval_mul, pow_one]; ring) measurableSet_Ioo
    have hint3 : IntegrableOn f₃ (Ioo (-1 : ℝ) 1) := by
      have h0 : IntegrableOn (fun y ↦ (z / (z ^ 2 - k ^ 2) ^ 2) * (2 * t) *
          ((y ^ 1 / (y ^ 2 - k ^ 2) ^ 1) * (P (m + 1) * P m).eval y *
            singularJacobiWeight k α t y)) (Ioo (-1 : ℝ) 1) :=
        ((integrableOn_pow_div_sub_sq_mul hk hα t 1 1 (P (m + 1) * P m)).mono_set
          Ioo_subset_Icc_self).const_mul ((z / (z ^ 2 - k ^ 2) ^ 2) * (2 * t))
      exact MeasureTheory.IntegrableOn.congr_fun h0
        (fun y _ ↦ by simp only [f₃, Polynomial.eval_mul, pow_one]; ring) measurableSet_Ioo
    have hKodd_int :
        IntegrableOn
          (fun y ↦ K_odd y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y)
          (Ioo (-1 : ℝ) 1) := by
      refine MeasureTheory.IntegrableOn.congr_fun ((hint1.add hint2).add hint3) (fun y hy ↦ ?_)
        measurableSet_Ioo
      have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
        obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
        linarith
      dsimp only [Pi.add_apply]
      simp only [f₁, f₂, f₃, K_odd]
      field_simp [hz1, hzk, hy1, hyk]
    have hK_int :
        IntegrableOn
          (fun y ↦ singularJacobiKernel k α t z y * (P (m + 1)).eval y * (P m).eval y *
            singularJacobiWeight k α t y) (Ioo (-1 : ℝ) 1) := by
      have h0 := (hasLadderIBP_singularJacobi hk hα t).integrable_kernel z hz (P (m + 1) * P m)
      refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Ioo
      simp only [Polynomial.eval_mul]
      ring
    have hKeven_int :
        IntegrableOn
          (fun y ↦ K_even y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y)
          (Ioo (-1 : ℝ) 1) := by
      refine MeasureTheory.IntegrableOn.congr_fun (hK_int.sub hKodd_int) (fun y hy ↦ ?_)
        measurableSet_Ioo
      have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
        obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
        linarith
      dsimp only [Pi.sub_apply]
      simp only [K_even, K_odd, singularJacobiKernel_apply]
      field_simp [hz1, hzk, hy1, hyk]
      ring
    have hKeven_zero :
        ∫ y in Ioo (-1 : ℝ) 1,
          K_even y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y = 0 := by
      rw [← setIntegral_Icc_eq_Ioo]
      refine integral_Icc_eq_zero_of_odd fun y ↦ ?_
      rw [poly_eval_neg hO (m + 1) y, poly_eval_neg hO m y, singularJacobiWeight_neg]
      have hpar : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
        calc
          (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by ring
          _ = -1 := by rw [neg_one_pow_sq]
      have hKeven_neg : K_even (-y) = K_even y := by
        simp only [K_even]
        ring
      rw [hKeven_neg]
      calc
        K_even y * ((-1 : ℝ) ^ (m + 1) * (P (m + 1)).eval y) *
            ((-1 : ℝ) ^ m * (P m).eval y) * singularJacobiWeight k α t y
            = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) *
                (K_even y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y) := by
          ring
        _ = -(K_even y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y) := by
          rw [hpar]
          ring
    have hsplit_int :
        ∫ y in Ioo (-1 : ℝ) 1,
            singularJacobiKernel k α t z y * (P (m + 1)).eval y * (P m).eval y *
              singularJacobiWeight k α t y =
          ∫ y in Ioo (-1 : ℝ) 1,
            K_odd y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y := by
      have hadd :
          ∫ y in Ioo (-1 : ℝ) 1,
              (K_even y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y +
                K_odd y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y) =
            ∫ y in Ioo (-1 : ℝ) 1,
              singularJacobiKernel k α t z y * (P (m + 1)).eval y * (P m).eval y *
                singularJacobiWeight k α t y := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
        have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
          obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
          linarith
        simp only [K_even, K_odd, singularJacobiKernel_apply]
        field_simp [hz1, hzk, hy1, hyk]
        ring
      rw [← hadd, MeasureTheory.integral_add hKeven_int hKodd_int, hKeven_zero, zero_add]
    have h12 : ∫ y in Ioo (-1 : ℝ) 1, (f₁ y + f₂ y) =
        (∫ y in Ioo (-1 : ℝ) 1, f₁ y) + ∫ y in Ioo (-1 : ℝ) 1, f₂ y :=
      MeasureTheory.integral_add hint1 hint2
    have h123 : ∫ y in Ioo (-1 : ℝ) 1, (f₁ y + f₂ y + f₃ y) =
        (∫ y in Ioo (-1 : ℝ) 1, (f₁ y + f₂ y)) + ∫ y in Ioo (-1 : ℝ) 1, f₃ y :=
      MeasureTheory.integral_add (hint1.add hint2) hint3
    have hcongr_odd :
        ∫ y in Ioo (-1 : ℝ) 1,
            K_odd y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y =
          ∫ y in Ioo (-1 : ℝ) 1, (f₁ y + f₂ y + f₃ y) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy1 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have hyk : y ^ 2 - k ^ 2 ≠ 0 := by
        obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk (Ioo_subset_Icc_self hy)
        linarith
      simp only [f₁, f₂, f₃, K_odd]
      field_simp [hz1, hzk, hy1, hyk]
    have hKodd_eval :
        ∫ y in Ioo (-1 : ℝ) 1,
            K_odd y * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y =
          ((z / (1 - z ^ 2)) * (2 * α) *
            ∫ y in Icc (-1 : ℝ) 1,
              (y / (1 - y ^ 2)) * (P (m + 1)).eval y * (P m).eval y *
                singularJacobiWeight k α t y) +
          ((z / (z ^ 2 - k ^ 2)) * (2 * t) *
            ∫ y in Icc (-1 : ℝ) 1,
              (y / (y ^ 2 - k ^ 2) ^ 2) * (P (m + 1)).eval y * (P m).eval y *
                singularJacobiWeight k α t y) +
          (z / (z ^ 2 - k ^ 2) ^ 2) * (2 * t) *
            ∫ y in Icc (-1 : ℝ) 1,
              (y / (y ^ 2 - k ^ 2)) * (P (m + 1)).eval y * (P m).eval y *
                singularJacobiWeight k α t y := by
      rw [hcongr_odd, h123, h12]
      simp only [f₁, f₂, f₃, MeasureTheory.integral_const_mul, ← setIntegral_Icc_eq_Ioo]
    rw [Polynomial.chenIsmailB_succ, hsplit_int, hKodd_eval]
    have hB := auxB_sub_eq_integral hk hα t hO m
    have hm0 : h m ≠ 0 := hO.normSq_ne_zero m
    rw [auxB_succ] at hB
    rw [auxB_succ, auxLittleR_succ]
    set I₁ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
      (y / (1 - y ^ 2)) * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y
    set I₂ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
      (y / (y ^ 2 - k ^ 2) ^ 2) * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y
    set I₃ : ℝ := ∫ y in Icc (-1 : ℝ) 1,
      (y / (y ^ 2 - k ^ 2)) * (P (m + 1)).eval y * (P m).eval y * singularJacobiWeight k α t y
    have halg : ∀ j₁ j₂ j₃ : ℝ,
        2 * α / h m * j₁ - ((m : ℝ) + 1) = 2 * t / h m * j₂ →
        ((z / (1 - z ^ 2)) * (2 * α) * j₁ + (z / (z ^ 2 - k ^ 2)) * (2 * t) * j₂ +
            (z / (z ^ 2 - k ^ 2) ^ 2) * (2 * t) * j₃) / h m =
          z * (2 * α / h m * j₁) / (1 - z ^ 2) +
            z * (2 * α / h m * j₁ - ((m : ℝ) + 1)) / (z ^ 2 - k ^ 2) +
            z * (2 * t / h m * j₃) / (z ^ 2 - k ^ 2) ^ 2 := by
      intro j₁ j₂ j₃ hj
      have hj' : 2 * α * j₁ - ((m : ℝ) + 1) * h m = 2 * t * j₂ := by
        have hmul := congrArg (fun x : ℝ ↦ x * h m) hj
        field_simp [hm0] at hmul
        linarith
      rw [mul_assoc (z / (z ^ 2 - k ^ 2)) (2 * t) j₂, ← hj']
      field_simp [hz1, hzk, hm0]
    push_cast
    exact halg I₁ I₂ I₃ hB

end Papers.arxiv_2103_07816

end
