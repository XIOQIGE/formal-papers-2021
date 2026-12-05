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

public import Papers.arxiv_2103_07816.LadderIdentities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Regular-Domain Bounds, $C^1$ Regularity, and Sound Derivative Identities (`arXiv:2103.07816v1`)

This module establishes quantitative bounds, $C^1$ parameter regularity in `t`, and the remaining
sound differential identities on the extended regular domain `1 < |k|, 0 < α`, inside
`namespace Papers.«arxiv-2103.07816»`:

## Main declarations

* `auxRRatio`, `auxR_eq_mul_auxRRatio`, `auxRRatio_bounds`,
  `auxRRatio_differentiable_and_continuous_deriv`: desingularized ratio `Q_n(t) = R_n(t)/t`
  extending smoothly through `t = 0` with `C^1` regularity on `ℝ`.
* `auxR_bounds`, `auxR_neg`, `auxA_gt`, `auxA_pos`, `auxB_one_gt_one`,
  `auxLittleR_one_bounds`, `auxLittleR_one_neg`, `monicRecBeta_one_le_one`: quantitative signs and
  two-sided bounds on the auxiliary integrals `R_n, a_n, r_n, b_n` and `β_1`.
* `aux_differentiableAt`, `tderiv_zhu_2_23_eq`, `tderiv_zhu_2_23_elim_eq`,
  `tderiv_monicRecBeta_elim_eq`: parameter differentiability and sound differential identities
  (`main.tex:339, 345, 359`).
* `concrete_k2_alpha1_bounds`: explicit numerical bounds at `k = 2, α = 1, n = 1` for
  `0 < t ≤ 1/100`.

## Source correspondence

`main.tex` (`arXiv:2103.07816v1`):
* Auxiliary quantities `R_n, a_n, r_n, b_n` (`main.tex:200-203`).
* Differentiating `\eqref{zhu2.23}` and substituting `\eqref{s3-2}` (`main.tex:339, 345, 359`).
-/

public section

open Filter MeasureTheory Set
open scoped Polynomial Topology

namespace Papers.arxiv_2103_07816

private lemma hk_sq_gt_one {k : ℝ} (hk : 1 < |k|) : (1 : ℝ) < k ^ 2 := by
  have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
  simpa [sq_abs] using habs

/-! ### Quantitative bounds on auxiliary integrals and `β_1` -/

/-- The canonical desingularized ratio `Q_n(t) = R_n(t) / t` defined on all of `ℝ` via the
Gram--Schmidt monic orthogonal polynomials of `singularJacobiWeight k α t`. -/
noncomputable def auxRRatio (k α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  2 / Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n *
    ∫ y in Icc (-1 : ℝ) 1,
      (1 / (y ^ 2 - k ^ 2)) *
        ((Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n).eval y) ^
          2 * singularJacobiWeight k α t y

theorem auxRRatio_def (k α : ℝ) (n : ℕ) :
    auxRRatio k α n = fun t ↦
      2 / Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n *
        ∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - k ^ 2)) *
            ((Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1)
              (singularJacobiWeight k α t) n).eval y) ^ 2 *
            singularJacobiWeight k α t y := by
  rfl

@[simp, grind =]
theorem auxRRatio_apply (k α : ℝ) (n : ℕ) (t : ℝ) :
    auxRRatio k α n t =
      2 / Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n *
        ∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - k ^ 2)) *
            ((Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1)
              (singularJacobiWeight k α t) n).eval y) ^ 2 *
            singularJacobiWeight k α t y := by
  rfl

/-- For any orthogonal family `(P, h)` at parameter `t`, `auxR k α t P h n = t * auxRRatio k α n t`.
-/
theorem auxR_eq_mul_auxRRatio {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxR k α t P h n = t * auxRRatio k α n t := by
  have heq := hO.eq_of_isMonicOrthogonalOn (isMonicOrthogonalOn_singularJacobi hk hα t)
  rw [auxR_def, auxRRatio, heq.1, heq.2]
  ring

/-- Uniform two-sided bounds on `auxRRatio k α n t` for all `t : ℝ`:
`-(2 / (k^2 - 1)) ≤ auxRRatio k α n t ≤ -(2 / k^2)`. -/
theorem auxRRatio_bounds {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (n : ℕ) (t : ℝ) :
    -(2 / (k ^ 2 - 1)) ≤ auxRRatio k α n t ∧ auxRRatio k α n t ≤ -(2 / k ^ 2) := by
  have hO := isMonicOrthogonalOn_singularJacobi hk hα t
  let P := Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
  let h := Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
  have hk1 : (1 : ℝ) < k ^ 2 := hk_sq_gt_one hk
  have hk_den1 : 0 < k ^ 2 - 1 := sub_pos.mpr hk1
  have hint_fn : IntegrableOn (fun y ↦ (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 *
      singularJacobiWeight k α t y) (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_div_sub_sq_mul hk hα t 0 1 (P n * P n)
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Icc
    simp only [pow_zero, pow_one, Polynomial.eval_mul]
    ring
  have hint_sq : IntegrableOn (fun y ↦ ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
      (Icc (-1 : ℝ) 1) := by
    have h0 := hO.integrable n n
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Icc
    ring
  have hsq_eq : ∫ y in Icc (-1 : ℝ) 1, ((P n).eval y) ^ 2 * singularJacobiWeight k α t y = h n :=
    hO.integral_sq_eq n
  have hlb_int : -(1 / (k ^ 2 - 1)) * h n ≤
      ∫ y in Icc (-1 : ℝ) 1,
        (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by
    rw [← hsq_eq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (hint_sq.const_mul _) hint_fn measurableSet_Icc
      fun y hy ↦ ?_
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hkz_ge : k ^ 2 - 1 ≤ k ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hinv : -(1 / (k ^ 2 - 1)) ≤ 1 / (y ^ 2 - k ^ 2) := by
      have heq : 1 / (y ^ 2 - k ^ 2) = -(1 / (k ^ 2 - y ^ 2)) := by
        have hneg : y ^ 2 - k ^ 2 = -(k ^ 2 - y ^ 2) := by ring
        rw [hneg, div_neg]
      rw [heq, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hk_den1 hkz_ge
    have hnn : 0 ≤ ((P n).eval y) ^ 2 * singularJacobiWeight k α t y :=
      mul_nonneg (sq_nonneg _) (singularJacobiWeight_nonneg k α t hy)
    calc
      -(1 / (k ^ 2 - 1)) * (((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
          ≤ (1 / (y ^ 2 - k ^ 2)) * (((P n).eval y) ^ 2 * singularJacobiWeight k α t y) :=
        mul_le_mul_of_nonneg_right hinv hnn
      _ = (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by ring
  have hub_int :
      (∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y) ≤
        -(1 / k ^ 2) * h n := by
    rw [← hsq_eq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hint_fn (hint_sq.const_mul _) measurableSet_Icc
      fun y hy ↦ ?_
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hkz_le : k ^ 2 - y ^ 2 ≤ k ^ 2 := by nlinarith [sq_nonneg y]
    have hinv : 1 / (y ^ 2 - k ^ 2) ≤ -(1 / k ^ 2) := by
      have heq : 1 / (y ^ 2 - k ^ 2) = -(1 / (k ^ 2 - y ^ 2)) := by
        have hneg : y ^ 2 - k ^ 2 = -(k ^ 2 - y ^ 2) := by ring
        rw [hneg, div_neg]
      rw [heq, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hkz hkz_le
    have hnn : 0 ≤ ((P n).eval y) ^ 2 * singularJacobiWeight k α t y :=
      mul_nonneg (sq_nonneg _) (singularJacobiWeight_nonneg k α t hy)
    calc
      (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y
          = (1 / (y ^ 2 - k ^ 2)) * (((P n).eval y) ^ 2 * singularJacobiWeight k α t y) := by ring
      _ ≤ -(1 / k ^ 2) * (((P n).eval y) ^ 2 * singularJacobiWeight k α t y) :=
        mul_le_mul_of_nonneg_right hinv hnn
  have hn_pos : 0 < h n := hO.normSq_pos n
  have hfac_pos : 0 ≤ 2 / h n := by positivity
  rw [auxRRatio]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlb_int hfac_pos
    have heq : 2 / h n * (-(1 / (k ^ 2 - 1)) * h n) = -(2 / (k ^ 2 - 1)) := by
      field_simp [hn_pos.ne']
    rwa [heq] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hub_int hfac_pos
    have heq : 2 / h n * (-(1 / k ^ 2) * h n) = -(2 / k ^ 2) := by
      field_simp [hn_pos.ne']
    rwa [heq] at hmul

/-- For `1 < |k|`, `0 < α`, and `0 ≤ t`, `auxR` satisfies the sharp uniform bounds
`-(2 * t / (k^2 - 1)) ≤ R_n(t) ≤ -(2 * t / k^2)`. -/
theorem auxR_bounds {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 ≤ t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    -(2 * t / (k ^ 2 - 1)) ≤ auxR k α t P h n ∧ auxR k α t P h n ≤ -(2 * t / k ^ 2) := by
  rw [auxR_eq_mul_auxRRatio hk hα hO n]
  obtain ⟨hlb, hub⟩ := auxRRatio_bounds hk hα n t
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlb ht
    linarith [show t * -(2 / (k ^ 2 - 1)) = -(2 * t / (k ^ 2 - 1)) by ring]
  · have hmul := mul_le_mul_of_nonneg_left hub ht
    linarith [show t * -(2 / k ^ 2) = -(2 * t / k ^ 2) by ring]

/-- For `1 < |k|`, `0 < α`, and `0 < t`, `R_n(t)` is strictly negative for every `n : ℕ`. -/
theorem auxR_neg {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxR k α t P h n < 0 := by
  have hk0 : 0 < k ^ 2 := by linarith [hk_sq_gt_one hk]
  have hub := (auxR_bounds hk hα ht.le hO n).2
  have hneg : -(2 * t / k ^ 2) < 0 := neg_lt_zero.mpr (by positivity)
  exact lt_of_le_of_lt hub hneg

/-- For `1 < |k|`, `0 < α`, and `0 < t`, `a_n(t) > 2n + 2α + 1` strictly for every `n : ℕ`. -/
theorem auxA_gt {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    2 * (n : ℝ) + 2 * α + 1 < auxA k α t P h n := by
  have heq := auxA_sub_eq_integral hk hα t hO n
  have hk_pos : 0 < k ^ 2 := by linarith [hk_sq_gt_one hk]
  have hXP_ne : Polynomial.X * P n ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (hO.monic n).ne_zero
  have hpos_XP : 0 < ∫ y in Icc (-1 : ℝ) 1,
      ((Polynomial.X * P n).eval y) ^ 2 * singularJacobiWeight k α t y :=
    integral_polySq_pos_singularJacobi_regular hk hα t hXP_ne
  have hint_XP : IntegrableOn (fun y ↦
      (1 / k ^ 4) * (((Polynomial.X * P n).eval y) ^ 2 * singularJacobiWeight k α t y))
      (Icc (-1 : ℝ) 1) := by
    have h0 := hO.integrableOn_eval_mul_eval_mul_weight (Polynomial.X * P n) (Polynomial.X * P n)
    refine (MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_)
      measurableSet_Icc).const_mul (1 / k ^ 4)
    ring
  have hint_rhs : IntegrableOn (fun y ↦
      (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y)
      (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_div_sub_sq_mul hk hα t 2 2 (P n * P n)
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Icc
    simp only [Polynomial.eval_mul]
    ring
  have hmono :
      (1 / k ^ 4) * ∫ y in Icc (-1 : ℝ) 1,
          ((Polynomial.X * P n).eval y) ^ 2 * singularJacobiWeight k α t y ≤
        ∫ y in Icc (-1 : ℝ) 1,
          (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hint_XP hint_rhs measurableSet_Icc fun y hy ↦ ?_
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hkz_le : k ^ 2 - y ^ 2 ≤ k ^ 2 := by nlinarith [sq_nonneg y]
    have hsq_le : (y ^ 2 - k ^ 2) ^ 2 ≤ k ^ 4 := by
      have habs : (k ^ 2 - y ^ 2) ^ 2 ≤ (k ^ 2) ^ 2 :=
        pow_le_pow_left₀ hkz.le hkz_le 2
      linarith [show (k ^ 2 - y ^ 2) ^ 2 = (y ^ 2 - k ^ 2) ^ 2 by ring,
        show (k ^ 2) ^ 2 = k ^ 4 by ring]
    have hsq_pos : 0 < (y ^ 2 - k ^ 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hinv : 1 / k ^ 4 ≤ 1 / (y ^ 2 - k ^ 2) ^ 2 :=
      one_div_le_one_div_of_le hsq_pos hsq_le
    have hnn : 0 ≤ y ^ 2 * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y :=
      mul_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg _)) (singularJacobiWeight_nonneg k α t hy)
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    calc
      1 / k ^ 4 * ((y * (P n).eval y) ^ 2 * singularJacobiWeight k α t y)
          = (1 / k ^ 4) * (y ^ 2 * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y) := by ring
      _ ≤ (1 / (y ^ 2 - k ^ 2) ^ 2) *
            (y ^ 2 * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y) :=
        mul_le_mul_of_nonneg_right hinv hnn
      _ = (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by
        ring
  have hk4 : 0 < k ^ 4 := by nlinarith
  have hI_pos : 0 < ∫ y in Icc (-1 : ℝ) 1,
      (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y :=
    lt_of_lt_of_le (mul_pos (by positivity) hpos_XP) hmono
  have hfac_pos : 0 < 2 * t / h n := div_pos (by positivity) (hO.normSq_pos n)
  linarith [mul_pos hfac_pos hI_pos]

/-- For `1 < |k|`, `0 < α`, and `0 < t`, `a_n(t) > 0` for every `n : ℕ`. -/
theorem auxA_pos {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    0 < auxA k α t P h n := by
  have hlt := auxA_gt hk hα ht hO n
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 2 * α + 1 := by positivity
  exact lt_trans hpos hlt

/-- For `1 < |k|`, `0 < α`, and `0 < t`, `β_1(t) ≤ 1` because `h_1 = ∫ y^2 w ≤ ∫ w = h_0`. -/
theorem monicRecBeta_one_le_one {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    Polynomial.monicRecBeta h 1 ≤ 1 := by
  rw [Polynomial.monicRecBeta_succ]
  have h1_eq : h 1 = ∫ y in Icc (-1 : ℝ) 1, y ^ 2 * singularJacobiWeight k α t y := by
    have hsq := (hO.integral_sq_eq 1).symm
    rw [poly_one_eq_X hO] at hsq
    simpa [Polynomial.eval_X] using hsq
  have h0_eq : h 0 = ∫ y in Icc (-1 : ℝ) 1, singularJacobiWeight k α t y := by
    have hsq := (hO.integral_sq_eq 0).symm
    rw [hO.poly_zero_eq_one] at hsq
    simpa [Polynomial.eval_one] using hsq
  have hint0 : IntegrableOn (singularJacobiWeight k α t) (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_mul_singularJacobi_regular hk hα t 0
    simpa only [pow_zero, one_mul] using h0
  have hle : h 1 ≤ h 0 := by
    rw [h1_eq, h0_eq]
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_pow_mul_singularJacobi_regular hk hα t 2) hint0
      measurableSet_Icc fun y hy ↦ ?_
    have hy_sq : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    exact mul_le_of_le_one_left (singularJacobiWeight_nonneg k α t hy) hy_sq
  exact (div_le_one (hO.normSq_pos 0)).mpr hle

/-- Exact bounds on `b_1(t) - 1` for `1 < |k|`, `0 < α`, and `0 ≤ t`:
`2 * t / k^4 * β_1 ≤ b_1 - 1 ≤ 2 * t / (k^2 - 1)^2 * β_1`. -/
theorem auxB_one_sub_one_bounds {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 ≤ t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    2 * t / k ^ 4 * Polynomial.monicRecBeta h 1 ≤ auxB k α t P h 1 - 1 ∧
      auxB k α t P h 1 - 1 ≤ 2 * t / (k ^ 2 - 1) ^ 2 * Polynomial.monicRecBeta h 1 := by
  have hs1 := s1_b_add hk hα t hO 0
  rw [auxB_zero, add_zero] at hs1
  have hA0 := auxA_sub_eq_integral hk hα t hO 0
  rw [hO.poly_zero_eq_one] at hA0
  have hb1 : auxB k α t P h 1 - 1 =
      2 * t / h 0 * ∫ y in Icc (-1 : ℝ) 1,
        (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * singularJacobiWeight k α t y := by
    have heq : auxB k α t P h 1 - 1 = auxA k α t P h 0 - (2 * ((0 : ℕ) : ℝ) + 2 * α + 1) := by
      simp only [Nat.cast_zero, mul_zero, zero_add]
      linarith
    rw [heq, hA0]
    simp
  have h1_eq : h 1 = ∫ y in Icc (-1 : ℝ) 1, y ^ 2 * singularJacobiWeight k α t y := by
    have hsq := (hO.integral_sq_eq 1).symm
    rw [poly_one_eq_X hO] at hsq
    simpa [Polynomial.eval_X] using hsq
  have hint_num : IntegrableOn
      (fun y ↦ (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * singularJacobiWeight k α t y)
      (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_div_sub_sq_mul hk hα t 2 2 1
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Icc
    simp
  have hint_y2 := integrableOn_pow_mul_singularJacobi_regular hk hα t 2
  have hk1 : (1 : ℝ) < k ^ 2 := hk_sq_gt_one hk
  have hk_den1 : 0 < (k ^ 2 - 1) ^ 2 := pow_pos (sub_pos.mpr hk1) 2
  have hlb_int : (1 / k ^ 4) * h 1 ≤
      ∫ y in Icc (-1 : ℝ) 1, (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * singularJacobiWeight k α t y := by
    rw [h1_eq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (hint_y2.const_mul _) hint_num measurableSet_Icc
      fun y hy ↦ ?_
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hkz_le : k ^ 2 - y ^ 2 ≤ k ^ 2 := by nlinarith [sq_nonneg y]
    have hsq_le : (y ^ 2 - k ^ 2) ^ 2 ≤ k ^ 4 := by
      have habs : (k ^ 2 - y ^ 2) ^ 2 ≤ (k ^ 2) ^ 2 := pow_le_pow_left₀ hkz.le hkz_le 2
      linarith [show (k ^ 2 - y ^ 2) ^ 2 = (y ^ 2 - k ^ 2) ^ 2 by ring,
        show (k ^ 2) ^ 2 = k ^ 4 by ring]
    have hsq_pos : 0 < (y ^ 2 - k ^ 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hinv : 1 / k ^ 4 ≤ 1 / (y ^ 2 - k ^ 2) ^ 2 := one_div_le_one_div_of_le hsq_pos hsq_le
    have hnn : 0 ≤ y ^ 2 * singularJacobiWeight k α t y :=
      mul_nonneg (sq_nonneg y) (singularJacobiWeight_nonneg k α t hy)
    calc
      1 / k ^ 4 * (y ^ 2 * singularJacobiWeight k α t y)
          ≤ 1 / (y ^ 2 - k ^ 2) ^ 2 * (y ^ 2 * singularJacobiWeight k α t y) :=
        mul_le_mul_of_nonneg_right hinv hnn
      _ = (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * singularJacobiWeight k α t y := by ring
  have hub_int :
      (∫ y in Icc (-1 : ℝ) 1, (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * singularJacobiWeight k α t y) ≤
        (1 / (k ^ 2 - 1) ^ 2) * h 1 := by
    rw [h1_eq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hint_num (hint_y2.const_mul _) measurableSet_Icc
      fun y hy ↦ ?_
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hkz_ge : k ^ 2 - 1 ≤ k ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hsq_ge : (k ^ 2 - 1) ^ 2 ≤ (y ^ 2 - k ^ 2) ^ 2 := by
      have habs : (k ^ 2 - 1) ^ 2 ≤ (k ^ 2 - y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hkz_ge 2
      linarith
    have hinv : 1 / (y ^ 2 - k ^ 2) ^ 2 ≤ 1 / (k ^ 2 - 1) ^ 2 :=
      one_div_le_one_div_of_le hk_den1 hsq_ge
    have hnn : 0 ≤ y ^ 2 * singularJacobiWeight k α t y :=
      mul_nonneg (sq_nonneg y) (singularJacobiWeight_nonneg k α t hy)
    calc
      (y ^ 2 / (y ^ 2 - k ^ 2) ^ 2) * singularJacobiWeight k α t y
          = 1 / (y ^ 2 - k ^ 2) ^ 2 * (y ^ 2 * singularJacobiWeight k α t y) := by ring
      _ ≤ 1 / (k ^ 2 - 1) ^ 2 * (y ^ 2 * singularJacobiWeight k α t y) :=
        mul_le_mul_of_nonneg_right hinv hnn
  have h0_pos : 0 < h 0 := hO.normSq_pos 0
  have hfac_nn : 0 ≤ 2 * t / h 0 := by positivity
  rw [hb1, Polynomial.monicRecBeta_succ]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlb_int hfac_nn
    have heq : 2 * t / h 0 * (1 / k ^ 4 * h 1) = 2 * t / k ^ 4 * (h 1 / h 0) := by
      field_simp [h0_pos.ne']
    rwa [heq] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hub_int hfac_nn
    have heq : 2 * t / h 0 * (1 / (k ^ 2 - 1) ^ 2 * h 1) =
        2 * t / (k ^ 2 - 1) ^ 2 * (h 1 / h 0) := by
      field_simp [h0_pos.ne']
    rwa [heq] at hmul

/-- For `1 < |k|`, `0 < α`, and `0 < t`, `b_1(t) > 1` strictly. -/
theorem auxB_one_gt_one {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    1 < auxB k α t P h 1 := by
  have hlb := (auxB_one_sub_one_bounds hk hα ht.le hO).1
  have hk0 : 0 < k ^ 4 := by nlinarith [hk_sq_gt_one hk]
  have hb_pos : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hpos : 0 < 2 * t / k ^ 4 * Polynomial.monicRecBeta h 1 := by positivity
  linarith

/-- Two-sided bounds on `r_1(t)` for `1 < |k|`, `0 < α`, and `0 ≤ t`:
`-(2 * t / (k^2 - 1)) * β_1 ≤ r_1(t) ≤ -(2 * t / k^2) * β_1`. -/
theorem auxLittleR_one_bounds {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 ≤ t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    -(2 * t / (k ^ 2 - 1)) * Polynomial.monicRecBeta h 1 ≤ auxLittleR k α t P h 1 ∧
      auxLittleR k α t P h 1 ≤ -(2 * t / k ^ 2) * Polynomial.monicRecBeta h 1 := by
  rw [auxLittleR_succ, poly_one_eq_X hO, hO.poly_zero_eq_one]
  have h1_eq : h 1 = ∫ y in Icc (-1 : ℝ) 1, y ^ 2 * singularJacobiWeight k α t y := by
    have hsq := (hO.integral_sq_eq 1).symm
    rw [poly_one_eq_X hO] at hsq
    simpa [Polynomial.eval_X] using hsq
  have hint_num : IntegrableOn
      (fun y ↦ (y / (y ^ 2 - k ^ 2)) * y * 1 * singularJacobiWeight k α t y)
      (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_div_sub_sq_mul hk hα t 2 1 1
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Icc
    simp only [Polynomial.eval_one, mul_one, pow_one]
    ring
  have hint_y2 := integrableOn_pow_mul_singularJacobi_regular hk hα t 2
  have hk1 : (1 : ℝ) < k ^ 2 := hk_sq_gt_one hk
  have hk_den1 : 0 < k ^ 2 - 1 := sub_pos.mpr hk1
  have hlb_int : -(1 / (k ^ 2 - 1)) * h 1 ≤
      ∫ y in Icc (-1 : ℝ) 1,
        (y / (y ^ 2 - k ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
          singularJacobiWeight k α t y := by
    rw [h1_eq, ← MeasureTheory.integral_const_mul]
    have hnum_eq :
        ∫ y in Icc (-1 : ℝ) 1,
            (y / (y ^ 2 - k ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
              singularJacobiWeight k α t y =
          ∫ y in Icc (-1 : ℝ) 1,
            (y / (y ^ 2 - k ^ 2)) * y * 1 * singularJacobiWeight k α t y := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      simp
    rw [hnum_eq]
    refine MeasureTheory.setIntegral_mono_on (hint_y2.const_mul _) hint_num measurableSet_Icc
      fun y hy ↦ ?_
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hkz_ge : k ^ 2 - 1 ≤ k ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hinv : -(1 / (k ^ 2 - 1)) ≤ 1 / (y ^ 2 - k ^ 2) := by
      have heq : 1 / (y ^ 2 - k ^ 2) = -(1 / (k ^ 2 - y ^ 2)) := by
        have hneg : y ^ 2 - k ^ 2 = -(k ^ 2 - y ^ 2) := by ring
        rw [hneg, div_neg]
      rw [heq, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hk_den1 hkz_ge
    have hnn : 0 ≤ y ^ 2 * singularJacobiWeight k α t y :=
      mul_nonneg (sq_nonneg y) (singularJacobiWeight_nonneg k α t hy)
    calc
      -(1 / (k ^ 2 - 1)) * (y ^ 2 * singularJacobiWeight k α t y)
          ≤ (1 / (y ^ 2 - k ^ 2)) * (y ^ 2 * singularJacobiWeight k α t y) :=
        mul_le_mul_of_nonneg_right hinv hnn
      _ = (y / (y ^ 2 - k ^ 2)) * y * 1 * singularJacobiWeight k α t y := by ring
  have hub_int :
      (∫ y in Icc (-1 : ℝ) 1,
          (y / (y ^ 2 - k ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
            singularJacobiWeight k α t y) ≤
        -(1 / k ^ 2) * h 1 := by
    rw [h1_eq, ← MeasureTheory.integral_const_mul]
    have hnum_eq :
        ∫ y in Icc (-1 : ℝ) 1,
            (y / (y ^ 2 - k ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
              singularJacobiWeight k α t y =
          ∫ y in Icc (-1 : ℝ) 1,
            (y / (y ^ 2 - k ^ 2)) * y * 1 * singularJacobiWeight k α t y := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      simp
    rw [hnum_eq]
    refine MeasureTheory.setIntegral_mono_on hint_num (hint_y2.const_mul _) measurableSet_Icc
      fun y hy ↦ ?_
    obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α t hk hy
    have hkz_le : k ^ 2 - y ^ 2 ≤ k ^ 2 := by nlinarith [sq_nonneg y]
    have hinv : 1 / (y ^ 2 - k ^ 2) ≤ -(1 / k ^ 2) := by
      have heq : 1 / (y ^ 2 - k ^ 2) = -(1 / (k ^ 2 - y ^ 2)) := by
        have hneg : y ^ 2 - k ^ 2 = -(k ^ 2 - y ^ 2) := by ring
        rw [hneg, div_neg]
      rw [heq, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hkz hkz_le
    have hnn : 0 ≤ y ^ 2 * singularJacobiWeight k α t y :=
      mul_nonneg (sq_nonneg y) (singularJacobiWeight_nonneg k α t hy)
    calc
      (y / (y ^ 2 - k ^ 2)) * y * 1 * singularJacobiWeight k α t y
          = (1 / (y ^ 2 - k ^ 2)) * (y ^ 2 * singularJacobiWeight k α t y) := by ring
      _ ≤ -(1 / k ^ 2) * (y ^ 2 * singularJacobiWeight k α t y) :=
        mul_le_mul_of_nonneg_right hinv hnn
  have h0_pos : 0 < h 0 := hO.normSq_pos 0
  have hfac_nn : 0 ≤ 2 * t / h 0 := by positivity
  rw [Polynomial.monicRecBeta_succ]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlb_int hfac_nn
    have heq : 2 * t / h 0 * (-(1 / (k ^ 2 - 1)) * h 1) = -(2 * t / (k ^ 2 - 1)) * (h 1 / h 0) := by
      field_simp [h0_pos.ne']
    rwa [heq] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hub_int hfac_nn
    have heq : 2 * t / h 0 * (-(1 / k ^ 2) * h 1) = -(2 * t / k ^ 2) * (h 1 / h 0) := by
      field_simp [h0_pos.ne']
    rwa [heq] at hmul

/-- For `1 < |k|`, `0 < α`, and `0 < t`, `r_1(t) < 0` strictly. -/
theorem auxLittleR_one_neg {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    auxLittleR k α t P h 1 < 0 := by
  have hk0 : 0 < k ^ 2 := by linarith [hk_sq_gt_one hk]
  have hb_pos : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hub := (auxLittleR_one_bounds hk hα ht.le hO).2
  have hneg : -(2 * t / k ^ 2) * Polynomial.monicRecBeta h 1 < 0 := by
    have : 0 < 2 * t / k ^ 2 * Polynomial.monicRecBeta h 1 := by positivity
    linarith
  exact lt_of_le_of_lt hub hneg

/-! ### Explicit bounds at `(k = 2, α = 1)` for `0 < t ≤ 1 / 100` -/

private lemma integral_Icc_one_sub_sq :
    ∫ y in Icc (-1 : ℝ) 1, (1 - y ^ 2) = (4 / 3 : ℝ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_pow 2),
    intervalIntegral.integral_const, integral_pow]
  norm_num

private lemma integral_Icc_y_sq_mul_one_sub_sq :
    ∫ y in Icc (-1 : ℝ) 1, y ^ 2 * (1 - y ^ 2) = (4 / 15 : ℝ) := by
  have hfun : (fun y : ℝ ↦ y ^ 2 * (1 - y ^ 2)) = fun y ↦ y ^ 2 - y ^ 4 := by ext y; ring
  rw [hfun, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow 2)
      (intervalIntegral.intervalIntegrable_pow 4),
    integral_pow, integral_pow]
  norm_num

private lemma integral_Icc_one_sub_sq_sq :
    ∫ y in Icc (-1 : ℝ) 1, (1 - y ^ 2) ^ 2 = (16 / 15 : ℝ) := by
  have hfun : (fun y : ℝ ↦ (1 - y ^ 2) ^ 2) = fun y ↦ 1 - 2 * y ^ 2 + y ^ 4 := by ext y; ring
  rw [hfun, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_add
      (intervalIntegrable_const.sub ((intervalIntegral.intervalIntegrable_pow 2).const_mul 2))
      (intervalIntegral.intervalIntegrable_pow 4),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_pow 2).const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

private lemma integral_Icc_y_sq_mul_one_sub_sq_sq :
    ∫ y in Icc (-1 : ℝ) 1, y ^ 2 * (1 - y ^ 2) ^ 2 = (16 / 105 : ℝ) := by
  have hfun : (fun y : ℝ ↦ y ^ 2 * (1 - y ^ 2) ^ 2) =
      fun y ↦ y ^ 2 - 2 * y ^ 4 + y ^ 6 := by ext y; ring
  rw [hfun, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_add
      ((intervalIntegral.intervalIntegrable_pow 2).sub
        ((intervalIntegral.intervalIntegrable_pow 4).const_mul 2))
      (intervalIntegral.intervalIntegrable_pow 6),
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow 2)
      ((intervalIntegral.intervalIntegrable_pow 4).const_mul 2),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

private lemma exp_bounds_k2_small {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    1 ≤ Real.exp (t / (4 - y ^ 2)) ∧ Real.exp (t / (4 - y ^ 2)) ≤ 101 / 100 := by
  have hden_ge : 3 ≤ 4 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have harg_nn : 0 ≤ t / (4 - y ^ 2) := div_nonneg ht0 (by linarith)
  have harg_le : t / (4 - y ^ 2) ≤ 1 / 300 := by
    have h1 : t / (4 - y ^ 2) ≤ t / 3 := div_le_div_of_nonneg_left ht0 (by norm_num) hden_ge
    linarith
  refine ⟨Real.one_le_exp harg_nn, ?_⟩
  have hneg : 1 - t / (4 - y ^ 2) ≤ Real.exp (-(t / (4 - y ^ 2))) := by
    linarith [Real.add_one_le_exp (-(t / (4 - y ^ 2)))]
  have hexp_inv : Real.exp (t / (4 - y ^ 2)) = (Real.exp (-(t / (4 - y ^ 2))))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hexp_inv]
  have hpos_lhs : (100 / 101 : ℝ) ≤ 1 - t / (4 - y ^ 2) := by linarith
  have hinv_le : (Real.exp (-(t / (4 - y ^ 2))))⁻¹ ≤ (100 / 101 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans hpos_lhs hneg)
  linarith

private lemma concrete_k2_alpha1_weight_bounds {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    1 - y ^ 2 ≤ singularJacobiWeight 2 1 t y ∧
      singularJacobiWeight 2 1 t y ≤ 101 / 100 * (1 - y ^ 2) := by
  have hk : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have hw_eq : singularJacobiWeight 2 1 t y = (1 - y ^ 2) * Real.exp (t / (4 - y ^ 2)) := by
    obtain ⟨_, heq⟩ := singularJacobiWeight_eq_exp_sub 2 1 t hk hy
    rw [heq]
    norm_num
  obtain ⟨hexp_lb, hexp_ub⟩ := exp_bounds_k2_small ht0 ht1 hy
  have h1y_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  rw [hw_eq]
  refine ⟨?_, ?_⟩
  · calc
      1 - y ^ 2 = (1 - y ^ 2) * 1 := (mul_one _).symm
      _ ≤ (1 - y ^ 2) * Real.exp (t / (4 - y ^ 2)) := mul_le_mul_of_nonneg_left hexp_lb h1y_nn
  · calc
      (1 - y ^ 2) * Real.exp (t / (4 - y ^ 2)) ≤ (1 - y ^ 2) * (101 / 100) :=
        mul_le_mul_of_nonneg_left hexp_ub h1y_nn
      _ = 101 / 100 * (1 - y ^ 2) := by ring

private lemma concrete_k2_alpha1_moments {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h) :
    (4 / 3 : ℝ) ≤ h 0 ∧ h 0 ≤ 4 / 3 * (101 / 100) ∧
    (4 / 15 : ℝ) ≤ h 1 ∧ h 1 ≤ 4 / 15 * (101 / 100) ∧
    (19 / 100 : ℝ) ≤ Polynomial.monicRecBeta h 1 ∧
      Polynomial.monicRecBeta h 1 ≤ (21 / 100 : ℝ) := by
  have hk : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have hα : (0 : ℝ) < 1 := by norm_num
  have hint_1y2 : IntegrableOn (fun y : ℝ ↦ 1 - y ^ 2) (Icc (-1 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).integrableOn_Icc
  have hint_y2_1y2 : IntegrableOn (fun y : ℝ ↦ y ^ 2 * (1 - y ^ 2)) (Icc (-1 : ℝ) 1) :=
    ((continuousOn_id.pow 2).mul (continuousOn_const.sub (continuousOn_id.pow 2))).integrableOn_Icc
  have h0_eq : h 0 = ∫ y in Icc (-1 : ℝ) 1, singularJacobiWeight 2 1 t y := by
    have hsq := (hO.integral_sq_eq 0).symm
    rw [hO.poly_zero_eq_one] at hsq
    simpa [Polynomial.eval_one] using hsq
  have h1_eq : h 1 = ∫ y in Icc (-1 : ℝ) 1, y ^ 2 * singularJacobiWeight 2 1 t y := by
    have hsq := (hO.integral_sq_eq 1).symm
    rw [poly_one_eq_X hO] at hsq
    simpa [Polynomial.eval_X] using hsq
  have hint0 : IntegrableOn (singularJacobiWeight 2 1 t) (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_mul_singularJacobi_regular hk hα t 0
    simpa only [pow_zero, one_mul] using h0
  have hh0_lb : 4 / 3 ≤ h 0 := by
    rw [h0_eq, ← integral_Icc_one_sub_sq]
    exact MeasureTheory.setIntegral_mono_on hint_1y2 hint0 measurableSet_Icc
      fun y hy ↦ (concrete_k2_alpha1_weight_bounds ht0.le ht1 hy).1
  have hh0_ub : h 0 ≤ 4 / 3 * (101 / 100) := by
    have hmul : 4 / 3 * (101 / 100 : ℝ) = ∫ y in Icc (-1 : ℝ) 1, 101 / 100 * (1 - y ^ 2) := by
      rw [MeasureTheory.integral_const_mul, integral_Icc_one_sub_sq]
      ring
    rw [h0_eq, hmul]
    exact MeasureTheory.setIntegral_mono_on hint0 (hint_1y2.const_mul _) measurableSet_Icc
      fun y hy ↦ (concrete_k2_alpha1_weight_bounds ht0.le ht1 hy).2
  have hh1_lb : 4 / 15 ≤ h 1 := by
    rw [h1_eq, ← integral_Icc_y_sq_mul_one_sub_sq]
    exact MeasureTheory.setIntegral_mono_on hint_y2_1y2
      (integrableOn_pow_mul_singularJacobi_regular hk hα t 2) measurableSet_Icc fun y hy ↦
      mul_le_mul_of_nonneg_left (concrete_k2_alpha1_weight_bounds ht0.le ht1 hy).1 (sq_nonneg y)
  have hh1_ub : h 1 ≤ 4 / 15 * (101 / 100) := by
    have hmul : 4 / 15 * (101 / 100 : ℝ) =
        ∫ y in Icc (-1 : ℝ) 1, 101 / 100 * (y ^ 2 * (1 - y ^ 2)) := by
      rw [MeasureTheory.integral_const_mul, integral_Icc_y_sq_mul_one_sub_sq]
      ring
    rw [h1_eq, hmul]
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_pow_mul_singularJacobi_regular hk hα t 2) (hint_y2_1y2.const_mul _)
      measurableSet_Icc fun y hy ↦ ?_
    calc
      y ^ 2 * singularJacobiWeight 2 1 t y ≤ y ^ 2 * (101 / 100 * (1 - y ^ 2)) :=
        mul_le_mul_of_nonneg_left (concrete_k2_alpha1_weight_bounds ht0.le ht1 hy).2 (sq_nonneg y)
      _ = 101 / 100 * (y ^ 2 * (1 - y ^ 2)) := by ring
  have hbeta_lb : (19 / 100 : ℝ) ≤ Polynomial.monicRecBeta h 1 := by
    rw [Polynomial.monicRecBeta_succ, le_div_iff₀ (hO.normSq_pos 0)]
    nlinarith only [hh0_ub, hh1_lb]
  have hbeta_ub : Polynomial.monicRecBeta h 1 ≤ (21 / 100 : ℝ) := by
    rw [Polynomial.monicRecBeta_succ, div_le_iff₀ (hO.normSq_pos 0)]
    nlinarith only [hh0_lb, hh1_ub]
  exact ⟨hh0_lb, hh0_ub, hh1_lb, hh1_ub, hbeta_lb, hbeta_ub⟩

private lemma concrete_k2_alpha1_diff_Rr {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h)
    (hh0_lb : (4 / 3 : ℝ) ≤ h 0) :
    4 * auxR 2 1 t P h 0 - 4 * auxLittleR 2 1 t P h 1 ≥ -(17 / 10 * t) := by
  have hk : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have hα : (0 : ℝ) < 1 := by norm_num
  rw [auxR_def, auxLittleR_succ, hO.poly_zero_eq_one, poly_one_eq_X hO]
  have hintA : IntegrableOn (fun y ↦
      (1 / (y ^ 2 - 2 ^ 2)) * ((1 : ℝ[X]).eval y) ^ 2 * singularJacobiWeight 2 1 t y)
      (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_div_sub_sq_mul hk hα t 0 1 1
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Icc
    simp
  have hintB : IntegrableOn (fun y ↦
      (y / (y ^ 2 - 2 ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
        singularJacobiWeight 2 1 t y) (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_div_sub_sq_mul hk hα t 2 1 1
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Icc
    simp only [Polynomial.eval_one, Polynomial.eval_X, mul_one, pow_one]
    ring
  have hsub := (MeasureTheory.integral_sub hintA hintB).symm
  have hcongr :
      ∫ y in Icc (-1 : ℝ) 1,
          ((1 / (y ^ 2 - 2 ^ 2)) * ((1 : ℝ[X]).eval y) ^ 2 * singularJacobiWeight 2 1 t y -
            (y / (y ^ 2 - 2 ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
              singularJacobiWeight 2 1 t y) =
        -∫ y in Icc (-1 : ℝ) 1,
          ((1 - y ^ 2) / (4 - y ^ 2)) * singularJacobiWeight 2 1 t y := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hne1 : y ^ 2 - (2 : ℝ) ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hne2 : (4 : ℝ) - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    simp only [Polynomial.eval_one, Polynomial.eval_X, one_pow, mul_one]
    field_simp [hne1, hne2]
    ring
  have hnum_eq :
      4 * (2 * t / h 0 * ∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - 2 ^ 2)) * ((1 : ℝ[X]).eval y) ^ 2 * singularJacobiWeight 2 1 t y) -
        4 * (2 * t / h 0 * ∫ y in Icc (-1 : ℝ) 1,
          (y / (y ^ 2 - 2 ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
            singularJacobiWeight 2 1 t y) =
        -(8 * t / h 0 * ∫ y in Icc (-1 : ℝ) 1,
          ((1 - y ^ 2) / (4 - y ^ 2)) * singularJacobiWeight 2 1 t y) := by
    have hfactor :
        4 * (2 * t / h 0 * ∫ y in Icc (-1 : ℝ) 1,
            (1 / (y ^ 2 - 2 ^ 2)) * ((1 : ℝ[X]).eval y) ^ 2 * singularJacobiWeight 2 1 t y) -
          4 * (2 * t / h 0 * ∫ y in Icc (-1 : ℝ) 1,
            (y / (y ^ 2 - 2 ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
              singularJacobiWeight 2 1 t y) =
          8 * t / h 0 * ((∫ y in Icc (-1 : ℝ) 1,
              (1 / (y ^ 2 - 2 ^ 2)) * ((1 : ℝ[X]).eval y) ^ 2 * singularJacobiWeight 2 1 t y) -
            (∫ y in Icc (-1 : ℝ) 1,
              (y / (y ^ 2 - 2 ^ 2)) * (Polynomial.X).eval y * (1 : ℝ[X]).eval y *
                singularJacobiWeight 2 1 t y)) := by ring
    rw [hfactor, hsub, hcongr]
    ring
  have hint_lhs : IntegrableOn
      (fun y ↦ ((1 - y ^ 2) / (4 - y ^ 2)) * singularJacobiWeight 2 1 t y) (Icc (-1 : ℝ) 1) := by
    have h0 := integrableOn_pow_div_sub_sq_mul hk hα t 0 1 (Polynomial.X ^ 2 - 1)
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y hy ↦ ?_) measurableSet_Icc
    have hne1 : y ^ 2 - (2 : ℝ) ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hne2 : (4 : ℝ) - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    simp only [pow_zero, pow_one, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X]
    field_simp [hne1, hne2]
    ring
  have hc1 : ContinuousOn (fun y : ℝ ↦ (1 - y ^ 2) ^ 2) (Icc (-1 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).pow 2
  have hc2 : ContinuousOn (fun y : ℝ ↦ y ^ 2 * (1 - y ^ 2) ^ 2) (Icc (-1 : ℝ) 1) :=
    (continuousOn_id.pow 2).mul hc1
  have hint_ub : IntegrableOn
      (fun y : ℝ ↦ 101 / 100 * ((1 / 4) * (1 - y ^ 2) ^ 2 +
        (1 / 12) * (y ^ 2 * (1 - y ^ 2) ^ 2))) (Icc (-1 : ℝ) 1) :=
    ((continuousOn_const.mul ((continuousOn_const.mul hc1).add
      (continuousOn_const.mul hc2)))).integrableOn_Icc
  have hint_mono :
      ∫ y in Icc (-1 : ℝ) 1, ((1 - y ^ 2) / (4 - y ^ 2)) * singularJacobiWeight 2 1 t y ≤
        101 / 100 * ((1 / 4 : ℝ) * (16 / 15) + (1 / 12) * (16 / 105)) := by
    have hint1 : IntegrableOn (fun y : ℝ ↦ (1 / 4 : ℝ) * (1 - y ^ 2) ^ 2) (Icc (-1 : ℝ) 1) :=
      hc1.integrableOn_Icc.const_mul (1 / 4)
    have hint2 : IntegrableOn (fun y : ℝ ↦ (1 / 12 : ℝ) * (y ^ 2 * (1 - y ^ 2) ^ 2))
        (Icc (-1 : ℝ) 1) :=
      hc2.integrableOn_Icc.const_mul (1 / 12)
    have hrhs_eq :
        101 / 100 * ((1 / 4 : ℝ) * (16 / 15) + (1 / 12) * (16 / 105)) =
          ∫ y in Icc (-1 : ℝ) 1,
            101 / 100 * ((1 / 4) * (1 - y ^ 2) ^ 2 + (1 / 12) * (y ^ 2 * (1 - y ^ 2) ^ 2)) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint1 hint2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_Icc_one_sub_sq_sq, integral_Icc_y_sq_mul_one_sub_sq_sq]
    rw [hrhs_eq]
    refine MeasureTheory.setIntegral_mono_on hint_lhs hint_ub measurableSet_Icc fun y hy ↦ ?_
    have h1y_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hden_pos : 0 < 4 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hfrac_le : 1 / (4 - y ^ 2) ≤ 1 / 4 + y ^ 2 / 12 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith [hy.1, hy.2, sq_nonneg y]
    have hle1 : ((1 - y ^ 2) / (4 - y ^ 2)) * singularJacobiWeight 2 1 t y ≤
        ((1 - y ^ 2) / (4 - y ^ 2)) * (101 / 100 * (1 - y ^ 2)) :=
      mul_le_mul_of_nonneg_left (concrete_k2_alpha1_weight_bounds ht0.le ht1 hy).2
        (div_nonneg h1y_nn hden_pos.le)
    have hle2 : ((1 - y ^ 2) / (4 - y ^ 2)) * (101 / 100 * (1 - y ^ 2)) ≤
        101 / 100 * ((1 / 4 + y ^ 2 / 12) * (1 - y ^ 2) ^ 2) := by
      have heq : ((1 - y ^ 2) / (4 - y ^ 2)) * (101 / 100 * (1 - y ^ 2)) =
          101 / 100 * (1 / (4 - y ^ 2) * (1 - y ^ 2) ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg _)) (by norm_num)
    calc
      ((1 - y ^ 2) / (4 - y ^ 2)) * singularJacobiWeight 2 1 t y
          ≤ ((1 - y ^ 2) / (4 - y ^ 2)) * (101 / 100 * (1 - y ^ 2)) := hle1
      _ ≤ 101 / 100 * ((1 / 4 + y ^ 2 / 12) * (1 - y ^ 2) ^ 2) := hle2
      _ = 101 / 100 * ((1 / 4) * (1 - y ^ 2) ^ 2 + (1 / 12) * (y ^ 2 * (1 - y ^ 2) ^ 2)) := by
        ring
  have hnum_le :
      8 * t / h 0 * ∫ y in Icc (-1 : ℝ) 1,
          ((1 - y ^ 2) / (4 - y ^ 2)) * singularJacobiWeight 2 1 t y ≤
        8 * t / (4 / 3) * (101 / 100 * ((1 / 4 : ℝ) * (16 / 15) + (1 / 12) * (16 / 105))) := by
    have hfac1 : 8 * t / h 0 ≤ 8 * t / (4 / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hh0_lb
    have hint_nn : 0 ≤ ∫ y in Icc (-1 : ℝ) 1,
        ((1 - y ^ 2) / (4 - y ^ 2)) * singularJacobiWeight 2 1 t y := by
      refine MeasureTheory.setIntegral_nonneg measurableSet_Icc fun y hy ↦ ?_
      have h1y_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hden_pos : 0 < 4 - y ^ 2 := by nlinarith [hy.1, hy.2]
      exact mul_nonneg (div_nonneg h1y_nn hden_pos.le) (singularJacobiWeight_nonneg 2 1 t hy)
    exact mul_le_mul hfac1 hint_mono hint_nn (by positivity)
  have hbound : 8 * t / (4 / 3) * (101 / 100 * ((1 / 4 : ℝ) * (16 / 15) + (1 / 12) * (16 / 105))) ≤
      17 / 10 * t := by
    linarith only [ht0]
  rw [hnum_eq]
  linarith only [hnum_le, hbound]

/-- Explicit numerical estimates at `k = 2, α = 1, n = 1` for `0 < t ≤ 1 / 100`. -/
theorem concrete_k2_alpha1_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h) :
    (4 / 3 : ℝ) ≤ h 0 ∧ h 0 ≤ 4 / 3 * (101 / 100) ∧
    (4 / 15 : ℝ) ≤ h 1 ∧ h 1 ≤ 4 / 15 * (101 / 100) ∧
    (19 / 100 : ℝ) ≤ Polynomial.monicRecBeta h 1 ∧
      Polynomial.monicRecBeta h 1 ≤ (21 / 100 : ℝ) ∧
    1 < auxB 2 1 t P h 1 ∧ auxB 2 1 t P h 1 ≤ 101 / 100 ∧
      auxB 2 1 t P h 1 - 1 ≤ 42 / 900 * t ∧
    3 ≤ auxA 2 1 t P h 0 ∧ auxA 2 1 t P h 0 ≤ 301 / 100 ∧
    5 ≤ auxA 2 1 t P h 1 ∧ auxA 2 1 t P h 1 ≤ 501 / 100 ∧
    -(2 / 3 * t) ≤ auxR 2 1 t P h 0 ∧ auxR 2 1 t P h 0 ≤ -(1 / 2 * t) ∧
    -(2 / 3 * t) ≤ auxR 2 1 t P h 1 ∧ auxR 2 1 t P h 1 ≤ -(1 / 2 * t) ∧
    -(14 / 100 * t) ≤ auxLittleR 2 1 t P h 1 ∧
      auxLittleR 2 1 t P h 1 ≤ -(19 / 200 * t) ∧
    4 * auxR 2 1 t P h 0 - 4 * auxLittleR 2 1 t P h 1 ≥ -(17 / 10 * t) := by
  have hk : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have hα : (0 : ℝ) < 1 := by norm_num
  obtain ⟨hh0_lb, hh0_ub, hh1_lb, hh1_ub, hbeta_lb, hbeta_ub⟩ :=
    concrete_k2_alpha1_moments ht0 ht1 hO
  have hb_gt : 1 < auxB 2 1 t P h 1 := auxB_one_gt_one hk hα ht0 hO
  have hb_sub : auxB 2 1 t P h 1 - 1 ≤ 42 / 900 * t := by
    have hub := (auxB_one_sub_one_bounds hk hα ht0.le hO).2
    rw [show ((2 : ℝ) ^ 2 - 1) ^ 2 = 9 by norm_num] at hub
    have h1 : (2 * t / 9 : ℝ) * Polynomial.monicRecBeta h 1 ≤ (2 * t / 9) * (21 / 100) :=
      mul_le_mul_of_nonneg_left hbeta_ub (by positivity)
    linarith only [hub, h1]
  have hb_ub : auxB 2 1 t P h 1 ≤ 101 / 100 := by linarith only [hb_sub, ht1]
  have ha0_eq : auxA 2 1 t P h 0 = auxB 2 1 t P h 1 + 2 := by
    have hs1 := s1_b_add hk hα t hO 0
    rw [auxB_zero, add_zero] at hs1
    linarith only [hs1]
  have ha0_lb : 3 ≤ auxA 2 1 t P h 0 := by linarith only [ha0_eq, hb_gt]
  have ha0_ub : auxA 2 1 t P h 0 ≤ 301 / 100 := by linarith only [ha0_eq, hb_ub]
  have ha1_lb : 5 ≤ auxA 2 1 t P h 1 := by
    have hgt := auxA_gt hk hα ht0 hO 1
    rw [show 2 * ((1 : ℕ) : ℝ) + 2 * 1 + 1 = 5 by norm_num] at hgt
    linarith only [hgt]
  have ha1_ub : auxA 2 1 t P h 1 ≤ 501 / 100 := by
    have heq := auxA_sub_eq_integral hk hα t hO 1
    rw [poly_one_eq_X hO] at heq
    have h1_eq : h 1 = ∫ y in Icc (-1 : ℝ) 1, y ^ 2 * singularJacobiWeight 2 1 t y := by
      have hsq := (hO.integral_sq_eq 1).symm
      rw [poly_one_eq_X hO] at hsq
      simpa [Polynomial.eval_X] using hsq
    have hint_num : IntegrableOn
        (fun y ↦ (y ^ 2 / (y ^ 2 - 4) ^ 2) * y ^ 2 * singularJacobiWeight 2 1 t y)
        (Icc (-1 : ℝ) 1) := by
      have h0 := integrableOn_pow_div_sub_sq_mul hk hα t 4 2 1
      refine MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_) measurableSet_Icc
      simp only [Polynomial.eval_one, mul_one]
      ring
    have hint_1 := integrableOn_pow_mul_singularJacobi_regular hk hα t 2
    have hnum_le : ∫ y in Icc (-1 : ℝ) 1,
        (y ^ 2 / (y ^ 2 - 2 ^ 2) ^ 2) * ((Polynomial.X).eval y) ^ 2 *
          singularJacobiWeight 2 1 t y ≤ (1 / 9 : ℝ) * h 1 := by
      rw [h1_eq, ← MeasureTheory.integral_const_mul]
      have hcongr :
          ∫ y in Icc (-1 : ℝ) 1,
              (y ^ 2 / (y ^ 2 - 2 ^ 2) ^ 2) * ((Polynomial.X).eval y) ^ 2 *
                singularJacobiWeight 2 1 t y =
            ∫ y in Icc (-1 : ℝ) 1,
              (y ^ 2 / (y ^ 2 - 4) ^ 2) * y ^ 2 * singularJacobiWeight 2 1 t y := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
        simp only [Polynomial.eval_X]
        ring
      rw [hcongr]
      refine MeasureTheory.setIntegral_mono_on hint_num (hint_1.const_mul _) measurableSet_Icc
        fun y hy ↦ ?_
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      have hden_ge : 9 ≤ (y ^ 2 - 4) ^ 2 := by nlinarith [hy.1, hy.2]
      have hfrac : y ^ 2 / (y ^ 2 - 4) ^ 2 ≤ 1 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hnn : 0 ≤ y ^ 2 * singularJacobiWeight 2 1 t y :=
        mul_nonneg (sq_nonneg y) (singularJacobiWeight_nonneg 2 1 t hy)
      calc
        (y ^ 2 / (y ^ 2 - 4) ^ 2) * y ^ 2 * singularJacobiWeight 2 1 t y
            = (y ^ 2 / (y ^ 2 - 4) ^ 2) * (y ^ 2 * singularJacobiWeight 2 1 t y) := by ring
        _ ≤ (1 / 9) * (y ^ 2 * singularJacobiWeight 2 1 t y) :=
          mul_le_mul_of_nonneg_right hfrac hnn
    have hfac : 0 ≤ 2 * t / h 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hnum_le hfac
    have hcancel : 2 * t / h 1 * (1 / 9 * h 1) = 2 * t / 9 := by
      field_simp [(hO.normSq_pos 1).ne']
    rw [hcancel] at hmul
    rw [show 2 * ((1 : ℕ) : ℝ) + 2 * 1 + 1 = 5 by norm_num] at heq
    linarith only [heq, hmul, ht1]
  have hR0 := auxR_bounds hk hα ht0.le hO 0
  have hR1 := auxR_bounds hk hα ht0.le hO 1
  have hr1_b := auxLittleR_one_bounds hk hα ht0.le hO
  have hR0_lb : -(2 / 3 * t) ≤ auxR 2 1 t P h 0 := by
    have h0 := hR0.1
    rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] at h0
    linarith only [h0]
  have hR0_ub : auxR 2 1 t P h 0 ≤ -(1 / 2 * t) := by
    have h0 := hR0.2
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h0
    linarith only [h0]
  have hR1_lb : -(2 / 3 * t) ≤ auxR 2 1 t P h 1 := by
    have h0 := hR1.1
    rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] at h0
    linarith only [h0]
  have hR1_ub : auxR 2 1 t P h 1 ≤ -(1 / 2 * t) := by
    have h0 := hR1.2
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h0
    linarith only [h0]
  have hr1_lb : -(14 / 100 * t) ≤ auxLittleR 2 1 t P h 1 := by
    have h0 := hr1_b.1
    rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] at h0
    have h1 : -(2 * t / 3) * Polynomial.monicRecBeta h 1 ≥ -(2 * t / 3) * (21 / 100) := by
      nlinarith only [ht0, hbeta_ub]
    linarith only [h0, h1]
  have hr1_ub : auxLittleR 2 1 t P h 1 ≤ -(19 / 200 * t) := by
    have h0 := hr1_b.2
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h0
    have h1 : -(2 * t / 4) * Polynomial.monicRecBeta h 1 ≤ -(2 * t / 4) * (19 / 100) := by
      nlinarith only [ht0, hbeta_lb]
    linarith only [h0, h1]
  have hdiff_R_r : 4 * auxR 2 1 t P h 0 - 4 * auxLittleR 2 1 t P h 1 ≥ -(17 / 10 * t) :=
    concrete_k2_alpha1_diff_Rr ht0 ht1 hO hh0_lb
  exact ⟨hh0_lb, hh0_ub, hh1_lb, hh1_ub, hbeta_lb, hbeta_ub, hb_gt, hb_ub, hb_sub,
    ha0_lb, ha0_ub, ha1_lb, ha1_ub, hR0_lb, hR0_ub, hR1_lb, hR1_ub, hr1_lb, hr1_ub, hdiff_R_r⟩

/-! ### `C¹` regularity in `t` for orthogonal polynomials, norms, and `R_n(t) / t` -/

private def IsC1 (f : ℝ → ℝ) : Prop :=
  (∀ t, DifferentiableAt ℝ f t) ∧ Continuous (deriv f)

private lemma isC1_const (c : ℝ) : IsC1 (fun _ ↦ c) := by
  refine ⟨fun t ↦ differentiableAt_const c, ?_⟩
  have heq : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun t ↦ deriv_const t c
  rw [heq]
  exact continuous_const

private lemma isC1_add {f g : ℝ → ℝ} (hf : IsC1 f) (hg : IsC1 g) :
    IsC1 (fun t ↦ f t + g t) := by
  refine ⟨fun t ↦ (hf.1 t).add (hg.1 t), ?_⟩
  have heq : deriv (fun t ↦ f t + g t) = fun t ↦ deriv f t + deriv g t :=
    funext fun t ↦ deriv_add (hf.1 t) (hg.1 t)
  rw [heq]
  exact hf.2.add hg.2

private lemma isC1_sub {f g : ℝ → ℝ} (hf : IsC1 f) (hg : IsC1 g) :
    IsC1 (fun t ↦ f t - g t) := by
  refine ⟨fun t ↦ (hf.1 t).sub (hg.1 t), ?_⟩
  have heq : deriv (fun t ↦ f t - g t) = fun t ↦ deriv f t - deriv g t :=
    funext fun t ↦ deriv_sub (hf.1 t) (hg.1 t)
  rw [heq]
  exact hf.2.sub hg.2

private lemma isC1_mul {f g : ℝ → ℝ} (hf : IsC1 f) (hg : IsC1 g) :
    IsC1 (fun t ↦ f t * g t) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf.1 t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg.1 t).continuousAt
  refine ⟨fun t ↦ (hf.1 t).mul (hg.1 t), ?_⟩
  have heq : deriv (fun t ↦ f t * g t) = fun t ↦ deriv f t * g t + f t * deriv g t :=
    funext fun t ↦ deriv_mul (hf.1 t) (hg.1 t)
  rw [heq]
  exact (hf.2.mul hgc).add (hfc.mul hg.2)

private lemma isC1_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsC1 (f i)) : IsC1 (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isC1_const 0
  | @insert a s ha ih =>
    have hf_sub : ∀ i ∈ s, IsC1 (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_insert ha
    rw [hfun]
    exact isC1_add (hf a (Finset.mem_insert_self a s)) (ih hf_sub)

private lemma isC1_div {f g : ℝ → ℝ} (hf : IsC1 f) (hg : IsC1 g) (hg0 : ∀ t, g t ≠ 0) :
    IsC1 (fun t ↦ f t / g t) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf.1 t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg.1 t).continuousAt
  refine ⟨fun t ↦ (hf.1 t).div (hg.1 t) (hg0 t), ?_⟩
  have heq : deriv (fun t ↦ f t / g t) =
      fun t ↦ (deriv f t * g t - f t * deriv g t) / (g t) ^ 2 :=
    funext fun t ↦ deriv_div (hf.1 t) (hg.1 t) (hg0 t)
  rw [heq]
  exact ((hf.2.mul hgc).sub (hfc.mul hg.2)).div (hgc.pow 2) fun t ↦ pow_ne_zero 2 (hg0 t)

private lemma isC1_integral_singularJacobi_mul {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IsC1 (fun t ↦ ∫ y in Icc (-1 : ℝ) 1, g y * singularJacobiWeight k α t y) := by
  let g₁ : ℝ → ℝ := fun y ↦ g y * -(1 / (y ^ 2 - k ^ 2))
  have hg₁ : ContinuousOn g₁ (Icc (-1 : ℝ) 1) :=
    hg.mul ((continuousOn_const.div ((continuousOn_id.pow 2).sub continuousOn_const) fun y hy ↦ by
      obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α 0 hk hy
      intro h0
      have h0' : y ^ 2 - k ^ 2 = 0 := h0
      linarith).neg)
  have hdiff : ∀ t, HasDerivAt (fun s ↦ ∫ y in Icc (-1 : ℝ) 1, g y * singularJacobiWeight k α s y)
      (∫ y in Icc (-1 : ℝ) 1, g₁ y * singularJacobiWeight k α t y) t := fun t ↦ by
    have hraw := hasDerivAt_integral_singularJacobi_mul hk hα hg t
    simpa [g₁, mul_assoc] using hraw
  refine ⟨fun t ↦ (hdiff t).differentiableAt, ?_⟩
  have hderiv_eq : deriv (fun s ↦ ∫ y in Icc (-1 : ℝ) 1, g y * singularJacobiWeight k α s y) =
      fun t ↦ ∫ y in Icc (-1 : ℝ) 1, g₁ y * singularJacobiWeight k α t y :=
    funext fun t ↦ (hdiff t).deriv
  rw [hderiv_eq]
  exact continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_integral_singularJacobi_mul hk hα hg₁ t).continuousAt

private lemma gramSchmidt_isC1 {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (n : ℕ) :
    (∀ j, IsC1 (fun t ↦
      (Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n).coeff j)) ∧
      IsC1 (fun t ↦
        Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n) := by
  let Pgs : ℝ → ℕ → ℝ[X] := fun t ↦
    Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
  let hgs : ℝ → ℕ → ℝ := fun t ↦
    Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
  have hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (Pgs t) (hgs t) := fun t ↦ isMonicOrthogonalOn_singularJacobi hk hα t
  have hm_c1 : ∀ m, IsC1 (fun t ↦ ∫ y in Icc (-1 : ℝ) 1, y ^ m * singularJacobiWeight k α t y) :=
    fun m ↦ isC1_integral_singularJacobi_mul hk hα (continuousOn_id.pow m)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hcoeff_lt : ∀ j < n, ∀ d, IsC1 (fun t ↦ (Pgs t j).coeff d) :=
      fun j hj d ↦ (ih j hj).1 d
    have hnorm_lt : ∀ j < n, IsC1 (fun t ↦ hgs t j) := fun j hj ↦ (ih j hj).2
    have hnum_c1 : ∀ j < n, IsC1 (fun t ↦
        ∫ y in Icc (-1 : ℝ) 1, y ^ n * (Pgs t j).eval y * singularJacobiWeight k α t y) := by
      intro j hj
      have hfun :
          (fun t ↦ ∫ y in Icc (-1 : ℝ) 1, y ^ n * (Pgs t j).eval y * singularJacobiWeight k α t y) =
            fun t ↦ ∑ d ∈ Finset.range (j + 1),
              (Pgs t j).coeff d *
                ∫ y in Icc (-1 : ℝ) 1, y ^ (n + d) * singularJacobiWeight k α t y := by
        ext t
        have hdeg : (Pgs t j).natDegree < j + 1 := by
          rw [Polynomial.gramSchmidtMonicPoly_natDegree]
          exact Nat.lt_succ_self j
        have heq : (fun y ↦ y ^ n * (Pgs t j).eval y * singularJacobiWeight k α t y) =
            fun y ↦ ∑ d ∈ Finset.range (j + 1),
              (Pgs t j).coeff d * (y ^ (n + d) * singularJacobiWeight k α t y) := by
          ext y
          rw [(Pgs t j).eval_eq_sum_range' hdeg y, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [pow_add]
          ring
        rw [heq, MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl fun d _ ↦ ?_
          exact MeasureTheory.integral_const_mul _ _
        · intro d _
          exact (integrableOn_pow_mul_singularJacobi_regular hk hα t (n + d)).const_mul _
      rw [hfun]
      exact isC1_sum (Finset.range (j + 1)) _ fun d _ ↦
        isC1_mul (hcoeff_lt j hj d) (hm_c1 (n + d))
    have hP_c1 : ∀ d, IsC1 (fun t ↦ (Pgs t n).coeff d) := by
      intro d
      have hfun : (fun t ↦ (Pgs t n).coeff d) = fun t ↦
          (Polynomial.X ^ n : ℝ[X]).coeff d -
            ∑ j ∈ Finset.range n,
              ((∫ y in Icc (-1 : ℝ) 1, y ^ n * (Pgs t j).eval y * singularJacobiWeight k α t y) /
                hgs t j) * (Pgs t j).coeff d := by
        ext t
        have hgs_eq : (Pgs t n).coeff d =
            (Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1)
              (singularJacobiWeight k α t) n).coeff d := rfl
        rw [hgs_eq, Polynomial.gramSchmidtMonicPoly_eq, Polynomial.coeff_sub]
        simp_rw [← Polynomial.lcoeff_apply]
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        congr 1
      rw [hfun]
      refine isC1_sub (isC1_const _) (isC1_sum (Finset.range n) _ fun j hj ↦ ?_)
      have hjn : j < n := Finset.mem_range.mp hj
      exact isC1_mul (isC1_div (hnum_c1 j hjn) (hnorm_lt j hjn) fun t ↦
        (hO t).normSq_ne_zero j) (hcoeff_lt j hjn d)
    have hh_c1 : IsC1 (fun t ↦ hgs t n) := by
      have hfun : (fun t ↦ hgs t n) = fun t ↦
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (Pgs t n).coeff i * (Pgs t n).coeff j *
              ∫ y in Icc (-1 : ℝ) 1, y ^ (i + j) * singularJacobiWeight k α t y := by
        ext t
        have hdeg : (Pgs t n).natDegree < n + 1 := by
          rw [Polynomial.gramSchmidtMonicPoly_natDegree]
          exact Nat.lt_succ_self n
        have hh_lhs : hgs t n =
            Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n := rfl
        rw [hh_lhs, Polynomial.gramSchmidtNormSq_eq]
        change ∫ y in Icc (-1 : ℝ) 1, ((Pgs t n).eval y) ^ 2 * singularJacobiWeight k α t y = _
        have heq : (fun y ↦ ((Pgs t n).eval y) ^ 2 * singularJacobiWeight k α t y) =
            fun y ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              ((Pgs t n).coeff i * (Pgs t n).coeff j) *
                (y ^ (i + j) * singularJacobiWeight k α t y) := by
          ext y
          rw [(Pgs t n).eval_eq_sum_range' hdeg y, sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]
          ring
        rw [heq, MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MeasureTheory.integral_finsetSum]
          · refine Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
          · intro j _
            exact (integrableOn_pow_mul_singularJacobi_regular hk hα t (i + j)).const_mul _
        · intro i _
          exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
            (integrableOn_pow_mul_singularJacobi_regular hk hα t (i + j)).const_mul _
      rw [hfun]
      exact isC1_sum (Finset.range (n + 1)) _ fun i _ ↦
        isC1_sum (Finset.range (n + 1)) _ fun j _ ↦
          isC1_mul (isC1_mul (hP_c1 i) (hP_c1 j)) (hm_c1 (i + j))
    exact ⟨hP_c1, hh_c1⟩

/-- `C^1` parameter regularity of `auxRRatio k α n` on all of `ℝ` (everywhere differentiable with
continuous derivative). -/
theorem auxRRatio_differentiable_and_continuous_deriv {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    (n : ℕ) :
    (∀ t, DifferentiableAt ℝ (auxRRatio k α n) t) ∧
      Continuous (deriv (auxRRatio k α n)) := by
  have hgs := gramSchmidt_isC1 hk hα n
  let Pgs : ℝ → ℝ[X] := fun t ↦
    Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n
  let hgs : ℝ → ℝ := fun t ↦
    Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) n
  have hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t))
      (Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)) :=
    fun t ↦ isMonicOrthogonalOn_singularJacobi hk hα t
  have hI_c1 : ∀ m, IsC1 (fun t ↦ ∫ y in Icc (-1 : ℝ) 1,
      (y ^ m / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t y) := fun m ↦ by
    have hcont : ContinuousOn (fun y : ℝ ↦ y ^ m / (y ^ 2 - k ^ 2)) (Icc (-1 : ℝ) 1) :=
      (continuousOn_id.pow m).div ((continuousOn_id.pow 2).sub continuousOn_const) fun y hy ↦ by
        obtain ⟨hkz, _⟩ := singularJacobiWeight_eq_exp_sub k α 0 hk hy
        intro h0
        have h0' : y ^ 2 - k ^ 2 = 0 := h0
        linarith
    exact isC1_integral_singularJacobi_mul hk hα hcont
  have hnum_c1 : IsC1 (fun t ↦ ∫ y in Icc (-1 : ℝ) 1,
      (1 / (y ^ 2 - k ^ 2)) * ((Pgs t).eval y) ^ 2 * singularJacobiWeight k α t y) := by
    have hfun :
        (fun t ↦ ∫ y in Icc (-1 : ℝ) 1,
            (1 / (y ^ 2 - k ^ 2)) * ((Pgs t).eval y) ^ 2 * singularJacobiWeight k α t y) =
          fun t ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (Pgs t).coeff i * (Pgs t).coeff j *
              ∫ y in Icc (-1 : ℝ) 1, (y ^ (i + j) / (y ^ 2 - k ^ 2)) *
                singularJacobiWeight k α t y := by
      ext t
      have hdeg : (Pgs t).natDegree < n + 1 := by
        rw [Polynomial.gramSchmidtMonicPoly_natDegree]
        exact Nat.lt_succ_self n
      have heq : (fun y ↦ (1 / (y ^ 2 - k ^ 2)) * ((Pgs t).eval y) ^ 2 *
          singularJacobiWeight k α t y) =
          fun y ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            ((Pgs t).coeff i * (Pgs t).coeff j) *
              ((y ^ (i + j) / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t y) := by
        ext y
        have hre : (1 / (y ^ 2 - k ^ 2)) * ((Pgs t).eval y) ^ 2 * singularJacobiWeight k α t y =
            ((Pgs t).eval y * (Pgs t).eval y) *
              ((1 / (y ^ 2 - k ^ 2)) * singularJacobiWeight k α t y) := by ring
        rw [hre, (Pgs t).eval_eq_sum_range' hdeg y, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]
        ring
      rw [heq, MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
        · intro j _
          have h0 := integrableOn_pow_div_sub_sq_mul hk hα t (i + j) 1 1
          refine (MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_)
            measurableSet_Icc).const_mul _
          simp
      · intro i _
        refine MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
        have h0 := integrableOn_pow_div_sub_sq_mul hk hα t (i + j) 1 1
        refine (MeasureTheory.IntegrableOn.congr_fun h0 (fun y _ ↦ ?_)
          measurableSet_Icc).const_mul _
        simp
    rw [hfun]
    exact isC1_sum (Finset.range (n + 1)) _ fun i _ ↦
      isC1_sum (Finset.range (n + 1)) _ fun j _ ↦
        isC1_mul (isC1_mul ((gramSchmidt_isC1 hk hα n).1 i) ((gramSchmidt_isC1 hk hα n).1 j))
          (hI_c1 (i + j))
  have hratio_c1 : IsC1 (auxRRatio k α n) := by
    have hfun : auxRRatio k α n = fun t ↦
        (2 * ∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - k ^ 2)) * ((Pgs t).eval y) ^ 2 * singularJacobiWeight k α t y) / hgs t := by
      ext t
      rw [auxRRatio]
      ring
    rw [hfun]
    exact isC1_div (isC1_mul (isC1_const 2) hnum_c1) (gramSchmidt_isC1 hk hα n).2 fun t ↦
      (hO t).normSq_ne_zero n
  exact hratio_c1

/-- Parameter differentiability of `auxR`, `auxLittleR`, and `auxB` on `ℝ`. -/
theorem aux_differentiableAt {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (n : ℕ) (t₀ : ℝ) :
    DifferentiableAt ℝ (fun t ↦ auxR k α t (P t) (h t) n) t₀ ∧
      DifferentiableAt ℝ (fun t ↦ auxLittleR k α t (P t) (h t) n) t₀ ∧
      DifferentiableAt ℝ (fun t ↦ auxB k α t (P t) (h t) n) t₀ := by
  have hR_eq : (fun t ↦ auxR k α t (P t) (h t) n) = fun t ↦ t * auxRRatio k α n t := by
    ext t
    exact auxR_eq_mul_auxRRatio hk hα (hO t) n
  have hR_diff : DifferentiableAt ℝ (fun t ↦ auxR k α t (P t) (h t) n) t₀ := by
    rw [hR_eq]
    exact differentiableAt_id.mul ((auxRRatio_differentiable_and_continuous_deriv hk hα n).1 t₀)
  have hR_all : ∀ m t, DifferentiableAt ℝ (fun s ↦ auxR k α s (P s) (h s) m) t := by
    intro m t
    have heq : (fun s ↦ auxR k α s (P s) (h s) m) = fun s ↦ s * auxRRatio k α m s :=
      funext fun s ↦ auxR_eq_mul_auxRRatio hk hα (hO s) m
    rw [heq]
    exact differentiableAt_id.mul ((auxRRatio_differentiable_and_continuous_deriv hk hα m).1 t)
  have hbeta_diff : ∀ m t, DifferentiableAt ℝ (fun s ↦ Polynomial.monicRecBeta (h s) m) t := by
    intro m t
    cases m with
    | zero =>
      have heq : (fun s ↦ Polynomial.monicRecBeta (h s) 0) = fun _ ↦ 0 :=
        funext fun s ↦ Polynomial.monicRecBeta_zero (h s)
      rw [heq]
      exact differentiableAt_const 0
    | succ r =>
      exact (hasDerivAt_monicRecBeta_singularJacobi hk hα hO t (Nat.succ_pos r)).differentiableAt
  have hp_diff : ∀ m t, DifferentiableAt ℝ (fun s ↦ subCoeffTwo (P s) m) t := by
    intro m t
    rcases m with _ | _ | r
    · have heq : (fun s ↦ subCoeffTwo (P s) 0) = fun _ ↦ 0 :=
        funext fun s ↦ subCoeffTwo_zero (P s)
      rw [heq]
      exact differentiableAt_const 0
    · have heq : (fun s ↦ subCoeffTwo (P s) 1) = fun _ ↦ 0 :=
        funext fun s ↦ subCoeffTwo_one (P s)
      rw [heq]
      exact differentiableAt_const 0
    · exact (hasDerivAt_subCoeffTwo hk hα hO t r).differentiableAt
  have hB_all : ∀ m t, DifferentiableAt ℝ (fun s ↦ auxB k α s (P s) (h s) m) t := by
    intro m
    induction m with
    | zero =>
      intro t
      have heq : (fun s ↦ auxB k α s (P s) (h s) 0) = fun _ ↦ 0 :=
        funext fun s ↦ auxB_zero k α s (P s) (h s)
      rw [heq]
      exact differentiableAt_const 0
    | succ r ih =>
      intro t
      have hk1 : k ^ 2 - 1 ≠ 0 := by linarith [hk_sq_gt_one hk]
      have hfun : (fun s ↦ auxB k α s (P s) (h s) (r + 1)) = fun s ↦
          auxB k α s (P s) (h s) r +
            (Polynomial.monicRecBeta (h s) r *
                (auxR k α s (P s) (h s) (r - 1) + 2 * (r : ℝ) + 2 * α - 1) -
              Polynomial.monicRecBeta (h s) (r + 1) *
                (auxR k α s (P s) (h s) (r + 1) + 2 * (r : ℝ) + 2 * α + 3) + k ^ 2) /
              (k ^ 2 - 1) := by
        ext s
        have hc := s2_compat_aux hk hα s (hO s) r
        field_simp [hk1]
        linarith
      rw [hfun]
      refine (ih t).add (((((hbeta_diff r t).mul
        ((((hR_all (r - 1) t).add (differentiableAt_const _)).add (differentiableAt_const _)).sub
          (differentiableAt_const _))).sub
        ((hbeta_diff (r + 1) t).mul
          ((((hR_all (r + 1) t).add (differentiableAt_const _)).add (differentiableAt_const _)).add
            (differentiableAt_const _)))).add (differentiableAt_const _)).div_const _)
  have hr_all : ∀ m t, DifferentiableAt ℝ (fun s ↦ auxLittleR k α s (P s) (h s) m) t := by
    intro m t
    have hfun : (fun s ↦ auxLittleR k α s (P s) (h s) m) = fun s ↦
        -Polynomial.monicRecBeta (h s) m * (2 * (m : ℝ) + 2 * α + 1) + 2 * subCoeffTwo (P s) m -
          (k ^ 2 - 1) * auxB k α s (P s) (h s) m + (m : ℝ) * k ^ 2 := by
      ext s
      linarith [zhu_2_23 hk hα s (hO s) m]
    rw [hfun]
    exact (((((hbeta_diff m t).neg.mul_const _).add ((hp_diff m t).const_mul 2)).sub
      ((hB_all m t).const_mul _)).add (differentiableAt_const _))
  exact ⟨hR_diff, hr_all n t₀, hB_all n t₀⟩

/-! ### Sound differential consequences (`main.tex:339, 345, 359`) -/

/-- Sound differential identity (`main.tex:339`) obtained by differentiating `\eqref{zhu2.23}` and
substituting `\eqref{3.2}` and `\eqref{3.5}`. -/
theorem tderiv_zhu_2_23_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    (t₀ : ℝ) (n : ℕ) :
    2 * t₀ * deriv (fun t ↦ auxLittleR k α t (P t) (h t) n) t₀ +
        2 * (k ^ 2 - 1) * t₀ * deriv (fun t ↦ auxB k α t (P t) (h t) n) t₀ =
      2 * auxLittleR k α t₀ (P t₀) (h t₀) n +
        (2 * (n : ℝ) + 2 * α - 1) * Polynomial.monicRecBeta (h t₀) n *
          auxR k α t₀ (P t₀) (h t₀) n -
        (2 * (n : ℝ) + 2 * α + 1) * Polynomial.monicRecBeta (h t₀) n *
          auxR k α t₀ (P t₀) (h t₀) (n - 1) := by
  have hr_diff : DifferentiableAt ℝ (fun t ↦ auxLittleR k α t (P t) (h t) n) t₀ :=
    (aux_differentiableAt hk hα hO n t₀).2.1
  have hB_diff : DifferentiableAt ℝ (fun t ↦ auxB k α t (P t) (h t) n) t₀ :=
    (aux_differentiableAt hk hα hO n t₀).2.2
  have hbeta_diff : DifferentiableAt ℝ (fun t ↦ Polynomial.monicRecBeta (h t) n) t₀ := by
    cases n with
    | zero =>
      have heq : (fun t ↦ Polynomial.monicRecBeta (h t) 0) = fun _ ↦ 0 :=
        funext fun t ↦ Polynomial.monicRecBeta_zero (h t)
      rw [heq]
      exact differentiableAt_const 0
    | succ m =>
      exact (hasDerivAt_monicRecBeta_singularJacobi hk hα hO t₀ (Nat.succ_pos m)).differentiableAt
  have hp_diff : DifferentiableAt ℝ (fun t ↦ subCoeffTwo (P t) n) t₀ := by
    rcases n with _ | _ | m
    · have heq : (fun t ↦ subCoeffTwo (P t) 0) = fun _ ↦ 0 :=
        funext fun t ↦ subCoeffTwo_zero (P t)
      rw [heq]
      exact differentiableAt_const 0
    · have heq : (fun t ↦ subCoeffTwo (P t) 1) = fun _ ↦ 0 :=
        funext fun t ↦ subCoeffTwo_one (P t)
      rw [heq]
      exact differentiableAt_const 0
    · exact (hasDerivAt_subCoeffTwo hk hα hO t₀ m).differentiableAt
  have hLHS_fun :
      (fun t ↦ auxLittleR k α t (P t) (h t) n + (k ^ 2 - 1) * auxB k α t (P t) (h t) n -
          (n : ℝ) * k ^ 2) =
        fun t ↦ -Polynomial.monicRecBeta (h t) n * (2 * (n : ℝ) + 2 * α + 1) +
          2 * subCoeffTwo (P t) n :=
    funext fun t ↦ zhu_2_23 hk hα t (hO t) n
  have hderiv := congrArg (fun f : ℝ → ℝ ↦ deriv f t₀) hLHS_fun
  have hdL : deriv (fun t ↦ auxLittleR k α t (P t) (h t) n +
      (k ^ 2 - 1) * auxB k α t (P t) (h t) n - (n : ℝ) * k ^ 2) t₀ =
      deriv (fun t ↦ auxLittleR k α t (P t) (h t) n) t₀ +
        (k ^ 2 - 1) * deriv (fun t ↦ auxB k α t (P t) (h t) n) t₀ := by
    have h1 := (hr_diff.hasDerivAt.add (hB_diff.hasDerivAt.const_mul (k ^ 2 - 1))).sub
      (hasDerivAt_const t₀ ((n : ℝ) * k ^ 2))
    have hfun : ((fun t ↦ auxLittleR k α t (P t) (h t) n) +
        (fun y ↦ (k ^ 2 - 1) * auxB k α y (P y) (h y) n) - (fun _ ↦ (n : ℝ) * k ^ 2)) =
        fun t ↦ auxLittleR k α t (P t) (h t) n + (k ^ 2 - 1) * auxB k α t (P t) (h t) n -
          (n : ℝ) * k ^ 2 := by
      ext t
      simp
    rw [hfun] at h1
    simpa only [sub_zero] using h1.deriv
  have hdR : deriv (fun t ↦ -Polynomial.monicRecBeta (h t) n * (2 * (n : ℝ) + 2 * α + 1) +
      2 * subCoeffTwo (P t) n) t₀ =
      -(2 * (n : ℝ) + 2 * α + 1) * deriv (fun t ↦ Polynomial.monicRecBeta (h t) n) t₀ +
        2 * deriv (fun t ↦ subCoeffTwo (P t) n) t₀ := by
    have h1 := (hbeta_diff.hasDerivAt.neg.mul_const (2 * (n : ℝ) + 2 * α + 1)).add
      (hp_diff.hasDerivAt.const_mul 2)
    have hfun : ((fun y ↦ (-fun t ↦ Polynomial.monicRecBeta (h t) n) y *
        (2 * (n : ℝ) + 2 * α + 1)) + fun y ↦ 2 * subCoeffTwo (P y) n) =
        fun t ↦ -Polynomial.monicRecBeta (h t) n * (2 * (n : ℝ) + 2 * α + 1) +
          2 * subCoeffTwo (P t) n := by
      ext t
      simp
    rw [hfun] at h1
    rw [h1.deriv]
    ring
  rw [hdL, hdR] at hderiv
  have h32 := tderiv_monicRecBeta_eq hk hα hO t₀ n
  have h35 := tderiv_subCoeffTwo_eq hk hα hO t₀ n
  linear_combination 2 * t₀ * hderiv - (2 * (n : ℝ) + 2 * α + 1) * h32 + 2 * h35

/-- Eliminating `β_n R_{n-1}` in `tderiv_zhu_2_23_eq` via `\eqref{s3-2}` (`main.tex:345`), valid
whenever `R_n(t₀) ≠ 0` (in particular for all `t₀ > 0`). -/
theorem tderiv_zhu_2_23_elim_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) :
    2 * t₀ * deriv (fun t ↦ auxLittleR k α t (P t) (h t) n) t₀ +
        2 * (k ^ 2 - 1) * t₀ * deriv (fun t ↦ auxB k α t (P t) (h t) n) t₀ =
      2 * auxLittleR k α t₀ (P t₀) (h t₀) n +
        (2 * (n : ℝ) + 2 * α - 1) * Polynomial.monicRecBeta (h t₀) n *
          auxR k α t₀ (P t₀) (h t₀) n -
        (2 * (n : ℝ) + 2 * α + 1) *
          ((auxLittleR k α t₀ (P t₀) (h t₀) n) ^ 2 - 2 * t₀ * auxLittleR k α t₀ (P t₀) (h t₀) n) /
          (k ^ 2 * auxR k α t₀ (P t₀) (h t₀) n) := by
  have hRn_ne : auxR k α t₀ (P t₀) (h t₀) n ≠ 0 := by
    have hR_eq := auxR_eq_mul_auxRRatio hk hα (hO t₀) n
    have hq := (auxRRatio_bounds hk hα n t₀).2
    have hk0 : 0 < k ^ 2 := by linarith [hk_sq_gt_one hk]
    have hq_neg : auxRRatio k α n t₀ < 0 := lt_of_le_of_lt hq (neg_lt_zero.mpr (by positivity))
    rw [hR_eq]
    exact mul_ne_zero ht₀ hq_neg.ne
  have hk2 : k ^ 2 ≠ 0 := by linarith [hk_sq_gt_one hk]
  have hs32 := s2prime_r_sq hk hα t₀ (hO t₀) n
  have hmain := tderiv_zhu_2_23_eq hk hα hO t₀ n
  have helim :
      Polynomial.monicRecBeta (h t₀) n * auxR k α t₀ (P t₀) (h t₀) (n - 1) =
        ((auxLittleR k α t₀ (P t₀) (h t₀) n) ^ 2 - 2 * t₀ * auxLittleR k α t₀ (P t₀) (h t₀) n) /
          (k ^ 2 * auxR k α t₀ (P t₀) (h t₀) n) := by
    refine eq_div_of_mul_eq (mul_ne_zero hk2 hRn_ne) ?_
    rw [hs32]
    ring
  rw [hmain, mul_assoc (2 * (n : ℝ) + 2 * α + 1), helim]
  ring

/-- Sound identity (`main.tex:359`) obtained by combining `\eqref{3.2}` and `\eqref{s3-2}` for
`t₀ ≠ 0`. -/
theorem tderiv_monicRecBeta_elim_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t))
    {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (n : ℕ) :
    2 * t₀ * deriv (fun t ↦ Polynomial.monicRecBeta (h t) n) t₀ =
      ((auxLittleR k α t₀ (P t₀) (h t₀) n) ^ 2 - 2 * t₀ * auxLittleR k α t₀ (P t₀) (h t₀) n) /
          (k ^ 2 * auxR k α t₀ (P t₀) (h t₀) n) -
        Polynomial.monicRecBeta (h t₀) n * auxR k α t₀ (P t₀) (h t₀) n := by
  have hRn_ne : auxR k α t₀ (P t₀) (h t₀) n ≠ 0 := by
    have hR_eq := auxR_eq_mul_auxRRatio hk hα (hO t₀) n
    have hq := (auxRRatio_bounds hk hα n t₀).2
    have hk0 : 0 < k ^ 2 := by linarith [hk_sq_gt_one hk]
    have hq_neg : auxRRatio k α n t₀ < 0 := lt_of_le_of_lt hq (neg_lt_zero.mpr (by positivity))
    rw [hR_eq]
    exact mul_ne_zero ht₀ hq_neg.ne
  have hk2 : k ^ 2 ≠ 0 := by linarith [hk_sq_gt_one hk]
  have hs32 := s2prime_r_sq hk hα t₀ (hO t₀) n
  have h32 := tderiv_monicRecBeta_eq hk hα hO t₀ n
  have helim :
      Polynomial.monicRecBeta (h t₀) n * auxR k α t₀ (P t₀) (h t₀) (n - 1) =
        ((auxLittleR k α t₀ (P t₀) (h t₀) n) ^ 2 - 2 * t₀ * auxLittleR k α t₀ (P t₀) (h t₀) n) /
          (k ^ 2 * auxR k α t₀ (P t₀) (h t₀) n) := by
    refine eq_div_of_mul_eq (mul_ne_zero hk2 hRn_ne) ?_
    rw [hs32]
    ring
  rw [h32, helim]

end Papers.arxiv_2103_07816

end
