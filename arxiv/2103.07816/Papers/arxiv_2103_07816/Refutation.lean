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

public import Papers.arxiv_2103_07816.RegularAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Ladder Operator Corollaries, Formal Disproofs, and Non-Vacuity (`arXiv:2103.07816v1`)

This module completes the Case-2 formalization and formal refutation of `arXiv:2103.07816v1`
inside `namespace Papers.«arxiv-2103.07816»`:

1. **Regular-domain lowering and raising operators (`main.tex:153-154`)**:
   * `lowering_operator_eq`, `raising_operator_eq`.
2. **Universal regular-domain refutations (`1 < |k|, 0 < α, 0 < t`)**:
   * `eq_3_4_discrepancy`, `eq_3_4_strict_lt`, `eq_3_4_false`: compiled Eq. `(3.4)`
     (`\eqref{yanjin-4}`, `main.tex:241`).
   * `eq_yanjin_3_false_of_lt`, `eq_yanjin_3_false`: `\eqref{yanjin-3}` (`main.tex:235`).
   * `eq_s3_3_false`, `eq_s3_prime_3_false`, `eq_s3_prime_6_false`, `eq_s3_7_false`,
     `eq_s3_5_false_of_lt`, `eq_s3_5_false`: `\eqref{s3-3}`, `\eqref{s3'-3}`, `\eqref{s3'-6}`,
     `\eqref{s3-7}`/`\eqref{s3'-7}`, `\eqref{s3-5}` (`main.tex:265, 267, 269, 275, 278, 279`).
3. **Small-`t` concrete refutations at `(k = 2, α = 1, n = 1, 0 < t ≤ 1/100)`**:
   * `eq_s3_4_false`, `eq_s3_prime_4_false`, `eq_s3_6_false`, `eq_s3_prime_5_false`,
     `eq_zhu2_32_false`, `eq_2_33_false` (`main.tex:266, 268, 276, 277, 282-293`).
4. **Formal disproof of Theorem 2.1 (`main.tex:171-185`) and standing-hypothesis non-vacuity**:
   * `theorem_2_1_false_of_sq_gt`, `theorem_2_1_false_regular_domain`, `theorem_2_1_false_forall`.
   * `singularJacobi_regular_joint_nonvacuity`.

Strictly dependent downstream equations `\eqref{p-1.1}` (`main.tex:350-354`),
`main.tex:365-367`, `\eqref{p-1.2}` (`main.tex:370-374`), and `main.tex:379-383` are omitted per
Case-2 rules and disclosed in `README.md` (`## Refuted Key Results`) and
`README.md#formalization-notes`.

## Source correspondence

`main.tex` (`arXiv:2103.07816v1`):
* Lowering and raising equations (`main.tex:153-154`).
* Theorem 2.1 (`main.tex:171-185`).
* False Section 3 identities (`main.tex:235, 241, 265-269, 275-279, 282-293`).
-/

public section

open Filter MeasureTheory Set
open scoped Polynomial Topology

namespace Papers.arxiv_2103_07816

private lemma hk_sq_gt_one_ref {k : ℝ} (hk : 1 < |k|) : (1 : ℝ) < k ^ 2 := by
  have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
  simpa [sq_abs] using habs

/-! ### Regular-domain lowering and raising operator corollaries (`main.tex:153-154`) -/

/-- Lowering ladder operator identity (`main.tex:153`) on the regular domain `1 < |k|, 0 < α`:
`P_n'(z) = -B_n(z) P_n(z) + β_n A_n(z) P_{n-1}(z)` for `z ∉ {-1, 1, -k, k}`. -/
theorem lowering_operator_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) {z : ℝ} (hz : z ∈ Set.univ \ {-1, 1, -k, k}) :
    (Polynomial.derivative (P n)).eval z =
      -Polynomial.chenIsmailB (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
          (singularJacobiKernel k α t) P h n z * (P n).eval z +
        Polynomial.monicRecBeta h n *
          Polynomial.chenIsmailA (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
            (singularJacobiKernel k α t) P h n z * (P (n - 1)).eval z := by
  have hO_oo := (isMonicOrthogonalOn_Icc_iff_Ioo (singularJacobiWeight k α t) P h).mp hO
  have hlow := (hasLadderIBP_singularJacobi hk hα t).lowering_eq hO_oo n hz
  linarith only [hlow]

/-- Raising ladder operator identity (`main.tex:154`) on the regular domain `1 < |k|, 0 < α`:
`P_{n-1}'(z) = (B_n(z) + v'(z)) P_{n-1}(z) - A_{n-1}(z) P_n(z)` for `1 ≤ n` and
`z ∉ {-1, 1, -k, k}`. -/
theorem raising_operator_eq {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (t : ℝ)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ∈ Set.univ \ {-1, 1, -k, k}) :
    (Polynomial.derivative (P (n - 1))).eval z =
      (Polynomial.chenIsmailB (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
          (singularJacobiKernel k α t) P h n z +
        singularJacobiPotDeriv k α t z) * (P (n - 1)).eval z -
        Polynomial.chenIsmailA (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
          (singularJacobiKernel k α t) P h (n - 1) z * (P n).eval z := by
  have hO_oo := (isMonicOrthogonalOn_Icc_iff_Ioo (singularJacobiWeight k α t) P h).mp hO
  have hraise := (hasLadderIBP_singularJacobi hk hα t).raising_eq_pred hO_oo hn hz
  linarith only [hraise]

/-! ### Universal regular-domain refutations (`1 < |k|, 0 < α, 0 < t`) -/

/-- Exact discrepancy bound refuting compiled Eq. `(3.4)` (`\eqref{yanjin-4}`, `main.tex:241`):
`a_n - (R_n + 2n + 2α + 1) > 2t / k^2` strictly for all `1 < |k|, 0 < α, 0 < t, n`. -/
theorem eq_3_4_discrepancy {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    2 * t / k ^ 2 <
      auxA k α t P h n - (auxR k α t P h n + 2 * (n : ℝ) + 2 * α + 1) := by
  have ha := auxA_gt hk hα ht hO n
  have hr := (auxR_bounds hk hα ht.le hO n).2
  linarith only [ha, hr]

/-- Strict inequality refuting `\eqref{yanjin-4}` (`main.tex:241`) for all `1 < |k|, 0 < α, 0 < t`.
-/
theorem eq_3_4_strict_lt {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxR k α t P h n + 2 * (n : ℝ) + 2 * α + 1 < auxA k α t P h n := by
  have ha := auxA_gt hk hα ht hO n
  have hr := auxR_neg hk hα ht hO n
  linarith only [ha, hr]

/-- Formal disproof of compiled Eq. `(3.4)` (`\eqref{yanjin-4}`, `main.tex:241`) across the entire
regular domain `1 < |k|, 0 < α, 0 < t`. -/
theorem eq_3_4_false {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h)
    (n : ℕ) :
    auxA k α t P h n ≠ auxR k α t P h n + 2 * (n : ℝ) + 2 * α + 1 :=
  (eq_3_4_strict_lt hk hα ht hO n).ne'

/-- Formal disproof of `\eqref{yanjin-3}` (`main.tex:235`) at `n = 0` whenever
`2 * t < (2 * α + 3) * (k^2 - 1)`: LHS `b_1 - b_0 > 1 > 0 > -β_1 (R_1 + 2α + 3)` RHS. -/
theorem eq_yanjin_3_false_of_lt {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    (hlt : 2 * t < (2 * α + 3) * (k ^ 2 - 1))
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    auxB k α t P h (0 + 1) - auxB k α t P h 0 ≠
      Polynomial.monicRecBeta h 0 *
          (auxR k α t P h (0 - 1) + 2 * ((0 : ℕ) : ℝ) + 2 * α - 1) -
        Polynomial.monicRecBeta h (0 + 1) *
          (auxR k α t P h (0 + 1) + 2 * ((0 : ℕ) : ℝ) + 2 * α + 3) := by
  have hb1 : 1 < auxB k α t P h 1 := auxB_one_gt_one hk hα ht hO
  have hbeta1 : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hR1 : -(2 * t / (k ^ 2 - 1)) ≤ auxR k α t P h 1 :=
    (auxR_bounds hk hα ht.le hO 1).1
  have hk_den : 0 < k ^ 2 - 1 := sub_pos.mpr (hk_sq_gt_one_ref hk)
  have hfrac : 2 * t / (k ^ 2 - 1) < 2 * α + 3 := (div_lt_iff₀ hk_den).mpr hlt
  have hR_pos : 0 < auxR k α t P h 1 + 2 * α + 3 := by linarith only [hR1, hfrac]
  have hrhs_neg : -(Polynomial.monicRecBeta h 1 * (auxR k α t P h 1 + 2 * α + 3)) < 0 := by
    nlinarith only [hbeta1, hR_pos]
  rw [Nat.zero_add, auxB_zero, sub_zero, Polynomial.monicRecBeta_zero, zero_mul, zero_sub]
  simp only [Nat.cast_zero, mul_zero]
  linarith only [hb1, hrhs_neg]

/-- Formal disproof of the universal `\eqref{yanjin-3}` claim (`main.tex:235`) for every
`1 < |k|, 0 < α`. -/
theorem eq_yanjin_3_false {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t)) :
    ¬ ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      auxB k α t (P t) (h t) (n + 1) - auxB k α t (P t) (h t) n =
        Polynomial.monicRecBeta (h t) n *
            (auxR k α t (P t) (h t) (n - 1) + 2 * (n : ℝ) + 2 * α - 1) -
          Polynomial.monicRecBeta (h t) (n + 1) *
            (auxR k α t (P t) (h t) (n + 1) + 2 * (n : ℝ) + 2 * α + 3) := by
  intro hall
  have hk_den : 0 < k ^ 2 - 1 := sub_pos.mpr (hk_sq_gt_one_ref hk)
  set t : ℝ := (2 * α + 3) * (k ^ 2 - 1) / 4
  have ht : 0 < t := by positivity
  have hlt : 2 * t < (2 * α + 3) * (k ^ 2 - 1) := by
    dsimp only [t]
    nlinarith only [hα, hk_den]
  exact eq_yanjin_3_false_of_lt hk hα ht hlt (hO t) (hall t ht 0)

/-- Formal disproof of `\eqref{s3-3}` (`main.tex:265`) at `n = 1` for all `1 < |k|, 0 < α, 0 < t`:
using `a_0 = b_1 + 2α`, the LHS simplifies to `b_1 (b_1 - 1) > 0`. -/
theorem eq_s3_3_false {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    (auxB k α t P h 1) ^ 2 - 2 * (1 : ℝ) * (auxB k α t P h 1 + α) +
        ∑ j ∈ Finset.range 1, auxA k α t P h j ≠ 0 := by
  have hs1 := s1_b_add hk hα t hO 0
  rw [auxB_zero, add_zero] at hs1
  have hb1 : 1 < auxB k α t P h 1 := auxB_one_gt_one hk hα ht hO
  have hsum : ∑ j ∈ Finset.range 1, auxA k α t P h j = auxA k α t P h 0 := by simp
  rw [hsum]
  have hfac : (auxB k α t P h 1) ^ 2 - 2 * (1 : ℝ) * (auxB k α t P h 1 + α) +
      auxA k α t P h 0 = auxB k α t P h 1 * (auxB k α t P h 1 - 1) := by
    linear_combination -hs1
  rw [hfac]
  have hpos : 0 < auxB k α t P h 1 * (auxB k α t P h 1 - 1) := by nlinarith only [hb1]
  exact hpos.ne'

/-- Formal disproof of `\eqref{s3'-3}` (`main.tex:275`) at `n = 1` for all
`1 < |k|, 0 < α, 0 < t`: `LHS - RHS = (b_1 - 1)(b_1 + 2α) > 0`. -/
theorem eq_s3_prime_3_false {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    (auxB k α t P h 1) ^ 2 + 2 * α * auxB k α t P h 1 ≠
      ∑ j ∈ Finset.range 1, auxA k α t P h j := by
  have hs1 := s1_b_add hk hα t hO 0
  rw [auxB_zero, add_zero] at hs1
  have hb1 : 1 < auxB k α t P h 1 := auxB_one_gt_one hk hα ht hO
  have hsum : ∑ j ∈ Finset.range 1, auxA k α t P h j = auxA k α t P h 0 := by simp
  rw [hsum]
  have hdiff : (auxB k α t P h 1) ^ 2 + 2 * α * auxB k α t P h 1 - auxA k α t P h 0 =
      (auxB k α t P h 1 - 1) * (auxB k α t P h 1 + 2 * α) := by
    linear_combination hs1
  have hpos : 0 < (auxB k α t P h 1 - 1) * (auxB k α t P h 1 + 2 * α) := by
    nlinarith only [hb1, hα]
  intro heq
  linarith only [heq, hdiff, hpos]

/-- Formal disproof of `\eqref{s3'-6}` (`main.tex:278`) at `n = 1` for all
`1 < |k|, 0 < α, 0 < t`: `LHS > 0 > RHS`. -/
theorem eq_s3_prime_6_false {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    2 * (auxB k α t P h 1 + α) * (auxB k α t P h 1 - 1) ≠
      Polynomial.monicRecBeta h 1 *
        (auxA k α t P h 0 * auxR k α t P h 1 + auxA k α t P h 1 * auxR k α t P h 0) := by
  have hb1 : 1 < auxB k α t P h 1 := auxB_one_gt_one hk hα ht hO
  have ha0 : 0 < auxA k α t P h 0 := auxA_pos hk hα ht hO 0
  have ha1 : 0 < auxA k α t P h 1 := auxA_pos hk hα ht hO 1
  have hR0 : auxR k α t P h 0 < 0 := auxR_neg hk hα ht hO 0
  have hR1 : auxR k α t P h 1 < 0 := auxR_neg hk hα ht hO 1
  have hbeta1 : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hlhs : 0 < 2 * (auxB k α t P h 1 + α) * (auxB k α t P h 1 - 1) := by
    nlinarith only [hb1, hα]
  have hrhs : Polynomial.monicRecBeta h 1 *
      (auxA k α t P h 0 * auxR k α t P h 1 + auxA k α t P h 1 * auxR k α t P h 0) < 0 :=
    mul_neg_of_pos_of_neg hbeta1
      (add_neg (mul_neg_of_pos_of_neg ha0 hR1) (mul_neg_of_pos_of_neg ha1 hR0))
  linarith only [hlhs, hrhs]

/-- Formal disproof of `\eqref{s3-7}` and `\eqref{s3'-7}` (`main.tex:269, 279`) at `n = 1` for all
`1 < |k|, 0 < α, 0 < t`: substituting `\eqref{s3-2}` yields `LHS - RHS < 0`. -/
theorem eq_s3_7_false {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    (auxLittleR k α t P h 1) ^ 2 - 2 * t * auxLittleR k α t P h 1 +
        2 * k ^ 2 * (auxB k α t P h 1 - 1) * (auxLittleR k α t P h 1 - t) ≠
      2 * k ^ 2 * Polynomial.monicRecBeta h 1 * auxR k α t P h 1 * auxR k α t P h 0 := by
  have hs32 := s2prime_r_sq hk hα t hO 1
  rw [Nat.sub_self] at hs32
  have hb1 : 1 < auxB k α t P h 1 := auxB_one_gt_one hk hα ht hO
  have hr1 : auxLittleR k α t P h 1 < 0 := auxLittleR_one_neg hk hα ht hO
  have hR0 : auxR k α t P h 0 < 0 := auxR_neg hk hα ht hO 0
  have hR1 : auxR k α t P h 1 < 0 := auxR_neg hk hα ht hO 1
  have hbeta1 : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hk_pos : 0 < k ^ 2 := by linarith only [hk_sq_gt_one_ref hk]
  have hterm1 : 2 * k ^ 2 * (auxB k α t P h 1 - 1) * (auxLittleR k α t P h 1 - t) < 0 :=
    mul_neg_of_pos_of_neg
      (mul_pos (mul_pos zero_lt_two hk_pos) (sub_pos.mpr hb1))
      (sub_neg.mpr (lt_trans hr1 ht))
  have hterm2 : 0 < k ^ 2 * Polynomial.monicRecBeta h 1 * auxR k α t P h 1 * auxR k α t P h 0 := by
    have hRR : 0 < auxR k α t P h 1 * auxR k α t P h 0 := mul_pos_of_neg_of_neg hR1 hR0
    have hprod : 0 < k ^ 2 * Polynomial.monicRecBeta h 1 *
        (auxR k α t P h 1 * auxR k α t P h 0) :=
      mul_pos (mul_pos hk_pos hbeta1) hRR
    linarith only [hprod]
  intro heq
  linarith only [hs32, hterm1, hterm2, heq]

/-- Formal disproof of `\eqref{s3-5}` (`main.tex:267`) at `n = 1` whenever
`2 * k^2 * t < (k^2 - 1)^4`: `LHS < 0 < RHS`. -/
theorem eq_s3_5_false_of_lt {k α t : ℝ} (hk : 1 < |k|) (hα : 0 < α) (ht : 0 < t)
    (hlt : 2 * k ^ 2 * t < (k ^ 2 - 1) ^ 4)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h) :
    k ^ 2 * (auxB k α t P h 1 - 1) ^ 2 - 2 * t * (auxB k α t P h 1 - 1) +
        2 * auxLittleR k α t P h 1 * (auxB k α t P h 1 - 1) +
        k ^ 2 * ∑ j ∈ Finset.range 1, auxR k α t P h j ≠
      Polynomial.monicRecBeta h 1 * auxR k α t P h 1 * auxR k α t P h 0 := by
  have hk_gt : (1 : ℝ) < k ^ 2 := hk_sq_gt_one_ref hk
  have hk_pos : 0 < k ^ 2 := by linarith only [hk_gt]
  have hk_ne : k ≠ 0 := by
    intro h0
    subst h0
    linarith only [hk_gt]
  have hk_den : 0 < k ^ 2 - 1 := sub_pos.mpr hk_gt
  have hb1_gt : 1 < auxB k α t P h 1 := auxB_one_gt_one hk hα ht hO
  have hb1_sub := (auxB_one_sub_one_bounds hk hα ht.le hO).2
  have hbeta_le : Polynomial.monicRecBeta h 1 ≤ 1 := monicRecBeta_one_le_one hk hα hO
  have hbeta_pos : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hR0_ub : auxR k α t P h 0 ≤ -(2 * t / k ^ 2) := (auxR_bounds hk hα ht.le hO 0).2
  have hk2_R0 : k ^ 2 * auxR k α t P h 0 ≤ -(2 * t) := by
    have hmul := mul_le_mul_of_nonneg_left hR0_ub hk_pos.le
    have heq : k ^ 2 * -(2 * t / k ^ 2) = -(2 * t) := by
      field_simp [hk_ne]
    linarith only [hmul, heq]
  have hb1_le : auxB k α t P h 1 - 1 ≤ 2 * t / (k ^ 2 - 1) ^ 2 := by
    have h1 : 2 * t / (k ^ 2 - 1) ^ 2 * Polynomial.monicRecBeta h 1 ≤
        2 * t / (k ^ 2 - 1) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hbeta_le (by positivity)
    linarith only [hb1_sub, h1]
  have hsq_lt : k ^ 2 * (auxB k α t P h 1 - 1) ^ 2 < 2 * t := by
    have h1 : (auxB k α t P h 1 - 1) ^ 2 ≤ (2 * t / (k ^ 2 - 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hb1_gt]) hb1_le 2
    have h2 : k ^ 2 * (auxB k α t P h 1 - 1) ^ 2 ≤ k ^ 2 * (2 * t / (k ^ 2 - 1) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hk_pos.le
    have heq : k ^ 2 * (2 * t / (k ^ 2 - 1) ^ 2) ^ 2 =
        2 * t * (2 * k ^ 2 * t / (k ^ 2 - 1) ^ 4) := by
      field_simp [hk_den.ne']
    have hfrac_lt : 2 * k ^ 2 * t / (k ^ 2 - 1) ^ 4 < 1 :=
      (div_lt_one (pow_pos hk_den 4)).mpr hlt
    have h3 : 2 * t * (2 * k ^ 2 * t / (k ^ 2 - 1) ^ 4) < 2 * t := by nlinarith only [ht, hfrac_lt]
    linarith only [h2, heq, h3]
  have hr1 : auxLittleR k α t P h 1 < 0 := auxLittleR_one_neg hk hα ht hO
  have hneg1 : -2 * t * (auxB k α t P h 1 - 1) < 0 := by nlinarith only [ht, hb1_gt]
  have hneg2 : 2 * auxLittleR k α t P h 1 * (auxB k α t P h 1 - 1) < 0 := by
    nlinarith only [hr1, hb1_gt]
  have hsum : ∑ j ∈ Finset.range 1, auxR k α t P h j = auxR k α t P h 0 := by simp
  rw [hsum]
  have hlhs_neg :
      k ^ 2 * (auxB k α t P h 1 - 1) ^ 2 - 2 * t * (auxB k α t P h 1 - 1) +
        2 * auxLittleR k α t P h 1 * (auxB k α t P h 1 - 1) +
        k ^ 2 * auxR k α t P h 0 < 0 := by
    linarith only [hsq_lt, hk2_R0, hneg1, hneg2]
  have hR0 : auxR k α t P h 0 < 0 := auxR_neg hk hα ht hO 0
  have hR1 : auxR k α t P h 1 < 0 := auxR_neg hk hα ht hO 1
  have hrhs_pos : 0 < Polynomial.monicRecBeta h 1 * auxR k α t P h 1 * auxR k α t P h 0 := by
    have hRR : 0 < auxR k α t P h 1 * auxR k α t P h 0 := mul_pos_of_neg_of_neg hR1 hR0
    nlinarith only [hbeta_pos, hRR]
  linarith only [hlhs_neg, hrhs_pos]

/-- Formal disproof of the universal `\eqref{s3-5}` claim (`main.tex:267`) for every
`1 < |k|, 0 < α`. -/
theorem eq_s3_5_false {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t)) :
    ¬ ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      k ^ 2 * (auxB k α t (P t) (h t) n - (n : ℝ)) ^ 2 -
          2 * t * (auxB k α t (P t) (h t) n - (n : ℝ)) +
          2 * auxLittleR k α t (P t) (h t) n * (auxB k α t (P t) (h t) n - (n : ℝ)) +
          k ^ 2 * ∑ j ∈ Finset.range n, auxR k α t (P t) (h t) j =
        Polynomial.monicRecBeta (h t) n * auxR k α t (P t) (h t) n *
          auxR k α t (P t) (h t) (n - 1) := by
  intro hall
  have hk_gt : (1 : ℝ) < k ^ 2 := hk_sq_gt_one_ref hk
  have hk_ne : k ≠ 0 := by
    intro h0
    subst h0
    linarith only [hk_gt]
  have hk_den : 0 < k ^ 2 - 1 := sub_pos.mpr hk_gt
  set t : ℝ := (k ^ 2 - 1) ^ 4 / (4 * k ^ 2)
  have ht : 0 < t := by positivity
  have hlt : 2 * k ^ 2 * t < (k ^ 2 - 1) ^ 4 := by
    have heq : 2 * k ^ 2 * t = (k ^ 2 - 1) ^ 4 / 2 := by
      dsimp only [t]
      field_simp [hk_ne]
      norm_num
    have h4 : 0 < (k ^ 2 - 1) ^ 4 := pow_pos hk_den 4
    linarith only [heq, h4]
  have hinst := hall t ht 1
  simp only [Nat.cast_one, Nat.sub_self] at hinst
  exact eq_s3_5_false_of_lt hk hα ht hlt (hO t) hinst

/-! ### Small-`t` concrete refutations at `(k = 2, α = 1, n = 1, 0 < t ≤ 1/100)` -/

/-- Formal disproof of `\eqref{s3-4}` (`main.tex:266`) at `k = 2, α = 1, n = 1` for `0 < t ≤ 1/100`:
`LHS ≤ -2.38 * t < -1.13 * t ≤ RHS`. -/
theorem eq_s3_4_false {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h) :
    2 * auxB 2 1 t P h 1 * (auxLittleR 2 1 t P h 1 - t) + 2 * 1 * auxLittleR 2 1 t P h 1 ≠
      Polynomial.monicRecBeta h 1 *
        (auxA 2 1 t P h 1 * auxR 2 1 t P h 0 + auxA 2 1 t P h 0 * auxR 2 1 t P h 1) := by
  obtain ⟨_, _, _, _, _, hbeta_ub, hb_gt, _, _, ha0_lb, ha0_ub, ha1_lb, ha1_ub,
    hR0_lb, hR0_ub, hR1_lb, hR1_ub, _, hr1_ub, _⟩ := concrete_k2_alpha1_bounds ht0 ht1 hO
  have hbeta_pos : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hb_mul : 2 * auxB 2 1 t P h 1 * (auxLittleR 2 1 t P h 1 - t) ≤
      2 * (auxLittleR 2 1 t P h 1 - t) := by
    nlinarith only [hb_gt, hr1_ub, ht0]
  have hlhs : 2 * auxB 2 1 t P h 1 * (auxLittleR 2 1 t P h 1 - t) +
      2 * 1 * auxLittleR 2 1 t P h 1 ≤ -(238 / 100) * t := by
    linarith only [hb_mul, hr1_ub]
  have ha1_R0 : auxA 2 1 t P h 1 * auxR 2 1 t P h 0 ≥ -(501 / 100) * (2 / 3 * t) := by
    nlinarith only [ha1_lb, ha1_ub, hR0_lb, hR0_ub, ht0]
  have ha0_R1 : auxA 2 1 t P h 0 * auxR 2 1 t P h 1 ≥ -(301 / 100) * (2 / 3 * t) := by
    nlinarith only [ha0_lb, ha0_ub, hR1_lb, hR1_ub, ht0]
  have hrhs_ge : Polynomial.monicRecBeta h 1 *
      (auxA 2 1 t P h 1 * auxR 2 1 t P h 0 + auxA 2 1 t P h 0 * auxR 2 1 t P h 1) ≥
      -(113 / 100) * t := by
    have hsum : auxA 2 1 t P h 1 * auxR 2 1 t P h 0 + auxA 2 1 t P h 0 * auxR 2 1 t P h 1 ≥
        -(1604 / 300) * t := by linarith only [ha1_R0, ha0_R1]
    have hsum_neg :
        auxA 2 1 t P h 1 * auxR 2 1 t P h 0 + auxA 2 1 t P h 0 * auxR 2 1 t P h 1 ≤ 0 := by
      nlinarith only [ha1_lb, ha0_lb, hR0_ub, hR1_ub, ht0]
    have hmul : Polynomial.monicRecBeta h 1 *
        (auxA 2 1 t P h 1 * auxR 2 1 t P h 0 + auxA 2 1 t P h 0 * auxR 2 1 t P h 1) ≥
        (21 / 100) * (-(1604 / 300) * t) := by
      nlinarith only [hbeta_pos, hbeta_ub, hsum, hsum_neg]
    linarith only [hmul, ht0]
  linarith only [hlhs, hrhs_ge, ht0]

/-- Formal disproof of `\eqref{s3'-4}` (`main.tex:276`) at `k = 2, α = 1, n = 1` for
`0 < t ≤ 1/100`: `RHS ≤ -3.04 * t < -2.59 * t ≤ LHS`. -/
theorem eq_s3_prime_4_false {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h) :
    2 * auxB 2 1 t P h 1 * auxLittleR 2 1 t P h 1 + 2 * 1 * auxLittleR 2 1 t P h 1 -
        2 * 1 * t * auxB 2 1 t P h 1 ≠
      2 ^ 2 * Polynomial.monicRecBeta h 1 *
        (auxA 2 1 t P h 1 * auxR 2 1 t P h 0 + auxA 2 1 t P h 0 * auxR 2 1 t P h 1) := by
  obtain ⟨_, _, _, _, hbeta_lb, _, hb_gt, hb_ub, _, ha0_lb, _, ha1_lb, _,
    _, hR0_ub, _, hR1_ub, hr1_lb, _, _⟩ := concrete_k2_alpha1_bounds ht0 ht1 hO
  have h1 : 2 * auxB 2 1 t P h 1 * auxLittleR 2 1 t P h 1 ≥
      2 * (101 / 100) * (-(14 / 100 * t)) := by
    nlinarith only [hb_gt, hb_ub, hr1_lb, ht0]
  have hlhs : 2 * auxB 2 1 t P h 1 * auxLittleR 2 1 t P h 1 + 2 * 1 * auxLittleR 2 1 t P h 1 -
      2 * 1 * t * auxB 2 1 t P h 1 ≥ -(259 / 100) * t := by
    nlinarith only [h1, hr1_lb, hb_ub, ht0]
  have ha1_R0 : auxA 2 1 t P h 1 * auxR 2 1 t P h 0 ≤ -5 * (1 / 2 * t) := by
    nlinarith only [ha1_lb, hR0_ub, ht0]
  have ha0_R1 : auxA 2 1 t P h 0 * auxR 2 1 t P h 1 ≤ -3 * (1 / 2 * t) := by
    nlinarith only [ha0_lb, hR1_ub, ht0]
  have hsum : auxA 2 1 t P h 1 * auxR 2 1 t P h 0 + auxA 2 1 t P h 0 * auxR 2 1 t P h 1 ≤
      -4 * t := by linarith only [ha1_R0, ha0_R1]
  have hrhs : 2 ^ 2 * Polynomial.monicRecBeta h 1 *
      (auxA 2 1 t P h 1 * auxR 2 1 t P h 0 + auxA 2 1 t P h 0 * auxR 2 1 t P h 1) ≤
      -(304 / 100) * t := by
    nlinarith only [hbeta_lb, hsum, ht0]
  linarith only [hlhs, hrhs, ht0]

/-- Formal disproof of `\eqref{s3-6}` (`main.tex:268`) at `k = 2, α = 1, n = 1` for
`0 < t ≤ 1/100`: `LHS ≤ -1.62 * t < -1.13 * t ≤ RHS`. -/
theorem eq_s3_6_false {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h) :
    2 * 2 ^ 2 * (auxB 2 1 t P h 1 - 1) * (auxB 2 1 t P h 1 + 1) +
        2 * auxB 2 1 t P h 1 * (auxLittleR 2 1 t P h 1 - t) + 2 * 1 * auxLittleR 2 1 t P h 1 ≠
      Polynomial.monicRecBeta h 1 *
        (auxA 2 1 t P h 0 * auxR 2 1 t P h 1 + auxA 2 1 t P h 1 * auxR 2 1 t P h 0) := by
  obtain ⟨_, _, _, _, _, hbeta_ub, hb_gt, hb_ub, hb_sub, ha0_lb, ha0_ub, ha1_lb, ha1_ub,
    hR0_lb, hR0_ub, hR1_lb, hR1_ub, _, hr1_ub, _⟩ := concrete_k2_alpha1_bounds ht0 ht1 hO
  have hbeta_pos : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hb_extra : 2 * 2 ^ 2 * (auxB 2 1 t P h 1 - 1) * (auxB 2 1 t P h 1 + 1) ≤
      76 / 100 * t := by
    have h1 : 8 * (auxB 2 1 t P h 1 - 1) * (auxB 2 1 t P h 1 + 1) ≤
        8 * (42 / 900 * t) * (201 / 100) := by
      nlinarith only [hb_gt, hb_ub, hb_sub, ht0]
    linarith only [h1, ht0]
  have hb_mul : 2 * auxB 2 1 t P h 1 * (auxLittleR 2 1 t P h 1 - t) ≤
      2 * (auxLittleR 2 1 t P h 1 - t) := by
    nlinarith only [hb_gt, hr1_ub, ht0]
  have hlhs : 2 * 2 ^ 2 * (auxB 2 1 t P h 1 - 1) * (auxB 2 1 t P h 1 + 1) +
      2 * auxB 2 1 t P h 1 * (auxLittleR 2 1 t P h 1 - t) + 2 * 1 * auxLittleR 2 1 t P h 1 ≤
      -(162 / 100) * t := by
    linarith only [hb_extra, hb_mul, hr1_ub]
  have ha1_R0 : auxA 2 1 t P h 1 * auxR 2 1 t P h 0 ≥ -(501 / 100) * (2 / 3 * t) := by
    nlinarith only [ha1_lb, ha1_ub, hR0_lb, hR0_ub, ht0]
  have ha0_R1 : auxA 2 1 t P h 0 * auxR 2 1 t P h 1 ≥ -(301 / 100) * (2 / 3 * t) := by
    nlinarith only [ha0_lb, ha0_ub, hR1_lb, hR1_ub, ht0]
  have hrhs : Polynomial.monicRecBeta h 1 *
      (auxA 2 1 t P h 0 * auxR 2 1 t P h 1 + auxA 2 1 t P h 1 * auxR 2 1 t P h 0) ≥
      -(113 / 100) * t := by
    have hsum : auxA 2 1 t P h 0 * auxR 2 1 t P h 1 + auxA 2 1 t P h 1 * auxR 2 1 t P h 0 ≥
        -(1604 / 300) * t := by linarith only [ha1_R0, ha0_R1]
    have hsum_neg :
        auxA 2 1 t P h 0 * auxR 2 1 t P h 1 + auxA 2 1 t P h 1 * auxR 2 1 t P h 0 ≤ 0 := by
      nlinarith only [ha1_lb, ha0_lb, hR0_ub, hR1_ub, ht0]
    have hmul : Polynomial.monicRecBeta h 1 *
        (auxA 2 1 t P h 0 * auxR 2 1 t P h 1 + auxA 2 1 t P h 1 * auxR 2 1 t P h 0) ≥
        (21 / 100) * (-(1604 / 300) * t) := by
      nlinarith only [hbeta_pos, hbeta_ub, hsum, hsum_neg]
    linarith only [hmul, ht0]
  linarith only [hlhs, hrhs, ht0]

/-- Formal disproof of `\eqref{s3'-5}` (`main.tex:277`) at `k = 2, α = 1, n = 1` for
`0 < t ≤ 1/100`: `LHS ≥ 0.29 * t > 0.001 * t ≥ RHS`. -/
theorem eq_s3_prime_5_false {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h) :
    2 ^ 2 * (auxB 2 1 t P h 1 - 1) ^ 2 - 2 * t * (auxB 2 1 t P h 1 - 1) -
        2 * auxLittleR 2 1 t P h 1 * ((1 : ℝ) + 1) + 2 * 1 * t * auxB 2 1 t P h 1 +
        2 ^ 2 * ∑ j ∈ Finset.range 1, auxR 2 1 t P h j ≠
      Polynomial.monicRecBeta h 1 * auxR 2 1 t P h 1 * auxR 2 1 t P h 0 := by
  obtain ⟨_, _, _, _, _, hbeta_ub, hb_gt, _, hb_sub, _, _, _, _,
    hR0_lb, hR0_ub, hR1_lb, hR1_ub, _, _, hdiff_Rr⟩ := concrete_k2_alpha1_bounds ht0 ht1 hO
  have hbeta_pos : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hsum : ∑ j ∈ Finset.range 1, auxR 2 1 t P h j = auxR 2 1 t P h 0 := by simp
  rw [hsum]
  have hsq_nn : 0 ≤ 2 ^ 2 * (auxB 2 1 t P h 1 - 1) ^ 2 := by positivity
  have hlin1 : -2 * t * (auxB 2 1 t P h 1 - 1) ≥ -(1 / 1000) * t := by
    have h1 : 2 * t * (auxB 2 1 t P h 1 - 1) ≤ 2 * t * (42 / 900 * t) := by
      nlinarith only [ht0, hb_sub]
    have h2 : 2 * t * (42 / 900 * t) ≤ 2 * (1 / 100) * (42 / 900) * t := by
      nlinarith only [ht0, ht1]
    linarith only [h1, h2, ht0]
  have hlin2 : 2 * 1 * t * auxB 2 1 t P h 1 ≥ 2 * t := by nlinarith only [ht0, hb_gt]
  have hlhs : 2 ^ 2 * (auxB 2 1 t P h 1 - 1) ^ 2 - 2 * t * (auxB 2 1 t P h 1 - 1) -
      2 * auxLittleR 2 1 t P h 1 * ((1 : ℝ) + 1) + 2 * 1 * t * auxB 2 1 t P h 1 +
      2 ^ 2 * auxR 2 1 t P h 0 ≥ 29 / 100 * t := by
    linarith only [hsq_nn, hlin1, hlin2, hdiff_Rr, ht0]
  have hrhs : Polynomial.monicRecBeta h 1 * auxR 2 1 t P h 1 * auxR 2 1 t P h 0 ≤
      (1 / 1000) * t := by
    have hRR : auxR 2 1 t P h 1 * auxR 2 1 t P h 0 ≤ (2 / 3 * t) * (2 / 3 * t) := by
      nlinarith only [hR0_lb, hR0_ub, hR1_lb, hR1_ub, ht0]
    have h1 : Polynomial.monicRecBeta h 1 * (auxR 2 1 t P h 1 * auxR 2 1 t P h 0) ≤
        (21 / 100) * ((2 / 3 * t) * (2 / 3 * t)) := by
      nlinarith only [hbeta_pos, hbeta_ub, hRR, hR0_ub, hR1_ub, ht0]
    have h2 : (21 / 100) * ((2 / 3 * t) * (2 / 3 * t)) ≤
        (21 / 100) * (4 / 9) * (1 / 100) * t := by
      nlinarith only [ht0, ht1]
    linarith only [h1, h2, ht0]
  linarith only [hlhs, hrhs, ht0]

/-- Formal disproof of `\eqref{zhu2.32}` (`main.tex:282-286`) at `k = 2, α = 1, n = 1` for
`0 < t ≤ 1/100`: `LHS ≥ 5.04 * t > 0`. -/
theorem eq_zhu2_32_false {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h) :
    (auxLittleR 2 1 t P h 1) ^ 2 -
        2 * 2 ^ 2 * ((1 : ℝ) + 1) * auxLittleR 2 1 t P h 1 + 2 * 2 ^ 2 * t * 1 -
        2 * t * auxLittleR 2 1 t P h 1 +
        Polynomial.monicRecBeta h 1 * 2 ^ 2 * auxR 2 1 t P h 1 * (2 * (1 : ℝ) + 2 * 1 - 1) +
        Polynomial.monicRecBeta h 1 * 2 ^ 2 * auxR 2 1 t P h 0 * (2 * (1 : ℝ) + 2 * 1 + 1) ≠
      0 := by
  obtain ⟨_, _, _, _, _, hbeta_ub, _, _, _, _, _, _, _,
    hR0_lb, hR0_ub, hR1_lb, hR1_ub, _, hr1_ub, _⟩ := concrete_k2_alpha1_bounds ht0 ht1 hO
  have hbeta_pos : 0 < Polynomial.monicRecBeta h 1 :=
    Polynomial.monicRecBeta_pos hO.normSq_pos (by decide)
  have hsq_nn : 0 ≤ (auxLittleR 2 1 t P h 1) ^ 2 := sq_nonneg _
  have htr_pos : 0 ≤ -(2 * t * auxLittleR 2 1 t P h 1) := by nlinarith only [ht0, hr1_ub]
  have hterm_R1 : Polynomial.monicRecBeta h 1 * 2 ^ 2 * auxR 2 1 t P h 1 *
      (2 * (1 : ℝ) + 2 * 1 - 1) ≥ -(168 / 100) * t := by
    nlinarith only [hbeta_pos, hbeta_ub, hR1_lb, hR1_ub, ht0]
  have hterm_R0 : Polynomial.monicRecBeta h 1 * 2 ^ 2 * auxR 2 1 t P h 0 *
      (2 * (1 : ℝ) + 2 * 1 + 1) ≥ -(280 / 100) * t := by
    nlinarith only [hbeta_pos, hbeta_ub, hR0_lb, hR0_ub, ht0]
  have hlhs : (auxLittleR 2 1 t P h 1) ^ 2 -
      2 * 2 ^ 2 * ((1 : ℝ) + 1) * auxLittleR 2 1 t P h 1 + 2 * 2 ^ 2 * t * 1 -
      2 * t * auxLittleR 2 1 t P h 1 +
      Polynomial.monicRecBeta h 1 * 2 ^ 2 * auxR 2 1 t P h 1 * (2 * (1 : ℝ) + 2 * 1 - 1) +
      Polynomial.monicRecBeta h 1 * 2 ^ 2 * auxR 2 1 t P h 0 * (2 * (1 : ℝ) + 2 * 1 + 1) ≥
      (504 / 100) * t := by
    linarith only [hsq_nn, htr_pos, hr1_ub, hterm_R1, hterm_R0, ht0]
  linarith only [hlhs, ht0]

/-- Formal disproof of `\eqref{2.33}` (`main.tex:290-293`) at `k = 2, α = 1, n = 1` for
`0 < t ≤ 1/100`: clearing `12 * R_1^2` and substituting `\eqref{s3-2}` reduces directly to
`eq_zhu2_32_false`. -/
theorem eq_2_33_false {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100)
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 t) P h) :
    Polynomial.monicRecBeta h 1 ≠
      (2 * 2 ^ 2 * ((1 : ℝ) + 1) * auxLittleR 2 1 t P h 1 - 2 * 2 ^ 2 * t * 1 +
          2 * t * auxLittleR 2 1 t P h 1 - (auxLittleR 2 1 t P h 1) ^ 2) /
        (2 ^ 2 * auxR 2 1 t P h 1 * (2 * (1 : ℝ) + 2 * 1 - 1)) -
        (2 * (1 : ℝ) + 2 * 1 + 1) *
            ((auxLittleR 2 1 t P h 1) ^ 2 - 2 * t * auxLittleR 2 1 t P h 1) /
          (2 ^ 2 * (auxR 2 1 t P h 1) ^ 2 * (2 * (1 : ℝ) + 2 * 1 - 1)) := by
  intro heq
  have hk : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have hα : (0 : ℝ) < 1 := by norm_num
  have hR1 : auxR 2 1 t P h 1 ≠ 0 := (auxR_neg hk hα ht0 hO 1).ne
  have hs32 := s2prime_r_sq hk hα t hO 1
  rw [Nat.sub_self] at hs32
  have hclear := congrArg (fun x : ℝ ↦ 12 * (auxR 2 1 t P h 1) ^ 2 * x) heq
  have hsimp :
      12 * (auxR 2 1 t P h 1) ^ 2 *
          ((2 * 2 ^ 2 * ((1 : ℝ) + 1) * auxLittleR 2 1 t P h 1 - 2 * 2 ^ 2 * t * 1 +
              2 * t * auxLittleR 2 1 t P h 1 - (auxLittleR 2 1 t P h 1) ^ 2) /
            (2 ^ 2 * auxR 2 1 t P h 1 * (2 * (1 : ℝ) + 2 * 1 - 1)) -
            (2 * (1 : ℝ) + 2 * 1 + 1) *
                ((auxLittleR 2 1 t P h 1) ^ 2 - 2 * t * auxLittleR 2 1 t P h 1) /
              (2 ^ 2 * (auxR 2 1 t P h 1) ^ 2 * (2 * (1 : ℝ) + 2 * 1 - 1))) =
        auxR 2 1 t P h 1 *
            (16 * auxLittleR 2 1 t P h 1 - 8 * t + 2 * t * auxLittleR 2 1 t P h 1 -
              (auxLittleR 2 1 t P h 1) ^ 2) -
          5 * ((auxLittleR 2 1 t P h 1) ^ 2 - 2 * t * auxLittleR 2 1 t P h 1) := by
    field_simp [hR1]
    ring
  rw [hsimp, hs32] at hclear
  have hprod :
      auxR 2 1 t P h 1 *
        ((auxLittleR 2 1 t P h 1) ^ 2 -
          2 * 2 ^ 2 * ((1 : ℝ) + 1) * auxLittleR 2 1 t P h 1 + 2 * 2 ^ 2 * t * 1 -
          2 * t * auxLittleR 2 1 t P h 1 +
          Polynomial.monicRecBeta h 1 * 2 ^ 2 * auxR 2 1 t P h 1 * (2 * (1 : ℝ) + 2 * 1 - 1) +
          Polynomial.monicRecBeta h 1 * 2 ^ 2 * auxR 2 1 t P h 0 *
            (2 * (1 : ℝ) + 2 * 1 + 1)) = 0 := by
    linear_combination hclear
  exact eq_zhu2_32_false ht0 ht1 hO ((mul_eq_zero.mp hprod).resolve_left hR1)

/-! ### Formal disproof of Theorem 2.1 (`main.tex:171-185`) and joint non-vacuity -/

/-- Formal disproof of Theorem 2.1 (`main.tex:171-185`) on any regular-domain parameters
`(k, α, n)` satisfying `1 < |k|`, `0 < α`, and `(2n + 1) k^2 > 2n + 2α + 1`: `Φ_n(t)` cannot
solve the stated Painlevé V ODE on any right neighborhood `(0, δ)` of `t = 0`. -/
theorem theorem_2_1_false_of_sq_gt {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α) (n : ℕ)
    (hkα : 2 * (n : ℝ) + 2 * α + 1 < (2 * (n : ℝ) + 1) * k ^ 2)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t)) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      SatisfiesPainleveVAt (painleveVGamma n α) painleveVDelta (painleveVEps k α)
        (painleveVEta k) (phiTransform n α (fun s ↦ auxR k α s (P s) (h s) n)) t := by
  rintro ⟨δ, hδ_pos, hSat⟩
  let c : ℝ := 2 * (n : ℝ) + 2 * α + 1
  have hc_pos : 0 < c := by positivity
  let Q : ℝ → ℝ := auxRRatio k α n
  let Φ : ℝ → ℝ := phiTransform n α (fun s ↦ auxR k α s (P s) (h s) n)
  have hΦ_eq : Φ = fun t ↦ 1 + t * Q t / c := by
    ext t
    dsimp only [Φ]
    rw [phiTransform_apply, auxR_eq_mul_auxRRatio hk hα (hO t) n]
    dsimp only [c, Q]
    field_simp [hc_pos.ne']
    ring
  have hΦ_sub_one : ∀ t, Φ t - 1 = t * Q t / c := fun t ↦ by
    rw [hΦ_eq]
    ring
  obtain ⟨hQ_diff, hQp_cont⟩ := auxRRatio_differentiable_and_continuous_deriv hk hα n
  have hQ_cont : Continuous Q := continuous_iff_continuousAt.mpr fun t ↦ (hQ_diff t).continuousAt
  have hΦ_deriv_at : ∀ t, HasDerivAt Φ ((Q t + t * deriv Q t) / c) t := fun t ↦ by
    rw [hΦ_eq]
    have hd1 : HasDerivAt (fun s ↦ s * Q s) (1 * Q t + t * deriv Q t) t :=
      (hasDerivAt_id t).mul (hQ_diff t).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ 1 + s * Q s / c) (0 + (1 * Q t + t * deriv Q t) / c) t :=
      (hasDerivAt_const t 1).add (hd1.div_const c)
    simpa only [zero_add, one_mul] using hd2
  have hΦ_deriv_eq : deriv Φ = fun t ↦ (Q t + t * deriv Q t) / c :=
    funext fun t ↦ (hΦ_deriv_at t).deriv
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv_at t).continuousAt
  have hΦp_cont : Continuous (deriv Φ) := by
    rw [hΦ_deriv_eq]
    exact (hQ_cont.add (continuous_id.mul hQp_cont)).div_const c
  have hΦ0_val : Φ 0 = 1 := by rw [hΦ_eq]; simp
  have hΦp0_val : deriv Φ 0 = Q 0 / c := by rw [hΦ_deriv_eq]; simp
  have hk_sq : (1 : ℝ) < k ^ 2 := hk_sq_gt_one_ref hk
  have hk_pos : 0 < k ^ 2 := by linarith only [hk_sq]
  have hk4_pos : 0 < k ^ 4 := by nlinarith only [hk_pos]
  have hQ_neg : ∀ t, Q t < 0 := fun t ↦
    lt_of_le_of_lt (auxRRatio_bounds hk hα n t).2 (neg_lt_zero.mpr (div_pos zero_lt_two hk_pos))
  have hQ_ne : ∀ t, Q t ≠ 0 := fun t ↦ (hQ_neg t).ne
  let G : ℝ → ℝ := fun t ↦
    c * (3 * Φ t - 1) * (deriv Φ t) ^ 2 / (2 * Φ t * Q t) - deriv Φ t +
      t * (Q t / c) ^ 2 * (painleveVGamma n α * Φ t + painleveVDelta / Φ t) +
      painleveVEps k α * Φ t +
      c * painleveVEta k * Φ t * (Φ t + 1) / Q t
  have hG_cont0 : ContinuousAt G 0 := by
    have h1 : ContinuousAt (fun t ↦ c * (3 * Φ t - 1) * (deriv Φ t) ^ 2 / (2 * Φ t * Q t)) 0 :=
      (((continuous_const.mul ((continuous_const.mul hΦ_cont).sub continuous_const)).mul
        (hΦp_cont.pow 2)).continuousAt).div
        (((continuous_const.mul hΦ_cont).mul hQ_cont).continuousAt) (by simp [hΦ0_val, hQ_ne 0])
    have h2 : ContinuousAt (deriv Φ) 0 := hΦp_cont.continuousAt
    have h3 : ContinuousAt
        (fun t ↦ t * (Q t / c) ^ 2 * (painleveVGamma n α * Φ t + painleveVDelta / Φ t)) 0 :=
      ((continuous_id.mul ((hQ_cont.div_const c).pow 2)).continuousAt).mul
        (((continuous_const.mul hΦ_cont).continuousAt).add
          (continuousAt_const.div hΦ_cont.continuousAt (by simp [hΦ0_val])))
    have h4 : ContinuousAt (fun t ↦ painleveVEps k α * Φ t) 0 :=
      (continuous_const.mul hΦ_cont).continuousAt
    have h5 : ContinuousAt (fun t ↦ c * painleveVEta k * Φ t * (Φ t + 1) / Q t) 0 :=
      (((continuous_const.mul hΦ_cont).mul
        (hΦ_cont.add continuous_const)).continuousAt).div hQ_cont.continuousAt (hQ_ne 0)
    exact (((h1.sub h2).add h3).add h4).add h5
  have hG0_eq : G 0 = -(α / k ^ 2) - c / (k ^ 4 * Q 0) := by
    dsimp only [G]
    rw [hΦ0_val, hΦp0_val, painleveVEps_def, painleveVEta_def]
    have hq0 : Q 0 ≠ 0 := hQ_ne 0
    have hk_ne : k ≠ 0 := by
      intro h0
      subst h0
      linarith only [hk_sq]
    field_simp [hc_pos.ne', hq0, hk_ne]
    ring
  have hG0_pos : 0 < G 0 := by
    rw [hG0_eq]
    have hq_lb : -(2 / (k ^ 2 - 1)) ≤ Q 0 := (auxRRatio_bounds hk hα n 0).1
    have hk_den : 0 < k ^ 2 - 1 := sub_pos.mpr hk_sq
    have hnum_ge : c + α * k ^ 2 * Q 0 ≥ c - 2 * α * k ^ 2 / (k ^ 2 - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hq_lb (by positivity : 0 ≤ α * k ^ 2)
      linarith only [hmul, show α * k ^ 2 * -(2 / (k ^ 2 - 1)) =
        -(2 * α * k ^ 2 / (k ^ 2 - 1)) by ring]
    have hnum_pos : 0 < c - 2 * α * k ^ 2 / (k ^ 2 - 1) := by
      have heq : c - 2 * α * k ^ 2 / (k ^ 2 - 1) =
          ((2 * (n : ℝ) + 1) * k ^ 2 - (2 * (n : ℝ) + 2 * α + 1)) / (k ^ 2 - 1) := by
        dsimp only [c]
        field_simp [hk_den.ne']
        ring
      rw [heq]
      exact div_pos (sub_pos.mpr hkα) hk_den
    have hcomb : 0 < c + α * k ^ 2 * Q 0 := lt_of_lt_of_le hnum_pos hnum_ge
    have hq_neg : Q 0 < 0 := hQ_neg 0
    have hden_pos : 0 < -(k ^ 4 * Q 0) := by nlinarith only [hk4_pos, hq_neg]
    have heq_pos : -(α / k ^ 2) - c / (k ^ 4 * Q 0) =
        (c + α * k ^ 2 * Q 0) / -(k ^ 4 * Q 0) := by
      field_simp [hk_pos.ne', hq_neg.ne]
      ring
    rw [heq_pos]
    exact div_pos hcomb hden_pos
  have hmul_ode : ∀ t ∈ Ioo 0 δ, t * deriv (deriv Φ) t = G t := by
    intro t ht
    have hSat' : SatisfiesPainleveVAt (painleveVGamma n α) painleveVDelta (painleveVEps k α)
        (painleveVEta k) Φ t := hSat t ht
    obtain ⟨ht0, hΦ0, _, _, _, hEq⟩ := (satisfiesPainleveVAt_iff).mp hSat'
    rw [painleveVOdeEq_iff] at hEq
    have hmul := congrArg (fun x : ℝ ↦ t * x) hEq
    rw [hΦ_sub_one t] at hmul
    dsimp only [G]
    rw [hmul]
    field_simp [ht0, hΦ0, hQ_ne t, hc_pos.ne']
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hG_cont0 (G 0 / 2) (half_pos hG0_pos)
  set δ₁ : ℝ := min (δ / 2) (δ₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) (half_pos hδ₀_pos)
  have hδ₁_lt_δ : δ₁ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀_pos)
  have hG_lb : ∀ t ∈ Ioc 0 δ₁, G 0 / 2 ≤ deriv (deriv Φ) t * t := by
    intro t ht
    have hmem_δ : t ∈ Ioo 0 δ := ⟨ht.1, lt_of_le_of_lt ht.2 hδ₁_lt_δ⟩
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_le_of_lt ht.2 hδ₁_lt_δ₀
    have hGt : |G t - G 0| < G 0 / 2 := by simpa [Real.dist_eq] using hδ₀ hdist
    have hGt_lb : G 0 / 2 ≤ G t := by linarith only [(abs_lt.mp hGt).1]
    rw [mul_comm, hmul_ode t hmem_δ]
    exact hGt_lb
  have hstep : ∀ m : ℕ,
      deriv Φ (δ₁ * (1 / 2 : ℝ) ^ (m + 1)) + G 0 / 4 ≤ deriv Φ (δ₁ * (1 / 2 : ℝ) ^ m) := by
    intro m
    set b : ℝ := δ₁ * (1 / 2 : ℝ) ^ m
    set a : ℝ := δ₁ * (1 / 2 : ℝ) ^ (m + 1)
    have hb_pos : 0 < b := by positivity
    have hab : a < b := by
      have ha_eq : a = b / 2 := by dsimp only [a, b]; ring
      linarith only [hb_pos, ha_eq]
    have hb_le : b ≤ δ₁ := by
      have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc
        b = δ₁ * (1 / 2 : ℝ) ^ m := rfl
        _ ≤ δ₁ * 1 := mul_le_mul_of_nonneg_left hpow_le hδ₁_pos.le
        _ = δ₁ := mul_one δ₁
    set M : ℝ := (G 0 / 2) / b
    let f : ℝ → ℝ := fun x ↦ deriv Φ a + M * (x - a)
    have hf_cont : ContinuousOn f (Icc a b) :=
      (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    have hf_deriv : ∀ x ∈ Ico a b, HasDerivWithinAt f M (Ici x) x := fun x _ ↦ by
      have h1 : HasDerivWithinAt (fun u : ℝ ↦ deriv Φ a + M * (u - a)) (0 + M * 1) (Ici x) x :=
        (hasDerivWithinAt_const x (Ici x) (deriv Φ a)).add
          (((hasDerivWithinAt_id x (Ici x)).sub_const a).const_mul M)
      simpa only [zero_add, mul_one] using h1
    have hB_deriv : ∀ x ∈ Ico a b, HasDerivWithinAt (deriv Φ) (deriv (deriv Φ) x) (Ici x) x := by
      intro x hx
      have ha_pos : 0 < a := by positivity
      have hx_mem : x ∈ Ioo 0 δ :=
        ⟨lt_of_lt_of_le ha_pos hx.1, lt_trans hx.2 (lt_of_le_of_lt hb_le hδ₁_lt_δ)⟩
      exact (satisfiesPainleveVAt_iff.mp (hSat x hx_mem)).2.2.2.2.1.hasDerivAt.hasDerivWithinAt
    have hbound : ∀ x ∈ Ico a b, M ≤ deriv (deriv Φ) x := by
      intro x hx
      have ha_pos : 0 < a := by positivity
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hx_le : x ≤ δ₁ := le_trans hx.2.le hb_le
      have hx_ode := hG_lb x ⟨hx_pos, hx_le⟩
      have hdiv1 : (G 0 / 2) / x ≤ deriv (deriv Φ) x := (div_le_iff₀ hx_pos).mpr hx_ode
      have hdiv2 : M ≤ (G 0 / 2) / x :=
        div_le_div_of_nonneg_left (half_pos hG0_pos).le hx_pos hx.2.le
      exact le_trans hdiv2 hdiv1
    have hle := image_le_of_deriv_right_le_deriv_boundary hf_cont hf_deriv
      (by simp [f]) hΦp_cont.continuousOn hB_deriv hbound (right_mem_Icc.mpr hab.le)
    have heq_step : M * (b - a) = G 0 / 4 := by
      dsimp only [M, a, b]
      have hpow_ne : (1 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [hδ₁_pos.ne', hpow_ne]
      ring
    dsimp only [f] at hle
    rwa [heq_step] at hle
  have hteles : ∀ N : ℕ,
      (N : ℝ) * (G 0 / 4) ≤ deriv Φ δ₁ - deriv Φ (δ₁ * (1 / 2 : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hs := hstep N
      push_cast
      linarith only [ih, hs]
  obtain ⟨m₀, hm₀⟩ := isCompact_Icc.bddBelow_image (f := deriv Φ) hΦp_cont.continuousOn
  set N : ℕ := Nat.ceil ((deriv Φ δ₁ - m₀ + 1) / (G 0 / 4))
  have hN_ge : (deriv Φ δ₁ - m₀ + 1) / (G 0 / 4) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_mul : deriv Φ δ₁ - m₀ + 1 ≤ (N : ℝ) * (G 0 / 4) := by
    have hG4 : 0 < G 0 / 4 := by linarith only [hG0_pos]
    exact (div_le_iff₀ hG4).mp hN_ge
  have hpt_mem : δ₁ * (1 / 2 : ℝ) ^ N ∈ Icc 0 δ₁ := by
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨mul_nonneg hδ₁_pos.le hpow_nn, by nlinarith only [hδ₁_pos, hpow_le]⟩
  have hm₀_le : m₀ ≤ deriv Φ (δ₁ * (1 / 2 : ℝ) ^ N) := hm₀ ⟨_, hpt_mem, rfl⟩
  linarith only [hteles N, hN_mul, hm₀_le]

/-- Concrete regular-domain refutation of Theorem 2.1 (`main.tex:171-185`) at
`k = 2, α = 1, n = 0` using canonical Gram--Schmidt monic orthogonal polynomials. -/
theorem theorem_2_1_false_regular_domain :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ,
      SatisfiesPainleveVAt (painleveVGamma 0 1) painleveVDelta (painleveVEps 2 1)
        (painleveVEta 2)
        (phiTransform 0 1 (fun s ↦ auxR 2 1 s
          (Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 s))
          (Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 s)) 0)) t :=
  theorem_2_1_false_of_sq_gt (k := 2) (α := 1) (by norm_num) (by norm_num) 0 (by norm_num)
    (fun s ↦ isMonicOrthogonalOn_singularJacobi (by norm_num) (by norm_num) s)

/-- Universal refutation of Theorem 2.1 (`main.tex:171-185`): on every regular parameter pair
`1 < |k|, 0 < α`, the claimed Painlevé V ODE cannot hold for all `n : ℕ` and `t > 0`. -/
theorem theorem_2_1_false_forall {k α : ℝ} (hk : 1 < |k|) (hα : 0 < α)
    {P : ℝ → ℕ → ℝ[X]} {h : ℝ → ℕ → ℝ}
    (hO : ∀ t, Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t)
      (P t) (h t)) :
    ¬ ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      SatisfiesPainleveVAt (painleveVGamma n α) painleveVDelta (painleveVEps k α)
        (painleveVEta k) (phiTransform n α (fun s ↦ auxR k α s (P s) (h s) n)) t := by
  intro hall
  have hk_sq : (1 : ℝ) < k ^ 2 := hk_sq_gt_one_ref hk
  have hk_den : 0 < k ^ 2 - 1 := sub_pos.mpr hk_sq
  let n : ℕ := Nat.ceil (α / (k ^ 2 - 1)) + 1
  have hn_ge : α / (k ^ 2 - 1) + 1 ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (α / (k ^ 2 - 1))
    dsimp only [n]
    push_cast
    linarith only [h1]
  have hmul_ge : α + (k ^ 2 - 1) ≤ (n : ℝ) * (k ^ 2 - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hn_ge hk_den.le
    have heq : (α / (k ^ 2 - 1) + 1) * (k ^ 2 - 1) = α + (k ^ 2 - 1) := by
      field_simp [hk_den.ne']
    linarith only [h1, heq]
  have hkα : 2 * (n : ℝ) + 2 * α + 1 < (2 * (n : ℝ) + 1) * k ^ 2 := by
    nlinarith only [hmul_ge, hk_den]
  exact theorem_2_1_false_of_sq_gt hk hα n hkα hO ⟨1, zero_lt_one, fun t ht ↦ hall n t ht.1⟩

/-- Joint non-vacuity witness on the regular domain (`k = 2, α = 1, t = 1, n = 0`): all standing
orthogonality, ladder-IBP, and parameter-derivative hypotheses hold simultaneously on a
non-degenerate canonical Gram--Schmidt system, while Eq. `(3.4)` already fails. -/
theorem singularJacobi_regular_joint_nonvacuity :
    ∃ (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ),
      1 < |k| ∧ 0 < α ∧ 0 < t ∧
        Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight k α t) P h ∧
        Polynomial.HasLadderIBP (Ioo (-1 : ℝ) 1) (singularJacobiWeight k α t)
          (singularJacobiPotDeriv k α t) (singularJacobiKernel k α t)
          (Set.univ \ {-1, 1, -k, k}) ∧
        Polynomial.HasWeightParamDeriv (Ioo (-1 : ℝ) 1) (fun s z ↦ singularJacobiWeight k α s z)
          (fun z ↦ -(1 / (z ^ 2 - k ^ 2)) * singularJacobiWeight k α t z) t ∧
        auxR k α t P h 0 < 0 ∧ 0 < auxA k α t P h 0 ∧
        auxA k α t P h 0 ≠ auxR k α t P h 0 + 2 * (0 : ℝ) + 2 * α + 1 := by
  have hk : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have hα : (0 : ℝ) < 1 := by norm_num
  have ht : (0 : ℝ) < 1 := by norm_num
  let P := Polynomial.gramSchmidtMonicPoly (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 1)
  let h := Polynomial.gramSchmidtNormSq (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 1)
  have hO : Polynomial.IsMonicOrthogonalOn (Icc (-1 : ℝ) 1) (singularJacobiWeight 2 1 1) P h :=
    isMonicOrthogonalOn_singularJacobi hk hα 1
  exact ⟨2, 1, 1, P, h, hk, hα, ht, hO,
    hasLadderIBP_singularJacobi hk hα 1,
    hasWeightParamDeriv_singularJacobi hk hα 1,
    auxR_neg hk hα ht hO 0,
    auxA_pos hk hα ht hO 0,
    by simpa using eq_3_4_false hk hα ht hO 0⟩

end Papers.arxiv_2103_07816

end
