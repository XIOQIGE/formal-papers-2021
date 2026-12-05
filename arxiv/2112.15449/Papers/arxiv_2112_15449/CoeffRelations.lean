module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Certain
   properties of the class of univalent functions with real coefficients", arXiv:2112.15449,
   https://arxiv.org/abs/2112.15449. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15449.Defs

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Coefficient Identities and Tail Bounds for $\mathcal{U}^+(\lambda)$

This module establishes the explicit polynomial relations between the Taylor coefficients $a_n$
of $f$, the inverse coefficients $A_n$ of $f^{-1}$, the inverse logarithmic coefficients
$\Gamma_n$, and the Hankel determinants $H_2(2), H_3(1)$ of $f$ and $f^{-1}$ in terms of the
inverse-quotient coefficients $b_n = \mathrm{invQuotCoeff}\;f\;n$ (Eqs. (6), (8), (9), (13),
(14), and Section 3). It also derives the finite coefficient bounds Eq. (11) and the fundamental
upper bounds on $b_1$ from boundary positivity of $z/f(z)$ on $(-1, 0]$.

## Main declarations

- `Papers.arxiv_2112_15449.HasNonnegInvQuotCoeffs.taylorCoeffZero_im_eq_zero`,
  `taylorCoeffZero_two_eq`, `taylorCoeffZero_three_eq`, `taylorCoeffZero_four_eq`,
  `taylorCoeffZero_five_eq`: reality and formulas Eq. (8) for $a_2, a_3, a_4, a_5$.
- `Papers.arxiv_2112_15449.HasNonnegInvQuotCoeffs.invTaylorCoeff_two_eq`,
  `invTaylorCoeff_three_eq`, `invTaylorCoeff_four_eq`, `invTaylorCoeff_five_eq`:
  formulas Eq. (9) for $A_2, A_3, A_4, A_5$.
- `Papers.arxiv_2112_15449.HasNonnegInvQuotCoeffs.invLogCoeff_one_eq`,
  `invLogCoeff_two_eq`, `invLogCoeff_three_eq`:
  formulas Eq. (13) for $\Gamma_1, \Gamma_2, \Gamma_3$.
- `Papers.arxiv_2112_15449.HasNonnegInvQuotCoeffs.taylorHankelDet_two_two_eq`,
  `taylorHankelDet_three_one_eq`, `taylorHankelDet_localInvZero_two_two_eq`,
  `taylorHankelDet_localInvZero_three_one_eq`: Hankel determinant formulas Eq. (14) and
  their inverse counterparts.
- `Papers.arxiv_2112_15449.IsClassUPlus.b2_add_two_b3_add_three_b4_le`,
  `IsClassUPlus.b1_le_one_add_alternating_tail`,
  `IsClassUPlus.b1_le_one_add_b2_sub_b3_bound`,
  `IsClassUPlus.b1_le_one_add_half_sum`, `IsClassUPlus.b1_le_one_add_lam`:
  Lemma 1 partial-sum inequalities (Eq. (11)) and upper bounds on $b_1$.
- `Papers.arxiv_2112_15449.invQuotPoly4`, `isClassUPlus_invQuotPoly4`,
  `isClassUPlus_extremalFun`, `isSchlichtPlus_negKoebe`, `isSchlichtPlus_of_silverman`:
  degree-$\le 4$ reciprocal polynomial witness builder, extremal family membership, negative
  Koebe membership, and Silverman class inclusion (`main.tex:182–184`).

## Source correspondence

In `main.tex` (`arXiv:2112.15449v1`):
- `main.tex:182–184`: `isSchlichtPlus_of_silverman`, `isSchlichtPlus_negKoebe`.
- Eq. (4) (`main.tex:259`): `isClassUPlus_extremalFun`, `invQuotCoeff_extremalFun`.
- Eq. (6) (`main.tex:277–283`), Eq. (8) (`main.tex:306–313`), Eq. (9)
  (`main.tex:315–321`): `taylorCoeffZero_*_eq`, `invTaylorCoeff_*_eq`.
- Eq. (11) (`main.tex:339–345`): `b2_le`, `b2_add_two_b3_le`,
  `b2_add_two_b3_add_three_b4_le`.
- Eq. (13) (`main.tex:425–431`): `invLogCoeff_*_eq`.
- Eq. (14) (`main.tex:496–501`) and `main.tex:576, 587`: `taylorHankelDet_*_eq`.
-/

public section

open Filter Metric Set Topology Complex
open scoped BigOperators

namespace Papers.arxiv_2112_15449

/-! ### Reality and polynomial expressions in $b_1, b_2, b_3, b_4$ -/

section CoeffFormulas

private lemma taylorCoeffZero_succ_eq_neg_sum {f : ℂ → ℂ} (hf : HasNonnegInvQuotCoeffs f)
    (n : ℕ) :
    taylorCoeffZero f (n + 2) =
      -∑ k ∈ Finset.Ico 1 (n + 2),
        (invQuotCoeff f k : ℂ) * taylorCoeffZero f (n + 2 - k) := by
  have hq_an : AnalyticAt ℂ (invQuotFun f) 0 :=
    hf.differentiableOn_invQuotFun.analyticAt (ball_mem_nhds 0 one_pos)
  have hp_an : AnalyticAt ℂ (dslope f 0) 0 :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.analyticAt (ball_mem_nhds 0 one_pos)
  have hmul : (fun z ↦ invQuotFun f z * dslope f 0 z) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ (1 : ℂ)) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      dsimp only
      rw [invQuotFun_apply, inv_mul_cancel₀ (hf.dslope_ne_zero hw)]
  have heq := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hq_an hp_an
    (invQuotFun_zero hf.isNormalizedAnalytic) hmul (n + 1)
  have h1 : taylorCoeffZero (dslope f 0) (n + 1) = taylorCoeffZero f (n + 2) := by
    have hfeq : f = fun z ↦ z * dslope f 0 z := funext hf.isNormalizedAnalytic.eq_mul_dslope
    rw [← taylorCoeffZero_id_mul hp_an (n + 1), ← hfeq]
  rw [← h1, heq]
  have hconst : taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) (n + 1) = 0 := by
    rw [taylorCoeffZero_def, iteratedDeriv_const]; simp
  rw [hconst, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
  have hp_k : taylorCoeffZero (dslope f 0) (n + 1 - k) = taylorCoeffZero f (n + 1 - k + 1) := by
    have hfeq : f = fun z ↦ z * dslope f 0 z := funext hf.isNormalizedAnalytic.eq_mul_dslope
    rw [← taylorCoeffZero_id_mul hp_an (n + 1 - k), ← hfeq]
  rw [hf.taylorCoeffZero_invQuotFun_eq k, hp_k, show n + 1 - k + 1 = n + 2 - k by omega]

/-- Under `HasNonnegInvQuotCoeffs f`, all Taylor coefficients `taylorCoeffZero f n` are real. -/
theorem HasNonnegInvQuotCoeffs.taylorCoeffZero_im_eq_zero {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) (n : ℕ) :
    (taylorCoeffZero f n).im = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [taylorCoeffZero_zero, hf.isNormalizedAnalytic.map_zero, zero_im]
    · rcases m with _ | k
      · rw [taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero, one_im]
      · rw [taylorCoeffZero_succ_eq_neg_sum hf k, neg_im, Complex.im_sum]
        rw [Finset.sum_eq_zero fun j hj ↦ ?_, neg_zero]
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hj2 : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        have hih := ih (k + 2 - j) (by omega)
        simp [mul_im, hih]

/-- Formula Eq. (8) for `a₂`: $a_2 = -b_1$. -/
theorem HasNonnegInvQuotCoeffs.taylorCoeffZero_two_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    taylorCoeffZero f 2 = (-(invQuotCoeff f 1) : ℂ) := by
  rw [taylorCoeffZero_succ_eq_neg_sum hf 0]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  ring

/-- Formula Eq. (8) for `a₃`: $a_3 = -b_2 + b_1^2$. -/
theorem HasNonnegInvQuotCoeffs.taylorCoeffZero_three_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    taylorCoeffZero f 3 = ((-(invQuotCoeff f 2) + invQuotCoeff f 1 ^ 2 : ℝ) : ℂ) := by
  rw [taylorCoeffZero_succ_eq_neg_sum hf 1]
  have hsum : ∑ k ∈ Finset.Ico 1 3, (invQuotCoeff f k : ℂ) * taylorCoeffZero f (3 - k) =
      (invQuotCoeff f 1 : ℂ) * taylorCoeffZero f 2 +
        (invQuotCoeff f 2 : ℂ) * taylorCoeffZero f 1 := by
    have : Finset.Ico 1 3 = {1, 2} := by decide
    rw [this, Finset.sum_pair (by decide)]
  rw [hsum, hf.taylorCoeffZero_two_eq, taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  push_cast; ring

/-- Formula Eq. (8) for `a₄`: $a_4 = -b_3 + 2 b_1 b_2 - b_1^3$. -/
theorem HasNonnegInvQuotCoeffs.taylorCoeffZero_four_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    taylorCoeffZero f 4 =
      ((-(invQuotCoeff f 3) + 2 * invQuotCoeff f 1 * invQuotCoeff f 2 -
        invQuotCoeff f 1 ^ 3 : ℝ) : ℂ) := by
  rw [taylorCoeffZero_succ_eq_neg_sum hf 2]
  have hsum : ∑ k ∈ Finset.Ico 1 4, (invQuotCoeff f k : ℂ) * taylorCoeffZero f (4 - k) =
      (invQuotCoeff f 1 : ℂ) * taylorCoeffZero f 3 +
        (invQuotCoeff f 2 : ℂ) * taylorCoeffZero f 2 +
        (invQuotCoeff f 3 : ℂ) * taylorCoeffZero f 1 := by
    have : Finset.Ico 1 4 = insert 1 {2, 3} := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  rw [hsum, hf.taylorCoeffZero_three_eq, hf.taylorCoeffZero_two_eq, taylorCoeffZero_one,
    hf.isNormalizedAnalytic.deriv_zero]
  push_cast; ring

/-- Formula Eq. (8) for `a₅`: $a_5 = -b_4 + b_2^2 + 2 b_1 b_3 - 3 b_1^2 b_2 + b_1^4$. -/
theorem HasNonnegInvQuotCoeffs.taylorCoeffZero_five_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    taylorCoeffZero f 5 =
      ((-(invQuotCoeff f 4) + invQuotCoeff f 2 ^ 2 + 2 * invQuotCoeff f 1 * invQuotCoeff f 3 -
        3 * invQuotCoeff f 1 ^ 2 * invQuotCoeff f 2 + invQuotCoeff f 1 ^ 4 : ℝ) : ℂ) := by
  rw [taylorCoeffZero_succ_eq_neg_sum hf 3]
  have hsum : ∑ k ∈ Finset.Ico 1 5, (invQuotCoeff f k : ℂ) * taylorCoeffZero f (5 - k) =
      (invQuotCoeff f 1 : ℂ) * taylorCoeffZero f 4 +
        (invQuotCoeff f 2 : ℂ) * taylorCoeffZero f 3 +
        (invQuotCoeff f 3 : ℂ) * taylorCoeffZero f 2 +
        (invQuotCoeff f 4 : ℂ) * taylorCoeffZero f 1 := by
    have : Finset.Ico 1 5 = insert 1 (insert 2 {3, 4}) := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    ring
  rw [hsum, hf.taylorCoeffZero_four_eq, hf.taylorCoeffZero_three_eq, hf.taylorCoeffZero_two_eq,
    taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  push_cast; ring

/-- Formula Eq. (9) for $A_2$: $A_2 = b_1$. -/
theorem HasNonnegInvQuotCoeffs.invTaylorCoeff_two_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    invTaylorCoeff f 2 = (invQuotCoeff f 1 : ℂ) := by
  rw [hf.isNormalizedAnalytic.invTaylorCoeff_two, hf.taylorCoeffZero_two_eq]
  ring

/-- Formula Eq. (9) for $A_3$: $A_3 = b_2 + b_1^2$. -/
theorem HasNonnegInvQuotCoeffs.invTaylorCoeff_three_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    invTaylorCoeff f 3 = ((invQuotCoeff f 2 + invQuotCoeff f 1 ^ 2 : ℝ) : ℂ) := by
  rw [hf.isNormalizedAnalytic.invTaylorCoeff_three, hf.taylorCoeffZero_two_eq,
    hf.taylorCoeffZero_three_eq]
  push_cast; ring

/-- Formula Eq. (9) for $A_4$: $A_4 = b_3 + 3 b_1 b_2 + b_1^3$. -/
theorem HasNonnegInvQuotCoeffs.invTaylorCoeff_four_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    invTaylorCoeff f 4 =
      ((invQuotCoeff f 3 + 3 * invQuotCoeff f 1 * invQuotCoeff f 2 +
        invQuotCoeff f 1 ^ 3 : ℝ) : ℂ) := by
  rw [hf.isNormalizedAnalytic.invTaylorCoeff_four, hf.taylorCoeffZero_two_eq,
    hf.taylorCoeffZero_three_eq, hf.taylorCoeffZero_four_eq]
  push_cast; ring

/-- Formula for $A_5$: $A_5 = b_4 + 4 b_1 b_3 + 2 b_2^2 + 6 b_1^2 b_2 + b_1^4$. -/
theorem HasNonnegInvQuotCoeffs.invTaylorCoeff_five_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    invTaylorCoeff f 5 =
      ((invQuotCoeff f 4 + 4 * invQuotCoeff f 1 * invQuotCoeff f 3 +
        2 * invQuotCoeff f 2 ^ 2 + 6 * invQuotCoeff f 1 ^ 2 * invQuotCoeff f 2 +
        invQuotCoeff f 1 ^ 4 : ℝ) : ℂ) := by
  rw [hf.isNormalizedAnalytic.invTaylorCoeff_five, hf.taylorCoeffZero_two_eq,
    hf.taylorCoeffZero_three_eq, hf.taylorCoeffZero_four_eq, hf.taylorCoeffZero_five_eq]
  push_cast; ring

/-- Formula Eq. (13) for $\Gamma_1$: $\Gamma_1 = \frac{1}{2} b_1$. -/
theorem HasNonnegInvQuotCoeffs.invLogCoeff_one_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    invLogCoeff f 1 = ((invQuotCoeff f 1 / 2 : ℝ) : ℂ) := by
  rw [hf.isNormalizedAnalytic.invLogCoeff_one_eq_taylorCoeffZero, hf.taylorCoeffZero_two_eq]
  push_cast; ring

/-- Formula Eq. (13) for $\Gamma_2$: $\Gamma_2 = \frac{1}{2}(b_2 + \frac{1}{2} b_1^2)$. -/
theorem HasNonnegInvQuotCoeffs.invLogCoeff_two_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    invLogCoeff f 2 =
      (((invQuotCoeff f 2 + invQuotCoeff f 1 ^ 2 / 2) / 2 : ℝ) : ℂ) := by
  rw [hf.isNormalizedAnalytic.invLogCoeff_two_eq_taylorCoeffZero, hf.taylorCoeffZero_two_eq,
    hf.taylorCoeffZero_three_eq]
  push_cast; ring

/-- Formula Eq. (13) for $\Gamma_3$:
$\Gamma_3 = \frac{1}{2}(b_3 + 2 b_1 b_2 + \frac{1}{3} b_1^3)$. -/
theorem HasNonnegInvQuotCoeffs.invLogCoeff_three_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    invLogCoeff f 3 =
      (((invQuotCoeff f 3 + 2 * invQuotCoeff f 1 * invQuotCoeff f 2 +
        invQuotCoeff f 1 ^ 3 / 3) / 2 : ℝ) : ℂ) := by
  rw [hf.isNormalizedAnalytic.invLogCoeff_three, hf.taylorCoeffZero_two_eq,
    hf.taylorCoeffZero_three_eq, hf.taylorCoeffZero_four_eq]
  push_cast; ring

/-- Formula Eq. (14) for $H_2(2)(f)$: $H_2(2)(f) = b_1 b_3 - b_2^2$. -/
theorem HasNonnegInvQuotCoeffs.taylorHankelDet_two_two_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    taylorHankelDet f 2 2 =
      ((invQuotCoeff f 1 * invQuotCoeff f 3 - invQuotCoeff f 2 ^ 2 : ℝ) : ℂ) := by
  rw [taylorHankelDet_def, coeffHankelDet_two, hf.taylorCoeffZero_two_eq,
    hf.taylorCoeffZero_three_eq, hf.taylorCoeffZero_four_eq]
  push_cast; ring

/-- Formula Eq. (14) for $H_3(1)(f)$: $H_3(1)(f) = b_2 b_4 - b_3^2$. -/
theorem HasNonnegInvQuotCoeffs.taylorHankelDet_three_one_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    taylorHankelDet f 3 1 =
      ((invQuotCoeff f 2 * invQuotCoeff f 4 - invQuotCoeff f 3 ^ 2 : ℝ) : ℂ) := by
  rw [taylorHankelDet_three_one_of_normalized hf.isNormalizedAnalytic.deriv_zero,
    hf.taylorCoeffZero_two_eq, hf.taylorCoeffZero_three_eq, hf.taylorCoeffZero_four_eq,
    hf.taylorCoeffZero_five_eq]
  push_cast; ring

/-- Formula (`main.tex:576`) for $H_2(2)(f^{-1})$:
$H_2(2)(f^{-1}) = b_1 b_3 + b_1^2 b_2 - b_2^2$. -/
theorem HasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_two_two_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    taylorHankelDet (localInvZero f) 2 2 =
      ((invQuotCoeff f 1 * invQuotCoeff f 3 + invQuotCoeff f 1 ^ 2 * invQuotCoeff f 2 -
        invQuotCoeff f 2 ^ 2 : ℝ) : ℂ) := by
  rw [taylorHankelDet_def, coeffHankelDet_two, ← invTaylorCoeff_def, ← invTaylorCoeff_def,
    ← invTaylorCoeff_def, hf.invTaylorCoeff_two_eq, hf.invTaylorCoeff_three_eq,
    hf.invTaylorCoeff_four_eq]
  push_cast; ring

/-- Formula (`main.tex:587`) for $H_3(1)(f^{-1})$:
$H_3(1)(f^{-1}) = b_2 b_4 - b_3^2 + b_2^3$. -/
theorem HasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_three_one_eq {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    taylorHankelDet (localInvZero f) 3 1 =
      ((invQuotCoeff f 2 * invQuotCoeff f 4 - invQuotCoeff f 3 ^ 2 +
        invQuotCoeff f 2 ^ 3 : ℝ) : ℂ) := by
  rw [hf.isNormalizedAnalytic.taylorHankelDet_localInvZero_three_one, hf.invTaylorCoeff_two_eq,
    hf.invTaylorCoeff_three_eq, hf.invTaylorCoeff_four_eq, hf.invTaylorCoeff_five_eq]
  push_cast; ring

end CoeffFormulas

/-! ### Lemma 1 inequalities (Eq. (11)) and $b_1$ bounds -/

section TailAndB1Bounds

/-- Weighted series summability for `IsClassUPlus lam`. -/
theorem IsClassUPlus.summable_weighted {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2)) :=
  ((lemma_one_iff hlam hf.hasNonnegInvQuotCoeffs).mp hf).1

/-- Weighted series bound `∑ (n + 1) b_{n+2} ≤ lam` for `IsClassUPlus lam`. -/
theorem IsClassUPlus.tsum_weighted_le {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2)) ≤ lam :=
  ((lemma_one_iff hlam hf.hasNonnegInvQuotCoeffs).mp hf).2

/-- Unweighted tail summability `Summable (fun n ↦ invQuotCoeff f (n + 2))` for
`IsClassUPlus lam`. -/
theorem IsClassUPlus.summable_invQuotCoeff_two_add {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    Summable (fun n : ℕ ↦ invQuotCoeff f (n + 2)) := by
  refine (hf.summable_weighted hlam).of_nonneg_of_le
    (fun n ↦ hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg _) (fun n ↦ ?_)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact le_mul_of_one_le_left (hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg _) hn

/-- Tail summability `Summable (fun n ↦ invQuotCoeff f (n + 4))` for `IsClassUPlus lam`. -/
theorem IsClassUPlus.summable_tail_four {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    Summable (fun n : ℕ ↦ invQuotCoeff f (n + 4)) :=
  (summable_nat_add_iff 2).mpr (hf.summable_invQuotCoeff_two_add hlam)

/-- Bound Eq. (11): $b_2 + 2 b_3 + 3 b_4 \le \lambda$. -/
theorem IsClassUPlus.b2_add_two_b3_add_three_b4_le {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    invQuotCoeff f 2 + 2 * invQuotCoeff f 3 + 3 * invQuotCoeff f 4 ≤ lam := by
  have hs := hf.summable_weighted hlam
  have hsum := hs.sum_le_tsum (Finset.range 3) (fun n _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg _))
  have hle := hsum.trans (hf.tsum_weighted_le hlam)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle
  norm_num at hle
  linarith

/-- Bound Eq. (11): $b_2 + 2 b_3 \le \lambda$. -/
theorem IsClassUPlus.b2_add_two_b3_le {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    invQuotCoeff f 2 + 2 * invQuotCoeff f 3 ≤ lam := by
  have hb4 := hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg 4
  linarith [hf.b2_add_two_b3_add_three_b4_le hlam]

/-- Bound Eq. (11): $b_2 \le \lambda$. -/
theorem IsClassUPlus.b2_le {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    invQuotCoeff f 2 ≤ lam := by
  have hb3 := hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg 3
  linarith [hf.b2_add_two_b3_le hlam]

/-- Bound Eq. (11): $b_3 \le \lambda / 2$. -/
theorem IsClassUPlus.b3_le {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    invQuotCoeff f 3 ≤ lam / 2 := by
  have hb2 := hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg 2
  linarith [hf.b2_add_two_b3_le hlam]

/-- Tail bound $b_2 + 2 b_3 + 3 \sum_{n=4}^\infty b_n \le \lambda$. -/
theorem IsClassUPlus.b2_add_two_b3_add_three_tsum_tail_four_le {lam : ℝ} (hlam : 0 < lam)
    {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    invQuotCoeff f 2 + 2 * invQuotCoeff f 3 + 3 * ∑' n : ℕ, invQuotCoeff f (n + 4) ≤ lam := by
  have hs := hf.summable_weighted hlam
  have hsplit := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  have htsum_tail : 3 * ∑' n : ℕ, invQuotCoeff f (n + 4) ≤
      ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℕ) : ℝ) * invQuotCoeff f ((n + 2) + 2) := by
    rw [← tsum_mul_left]
    refine (hf.summable_tail_four hlam |>.mul_left 3).tsum_le_tsum (fun n ↦ ?_)
      ((summable_nat_add_iff 2).mpr hs)
    have hn : (3 : ℝ) ≤ (((n + 2 : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 2 + 1)
    exact mul_le_mul_of_nonneg_right hn (hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg _)
  have hle := hf.tsum_weighted_le hlam
  rw [← hsplit] at hle
  push_cast at hsplit htsum_tail hle
  norm_num at hle
  linarith

/-- Total unweighted tail bound $\sum_{n=2}^\infty b_n \le \lambda$. -/
theorem IsClassUPlus.tsum_invQuotCoeff_two_add_le {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    (∑' n : ℕ, invQuotCoeff f (n + 2)) ≤ lam := by
  refine (hf.summable_invQuotCoeff_two_add hlam).tsum_le_tsum (fun n ↦ ?_)
    (hf.summable_weighted hlam) |>.trans (hf.tsum_weighted_le hlam)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact le_mul_of_one_le_left (hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg _) hn

private lemma hasNonnegInvQuotCoeffs_invQuotFun_pos_on_neg_Ico {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < (invQuotFun f ((-r : ℝ) : ℂ)).re := by
  let g : ℝ → ℝ := fun t ↦ (invQuotFun f ((-t : ℝ) : ℂ)).re
  have hg_cont : ContinuousOn g (Set.Icc 0 r) := by
    have hc : ContinuousOn (invQuotFun f) (Metric.ball 0 1) :=
      hf.differentiableOn_invQuotFun.continuousOn
    have hsub : MapsTo (fun t : ℝ ↦ ((-t : ℝ) : ℂ)) (Set.Icc 0 r) (Metric.ball 0 1) :=
      fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1]
        exact ht.2.trans_lt hr.2
    exact continuous_re.continuousOn.comp
      (hc.comp (continuous_ofReal.comp continuous_neg).continuousOn hsub) (mapsTo_univ _ _)
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) r, g t ≠ 0 := fun t ht hgt ↦ by
    have htabs : |-t| < 1 := by
      rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2.trans_lt hr.2
    have him0 : (invQuotFun f ((-t : ℝ) : ℂ)).im = 0 :=
      hf.invQuotFun_im_eq_zero_of_real htabs
    have hval0 : invQuotFun f ((-t : ℝ) : ℂ) = 0 := Complex.ext hgt him0
    have hball : ((-t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact htabs
    rw [invQuotFun_apply, inv_eq_zero] at hval0
    exact hf.dslope_ne_zero hball hval0
  have hg0 : g 0 = 1 := by
    dsimp [g]
    rw [neg_zero, ofReal_zero, invQuotFun_zero hf.isNormalizedAnalytic, one_re]
  by_contra hle
  push Not at hle
  have hlt0 : g r < 0 := lt_of_le_of_ne hle (hg_ne r (right_mem_Icc.mpr hr.1))
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hr.1 hg_cont ⟨hlt0.le, hg0 ▸ zero_le_one⟩
  exact hg_ne t ht hgt

/-- Sharp alternating-tail upper bound on $b_1$:
$b_1 \le 1 + b_2 - b_3 + \sum_{n=4}^\infty b_n$. -/
theorem IsClassUPlus.b1_le_one_add_alternating_tail {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    invQuotCoeff f 1 ≤
      1 + invQuotCoeff f 2 - invQuotCoeff f 3 + ∑' n : ℕ, invQuotCoeff f (n + 4) := by
  have hbd : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 →
      invQuotCoeff f 1 * r ≤
        1 + invQuotCoeff f 2 * r ^ 2 - invQuotCoeff f 3 * r ^ 3 +
          ∑' n : ℕ, invQuotCoeff f (n + 4) := by
    intro r hr
    have hpos := hasNonnegInvQuotCoeffs_invQuotFun_pos_on_neg_Ico hf.hasNonnegInvQuotCoeffs hr
    have hz : ((-r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr.1]
      exact hr.2
    have hsum_re : HasSum (fun n : ℕ ↦ invQuotCoeff f n * (-r) ^ n)
        (invQuotFun f ((-r : ℝ) : ℂ)).re := by
      have hs := Complex.reCLM.hasSum (hf.hasNonnegInvQuotCoeffs.hasSum_invQuotFun hz)
      refine hs.congr_fun fun n ↦ ?_
      simp only [Complex.reCLM_apply]
      norm_cast
    have hsplit := (hasSum_nat_add_iff' 4).mpr hsum_re
    have h0 : invQuotCoeff f 0 = 1 :=
      invQuotCoeff_zero hf.hasNonnegInvQuotCoeffs.isNormalizedAnalytic
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0,
      pow_zero, mul_one] at hsplit
    have htail_le : (∑' n : ℕ, invQuotCoeff f (n + 4) * (-r) ^ (n + 4)) ≤
        ∑' n : ℕ, invQuotCoeff f (n + 4) := by
      have hs_nr : Summable (fun n : ℕ ↦ invQuotCoeff f (n + 4) * (-r) ^ (n + 4)) :=
        hsplit.summable
      refine hs_nr.tsum_le_tsum (fun n ↦ ?_) (hf.summable_tail_four hlam)
      have hpow_le : (-r) ^ (n + 4) ≤ 1 := by
        calc (-r) ^ (n + 4) ≤ |(-r) ^ (n + 4)| := le_abs_self _
          _ = r ^ (n + 4) := by rw [abs_pow, abs_neg, abs_of_nonneg hr.1]
          _ ≤ 1 := pow_le_one₀ hr.1 hr.2.le
      exact mul_le_of_le_one_right (hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg _) hpow_le
    have heq : (invQuotFun f ((-r : ℝ) : ℂ)).re -
        (1 - invQuotCoeff f 1 * r + invQuotCoeff f 2 * r ^ 2 -
          invQuotCoeff f 3 * r ^ 3) =
        ∑' n : ℕ, invQuotCoeff f (n + 4) * (-r) ^ (n + 4) := by
      convert hsplit.tsum_eq.symm using 2; ring
    linarith
  have htend_l : Tendsto (fun r : ℝ ↦ invQuotCoeff f 1 * r) (𝓝[<] (1 : ℝ))
      (𝓝 (invQuotCoeff f 1)) := by
    have hc : Continuous (fun r : ℝ ↦ invQuotCoeff f 1 * r) := by fun_prop
    simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have htend_r : Tendsto
      (fun r : ℝ ↦ 1 + invQuotCoeff f 2 * r ^ 2 - invQuotCoeff f 3 * r ^ 3 +
        ∑' n : ℕ, invQuotCoeff f (n + 4))
      (𝓝[<] (1 : ℝ))
      (𝓝 (1 + invQuotCoeff f 2 - invQuotCoeff f 3 + ∑' n : ℕ, invQuotCoeff f (n + 4))) := by
    have hc : Continuous (fun r : ℝ ↦
        1 + invQuotCoeff f 2 * r ^ 2 - invQuotCoeff f 3 * r ^ 3 +
          ∑' n : ℕ, invQuotCoeff f (n + 4)) := by fun_prop
    simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto htend_l htend_r ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact hbd r hr

/-- Linear upper bound on $b_1$ in terms of $b_2, b_3, \lambda$:
$b_1 \le 1 + \frac{\lambda + 2 b_2 - 5 b_3}{3}$. -/
theorem IsClassUPlus.b1_le_one_add_b2_sub_b3_bound {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    invQuotCoeff f 1 ≤
      1 + (lam + 2 * invQuotCoeff f 2 - 5 * invQuotCoeff f 3) / 3 := by
  have h1 := hf.b1_le_one_add_alternating_tail hlam
  have h2 := hf.b2_add_two_b3_add_three_tsum_tail_four_le hlam
  linarith

/-- Upper bound $b_1 \le 1 + \frac{\lambda + b_2}{2}$. -/
theorem IsClassUPlus.b1_le_one_add_half_sum {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    invQuotCoeff f 1 ≤ 1 + (lam + invQuotCoeff f 2) / 2 := by
  have hb3 := hf.hasNonnegInvQuotCoeffs.invQuotCoeff_nonneg 3
  have h := hf.b1_le_one_add_b2_sub_b3_bound hlam
  have hb2 := hf.b2_le hlam
  nlinarith [hf.b2_add_two_b3_le hlam]

/-- Upper bound $b_1 \le 1 + \lambda$ for all `f ∈ IsClassUPlus lam`. -/
theorem IsClassUPlus.b1_le_one_add_lam {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    invQuotCoeff f 1 ≤ 1 + lam := by
  linarith [hf.b1_le_one_add_half_sum hlam, hf.b2_le hlam]

end TailAndB1Bounds

/-! ### Polynomial inverse-quotient builders, `extremalFun`, and Silverman class -/

section WitnessBuilders

/-- The degree-$\le 4$ reciprocal polynomial family
$z \mapsto z / (1 + c_1 z + c_2 z^2 + c_3 z^3 + c_4 z^4)$. -/
noncomputable def invQuotPoly4 (c₁ c₂ c₃ c₄ : ℝ) (z : ℂ) : ℂ :=
  z / (1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4)

/-- Definitional formula for `invQuotPoly4`. -/
theorem invQuotPoly4_def (c₁ c₂ c₃ c₄ : ℝ) :
    invQuotPoly4 c₁ c₂ c₃ c₄ = fun z : ℂ ↦
      z / (1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4) := by
  ext z; rw [invQuotPoly4]

/-- Pointwise evaluation formula for `invQuotPoly4`. -/
@[simp, grind =]
theorem invQuotPoly4_apply (c₁ c₂ c₃ c₄ : ℝ) (z : ℂ) :
    invQuotPoly4 c₁ c₂ c₃ c₄ z =
      z / (1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4) := by
  rw [invQuotPoly4]

private noncomputable def poly4Seq (c₁ c₂ c₃ c₄ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c₁
  | 2 => c₂
  | 3 => c₃
  | 4 => c₄
  | _ + 5 => 0

private lemma hasDerivAt_poly4 (c₁ c₂ c₃ c₄ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3 + c₄ * w ^ 4)
      (c₁ + 2 * c₂ * z + 3 * c₃ * z ^ 2 + 4 * c₄ * z ^ 3) z := by
  have h1 := hasDerivAt_const z (1 : ℂ)
  have hw1 := (hasDerivAt_id' z).const_mul c₁
  have hw2 := ((hasDerivAt_id' z).pow 2).const_mul c₂
  have hw3 := ((hasDerivAt_id' z).pow 3).const_mul c₃
  have hw4 := ((hasDerivAt_id' z).pow 4).const_mul c₄
  exact ((((h1.add hw1).add hw2).add hw3).add hw4).congr_deriv (by simp; ring)

private lemma isNormalizedAnalytic_invQuotPoly4 {c₁ c₂ c₃ c₄ : ℝ}
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4 ≠ 0) :
    IsNormalizedAnalytic (invQuotPoly4 c₁ c₂ c₃ c₄) := by
  let P : ℂ → ℂ := fun z ↦
    1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4
  have hP_diff : Differentiable ℂ P := fun z ↦ (hasDerivAt_poly4 _ _ _ _ z).differentiableAt
  rw [isNormalizedAnalytic_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [invQuotPoly4_def]
    exact differentiableOn_id.div hP_diff.differentiableOn hne
  · simp [invQuotPoly4_apply]
  · have hd : HasDerivAt (invQuotPoly4 c₁ c₂ c₃ c₄) 1 0 := by
      rw [invQuotPoly4_def]
      refine ((hasDerivAt_id' (0 : ℂ)).fun_div (hasDerivAt_poly4 _ _ _ _ 0)
        (by simp)).congr_deriv ?_
      simp
    exact hd.deriv

private lemma dslope_invQuotPoly4_eq {c₁ c₂ c₃ c₄ : ℝ}
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4 ≠ 0)
    {z : ℂ} (_hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (invQuotPoly4 c₁ c₂ c₃ c₄) 0 z =
      (1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4)⁻¹ := by
  have hfA := isNormalizedAnalytic_invQuotPoly4 hne
  by_cases hz0 : z = 0
  · subst hz0; rw [hfA.dslope_zero]; simp
  · rw [hfA.dslope_eq_div hz0, invQuotPoly4_apply, div_div_cancel_left₀ hz0]

private lemma hasSum_poly4Seq {c₁ c₂ c₃ c₄ : ℝ} (z : ℂ) :
    HasSum (fun n : ℕ ↦ (poly4Seq c₁ c₂ c₃ c₄ n : ℂ) * z ^ n)
      (1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4) := by
  have hs : HasSum (fun n : ℕ ↦ (poly4Seq c₁ c₂ c₃ c₄ n : ℂ) * z ^ n)
      (∑ i ∈ Finset.range 5, (poly4Seq c₁ c₂ c₃ c₄ i : ℂ) * z ^ i) := by
    refine (hasSum_nat_add_iff' 5).mp ?_
    rw [sub_self]
    convert (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0) using 1
    ext n; simp [poly4Seq]
  refine hs.trans_eq ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, poly4Seq, ofReal_one,
    pow_zero, one_mul, pow_one]

/-- The degree-$\le 4$ reciprocal polynomial `invQuotPoly4 c₁ c₂ c₃ c₄` satisfies Eq. (2)
(`HasNonnegInvQuotCoeffs`) whenever `cᵢ ≥ 0` and its denominator is nonvanishing on the unit
disc. -/
theorem hasNonnegInvQuotCoeffs_invQuotPoly4 {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4 ≠ 0) :
    HasNonnegInvQuotCoeffs (invQuotPoly4 c₁ c₂ c₃ c₄) := by
  rw [hasNonnegInvQuotCoeffs_iff_exists_hasSum]
  refine ⟨isNormalizedAnalytic_invQuotPoly4 hne, fun z hz ↦ ?_,
    poly4Seq c₁ c₂ c₃ c₄, rfl, fun n ↦ ?_, fun z hz ↦ ?_⟩
  · rw [dslope_invQuotPoly4_eq hne hz]
    exact inv_ne_zero (hne z hz)
  · rcases n with _ | _ | _ | _ | _ | k <;> simp [poly4Seq, hc₁, hc₂, hc₃, hc₄]
  · rw [invQuotFun_apply, dslope_invQuotPoly4_eq hne hz, inv_inv]
    exact hasSum_poly4Seq z

/-- Exact inverse-quotient coefficients `invQuotCoeff` for `invQuotPoly4`. -/
theorem invQuotCoeff_invQuotPoly4 {c₁ c₂ c₃ c₄ : ℝ}
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4 ≠ 0) :
    invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) 1 = c₁ ∧
      invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) 2 = c₂ ∧
      invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) 3 = c₃ ∧
      invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) 4 = c₄ ∧
      ∀ n : ℕ, 5 ≤ n → invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) n = 0 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (poly4Seq c₁ c₂ c₃ c₄ n : ℂ) * z ^ n)
        (invQuotFun (invQuotPoly4 c₁ c₂ c₃ c₄) z) := fun z hz ↦ by
    rw [invQuotFun_apply, dslope_invQuotPoly4_eq hne hz, inv_inv]
    exact hasSum_poly4Seq z
  have hcoeff : ∀ n : ℕ, invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) n = poly4Seq c₁ c₂ c₃ c₄ n := by
    intro n
    rw [invQuotCoeff_def, taylorCoeffZero_eq_of_hasSum_on_ball hsum n, ofReal_re]
  refine ⟨hcoeff 1, hcoeff 2, hcoeff 3, hcoeff 4, fun n hn ↦ ?_⟩
  rw [hcoeff n]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Construction of witnesses in `IsClassUPlus lam` from `invQuotPoly4` whenever `cᵢ ≥ 0`,
`c₂ + 2 c₃ + 3 c₄ ≤ lam`, and the denominator is nonvanishing on `Metric.ball 0 1`. -/
theorem isClassUPlus_invQuotPoly4 {lam c₁ c₂ c₃ c₄ : ℝ} (hlam : 0 < lam)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hsum : c₂ + 2 * c₃ + 3 * c₄ ≤ lam)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4 ≠ 0) :
    IsClassUPlus lam (invQuotPoly4 c₁ c₂ c₃ c₄) := by
  have hfP := hasNonnegInvQuotCoeffs_invQuotPoly4 hc₁ hc₂ hc₃ hc₄ hne
  obtain ⟨h1, h2, h3, h4, h5⟩ := invQuotCoeff_invQuotPoly4 hne
  rw [lemma_one_iff hlam hfP]
  let g : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) (n + 2)
  have hg : HasSum g (∑ i ∈ Finset.range 3, g i) := by
    refine (hasSum_nat_add_iff' 3).mp ?_
    rw [sub_self]
    convert (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0) using 1
    ext n; simp [g, h5 (n + 3 + 2) (by omega)]
  have hsum_val : ∑ n ∈ Finset.range 3, g n = c₂ + 2 * c₃ + 3 * c₄ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g, h2, h3, h4]
    norm_num
  rw [hsum_val] at hg
  exact ⟨hg.summable, hg.tsum_eq.le.trans hsum⟩

/-- Nonvanishing on the unit disc of $1 + c z + z^2$ for $0 \le c < 2$. -/
theorem one_add_mul_add_sq_ne_zero_of_lt_two {c : ℝ} (_hc0 : 0 ≤ c) (hc2 : c < 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (c : ℂ) * z + z ^ 2 ≠ 0 := by
  intro hzero
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz0 : z ≠ 0 := by
    rintro rfl; norm_num at hzero
  have hsum_eq : z + z⁻¹ = -(c : ℂ) := by
    have h1 : (1 + (c : ℂ) * z + z ^ 2) / z = 0 := by rw [hzero, zero_div]
    have h2 : z + z⁻¹ + (c : ℂ) = 0 := by
      have : (1 + (c : ℂ) * z + z ^ 2) / z = z + z⁻¹ + (c : ℂ) := by
        field_simp [hz0]; ring
      rwa [this] at h1
    exact eq_neg_of_add_eq_zero_left h2
  have him_zero : (z + z⁻¹).im = 0 := by
    rw [hsum_eq, neg_im, ofReal_im, neg_zero]
  have hz_im : z.im = 0 := by
    have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have hns_lt : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have him_eq : z.im * (1 - (Complex.normSq z)⁻¹) = 0 := by
      calc z.im * (1 - (Complex.normSq z)⁻¹)
          = (z + z⁻¹).im := by rw [add_im, Complex.inv_im]; ring
        _ = 0 := him_zero
    have hfac : 1 - (Complex.normSq z)⁻¹ ≠ 0 := by
      have : 1 < (Complex.normSq z)⁻¹ := one_lt_inv_iff₀.mpr ⟨hns_pos, hns_lt⟩
      linarith
    exact (mul_eq_zero.mp him_eq).resolve_right hfac
  have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz_im])
  rw [hz_re] at hzero
  have hreal : 1 + c * z.re + z.re ^ 2 = 0 := by
    have : ((1 + c * z.re + z.re ^ 2 : ℝ) : ℂ) = 0 := by
      simpa using hzero
    exact ofReal_eq_zero.mp this
  have hsq : c ^ 2 < 4 := by nlinarith
  nlinarith [sq_nonneg (2 * z.re + c)]

private lemma extremalFun_denom_ne_zero {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + ((1 + lam : ℝ) : ℂ) * z + (lam : ℂ) * z ^ 2 +
      ((0 : ℝ) : ℂ) * z ^ 3 + ((0 : ℝ) : ℂ) * z ^ 4 ≠ 0 := by
  have hfac : 1 + ((1 + lam : ℝ) : ℂ) * z + (lam : ℂ) * z ^ 2 +
      ((0 : ℝ) : ℂ) * z ^ 3 + ((0 : ℝ) : ℂ) * z ^ 4 = (1 + z) * (1 + (lam : ℂ) * z) := by
    push_cast; ring
  rw [hfac]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : 1 + z ≠ 0 := by
    intro h; have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [hz1, norm_neg, norm_one] at hz_lt; exact lt_irrefl _ hz_lt
  have h2 : 1 + (lam : ℂ) * z ≠ 0 := by
    intro h
    have hnorm : ‖(lam : ℂ) * z‖ = 1 := by
      have : (lam : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0] at hnorm
    have : lam * ‖z‖ < 1 := by nlinarith [norm_nonneg z]
    linarith
  exact mul_ne_zero h1 h2

/-- Membership of the extremal family `extremalFun lam` (Eq. (4)) in `IsClassUPlus lam`
for `0 < lam ≤ 1`, together with its inverse-quotient coefficients. -/
theorem isClassUPlus_extremalFun {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsClassUPlus lam (extremalFun lam) := by
  have heq : extremalFun lam = invQuotPoly4 (1 + lam) lam 0 0 := by
    ext z; rw [extremalFun_apply, invQuotPoly4_apply]; push_cast; ring
  rw [heq]
  exact isClassUPlus_invQuotPoly4 hlam0 (by linarith) hlam0.le le_rfl le_rfl (by linarith)
    fun _ hz ↦ extremalFun_denom_ne_zero hlam0.le hlam1 hz

/-- Inverse-quotient coefficients of `extremalFun lam` (Eq. (4)). -/
theorem invQuotCoeff_extremalFun {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    invQuotCoeff (extremalFun lam) 1 = 1 + lam ∧
      invQuotCoeff (extremalFun lam) 2 = lam ∧
      invQuotCoeff (extremalFun lam) 3 = 0 ∧
      invQuotCoeff (extremalFun lam) 4 = 0 := by
  have heq : extremalFun lam = invQuotPoly4 (1 + lam) lam 0 0 := by
    ext z; rw [extremalFun_apply, invQuotPoly4_apply]; push_cast; ring
  rw [heq]
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    invQuotCoeff_invQuotPoly4 (fun _ hz ↦ extremalFun_denom_ne_zero hlam0.le hlam1 hz)
  exact ⟨h1, h2, h3, h4⟩

/-- The negative Koebe function $k(z) = z / (1 + z)^2$ lies in $\mathcal{S}^+$ (`main.tex:184`). -/
theorem isSchlichtPlus_negKoebe : IsSchlichtPlus (fun z : ℂ ↦ z / (1 + z) ^ 2) := by
  have heq : (fun z : ℂ ↦ z / (1 + z) ^ 2) = extremalFun 1 := by
    ext z; rw [extremalFun_apply]; push_cast; ring
  rw [heq]
  exact (isClassUPlus_extremalFun one_pos le_rfl).isSchlichtPlus le_rfl

/-- The Silverman class of univalent functions with real nonpositive Taylor coefficients
$a_n \le 0$ ($n \ge 2$) is a subclass of $\mathcal{S}^+$ (`main.tex:182–184`). -/
theorem isSchlichtPlus_of_silverman {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hneg : ∀ n : ℕ, 2 ≤ n →
      (taylorCoeffZero f n).im = 0 ∧ (taylorCoeffZero f n).re ≤ 0) :
    IsSchlichtPlus f := by
  have hfA := hf.isNormalizedAnalytic
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; exact one_ne_zero
    · rw [hfA.dslope_eq_div hz0]
      refine div_ne_zero (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) ?_)) hz0
      rw [hfz, hfA.map_zero]
  have hq_diff : DifferentiableOn ℂ (invQuotFun f) (Metric.ball 0 1) :=
    differentiableOn_invQuotFun hfA hne
  have hp_an : AnalyticAt ℂ (dslope f 0) 0 :=
    hfA.differentiableOn_dslope.analyticAt (ball_mem_nhds 0 one_pos)
  have hq_an : AnalyticAt ℂ (invQuotFun f) 0 :=
    hq_diff.analyticAt (ball_mem_nhds 0 one_pos)
  have hmul : (fun z ↦ dslope f 0 z * invQuotFun f z) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ (1 : ℂ)) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      dsimp only
      rw [invQuotFun_apply, mul_inv_cancel₀ (hne w hw)]
  have hsign : ∀ n : ℕ, (taylorCoeffZero (invQuotFun f) n).im = 0 ∧
      0 ≤ (taylorCoeffZero (invQuotFun f) n).re := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · rw [taylorCoeffZero_zero, invQuotFun_zero hfA, one_im, one_re]
        exact ⟨rfl, zero_le_one⟩
      · have heq := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hp_an hq_an
          hfA.dslope_zero hmul (m + 1)
        have hconst : taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) (m + 1) = 0 := by
          rw [taylorCoeffZero_def, iteratedDeriv_const]; simp
        rw [hconst, zero_sub] at heq
        have him_k : ∀ k : ℕ, -((taylorCoeffZero (dslope f 0) k *
              taylorCoeffZero (invQuotFun f) (m + 1 - k)).im) =
            (-(taylorCoeffZero f (k + 1)) * taylorCoeffZero (invQuotFun f) (m + 1 - k)).im := by
          intro k
          rw [← neg_im, ← neg_mul, ← taylorCoeffZero_id_mul hp_an k,
            show (fun z ↦ z * dslope f 0 z) = f from (funext hfA.eq_mul_dslope).symm]
        have hre_k : ∀ k : ℕ, -((taylorCoeffZero (dslope f 0) k *
              taylorCoeffZero (invQuotFun f) (m + 1 - k)).re) =
            (-(taylorCoeffZero f (k + 1)) * taylorCoeffZero (invQuotFun f) (m + 1 - k)).re := by
          intro k
          rw [← neg_re, ← neg_mul, ← taylorCoeffZero_id_mul hp_an k,
            show (fun z ↦ z * dslope f 0 z) = f from (funext hfA.eq_mul_dslope).symm]
        have hsum_im : (taylorCoeffZero (invQuotFun f) (m + 1)).im =
            ∑ k ∈ Finset.Ico 1 (m + 2),
              (-(taylorCoeffZero f (k + 1)) *
                taylorCoeffZero (invQuotFun f) (m + 1 - k)).im := by
          rw [heq, neg_im, Complex.im_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ him_k k
        have hsum_re : (taylorCoeffZero (invQuotFun f) (m + 1)).re =
            ∑ k ∈ Finset.Ico 1 (m + 2),
              (-(taylorCoeffZero f (k + 1)) *
                taylorCoeffZero (invQuotFun f) (m + 1 - k)).re := by
          rw [heq, neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ hre_k k
        constructor
        · rw [hsum_im]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk2 : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
          have hfa := hneg (k + 1) (by omega)
          have ihb := ih (m + 1 - k) (by omega)
          simp [mul_im, hfa.1, ihb.1]
        · rw [hsum_re]
          refine Finset.sum_nonneg fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk2 : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
          have hfa := hneg (k + 1) (by omega)
          have ihb := ih (m + 1 - k) (by omega)
          simp only [mul_re, neg_re, neg_im, hfa.1, ihb.1, neg_zero, mul_zero, sub_zero]
          exact mul_nonneg (neg_nonneg.mpr hfa.2) ihb.2
  exact isSchlichtPlus_iff.mpr ⟨hf, hasNonnegInvQuotCoeffs_iff.mpr
    ⟨hfA, hne, fun n _ ↦ hsign n⟩⟩

end WitnessBuilders

end Papers.arxiv_2112_15449
