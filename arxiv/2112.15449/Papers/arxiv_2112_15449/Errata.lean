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

public import Papers.arxiv_2112_15449.Hankel
public import Papers.arxiv_2112_15449.InitialCoeffs

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff

/-!
# Compiled-Source Discrepancy Counterexamples and Sharp Repairs

This module formalizes genuine-carrier counterexamples and sharp repairs for the mathematical
discrepancies found in `main.tex` (`arXiv:2112.15449`):

1. **Definition of $\mathcal{U}(\lambda)$ (`main.tex:188`)**: the introductory text writes
   $0 \le \lambda < 1$ while defining $\mathcal{U} \equiv \mathcal{U}(1)$ (`main.tex:192`) and
   assuming $0 < \lambda \le 1$ in all theorems; at $\lambda = 0$, $\mathcal{U}(0)$ is empty.
2. **Theorem A (`main.tex:236`)**: the lower bound $-9/4 \le a_5$ is claimed to be sharp in
   $\mathcal{S}^+$, whereas every $f \in \mathcal{S}^+$ satisfies $-5/4 \le a_5$
   (`theorem_A_a5_ge_neg_five_fourths`), attained by $z/(1 + \sqrt{3/2}\,z + z^2)$
   (`theorem_A_sharp`).
3. **Coefficient conjecture (`main.tex:412`)**: the display writes
   $(1 - \lambda^n)/(1 - \lambda) = 1 + \lambda + \cdots + \lambda^n$, which contains an extra
   $\lambda^n$ term and should end at $\lambda^{n-1}$ (`UPlusCoeffConjecture`), matching the exact
   coefficients of `extremalFun lam` (`\eqref{e5}`).
4. **Theorem 3(i) upper bound (`main.tex:510`)**: $H_2(2)(f) \le (1 - \lambda/2)(\lambda/2)$
   fails for every $1/2 < \lambda \le 1$; the sharp upper bound on $(1/2, 1]$ is
   $(1 + 10\lambda - 3\lambda^2)/28$, attained by
   $z / (1 + \frac{11-\lambda}{14}z + \frac{2\lambda-1}{7}z^2 + \frac{5\lambda+1}{14}z^3)$.
5. **Theorem 4(ii) upper bound (`main.tex:569`)**: $H_3(1)(f^{-1}) \le \lambda^3$ fails for
   every $0 < \lambda < 1/9$; the sharp upper bound on $(0, 1/9)$ is
   $(2(1 - 9\lambda)^{3/2} + 27\lambda - 2)/729$, attained by
   $z / (1 + b_2^* z^2 + \frac{\lambda - b_2^*}{3} z^4)$ with
   $b_2^* = (1 - \sqrt{1 - 9\lambda})/9$ (see also `not_isClassUPlus_invQuot_cube` in
   `Hankel.lean` for the extremal misprint `z / (1 + \lambda z^3)` on `main.tex:590`).
6. **Theorem 5(i) proof step (`main.tex:648`)**: the intermediate inequality
   $b_1 b_2 - b_3 \le b_3$ (misprinted for $b_1 b_2 - b_3 \le b_1 b_2$) fails for
   `extremalFun lam`.

## Main declarations

- `Papers.arxiv_2112_15449.not_isClassULambda_zero`,
  `Papers.arxiv_2112_15449.not_isClassUPlus_zero`
- `Papers.arxiv_2112_15449.theorem_A_neg_nine_fourths_strict_and_not_sharp`
- `Papers.arxiv_2112_15449.conjecture_geom_sum_discrepancy`,
  `Papers.arxiv_2112_15449.taylorCoeffZero_extremalFun`
- `Papers.arxiv_2112_15449.theorem_three_part_one_counterexample`,
  `Papers.arxiv_2112_15449.theorem_three_part_one_upper_of_gt_half_sharp_bound`,
  `Papers.arxiv_2112_15449.theorem_three_part_one_upper_of_gt_half_attained`
- `Papers.arxiv_2112_15449.theorem_four_part_two_upper_counterexample`,
  `Papers.arxiv_2112_15449.theorem_four_part_two_upper_of_lt_one_ninth_sharp_bound`,
  `Papers.arxiv_2112_15449.theorem_four_part_two_upper_of_lt_one_ninth_attained`
- `Papers.arxiv_2112_15449.theorem_five_proof_ineq_counterexample`

## Source correspondence

In `main.tex` (`arXiv:2112.15449`):
- `main.tex:188`: `not_isClassULambda_zero`, `not_isClassUPlus_zero`.
- `main.tex:236`: `theorem_A_neg_nine_fourths_strict_and_not_sharp`.
- `main.tex:412`: `conjecture_geom_sum_discrepancy`, `taylorCoeffZero_extremalFun`.
- `main.tex:510`: `theorem_three_part_one_counterexample`,
  `theorem_three_part_one_upper_of_gt_half_sharp_bound`,
  `theorem_three_part_one_upper_of_gt_half_attained`.
- `main.tex:569`: `theorem_four_part_two_upper_counterexample`,
  `theorem_four_part_two_upper_of_lt_one_ninth_sharp_bound`,
  `theorem_four_part_two_upper_of_lt_one_ninth_attained`.
- `main.tex:648`: `theorem_five_proof_ineq_counterexample`.

## Formalization Notes

All declarations in this file document and repair compiled-source discrepancies; see
`README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology Complex
open scoped BigOperators

namespace Papers.arxiv_2112_15449

/-! ### 1. Definition range `0 ≤ λ < 1` (`main.tex:188`) and Theorem A (`main.tex:236`) -/

section IntroAndTheoremA

/-- At $\lambda = 0$ (`main.tex:188`), the class $\mathcal{U}(0)$ is empty. -/
theorem not_isClassULambda_zero (f : ℂ → ℂ) : ¬ IsClassULambda 0 f := fun hf ↦ by
  have hfA := (isClassULambda_iff.mp hf).1
  have hlt := (isClassULambda_iff.mp hf).2.2 0 (mem_ball_self one_pos)
  rw [hfA.deriv_zero, hfA.dslope_zero] at hlt
  norm_num at hlt

/-- Consequently, $\mathcal{U}^+(0)$ is also empty. -/
theorem not_isClassUPlus_zero (f : ℂ → ℂ) : ¬ IsClassUPlus 0 f := fun hf ↦
  not_isClassULambda_zero f hf.isClassULambda

/-- Refutation of the Theorem A sharpness claim for $-9/4 \le a_5$ (`main.tex:236`): every
$f \in \mathcal{S}^+$ satisfies $-9/4 < \mathrm{Re}(a_5)$ (in fact $-5/4 \le a_5$ by
`theorem_A_a5_ge_neg_five_fourths`), so no $f \in \mathcal{S}^+$ attains $a_5 = -9/4$. -/
theorem theorem_A_neg_nine_fourths_strict_and_not_sharp :
    (∀ f : ℂ → ℂ, IsSchlichtPlus f → -(9 / 4 : ℝ) < (taylorCoeffZero f 5).re) ∧
      ¬ ∃ f : ℂ → ℂ, IsSchlichtPlus f ∧ (taylorCoeffZero f 5).re = -(9 / 4 : ℝ) := by
  have hstrict : ∀ f : ℂ → ℂ, IsSchlichtPlus f → -(9 / 4 : ℝ) < (taylorCoeffZero f 5).re :=
    fun f hf ↦ by linarith [theorem_A_a5_ge_neg_five_fourths hf]
  refine ⟨hstrict, ?_⟩
  rintro ⟨f, hf, hEq⟩
  exact (hstrict f hf).ne' hEq

end IntroAndTheoremA

/-! ### 2. Coefficient conjecture geometric-sum typo (`main.tex:412`) -/

section ConjectureErratum

/-- Discrepancy in `main.tex:412`: for $0 < \lambda < 1$, $(1 - \lambda^n)/(1 - \lambda)$ equals
$\sum_{k=0}^{n-1} \lambda^k$ and is strictly less than $\sum_{k=0}^n \lambda^k$; at $\lambda = 1$,
$\sum_{k=0}^{n-1} 1^k \ne \sum_{k=0}^n 1^k$. -/
theorem conjecture_geom_sum_discrepancy {lam : ℝ} (hlam0 : 0 < lam) (n : ℕ) :
    (∑ k ∈ Finset.range n, lam ^ k < ∑ k ∈ Finset.range (n + 1), lam ^ k) ∧
      (lam < 1 → (1 - lam ^ n) / (1 - lam) = ∑ k ∈ Finset.range n, lam ^ k ∧
        (1 - lam ^ n) / (1 - lam) < ∑ k ∈ Finset.range (n + 1), lam ^ k) := by
  have hlt_sum : ∑ k ∈ Finset.range n, lam ^ k < ∑ k ∈ Finset.range (n + 1), lam ^ k := by
    rw [Finset.sum_range_succ]
    linarith [pow_pos hlam0 n]
  refine ⟨hlt_sum, fun hlt ↦ ?_⟩
  have hgeom : ∑ k ∈ Finset.range n, lam ^ k = (1 - lam ^ n) / (1 - lam) := by
    have hmul : (∑ k ∈ Finset.range n, lam ^ k) * (1 - lam) = 1 - lam ^ n := by
      simpa [mul_comm] using geom_sum_mul_neg lam n
    exact eq_div_of_mul_eq (sub_ne_zero.mpr hlt.ne') hmul
  exact ⟨hgeom.symm, hgeom ▸ hlt_sum⟩

/-- Exact Taylor coefficients of the extremal function `extremalFun lam` (`\eqref{e5}`): for all
$0 < \lambda \le 1$ and $n \ge 1$, $a_n(f_\lambda) = (-1)^{n-1} \sum_{k=0}^{n-1} \lambda^k$ and
$|a_n(f_\lambda)| = \sum_{k=0}^{n-1} \lambda^k$, showing sharpness of `UPlusCoeffConjecture` and
confirming the upper summation index `n - 1` rather than `n`. -/
theorem taylorCoeffZero_extremalFun {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (extremalFun lam) n =
      (((-1 : ℝ) ^ (n - 1) * ∑ k ∈ Finset.range n, lam ^ k : ℝ) : ℂ) ∧
      ‖taylorCoeffZero (extremalFun lam) n‖ = ∑ k ∈ Finset.range n, lam ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one]
  let p₁ : ℂ → ℂ := fun z ↦ (1 + z)⁻¹
  let p₂ : ℂ → ℂ := fun z ↦ (1 + (lam : ℂ) * z)⁻¹
  have hp₁_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k) * z ^ k) (p₁ z) := by
    intro z hz
    have hnz : ‖-z‖ < 1 := by simpa [norm_neg] using mem_ball_zero_iff.mp hz
    have hg := hasSum_geometric_of_norm_lt_one hnz
    refine (hg.congr_fun fun k ↦ by rw [← mul_pow, neg_one_mul]).trans_eq ?_
    simp [p₁, sub_neg_eq_add]
  have hp₂_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((-lam : ℂ) ^ k) * z ^ k) (p₂ z) := by
    intro z hz
    have hnz : ‖-((lam : ℂ) * z)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have hg := hasSum_geometric_of_norm_lt_one hnz
    refine (hg.congr_fun fun k ↦ by rw [← mul_pow, neg_mul]).trans_eq ?_
    simp [p₂, sub_neg_eq_add]
  have hc₁ : ∀ k : ℕ, taylorCoeffZero p₁ k = (-1 : ℂ) ^ k := fun k ↦
    taylorCoeffZero_eq_of_hasSum_on_ball hp₁_sum k
  have hc₂ : ∀ k : ℕ, taylorCoeffZero p₂ k = (-lam : ℂ) ^ k := fun k ↦
    taylorCoeffZero_eq_of_hasSum_on_ball hp₂_sum k
  have hp₁_diff : DifferentiableOn ℂ p₁ (Metric.ball 0 1) := by
    refine (differentiableOn_const 1 |>.add differentiableOn_id).inv fun z hz h0 ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg, norm_one] at hz1
    exact lt_irrefl 1 hz1
  have hp₂_diff : DifferentiableOn ℂ p₂ (Metric.ball 0 1) := by
    refine (differentiableOn_const 1 |>.add
      ((differentiableOn_const (lam : ℂ)).mul differentiableOn_id)).inv fun z hz h0 ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have heq : (lam : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le, norm_neg, norm_one] at hnorm
    nlinarith [norm_nonneg z]
  have hp_an : AnalyticAt ℂ (fun z ↦ p₁ z * p₂ z) 0 :=
    (hp₁_diff.mul hp₂_diff).analyticAt (ball_mem_nhds 0 one_pos)
  have he_eq : extremalFun lam = fun z ↦ z * (p₁ z * p₂ z) := by
    ext z
    rw [extremalFun_apply]
    dsimp only [p₁, p₂]
    have hfac : 1 + (1 + (lam : ℂ)) * z + (lam : ℂ) * z ^ 2 = (1 + z) * (1 + (lam : ℂ) * z) := by
      ring
    rw [hfac, div_eq_mul_inv, mul_inv]
  have hc_prod : taylorCoeffZero (extremalFun lam) (m + 1) =
      ∑ k ∈ Finset.range (m + 1), taylorCoeffZero p₁ k * taylorCoeffZero p₂ (m - k) := by
    rw [he_eq, taylorCoeffZero_id_mul hp_an m,
      taylorCoeffZero_mul_of_analyticAt (hp₁_diff.analyticAt (ball_mem_nhds 0 one_pos))
        (hp₂_diff.analyticAt (ball_mem_nhds 0 one_pos)) m]
  have hval : taylorCoeffZero (extremalFun lam) (m + 1) =
      (((-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1), lam ^ k : ℝ) : ℂ) := by
    rw [hc_prod]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        taylorCoeffZero p₁ k * taylorCoeffZero p₂ (m - k) =
          ((-1 : ℂ) ^ m) * (lam : ℂ) ^ (m - k) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hc₁ k, hc₂ (m - k), show (-lam : ℂ) = (-1 : ℂ) * (lam : ℂ) by ring, mul_pow,
        ← mul_assoc, ← pow_add, show k + (m - k) = m by omega]
    have href : ∑ i ∈ Finset.range (m + 1), (lam : ℂ) ^ (m - i) =
        ∑ k ∈ Finset.range (m + 1), (lam : ℂ) ^ k := by
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun k : ℕ ↦ (lam : ℂ) ^ k) (m + 1))
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, href]
    push_cast
    rfl
  refine ⟨by simpa only [Nat.add_sub_cancel] using hval, ?_⟩
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hlam0.le _)]

end ConjectureErratum

/-! ### 3. Theorem 3(i) upper bound (`main.tex:510`) for `1/2 < λ ≤ 1` -/

section TheoremThreeErratum

private lemma theorem3_witness_denom_ne_zero {lam : ℝ} (hlam_half : 1 / 2 < lam)
    (hlam1 : lam ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (((11 - lam) / 14 : ℝ) : ℂ) * z + (((2 * lam - 1) / 7 : ℝ) : ℂ) * z ^ 2 +
      (((5 * lam + 1) / 14 : ℝ) : ℂ) * z ^ 3 + ((0 : ℝ) : ℂ) * z ^ 4 ≠ 0 := by
  have hfac :
      1 + (((11 - lam) / 14 : ℝ) : ℂ) * z + (((2 * lam - 1) / 7 : ℝ) : ℂ) * z ^ 2 +
          (((5 * lam + 1) / 14 : ℝ) : ℂ) * z ^ 3 + ((0 : ℝ) : ℂ) * z ^ 4 =
        (1 + z) *
          (1 - (((3 + lam) / 14 : ℝ) : ℂ) * z + (((5 * lam + 1) / 14 : ℝ) : ℂ) * z ^ 2) := by
    push_cast; ring
  rw [hfac]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : 1 + z ≠ 0 := by
    intro h
    have hz_neg : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [hz_neg, norm_neg, norm_one] at hz1
    exact lt_irrefl 1 hz1
  have h2 :
      1 - (((3 + lam) / 14 : ℝ) : ℂ) * z + (((5 * lam + 1) / 14 : ℝ) : ℂ) * z ^ 2 ≠ 0 := by
    intro h0
    let w : ℂ := (((3 + lam) / 14 : ℝ) : ℂ) * z - (((5 * lam + 1) / 14 : ℝ) : ℂ) * z ^ 2
    have hw_eq : w = 1 := by linear_combination -h0
    have hw_norm : ‖w‖ = 1 := by rw [hw_eq, norm_one]
    have hw_lt : ‖w‖ < 1 := by
      have htri := norm_sub_le ((((3 + lam) / 14 : ℝ) : ℂ) * z)
        ((((5 * lam + 1) / 14 : ℝ) : ℂ) * z ^ 2)
      have hsub1 : ‖(((3 + lam) / 14 : ℝ) : ℂ) * z‖ = (3 + lam) / 14 * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hsub2 : ‖(((5 * lam + 1) / 14 : ℝ) : ℂ) * z ^ 2‖ = (5 * lam + 1) / 14 * ‖z‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_pow]
      have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
      have hz2_le : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ hz_nn hz1.le
      have hw_le : ‖w‖ ≤ (3 + lam) / 14 * ‖z‖ + (5 * lam + 1) / 14 * ‖z‖ ^ 2 := by
        dsimp [w]; linarith [htri, hsub1, hsub2]
      have hbound : (3 + lam) / 14 * ‖z‖ + (5 * lam + 1) / 14 * ‖z‖ ^ 2 < 1 := by
        nlinarith
      exact hw_le.trans_lt hbound
    linarith
  exact mul_ne_zero h1 h2

/-- Extremal witness function in $\mathcal{U}^+(\lambda)$ for $1/2 < \lambda \le 1$ achieving
$H_2(2)(f) = (1 + 10\lambda - 3\lambda^2)/28$. -/
noncomputable def hankelTwoTwoWitness (lam : ℝ) : ℂ → ℂ :=
  invQuotPoly4 ((11 - lam) / 14) ((2 * lam - 1) / 7) ((5 * lam + 1) / 14) 0

/-- Membership of `hankelTwoTwoWitness lam` in `IsClassUPlus lam` and its exact second Hankel
determinant `(1 + 10 * lam - 3 * lam ^ 2) / 28` for `1/2 < lam ≤ 1`. -/
theorem theorem_three_part_one_upper_of_gt_half_attained {lam : ℝ} (hlam_half : 1 / 2 < lam)
    (hlam1 : lam ≤ 1) :
    IsClassUPlus lam (hankelTwoTwoWitness lam) ∧
      taylorHankelDet (hankelTwoTwoWitness lam) 2 2 =
        (((1 + 10 * lam - 3 * lam ^ 2) / 28 : ℝ) : ℂ) := by
  have hlam0 : 0 < lam := by linarith
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (((11 - lam) / 14 : ℝ) : ℂ) * z + (((2 * lam - 1) / 7 : ℝ) : ℂ) * z ^ 2 +
        (((5 * lam + 1) / 14 : ℝ) : ℂ) * z ^ 3 + ((0 : ℝ) : ℂ) * z ^ 4 ≠ 0 :=
    fun _ hz ↦ theorem3_witness_denom_ne_zero hlam_half hlam1 hz
  have hgU : IsClassUPlus lam (hankelTwoTwoWitness lam) := by
    rw [hankelTwoTwoWitness]
    exact isClassUPlus_invQuotPoly4 hlam0 (by linarith) (by linarith) (by linarith) le_rfl
      (by linarith) hne
  obtain ⟨h1, h2, h3, -, -⟩ := invQuotCoeff_invQuotPoly4 hne
  refine ⟨hgU, ?_⟩
  rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_two_two_eq, hankelTwoTwoWitness, h1, h2, h3]
  push_cast; ring

/-- Counterexample refuting the Theorem 3(i) upper bound (`main.tex:510`) for every
$1/2 < \lambda \le 1$: `hankelTwoTwoWitness lam ∈ IsClassUPlus lam` satisfies
$(1 - \lambda/2)(\lambda/2) < H_2(2)(f)$. -/
theorem theorem_three_part_one_counterexample {lam : ℝ} (hlam_half : 1 / 2 < lam)
    (hlam1 : lam ≤ 1) :
    IsClassUPlus lam (hankelTwoTwoWitness lam) ∧
      (1 - lam / 2) * (lam / 2) < (taylorHankelDet (hankelTwoTwoWitness lam) 2 2).re := by
  obtain ⟨hgU, hdet⟩ := theorem_three_part_one_upper_of_gt_half_attained hlam_half hlam1
  refine ⟨hgU, ?_⟩
  rw [hdet, ofReal_re]
  have hdiff : (1 + 10 * lam - 3 * lam ^ 2) / 28 - (1 - lam / 2) * (lam / 2) =
      (2 * lam - 1) ^ 2 / 28 := by ring
  have hpos : 0 < (2 * lam - 1) ^ 2 / 28 := by
    have h2 : 0 < 2 * lam - 1 := by linarith
    positivity
  linarith

/-- **Sharp repair of Theorem 3(i) upper bound (`main.tex:510`) for $1/2 < \lambda \le 1$**:
every $f \in \mathcal{U}^+(\lambda)$ ($0 < \lambda \le 1$) satisfies
$H_2(2)(f) \le (1 + 10\lambda - 3\lambda^2)/28$, with equality attained for $1/2 < \lambda \le 1$
by `hankelTwoTwoWitness lam`. -/
theorem theorem_three_part_one_upper_of_gt_half_sharp_bound {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    (taylorHankelDet f 2 2).re ≤ (1 + 10 * lam - 3 * lam ^ 2) / 28 := by
  have hfH := hf.hasNonnegInvQuotCoeffs
  rw [hfH.taylorHankelDet_two_two_eq, ofReal_re]
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  set u := lam - b₂ - 2 * b₃
  have hb3 : 0 ≤ b₃ := hfH.invQuotCoeff_nonneg 3
  have hu : 0 ≤ u := by
    have hsum := hf.b2_add_two_b3_le hlam0
    dsimp [u]; linarith
  have hb1 : b₁ ≤ 1 + (lam + 2 * b₂ - 5 * b₃) / 3 :=
    hf.b1_le_one_add_b2_sub_b3_bound hlam0
  have hb1_mul : b₁ * b₃ - b₂ ^ 2 ≤ (1 + (lam + 2 * b₂ - 5 * b₃) / 3) * b₃ - b₂ ^ 2 := by
    nlinarith
  have hid :
      252 * ((1 + 10 * lam - 3 * lam ^ 2) / 28 -
          ((1 + (lam + 2 * b₂ - 5 * b₃) / 3) * b₃ - b₂ ^ 2)) =
        (3 * (7 * b₂ - (2 * lam - 1)) + 7 * u) ^ 2 + 56 * u ^ 2 + 84 * (1 - lam) * u := by
    dsimp [u]
    ring
  have hnonneg :
      0 ≤ (3 * (7 * b₂ - (2 * lam - 1)) + 7 * u) ^ 2 + 56 * u ^ 2 + 84 * (1 - lam) * u := by
    have h1 : 0 ≤ 1 - lam := by linarith
    positivity
  linarith

end TheoremThreeErratum

/-! ### 4. Theorem 4(ii) upper bound (`main.tex:569`) for `0 < λ < 1/9` -/

section TheoremFourErratum

/-- Critical parameter $b_2^*(\lambda) = (1 - \sqrt{1 - 9\lambda})/9$ for $0 < \lambda < 1/9$. -/
noncomputable def invHankelCritB2 (lam : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 9 * lam)) / 9

/-- Extremal witness function in $\mathcal{U}^+(\lambda)$ for $0 < \lambda < 1/9$ achieving
$H_3(1)(f^{-1}) = (2(1 - 9\lambda)^{3/2} + 27\lambda - 2)/729$. -/
noncomputable def invHankelThreeOneWitness (lam : ℝ) : ℂ → ℂ :=
  invQuotPoly4 0 (invHankelCritB2 lam) 0 ((lam - invHankelCritB2 lam) / 3)

private lemma invHankelCritB2_props {lam : ℝ} (hlam0 : 0 < lam) (hlam9 : lam < 1 / 9) :
    0 < invHankelCritB2 lam ∧ invHankelCritB2 lam < lam ∧
      9 * invHankelCritB2 lam ^ 2 - 2 * invHankelCritB2 lam + lam = 0 ∧
      invHankelCritB2 lam * (lam - invHankelCritB2 lam) / 3 + invHankelCritB2 lam ^ 3 =
        (2 * (1 - 9 * lam) * Real.sqrt (1 - 9 * lam) + 27 * lam - 2) / 729 := by
  set s := Real.sqrt (1 - 9 * lam)
  have h19_pos : 0 < 1 - 9 * lam := by linarith
  have h19_lt : 1 - 9 * lam < 1 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h19_pos
  have hs_sq : s ^ 2 = 1 - 9 * lam := Real.sq_sqrt h19_pos.le
  have hs_lt : s < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h19_lt)
  have hlt_s : 1 - 9 * lam < s := by
    have hsq_lt : (1 - 9 * lam) ^ 2 < s ^ 2 := by
      rw [hs_sq]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hs_pos.le hsq_lt
  have hb2_pos : 0 < invHankelCritB2 lam := by
    change 0 < (1 - s) / 9; linarith
  have hb2_lt : invHankelCritB2 lam < lam := by
    change (1 - s) / 9 < lam; linarith
  have hquad : 9 * invHankelCritB2 lam ^ 2 - 2 * invHankelCritB2 lam + lam = 0 := by
    change 9 * ((1 - s) / 9) ^ 2 - 2 * ((1 - s) / 9) + lam = 0
    linear_combination (1 / 9 : ℝ) * hs_sq
  have hval : invHankelCritB2 lam * (lam - invHankelCritB2 lam) / 3 + invHankelCritB2 lam ^ 3 =
      (2 * (1 - 9 * lam) * s + 27 * lam - 2) / 729 := by
    change ((1 - s) / 9) * (lam - (1 - s) / 9) / 3 + ((1 - s) / 9) ^ 3 =
      (2 * (1 - 9 * lam) * s + 27 * lam - 2) / 729
    have hlam_eq : lam = (1 - s ^ 2) / 9 := by linarith [hs_sq]
    rw [hlam_eq]
    ring
  exact ⟨hb2_pos, hb2_lt, hquad, hval⟩

private lemma theorem4_witness_denom_ne_zero {lam : ℝ} (hlam0 : 0 < lam) (hlam9 : lam < 1 / 9)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + ((0 : ℝ) : ℂ) * z + (invHankelCritB2 lam : ℂ) * z ^ 2 + ((0 : ℝ) : ℂ) * z ^ 3 +
      (((lam - invHankelCritB2 lam) / 3 : ℝ) : ℂ) * z ^ 4 ≠ 0 := by
  obtain ⟨hb2_pos, hb2_lt, -, -⟩ := invHankelCritB2_props hlam0 hlam9
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  intro hzero
  let S : ℂ :=
    (invHankelCritB2 lam : ℂ) * z ^ 2 + (((lam - invHankelCritB2 lam) / 3 : ℝ) : ℂ) * z ^ 4
  have hS_eq : S = -1 := by
    apply eq_neg_of_add_eq_zero_right
    simpa [S, add_assoc] using hzero
  have hS_norm : ‖S‖ = 1 := by rw [hS_eq, norm_neg, norm_one]
  have hnorm_le :
      ‖S‖ ≤ invHankelCritB2 lam * ‖z‖ ^ 2 + (lam - invHankelCritB2 lam) / 3 * ‖z‖ ^ 4 := by
    have h1 := norm_add_le ((invHankelCritB2 lam : ℂ) * z ^ 2)
      ((((lam - invHankelCritB2 lam) / 3 : ℝ) : ℂ) * z ^ 4)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb2_pos.le, norm_pow,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_pow] at h1
    exact h1
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hz2_le : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ hz_nn hz1.le
  have hz4_le : ‖z‖ ^ 4 ≤ 1 := pow_le_one₀ hz_nn hz1.le
  have hS_lt : ‖S‖ < 1 := by nlinarith
  linarith

/-- Membership of `invHankelThreeOneWitness lam` in `IsClassUPlus lam` and its exact inverse
third Hankel determinant `(2 * (1 - 9 * lam) * √(1 - 9 * lam) + 27 * lam - 2) / 729` for
`0 < lam < 1/9` (both `localInvZero` and `Function.invFunOn`). -/
theorem theorem_four_part_two_upper_of_lt_one_ninth_attained {lam : ℝ} (hlam0 : 0 < lam)
    (hlam9 : lam < 1 / 9) :
    IsClassUPlus lam (invHankelThreeOneWitness lam) ∧
      taylorHankelDet (localInvZero (invHankelThreeOneWitness lam)) 3 1 =
        (((2 * (1 - 9 * lam) * Real.sqrt (1 - 9 * lam) + 27 * lam - 2) / 729 : ℝ) : ℂ) ∧
      taylorHankelDet (Function.invFunOn (invHankelThreeOneWitness lam) (Metric.ball 0 1)) 3 1 =
        (((2 * (1 - 9 * lam) * Real.sqrt (1 - 9 * lam) + 27 * lam - 2) / 729 : ℝ) : ℂ) := by
  obtain ⟨hb2_pos, hb2_lt, -, hval⟩ := invHankelCritB2_props hlam0 hlam9
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + ((0 : ℝ) : ℂ) * z + (invHankelCritB2 lam : ℂ) * z ^ 2 + ((0 : ℝ) : ℂ) * z ^ 3 +
        (((lam - invHankelCritB2 lam) / 3 : ℝ) : ℂ) * z ^ 4 ≠ 0 :=
    fun _ hz ↦ theorem4_witness_denom_ne_zero hlam0 hlam9 hz
  have hgU : IsClassUPlus lam (invHankelThreeOneWitness lam) := by
    rw [invHankelThreeOneWitness]
    exact isClassUPlus_invQuotPoly4 hlam0 le_rfl hb2_pos.le le_rfl (by linarith) (by linarith) hne
  obtain ⟨-, h2, h3, h4, -⟩ := invQuotCoeff_invQuotPoly4 hne
  have hdet : taylorHankelDet (localInvZero (invHankelThreeOneWitness lam)) 3 1 =
      (((2 * (1 - 9 * lam) * Real.sqrt (1 - 9 * lam) + 27 * lam - 2) / 729 : ℝ) : ℂ) := by
    rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_three_one_eq,
      invHankelThreeOneWitness, h2, h3, h4]
    congr 1
    linarith [hval]
  have hlam1 : lam ≤ 1 := by linarith
  exact ⟨hgU, hdet, (hgU.isSchlicht hlam1).taylorHankelDet_invFunOn_three_one.trans hdet⟩

/-- Counterexample refuting the Theorem 4(ii) upper bound (`main.tex:569`) for every
$0 < \lambda < 1/9$: `invHankelThreeOneWitness lam ∈ IsClassUPlus lam` satisfies
$\lambda^3 < H_3(1)(f^{-1})$. -/
theorem theorem_four_part_two_upper_counterexample {lam : ℝ} (hlam0 : 0 < lam)
    (hlam9 : lam < 1 / 9) :
    IsClassUPlus lam (invHankelThreeOneWitness lam) ∧
      lam ^ 3 < (taylorHankelDet (localInvZero (invHankelThreeOneWitness lam)) 3 1).re ∧
      lam ^ 3 < (taylorHankelDet
        (Function.invFunOn (invHankelThreeOneWitness lam) (Metric.ball 0 1)) 3 1).re := by
  obtain ⟨hb2_pos, hb2_lt, hquad, hval⟩ := invHankelCritB2_props hlam0 hlam9
  obtain ⟨hgU, hdet1, hdet2⟩ := theorem_four_part_two_upper_of_lt_one_ninth_attained hlam0 hlam9
  have hid : (invHankelCritB2 lam * (lam - invHankelCritB2 lam) / 3 + invHankelCritB2 lam ^ 3) -
      lam ^ 3 = (lam - invHankelCritB2 lam) ^ 2 * (1 / 3 - 2 * invHankelCritB2 lam - lam) := by
    linear_combination ((invHankelCritB2 lam - lam) / 3) * hquad
  have hpos : 0 < (lam - invHankelCritB2 lam) ^ 2 * (1 / 3 - 2 * invHankelCritB2 lam - lam) := by
    have hdiff : 0 < lam - invHankelCritB2 lam := sub_pos.mpr hb2_lt
    have hlin : 0 < 1 / 3 - 2 * invHankelCritB2 lam - lam := by linarith
    positivity
  have hgt : lam ^ 3 < (2 * (1 - 9 * lam) * Real.sqrt (1 - 9 * lam) + 27 * lam - 2) / 729 := by
    linarith [hid, hval, hpos]
  refine ⟨hgU, ?_, ?_⟩ <;> [rw [hdet1, ofReal_re]; rw [hdet2, ofReal_re]] <;> exact hgt

/-- **Sharp repair of Theorem 4(ii) upper bound (`main.tex:569`) for $0 < \lambda < 1/9$**:
every $f \in \mathcal{U}^+(\lambda)$ satisfies
$H_3(1)(f^{-1}) \le (2(1 - 9\lambda)^{3/2} + 27\lambda - 2)/729$, with equality attained by
`invHankelThreeOneWitness lam`. -/
theorem theorem_four_part_two_upper_of_lt_one_ninth_sharp_bound {lam : ℝ} (hlam0 : 0 < lam)
    (hlam9 : lam < 1 / 9) {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    (taylorHankelDet (localInvZero f) 3 1).re ≤
      (2 * (1 - 9 * lam) * Real.sqrt (1 - 9 * lam) + 27 * lam - 2) / 729 := by
  obtain ⟨hb2_crit_pos, hb2_crit_lt, hquad, hval⟩ := invHankelCritB2_props hlam0 hlam9
  have hfH := hf.hasNonnegInvQuotCoeffs
  rw [hfH.taylorHankelDet_localInvZero_three_one_eq, ofReal_re]
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  set b₄ := invQuotCoeff f 4
  have hb2 : 0 ≤ b₂ := hfH.invQuotCoeff_nonneg 2
  have hb3 : 0 ≤ b₃ := hfH.invQuotCoeff_nonneg 3
  have hb2_le : b₂ ≤ lam := hf.b2_le hlam0
  have hsum : b₂ + 2 * b₃ + 3 * b₄ ≤ lam := hf.b2_add_two_b3_add_three_b4_le hlam0
  have hle1 : b₂ * b₄ - b₃ ^ 2 + b₂ ^ 3 ≤ b₂ * (lam - b₂) / 3 + b₂ ^ 3 := by nlinarith
  have hid :
      (invHankelCritB2 lam * (lam - invHankelCritB2 lam) / 3 + invHankelCritB2 lam ^ 3) -
          (b₂ * (lam - b₂) / 3 + b₂ ^ 3) =
        (b₂ - invHankelCritB2 lam) ^ 2 * (1 / 3 - 2 * invHankelCritB2 lam - b₂) := by
    linear_combination ((invHankelCritB2 lam - b₂) / 3) * hquad
  have hnonneg :
      0 ≤ (b₂ - invHankelCritB2 lam) ^ 2 * (1 / 3 - 2 * invHankelCritB2 lam - b₂) := by
    have hlin : 0 ≤ 1 / 3 - 2 * invHankelCritB2 lam - b₂ := by linarith
    positivity
  linarith

/-- Global-inverse (`Function.invFunOn`) form of the sharp Theorem 4(ii) upper bound for
$0 < \lambda < 1/9$. -/
theorem theorem_four_part_two_upper_invFunOn_of_lt_one_ninth_sharp_bound {lam : ℝ}
    (hlam0 : 0 < lam) (hlam9 : lam < 1 / 9) {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    (taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1).re ≤
      (2 * (1 - 9 * lam) * Real.sqrt (1 - 9 * lam) + 27 * lam - 2) / 729 := by
  have hlam1 : lam ≤ 1 := by linarith
  rw [(hf.isSchlicht hlam1).taylorHankelDet_invFunOn_three_one]
  exact theorem_four_part_two_upper_of_lt_one_ninth_sharp_bound hlam0 hlam9 hf

end TheoremFourErratum

/-! ### 5. Theorem 5(i) proof inequality typo (`main.tex:648`) -/

section TheoremFiveProofErratum

/-- Counterexample to the intermediate inequality $b_1 b_2 - b_3 \le b_3$ printed in the proof of
Theorem 5(i) (`main.tex:648`, misprinted for $b_1 b_2 - b_3 \le b_1 b_2$): for every
$0 < \lambda \le 1$, `extremalFun lam ∈ IsClassUPlus lam` satisfies
$b_3 < b_1 b_2 - b_3$. -/
theorem theorem_five_proof_ineq_counterexample {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsClassUPlus lam (extremalFun lam) ∧
      invQuotCoeff (extremalFun lam) 3 <
        invQuotCoeff (extremalFun lam) 1 * invQuotCoeff (extremalFun lam) 2 -
          invQuotCoeff (extremalFun lam) 3 := by
  refine ⟨isClassUPlus_extremalFun hlam0 hlam1, ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := invQuotCoeff_extremalFun hlam0 hlam1
  rw [h1, h2, h3]
  nlinarith

end TheoremFiveProofErratum

end Papers.arxiv_2112_15449
