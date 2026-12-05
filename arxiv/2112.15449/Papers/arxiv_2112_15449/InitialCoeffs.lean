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

public import Papers.arxiv_2112_15449.CoeffRelations

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Initial, Inverse, and Inverse Logarithmic Coefficient Bounds for $\mathcal{U}^+(\lambda)$

This module formalizes Theorems A and B from Section 1 together with Theorem 1, Remarks 1 and 2,
Theorem 2, and Corollary 1 from Section 2 of Obradović–Tuneski (`arXiv:2112.15449`), excluding the
open coefficient conjecture (`UPlusCoeffConjecture`) already placed in
`Papers.arxiv_2112_15449.Defs`. Both abstract inverse coefficient forms (`invTaylorCoeff`,
`invLogCoeff`) and explicit global-inverse forms on `Function.invFunOn f (Metric.ball 0 1)` are
proved, along with all valid sharpness witnesses.

## Main declarations

- `Papers.arxiv_2112_15449.theorem_B_bounds`, `theorem_B_extremal_eq_of_b1`,
  `theorem_B_extremal_eq`, `theorem_B_sharp`:
  Theorem B (`main.tex:255–262`), giving $-(1+\lambda) \le a_2 \le 0$ ($0 \le b_1 \le 1+\lambda$)
  and equality characterization $f(z) = f_\lambda(z)$ on $B(0, 1)$ when $a_2 = -(1+\lambda)$.
- `Papers.arxiv_2112_15449.theorem_A_bounds`, `theorem_A_a5_ge_neg_five_fourths`,
  `theorem_A_sharp`:
  Theorem A (`main.tex:233–237`), establishing the bounds on $a_2, a_3, a_4, a_5$ for
  $\mathcal{S}^+ = \mathcal{U}^+(1)$, the sharper bound $a_5 \ge -5/4$, and sharpness witnesses
  for $a_2, a_3, a_4$ (both sides), $a_5 \le 5$, and $a_5 \ge -5/4$.
- `Papers.arxiv_2112_15449.theorem_one`, `theorem_one_invFunOn`, `theorem_one_sharp`:
  Theorem 1 (`\label{th-1}`, `main.tex:291–300`), establishing sharp bounds on the inverse Taylor
  coefficients $A_2, A_3, A_4$ for $\mathcal{U}^+(\lambda)$ without assuming subordination.
- `Papers.arxiv_2112_15449.SatisfiesSubordCond`, `satisfiesSubordCond_extremalFun`,
  `remark_two_a3_bounds`, `remark_two_a3_sharp`, `remark_two_a4_bounds`,
  `remark_two_a4_sharp`:
  Remarks 1 & 2 (`main.tex:381–407`), formalizing subordination condition `\eqref{cond}` and
  the sharp bounds $-\lambda \le a_3 \le 1+\lambda+\lambda^2$ and
  $|a_4| \le 1+\lambda+\lambda^2+\lambda^3$.
- `Papers.arxiv_2112_15449.theorem_two`, `theorem_two_invFunOn`, `theorem_two_sharp`,
  `corollary_one`, `corollary_one_invFunOn`, `corollary_one_sharp`:
  Theorem 2 (`main.tex:436–444`) and Corollary 1 (`main.tex:452–455`), giving sharp bounds on
  the inverse logarithmic coefficients $\Gamma_1, \Gamma_2, \Gamma_3$ for $\mathcal{U}^+(\lambda)$
  and $\mathcal{S}^+$.

## Source correspondence

In `main.tex` (`arXiv:2112.15449`):
- Theorem A (`main.tex:233–237`): `theorem_A_bounds`, `theorem_A_a5_ge_neg_five_fourths`,
  `theorem_A_sharp`.
- Theorem B (`main.tex:255–262`): `theorem_B_bounds`, `theorem_B_extremal_eq_of_b1`,
  `theorem_B_extremal_eq`, `theorem_B_sharp`.
- Theorem 1 (`\label{th-1}`, `main.tex:291–300`): `theorem_one`, `theorem_one_invFunOn`,
  `theorem_one_sharp`.
- Remark 1 (`\eqref{cond}`, `main.tex:381–387`): `SatisfiesSubordCond`,
  `satisfiesSubordCond_extremalFun`.
- Remark 2 (`\label{rem-2}`, `main.tex:389–407`): `remark_two_a3_bounds`, `remark_two_a3_sharp`,
  `remark_two_a4_bounds`, `remark_two_a4_sharp`.
- Theorem 2 (`main.tex:436–444`): `theorem_two`, `theorem_two_invFunOn`, `theorem_two_sharp`.
- Corollary 1 (`main.tex:452–455`): `corollary_one`, `corollary_one_invFunOn`,
  `corollary_one_sharp`.

## Formalization Notes

In `main.tex:236` (Theorem A), the stated lower bound $-9/4 \le a_5$ is claimed to be sharp, which
is mathematically false: every $f \in \mathcal{S}^+$ satisfies $-5/4 \le a_5$, proved here
in `theorem_A_a5_ge_neg_five_fourths` and attained by $z / (1 + \sqrt{3/2}\,z + z^2)$. The full
counterexample refuting sharpness of $-9/4$ is formalized in `Errata.lean`.
-/

public section

open Filter Metric Set Topology Complex
open scoped BigOperators

namespace Papers.arxiv_2112_15449

/-! ### Shared witnesses and auxiliary inequalities -/

section AuxHelpers

private lemma isClassUPlus_b_bounds {lam : ℝ} (hlam0 : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    (0 ≤ invQuotCoeff f 1 ∧ 0 ≤ invQuotCoeff f 2 ∧
      0 ≤ invQuotCoeff f 3 ∧ 0 ≤ invQuotCoeff f 4) ∧
    (invQuotCoeff f 1 ≤ 1 + lam ∧ invQuotCoeff f 2 ≤ lam ∧
      invQuotCoeff f 3 ≤ lam / 2 ∧
      invQuotCoeff f 2 + 2 * invQuotCoeff f 3 ≤ lam ∧
      invQuotCoeff f 2 + 2 * invQuotCoeff f 3 + 3 * invQuotCoeff f 4 ≤ lam) := by
  have hfP := hf.hasNonnegInvQuotCoeffs
  exact ⟨⟨hfP.invQuotCoeff_nonneg 1, hfP.invQuotCoeff_nonneg 2,
      hfP.invQuotCoeff_nonneg 3, hfP.invQuotCoeff_nonneg 4⟩,
    hf.b1_le_one_add_lam hlam0, hf.b2_le hlam0, hf.b3_le hlam0,
    hf.b2_add_two_b3_le hlam0, hf.b2_add_two_b3_add_three_b4_le hlam0⟩

private lemma invQuotPoly4_0_0_0_lam_div_three_ne {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + ((0 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) * z ^ 2 + ((0 : ℝ) : ℂ) * z ^ 3 +
      ((lam / 3 : ℝ) : ℂ) * z ^ 4 ≠ 0 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm : ‖((lam / 3 : ℝ) : ℂ) * z ^ 4‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
    have hpow : ‖z‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
    nlinarith
  intro hzero
  have h1 : 1 + ((lam / 3 : ℝ) : ℂ) * z ^ 4 = 0 := by
    simpa only [ofReal_zero, zero_mul, add_zero] using hzero
  have heq : ((lam / 3 : ℝ) : ℂ) * z ^ 4 = -1 := eq_neg_of_add_eq_zero_right h1
  rw [heq, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma isClassUPlus_invQuotPoly4_zero_tail {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsClassUPlus lam (invQuotPoly4 0 0 0 (lam / 3)) :=
  isClassUPlus_invQuotPoly4 hlam0 le_rfl le_rfl le_rfl (by positivity) (by linarith)
    fun _ hz ↦ invQuotPoly4_0_0_0_lam_div_three_ne hlam0 hlam1 hz

private lemma invQuotCoeff_invQuotPoly4_zero_tail {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    invQuotCoeff (invQuotPoly4 0 0 0 (lam / 3)) 1 = 0 ∧
      invQuotCoeff (invQuotPoly4 0 0 0 (lam / 3)) 2 = 0 ∧
      invQuotCoeff (invQuotPoly4 0 0 0 (lam / 3)) 3 = 0 ∧
      invQuotCoeff (invQuotPoly4 0 0 0 (lam / 3)) 4 = lam / 3 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := invQuotCoeff_invQuotPoly4
    fun _ hz ↦ invQuotPoly4_0_0_0_lam_div_three_ne hlam0 hlam1 hz
  exact ⟨h1, h2, h3, h4⟩

private lemma invQuotPoly4_quad_ne {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc2 : c₁ < 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (c₁ : ℂ) * z + ((1 : ℝ) : ℂ) * z ^ 2 + ((0 : ℝ) : ℂ) * z ^ 3 +
      ((0 : ℝ) : ℂ) * z ^ 4 ≠ 0 := by
  intro h0
  apply one_add_mul_add_sq_ne_zero_of_lt_two hc0 hc2 hz
  simpa only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] using h0

private lemma isClassUPlus_invQuotPoly4_quad {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc2 : c₁ < 2) :
    IsClassUPlus 1 (invQuotPoly4 c₁ 1 0 0) :=
  isClassUPlus_invQuotPoly4 one_pos hc0 zero_le_one le_rfl le_rfl (by norm_num)
    fun _ hz ↦ invQuotPoly4_quad_ne hc0 hc2 hz

private lemma invQuotCoeff_invQuotPoly4_quad {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc2 : c₁ < 2) :
    invQuotCoeff (invQuotPoly4 c₁ 1 0 0) 1 = c₁ ∧
      invQuotCoeff (invQuotPoly4 c₁ 1 0 0) 2 = 1 ∧
      invQuotCoeff (invQuotPoly4 c₁ 1 0 0) 3 = 0 ∧
      invQuotCoeff (invQuotPoly4 c₁ 1 0 0) 4 = 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := invQuotCoeff_invQuotPoly4
    fun _ hz ↦ invQuotPoly4_quad_ne hc0 hc2 hz
  exact ⟨h1, h2, h3, h4⟩

private lemma invQuotPoly4_b2_ne {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + ((0 : ℝ) : ℂ) * z + (lam : ℂ) * z ^ 2 + ((0 : ℝ) : ℂ) * z ^ 3 +
      ((0 : ℝ) : ℂ) * z ^ 4 ≠ 0 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpow : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt two_ne_zero
  have hnorm : ‖(lam : ℂ) * z ^ 2‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le, norm_pow]
    nlinarith
  intro h0
  have h1 : 1 + (lam : ℂ) * z ^ 2 = 0 := by
    simpa only [ofReal_zero, zero_mul, add_zero] using h0
  have heq : (lam : ℂ) * z ^ 2 = -1 := eq_neg_of_add_eq_zero_right h1
  rw [heq, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma isClassUPlus_invQuotPoly4_b2 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsClassUPlus lam (invQuotPoly4 0 lam 0 0) :=
  isClassUPlus_invQuotPoly4 hlam0 le_rfl hlam0.le le_rfl le_rfl (by linarith)
    fun _ hz ↦ invQuotPoly4_b2_ne hlam0 hlam1 hz

private lemma invQuotCoeff_invQuotPoly4_b2 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    invQuotCoeff (invQuotPoly4 0 lam 0 0) 1 = 0 ∧
      invQuotCoeff (invQuotPoly4 0 lam 0 0) 2 = lam ∧
      invQuotCoeff (invQuotPoly4 0 lam 0 0) 3 = 0 ∧
      invQuotCoeff (invQuotPoly4 0 lam 0 0) 4 = 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := invQuotCoeff_invQuotPoly4
    fun _ hz ↦ invQuotPoly4_b2_ne hlam0 hlam1 hz
  exact ⟨h1, h2, h3, h4⟩

private lemma invQuotPoly4_zero_ne (z : ℂ) :
    1 + ((0 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) * z ^ 2 + ((0 : ℝ) : ℂ) * z ^ 3 +
      ((0 : ℝ) : ℂ) * z ^ 4 ≠ 0 := by
  simp

private lemma neg_taylorCoeffZero_four_le_geom {lam : ℝ} (hlam0 : 0 < lam) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    -(1 + lam + lam ^ 2 + lam ^ 3) ≤ (taylorCoeffZero f 4).re := by
  obtain ⟨⟨hb₁, hb₂, hb₃, -⟩, -, -, hb3_le, hb23, -⟩ := isClassUPlus_b_bounds hlam0 hf
  have hb1_u := hf.b1_le_one_add_b2_sub_b3_bound hlam0
  rw [hf.hasNonnegInvQuotCoeffs.taylorCoeffZero_four_eq, ofReal_re]
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  suffices h : b₁ ^ 3 - 2 * b₁ * b₂ + b₃ ≤ 1 + lam + lam ^ 2 + lam ^ 3 by linarith
  by_cases hcase : b₁ ^ 2 ≤ 2 / 3 * b₂
  · have hnonpos : b₁ * (b₁ ^ 2 - 2 * b₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb₁ (by linarith)
    have hpoly : 0 ≤ 1 + lam / 2 + lam ^ 2 + lam ^ 3 := by positivity
    linarith [show b₁ ^ 3 - 2 * b₁ * b₂ = b₁ * (b₁ ^ 2 - 2 * b₂) by ring]
  · push Not at hcase
    let u : ℝ := 1 + (lam + 2 * b₂ - 5 * b₃) / 3
    have hmono : b₁ ^ 3 - 2 * b₁ * b₂ ≤ u ^ 3 - 2 * u * b₂ := by
      have hfac : u ^ 3 - 2 * u * b₂ - (b₁ ^ 3 - 2 * b₁ * b₂) =
          (u - b₁) * (u ^ 2 + u * b₁ + b₁ ^ 2 - 2 * b₂) := by ring
      have hdiff : 0 ≤ u - b₁ := sub_nonneg.mpr hb1_u
      have hu_ge : b₁ ≤ u := hb1_u
      have hquad : 0 ≤ u ^ 2 + u * b₁ + b₁ ^ 2 - 2 * b₂ := by
        have h1 : b₁ ^ 2 ≤ u ^ 2 := by nlinarith
        have h2 : b₁ ^ 2 ≤ u * b₁ := by nlinarith
        linarith
      linarith [mul_nonneg hdiff hquad]
    let w : ℝ := lam - b₂ - 2 * b₃
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have hlam_eq : lam = b₂ + w + 2 * b₃ := by dsimp [w]; ring
    have hu_eq : u = 1 + b₂ + w / 3 - b₃ := by dsimp [u, w]; ring
    have hid : 27 * ((1 + lam + lam ^ 2 + lam ^ 3) - (u ^ 3 - 2 * u * b₂ + b₃)) =
        54 * b₂ ^ 2 * w + 243 * b₂ ^ 2 * b₃ + 72 * b₂ * w ^ 2 + 378 * b₂ * w * b₃ +
          18 * b₂ * w + 243 * b₂ * b₃ ^ 2 + 216 * b₂ * b₃ + 26 * w ^ 3 +
          171 * w ^ 2 * b₃ + 18 * w ^ 2 + 297 * w * b₃ ^ 2 + 162 * w * b₃ +
          243 * b₃ ^ 3 + 27 * b₃ ^ 2 + 108 * b₃ := by
      rw [hlam_eq, hu_eq]; ring
    have hid_nonneg : 0 ≤ 27 * ((1 + lam + lam ^ 2 + lam ^ 3) - (u ^ 3 - 2 * u * b₂ + b₃)) := by
      rw [hid]; positivity
    linarith

private lemma uPlus_a4_le_geom {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    (taylorCoeffZero f 4).re ≤ 1 + lam + lam ^ 2 + lam ^ 3 := by
  obtain ⟨⟨hb₁, -, hb₃, -⟩, hb1_le, hb2_le, -, -, -⟩ := isClassUPlus_b_bounds hlam0 hf
  rw [hf.hasNonnegInvQuotCoeffs.taylorCoeffZero_four_eq, ofReal_re]
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  have hstep1 : -b₃ + 2 * b₁ * b₂ - b₁ ^ 3 ≤ 2 * b₁ * lam - b₁ ^ 3 := by nlinarith
  have hstep2 : 2 * b₁ * lam - b₁ ^ 3 ≤ 1 + lam + lam ^ 2 + lam ^ 3 := by
    by_cases hb1_cut : b₁ ≤ 1
    · have h0 : 0 ≤ b₁ ^ 3 := by positivity
      have h2lam : 2 * b₁ * lam ≤ 2 * lam := by nlinarith
      have hpoly : 0 ≤ 1 - lam + lam ^ 2 + lam ^ 3 := by nlinarith [sq_nonneg lam]
      linarith
    · push Not at hb1_cut
      have hfac : 2 * b₁ * lam - b₁ ^ 3 = b₁ * (2 * lam - b₁ ^ 2) := by ring
      have hb1_sq : 1 ≤ b₁ ^ 2 := by nlinarith
      have hle_lin : b₁ * (2 * lam - b₁ ^ 2) ≤ b₁ * (2 * lam - 1) := by nlinarith
      by_cases hlam_half : 2 * lam - 1 ≤ 0
      · have hneg : b₁ * (2 * lam - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb₁ hlam_half
        have hpos : 0 ≤ 1 + lam + lam ^ 2 + lam ^ 3 := by positivity
        linarith
      · push Not at hlam_half
        have hle_lam : b₁ * (2 * lam - 1) ≤ (1 + lam) * lam := by nlinarith
        have hpos : 0 ≤ 1 + lam ^ 3 := by positivity
        linarith
  linarith

private lemma uPlus_one_a5_ge_neg_five_fourths {f : ℂ → ℂ} (hf : IsClassUPlus 1 f) :
    -(5 / 4 : ℝ) ≤ (taylorCoeffZero f 5).re := by
  obtain ⟨⟨hb₁, hb₂, hb₃, -⟩, -, hb2_le, -, -, hb234⟩ := isClassUPlus_b_bounds one_pos hf
  rw [hf.hasNonnegInvQuotCoeffs.taylorCoeffZero_five_eq, ofReal_re]
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  set b₄ := invQuotCoeff f 4
  have hcomp : b₁ ^ 4 - 3 * b₁ ^ 2 * b₂ + b₂ ^ 2 =
      (b₁ ^ 2 - (3 / 2 : ℝ) * b₂) ^ 2 - (5 / 4 : ℝ) * b₂ ^ 2 := by ring
  have hsq1 : 0 ≤ (b₁ ^ 2 - (3 / 2 : ℝ) * b₂) ^ 2 := sq_nonneg _
  have hb4_bound : 3 * b₄ ≤ 1 - b₂ := by linarith
  have hpoly : 0 ≤ (1 - b₂) * (11 + 15 * b₂) := by nlinarith
  have h213 : 0 ≤ 2 * b₁ * b₃ := by positivity
  linarith

private lemma uPlus_one_a5_le_five {f : ℂ → ℂ} (hf : IsClassUPlus 1 f) :
    (taylorCoeffZero f 5).re ≤ 5 := by
  obtain ⟨⟨hb₁, hb₂, hb₃, hb₄⟩, -, hb2_le, hb3_le, hb23, -⟩ := isClassUPlus_b_bounds one_pos hf
  have hb1_u := hf.b1_le_one_add_b2_sub_b3_bound one_pos
  rw [hf.hasNonnegInvQuotCoeffs.taylorCoeffZero_five_eq, ofReal_re]
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  set b₄ := invQuotCoeff f 4
  by_cases hb1_cut : b₁ ≤ 5 / 4
  · have h1 : b₁ ^ 4 ≤ (5 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hb₁ hb1_cut 4
    have h2 : 2 * b₁ * b₃ ≤ 5 / 4 := by nlinarith
    have h3 : b₂ ^ 2 ≤ 1 := by nlinarith
    have h4 : 0 ≤ 3 * b₁ ^ 2 * b₂ := by positivity
    linarith
  · push Not at hb1_cut
    let u : ℝ := 1 + (1 + 2 * b₂ - 5 * b₃) / 3
    have hu_ge : b₁ ≤ u := hb1_u
    have hb1_sq : (25 / 16 : ℝ) ≤ b₁ ^ 2 := by nlinarith
    have hu_sq : (25 / 16 : ℝ) ≤ u ^ 2 := by nlinarith
    have hquart : b₁ ^ 4 - 3 * b₂ * b₁ ^ 2 ≤ u ^ 4 - 3 * b₂ * u ^ 2 := by
      have hfac : u ^ 4 - 3 * b₂ * u ^ 2 - (b₁ ^ 4 - 3 * b₂ * b₁ ^ 2) =
          (u - b₁) * (u + b₁) * (u ^ 2 + b₁ ^ 2 - 3 * b₂) := by ring
      have hsum_sq : 3 * b₂ ≤ u ^ 2 + b₁ ^ 2 := by linarith
      have hfac_nonneg : 0 ≤ (u - b₁) * (u + b₁) * (u ^ 2 + b₁ ^ 2 - 3 * b₂) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hu_ge) (by linarith)) (sub_nonneg.mpr hsum_sq)
      linarith
    have h213 : 2 * b₁ * b₃ ≤ 2 * u * b₃ := by nlinarith
    let w : ℝ := 1 - b₂ - 2 * b₃
    have hw : 0 ≤ w := by dsimp [w]; linarith
    let s : ℝ := b₂ + w + 2 * b₃
    have hs : s = 1 := by dsimp [s, w]; ring
    have hu_eq : u = 2 * b₂ + 4 * w / 3 + b₃ := by dsimp [u, w]; ring
    have hid : 81 * (5 * s ^ 4 - (u ^ 4 - 3 * b₂ * s * u ^ 2 + b₂ ^ 2 * s ^ 2 +
          2 * u * b₃ * s ^ 2)) =
        270 * b₂ ^ 3 * w + 2916 * b₂ ^ 3 * b₃ + 621 * b₂ ^ 2 * w ^ 2 +
          7560 * b₂ ^ 2 * w * b₃ + 8181 * b₂ ^ 2 * b₃ ^ 2 + 516 * b₂ * w ^ 3 +
          7020 * b₂ * w ^ 2 * b₃ + 15903 * b₂ * w * b₃ ^ 2 + 10854 * b₂ * b₃ ^ 3 +
          149 * w ^ 4 + 2256 * w ^ 3 * b₃ + 7830 * w ^ 2 * b₃ ^ 2 +
          11016 * w * b₃ ^ 3 + 5751 * b₃ ^ 4 := by
      dsimp [s]; rw [hu_eq]; ring
    have hnonneg : 0 ≤ 81 * (5 * s ^ 4 - (u ^ 4 - 3 * b₂ * s * u ^ 2 + b₂ ^ 2 * s ^ 2 +
        2 * u * b₃ * s ^ 2)) := by
      rw [hid]; positivity
    rw [hs] at hnonneg
    linarith

end AuxHelpers

/-! ### Theorem B (`[OP_2016]` for $\mathcal{U}^+(\lambda)$) -/

section TheoremB

/-- **Theorem B (`main.tex:255–262`), coefficient bounds**: for $0 < \lambda \le 1$ and
$f \in \mathcal{U}^+(\lambda)$, $a_2$ is real with $-(1 + \lambda) \le a_2 \le 0$ (equivalently
$0 \le b_1 \le 1 + \lambda$). -/
theorem theorem_B_bounds {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    (taylorCoeffZero f 2).im = 0 ∧
      -(1 + lam) ≤ (taylorCoeffZero f 2).re ∧ (taylorCoeffZero f 2).re ≤ 0 ∧
      0 ≤ invQuotCoeff f 1 ∧ invQuotCoeff f 1 ≤ 1 + lam := by
  have hfP := hf.hasNonnegInvQuotCoeffs
  have hb1_nonneg : 0 ≤ invQuotCoeff f 1 := hfP.invQuotCoeff_nonneg 1
  have hb1_le : invQuotCoeff f 1 ≤ 1 + lam := hf.b1_le_one_add_lam hlam0
  refine ⟨hfP.taylorCoeffZero_im_eq_zero 2, ?_, ?_, hb1_nonneg, hb1_le⟩
  · rw [hfP.taylorCoeffZero_two_eq, neg_re, ofReal_re]; linarith
  · rw [hfP.taylorCoeffZero_two_eq, neg_re, ofReal_re]; linarith

/-- **Theorem B (`main.tex:255–262`), extremal uniqueness in terms of $b_1$**: if
$f \in \mathcal{U}^+(\lambda)$ satisfies $b_1 = 1 + \lambda$, then $b_2 = \lambda$,
$b_n = 0$ for all $n \ge 3$, and $f(z) = f_\lambda(z)$ on `Metric.ball 0 1`. -/
theorem theorem_B_extremal_eq_of_b1 {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) (hb1 : invQuotCoeff f 1 = 1 + lam) :
    invQuotCoeff f 2 = lam ∧
      (∀ n : ℕ, 3 ≤ n → invQuotCoeff f n = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = extremalFun lam z := by
  have hfP := hf.hasNonnegInvQuotCoeffs
  have hsum_b : Summable (fun n : ℕ ↦ invQuotCoeff f (n + 2)) :=
    hf.summable_invQuotCoeff_two_add hlam0
  have hsum_w : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2)) :=
    hf.summable_weighted hlam0
  have htail_le : (∑' n : ℕ, invQuotCoeff f (n + 2)) ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) :=
    hsum_b.tsum_le_tsum (fun n ↦ by
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact le_mul_of_one_le_left (hfP.invQuotCoeff_nonneg _) hn) hsum_w
  have hsplit : invQuotCoeff f 2 + invQuotCoeff f 3 + ∑' n : ℕ, invQuotCoeff f (n + 4) =
      ∑' n : ℕ, invQuotCoeff f (n + 2) := by
    simpa [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_assoc] using
      hsum_b.sum_add_tsum_nat_add 2
  have halt := hf.b1_le_one_add_alternating_tail hlam0
  have hweighted := hf.tsum_weighted_le hlam0
  have hb3_nonneg : 0 ≤ invQuotCoeff f 3 := hfP.invQuotCoeff_nonneg 3
  have hb3_zero : invQuotCoeff f 3 = 0 := by linarith
  have htsum_eq : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2)) =
      ∑' n : ℕ, invQuotCoeff f (n + 2) := by linarith
  let d : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) * invQuotCoeff f (n + 2) - invQuotCoeff f (n + 2)
  have hdiff_sum : Summable d := hsum_w.sub hsum_b
  have hdiff_tsum : ∑' n : ℕ, d n = 0 := by
    dsimp [d]
    rw [hsum_w.tsum_sub hsum_b, htsum_eq, sub_self]
  have hdiff_nonneg : ∀ n : ℕ, 0 ≤ d n := fun n ↦ by
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    dsimp [d]
    nlinarith [hfP.invQuotCoeff_nonneg (n + 2)]
  have hterm_zero : ∀ n : ℕ, d n = 0 := fun n ↦ by
    have hle : d n ≤ 0 := by
      have h1 := (hdiff_sum.sum_le_tsum {n} fun k _ ↦ hdiff_nonneg k).trans_eq hdiff_tsum
      simpa using h1
    linarith [hdiff_nonneg n]
  have hge3 : ∀ n : ℕ, 3 ≤ n → invQuotCoeff f n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases m with _ | k
    · simpa using hb3_zero
    · have hz := hterm_zero (k + 2)
      have hmul : ((k + 2 : ℕ) : ℝ) * invQuotCoeff f (k + 2 + 2) = 0 := by
        dsimp [d] at hz; push_cast at hz ⊢; linarith
      have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      simpa only [show k + 2 + 2 = k + 1 + 3 by omega] using
        (mul_eq_zero.mp hmul).resolve_left hne
  have hb2_eq : invQuotCoeff f 2 = lam := by
    have hsplit1 : invQuotCoeff f 2 + ∑' n : ℕ, invQuotCoeff f (n + 3) =
        ∑' n : ℕ, invQuotCoeff f (n + 2) := by
      simpa [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
        hsum_b.sum_add_tsum_nat_add 1
    have hfun : (fun n : ℕ ↦ invQuotCoeff f (n + 3)) = fun _ ↦ 0 := by
      ext n; exact hge3 (n + 3) (by omega)
    have htail3 : ∑' n : ℕ, invQuotCoeff f (n + 3) = 0 := by rw [hfun, tsum_zero]
    linarith
  refine ⟨hb2_eq, hge3, fun z hz ↦ ?_⟩
  have hsum_q := hfP.hasSum_invQuotFun hz
  have hq_poly : HasSum (fun n : ℕ ↦ (invQuotCoeff f n : ℂ) * z ^ n)
      (∑ i ∈ Finset.range 3, (invQuotCoeff f i : ℂ) * z ^ i) := by
    refine (hasSum_nat_add_iff' 3).mp ?_
    rw [sub_self]
    convert (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0) using 1
    ext n
    simp [hge3 (n + 3) (by omega)]
  have hq_eq : invQuotFun f z = 1 + (1 + (lam : ℂ)) * z + (lam : ℂ) * z ^ 2 := by
    have huniq := hsum_q.unique hq_poly
    rw [huniq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      invQuotCoeff_zero hfP.isNormalizedAnalytic, hb1, hb2_eq, ofReal_one, ofReal_add,
      pow_zero, pow_one, mul_one]
  have hd_eq : dslope f 0 z = (1 + (1 + (lam : ℂ)) * z + (lam : ℂ) * z ^ 2)⁻¹ := by
    rw [← hq_eq, invQuotFun_apply, inv_inv]
  rw [hfP.isNormalizedAnalytic.eq_mul_dslope z, hd_eq, ← div_eq_mul_inv, extremalFun_apply]

/-- **Theorem B (`main.tex:255–262`), extremal uniqueness**: if $f \in \mathcal{U}^+(\lambda)$
with $0 < \lambda \le 1$ satisfies $a_2 = -(1 + \lambda)$, then $b_2 = \lambda$, $b_n = 0$ for
$n \ge 3$, and $f(z) = f_\lambda(z)$ on `Metric.ball 0 1`. -/
theorem theorem_B_extremal_eq {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) (ha2 : (taylorCoeffZero f 2).re = -(1 + lam)) :
    invQuotCoeff f 2 = lam ∧
      (∀ n : ℕ, 3 ≤ n → invQuotCoeff f n = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = extremalFun lam z := by
  have hb1 : invQuotCoeff f 1 = 1 + lam := by
    rw [hf.hasNonnegInvQuotCoeffs.taylorCoeffZero_two_eq, neg_re, ofReal_re] at ha2
    linarith
  exact theorem_B_extremal_eq_of_b1 hlam0 hlam1 hf hb1

/-- Sharpness of Theorem B for $0 < \lambda \le 1$: `extremalFun lam` achieves
$a_2 = -(1 + \lambda)$ and `invQuotPoly4 0 0 0 (lam / 3)` achieves $a_2 = 0$. -/
theorem theorem_B_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (IsClassUPlus lam (extremalFun lam) ∧
        taylorCoeffZero (extremalFun lam) 2 = -((1 + lam : ℝ) : ℂ)) ∧
      (IsClassUPlus lam (invQuotPoly4 0 0 0 (lam / 3)) ∧
        taylorCoeffZero (invQuotPoly4 0 0 0 (lam / 3)) 2 = 0) := by
  have he := isClassUPlus_extremalFun hlam0 hlam1
  obtain ⟨he1, -, -, -⟩ := invQuotCoeff_extremalFun hlam0 hlam1
  have hz := isClassUPlus_invQuotPoly4_zero_tail hlam0 hlam1
  obtain ⟨hz1, -, -, -⟩ := invQuotCoeff_invQuotPoly4_zero_tail hlam0 hlam1
  refine ⟨⟨he, ?_⟩, ⟨hz, ?_⟩⟩
  · rw [he.hasNonnegInvQuotCoeffs.taylorCoeffZero_two_eq, he1]
  · rw [hz.hasNonnegInvQuotCoeffs.taylorCoeffZero_two_eq, hz1, ofReal_zero, neg_zero]

end TheoremB

/-! ### Theorem A (`[OT-2020-1]` for $\mathcal{S}^+ = \mathcal{U}^+$) -/

section TheoremA

/-- **Theorem A (`main.tex:233–237`)**: coefficient bounds on $a_2, a_3, a_4, a_5$ for
$f \in \mathcal{S}^+ = \mathcal{U}^+$. Note that the $-9/4 \le a_5$ bound is valid but not sharp;
see `theorem_A_a5_ge_neg_five_fourths` for the sharp bound $-5/4 \le a_5$. -/
theorem theorem_A_bounds {f : ℂ → ℂ} (hf : IsSchlichtPlus f) :
    ((taylorCoeffZero f 2).im = 0 ∧
      -2 ≤ (taylorCoeffZero f 2).re ∧ (taylorCoeffZero f 2).re ≤ 0) ∧
    ((taylorCoeffZero f 3).im = 0 ∧
      -1 ≤ (taylorCoeffZero f 3).re ∧ (taylorCoeffZero f 3).re ≤ 3) ∧
    ((taylorCoeffZero f 4).im = 0 ∧
      -4 ≤ (taylorCoeffZero f 4).re ∧
        (taylorCoeffZero f 4).re ≤ (4 / 3 : ℝ) * Real.sqrt (2 / 3)) ∧
    ((taylorCoeffZero f 5).im = 0 ∧
      -(9 / 4 : ℝ) ≤ (taylorCoeffZero f 5).re ∧ (taylorCoeffZero f 5).re ≤ 5) := by
  have hfU : IsClassUPlus 1 f := isSchlichtPlus_iff_isClassUPlus_one.mp hf
  have hfP := hf.hasNonnegInvQuotCoeffs
  obtain ⟨⟨hb₁, hb₂, hb₃, -⟩, hb1_le_raw, hb2_le, -, -, -⟩ := isClassUPlus_b_bounds one_pos hfU
  have hb1_le : invQuotCoeff f 1 ≤ 2 := by linarith
  have hb1_half := hfU.b1_le_one_add_half_sum one_pos
  have ha2_re : (taylorCoeffZero f 2).re = -invQuotCoeff f 1 := by
    rw [hfP.taylorCoeffZero_two_eq, neg_re, ofReal_re]
  have ha3_re : (taylorCoeffZero f 3).re = -invQuotCoeff f 2 + invQuotCoeff f 1 ^ 2 := by
    rw [hfP.taylorCoeffZero_three_eq, ofReal_re]
  have ha3_upper : (taylorCoeffZero f 3).re ≤ 3 := by
    rw [ha3_re]
    nlinarith [sq_nonneg (1 - invQuotCoeff f 2)]
  have ha4_lower : -4 ≤ (taylorCoeffZero f 4).re := by
    have h := neg_taylorCoeffZero_four_le_geom one_pos hfU
    norm_num at h
    exact h
  have ha4_upper : (taylorCoeffZero f 4).re ≤ (4 / 3 : ℝ) * Real.sqrt (2 / 3) := by
    rw [hfP.taylorCoeffZero_four_eq, ofReal_re]
    set b₁ := invQuotCoeff f 1
    set b₂ := invQuotCoeff f 2
    let s : ℝ := Real.sqrt (2 / 3)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
    have hid : (4 / 3 : ℝ) * s - (2 * b₁ - b₁ ^ 3) = (b₁ - s) ^ 2 * (b₁ + 2 * s) := by
      have hs3 : s ^ 3 = (2 / 3 : ℝ) * s := by calc
        s ^ 3 = s ^ 2 * s := by ring
        _ = (2 / 3 : ℝ) * s := by rw [hs2]
      calc (4 / 3 : ℝ) * s - (2 * b₁ - b₁ ^ 3)
          = b₁ ^ 3 - 3 * s ^ 2 * b₁ + 2 * s ^ 3 := by rw [hs2, hs3]; ring
        _ = (b₁ - s) ^ 2 * (b₁ + 2 * s) := by ring
    have hdiff : 0 ≤ (4 / 3 : ℝ) * s - (2 * b₁ - b₁ ^ 3) := by rw [hid]; positivity
    have h2b : 2 * b₁ * b₂ ≤ 2 * b₁ := by nlinarith
    linarith
  have ha5_lower : -(9 / 4 : ℝ) ≤ (taylorCoeffZero f 5).re := by
    linarith [uPlus_one_a5_ge_neg_five_fourths hfU]
  have ha5_upper : (taylorCoeffZero f 5).re ≤ 5 := uPlus_one_a5_le_five hfU
  refine ⟨⟨hfP.taylorCoeffZero_im_eq_zero 2, by linarith, by linarith⟩,
    ⟨hfP.taylorCoeffZero_im_eq_zero 3, by nlinarith, ha3_upper⟩,
    ⟨hfP.taylorCoeffZero_im_eq_zero 4, ha4_lower, ha4_upper⟩,
    ⟨hfP.taylorCoeffZero_im_eq_zero 5, ha5_lower, ha5_upper⟩⟩

/-- Sharp lower bound on $a_5$ for $f \in \mathcal{S}^+ = \mathcal{U}^+(1)$:
$-5/4 \le a_5$ (sharpening the non-sharp $-9/4$ bound in Theorem A). -/
theorem theorem_A_a5_ge_neg_five_fourths {f : ℂ → ℂ} (hf : IsSchlichtPlus f) :
    -(5 / 4 : ℝ) ≤ (taylorCoeffZero f 5).re :=
  uPlus_one_a5_ge_neg_five_fourths (isSchlichtPlus_iff_isClassUPlus_one.mp hf)

/-- Sharpness witnesses for Theorem A (`a₂`, `a₃`, `a₄` upper/lower, `a₅` upper `5`, and
`a₅` sharp lower `-5/4`). -/
theorem theorem_A_sharp :
    (IsSchlichtPlus (extremalFun 1) ∧
        (taylorCoeffZero (extremalFun 1) 2).re = -2 ∧
        (taylorCoeffZero (extremalFun 1) 3).re = 3 ∧
        (taylorCoeffZero (extremalFun 1) 4).re = -4 ∧
        (taylorCoeffZero (extremalFun 1) 5).re = 5) ∧
      (IsSchlichtPlus (invQuotPoly4 0 0 0 0) ∧
        (taylorCoeffZero (invQuotPoly4 0 0 0 0) 2).re = 0) ∧
      (IsSchlichtPlus (invQuotPoly4 0 1 0 0) ∧
        (taylorCoeffZero (invQuotPoly4 0 1 0 0) 3).re = -1) ∧
      (IsSchlichtPlus (invQuotPoly4 (Real.sqrt (2 / 3)) 1 0 0) ∧
        (taylorCoeffZero (invQuotPoly4 (Real.sqrt (2 / 3)) 1 0 0) 4).re =
          (4 / 3 : ℝ) * Real.sqrt (2 / 3)) ∧
      (IsSchlichtPlus (invQuotPoly4 (Real.sqrt (3 / 2)) 1 0 0) ∧
        (taylorCoeffZero (invQuotPoly4 (Real.sqrt (3 / 2)) 1 0 0) 5).re = -(5 / 4 : ℝ)) := by
  have heU := isClassUPlus_extremalFun one_pos le_rfl
  have heS : IsSchlichtPlus (extremalFun 1) := heU.isSchlichtPlus le_rfl
  obtain ⟨he1, he2, he3, he4⟩ := invQuotCoeff_extremalFun one_pos le_rfl
  have hzU : IsClassUPlus 1 (invQuotPoly4 0 0 0 0) :=
    isClassUPlus_invQuotPoly4 one_pos le_rfl le_rfl le_rfl le_rfl (by norm_num)
      fun z _ ↦ invQuotPoly4_zero_ne z
  have hzS : IsSchlichtPlus (invQuotPoly4 0 0 0 0) := hzU.isSchlichtPlus le_rfl
  obtain ⟨hz1, -, -, -, -⟩ := invQuotCoeff_invQuotPoly4 fun z _ ↦ invQuotPoly4_zero_ne z
  have hq0U := isClassUPlus_invQuotPoly4_quad le_rfl (by norm_num)
  have hq0S : IsSchlichtPlus (invQuotPoly4 0 1 0 0) := hq0U.isSchlichtPlus le_rfl
  obtain ⟨hq01, hq02, -, -⟩ := invQuotCoeff_invQuotPoly4_quad le_rfl (by norm_num)
  have h23_nonneg : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  have h23_lt : Real.sqrt (2 / 3) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h23_sq : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hq23U := isClassUPlus_invQuotPoly4_quad h23_nonneg h23_lt
  have hq23S : IsSchlichtPlus (invQuotPoly4 (Real.sqrt (2 / 3)) 1 0 0) :=
    hq23U.isSchlichtPlus le_rfl
  obtain ⟨hq231, hq232, hq233, -⟩ := invQuotCoeff_invQuotPoly4_quad h23_nonneg h23_lt
  have h32_nonneg : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
  have h32_lt : Real.sqrt (3 / 2) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h32_sq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hq32U := isClassUPlus_invQuotPoly4_quad h32_nonneg h32_lt
  have hq32S : IsSchlichtPlus (invQuotPoly4 (Real.sqrt (3 / 2)) 1 0 0) :=
    hq32U.isSchlichtPlus le_rfl
  obtain ⟨hq321, hq322, hq323, hq324⟩ := invQuotCoeff_invQuotPoly4_quad h32_nonneg h32_lt
  refine ⟨⟨heS, ?_, ?_, ?_, ?_⟩, ⟨hzS, ?_⟩, ⟨hq0S, ?_⟩, ⟨hq23S, ?_⟩, ⟨hq32S, ?_⟩⟩
  · rw [heS.hasNonnegInvQuotCoeffs.taylorCoeffZero_two_eq, he1, neg_re, ofReal_re]; norm_num
  · rw [heS.hasNonnegInvQuotCoeffs.taylorCoeffZero_three_eq, he1, he2, ofReal_re]; norm_num
  · rw [heS.hasNonnegInvQuotCoeffs.taylorCoeffZero_four_eq, he1, he2, he3, ofReal_re]; norm_num
  · rw [heS.hasNonnegInvQuotCoeffs.taylorCoeffZero_five_eq, he1, he2, he3, he4, ofReal_re]
    norm_num
  · rw [hzS.hasNonnegInvQuotCoeffs.taylorCoeffZero_two_eq, hz1, neg_re, ofReal_re, neg_zero]
  · rw [hq0S.hasNonnegInvQuotCoeffs.taylorCoeffZero_three_eq, hq01, hq02, ofReal_re]; norm_num
  · rw [hq23S.hasNonnegInvQuotCoeffs.taylorCoeffZero_four_eq, hq231, hq232, hq233, ofReal_re]
    calc -(0 : ℝ) + 2 * Real.sqrt (2 / 3) * 1 - Real.sqrt (2 / 3) ^ 3
        = 2 * Real.sqrt (2 / 3) - Real.sqrt (2 / 3) ^ 2 * Real.sqrt (2 / 3) := by ring
      _ = (4 / 3 : ℝ) * Real.sqrt (2 / 3) := by rw [h23_sq]; ring
  · rw [hq32S.hasNonnegInvQuotCoeffs.taylorCoeffZero_five_eq, hq321, hq322, hq323, hq324,
      ofReal_re, show Real.sqrt (3 / 2) ^ 4 = (Real.sqrt (3 / 2) ^ 2) ^ 2 by ring, h32_sq]
    norm_num

end TheoremA

/-! ### Theorem 1 (`\label{th-1}`, inverse Taylor coefficients $A_2, A_3, A_4$) -/

section TheoremOne

/-- **Theorem 1 (`\label{th-1}`, `main.tex:291–300`)**: sharp bounds on the inverse Taylor
coefficients $A_2, A_3, A_4$ (`invTaylorCoeff`) for $f \in \mathcal{U}^+(\lambda)$,
$0 < \lambda \le 1$, proved without any subordination hypothesis. -/
theorem theorem_one {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    ((invTaylorCoeff f 2).im = 0 ∧
      0 ≤ (invTaylorCoeff f 2).re ∧ (invTaylorCoeff f 2).re ≤ 1 + lam) ∧
    ((invTaylorCoeff f 3).im = 0 ∧
      0 ≤ (invTaylorCoeff f 3).re ∧ (invTaylorCoeff f 3).re ≤ 1 + 3 * lam + lam ^ 2) ∧
    ((invTaylorCoeff f 4).im = 0 ∧
      0 ≤ (invTaylorCoeff f 4).re ∧
        (invTaylorCoeff f 4).re ≤ (1 + lam) * (1 + 5 * lam + lam ^ 2)) := by
  have hfP := hf.hasNonnegInvQuotCoeffs
  obtain ⟨⟨hb₁, hb₂, hb₃, -⟩, hb1_le, hb2_le, -, hb23, -⟩ := isClassUPlus_b_bounds hlam0 hf
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  have hA2 : invTaylorCoeff f 2 = (b₁ : ℂ) := hfP.invTaylorCoeff_two_eq
  have hA3 : invTaylorCoeff f 3 = ((b₂ + b₁ ^ 2 : ℝ) : ℂ) := hfP.invTaylorCoeff_three_eq
  have hA4 : invTaylorCoeff f 4 = ((b₃ + 3 * b₁ * b₂ + b₁ ^ 3 : ℝ) : ℂ) :=
    hfP.invTaylorCoeff_four_eq
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hA2, ofReal_im]
  · rw [hA2, ofReal_re]; exact hb₁
  · rw [hA2, ofReal_re]; exact hb1_le
  · rw [hA3, ofReal_im]
  · rw [hA3, ofReal_re]; positivity
  · rw [hA3, ofReal_re]; nlinarith
  · rw [hA4, ofReal_im]
  · rw [hA4, ofReal_re]; positivity
  · rw [hA4, ofReal_re]
    have h1 : b₃ ≤ (lam - b₂) / 2 := by linarith
    have h2 : 3 * b₁ * b₂ ≤ 3 * (1 + lam) * b₂ := by nlinarith
    have h3 : b₁ ^ 3 ≤ (1 + lam) ^ 3 := pow_le_pow_left₀ hb₁ hb1_le 3
    nlinarith

/-- **Theorem 1 (`\label{th-1}`, global inverse form)**: identical sharp bounds for the Taylor
coefficients of `Function.invFunOn f (Metric.ball 0 1)` at `0`. -/
theorem theorem_one_invFunOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    ((taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2).im = 0 ∧
      0 ≤ (taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2).re ∧
        (taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2).re ≤ 1 + lam) ∧
    ((taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3).im = 0 ∧
      0 ≤ (taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3).re ∧
        (taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3).re ≤
          1 + 3 * lam + lam ^ 2) ∧
    ((taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4).im = 0 ∧
      0 ≤ (taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4).re ∧
        (taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4).re ≤
          (1 + lam) * (1 + 5 * lam + lam ^ 2)) := by
  have hfS := hf.isSchlicht hlam1
  rw [← hfS.invTaylorCoeff_eq_invFunOn 2, ← hfS.invTaylorCoeff_eq_invFunOn 3,
    ← hfS.invTaylorCoeff_eq_invFunOn 4]
  exact theorem_one hlam0 hlam1 hf

/-- Sharpness of Theorem 1: `extremalFun lam` attains all three upper bounds and
`invQuotPoly4 0 0 0 (lam / 3)` attains all three lower bounds (`0`), for both `invTaylorCoeff`
and `taylorCoeffZero (Function.invFunOn _ (Metric.ball 0 1))`. -/
theorem theorem_one_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (IsClassUPlus lam (extremalFun lam) ∧
        invTaylorCoeff (extremalFun lam) 2 = ((1 + lam : ℝ) : ℂ) ∧
        invTaylorCoeff (extremalFun lam) 3 = ((1 + 3 * lam + lam ^ 2 : ℝ) : ℂ) ∧
        invTaylorCoeff (extremalFun lam) 4 = (((1 + lam) * (1 + 5 * lam + lam ^ 2) : ℝ) : ℂ) ∧
        taylorCoeffZero (Function.invFunOn (extremalFun lam) (Metric.ball 0 1)) 2 =
          ((1 + lam : ℝ) : ℂ) ∧
        taylorCoeffZero (Function.invFunOn (extremalFun lam) (Metric.ball 0 1)) 3 =
          ((1 + 3 * lam + lam ^ 2 : ℝ) : ℂ) ∧
        taylorCoeffZero (Function.invFunOn (extremalFun lam) (Metric.ball 0 1)) 4 =
          (((1 + lam) * (1 + 5 * lam + lam ^ 2) : ℝ) : ℂ)) ∧
      (IsClassUPlus lam (invQuotPoly4 0 0 0 (lam / 3)) ∧
        invTaylorCoeff (invQuotPoly4 0 0 0 (lam / 3)) 2 = 0 ∧
        invTaylorCoeff (invQuotPoly4 0 0 0 (lam / 3)) 3 = 0 ∧
        invTaylorCoeff (invQuotPoly4 0 0 0 (lam / 3)) 4 = 0 ∧
        taylorCoeffZero (Function.invFunOn (invQuotPoly4 0 0 0 (lam / 3)) (Metric.ball 0 1)) 2 =
          0 ∧
        taylorCoeffZero (Function.invFunOn (invQuotPoly4 0 0 0 (lam / 3)) (Metric.ball 0 1)) 3 =
          0 ∧
        taylorCoeffZero (Function.invFunOn (invQuotPoly4 0 0 0 (lam / 3)) (Metric.ball 0 1)) 4 =
          0) := by
  have heU := isClassUPlus_extremalFun hlam0 hlam1
  have heS := heU.isSchlicht hlam1
  obtain ⟨he1, he2, he3, -⟩ := invQuotCoeff_extremalFun hlam0 hlam1
  have hzU := isClassUPlus_invQuotPoly4_zero_tail hlam0 hlam1
  have hzS := hzU.isSchlicht hlam1
  obtain ⟨hz1, hz2, hz3, -⟩ := invQuotCoeff_invQuotPoly4_zero_tail hlam0 hlam1
  have heA2 : invTaylorCoeff (extremalFun lam) 2 = ((1 + lam : ℝ) : ℂ) := by
    rw [heU.hasNonnegInvQuotCoeffs.invTaylorCoeff_two_eq, he1]
  have heA3 : invTaylorCoeff (extremalFun lam) 3 = ((1 + 3 * lam + lam ^ 2 : ℝ) : ℂ) := by
    rw [heU.hasNonnegInvQuotCoeffs.invTaylorCoeff_three_eq, he1, he2]; push_cast; ring
  have heA4 : invTaylorCoeff (extremalFun lam) 4 =
      (((1 + lam) * (1 + 5 * lam + lam ^ 2) : ℝ) : ℂ) := by
    rw [heU.hasNonnegInvQuotCoeffs.invTaylorCoeff_four_eq, he1, he2, he3]; push_cast; ring
  have hzA2 : invTaylorCoeff (invQuotPoly4 0 0 0 (lam / 3)) 2 = 0 := by
    rw [hzU.hasNonnegInvQuotCoeffs.invTaylorCoeff_two_eq, hz1, ofReal_zero]
  have hzA3 : invTaylorCoeff (invQuotPoly4 0 0 0 (lam / 3)) 3 = 0 := by
    rw [hzU.hasNonnegInvQuotCoeffs.invTaylorCoeff_three_eq, hz1, hz2]; norm_num
  have hzA4 : invTaylorCoeff (invQuotPoly4 0 0 0 (lam / 3)) 4 = 0 := by
    rw [hzU.hasNonnegInvQuotCoeffs.invTaylorCoeff_four_eq, hz1, hz2, hz3]; norm_num
  refine ⟨⟨heU, heA2, heA3, heA4, ?_, ?_, ?_⟩, ⟨hzU, hzA2, hzA3, hzA4, ?_, ?_, ?_⟩⟩
  · rw [← heS.invTaylorCoeff_eq_invFunOn 2, heA2]
  · rw [← heS.invTaylorCoeff_eq_invFunOn 3, heA3]
  · rw [← heS.invTaylorCoeff_eq_invFunOn 4, heA4]
  · rw [← hzS.invTaylorCoeff_eq_invFunOn 2, hzA2]
  · rw [← hzS.invTaylorCoeff_eq_invFunOn 3, hzA3]
  · rw [← hzS.invTaylorCoeff_eq_invFunOn 4, hzA4]

end TheoremOne

/-! ### Remarks 1 and 2 (`\eqref{cond}`) -/

section Remarks

/-- The subordination condition `\eqref{cond}` from Remark 1 (`main.tex:384`):
$f(z)/z \prec \frac{1}{(1+z)(1+\lambda z)}$ on `Metric.ball 0 1`, formalized via `dslope f 0`. -/
def SatisfiesSubordCond (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  IsSubordinate (dslope f 0) (fun z ↦ 1 / ((1 + z) * (1 + (lam : ℂ) * z)))

/-- Definitional formula for `SatisfiesSubordCond`. -/
theorem satisfiesSubordCond_def (lam : ℝ) (f : ℂ → ℂ) :
    SatisfiesSubordCond lam f ↔
      IsSubordinate (dslope f 0) (fun z ↦ 1 / ((1 + z) * (1 + (lam : ℂ) * z))) := by
  rw [SatisfiesSubordCond]

/-- Definitional characterization of `SatisfiesSubordCond`. -/
@[simp, grind =]
theorem satisfiesSubordCond_iff (lam : ℝ) (f : ℂ → ℂ) :
    SatisfiesSubordCond lam f ↔
      IsSubordinate (dslope f 0) (fun z ↦ 1 / ((1 + z) * (1 + (lam : ℂ) * z))) := by
  rw [SatisfiesSubordCond]

/-- The extremal function `extremalFun lam` satisfies `SatisfiesSubordCond lam` (with Schwarz map
`ω = id`). While `theorem_one` proves `\eqref{e8}` without assuming `SatisfiesSubordCond`,
`extremalFun lam` satisfies `\eqref{cond}`. -/
theorem satisfiesSubordCond_extremalFun {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    SatisfiesSubordCond lam (extremalFun lam) := by
  have heA := (isClassUPlus_extremalFun hlam0 hlam1).hasNonnegInvQuotCoeffs.isNormalizedAnalytic
  rw [satisfiesSubordCond_iff, isSubordinate_iff]
  refine ⟨id, isSchwarzMap_id, fun z _ ↦ ?_⟩
  simp only [Function.comp_apply, id_eq]
  by_cases hz0 : z = 0
  · subst hz0
    rw [heA.dslope_zero]
    norm_num
  · rw [heA.dslope_eq_div hz0, extremalFun_apply]
    have hfac : 1 + (1 + (lam : ℂ)) * z + (lam : ℂ) * z ^ 2 = (1 + z) * (1 + (lam : ℂ) * z) := by
      ring
    rw [hfac, div_div_cancel_left₀ hz0, one_div]

/-- No constant function satisfies `SatisfiesSubordCond lam`. -/
theorem not_satisfiesSubordCond_const (lam : ℝ) (c : ℂ) :
    ¬ SatisfiesSubordCond lam (fun _ ↦ c) := fun h ↦ by
  have h0 := (satisfiesSubordCond_iff lam _).mp h |>.map_zero_eq
  simp only [dslope_same, deriv_const, mul_zero, add_zero, mul_one, div_one] at h0
  exact zero_ne_one h0

/-- **Remark 2 (`main.tex:390–391`), bounds on $a_3$**: for $0 < \lambda \le 1$ and
$f \in \mathcal{U}^+(\lambda)$, $a_3$ is real with
$-\lambda \le a_3 \le 1 + \lambda + \lambda^2$. -/
theorem remark_two_a3_bounds {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    (taylorCoeffZero f 3).im = 0 ∧
      -lam ≤ (taylorCoeffZero f 3).re ∧
      (taylorCoeffZero f 3).re ≤ 1 + lam + lam ^ 2 := by
  have hfP := hf.hasNonnegInvQuotCoeffs
  obtain ⟨⟨hb₁, hb₂, -, -⟩, -, hb2_le, -, -, -⟩ := isClassUPlus_b_bounds hlam0 hf
  have hb1_half := hf.b1_le_one_add_half_sum hlam0
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  have ha3_re : (taylorCoeffZero f 3).re = -b₂ + b₁ ^ 2 := by
    rw [hfP.taylorCoeffZero_three_eq, ofReal_re]
  refine ⟨hfP.taylorCoeffZero_im_eq_zero 3, ?_, ?_⟩
  · rw [ha3_re]; nlinarith
  · rw [ha3_re]
    have hsq : b₁ ^ 2 ≤ (1 + (lam + b₂) / 2) ^ 2 := by nlinarith
    have hquad : (1 + (lam + b₂) / 2) ^ 2 - b₂ ≤ 1 + lam + lam ^ 2 := by
      have hid : (1 + lam + lam ^ 2) - ((1 + (lam + b₂) / 2) ^ 2 - b₂) =
          (lam - b₂) * (3 * lam + b₂) / 4 := by ring
      have hpos : 0 ≤ (lam - b₂) * (3 * lam + b₂) / 4 := by positivity
      linarith
    linarith

/-- Sharpness of Remark 2 for $a_3$: `extremalFun lam` attains $1 + \lambda + \lambda^2$ and
`invQuotPoly4 0 lam 0 0` attains $-\lambda$. -/
theorem remark_two_a3_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (IsClassUPlus lam (extremalFun lam) ∧
        taylorCoeffZero (extremalFun lam) 3 = ((1 + lam + lam ^ 2 : ℝ) : ℂ)) ∧
      (IsClassUPlus lam (invQuotPoly4 0 lam 0 0) ∧
        taylorCoeffZero (invQuotPoly4 0 lam 0 0) 3 = ((-lam : ℝ) : ℂ)) := by
  have heU := isClassUPlus_extremalFun hlam0 hlam1
  obtain ⟨he1, he2, -, -⟩ := invQuotCoeff_extremalFun hlam0 hlam1
  have hlU := isClassUPlus_invQuotPoly4_b2 hlam0 hlam1
  obtain ⟨hl1, hl2, -, -⟩ := invQuotCoeff_invQuotPoly4_b2 hlam0 hlam1
  refine ⟨⟨heU, ?_⟩, ⟨hlU, ?_⟩⟩
  · rw [heU.hasNonnegInvQuotCoeffs.taylorCoeffZero_three_eq, he1, he2]; push_cast; ring
  · rw [hlU.hasNonnegInvQuotCoeffs.taylorCoeffZero_three_eq, hl1, hl2]; push_cast; ring

/-- **Remark 2 (`main.tex:392–402`), bounds on $a_4$**: for $0 < \lambda \le 1$ and
$f \in \mathcal{U}^+(\lambda)$, $a_4$ is real, $-(1 + \lambda + \lambda^2 + \lambda^3) \le a_4$,
and $|a_4| \le 1 + \lambda + \lambda^2 + \lambda^3$ independently of `\eqref{cond}`. -/
theorem remark_two_a4_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    (taylorCoeffZero f 4).im = 0 ∧
      -(1 + lam + lam ^ 2 + lam ^ 3) ≤ (taylorCoeffZero f 4).re ∧
      ‖taylorCoeffZero f 4‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 := by
  have him : (taylorCoeffZero f 4).im = 0 :=
    hf.hasNonnegInvQuotCoeffs.taylorCoeffZero_im_eq_zero 4
  have hlow := neg_taylorCoeffZero_four_le_geom hlam0 hf
  have hup := uPlus_a4_le_geom hlam0 hlam1 hf
  have hnorm : ‖taylorCoeffZero f 4‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 := by
    have hreal : taylorCoeffZero f 4 = ((taylorCoeffZero f 4).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨hlow, hup⟩
  exact ⟨him, hlow, hnorm⟩

/-- Sharpness of Remark 2 for $a_4$: `extremalFun lam` attains
$-(1 + \lambda + \lambda^2 + \lambda^3)$ and $|a_4| = 1 + \lambda + \lambda^2 + \lambda^3$. -/
theorem remark_two_a4_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsClassUPlus lam (extremalFun lam) ∧
      taylorCoeffZero (extremalFun lam) 4 = ((-(1 + lam + lam ^ 2 + lam ^ 3) : ℝ) : ℂ) ∧
      ‖taylorCoeffZero (extremalFun lam) 4‖ = 1 + lam + lam ^ 2 + lam ^ 3 := by
  have heU := isClassUPlus_extremalFun hlam0 hlam1
  obtain ⟨he1, he2, he3, -⟩ := invQuotCoeff_extremalFun hlam0 hlam1
  have ha4 : taylorCoeffZero (extremalFun lam) 4 =
      ((-(1 + lam + lam ^ 2 + lam ^ 3) : ℝ) : ℂ) := by
    rw [heU.hasNonnegInvQuotCoeffs.taylorCoeffZero_four_eq, he1, he2, he3]
    push_cast; ring
  have hnorm : ‖taylorCoeffZero (extremalFun lam) 4‖ = 1 + lam + lam ^ 2 + lam ^ 3 := by
    rw [ha4, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  exact ⟨heU, ha4, hnorm⟩

end Remarks

/-! ### Theorem 2 and Corollary 1 (`main.tex:436–455`, inverse logarithmic coefficients) -/

section TheoremTwoAndCorollaryOne

/-- **Theorem 2 (`main.tex:436–444`)**: sharp bounds on the inverse logarithmic coefficients
$\Gamma_1, \Gamma_2, \Gamma_3$ (`invLogCoeff`) for $f \in \mathcal{U}^+(\lambda)$,
$0 < \lambda \le 1$. -/
theorem theorem_two {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    ((invLogCoeff f 1).im = 0 ∧
      0 ≤ (invLogCoeff f 1).re ∧ (invLogCoeff f 1).re ≤ (1 + lam) / 2) ∧
    ((invLogCoeff f 2).im = 0 ∧
      0 ≤ (invLogCoeff f 2).re ∧ (invLogCoeff f 2).re ≤ (1 + 4 * lam + lam ^ 2) / 4) ∧
    ((invLogCoeff f 3).im = 0 ∧
      0 ≤ (invLogCoeff f 3).re ∧
        (invLogCoeff f 3).re ≤ (1 + lam) * (1 + 8 * lam + lam ^ 2) / 6) := by
  have hfP := hf.hasNonnegInvQuotCoeffs
  obtain ⟨⟨hb₁, hb₂, hb₃, -⟩, hb1_le, hb2_le, -, hb23, -⟩ := isClassUPlus_b_bounds hlam0 hf
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  have hG1 : invLogCoeff f 1 = ((b₁ / 2 : ℝ) : ℂ) := hfP.invLogCoeff_one_eq
  have hG2 : invLogCoeff f 2 = (((b₂ + b₁ ^ 2 / 2) / 2 : ℝ) : ℂ) := hfP.invLogCoeff_two_eq
  have hG3 : invLogCoeff f 3 = (((b₃ + 2 * b₁ * b₂ + b₁ ^ 3 / 3) / 2 : ℝ) : ℂ) :=
    hfP.invLogCoeff_three_eq
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hG1, ofReal_im]
  · rw [hG1, ofReal_re]; positivity
  · rw [hG1, ofReal_re]; linarith
  · rw [hG2, ofReal_im]
  · rw [hG2, ofReal_re]; positivity
  · rw [hG2, ofReal_re]; nlinarith
  · rw [hG3, ofReal_im]
  · rw [hG3, ofReal_re]; positivity
  · rw [hG3, ofReal_re]
    have h1 : b₃ ≤ (lam - b₂) / 2 := by linarith
    have h2 : 2 * b₁ * b₂ ≤ 2 * (1 + lam) * b₂ := by nlinarith
    have h3 : b₁ ^ 3 ≤ (1 + lam) ^ 3 := pow_le_pow_left₀ hb₁ hb1_le 3
    nlinarith

/-- **Theorem 2 (`main.tex:436–444`, global inverse form)**: identical sharp bounds for
`logCoeff (Function.invFunOn f (Metric.ball 0 1))`. -/
theorem theorem_two_invFunOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassUPlus lam f) :
    ((logCoeff (Function.invFunOn f (Metric.ball 0 1)) 1).im = 0 ∧
      0 ≤ (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 1).re ∧
        (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 1).re ≤ (1 + lam) / 2) ∧
    ((logCoeff (Function.invFunOn f (Metric.ball 0 1)) 2).im = 0 ∧
      0 ≤ (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 2).re ∧
        (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 2).re ≤
          (1 + 4 * lam + lam ^ 2) / 4) ∧
    ((logCoeff (Function.invFunOn f (Metric.ball 0 1)) 3).im = 0 ∧
      0 ≤ (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 3).re ∧
        (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 3).re ≤
          (1 + lam) * (1 + 8 * lam + lam ^ 2) / 6) := by
  have hfS := hf.isSchlicht hlam1
  rw [← hfS.invLogCoeff_eq_logCoeff_invFunOn 1, ← hfS.invLogCoeff_eq_logCoeff_invFunOn 2,
    ← hfS.invLogCoeff_eq_logCoeff_invFunOn 3]
  exact theorem_two hlam0 hlam1 hf

/-- Sharpness of Theorem 2: `extremalFun lam` attains all three upper bounds and
`invQuotPoly4 0 0 0 (lam / 3)` attains all three lower bounds (`0`), for both `invLogCoeff`
and `logCoeff (Function.invFunOn _ (Metric.ball 0 1))`. -/
theorem theorem_two_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (IsClassUPlus lam (extremalFun lam) ∧
        invLogCoeff (extremalFun lam) 1 = (((1 + lam) / 2 : ℝ) : ℂ) ∧
        invLogCoeff (extremalFun lam) 2 = (((1 + 4 * lam + lam ^ 2) / 4 : ℝ) : ℂ) ∧
        invLogCoeff (extremalFun lam) 3 =
          (((1 + lam) * (1 + 8 * lam + lam ^ 2) / 6 : ℝ) : ℂ) ∧
        logCoeff (Function.invFunOn (extremalFun lam) (Metric.ball 0 1)) 1 =
          (((1 + lam) / 2 : ℝ) : ℂ) ∧
        logCoeff (Function.invFunOn (extremalFun lam) (Metric.ball 0 1)) 2 =
          (((1 + 4 * lam + lam ^ 2) / 4 : ℝ) : ℂ) ∧
        logCoeff (Function.invFunOn (extremalFun lam) (Metric.ball 0 1)) 3 =
          (((1 + lam) * (1 + 8 * lam + lam ^ 2) / 6 : ℝ) : ℂ)) ∧
      (IsClassUPlus lam (invQuotPoly4 0 0 0 (lam / 3)) ∧
        invLogCoeff (invQuotPoly4 0 0 0 (lam / 3)) 1 = 0 ∧
        invLogCoeff (invQuotPoly4 0 0 0 (lam / 3)) 2 = 0 ∧
        invLogCoeff (invQuotPoly4 0 0 0 (lam / 3)) 3 = 0 ∧
        logCoeff (Function.invFunOn (invQuotPoly4 0 0 0 (lam / 3)) (Metric.ball 0 1)) 1 = 0 ∧
        logCoeff (Function.invFunOn (invQuotPoly4 0 0 0 (lam / 3)) (Metric.ball 0 1)) 2 = 0 ∧
        logCoeff (Function.invFunOn (invQuotPoly4 0 0 0 (lam / 3)) (Metric.ball 0 1)) 3 = 0) := by
  have heU := isClassUPlus_extremalFun hlam0 hlam1
  have heS := heU.isSchlicht hlam1
  obtain ⟨he1, he2, he3, -⟩ := invQuotCoeff_extremalFun hlam0 hlam1
  have hzU := isClassUPlus_invQuotPoly4_zero_tail hlam0 hlam1
  have hzS := hzU.isSchlicht hlam1
  obtain ⟨hz1, hz2, hz3, -⟩ := invQuotCoeff_invQuotPoly4_zero_tail hlam0 hlam1
  have heG1 : invLogCoeff (extremalFun lam) 1 = (((1 + lam) / 2 : ℝ) : ℂ) := by
    rw [heU.hasNonnegInvQuotCoeffs.invLogCoeff_one_eq, he1]
  have heG2 : invLogCoeff (extremalFun lam) 2 = (((1 + 4 * lam + lam ^ 2) / 4 : ℝ) : ℂ) := by
    rw [heU.hasNonnegInvQuotCoeffs.invLogCoeff_two_eq, he1, he2]; push_cast; ring
  have heG3 : invLogCoeff (extremalFun lam) 3 =
      (((1 + lam) * (1 + 8 * lam + lam ^ 2) / 6 : ℝ) : ℂ) := by
    rw [heU.hasNonnegInvQuotCoeffs.invLogCoeff_three_eq, he1, he2, he3]; push_cast; ring
  have hzG1 : invLogCoeff (invQuotPoly4 0 0 0 (lam / 3)) 1 = 0 := by
    rw [hzU.hasNonnegInvQuotCoeffs.invLogCoeff_one_eq, hz1]; norm_num
  have hzG2 : invLogCoeff (invQuotPoly4 0 0 0 (lam / 3)) 2 = 0 := by
    rw [hzU.hasNonnegInvQuotCoeffs.invLogCoeff_two_eq, hz1, hz2]; norm_num
  have hzG3 : invLogCoeff (invQuotPoly4 0 0 0 (lam / 3)) 3 = 0 := by
    rw [hzU.hasNonnegInvQuotCoeffs.invLogCoeff_three_eq, hz1, hz2, hz3]; norm_num
  refine ⟨⟨heU, heG1, heG2, heG3, ?_, ?_, ?_⟩, ⟨hzU, hzG1, hzG2, hzG3, ?_, ?_, ?_⟩⟩
  · rw [← heS.invLogCoeff_eq_logCoeff_invFunOn 1, heG1]
  · rw [← heS.invLogCoeff_eq_logCoeff_invFunOn 2, heG2]
  · rw [← heS.invLogCoeff_eq_logCoeff_invFunOn 3, heG3]
  · rw [← hzS.invLogCoeff_eq_logCoeff_invFunOn 1, hzG1]
  · rw [← hzS.invLogCoeff_eq_logCoeff_invFunOn 2, hzG2]
  · rw [← hzS.invLogCoeff_eq_logCoeff_invFunOn 3, hzG3]

/-- **Corollary 1 (`main.tex:452–455`)**: specialization of Theorem 2 at $\lambda = 1$ for
$f \in \mathcal{U}^+(1) = \mathcal{U}^+ = \mathcal{S}^+$:
$0 \le \Gamma_1 \le 1$, $0 \le \Gamma_2 \le 3/2$, $0 \le \Gamma_3 \le 10/3$. -/
theorem corollary_one {f : ℂ → ℂ} (hf : IsSchlichtPlus f) :
    ((invLogCoeff f 1).im = 0 ∧ 0 ≤ (invLogCoeff f 1).re ∧ (invLogCoeff f 1).re ≤ 1) ∧
    ((invLogCoeff f 2).im = 0 ∧ 0 ≤ (invLogCoeff f 2).re ∧ (invLogCoeff f 2).re ≤ 3 / 2) ∧
    ((invLogCoeff f 3).im = 0 ∧ 0 ≤ (invLogCoeff f 3).re ∧ (invLogCoeff f 3).re ≤ 10 / 3) := by
  have h := theorem_two one_pos le_rfl (isSchlichtPlus_iff_isClassUPlus_one.mp hf)
  norm_num at h
  exact h

/-- **Corollary 1 (`main.tex:452–455`, global inverse form)**: identical sharp bounds for
`logCoeff (Function.invFunOn f (Metric.ball 0 1))` when `f ∈ IsSchlichtPlus`. -/
theorem corollary_one_invFunOn {f : ℂ → ℂ} (hf : IsSchlichtPlus f) :
    ((logCoeff (Function.invFunOn f (Metric.ball 0 1)) 1).im = 0 ∧
      0 ≤ (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 1).re ∧
      (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 1).re ≤ 1) ∧
    ((logCoeff (Function.invFunOn f (Metric.ball 0 1)) 2).im = 0 ∧
      0 ≤ (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 2).re ∧
      (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 2).re ≤ 3 / 2) ∧
    ((logCoeff (Function.invFunOn f (Metric.ball 0 1)) 3).im = 0 ∧
      0 ≤ (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 3).re ∧
      (logCoeff (Function.invFunOn f (Metric.ball 0 1)) 3).re ≤ 10 / 3) := by
  rw [← hf.isSchlicht.invLogCoeff_eq_logCoeff_invFunOn 1,
    ← hf.isSchlicht.invLogCoeff_eq_logCoeff_invFunOn 2,
    ← hf.isSchlicht.invLogCoeff_eq_logCoeff_invFunOn 3]
  exact corollary_one hf

/-- Sharpness of Corollary 1 for $\mathcal{S}^+ = \mathcal{U}^+(1)$: `extremalFun 1` attains
$(1, 3/2, 10/3)$ and `invQuotPoly4 0 0 0 (1 / 3)` attains $(0, 0, 0)$, for both `invLogCoeff`
and `logCoeff (Function.invFunOn _ (Metric.ball 0 1))`. -/
theorem corollary_one_sharp :
    (IsSchlichtPlus (extremalFun 1) ∧
        invLogCoeff (extremalFun 1) 1 = 1 ∧
        invLogCoeff (extremalFun 1) 2 = 3 / 2 ∧
        invLogCoeff (extremalFun 1) 3 = 10 / 3 ∧
        logCoeff (Function.invFunOn (extremalFun 1) (Metric.ball 0 1)) 1 = 1 ∧
        logCoeff (Function.invFunOn (extremalFun 1) (Metric.ball 0 1)) 2 = 3 / 2 ∧
        logCoeff (Function.invFunOn (extremalFun 1) (Metric.ball 0 1)) 3 = 10 / 3) ∧
      (IsSchlichtPlus (invQuotPoly4 0 0 0 (1 / 3)) ∧
        invLogCoeff (invQuotPoly4 0 0 0 (1 / 3)) 1 = 0 ∧
        invLogCoeff (invQuotPoly4 0 0 0 (1 / 3)) 2 = 0 ∧
        invLogCoeff (invQuotPoly4 0 0 0 (1 / 3)) 3 = 0 ∧
        logCoeff (Function.invFunOn (invQuotPoly4 0 0 0 (1 / 3)) (Metric.ball 0 1)) 1 = 0 ∧
        logCoeff (Function.invFunOn (invQuotPoly4 0 0 0 (1 / 3)) (Metric.ball 0 1)) 2 = 0 ∧
        logCoeff (Function.invFunOn (invQuotPoly4 0 0 0 (1 / 3)) (Metric.ball 0 1)) 3 = 0) := by
  obtain ⟨⟨heU, he1, he2, he3, he1', he2', he3'⟩,
    ⟨hzU, hz1, hz2, hz3, hz1', hz2', hz3'⟩⟩ := theorem_two_sharp one_pos le_rfl
  norm_num at he1 he2 he3 he1' he2' he3'
  exact ⟨⟨heU.isSchlichtPlus le_rfl, he1, he2, he3, he1', he2', he3'⟩,
    ⟨hzU.isSchlichtPlus le_rfl, hz1, hz2, hz3, hz1', hz2', hz3'⟩⟩

end TheoremTwoAndCorollaryOne

end Papers.arxiv_2112_15449
