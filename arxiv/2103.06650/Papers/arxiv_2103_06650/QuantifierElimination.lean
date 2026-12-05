module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.Basic

import Mathlib.Tactic

/-!
# Explicit Quantifier Elimination for Generalized R\'enyi Entropy Power Concavity

Complete quantifier elimination for `problemIII n p μ`, establishing equivalence between the
existential multiplier-and-quadratic-form condition and the explicit 8-row quantifier-free
semialgebraic description `phiFormula n p μ` (Table 1) for all integers `n ≥ 1` and reals
`p > 0` with `p ≠ 1`.

## Main declarations

- `Papers.arxiv_2103_06650.quadForm_nonneg_iff_s1_s2_s3`: equivalence between global
  nonnegativity of the reduced two-variable quadratic form and simultaneous nonnegativity of
  `s1Param`, `s2Param`, `s3Param`.
- `Papers.arxiv_2103_06650.problemIII_iff_s1_s2_s3`: elimination of the inner universal
  quantifiers in `problemIII`.
- `Papers.arxiv_2103_06650.mu3_sub_mu4`, `Papers.arxiv_2103_06650.mu1_sub_mu3`,
  `Papers.arxiv_2103_06650.mu1_sub_mu4`, `Papers.arxiv_2103_06650.mu2_sub_mu3`,
  `Papers.arxiv_2103_06650.mu2_sub_mu4`, `Papers.arxiv_2103_06650.mu4_sub_theta7`,
  `Papers.arxiv_2103_06650.mu3_sub_theta7`, `Papers.arxiv_2103_06650.theta2_sub_theta1`,
  `Papers.arxiv_2103_06650.theta1_sub_eta1`, `Papers.arxiv_2103_06650.eta1_sub_theta2`,
  `Papers.arxiv_2103_06650.theta4_sub_theta5`: algebraic difference identities.
- Special-value bridges at `p = n2Param`, `p = n1Param`, and `p = 4 / 9`.
- `Papers.arxiv_2103_06650.problemIII_of_phiFormula`,
  `Papers.arxiv_2103_06650.phiFormula_of_problemIII`,
  `Papers.arxiv_2103_06650.problemIII_iff_phi`: sufficiency, necessity, and full equivalence
  `problemIII n p μ ↔ phiFormula n p μ`.

## Source correspondence

- `arXiv:2103.06650v1`, Section 3.3, `\eqref{eq-A1}`, `\eqref{set}`, and ``:
  `quadForm_nonneg_iff_s1_s2_s3`, `problemIII_iff_s1_s2_s3`, `problemIII_iff_phi`.
- `arXiv:2103.06650v1`, Section 3.5, `\eqref{eq-m34}` and `\eqref{eq-m13}`--`\eqref{eq-c1412}`:
  algebraic difference identities, boundary-value bridges, and case analysis.

## Formalization Notes

None in the main quantifier-elimination equivalence; the transient notation `\mu_5` in the
proof prose of Section 3.5 corresponds to `\theta_7` as used in the accompanying inequalities.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_06650

section QuadraticFormReduction

private lemma quadForm_real_nonneg_iff (A1 A2 A3 : ℝ) :
    (∀ x y : ℝ, 0 ≤ A1 * x ^ 2 + A2 * x * y + A3 * y ^ 2) ↔
      (0 ≤ A1 ∧ 0 ≤ A3 ∧ A2 ^ 2 ≤ 4 * A1 * A3) := by
  constructor
  · intro h
    have hA1 : 0 ≤ A1 := by simpa using h 1 0
    have hA3 : 0 ≤ A3 := by simpa using h 0 1
    refine ⟨hA1, hA3, ?_⟩
    rcases eq_or_lt_of_le hA1 with rfl | hA1pos
    · have h0 := h (-(A3 + 1)) A2
      have hsq : A2 ^ 2 ≤ 0 := by nlinarith
      linarith
    · have h0 := h (-A2) (2 * A1)
      have hmul : 0 ≤ A1 * (4 * A1 * A3 - A2 ^ 2) := by linear_combination h0
      nlinarith
  · rintro ⟨hA1, hA3, hdisc⟩ x y
    rcases eq_or_lt_of_le hA1 with rfl | hA1pos
    · have hA2 : A2 = 0 := by nlinarith
      simp only [hA2, zero_mul, zero_add]
      exact mul_nonneg hA3 (sq_nonneg y)
    · have hmul : 0 ≤ 4 * A1 * (A1 * x ^ 2 + A2 * x * y + A3 * y ^ 2) := by
        have h1 : 0 ≤ (2 * A1 * x + A2 * y) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (4 * A1 * A3 - A2 ^ 2) * y ^ 2 :=
          mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg y)
        linear_combination h1 + h2
      nlinarith

/-- Global nonnegativity of the reduced quadratic form in `(m_2, m_5)` is equivalent to
simultaneous nonnegativity of `s1Param`, `s2Param`, and `s3Param`. -/
theorem quadForm_nonneg_iff_s1_s2_s3 {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (μ c1 : ℝ) :
    (∀ m2 m5 : ℝ,
      0 ≤ quadCoeffA1 n p μ c1 * m2 ^ 2 +
        quadCoeffA2 n p μ c1 * m2 * m5 +
        quadCoeffA3 n p μ c1 * m5 ^ 2) ↔
      (0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [quadForm_real_nonneg_iff, quadCoeffA1_eq hn0, quadCoeffA3_eq hn0]
  have hdisc_iff :
      quadCoeffA2 n p μ c1 ^ 2 ≤
        4 * (2 / (n : ℝ) * s1Param n p μ c1) * (2 / (n : ℝ) * s2Param n p μ c1) ↔
        0 ≤ s3Param n p μ c1 := by
    have hd := quadDiscriminant_eq hn0 p μ c1
    rw [quadCoeffA1_eq hn0, quadCoeffA3_eq hn0] at hd
    have hp_pos : (0 : ℝ) < p / (n : ℝ) ^ 2 := div_pos hp0 (sq_pos_of_pos hnR)
    constructor
    · intro h
      have h1 : 0 ≤ p / (n : ℝ) ^ 2 * s3Param n p μ c1 := by
        linear_combination hd + (1 / 4 : ℝ) * h
      exact nonneg_of_mul_nonneg_right h1 hp_pos
    · intro h
      have h1 : 0 ≤ p / (n : ℝ) ^ 2 * s3Param n p μ c1 := mul_nonneg hp_pos.le h
      linear_combination -4 * hd + 4 * h1
  have h2n : (0 : ℝ) < 2 / (n : ℝ) := div_pos zero_lt_two hnR
  simp only [mul_nonneg_iff_of_pos_left h2n, hdisc_iff]

/-- Quantifier-eliminated form of `problemIII` in terms of `s1Param`, `s2Param`, and `s3Param`. -/
theorem problemIII_iff_s1_s2_s3 {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (μ : ℝ) :
    problemIII n p μ ↔
      ∃ c1 : ℝ, c1 ≤ 0 ∧
        0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
        p ≥ 1 - μ / (n : ℝ) := by
  rw [problemIII_def]
  refine exists_congr fun c1 ↦ and_congr_right fun _ ↦ ?_
  rw [quadForm_nonneg_iff_s1_s2_s3 hn hp0 μ c1]
  tauto

end QuadraticFormReduction

section DifferenceIdentities

/-- Difference identity between `μ_3` and `μ_4` for `9p - 4 ≠ 0`. -/
theorem mu3_sub_mu4 {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : 9 * p - 4 ≠ 0) (c1 : ℝ) :
    mu3Param n p c1 - mu4Param n p c1 =
      4 * ((p - 1) ^ 2 * c1 + 2 * (n : ℝ)) / (9 * p - 4) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : (n : ℝ) * (9 * p - 4) ≠ 0 := mul_ne_zero hn0 hp
  rw [mu3Param_def, mu4Param_def, div_sub_div _ _ hn0 h1, div_eq_div_iff (mul_ne_zero hn0 h1) hp]
  ring

/-- Difference identity between `μ_1` and `μ_3`. -/
theorem mu1_sub_mu3 {n : ℕ} (hn : n ≠ 0) (p c1 : ℝ) :
    mu1Param n p c1 - mu3Param n p c1 = (p - 1) ^ 2 * c1 + 2 * (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mu1Param_def, mu3Param_def]
  field_simp [hn0]
  ring

/-- Difference identity between `μ_1` and `μ_4` for `9p - 4 ≠ 0`. -/
theorem mu1_sub_mu4 {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : 9 * p - 4 ≠ 0) (c1 : ℝ) :
    mu1Param n p c1 - mu4Param n p c1 =
      9 * p * ((p - 1) ^ 2 * c1 + 2 * (n : ℝ)) / (9 * p - 4) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : (n : ℝ) * (9 * p - 4) ≠ 0 := mul_ne_zero hn0 hp
  rw [mu1Param_def, mu4Param_def, div_sub_div _ _ hn0 h1, div_eq_div_iff (mul_ne_zero hn0 h1) hp]
  ring

/-- Difference identity between `μ_2` and `μ_3` away from the roots of `4p^2 - 9p + 4`. -/
theorem mu2_sub_mu3 {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : 4 * p ^ 2 - 9 * p + 4 ≠ 0) (c1 : ℝ) :
    mu2Param n p c1 - mu3Param n p c1 =
      2 * (p - 2) ^ 2 * ((1 / 2 : ℝ) * (p - 1) ^ 2 * c1 + (n : ℝ)) /
        (4 * p ^ 2 - 9 * p + 4) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : (n : ℝ) * (4 * p ^ 2 - 9 * p + 4) ≠ 0 := mul_ne_zero hn0 hp
  rw [mu2Param_def, mu3Param_def, div_sub_div _ _ h1 hn0, div_eq_div_iff (mul_ne_zero h1 hn0) hp]
  ring

/-- Difference identity between `μ_2` and `μ_4` away from `4p^2 - 9p + 4 = 0` and `9p - 4 = 0`. -/
theorem mu2_sub_mu4 {n : ℕ} (hn : n ≠ 0) {p : ℝ}
    (hpQ : 4 * p ^ 2 - 9 * p + 4 ≠ 0) (hp9 : 9 * p - 4 ≠ 0) (c1 : ℝ) :
    mu2Param n p c1 - mu4Param n p c1 =
      p * (3 * p - 4) ^ 2 * ((p - 1) ^ 2 * c1 + 2 * (n : ℝ)) /
        ((4 * p ^ 2 - 9 * p + 4) * (9 * p - 4)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : (n : ℝ) * (4 * p ^ 2 - 9 * p + 4) ≠ 0 := mul_ne_zero hn0 hpQ
  have h2 : (n : ℝ) * (9 * p - 4) ≠ 0 := mul_ne_zero hn0 hp9
  rw [mu2Param_def, mu4Param_def, div_sub_div _ _ h1 h2,
    div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero hpQ hp9)]
  ring

/-- Difference identity between `μ_4` and `θ_7` for `9p - 4 ≠ 0`. -/
theorem mu4_sub_theta7 {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : 9 * p - 4 ≠ 0) (c1 : ℝ) :
    mu4Param n p c1 - theta7 n p =
      (-(p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) * c1 +
        2 * (n : ℝ) ^ 2 * p * (9 * p - 13)) / ((n : ℝ) * (9 * p - 4)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mu4Param_def, theta7_def]
  field_simp [hn0, hp]
  ring

/-- Difference identity between `μ_3` and `θ_7`. -/
theorem mu3_sub_theta7 {n : ℕ} (hn : n ≠ 0) (p c1 : ℝ) :
    mu3Param n p c1 - theta7 n p =
      (p - 1) * (2 * (n : ℝ) ^ 2 - p * c1 + c1) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mu3Param_def, theta7_def]
  field_simp [hn0]
  ring

/-- Difference identity between `θ_2` and `θ_1`. -/
theorem theta2_sub_theta1 (n : ℕ) {p : ℝ} (hp1 : p ≠ 1)
    (hpD : 4 * (n : ℝ) + 9 * p - 4 ≠ 0) :
    theta2 n p - theta1 n p =
      18 * (n : ℝ) * ((n : ℝ) * p - (n : ℝ) + 1) * (p - 4 / 9) /
        ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)) := by
  have h1 : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hp1)
  have h2 : (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) ≠ 0 := mul_ne_zero h1 hpD
  rw [theta2_def, theta1_def, div_sub_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) h2]
  ring

/-- Difference identity between `θ_1` and `η_1`. -/
theorem theta1_sub_eta1 (n : ℕ) {p : ℝ} (hp1 : p ≠ 1) :
    theta1 n p - eta1Param n p =
      -2 * (n : ℝ) * ((n : ℝ) * p - (n : ℝ) + 1) / (p - 1) ^ 2 := by
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  rw [theta1_def, eta1Param_def]
  field_simp [hp1']
  ring

/-- Difference identity between `η_1` and `θ_2`. -/
theorem eta1_sub_theta2 (n : ℕ) {p : ℝ} (hp1 : p ≠ 1)
    (hpD : 4 * (n : ℝ) + 9 * p - 4 ≠ 0) :
    eta1Param n p - theta2 n p =
      8 * (n : ℝ) ^ 2 * ((n : ℝ) * p - (n : ℝ) + 1) /
        ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)) := by
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h2 : (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h1) hpD
  rw [eta1Param_def, theta2_def, div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h2]
  ring

/-- Difference identity between `θ_4` and `θ_5`. -/
theorem theta4_sub_theta5 (n : ℕ) {p : ℝ} (hp1 : p ≠ 1)
    (hpD : 4 * (n : ℝ) + 9 * p - 4 ≠ 0) (μ : ℝ) :
    theta4 n p μ - theta5 n p μ =
      4 * (n : ℝ) ^ 2 * ((n : ℝ) * p - (n : ℝ) - μ + 2) /
        ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)) := by
  have h1 : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hp1)
  have h2 : (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) ≠ 0 := mul_ne_zero h1 hpD
  rw [theta4_def, theta5_def, div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h2]
  ring

end DifferenceIdentities

section SpecialValueBridges

private lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

private lemma sqrt17_cube : Real.sqrt 17 ^ 3 = 17 * Real.sqrt 17 := by
  calc Real.sqrt 17 ^ 3 = Real.sqrt 17 ^ 2 * Real.sqrt 17 := by ring
    _ = 17 * Real.sqrt 17 := by rw [sqrt17_sq]

private lemma sqrt17_pow4 : Real.sqrt 17 ^ 4 = 289 := by
  calc Real.sqrt 17 ^ 4 = (Real.sqrt 17 ^ 2) ^ 2 := by ring
    _ = 289 := by rw [sqrt17_sq]; norm_num

private lemma sqrt17_gt_four : (4 : ℝ) < Real.sqrt 17 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma nine_mul_sqrt17_lt_49 : 9 * Real.sqrt 17 < 49 := by
  nlinarith [sqrt17_sq, sqrt17_gt_four]

private lemma theta14_denom_neg (n : ℕ) :
    26 * Real.sqrt 17 * (n : ℝ) + 73 * Real.sqrt 17 - 118 * (n : ℝ) - 305 < 0 := by
  have h26 : 26 * Real.sqrt 17 < 118 := by nlinarith [sqrt17_sq, sqrt17_gt_four]
  have h73 : 73 * Real.sqrt 17 < 305 := by nlinarith [sqrt17_sq, sqrt17_gt_four]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private lemma n1Param_ne_one : n1Param ≠ 1 := n1Param_lt_one.ne

private lemma n2Param_ne_one : n2Param ≠ 1 := by linarith [thirteen_ninths_lt_n2Param]

private lemma nine_n1Param_sub_four_pos : (0 : ℝ) < 9 * n1Param - 4 := by
  linarith [four_ninths_lt_n1Param]

private lemma nine_n2Param_sub_four_pos : (0 : ℝ) < 9 * n2Param - 4 := by
  linarith [thirteen_ninths_lt_n2Param]

private lemma four_n_add_nine_p_sub_four_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    0 < 4 * (n : ℝ) + 9 * p - 4 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma s2Param_of_quad_eq_zero (n : ℕ) {p : ℝ} (hp1 : p ≠ 1)
    (hpQ : 4 * p ^ 2 - 9 * p + 4 = 0) (μ c1 : ℝ) :
    s2Param n p μ c1 = (n : ℝ) * (p - 1) ^ 2 * (p - 2) ^ 2 * (c1 - theta1 n p) := by
  have h1 : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hp1)
  have hsub : (p - 1) ^ 2 * (c1 - theta1 n p) = (p - 1) ^ 2 * c1 + 2 * (n : ℝ) := by
    rw [theta1_def, mul_sub, mul_comm ((p - 1) ^ 2) (-2 * (n : ℝ) / (p - 1) ^ 2),
      div_mul_cancel₀ _ h1]
    ring
  have hassoc : (n : ℝ) * (p - 1) ^ 2 * (p - 2) ^ 2 * (c1 - theta1 n p) =
      (n : ℝ) * (p - 2) ^ 2 * ((p - 1) ^ 2 * (c1 - theta1 n p)) := by ring
  rw [hassoc, hsub, s2Param_def]
  linear_combination (-(p - 1) ^ 2 * c1 - (n : ℝ) * μ + (n : ℝ) ^ 2 * (p - 1)) * hpQ

/-- At `p = n_2`, `θ_1(n, n_2) = θ_3(n)`. -/
theorem theta1_at_n2Param (n : ℕ) : theta1 n n2Param = theta3 n := by
  have h1 : n2Param - 1 ≠ 0 := sub_ne_zero.mpr n2Param_ne_one
  rw [theta1_def, theta3_def, div_eq_iff (pow_ne_zero 2 h1), n2Param_def]
  ring_nf; simp only [sqrt17_sq, sqrt17_cube]; ring

/-- At `p = n_2`, `θ_4(n, n_2, μ) = θ_6(n, μ)`. -/
theorem theta4_at_n2Param (n : ℕ) (μ : ℝ) : theta4 n n2Param μ = theta6 n μ := by
  have h1 : n2Param - 1 ≠ 0 := sub_ne_zero.mpr n2Param_ne_one
  have h2 : Real.sqrt 17 + 1 ≠ 0 := by linarith [sqrt17_gt_four]
  rw [theta4_def, theta6_def, div_eq_div_iff (pow_ne_zero 2 h1) h2, n2Param_def]
  ring_nf; simp only [sqrt17_sq, sqrt17_cube]; ring

/-- At `p = n_2`, `θ_5(n, n_2, μ) = θ_{12}(n, μ)`. -/
theorem theta5_at_n2Param (n : ℕ) (μ : ℝ) : theta5 n n2Param μ = theta12 n μ := by
  have h1 : n2Param - 1 ≠ 0 := sub_ne_zero.mpr n2Param_ne_one
  have h2 : 4 * (n : ℝ) + 9 * n2Param - 4 ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [nine_n2Param_sub_four_pos]
  have h3 : 26 * Real.sqrt 17 * (n : ℝ) + 73 * Real.sqrt 17 + 118 * (n : ℝ) + 305 ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith [sqrt17_gt_four]
  rw [theta5_def, theta12_def, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) h2) h3, n2Param_def]
  ring_nf; simp only [sqrt17_sq, sqrt17_cube, sqrt17_pow4]; ring

/-- At `p = n_2`, `μ_3(n, n_2, c_1) = μ_6(n, c_1)`. -/
theorem mu3_at_n2Param (n : ℕ) (c1 : ℝ) : mu3Param n n2Param c1 = mu6Param n c1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mu3Param_def, mu6Param_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : Real.sqrt 17 - 1 ≠ 0 := by linarith [sqrt17_gt_four]
    rw [mu3Param_def, mu6Param_def, n2Param_def]; field_simp [hn0, h1]
    ring_nf; simp only [sqrt17_sq, sqrt17_cube]; ring

/-- At `p = n_2`, `μ_4(n, n_2, c_1) = μ_7(n, c_1)`. -/
theorem mu4_at_n2Param (n : ℕ) (c1 : ℝ) : mu4Param n n2Param c1 = mu7Param n c1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mu4Param_def, mu7Param_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : 9 * n2Param - 4 ≠ 0 := nine_n2Param_sub_four_pos.ne'
    have h2 : 11 * Real.sqrt 17 + 47 ≠ 0 := by linarith [sqrt17_gt_four]
    rw [mu4Param_def, mu7Param_def,
      div_eq_div_iff (mul_ne_zero hn0 h1) (mul_ne_zero (mul_ne_zero (by norm_num) hn0) h2),
      n2Param_def]
    ring_nf; simp only [sqrt17_sq, sqrt17_cube, sqrt17_pow4]; ring

/-- Factored form of `s_2` at `p = n_2`. -/
theorem s2_at_n2Param (n : ℕ) (μ c1 : ℝ) :
    s2Param n n2Param μ c1 =
      (n : ℝ) * (n2Param - 1) ^ 2 * (n2Param - 2) ^ 2 * (c1 - theta3 n) := by
  rw [s2Param_of_quad_eq_zero n n2Param_ne_one n2Param_sq_eq μ c1, theta1_at_n2Param]

/-- At `p = n_1`, `θ_1(n, n_1) = θ_{10}(n)`. -/
theorem theta1_at_n1Param (n : ℕ) : theta1 n n1Param = theta10 n := by
  have h1 : n1Param - 1 ≠ 0 := sub_ne_zero.mpr n1Param_ne_one
  have h2 : Real.sqrt 17 - 9 ≠ 0 := by linarith [nine_mul_sqrt17_lt_49]
  rw [theta1_def, theta10_def, div_eq_div_iff (pow_ne_zero 2 h1) h2, n1Param_def]
  ring_nf; simp only [sqrt17_sq]; ring

/-- At `p = n_1`, `θ_2(n, n_1) = θ_{11}(n)`. -/
theorem theta2_at_n1Param (n : ℕ) : theta2 n n1Param = theta11 n := by
  have h1 : n1Param - 1 ≠ 0 := sub_ne_zero.mpr n1Param_ne_one
  have h2 : 4 * (n : ℝ) + 9 * n1Param - 4 ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [nine_n1Param_sub_four_pos]
  have h3 : -32 * (n : ℝ) - 49 + 9 * Real.sqrt 17 ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [nine_mul_sqrt17_lt_49]
  rw [theta2_def, theta11_def, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) h2) h3, n1Param_def]
  ring_nf; simp only [sqrt17_sq, sqrt17_cube, sqrt17_pow4]; ring

/-- At `p = n_1`, `θ_4(n, n_1, μ) = θ_{13}(n, μ)`. -/
theorem theta4_at_n1Param (n : ℕ) (μ : ℝ) : theta4 n n1Param μ = theta13 n μ := by
  have h1 : n1Param - 1 ≠ 0 := sub_ne_zero.mpr n1Param_ne_one
  have h2 : Real.sqrt 17 - 1 ≠ 0 := by linarith [sqrt17_gt_four]
  rw [theta4_def, theta13_def, div_eq_div_iff (pow_ne_zero 2 h1) h2, n1Param_def]
  ring_nf; simp only [sqrt17_sq, sqrt17_cube]; ring

/-- At `p = n_1`, `θ_5(n, n_1, μ) = θ_{14}(n, μ)`. -/
theorem theta5_at_n1Param (n : ℕ) (μ : ℝ) : theta5 n n1Param μ = theta14 n μ := by
  have h1 : n1Param - 1 ≠ 0 := sub_ne_zero.mpr n1Param_ne_one
  have h2 : 4 * (n : ℝ) + 9 * n1Param - 4 ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [nine_n1Param_sub_four_pos]
  rw [theta5_def, theta14_def,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) h2) (theta14_denom_neg n).ne, n1Param_def]
  ring_nf; simp only [sqrt17_sq, sqrt17_cube, sqrt17_pow4]; ring

/-- At `p = n_1`, `θ_7(n, n_1) = θ_{16}(n)`. -/
theorem theta7_at_n1Param (n : ℕ) : theta7 n n1Param = theta16 n := by
  rw [theta7_def, theta16_def, n1Param_def]; ring

/-- At `p = n_1`, `η_1(n, n_1) = η_2(n)`. -/
theorem eta1_at_n1Param (n : ℕ) : eta1Param n n1Param = eta2Param n := by
  have h1 : n1Param - 1 ≠ 0 := sub_ne_zero.mpr n1Param_ne_one
  have h2 : Real.sqrt 17 - 1 ≠ 0 := by linarith [sqrt17_gt_four]
  rw [eta1Param_def, eta2Param_def, div_eq_div_iff h1 h2, n1Param_def]; ring

/-- At `p = n_1`, `μ_3(n, n_1, c_1) = μ_9(n, c_1)`. -/
theorem mu3_at_n1Param (n : ℕ) (c1 : ℝ) : mu3Param n n1Param c1 = mu9Param n c1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mu3Param_def, mu9Param_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : Real.sqrt 17 + 1 ≠ 0 := by linarith [sqrt17_gt_four]
    rw [mu3Param_def, mu9Param_def, n1Param_def]; field_simp [hn0, h1]
    ring_nf; simp only [sqrt17_sq, sqrt17_cube]; ring

/-- At `p = n_1`, `μ_4(n, n_1, c_1) = μ_{10}(n, c_1)`. -/
theorem mu4_at_n1Param (n : ℕ) (c1 : ℝ) : mu4Param n n1Param c1 = mu10Param n c1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mu4Param_def, mu10Param_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : 9 * n1Param - 4 ≠ 0 := nine_n1Param_sub_four_pos.ne'
    have h2 : 11 * Real.sqrt 17 - 47 ≠ 0 := by nlinarith [sqrt17_sq, sqrt17_gt_four]
    rw [mu4Param_def, mu10Param_def,
      div_eq_div_iff (mul_ne_zero hn0 h1) (mul_ne_zero (mul_ne_zero (by norm_num) hn0) h2),
      n1Param_def]
    ring_nf; simp only [sqrt17_sq, sqrt17_cube, sqrt17_pow4]; ring

/-- Factored form of `s_2` at `p = n_1`. -/
theorem s2_at_n1Param (n : ℕ) (μ c1 : ℝ) :
    s2Param n n1Param μ c1 =
      (n : ℝ) * (n1Param - 1) ^ 2 * (n1Param - 2) ^ 2 * (c1 - theta10 n) := by
  rw [s2Param_of_quad_eq_zero n n1Param_ne_one n1Param_sq_eq μ c1, theta1_at_n1Param]

/-- At `p = n_1` and `n ≥ 1`, `φ_3(n, n_1)` is equivalent to `(n : ℝ) < n_3`. -/
theorem phi3Cond_at_n1Param {n : ℕ} (hn : 1 ≤ n) :
    phi3Cond n n1Param ↔ (n : ℝ) < n3Param := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [phi3Cond_def, gt_iff_lt, n1Param_def, n3Param_def]
  have h1 : 1 - 1 / (n : ℝ) < (9 - Real.sqrt 17) / 8 ↔
      (Real.sqrt 17 - 1) / 8 < 1 / (n : ℝ) := by constructor <;> intro h <;> linarith
  rw [h1, lt_div_iff₀ hnR]
  have hprod : (Real.sqrt 17 - 1) / 8 * ((Real.sqrt 17 + 1) / 2) = 1 := by
    calc (Real.sqrt 17 - 1) / 8 * ((Real.sqrt 17 + 1) / 2) =
        (Real.sqrt 17 ^ 2 - 1) / 16 := by ring
      _ = 1 := by rw [sqrt17_sq]; norm_num
  have hpos : 0 < (Real.sqrt 17 - 1) / 8 := by linarith [sqrt17_gt_four]
  constructor <;> intro h <;> nlinarith

/-- At `p = 4 / 9`, `θ_1(n, 4 / 9) = θ_9(n)`. -/
theorem theta1_at_four_ninths (n : ℕ) : theta1 n (4 / 9) = theta9 n := by
  rw [theta1_def, theta9_def]; ring

/-- At `p = 4 / 9`, `θ_7(n, 4 / 9) = θ_8(n)`. -/
theorem theta7_at_four_ninths (n : ℕ) : theta7 n (4 / 9) = theta8 n := by
  rw [theta7_def, theta8_def]; ring

/-- At `p = 4 / 9`, `η_1(n, 4 / 9) = η_3(n)`. -/
theorem eta1_at_four_ninths (n : ℕ) : eta1Param n (4 / 9) = eta3Param n := by
  rw [eta1Param_def, eta3Param_def]; ring

/-- At `p = 4 / 9`, `μ_2(n, 4 / 9, c_1) = μ_{12}(n, c_1)`. -/
theorem mu2_at_four_ninths (n : ℕ) (c1 : ℝ) : mu2Param n (4 / 9) c1 = mu12Param n c1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mu2Param_def, mu12Param_def]
  · rw [mu2Param_def, mu12Param_def]; field_simp [Nat.cast_ne_zero.mpr hn]; ring

/-- At `p = 4 / 9`, `μ_3(n, 4 / 9, c_1) = μ_{13}(n, c_1)`. -/
theorem mu3_at_four_ninths (n : ℕ) (c1 : ℝ) : mu3Param n (4 / 9) c1 = mu13Param n c1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mu3Param_def, mu13Param_def]
  · rw [mu3Param_def, mu13Param_def]; field_simp [Nat.cast_ne_zero.mpr hn]; ring

end SpecialValueBridges

section InequalityEquivalences

private lemma sub_one_sq_pos {p : ℝ} (hp1 : p ≠ 1) : 0 < (p - 1) ^ 2 :=
  sq_pos_of_ne_zero (sub_ne_zero.mpr hp1)

private lemma phi3Cond_iff_num_pos {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    phi3Cond n p ↔ 0 < (n : ℝ) * p - (n : ℝ) + 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [phi3Cond_def, gt_iff_lt, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hnR]
  constructor <;> intro h <;> linarith

private lemma phi1Cond_iff_num_nonneg {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    phi1Cond n p ↔ 0 ≤ (n : ℝ) * p - (n : ℝ) + 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [phi1Cond_def, ge_iff_le, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hnR]
  constructor <;> intro h <;> linarith

private lemma quad_poly_factored (p : ℝ) :
    4 * p ^ 2 - 9 * p + 4 = 4 * (p - n1Param) * (p - n2Param) := by
  rw [n1Param_def, n2Param_def]; ring_nf; rw [sqrt17_sq]; ring

private lemma quad_poly_pos_of_lt_n1 {p : ℝ} (hp : p < n1Param) :
    0 < 4 * p ^ 2 - 9 * p + 4 := by
  rw [quad_poly_factored]
  have h12 : n1Param < n2Param := by linarith [n1Param_lt_one, thirteen_ninths_lt_n2Param]
  nlinarith

private lemma quad_poly_pos_of_n2_lt {p : ℝ} (hp : n2Param < p) :
    0 < 4 * p ^ 2 - 9 * p + 4 := by
  rw [quad_poly_factored]
  have h12 : n1Param < n2Param := by linarith [n1Param_lt_one, thirteen_ninths_lt_n2Param]
  nlinarith

private lemma quad_poly_neg_of_between {p : ℝ} (hp1 : n1Param < p) (hp2 : p < n2Param) :
    4 * p ^ 2 - 9 * p + 4 < 0 := by
  rw [quad_poly_factored]; nlinarith

private lemma theta1_neg {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : p ≠ 1) :
    theta1 n p < 0 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [theta1_def]; exact div_neg_of_neg_of_pos (by linarith) (sub_one_sq_pos hp1)

private lemma mu1_sub_mu3_factored {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp1 : p ≠ 1) (c1 : ℝ) :
    mu1Param n p c1 - mu3Param n p c1 = (p - 1) ^ 2 * (c1 - theta1 n p) := by
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  rw [mu1_sub_mu3 hn p c1, theta1_def]; field_simp [hp1']; ring

private lemma mu3_lt_mu1_of_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : p ≠ 1)
    {c1 : ℝ} (hc1 : theta1 n p < c1) : mu3Param n p c1 < mu1Param n p c1 := by
  rw [← sub_pos, mu1_sub_mu3_factored (Nat.one_le_iff_ne_zero.mp hn) hp1 c1]
  exact mul_pos (sub_one_sq_pos hp1) (sub_pos.mpr hc1)

private lemma mu1_lt_mu3_of_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : p ≠ 1)
    {c1 : ℝ} (hc1 : c1 < theta1 n p) : mu1Param n p c1 < mu3Param n p c1 := by
  rw [← sub_neg, mu1_sub_mu3_factored (Nat.one_le_iff_ne_zero.mp hn) hp1 c1]
  exact mul_neg_of_pos_of_neg (sub_one_sq_pos hp1) (sub_neg.mpr hc1)

private lemma mu3_le_mu2_of_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : p ≠ 1)
    (hpQ : 0 < 4 * p ^ 2 - 9 * p + 4) {c1 : ℝ} (hc1 : theta1 n p < c1) :
    mu3Param n p c1 ≤ mu2Param n p c1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [← sub_nonneg, mu2_sub_mu3 hn0 hpQ.ne' c1]
  have h13 : 0 < (p - 1) ^ 2 * c1 + 2 * (n : ℝ) := by
    rw [← mu1_sub_mu3 hn0 p c1, sub_pos]; exact mu3_lt_mu1_of_gt hn hp1 hc1
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hpQ.le

private lemma mu2_le_mu4_of_between {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≠ 1) (hpQ : 4 * p ^ 2 - 9 * p + 4 < 0) (hp9 : 4 / 9 < p)
    {c1 : ℝ} (hc1 : theta1 n p < c1) :
    mu2Param n p c1 ≤ mu4Param n p c1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [← sub_nonpos, mu2_sub_mu4 hn0 hpQ.ne (by linarith) c1]
  have h13 : 0 < (p - 1) ^ 2 * c1 + 2 * (n : ℝ) := by
    rw [← mu1_sub_mu3 hn0 p c1, sub_pos]; exact mu3_lt_mu1_of_gt hn hp1 hc1
  have hnum : 0 ≤ p * (3 * p - 4) ^ 2 * ((p - 1) ^ 2 * c1 + 2 * (n : ℝ)) := by positivity
  exact div_nonpos_of_nonneg_of_nonpos hnum (mul_nonpos_of_nonpos_of_nonneg hpQ.le (by linarith))

private lemma s1_nonneg_iff {n : ℕ} (hn : 1 ≤ n) (p μ c1 : ℝ) :
    0 ≤ s1Param n p μ c1 ↔ μ ≤ mu1Param n p c1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : s1Param n p μ c1 = (n : ℝ) * (mu1Param n p c1 - μ) := by
    rw [s1Param_def, mu1Param_def]; field_simp [hnR.ne']
  rw [heq, mul_nonneg_iff_of_pos_left hnR, sub_nonneg]

private lemma p_ge_one_sub_mu_div_iff {n : ℕ} (hn : 1 ≤ n) (p μ : ℝ) :
    p ≥ 1 - μ / (n : ℝ) ↔ theta7 n p ≤ μ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [theta7_def, ge_iff_le, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hnR]
  constructor <;> intro h <;> linarith

private lemma s2Param_sub_eq {n : ℕ} (hn : n ≠ 0) {p : ℝ}
    (hpQ : 4 * p ^ 2 - 9 * p + 4 ≠ 0) (μ c1 : ℝ) :
    s2Param n p μ c1 = (n : ℝ) * (4 * p ^ 2 - 9 * p + 4) * (mu2Param n p c1 - μ) := by
  have hden : (n : ℝ) * (4 * p ^ 2 - 9 * p + 4) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn) hpQ
  have hmul : (n : ℝ) * (4 * p ^ 2 - 9 * p + 4) * mu2Param n p c1 =
      (p - 1) ^ 2 * ((n : ℝ) * (p - 2) ^ 2 - 4 * p ^ 2 + 9 * p - 4) * c1 +
        (n : ℝ) ^ 2 * (4 * p ^ 3 - 11 * p ^ 2 + 5 * p + 4) := by
    rw [mu2Param_def]
    rw [mul_comm ((n : ℝ) * (4 * p ^ 2 - 9 * p + 4)), div_mul_cancel₀ _ hden]
  rw [mul_sub]; rw [hmul, s2Param_def]; ring

private lemma s2_nonneg_iff_of_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hpQ : 0 < 4 * p ^ 2 - 9 * p + 4) (μ c1 : ℝ) :
    0 ≤ s2Param n p μ c1 ↔ μ ≤ mu2Param n p c1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [s2Param_sub_eq (Nat.one_le_iff_ne_zero.mp hn) hpQ.ne',
    mul_nonneg_iff_of_pos_left (mul_pos hnR hpQ), sub_nonneg]

private lemma s2_nonneg_iff_of_neg {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hpQ : 4 * p ^ 2 - 9 * p + 4 < 0) (μ c1 : ℝ) :
    0 ≤ s2Param n p μ c1 ↔ mu2Param n p c1 ≤ μ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : s2Param n p μ c1 =
      (-(n : ℝ) * (4 * p ^ 2 - 9 * p + 4)) * (μ - mu2Param n p c1) := by
    rw [s2Param_sub_eq (Nat.one_le_iff_ne_zero.mp hn) hpQ.ne]; ring
  rw [heq, mul_nonneg_iff_of_pos_left (by nlinarith), sub_nonneg]

private lemma neg_mul_prod_nonneg_iff {K a b x : ℝ} (hK : K < 0) (hab : a ≤ b) :
    0 ≤ K * (x - a) * (x - b) ↔ a ≤ x ∧ x ≤ b := by
  have heq : K * (x - a) * (x - b) = (-K) * (-(x - a) * (x - b)) := by ring
  rw [heq, mul_nonneg_iff_of_pos_left (neg_pos.mpr hK)]
  constructor
  · intro h; by_contra hcon; rw [not_and_or, not_le, not_le] at hcon
    rcases hcon with hxa | hbx <;> nlinarith
  · rintro ⟨hax, hxb⟩; nlinarith

private lemma pos_mul_prod_nonneg_iff {K a b x : ℝ} (hK : 0 < K) (hab : a ≤ b) :
    0 ≤ K * (x - a) * (x - b) ↔ x ≤ a ∨ b ≤ x := by
  have heq : K * (x - a) * (x - b) = K * ((x - a) * (x - b)) := by ring
  rw [heq, mul_nonneg_iff_of_pos_left hK]
  constructor
  · intro h; by_contra hcon; rw [not_or, not_le, not_le] at hcon; nlinarith
  · rintro (hxa | hbx) <;> nlinarith

private lemma mu3_sub_mu4_factored {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp1 : p ≠ 1)
    (hp9 : 9 * p - 4 ≠ 0) (c1 : ℝ) :
    mu3Param n p c1 - mu4Param n p c1 =
      4 * (p - 1) ^ 2 * (c1 - theta1 n p) / (9 * p - 4) := by
  rw [mu3_sub_mu4 hn hp9 c1, theta1_def]; field_simp [sub_ne_zero.mpr hp1, hp9]; ring

private lemma s3_nonneg_iff_of_gt_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp9 : 4 / 9 < p) (hp1 : p ≠ 1) {μ c1 : ℝ} (hc1 : theta1 n p < c1) :
    0 ≤ s3Param n p μ c1 ↔ mu4Param n p c1 ≤ μ ∧ μ ≤ mu3Param n p c1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hK : (4 - 9 * p) * (n : ℝ) ^ 2 < 0 := by
    have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn); nlinarith
  have hdiff : mu4Param n p c1 ≤ mu3Param n p c1 := by
    rw [← sub_nonneg, mu3_sub_mu4_factored hn0 hp1 (by linarith) c1]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc1.le)) (by linarith)
  rw [s3Param_eq_factored hn0 (by linarith) μ c1]
  have hcomm : (4 - 9 * p) * (n : ℝ) ^ 2 * (μ - mu3Param n p c1) * (μ - mu4Param n p c1) =
      (4 - 9 * p) * (n : ℝ) ^ 2 * (μ - mu4Param n p c1) * (μ - mu3Param n p c1) := by ring
  rw [hcomm, neg_mul_prod_nonneg_iff hK hdiff]

private lemma s3_nonneg_iff_of_gt_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp9 : 4 / 9 < p) (hp1 : p ≠ 1) {μ c1 : ℝ} (hc1 : c1 < theta1 n p) :
    0 ≤ s3Param n p μ c1 ↔ mu3Param n p c1 ≤ μ ∧ μ ≤ mu4Param n p c1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hK : (4 - 9 * p) * (n : ℝ) ^ 2 < 0 := by
    have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn); nlinarith
  have hdiff : mu3Param n p c1 ≤ mu4Param n p c1 := by
    rw [← sub_nonpos, mu3_sub_mu4_factored hn0 hp1 (by linarith) c1]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc1.le)) (by linarith)
  rw [s3Param_eq_factored hn0 (by linarith) μ c1, neg_mul_prod_nonneg_iff hK hdiff]

private lemma s3_nonneg_iff_of_lt_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp9 : p < 4 / 9) {μ c1 : ℝ} (hc1 : theta1 n p < c1) :
    0 ≤ s3Param n p μ c1 ↔ μ ≤ mu3Param n p c1 ∨ mu4Param n p c1 ≤ μ := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hK : 0 < (4 - 9 * p) * (n : ℝ) ^ 2 := by
    have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn); nlinarith
  have hdiff : mu3Param n p c1 ≤ mu4Param n p c1 := by
    rw [← sub_nonpos, mu3_sub_mu4_factored hn0 (by linarith) (by linarith) c1]
    exact div_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (sub_nonneg.mpr hc1.le)) (by linarith)
  rw [s3Param_eq_factored hn0 (by linarith) μ c1, pos_mul_prod_nonneg_iff hK hdiff]

private lemma s3_nonneg_iff_of_lt_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp9 : p < 4 / 9) {μ c1 : ℝ} (hc1 : c1 < theta1 n p) :
    0 ≤ s3Param n p μ c1 ↔ μ ≤ mu4Param n p c1 ∨ mu3Param n p c1 ≤ μ := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hK : 0 < (4 - 9 * p) * (n : ℝ) ^ 2 := by
    have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn); nlinarith
  have hdiff : mu4Param n p c1 ≤ mu3Param n p c1 := by
    rw [← sub_nonneg, mu3_sub_mu4_factored hn0 (by linarith) (by linarith) c1]
    exact div_nonneg_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc1.le)) (by linarith)
  rw [s3Param_eq_factored hn0 (by linarith) μ c1]
  have hcomm : (4 - 9 * p) * (n : ℝ) ^ 2 * (μ - mu3Param n p c1) * (μ - mu4Param n p c1) =
      (4 - 9 * p) * (n : ℝ) ^ 2 * (μ - mu4Param n p c1) * (μ - mu3Param n p c1) := by ring
  rw [hcomm, pos_mul_prod_nonneg_iff hK hdiff]

private lemma mu_le_mu3_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : p ≠ 1) (μ c1 : ℝ) :
    μ ≤ mu3Param n p c1 ↔ c1 ≤ theta4 n p μ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : mu3Param n p c1 - μ = (p - 1) ^ 2 / (n : ℝ) * (theta4 n p μ - c1) := by
    rw [mu3Param_def, theta4_def]; field_simp [hnR.ne', sub_ne_zero.mpr hp1]; ring
  rw [← sub_nonneg, heq, mul_nonneg_iff_of_pos_left (div_pos (sub_one_sq_pos hp1) hnR),
    sub_nonneg]

private lemma mu4_sub_self_eq {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp1 : p ≠ 1)
    (hp9 : 9 * p - 4 ≠ 0) (hpD : 4 * (n : ℝ) + 9 * p - 4 ≠ 0) (μ c1 : ℝ) :
    mu4Param n p c1 - μ =
      (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (9 * p - 4)) *
        (theta5 n p μ - c1) := by
  have hden2 : (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hp1)) hpD
  have hmul : ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (9 * p - 4))) *
      theta5 n p μ =
      ((n : ℝ) ^ 2 * (9 * p ^ 2 - 13 * p - 4) - (n : ℝ) * (9 * p - 4) * μ) /
        ((n : ℝ) * (9 * p - 4)) := by
    rw [theta5_def, div_mul_div_comm, mul_comm ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)),
      mul_div_mul_right _ _ hden2]
  rw [mul_sub]
  rw [hmul, mu4Param_def, div_mul_eq_mul_div, ← sub_div, div_sub']
  · congr 1; ring
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hp9

private lemma mu4_sub_theta7_eq {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp1 : p ≠ 1)
    (hp9 : 9 * p - 4 ≠ 0) (hpD : 4 * (n : ℝ) + 9 * p - 4 ≠ 0) (c1 : ℝ) :
    mu4Param n p c1 - theta7 n p =
      (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (9 * p - 4)) *
        (theta2 n p - c1) := by
  have hden2 : (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hp1)) hpD
  have hmul : ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (9 * p - 4))) *
      theta2 n p =
      (2 * (n : ℝ) ^ 2 * p * (9 * p - 13)) / ((n : ℝ) * (9 * p - 4)) := by
    rw [theta2_def, div_mul_div_comm, mul_comm ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)),
      mul_div_mul_right _ _ hden2]
  rw [mul_sub]; rw [hmul, mu4_sub_theta7 hn hp9 c1, div_mul_eq_mul_div, ← sub_div]
  congr 1; ring

private lemma mu4_le_mu_iff_of_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp1 : p ≠ 1) (hp9 : 4 / 9 < p) (μ c1 : ℝ) :
    mu4Param n p c1 ≤ μ ↔ theta5 n p μ ≤ c1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn (by linarith)
  have hpos : 0 < (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (9 * p - 4)) :=
    div_pos (mul_pos (sub_one_sq_pos hp1) hD) (mul_pos hnR (by linarith))
  have heq : μ - mu4Param n p c1 =
      ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (9 * p - 4))) *
        (c1 - theta5 n p μ) := by
    have h := mu4_sub_self_eq hn0 hp1 (by linarith) hD.ne' μ c1; linear_combination -h
  rw [← sub_nonneg, heq, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

private lemma mu_le_mu4_iff_of_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp9 : p < 4 / 9) (μ c1 : ℝ) :
    μ ≤ mu4Param n p c1 ↔ theta5 n p μ ≤ c1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1 : p ≠ 1 := by linarith
  have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn hp0
  have hpos : 0 < (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (4 - 9 * p)) :=
    div_pos (mul_pos (sub_one_sq_pos hp1) hD) (mul_pos hnR (by linarith))
  have heq : mu4Param n p c1 - μ =
      ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (4 - 9 * p))) *
        (c1 - theta5 n p μ) := by
    have h := mu4_sub_self_eq hn0 hp1 (by linarith) hD.ne' μ c1
    have h94 : (9 * p - 4 : ℝ) = -(4 - 9 * p) := by ring
    rw [h, h94, mul_neg, div_neg]; ring
  rw [← sub_nonneg, heq, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

private lemma theta7_le_mu4_iff_of_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp1 : p ≠ 1) (hp9 : 4 / 9 < p) (c1 : ℝ) :
    theta7 n p ≤ mu4Param n p c1 ↔ c1 ≤ theta2 n p := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn (by linarith)
  have hpos : 0 < (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (9 * p - 4)) :=
    div_pos (mul_pos (sub_one_sq_pos hp1) hD) (mul_pos hnR (by linarith))
  rw [← sub_nonneg, mu4_sub_theta7_eq hn0 hp1 (by linarith) hD.ne' c1,
    mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

private lemma theta7_le_mu4_iff_of_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp9 : p < 4 / 9) (c1 : ℝ) :
    theta7 n p ≤ mu4Param n p c1 ↔ theta2 n p ≤ c1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1 : p ≠ 1 := by linarith
  have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn hp0
  have hpos : 0 < (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (4 - 9 * p)) :=
    div_pos (mul_pos (sub_one_sq_pos hp1) hD) (mul_pos hnR (by linarith))
  have heq : mu4Param n p c1 - theta7 n p =
      ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) / ((n : ℝ) * (4 - 9 * p))) *
        (c1 - theta2 n p) := by
    have h := mu4_sub_theta7_eq hn0 hp1 (by linarith) hD.ne' c1
    have h94 : (9 * p - 4 : ℝ) = -(4 - 9 * p) := by ring
    rw [h, h94, mul_neg, div_neg]; ring
  rw [← sub_nonneg, heq, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

private lemma theta7_le_mu3_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : p ≠ 1) (c1 : ℝ) :
    theta7 n p ≤ mu3Param n p c1 ↔ c1 ≤ eta1Param n p := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : mu3Param n p c1 - theta7 n p = (p - 1) ^ 2 / (n : ℝ) * (eta1Param n p - c1) := by
    rw [mu3_sub_theta7 (Nat.one_le_iff_ne_zero.mp hn) p c1, eta1Param_def]
    field_simp [hnR.ne', sub_ne_zero.mpr hp1]; ring
  rw [← sub_nonneg, heq, mul_nonneg_iff_of_pos_left (div_pos (sub_one_sq_pos hp1) hnR),
    sub_nonneg]

private lemma exists_c1_open_le_le_le (a b d e : ℝ) :
    (∃ c1 : ℝ, a < c1 ∧ b ≤ c1 ∧ c1 ≤ d ∧ c1 ≤ e) ↔
      (a < d ∧ a < e ∧ b ≤ d ∧ b ≤ e) :=
  ⟨fun ⟨_, hac, hbc, hcd, hce⟩ ↦
    ⟨lt_of_lt_of_le hac hcd, lt_of_lt_of_le hac hce, le_trans hbc hcd, le_trans hbc hce⟩,
   fun ⟨had, hae, hbd, hbe⟩ ↦
    ⟨min d e, lt_min had hae, le_min hbd hbe, min_le_left d e, min_le_right d e⟩⟩

private lemma exists_c1_open_le_le (a d e : ℝ) :
    (∃ c1 : ℝ, a < c1 ∧ c1 ≤ d ∧ c1 ≤ e) ↔ (a < d ∧ a < e) :=
  ⟨fun ⟨_, had, hcd, hce⟩ ↦ ⟨lt_of_lt_of_le had hcd, lt_of_lt_of_le had hce⟩,
   fun ⟨had, hae⟩ ↦ ⟨min d e, lt_min had hae, min_le_left d e, min_le_right d e⟩⟩

private lemma exists_c1_le_le_lt (a b d : ℝ) :
    (∃ c1 : ℝ, a ≤ c1 ∧ b ≤ c1 ∧ c1 < d) ↔ (a < d ∧ b < d) :=
  ⟨fun ⟨_, hac, hbc, hcd⟩ ↦ ⟨lt_of_le_of_lt hac hcd, lt_of_le_of_lt hbc hcd⟩,
   fun ⟨had, hbd⟩ ↦ ⟨max a b, le_max_left a b, le_max_right a b, max_lt had hbd⟩⟩

private lemma theta5_le_theta4_of_theta1_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≠ 1) {μ : ℝ} (h : theta1 n p < theta4 n p μ) :
    theta5 n p μ ≤ theta4 n p μ := by
  have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn hp0
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff : theta4 n p μ - theta1 n p =
      (n : ℝ) * ((n : ℝ) * p - (n : ℝ) - μ + 2) / (p - 1) ^ 2 := by
    rw [theta4_def, theta1_def]; ring
  have hnum : 0 < (n : ℝ) * p - (n : ℝ) - μ + 2 :=
    pos_of_mul_pos_right ((div_pos_iff_of_pos_right (sub_one_sq_pos hp1)).mp (by linarith)) hnR.le
  rw [← sub_nonneg, theta4_sub_theta5 n hp1 hD.ne' μ]
  exact div_nonneg (mul_nonneg (by positivity) hnum.le) (mul_nonneg (sq_nonneg _) hD.le)

private lemma theta1_lt_theta2_iff_of_gt {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp9 : 4 / 9 < p) (hp1 : p ≠ 1) :
    theta1 n p < theta2 n p ↔ phi3Cond n p := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn (by linarith)
  have hpos : 0 < 18 * (n : ℝ) * (p - 4 / 9) / ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (sub_one_sq_pos hp1) hD)
  have hcomm : theta2 n p - theta1 n p =
      (18 * (n : ℝ) * (p - 4 / 9) / ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4))) *
        ((n : ℝ) * p - (n : ℝ) + 1) := by
    rw [theta2_sub_theta1 n hp1 hD.ne']; ring
  rw [← sub_pos, hcomm, mul_pos_iff_of_pos_left hpos, ← phi3Cond_iff_num_pos hn p]

private lemma theta1_lt_eta1_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : p ≠ 1) :
    theta1 n p < eta1Param n p ↔ phi3Cond n p := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos : 0 < 2 * (n : ℝ) / (p - 1) ^ 2 := div_pos (by linarith) (sub_one_sq_pos hp1)
  have hcomm : eta1Param n p - theta1 n p =
      (2 * (n : ℝ) / (p - 1) ^ 2) * ((n : ℝ) * p - (n : ℝ) + 1) := by
    have h := theta1_sub_eta1 n hp1; linear_combination -h
  rw [← sub_pos, hcomm, mul_pos_iff_of_pos_left hpos, ← phi3Cond_iff_num_pos hn p]

private lemma theta2_lt_eta1_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≠ 1) :
    theta2 n p < eta1Param n p ↔ phi3Cond n p := by
  have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn hp0
  have hpos : 0 < 8 * (n : ℝ) ^ 2 / ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)) :=
    div_pos (by positivity) (mul_pos (sub_one_sq_pos hp1) hD)
  have hcomm : eta1Param n p - theta2 n p =
      (8 * (n : ℝ) ^ 2 / ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4))) *
        ((n : ℝ) * p - (n : ℝ) + 1) := by
    rw [eta1_sub_theta2 n hp1 hD.ne']; ring
  rw [← sub_pos, hcomm, mul_pos_iff_of_pos_left hpos, ← phi3Cond_iff_num_pos hn p]

private lemma at_theta1_iff_of_gt_four_ninths {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp9 : 4 / 9 < p) (hp1 : p ≠ 1) (μ : ℝ) :
    (0 ≤ s1Param n p μ (theta1 n p) ∧ 0 ≤ s2Param n p μ (theta1 n p) ∧
      0 ≤ s3Param n p μ (theta1 n p) ∧ p ≥ 1 - μ / (n : ℝ)) ↔
      (phi1Cond n p ∧ phi2Cond n p μ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [s1_at_theta1 n hp1 μ, s2_at_theta1 n hp1 μ, s3_at_theta1 n hp1 μ,
    phi1Cond_iff_num_nonneg hn p, phi2Cond_def]
  constructor
  · rintro ⟨_, _, hs3, hpμ⟩
    have hK : 0 < (n : ℝ) ^ 2 * (9 * p - 4) := by
      have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR; nlinarith
    have hle : ((n : ℝ) * p - (n : ℝ) - μ + 2) ^ 2 ≤ 0 := by
      have heq : -(n : ℝ) ^ 2 * (9 * p - 4) * ((n : ℝ) * p - (n : ℝ) - μ + 2) ^ 2 =
          ((n : ℝ) ^ 2 * (9 * p - 4)) * (-((n : ℝ) * p - (n : ℝ) - μ + 2) ^ 2) := by ring
      rw [heq, mul_nonneg_iff_of_pos_left hK, neg_nonneg] at hs3; exact hs3
    have hlin : (n : ℝ) * p - (n : ℝ) - μ + 2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hμ : μ = 2 + (n : ℝ) * (p - 1) := by linarith
    refine ⟨?_, hμ⟩
    rw [hμ, ge_iff_le, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hnR] at hpμ; linarith
  · rintro ⟨_, hμ⟩
    have hlin : (n : ℝ) * p - (n : ℝ) - μ + 2 = 0 := by linarith
    rw [hlin]
    refine ⟨by simp, by simp, by simp, ?_⟩
    rw [hμ, ge_iff_le, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hnR]; linarith

private lemma at_theta1_iff_of_le_four_ninths {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp9 : p ≤ 4 / 9) (μ : ℝ) :
    (0 ≤ s1Param n p μ (theta1 n p) ∧ 0 ≤ s2Param n p μ (theta1 n p) ∧
      0 ≤ s3Param n p μ (theta1 n p) ∧ p ≥ 1 - μ / (n : ℝ)) ↔
      (n = 1 ∧ -p ≤ μ - 1 ∧ μ - 1 ≤ p) := by
  have hp1 : p ≠ 1 := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQ : 0 < 4 * p ^ 2 - 9 * p + 4 :=
    quad_poly_pos_of_lt_n1 (lt_of_le_of_lt hp9 four_ninths_lt_n1Param)
  rw [s1_at_theta1 n hp1 μ, s2_at_theta1 n hp1 μ, s3_at_theta1 n hp1 μ,
    p_ge_one_sub_mu_div_iff hn p μ, theta7_def]
  constructor
  · rintro ⟨hs1, _, _, hθ⟩
    have hle1 : μ ≤ 2 + (n : ℝ) * (p - 1) := by
      have hsub : 0 ≤ (n : ℝ) * p - (n : ℝ) - μ + 2 := nonneg_of_mul_nonneg_right hs1 hnR
      linarith
    have hn_le : (n : ℝ) * (1 - p) ≤ 1 := by linarith
    have hn_eq : n = 1 := by
      by_contra hn1
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    subst hn_eq; simp only [Nat.cast_one, one_mul] at hle1 hθ
    exact ⟨rfl, by linarith, by linarith⟩
  · rintro ⟨rfl, _, _⟩
    refine ⟨?_, ?_, mul_nonneg (by nlinarith) (sq_nonneg _), ?_⟩
    · simp only [Nat.cast_one, one_mul]; linarith
    · simp only [Nat.cast_one, one_mul]; exact mul_nonneg hQ.le (by linarith)
    · simp only [Nat.cast_one, one_mul]; linarith

private lemma not_s1_s3_of_lt_theta1 {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp9 : 4 / 9 < p) (hp1 : p ≠ 1) {μ c1 : ℝ} (hc1 : c1 < theta1 n p)
    (hs1 : 0 ≤ s1Param n p μ c1) (hs3 : 0 ≤ s3Param n p μ c1) : False := by
  have h1 : μ ≤ mu1Param n p c1 := (s1_nonneg_iff hn p μ c1).mp hs1
  have h3 : mu3Param n p c1 ≤ μ := (s3_nonneg_iff_of_gt_lt hn hp9 hp1 hc1).mp hs3 |>.1
  linarith [mu1_lt_mu3_of_lt hn hp1 hc1]

private lemma exists_c1_gt_four_ninths_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp9 : 4 / 9 < p) (hp1 : p ≠ 1) (μ : ℝ) {Q : Prop}
    (h_gt : (∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ 0 ∧
      0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
      p ≥ 1 - μ / (n : ℝ)) ↔ Q) :
    problemIII n p μ ↔ Q ∨ (phi1Cond n p ∧ phi2Cond n p μ) := by
  have hp0 : 0 < p := by linarith
  have hθ1_neg : theta1 n p < 0 := theta1_neg hn hp1
  rw [problemIII_iff_s1_s2_s3 hn hp0 μ]
  constructor
  · rintro ⟨c1, hc0, hs1, hs2, hs3, hpμ⟩
    rcases lt_trichotomy c1 (theta1 n p) with hc1 | rfl | hc1
    · exact False.elim (not_s1_s3_of_lt_theta1 hn hp9 hp1 hc1 hs1 hs3)
    · exact Or.inr ((at_theta1_iff_of_gt_four_ninths hn hp9 hp1 μ).mp ⟨hs1, hs2, hs3, hpμ⟩)
    · exact Or.inl (h_gt.mp ⟨c1, hc1, hc0, hs1, hs2, hs3, hpμ⟩)
  · rintro (h | h)
    · rcases h_gt.mpr h with ⟨c1, _, hc0, hs⟩; exact ⟨c1, hc0, hs⟩
    · exact ⟨theta1 n p, hθ1_neg.le, (at_theta1_iff_of_gt_four_ninths hn hp9 hp1 μ).mpr h⟩

end InequalityEquivalences

section CaseAnalysis

private lemma theta7_lt_mu4_of_gt_thirteen_ninths {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp13 : (13 / 9 : ℝ) < p) {c1 : ℝ} (hc0 : c1 ≤ 0) :
    theta7 n p < mu4Param n p c1 := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 < p := by linarith
  rw [← sub_pos, mu4_sub_theta7 hn0 (by linarith) c1]
  have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn hp0
  have ht1 : 0 ≤ -(p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) * c1 := by
    have h : -(p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) * c1 =
        (p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4) * (-c1) := by ring
    rw [h]; exact mul_nonneg (mul_nonneg (sq_nonneg _) hD.le) (neg_nonneg.mpr hc0)
  have ht2 : 0 < 2 * (n : ℝ) ^ 2 * p * (9 * p - 13) := by
    have h13_9 : 0 < 9 * p - 13 := by linarith
    positivity
  exact div_pos (by linarith) (mul_pos hnR (by linarith))

private lemma exists_c1_gt_theta1_le_zero_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≠ 1) (μ : ℝ) :
    (∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ 0 ∧ theta5 n p μ ≤ c1 ∧ c1 ≤ theta4 n p μ) ↔
      (theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ 0) := by
  have hθ1_neg : theta1 n p < 0 := theta1_neg hn hp1
  have hex :
      (∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ 0 ∧ theta5 n p μ ≤ c1 ∧ c1 ≤ theta4 n p μ) ↔
        (∃ c1 : ℝ, theta1 n p < c1 ∧ theta5 n p μ ≤ c1 ∧ c1 ≤ 0 ∧ c1 ≤ theta4 n p μ) :=
    exists_congr fun _ ↦ ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, c, b, d⟩, fun ⟨a, c, b, d⟩ ↦ ⟨a, b, c, d⟩⟩
  rw [hex, exists_c1_open_le_le_le]
  exact ⟨fun ⟨_, h14, h50, _⟩ ↦ ⟨h14, h50⟩,
    fun ⟨h14, h50⟩ ↦ ⟨hθ1_neg, h14, h50, theta5_le_theta4_of_theta1_lt hn hp0 hp1 h14⟩⟩

private lemma row1_3_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp13 : (13 / 9 : ℝ) < p) (hp_ne : p ≠ n2Param) (μ : ℝ) :
    problemIII n p μ ↔
      (theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ 0) ∨
        (phi1Cond n p ∧ phi2Cond n p μ) := by
  have hp0 : 0 < p := by linarith
  have hp9 : 4 / 9 < p := by linarith
  have hp1 : p ≠ 1 := by linarith
  refine exists_c1_gt_four_ninths_iff hn hp9 hp1 μ ?_
  have hbody : ∀ {c1 : ℝ}, theta1 n p < c1 → c1 ≤ 0 →
      ((0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
        p ≥ 1 - μ / (n : ℝ)) ↔ (theta5 n p μ ≤ c1 ∧ c1 ≤ theta4 n p μ)) := by
    intro c1 hc1 hc0
    rw [s1_nonneg_iff hn p μ c1, s3_nonneg_iff_of_gt_gt hn hp9 hp1 hc1,
      p_ge_one_sub_mu_div_iff hn p μ, ← mu_le_mu3_iff hn hp1 μ c1,
      ← mu4_le_mu_iff_of_gt hn hp1 hp9 μ c1]
    have h13 : mu3Param n p c1 < mu1Param n p c1 := mu3_lt_mu1_of_gt hn hp1 hc1
    have h74 : theta7 n p < mu4Param n p c1 := theta7_lt_mu4_of_gt_thirteen_ninths hn hp13 hc0
    constructor
    · rintro ⟨_, _, ⟨h4μ, hμ3⟩, _⟩; exact ⟨h4μ, hμ3⟩
    · rintro ⟨h4μ, hμ3⟩
      refine ⟨le_trans hμ3 h13.le, ?_, ⟨h4μ, hμ3⟩, le_trans h74.le h4μ⟩
      rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
      · have hQ := quad_poly_neg_of_between (by linarith [n1Param_lt_one]) hp_lt
        rw [s2_nonneg_iff_of_neg hn hQ]
        exact le_trans (mu2_le_mu4_of_between hn hp0 hp1 hQ hp9 hc1) h4μ
      · have hQ := quad_poly_pos_of_n2_lt hp_gt
        rw [s2_nonneg_iff_of_pos hn hQ]
        exact le_trans hμ3 (mu3_le_mu2_of_pos hn hp1 hQ hc1)
  have hex :
      (∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ 0 ∧
        0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
        p ≥ 1 - μ / (n : ℝ)) ↔
        (∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ 0 ∧ theta5 n p μ ≤ c1 ∧ c1 ≤ theta4 n p μ) :=
    exists_congr fun c1 ↦ and_congr_right fun hc1 ↦ and_congr_right fun hc0 ↦ hbody hc1 hc0
  rw [hex, exists_c1_gt_theta1_le_zero_iff hn hp0 hp1 μ]

private lemma row2_iff {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) :
    problemIII n n2Param μ ↔
      (theta6 n μ > theta3 n ∧ theta12 n μ ≤ 0) ∨
        (phi1Cond n n2Param ∧ phi2Cond n n2Param μ) := by
  have hp0 : 0 < n2Param := by linarith [thirteen_ninths_lt_n2Param]
  have hp9 : 4 / 9 < n2Param := by linarith [thirteen_ninths_lt_n2Param]
  have hp1 : n2Param ≠ 1 := n2Param_ne_one
  refine exists_c1_gt_four_ninths_iff hn hp9 hp1 μ ?_
  have hbody : ∀ {c1 : ℝ}, theta1 n n2Param < c1 → c1 ≤ 0 →
      ((0 ≤ s1Param n n2Param μ c1 ∧ 0 ≤ s2Param n n2Param μ c1 ∧
        0 ≤ s3Param n n2Param μ c1 ∧ n2Param ≥ 1 - μ / (n : ℝ)) ↔
        (theta5 n n2Param μ ≤ c1 ∧ c1 ≤ theta4 n n2Param μ)) := by
    intro c1 hc1 hc0
    have hc3 : theta3 n < c1 := by rwa [← theta1_at_n2Param]
    rw [s1_nonneg_iff hn n2Param μ c1, s2_at_n2Param n μ c1,
      s3_nonneg_iff_of_gt_gt hn hp9 hp1 hc1, p_ge_one_sub_mu_div_iff hn n2Param μ,
      ← mu_le_mu3_iff hn hp1 μ c1, ← mu4_le_mu_iff_of_gt hn hp1 hp9 μ c1]
    have h13 : mu3Param n n2Param c1 < mu1Param n n2Param c1 := mu3_lt_mu1_of_gt hn hp1 hc1
    have h74 : theta7 n n2Param < mu4Param n n2Param c1 :=
      theta7_lt_mu4_of_gt_thirteen_ninths hn thirteen_ninths_lt_n2Param hc0
    have hs2 : 0 ≤ (n : ℝ) * (n2Param - 1) ^ 2 * (n2Param - 2) ^ 2 * (c1 - theta3 n) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hc3.le)
    constructor
    · rintro ⟨_, _, ⟨h4μ, hμ3⟩, _⟩; exact ⟨h4μ, hμ3⟩
    · rintro ⟨h4μ, hμ3⟩; exact ⟨le_trans hμ3 h13.le, hs2, ⟨h4μ, hμ3⟩, le_trans h74.le h4μ⟩
  have hex :
      (∃ c1 : ℝ, theta1 n n2Param < c1 ∧ c1 ≤ 0 ∧
        0 ≤ s1Param n n2Param μ c1 ∧ 0 ≤ s2Param n n2Param μ c1 ∧
        0 ≤ s3Param n n2Param μ c1 ∧ n2Param ≥ 1 - μ / (n : ℝ)) ↔
        (∃ c1 : ℝ, theta1 n n2Param < c1 ∧ c1 ≤ 0 ∧
          theta5 n n2Param μ ≤ c1 ∧ c1 ≤ theta4 n n2Param μ) :=
    exists_congr fun c1 ↦ and_congr_right fun hc1 ↦ and_congr_right fun hc0 ↦ hbody hc1 hc0
  rw [hex, exists_c1_gt_theta1_le_zero_iff hn hp0 hp1 μ,
    theta1_at_n2Param, theta4_at_n2Param, theta5_at_n2Param]

private lemma middle_range_c1_gt_theta1_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp4 : (4 / 9 : ℝ) < p) (hp13 : p ≤ (13 / 9 : ℝ)) (hp1 : p ≠ 1) (μ : ℝ) :
    (∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ 0 ∧
      mu4Param n p c1 ≤ μ ∧ theta7 n p ≤ μ ∧ μ ≤ mu3Param n p c1) ↔
      (phi3Cond n p ∧ theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ theta2 n p) ∨
        (phi3Cond n p ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta2 n p) := by
  have hp0 : 0 < p := by linarith
  have hθ2_le : theta2 n p ≤ 0 := by
    have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn hp0
    rw [theta2_def]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      (mul_nonneg (sq_nonneg _) hD.le)
  constructor
  · rintro ⟨c1, hc1, _, h4μ, h7μ, hμ3⟩
    rw [mu4_le_mu_iff_of_gt hn hp1 hp4 μ c1] at h4μ
    rw [mu_le_mu3_iff hn hp1 μ c1] at hμ3
    rcases le_or_gt c1 (theta2 n p) with hc2 | hc2
    · refine Or.inl ⟨?_, lt_of_lt_of_le hc1 hμ3, le_trans h4μ hc2⟩
      exact (theta1_lt_theta2_iff_of_gt hn hp4 hp1).mp (lt_of_lt_of_le hc1 hc2)
    · refine Or.inr ⟨?_, h7μ, lt_of_lt_of_le hc2 hμ3⟩
      have hη : c1 ≤ eta1Param n p := (theta7_le_mu3_iff hn hp1 c1).mp
        (le_trans h7μ ((mu_le_mu3_iff hn hp1 μ c1).mpr hμ3))
      exact (theta1_lt_eta1_iff hn hp1).mp (lt_of_lt_of_le hc1 hη)
  · rintro (⟨hφ3, h14, h52⟩ | ⟨hφ3, h7μ, h24⟩)
    · have h12 : theta1 n p < theta2 n p := (theta1_lt_theta2_iff_of_gt hn hp4 hp1).mpr hφ3
      have h54 : theta5 n p μ ≤ theta4 n p μ := theta5_le_theta4_of_theta1_lt hn hp0 hp1 h14
      rcases (exists_c1_open_le_le_le _ _ _ _).mpr ⟨h12, h14, h52, h54⟩ with
        ⟨c1, hc1, h5c, hc2, hc4⟩
      have h4μ : mu4Param n p c1 ≤ μ := (mu4_le_mu_iff_of_gt hn hp1 hp4 μ c1).mpr h5c
      have h74 : theta7 n p ≤ mu4Param n p c1 := (theta7_le_mu4_iff_of_gt hn hp1 hp4 c1).mpr hc2
      exact ⟨c1, hc1, le_trans hc2 hθ2_le, h4μ, le_trans h74 h4μ,
        (mu_le_mu3_iff hn hp1 μ c1).mpr hc4⟩
    · rcases eq_or_lt_of_le hp13 with rfl | hp13'
      · have hθ2_eq : theta2 n (13 / 9) = 0 := by rw [theta2_def]; ring
        have h74_0 : theta7 n (13 / 9) = mu4Param n (13 / 9) 0 := by
          have h := mu4_sub_theta7 (Nat.one_le_iff_ne_zero.mp hn)
            (by norm_num : (9 : ℝ) * (13 / 9) - 4 ≠ 0) 0
          have h0 : (-(13 / 9 - 1 : ℝ) ^ 2 * (4 * (n : ℝ) + 9 * (13 / 9) - 4) * 0 +
              2 * (n : ℝ) ^ 2 * (13 / 9) * (9 * (13 / 9) - 13)) /
              ((n : ℝ) * (9 * (13 / 9) - 4)) = 0 := by ring
          rw [h0, sub_eq_zero] at h; exact h.symm
        exact ⟨0, theta1_neg hn (by norm_num), le_rfl, h74_0 ▸ h7μ, h7μ,
          (mu_le_mu3_iff hn (by norm_num) μ 0).mpr (by rw [← hθ2_eq]; exact h24.le)⟩
      · have hθ2_neg : theta2 n p < 0 := by
          have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn hp0
          rw [theta2_def]
          exact div_neg_of_neg_of_pos
            (mul_neg_of_pos_of_neg (by positivity) (by linarith))
            (mul_pos (sub_one_sq_pos hp1) hD)
        have h12 : theta1 n p < theta2 n p := (theta1_lt_theta2_iff_of_gt hn hp4 hp1).mpr hφ3
        have h2η : theta2 n p < eta1Param n p := (theta2_lt_eta1_iff hn hp0 hp1).mpr hφ3
        rcases (exists_c1_open_le_le _ _ _).mpr ⟨lt_min hθ2_neg h2η, h24⟩ with
          ⟨c1, hc2, hc_min, hc4⟩
        have hc0 : c1 ≤ 0 := le_trans hc_min (min_le_left _ _)
        have hμ3 : μ ≤ mu3Param n p c1 := (mu_le_mu3_iff hn hp1 μ c1).mpr hc4
        have h47 : mu4Param n p c1 < theta7 n p := by
          by_contra hcon
          rw [not_lt, theta7_le_mu4_iff_of_gt hn hp1 hp4 c1] at hcon; linarith
        exact ⟨c1, lt_trans h12 hc2, hc0, le_trans h47.le h7μ, h7μ, hμ3⟩

private lemma middle_range_body_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp4 : (4 / 9 : ℝ) < p) (hp13 : p ≤ (13 / 9 : ℝ)) (hp1 : p ≠ 1) (hp_ne : p ≠ n1Param)
    {μ c1 : ℝ} (hc1 : theta1 n p < c1) :
    (0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
      p ≥ 1 - μ / (n : ℝ)) ↔
      (mu4Param n p c1 ≤ μ ∧ theta7 n p ≤ μ ∧ μ ≤ mu3Param n p c1) := by
  have hp0 : 0 < p := by linarith
  rw [s1_nonneg_iff hn p μ c1, s3_nonneg_iff_of_gt_gt hn hp4 hp1 hc1,
    p_ge_one_sub_mu_div_iff hn p μ]
  have h13 : mu3Param n p c1 < mu1Param n p c1 := mu3_lt_mu1_of_gt hn hp1 hc1
  constructor
  · rintro ⟨_, _, ⟨h4μ, hμ3⟩, h7μ⟩; exact ⟨h4μ, h7μ, hμ3⟩
  · rintro ⟨h4μ, h7μ, hμ3⟩
    refine ⟨le_trans hμ3 h13.le, ?_, ⟨h4μ, hμ3⟩, h7μ⟩
    rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
    · have hQ := quad_poly_pos_of_lt_n1 hp_lt
      rw [s2_nonneg_iff_of_pos hn hQ]
      exact le_trans hμ3 (mu3_le_mu2_of_pos hn hp1 hQ hc1)
    · have hp_n2 : p < n2Param := lt_of_le_of_lt hp13 thirteen_ninths_lt_n2Param
      have hQ := quad_poly_neg_of_between hp_gt hp_n2
      rw [s2_nonneg_iff_of_neg hn hQ]
      exact le_trans (mu2_le_mu4_of_between hn hp0 hp1 hQ hp4 hc1) h4μ

private lemma row4_6_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp4 : (4 / 9 : ℝ) < p) (hp13 : p ≤ (13 / 9 : ℝ)) (hp1 : p ≠ 1) (hp_ne : p ≠ n1Param)
    (μ : ℝ) :
    problemIII n p μ ↔
      (phi3Cond n p ∧ theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ theta2 n p) ∨
        (phi3Cond n p ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta2 n p) ∨
        (phi1Cond n p ∧ phi2Cond n p μ) := by
  rw [← or_assoc]
  refine exists_c1_gt_four_ninths_iff hn hp4 hp1 μ ?_
  rw [← middle_range_c1_gt_theta1_iff hn hp4 hp13 hp1 μ]
  exact exists_congr fun c1 ↦ and_congr_right fun hc1 ↦
    and_congr_right fun _ ↦ middle_range_body_iff hn hp4 hp13 hp1 hp_ne hc1

private lemma row5_iff {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) :
    problemIII n n1Param μ ↔
      ((n : ℝ) < n3Param ∧ theta13 n μ > theta10 n ∧ theta14 n μ ≤ theta11 n) ∨
        ((n : ℝ) < n3Param ∧ theta13 n μ > theta11 n ∧ μ ≥ theta16 n) ∨
        (phi1Cond n n1Param ∧ phi2Cond n n1Param μ) := by
  have hp4 : (4 / 9 : ℝ) < n1Param := four_ninths_lt_n1Param
  have hp13 : n1Param ≤ (13 / 9 : ℝ) := by linarith [n1Param_lt_one]
  have hp1 : n1Param ≠ 1 := n1Param_ne_one
  rw [← or_assoc]
  refine exists_c1_gt_four_ninths_iff hn hp4 hp1 μ ?_
  have h1 :
      (∃ c1 : ℝ, theta1 n n1Param < c1 ∧ c1 ≤ 0 ∧
        0 ≤ s1Param n n1Param μ c1 ∧ 0 ≤ s2Param n n1Param μ c1 ∧
        0 ≤ s3Param n n1Param μ c1 ∧ n1Param ≥ 1 - μ / (n : ℝ)) ↔
        (∃ c1 : ℝ, theta1 n n1Param < c1 ∧ c1 ≤ 0 ∧
          mu4Param n n1Param c1 ≤ μ ∧ theta7 n n1Param ≤ μ ∧
          μ ≤ mu3Param n n1Param c1) := by
    refine exists_congr fun c1 ↦ and_congr_right fun hc1 ↦ and_congr_right fun _ ↦ ?_
    rw [s1_nonneg_iff hn n1Param μ c1, s2_at_n1Param n μ c1,
      s3_nonneg_iff_of_gt_gt hn hp4 hp1 hc1, p_ge_one_sub_mu_div_iff hn n1Param μ]
    have h13 : mu3Param n n1Param c1 < mu1Param n n1Param c1 := mu3_lt_mu1_of_gt hn hp1 hc1
    have hc10 : theta10 n < c1 := by rwa [← theta1_at_n1Param]
    have hs2 : 0 ≤ (n : ℝ) * (n1Param - 1) ^ 2 * (n1Param - 2) ^ 2 * (c1 - theta10 n) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hc10.le)
    constructor
    · rintro ⟨_, _, ⟨h4μ, hμ3⟩, h7μ⟩; exact ⟨h4μ, h7μ, hμ3⟩
    · rintro ⟨h4μ, h7μ, hμ3⟩; exact ⟨le_trans hμ3 h13.le, hs2, ⟨h4μ, hμ3⟩, h7μ⟩
  rw [h1, middle_range_c1_gt_theta1_iff hn hp4 hp13 hp1 μ,
    phi3Cond_at_n1Param hn, theta1_at_n1Param, theta2_at_n1Param,
    theta4_at_n1Param, theta5_at_n1Param, theta7_at_n1Param]
  tauto

private lemma row7_iff {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) :
    problemIII n (4 / 9) μ ↔
      (n = 1 ∧ theta15 n μ > theta9 n ∧ μ ≥ theta8 n) ∨
        (n = 1 ∧ -(4 / 9 : ℝ) ≤ μ - 1 ∧ μ - 1 ≤ 4 / 9) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQ : 0 < 4 * (4 / 9 : ℝ) ^ 2 - 9 * (4 / 9) + 4 := by norm_num
  have hθ9_neg : theta9 n < 0 := by rw [← theta1_at_four_ninths]; exact theta1_neg hn (by norm_num)
  rw [problemIII_iff_s1_s2_s3 hn (by norm_num) μ]
  have hs3_eq : ∀ c1 : ℝ, s3Param n (4 / 9) μ c1 =
      (100 / 81 : ℝ) * (n : ℝ) ^ 2 * (c1 - theta9 n) * (mu13Param n c1 - μ) := by
    intro c1; rw [s3Param_at_four_ninths, theta9_def, mu13Param_def]; field_simp [hnR.ne']; ring
  have h23 : ∀ c1 : ℝ, mu12Param n c1 - mu13Param n c1 = (1225 / 1296 : ℝ) * (c1 - theta9 n) := by
    intro c1; rw [mu12Param_def, mu13Param_def, theta9_def]; field_simp [hnR.ne']; ring
  have h_gt :
      (∃ c1 : ℝ, theta9 n < c1 ∧ c1 ≤ 0 ∧
        0 ≤ s1Param n (4 / 9) μ c1 ∧ 0 ≤ s2Param n (4 / 9) μ c1 ∧
        0 ≤ s3Param n (4 / 9) μ c1 ∧ (4 / 9 : ℝ) ≥ 1 - μ / (n : ℝ)) ↔
        (n = 1 ∧ theta15 n μ > theta9 n ∧ μ ≥ theta8 n) := by
    have hbody : ∀ {c1 : ℝ}, theta9 n < c1 →
        ((0 ≤ s1Param n (4 / 9) μ c1 ∧ 0 ≤ s2Param n (4 / 9) μ c1 ∧
          0 ≤ s3Param n (4 / 9) μ c1 ∧ (4 / 9 : ℝ) ≥ 1 - μ / (n : ℝ)) ↔
          (theta8 n ≤ μ ∧ c1 ≤ theta15 n μ ∧ c1 ≤ eta3Param n)) := by
      intro c1 hc1
      rw [s1_nonneg_iff hn (4 / 9) μ c1, s2_nonneg_iff_of_pos hn hQ μ c1,
        mu2_at_four_ninths, p_ge_one_sub_mu_div_iff hn (4 / 9) μ, theta7_at_four_ninths, hs3_eq c1]
      have hK : 0 < (100 / 81 : ℝ) * (n : ℝ) ^ 2 * (c1 - theta9 n) := by
        have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR; nlinarith
      have h13 : mu13Param n c1 < mu1Param n (4 / 9) c1 := by
        rw [← mu3_at_four_ninths, ← sub_pos, mu1_sub_mu3 hn0 (4 / 9) c1]
        have h9 : theta9 n = -162 * (n : ℝ) / 25 := theta9_def n; linarith
      have h12 : mu13Param n c1 < mu12Param n c1 := by rw [← sub_pos, h23 c1]; linarith
      have hμ13 : μ ≤ mu13Param n c1 ↔ c1 ≤ theta15 n μ := by
        have heq : mu13Param n c1 - μ = 25 / (81 * (n : ℝ)) * (theta15 n μ - c1) := by
          rw [mu13Param_def, theta15_def]; field_simp [hnR.ne']; ring
        rw [← sub_nonneg, heq, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
      have h813 : theta8 n ≤ mu13Param n c1 ↔ c1 ≤ eta3Param n := by
        have heq : mu13Param n c1 - theta8 n = 25 / (81 * (n : ℝ)) * (eta3Param n - c1) := by
          rw [mu13Param_def, theta8_def, eta3Param_def]; field_simp [hnR.ne']; ring
        rw [← sub_nonneg, heq, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
      rw [mul_nonneg_iff_of_pos_left hK, sub_nonneg]
      constructor
      · rintro ⟨_, _, hμ_le, h8μ⟩; exact ⟨h8μ, hμ13.mp hμ_le, h813.mp (le_trans h8μ hμ_le)⟩
      · rintro ⟨h8μ, hc15, hcη⟩
        have hμ_le : μ ≤ mu13Param n c1 := hμ13.mpr hc15
        exact ⟨le_trans hμ_le h13.le, le_trans hμ_le h12.le, hμ_le, h8μ⟩
    have hη3_neg : eta3Param n < 0 := by
      rw [eta3Param_def]; have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR; nlinarith
    have hex :
        (∃ c1 : ℝ, theta9 n < c1 ∧ c1 ≤ 0 ∧
          0 ≤ s1Param n (4 / 9) μ c1 ∧ 0 ≤ s2Param n (4 / 9) μ c1 ∧
          0 ≤ s3Param n (4 / 9) μ c1 ∧ (4 / 9 : ℝ) ≥ 1 - μ / (n : ℝ)) ↔
          (theta8 n ≤ μ ∧ ∃ c1 : ℝ, theta9 n < c1 ∧ c1 ≤ eta3Param n ∧ c1 ≤ theta15 n μ) :=
      ⟨fun ⟨c1, hc1, _, hs⟩ ↦ let ⟨h8μ, hc15, hcη⟩ := (hbody hc1).mp hs; ⟨h8μ, c1, hc1, hcη, hc15⟩,
       fun ⟨h8μ, c1, hc1, hcη, hc15⟩ ↦
        ⟨c1, hc1, le_trans hcη hη3_neg.le, (hbody hc1).mpr ⟨h8μ, hc15, hcη⟩⟩⟩
    have h9η : theta9 n < eta3Param n ↔ n = 1 := by
      have heq : eta3Param n - theta9 n = 18 * (n : ℝ) * (9 - 5 * (n : ℝ)) / 25 := by
        rw [eta3Param_def, theta9_def]; ring
      rw [← sub_pos, heq]
      constructor
      · intro h
        have h95 : 0 < 9 - 5 * (n : ℝ) :=
          pos_of_mul_pos_right (by linarith : 0 < 18 * (n : ℝ) * (9 - 5 * (n : ℝ))) (by positivity)
        have hn2 : n < 2 := by
          by_contra hge; have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          linarith
        omega
      · rintro rfl; norm_num
    rw [hex, exists_c1_open_le_le, h9η]; tauto
  constructor
  · rintro ⟨c1, hc0, hs1, hs2, hs3, hpμ⟩
    rcases lt_trichotomy c1 (theta9 n) with hc1 | rfl | hc1
    · exfalso
      have h2 : μ ≤ mu12Param n c1 := by
        rw [← mu2_at_four_ninths]; exact (s2_nonneg_iff_of_pos hn hQ μ c1).mp hs2
      have hK : 0 < -(100 / 81 : ℝ) * (n : ℝ) ^ 2 * (c1 - theta9 n) := by
        have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR; nlinarith
      have h3 : mu13Param n c1 ≤ μ := by
        have heq : (100 / 81 : ℝ) * (n : ℝ) ^ 2 * (c1 - theta9 n) * (mu13Param n c1 - μ) =
            (-(100 / 81 : ℝ) * (n : ℝ) ^ 2 * (c1 - theta9 n)) * (μ - mu13Param n c1) := by ring
        rw [hs3_eq c1, heq, mul_nonneg_iff_of_pos_left hK, sub_nonneg] at hs3; exact hs3
      linarith [h23 c1]
    · rw [← theta1_at_four_ninths] at hs1 hs2 hs3
      exact Or.inr
        ((at_theta1_iff_of_le_four_ninths hn (by norm_num) le_rfl μ).mp ⟨hs1, hs2, hs3, hpμ⟩)
    · exact Or.inl (h_gt.mp ⟨c1, hc1, hc0, hs1, hs2, hs3, hpμ⟩)
  · rintro (h | h)
    · rcases h_gt.mpr h with ⟨c1, _, hc0, hs⟩; exact ⟨c1, hc0, hs⟩
    · refine ⟨theta9 n, hθ9_neg.le, ?_⟩
      rw [← theta1_at_four_ninths]
      exact (at_theta1_iff_of_le_four_ninths hn (by norm_num) le_rfl μ).mpr h

private lemma row8_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp4 : p < (4 / 9 : ℝ))
    (μ : ℝ) :
    problemIII n p μ ↔
      (n = 1 ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta1 n p) ∨
        (n = 1 ∧ theta5 n p μ < theta1 n p ∧ μ ≥ theta7 n p) ∨
        (n = 1 ∧ -p ≤ μ - 1 ∧ μ - 1 ≤ p) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hp1 : p ≠ 1 := by linarith
  have hQ : 0 < 4 * p ^ 2 - 9 * p + 4 :=
    quad_poly_pos_of_lt_n1 (lt_trans hp4 four_ninths_lt_n1Param)
  have hθ1_neg : theta1 n p < 0 := theta1_neg hn hp1
  have hφ3_eq_one : phi3Cond n p ↔ n = 1 := by
    rw [phi3Cond_iff_num_pos hn p]
    constructor
    · intro h
      have hn2 : n < 2 := by
        by_contra hge; have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        nlinarith
      omega
    · rintro rfl; simp only [Nat.cast_one, one_mul]; linarith
  rw [problemIII_iff_s1_s2_s3 hn hp0 μ]
  have h_gt :
      (∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ 0 ∧
        0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
        p ≥ 1 - μ / (n : ℝ)) ↔
        (n = 1 ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta1 n p) := by
    have hbody : ∀ {c1 : ℝ}, theta1 n p < c1 →
        ((0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
          p ≥ 1 - μ / (n : ℝ)) ↔
          (theta7 n p ≤ μ ∧ c1 ≤ eta1Param n p ∧ c1 ≤ theta4 n p μ)) := by
      intro c1 hc1
      rw [s1_nonneg_iff hn p μ c1, s2_nonneg_iff_of_pos hn hQ μ c1,
        s3_nonneg_iff_of_lt_gt hn hp4 hc1, p_ge_one_sub_mu_div_iff hn p μ]
      have h13 : mu3Param n p c1 < mu1Param n p c1 := mu3_lt_mu1_of_gt hn hp1 hc1
      have h32 : mu3Param n p c1 ≤ mu2Param n p c1 := mu3_le_mu2_of_pos hn hp1 hQ hc1
      have h14 : mu1Param n p c1 < mu4Param n p c1 := by
        rw [← sub_neg, mu1_sub_mu4 hn0 (by linarith) c1]
        have hpos : 0 < (p - 1) ^ 2 * c1 + 2 * (n : ℝ) := by
          rw [← mu1_sub_mu3 hn0 p c1, sub_pos]; exact h13
        exact div_neg_of_pos_of_neg (mul_pos (by positivity) hpos) (by linarith)
      constructor
      · rintro ⟨_, _, hμ3 | h4μ, h7μ⟩
        · exact ⟨h7μ, (theta7_le_mu3_iff hn hp1 c1).mp (le_trans h7μ hμ3),
            (mu_le_mu3_iff hn hp1 μ c1).mp hμ3⟩
        · exfalso; linarith
      · rintro ⟨h7μ, _, hc4⟩
        have hμ3 : μ ≤ mu3Param n p c1 := (mu_le_mu3_iff hn hp1 μ c1).mpr hc4
        exact ⟨le_trans hμ3 h13.le, le_trans hμ3 h32, Or.inl hμ3, h7μ⟩
    have hη_neg : eta1Param n p < 0 := by
      rw [eta1Param_def]; exact div_neg_of_pos_of_neg (by positivity) (by linarith)
    have hex :
        (∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ 0 ∧
          0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
          p ≥ 1 - μ / (n : ℝ)) ↔
          (theta7 n p ≤ μ ∧ ∃ c1 : ℝ, theta1 n p < c1 ∧ c1 ≤ eta1Param n p ∧ c1 ≤ theta4 n p μ) :=
      ⟨fun ⟨c1, hc1, _, hs⟩ ↦ let ⟨h7μ, hcη, hc4⟩ := (hbody hc1).mp hs; ⟨h7μ, c1, hc1, hcη, hc4⟩,
       fun ⟨h7μ, c1, hc1, hcη, hc4⟩ ↦
        ⟨c1, hc1, le_trans hcη hη_neg.le, (hbody hc1).mpr ⟨h7μ, hcη, hc4⟩⟩⟩
    rw [hex, exists_c1_open_le_le, theta1_lt_eta1_iff hn hp1, hφ3_eq_one]; tauto
  have h_lt :
      (∃ c1 : ℝ, c1 < theta1 n p ∧ c1 ≤ 0 ∧
        0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
        p ≥ 1 - μ / (n : ℝ)) ↔
        (n = 1 ∧ theta5 n p μ < theta1 n p ∧ μ ≥ theta7 n p) := by
    have hbody : ∀ {c1 : ℝ}, c1 < theta1 n p →
        ((0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
          p ≥ 1 - μ / (n : ℝ)) ↔
          (theta7 n p ≤ μ ∧ theta2 n p ≤ c1 ∧ theta5 n p μ ≤ c1)) := by
      intro c1 hc1
      rw [s1_nonneg_iff hn p μ c1, s2_nonneg_iff_of_pos hn hQ μ c1,
        s3_nonneg_iff_of_lt_lt hn hp4 hc1, p_ge_one_sub_mu_div_iff hn p μ]
      have h13 : mu1Param n p c1 < mu3Param n p c1 := mu1_lt_mu3_of_lt hn hp1 hc1
      have hneg : (p - 1) ^ 2 * c1 + 2 * (n : ℝ) < 0 := by
        rw [← mu1_sub_mu3 hn0 p c1, sub_neg]; exact h13
      have h41 : mu4Param n p c1 < mu1Param n p c1 := by
        rw [← sub_pos, mu1_sub_mu4 hn0 (by linarith) c1]
        exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) hneg) (by linarith)
      have h42 : mu4Param n p c1 < mu2Param n p c1 := by
        rw [← sub_pos, mu2_sub_mu4 hn0 hQ.ne' (by linarith) c1]
        have h3p : 0 < (3 * p - 4) ^ 2 := sq_pos_of_ne_zero (by linarith)
        have hnum : p * (3 * p - 4) ^ 2 * ((p - 1) ^ 2 * c1 + 2 * (n : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hp0 h3p) hneg
        exact div_pos_of_neg_of_neg hnum (mul_neg_of_pos_of_neg hQ (by linarith))
      constructor
      · rintro ⟨_, _, hμ4 | h3μ, h7μ⟩
        · exact ⟨h7μ, (theta7_le_mu4_iff_of_lt hn hp0 hp4 c1).mp (le_trans h7μ hμ4),
            (mu_le_mu4_iff_of_lt hn hp0 hp4 μ c1).mp hμ4⟩
        · exfalso; linarith
      · rintro ⟨h7μ, _, hc5⟩
        have hμ4 : μ ≤ mu4Param n p c1 := (mu_le_mu4_iff_of_lt hn hp0 hp4 μ c1).mpr hc5
        exact ⟨le_trans hμ4 h41.le, le_trans hμ4 h42.le, Or.inl hμ4, h7μ⟩
    have hex :
        (∃ c1 : ℝ, c1 < theta1 n p ∧ c1 ≤ 0 ∧
          0 ≤ s1Param n p μ c1 ∧ 0 ≤ s2Param n p μ c1 ∧ 0 ≤ s3Param n p μ c1 ∧
          p ≥ 1 - μ / (n : ℝ)) ↔
          (theta7 n p ≤ μ ∧
            ∃ c1 : ℝ, theta2 n p ≤ c1 ∧ theta5 n p μ ≤ c1 ∧ c1 < theta1 n p) :=
      ⟨fun ⟨c1, hc1, _, hs⟩ ↦ let ⟨h7μ, hc2, hc5⟩ := (hbody hc1).mp hs; ⟨h7μ, c1, hc2, hc5, hc1⟩,
       fun ⟨h7μ, c1, hc2, hc5, hc1⟩ ↦
        ⟨c1, hc1, le_trans hc1.le hθ1_neg.le, (hbody hc1).mpr ⟨h7μ, hc2, hc5⟩⟩⟩
    have h21 : theta2 n p < theta1 n p ↔ n = 1 := by
      have hD : 0 < 4 * (n : ℝ) + 9 * p - 4 := four_n_add_nine_p_sub_four_pos hn hp0
      have hpos : 0 < 18 * (n : ℝ) * (4 / 9 - p) / ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)) :=
        div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (sub_one_sq_pos hp1) hD)
      have heq : theta1 n p - theta2 n p =
          (18 * (n : ℝ) * (4 / 9 - p) / ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4))) *
            ((n : ℝ) * p - (n : ℝ) + 1) := by
        have h := theta2_sub_theta1 n hp1 hD.ne'; linear_combination -h
      rw [← sub_pos, heq, mul_pos_iff_of_pos_left hpos, ← phi3Cond_iff_num_pos hn p, hφ3_eq_one]
    rw [hex, exists_c1_le_le_lt, h21]; tauto
  constructor
  · rintro ⟨c1, hc0, hs1, hs2, hs3, hpμ⟩
    rcases lt_trichotomy c1 (theta1 n p) with hc1 | rfl | hc1
    · exact Or.inr (Or.inl (h_lt.mp ⟨c1, hc1, hc0, hs1, hs2, hs3, hpμ⟩))
    · exact Or.inr (Or.inr
        ((at_theta1_iff_of_le_four_ninths hn hp0 hp4.le μ).mp ⟨hs1, hs2, hs3, hpμ⟩))
    · exact Or.inl (h_gt.mp ⟨c1, hc1, hc0, hs1, hs2, hs3, hpμ⟩)
  · rintro (h | h | h)
    · rcases h_gt.mpr h with ⟨c1, _, hc0, hs⟩; exact ⟨c1, hc0, hs⟩
    · rcases h_lt.mpr h with ⟨c1, _, hc0, hs⟩; exact ⟨c1, hc0, hs⟩
    · exact ⟨theta1 n p, hθ1_neg.le,
        (at_theta1_iff_of_le_four_ninths hn hp0 hp4.le μ).mpr h⟩

end CaseAnalysis

section MainTheorem

/-- Sufficiency of the quantifier-free Table 1 condition `phiFormula n p μ` for
`problemIII n p μ`. -/
theorem problemIII_of_phiFormula {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    (μ : ℝ) (h : phiFormula n p μ) : problemIII n p μ := by
  rw [phiFormula_iff_disjunction] at h
  simp only [tableEntry_def, tableRowCond_def, tableColCond_def] at h
  rcases h with h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h
  · exact (row1_3_iff hn (lt_trans thirteen_ninths_lt_n2Param h.1) h.1.ne' μ).mpr (Or.inl h.2)
  · exact (row1_3_iff hn (lt_trans thirteen_ninths_lt_n2Param h.1) h.1.ne' μ).mpr (Or.inr h.2)
  · rcases h with ⟨rfl, h⟩; exact (row2_iff hn μ).mpr (Or.inl h)
  · rcases h with ⟨rfl, h⟩; exact (row2_iff hn μ).mpr (Or.inr h)
  · exact (row1_3_iff hn h.1.1 h.1.2.ne μ).mpr (Or.inl h.2)
  · exact (row1_3_iff hn h.1.1 h.1.2.ne μ).mpr (Or.inr h.2)
  · exact (row4_6_iff hn (lt_trans four_ninths_lt_n1Param h.1.1) h.1.2.1 h.1.2.2 h.1.1.ne' μ).mpr
      (Or.inl h.2)
  · exact (row4_6_iff hn (lt_trans four_ninths_lt_n1Param h.1.1) h.1.2.1 h.1.2.2 h.1.1.ne' μ).mpr
      (Or.inr (Or.inl h.2))
  · exact (row4_6_iff hn (lt_trans four_ninths_lt_n1Param h.1.1) h.1.2.1 h.1.2.2 h.1.1.ne' μ).mpr
      (Or.inr (Or.inr h.2))
  · rcases h with ⟨rfl, h⟩; exact (row5_iff hn μ).mpr (Or.inl h)
  · rcases h with ⟨rfl, h⟩; exact (row5_iff hn μ).mpr (Or.inr (Or.inl h))
  · rcases h with ⟨rfl, h⟩; exact (row5_iff hn μ).mpr (Or.inr (Or.inr h))
  · exact (row4_6_iff hn h.1.1 (by linarith [n1Param_lt_one]) hp1 h.1.2.ne μ).mpr (Or.inl h.2)
  · exact (row4_6_iff hn h.1.1 (by linarith [n1Param_lt_one]) hp1 h.1.2.ne μ).mpr
      (Or.inr (Or.inl h.2))
  · exact (row4_6_iff hn h.1.1 (by linarith [n1Param_lt_one]) hp1 h.1.2.ne μ).mpr
      (Or.inr (Or.inr h.2))
  · rcases h with ⟨rfl, h⟩; exact (row7_iff hn μ).mpr (Or.inl h)
  · rcases h with ⟨rfl, h⟩; exact (row7_iff hn μ).mpr (Or.inr h)
  · exact (row8_iff hn h.1.1 h.1.2 μ).mpr (Or.inl h.2)
  · exact (row8_iff hn h.1.1 h.1.2 μ).mpr (Or.inr (Or.inl h.2))
  · exact (row8_iff hn h.1.1 h.1.2 μ).mpr (Or.inr (Or.inr h.2))

private lemma mem_phi_of_entry (i j : ℕ) {n : ℕ} {p μ : ℝ}
    (hr : tableRowCond i p) (hc : tableColCond i j n p μ)
    (hi : i ∈ Finset.Icc 1 8 := by decide) (hj : j ∈ Finset.Icc 2 4 := by decide) :
    phiFormula n p μ :=
  (phiFormula_def n p μ).mpr ⟨i, hi, j, hj, (tableEntry_def i j n p μ).mpr ⟨hr, hc⟩⟩

/-- Necessity of the quantifier-free Table 1 condition `phiFormula n p μ` for
`problemIII n p μ`. -/
theorem phiFormula_of_problemIII {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    (μ : ℝ) (h : problemIII n p μ) : phiFormula n p μ := by
  rcases lt_trichotomy p (4 / 9 : ℝ) with hp4 | rfl | hp4
  · rcases (row8_iff hn hp0 hp4 μ).mp h with ⟨rfl, h82⟩ | ⟨rfl, h83⟩ | ⟨rfl, h84⟩
    · exact mem_phi_of_entry 8 2
        (by rw [tableRowCond_def]; exact ⟨hp0, hp4⟩)
        (by rw [tableColCond_def]; exact ⟨rfl, h82⟩)
    · exact mem_phi_of_entry 8 3
        (by rw [tableRowCond_def]; exact ⟨hp0, hp4⟩)
        (by rw [tableColCond_def]; exact ⟨rfl, h83⟩)
    · exact mem_phi_of_entry 8 4
        (by rw [tableRowCond_def]; exact ⟨hp0, hp4⟩)
        (by rw [tableColCond_def]; exact ⟨rfl, h84⟩)
  · rcases (row7_iff hn μ).mp h with ⟨rfl, h72⟩ | ⟨rfl, h74⟩
    · exact mem_phi_of_entry 7 2 (by rw [tableRowCond_def]; exact rfl)
        (by rw [tableColCond_def]; exact ⟨rfl, h72⟩)
    · exact mem_phi_of_entry 7 4 (by rw [tableRowCond_def]; exact rfl)
        (by rw [tableColCond_def]; exact ⟨rfl, h74⟩)
  · rcases lt_trichotomy p n1Param with hp_n1 | rfl | hp_n1
    · have hp13 : p ≤ (13 / 9 : ℝ) := by linarith [n1Param_lt_one]
      rcases (row4_6_iff hn hp4 hp13 hp1 hp_n1.ne μ).mp h with h62 | h63 | h64
      · exact mem_phi_of_entry 6 2 (by rw [tableRowCond_def]; exact ⟨hp4, hp_n1⟩)
          (by rw [tableColCond_def]; exact h62)
      · exact mem_phi_of_entry 6 3 (by rw [tableRowCond_def]; exact ⟨hp4, hp_n1⟩)
          (by rw [tableColCond_def]; exact h63)
      · exact mem_phi_of_entry 6 4 (by rw [tableRowCond_def]; exact ⟨hp4, hp_n1⟩)
          (by rw [tableColCond_def]; exact h64)
    · rcases (row5_iff hn μ).mp h with h52 | h53 | h54
      · exact mem_phi_of_entry 5 2 (by rw [tableRowCond_def]; exact rfl)
          (by rw [tableColCond_def]; exact h52)
      · exact mem_phi_of_entry 5 3 (by rw [tableRowCond_def]; exact rfl)
          (by rw [tableColCond_def]; exact h53)
      · exact mem_phi_of_entry 5 4 (by rw [tableRowCond_def]; exact rfl)
          (by rw [tableColCond_def]; exact h54)
    · rcases le_or_gt p (13 / 9 : ℝ) with hp13 | hp13
      · rcases (row4_6_iff hn hp4 hp13 hp1 hp_n1.ne' μ).mp h with h42 | h43 | h44
        · exact mem_phi_of_entry 4 2 (by rw [tableRowCond_def]; exact ⟨hp_n1, hp13, hp1⟩)
            (by rw [tableColCond_def]; exact h42)
        · exact mem_phi_of_entry 4 3 (by rw [tableRowCond_def]; exact ⟨hp_n1, hp13, hp1⟩)
            (by rw [tableColCond_def]; exact h43)
        · exact mem_phi_of_entry 4 4 (by rw [tableRowCond_def]; exact ⟨hp_n1, hp13, hp1⟩)
            (by rw [tableColCond_def]; exact h44)
      · rcases lt_trichotomy p n2Param with hp_n2 | rfl | hp_n2
        · rcases (row1_3_iff hn hp13 hp_n2.ne μ).mp h with h32 | h34
          · exact mem_phi_of_entry 3 2 (by rw [tableRowCond_def]; exact ⟨hp13, hp_n2⟩)
              (by rw [tableColCond_def]; exact h32)
          · exact mem_phi_of_entry 3 4 (by rw [tableRowCond_def]; exact ⟨hp13, hp_n2⟩)
              (by rw [tableColCond_def]; exact h34)
        · rcases (row2_iff hn μ).mp h with h22 | h24
          · exact mem_phi_of_entry 2 2 (by rw [tableRowCond_def]; exact rfl)
              (by rw [tableColCond_def]; exact h22)
          · exact mem_phi_of_entry 2 4 (by rw [tableRowCond_def]; exact rfl)
              (by rw [tableColCond_def]; exact h24)
        · rcases (row1_3_iff hn hp13 hp_n2.ne' μ).mp h with h12 | h14
          · exact mem_phi_of_entry 1 2 (by rw [tableRowCond_def]; exact hp_n2)
              (by rw [tableColCond_def]; exact h12)
          · exact mem_phi_of_entry 1 4 (by rw [tableRowCond_def]; exact hp_n2)
              (by rw [tableColCond_def]; exact h14)

/-- Main quantifier-elimination equivalence: for `n ≥ 1`, `p > 0`, and `p ≠ 1`, `problemIII n p μ`
holds if and only if `(n, p, μ)` satisfies `phiFormula n p μ`. -/
theorem problemIII_iff_phi {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    (μ : ℝ) : problemIII n p μ ↔ phiFormula n p μ :=
  ⟨phiFormula_of_problemIII hn hp0 hp1 μ, problemIII_of_phiFormula hn hp0 hp1 μ⟩

end MainTheorem

end Papers.arxiv_2103_06650
