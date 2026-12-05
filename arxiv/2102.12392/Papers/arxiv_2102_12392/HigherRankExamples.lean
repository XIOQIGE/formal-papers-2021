module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Pletser, "Closed Form Equations
   for Triangular Numbers Multiple of Other Triangular Numbers", arXiv:2102.12392 (v1),
   https://arxiv.org/abs/2102.12392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12392.Defs
public import Papers.arxiv_2102_12392.GeneralClosedForm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Closed-Form Equations for Ranks `r = 3` and `r = 4` (`arXiv:2102.12392v1`, Sections 2.4–2.5)

Formalization of the general closed-form solutions for rank `r = 3` (`\rho = 1`,
`main.tex:306-330`) and rank `r = 4` (`\rho = 2`, `main.tex:332-366`), together with the
parameters and infinite integer solution families for the smallest multipliers `k = 10` (`r = 3`)
and `k = 13` (`r = 4`), and the verified erratum repair and counterexample for the `r = 3`
constant `A'` (`main.tex:321`).

## Main declarations

- `Papers.arxiv_2102_12392.rankThreeConstA`, `rankThreeConstA'`, `rankThreeConstA''`,
  `rankThreeConstB`, `rankThreeConstB'`, `rankThreeConstB''`, `rankThreeClosedForm` — general
  `r = 3` closed-form constants and sequence (`main.tex:311-326`, with repaired `A'`).
- `Papers.arxiv_2102_12392.rankThreeClosedForm_isRankRecurrence` — recurrence and all six
  boundary conditions `t_0 = t_{-1} = 0`, `t_1 = t_{-2} = t_1`, `t_2 = t_{-3} = t_2`.
- `Papers.arxiv_2102_12392.rankThree_paper_A'_counterexample` — disproof of the un-squared
  leading term `\alpha (2 \alpha + \beta^3)` in `main.tex:321` at `n = 0` for `k = 10`.
- `Papers.arxiv_2102_12392.k10_alpha_pow_identity`, `k10_beta_pow_identity`,
  `k10_charRootAlpha_eq`, `k10_charRootBeta_eq`, `k10_rankThreeClosedForm_eq_int`,
  `k10_isTriangularMultiple_all` — parameters, closed-form/recurrence equivalence, and infinite
  solution family for `k = 10` (`main.tex:327-330`).
- `Papers.arxiv_2102_12392.rankFourConstA`, `rankFourConstA'`, `rankFourConstA''`,
  `rankFourConstA'''`, `rankFourConstB`, `rankFourConstB'`, `rankFourConstB''`,
  `rankFourConstB'''`, `rankFourClosedForm` — general `r = 4` closed-form constants and
  sequence (`main.tex:337-362`).
- `Papers.arxiv_2102_12392.rankFourClosedForm_mod_four` — residue-class simplifications for
  `n \equiv 0, 1, 2, 3 \pmod 4` (`main.tex:342-348`).
- `Papers.arxiv_2102_12392.rankFourClosedForm_isRankRecurrence` — recurrence and all eight
  boundary conditions `t_0 = t_{-1} = 0`, `t_1 = t_{-2} = t_1`, `t_2 = t_{-3} = t_2`,
  `t_3 = t_{-4} = t_3`.
- `Papers.arxiv_2102_12392.k13_alpha_pow_identity`, `k13_beta_pow_identity`,
  `k13_charRootAlpha_eq`, `k13_charRootBeta_eq`, `k13_rankFourClosedForm_eq_int`,
  `k13_isTriangularMultiple_all` — parameters, closed-form/recurrence equivalence, and infinite
  solution family for `k = 13` (`main.tex:363-366`).

## Source correspondence

- `main.tex` (`arXiv:2102.12392v1`), Sections 2.4 and 2.5
  (`main.tex:306-367`).

## Formalization Notes

- At `main.tex:321`, the constant `A'` for `r = 3` is printed with `\alpha (2 \alpha + \beta^3)`
  in the leading term instead of `\alpha (2 \alpha^2 + \beta^3)`; `rankThreeConstA'` uses the
  repaired numerator and `rankThree_paper_A'_counterexample` proves that the printed expression
  violates `t_0 = 0` for `k = 10`.
- At `main.tex:365` (`k = 13`), `(649 - 180 \sqrt{13})^{1/4}` equals `(5 \sqrt{13} - 18)^{1/2}`
  since `18 - 5 \sqrt{13} < 0`.
-/

public section

namespace Papers.arxiv_2102_12392

/-! ### Section 2.4: Closed-form equations for `r = 3` (`\rho = 1`) -/

/-- Constant `A` for rank `r = 3` (`main.tex:320`). -/
noncomputable def rankThreeConstA (α β t₁ t₂ : ℝ) : ℝ :=
  (α * (α ^ 2 - β ^ 3) + (2 * t₁ + 1) * α ^ 2 * (1 - β ^ 3) + (2 * t₂ + 1) * (α - 1)) /
    (6 * (α ^ 3 - β ^ 3))

/-- Repaired constant `A'` for rank `r = 3` (`main.tex:321` with `\alpha (2 \alpha^2 + \beta^3)`).
-/
noncomputable def rankThreeConstA' (α β t₁ t₂ : ℝ) : ℝ :=
  (α * (2 * α ^ 2 + β ^ 3) - (2 * t₁ + 1) * α ^ 2 * (1 - β ^ 3) - (2 * t₂ + 1) * (α + 2)) /
    (6 * (α ^ 3 - β ^ 3))

/-- Constant `A''` for rank `r = 3` (`main.tex:322`). -/
noncomputable def rankThreeConstA'' (α β t₁ t₂ : ℝ) : ℝ :=
  Real.sqrt 3 * α * (β ^ 3 + (2 * t₁ + 1) * α * (1 - β ^ 3) - (2 * t₂ + 1)) /
    (6 * (α ^ 3 - β ^ 3))

/-- Constant `B` for rank `r = 3` (`main.tex:323`). -/
noncomputable def rankThreeConstB (α β t₁ t₂ : ℝ) : ℝ :=
  (β * (α ^ 3 - β ^ 2) + (2 * t₁ + 1) * β ^ 2 * (α ^ 3 - 1) - (2 * t₂ + 1) * (β - 1)) /
    (6 * (α ^ 3 - β ^ 3))

/-- Constant `B'` for rank `r = 3` (`main.tex:324`). -/
noncomputable def rankThreeConstB' (α β t₁ t₂ : ℝ) : ℝ :=
  (-β * (α ^ 3 + 2 * β ^ 2) - (2 * t₁ + 1) * β ^ 2 * (α ^ 3 - 1) + (2 * t₂ + 1) * (β + 2)) /
    (6 * (α ^ 3 - β ^ 3))

/-- Constant `B''` for rank `r = 3` (`main.tex:325`). -/
noncomputable def rankThreeConstB'' (α β t₁ t₂ : ℝ) : ℝ :=
  Real.sqrt 3 * β * (-α ^ 3 + (2 * t₁ + 1) * β * (α ^ 3 - 1) + (2 * t₂ + 1)) /
    (6 * (α ^ 3 - β ^ 3))

/-- Complete closed-form sequence `t_n` for rank `r = 3` (`main.tex:311-315`). -/
@[expose] noncomputable def rankThreeClosedForm (α β t₁ t₂ : ℝ) (n : ℤ) : ℝ :=
  (rankThreeConstA α β t₁ t₂ + rankThreeConstA' α β t₁ t₂ * Real.cos (2 * (n : ℝ) * Real.pi / 3) +
    rankThreeConstA'' α β t₁ t₂ * Real.sin (2 * (n : ℝ) * Real.pi / 3)) * α ^ n +
  (rankThreeConstB α β t₁ t₂ + rankThreeConstB' α β t₁ t₂ * Real.cos (2 * (n : ℝ) * Real.pi / 3) +
    rankThreeConstB'' α β t₁ t₂ * Real.sin (2 * (n : ℝ) * Real.pi / 3)) * β ^ n - 1 / 2

/-- Evaluation lemma for `rankThreeClosedForm`. -/
@[simp]
theorem rankThreeClosedForm_apply (α β t₁ t₂ : ℝ) (n : ℤ) :
    rankThreeClosedForm α β t₁ t₂ n =
      (rankThreeConstA α β t₁ t₂ +
        rankThreeConstA' α β t₁ t₂ * Real.cos (2 * (n : ℝ) * Real.pi / 3) +
        rankThreeConstA'' α β t₁ t₂ * Real.sin (2 * (n : ℝ) * Real.pi / 3)) * α ^ n +
      (rankThreeConstB α β t₁ t₂ +
        rankThreeConstB' α β t₁ t₂ * Real.cos (2 * (n : ℝ) * Real.pi / 3) +
        rankThreeConstB'' α β t₁ t₂ * Real.sin (2 * (n : ℝ) * Real.pi / 3)) * β ^ n - 1 / 2 :=
  rfl

private theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]

private theorem cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  have h1 : 4 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi / 3 := by ring
  rw [h1, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h1 : 4 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi / 3 := by ring
  rw [h1, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

/-- The `r = 3` closed-form sequence satisfies `IsRankRecurrence 3 \kappa` on `ℤ`
(`main.tex:311-315`). -/
theorem rankThreeClosedForm_isRankRecurrence {κ α β t₁ t₂ : ℝ}
    (hsum : α ^ 3 + β ^ 3 = 2 * (κ + 1)) (hprod : (α * β) ^ 3 = 1)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsRankRecurrence 3 κ (rankThreeClosedForm α β t₁ t₂) := by
  have heq : rankThreeClosedForm α β t₁ t₂ =
      generalOddComplete 1 α β (rankThreeConstA α β t₁ t₂) (rankThreeConstB α β t₁ t₂)
        (fun _ ↦ rankThreeConstA' α β t₁ t₂) (fun _ ↦ rankThreeConstA'' α β t₁ t₂)
        (fun _ ↦ rankThreeConstB' α β t₁ t₂) (fun _ ↦ rankThreeConstB'' α β t₁ t₂) := by
    ext n
    simp only [rankThreeClosedForm_apply, generalOddComplete_def, generalOddHomog_def,
      Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one]
    ring
  rw [heq]
  exact generalOddComplete_isRankRecurrence 1 hα hβ hsum hprod _ _ _ _ _ _

/-- The `r = 3` closed-form constants (`main.tex:320-325` with repaired `A'`) satisfy all six
boundary conditions `t_0 = t_{-1} = 0`, `t_1 = t_{-2} = t_1`, `t_2 = t_{-3} = t_2`. -/
theorem rankThreeClosedForm_boundary {α β t₁ t₂ : ℝ}
    (hαβ : α * β = 1) (hne : α ^ 3 ≠ β ^ 3) :
    rankThreeClosedForm α β t₁ t₂ 0 = 0 ∧
    rankThreeClosedForm α β t₁ t₂ (-1) = 0 ∧
    rankThreeClosedForm α β t₁ t₂ 1 = t₁ ∧
    rankThreeClosedForm α β t₁ t₂ (-2) = t₁ ∧
    rankThreeClosedForm α β t₁ t₂ 2 = t₂ ∧
    rankThreeClosedForm α β t₁ t₂ (-3) = t₂ := by
  have hα0 : α ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
  have hβeq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
  have hne6 : α ^ 6 - 1 ≠ 0 := by
    intro h0
    apply hne
    rw [hβeq, inv_pow]
    have hα3 : α ^ 3 ≠ 0 := pow_ne_zero 3 hα0
    field_simp [hα3]
    linarith [show (α ^ 3) ^ 2 = α ^ 6 by ring]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc0 : Real.cos (2 * ((0 : ℤ) : ℝ) * Real.pi / 3) = 1 := by simp
  have hs0 : Real.sin (2 * ((0 : ℤ) : ℝ) * Real.pi / 3) = 0 := by simp
  have hc1 : Real.cos (2 * ((1 : ℤ) : ℝ) * Real.pi / 3) = -(1 / 2) := by
    simpa using cos_two_pi_div_three
  have hs1 : Real.sin (2 * ((1 : ℤ) : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2 := by
    simpa using sin_two_pi_div_three
  have hcm1 : Real.cos (2 * ((-1 : ℤ) : ℝ) * Real.pi / 3) = -(1 / 2) := by
    have : 2 * ((-1 : ℤ) : ℝ) * Real.pi / 3 = -(2 * Real.pi / 3) := by push_cast; ring
    rw [this, Real.cos_neg, cos_two_pi_div_three]
  have hsm1 : Real.sin (2 * ((-1 : ℤ) : ℝ) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have : 2 * ((-1 : ℤ) : ℝ) * Real.pi / 3 = -(2 * Real.pi / 3) := by push_cast; ring
    rw [this, Real.sin_neg, sin_two_pi_div_three]
  have hc2 : Real.cos (2 * ((2 : ℤ) : ℝ) * Real.pi / 3) = -(1 / 2) := by
    have : 2 * ((2 : ℤ) : ℝ) * Real.pi / 3 = 4 * Real.pi / 3 := by push_cast; ring
    rw [this, cos_four_pi_div_three]
  have hs2 : Real.sin (2 * ((2 : ℤ) : ℝ) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have : 2 * ((2 : ℤ) : ℝ) * Real.pi / 3 = 4 * Real.pi / 3 := by push_cast; ring
    rw [this, sin_four_pi_div_three]
  have hcm2 : Real.cos (2 * ((-2 : ℤ) : ℝ) * Real.pi / 3) = -(1 / 2) := by
    have : 2 * ((-2 : ℤ) : ℝ) * Real.pi / 3 = -(4 * Real.pi / 3) := by push_cast; ring
    rw [this, Real.cos_neg, cos_four_pi_div_three]
  have hsm2 : Real.sin (2 * ((-2 : ℤ) : ℝ) * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * ((-2 : ℤ) : ℝ) * Real.pi / 3 = -(4 * Real.pi / 3) := by push_cast; ring
    rw [this, Real.sin_neg, sin_four_pi_div_three]; ring
  have hcm3 : Real.cos (2 * ((-3 : ℤ) : ℝ) * Real.pi / 3) = 1 := by
    have : 2 * ((-3 : ℤ) : ℝ) * Real.pi / 3 = -(2 * Real.pi) := by push_cast; ring
    rw [this, Real.cos_neg, Real.cos_two_pi]
  have hsm3 : Real.sin (2 * ((-3 : ℤ) : ℝ) * Real.pi / 3) = 0 := by
    have : 2 * ((-3 : ℤ) : ℝ) * Real.pi / 3 = -(2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_neg, Real.sin_two_pi, neg_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rankThreeClosedForm_apply, hc0, hs0, zpow_zero, zpow_zero]
    dsimp [rankThreeConstA, rankThreeConstA', rankThreeConstB, rankThreeConstB']
    rw [hβeq]
    field_simp [hα0, hne6]
    ring
  · rw [rankThreeClosedForm_apply, hcm1, hsm1, zpow_neg_one, zpow_neg_one]
    dsimp [rankThreeConstA, rankThreeConstA', rankThreeConstA'',
      rankThreeConstB, rankThreeConstB', rankThreeConstB'']
    rw [hβeq]
    field_simp [hα0, hne6]
    rw [hsq3]
    ring
  · rw [rankThreeClosedForm_apply, hc1, hs1, zpow_one, zpow_one]
    dsimp [rankThreeConstA, rankThreeConstA', rankThreeConstA'',
      rankThreeConstB, rankThreeConstB', rankThreeConstB'']
    rw [hβeq]
    field_simp [hα0, hne6]
    rw [hsq3]
    ring
  · rw [rankThreeClosedForm_apply, hcm2, hsm2, show (-2 : ℤ) = -(2 : ℕ) by norm_num,
      zpow_neg, zpow_natCast]
    dsimp [rankThreeConstA, rankThreeConstA', rankThreeConstA'',
      rankThreeConstB, rankThreeConstB', rankThreeConstB'']
    rw [hβeq]
    field_simp [hα0, hne6]
    rw [hsq3]
    ring
  · rw [rankThreeClosedForm_apply, hc2, hs2, show (2 : ℤ) = (2 : ℕ) by norm_num,
      zpow_natCast]
    dsimp [rankThreeConstA, rankThreeConstA', rankThreeConstA'',
      rankThreeConstB, rankThreeConstB', rankThreeConstB'']
    rw [hβeq]
    field_simp [hα0, hne6]
    rw [hsq3]
    ring
  · rw [rankThreeClosedForm_apply, hcm3, hsm3, show (-3 : ℤ) = -(3 : ℕ) by norm_num,
      zpow_neg, zpow_natCast]
    dsimp [rankThreeConstA, rankThreeConstA', rankThreeConstB, rankThreeConstB']
    rw [hβeq]
    field_simp [hα0, hne6]
    ring

/-- Unrepaired expression for `A'` printed at `main.tex:321` with `\alpha (2 \alpha + \beta^3)`
instead of `\alpha (2 \alpha^2 + \beta^3)`. -/
noncomputable def rankThreeConstA'_paper (α β t₁ t₂ : ℝ) : ℝ :=
  (α * (2 * α + β ^ 3) - (2 * t₁ + 1) * α ^ 2 * (1 - β ^ 3) - (2 * t₂ + 1) * (α + 2)) /
    (6 * (α ^ 3 - β ^ 3))

/-- Counterexample demonstrating that using the printed `rankThreeConstA'_paper` (`main.tex:321`)
violates the initial condition `t_0 = 0` whenever `1 < \alpha` and `\alpha \beta = 1` (in
particular for `k = 10` where `\alpha = (19 + 6 \sqrt{10})^{1/3} > 1`). -/
theorem rankThree_paper_A'_counterexample {α β : ℝ} (t₁ t₂ : ℝ)
    (hα1 : 1 < α) (hαβ : α * β = 1) :
    (rankThreeConstA α β t₁ t₂ + rankThreeConstA'_paper α β t₁ t₂ +
      rankThreeConstB α β t₁ t₂ + rankThreeConstB' α β t₁ t₂ - 1 / 2) ≠ 0 := by
  have hα0 : α ≠ 0 := by linarith
  have hβeq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
  have hα3 : 1 < α ^ 3 := one_lt_pow₀ hα1 (by norm_num)
  have hβ3 : β ^ 3 < 1 := by
    rw [hβeq, inv_pow]
    exact inv_lt_one_of_one_lt₀ hα3
  have hne : α ^ 3 ≠ β ^ 3 := ne_of_gt (lt_trans hβ3 hα3)
  have h6 : 6 * (α ^ 3 - β ^ 3) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  have hbnd : rankThreeClosedForm α β t₁ t₂ 0 = 0 :=
    (rankThreeClosedForm_boundary hαβ hne).1
  simp only [rankThreeClosedForm_apply, Int.cast_zero, mul_zero, zero_mul, zero_div,
    Real.cos_zero, Real.sin_zero, mul_one, add_zero, zpow_zero] at hbnd
  have hdiff :
      (rankThreeConstA α β t₁ t₂ + rankThreeConstA'_paper α β t₁ t₂ +
        rankThreeConstB α β t₁ t₂ + rankThreeConstB' α β t₁ t₂ - 1 / 2) -
      (rankThreeConstA α β t₁ t₂ + rankThreeConstA' α β t₁ t₂ +
        rankThreeConstB α β t₁ t₂ + rankThreeConstB' α β t₁ t₂ - 1 / 2) =
      -(2 * α ^ 2 * (α - 1)) / (6 * (α ^ 3 - β ^ 3)) := by
    dsimp [rankThreeConstA'_paper, rankThreeConstA']
    field_simp [h6]
    ring
  intro hzero
  have hnum : -(2 * α ^ 2 * (α - 1)) / (6 * (α ^ 3 - β ^ 3)) = 0 := by
    linarith [hdiff, hbnd, hzero]
  rw [div_eq_zero_iff] at hnum
  rcases hnum with hnum0 | hden0
  · have hpos : 0 < 2 * α ^ 2 * (α - 1) := by nlinarith
    linarith
  · exact h6 hden0

/-- Radical identity `(3 + \sqrt{10}) ^ 2 = 19 + 6 \sqrt{10}` for `k = 10` (`main.tex:328`). -/
theorem k10_alpha_pow_identity :
    (3 + Real.sqrt 10) ^ 2 = 19 + 6 * Real.sqrt 10 := by
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Radical identity `(3 - \sqrt{10}) ^ 2 = 19 - 6 \sqrt{10}` for `k = 10` (`main.tex:329`). -/
theorem k10_beta_pow_identity :
    (3 - Real.sqrt 10) ^ 2 = 19 - 6 * Real.sqrt 10 := by
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Closed-form simplification `\alpha = (19 + 6 \sqrt{10})^{1/3} = (3 + \sqrt{10})^{2/3}` for
`k = 10` (`main.tex:328`). -/
theorem k10_charRootAlpha_eq :
    charRootAlpha 3 18 = (3 + Real.sqrt 10) ^ ((2 : ℝ) / 3) := by
  have hrad : (18 + 1) + Real.sqrt (18 * (18 + 2)) = (3 + Real.sqrt 10) ^ 2 := by
    rw [show (18 : ℝ) * (18 + 2) = 6 ^ 2 * 10 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), k10_alpha_pow_identity]
    ring
  rw [charRootAlpha_def, Nat.cast_ofNat, hrad, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

/-- Closed-form simplification `\beta = (19 - 6 \sqrt{10})^{1/3} = (\sqrt{10} - 3)^{2/3}` for
`k = 10` (`main.tex:329`; note `3 - \sqrt{10} < 0` so `(3 - \sqrt{10})^2 = (\sqrt{10} - 3)^2`). -/
theorem k10_charRootBeta_eq :
    charRootBeta 3 18 = (Real.sqrt 10 - 3) ^ ((2 : ℝ) / 3) := by
  have h3 : (3 : ℝ) < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrad : (18 + 1) - Real.sqrt (18 * (18 + 2)) = (Real.sqrt 10 - 3) ^ 2 := by
    rw [show (18 : ℝ) * (18 + 2) = 6 ^ 2 * 10 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith [k10_beta_pow_identity, show (3 - Real.sqrt 10) ^ 2 = (Real.sqrt 10 - 3) ^ 2 by ring]
  rw [charRootBeta_def, Nat.cast_ofNat, hrad, ← Real.rpow_natCast,
    ← Real.rpow_mul (by linarith)]
  norm_num

/-- Agreement on `ℤ` between the `r = 3` closed-form formula (`t_1 = 1, t_2 = 6`) and the
integer-valued rank-`3` recurrence for `k = 10` (`\kappa = 18`, `main.tex:327-330`). -/
theorem k10_rankThreeClosedForm_eq_int (n : ℤ) :
    rankThreeClosedForm (charRootAlpha 3 18) (charRootBeta 3 18) 1 6 n =
      (mkRankRecurrenceInt 3 18 (-3)
        (fun j ↦ if j = -3 ∨ j = 2 then 6 else if j = -2 ∨ j = 1 then 1 else 0) n : ℝ) := by
  have hα1 : 1 < charRootAlpha 3 18 := one_lt_charRootAlpha (by norm_num) (by norm_num)
  have hβ1 : charRootBeta 3 18 < 1 := charRootBeta_lt_one (by norm_num) (by norm_num)
  have hne : charRootAlpha 3 18 ^ 3 ≠ charRootBeta 3 18 ^ 3 := by
    have hα3 : 1 < charRootAlpha 3 18 ^ 3 := one_lt_pow₀ hα1 (by norm_num)
    have hβ3 : charRootBeta 3 18 ^ 3 < 1 :=
      pow_lt_one₀ (charRootBeta_pos 3 (by norm_num)).le hβ1 (by norm_num)
    exact ne_of_gt (lt_trans hβ3 hα3)
  have hbnd := rankThreeClosedForm_boundary (t₁ := 1) (t₂ := 6)
    (charRootAlpha_mul_charRootBeta (by norm_num) (by norm_num)) hne
  have hrec1 : IsRankRecurrence 3 18
      (rankThreeClosedForm (charRootAlpha 3 18) (charRootBeta 3 18) 1 6) :=
    rankThreeClosedForm_isRankRecurrence
      (charRootAlpha_pow_add_charRootBeta_pow (by norm_num) (by norm_num))
      (charRootAlpha_mul_charRootBeta_pow (by norm_num) (by norm_num))
      (charRootAlpha_ne_zero 3 (by norm_num)) (charRootBeta_ne_zero 3 (by norm_num))
  have hrec2 : IsRankRecurrence 3 18 (fun m ↦ (mkRankRecurrenceInt 3 18 (-3)
      (fun j ↦ if j = -3 ∨ j = 2 then 6 else if j = -2 ∨ j = 1 then 1 else 0) m : ℝ)) :=
    mkRankRecurrenceInt_isRankRecurrence (by norm_num) 18 (-3) _
  refine isRankRecurrence_eq_of_eq_on_window (by norm_num) hrec1 hrec2 (-3) (fun j hj ↦ ?_) n
  rw [mkRankRecurrenceInt_seed (by norm_num) 18 (-3) _ hj]
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.cast_zero, add_zero, hbnd.2.2.2.2.2]; norm_num
  · rw [show (-3 : ℤ) + (1 : ℕ) = -2 by norm_num, hbnd.2.2.2.1]; norm_num
  · rw [show (-3 : ℤ) + (2 : ℕ) = -1 by norm_num, hbnd.2.1]; norm_num
  · rw [show (-3 : ℤ) + (3 : ℕ) = 0 by norm_num, hbnd.1]; norm_num
  · rw [show (-3 : ℤ) + (4 : ℕ) = 1 by norm_num, hbnd.2.2.1]; norm_num
  · rw [show (-3 : ℤ) + (5 : ℕ) = 2 by norm_num, hbnd.2.2.2.2.1]; norm_num

/-- Infinite integer solution family `(t_n, \xi_n)` for `k = 10` (`r = 3`, `\kappa = 18`,
`t_1 = 1, t_2 = 6`, `T_{20} = T_{-21} = 210`, `T_4 = T_{-5} = 10`, `main.tex:327-330`): any
integer sequences `t, \xi` satisfying the rank-`3` recurrence with `\kappa = 18` and seeds
`(-3, -2, -1, 0, 1, 2)` given by `(6, 1, 0, 0, 1, 6)` and `(-21, -5, 0, 0, 4, -21)` satisfy
`T_{\xi_n} = 10 T_{t_n}` for all `n : ℤ`. -/
theorem k10_isTriangularMultiple_all {t ξ : ℤ → ℤ}
    (ht : IsRankRecurrence 3 18 (fun n ↦ (t n : ℝ)))
    (hξ : IsRankRecurrence 3 18 (fun n ↦ (ξ n : ℝ)))
    (ht_seed : t (-3) = 6 ∧ t (-2) = 1 ∧ t (-1) = 0 ∧ t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 6)
    (hξ_seed : ξ (-3) = -21 ∧ ξ (-2) = -5 ∧ ξ (-1) = 0 ∧ ξ 0 = 0 ∧ ξ 1 = 4 ∧ ξ 2 = -21) :
    ∀ n : ℤ, IsTriangularMultiple 10 (t n) (ξ n) := by
  have htT : IsTriangularRecurrence 3 18 72 1 (fun n ↦ triangularReal (t n)) := by
    apply triangularReal_isTriangularRecurrence (by norm_num) ht
    intro m hm
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · simp [ht_seed.2.2.2.1, ht_seed.1]; norm_num
    · simp [ht_seed.2.2.2.2.1, ht_seed.2.1]; norm_num
    · simp [ht_seed.2.2.2.2.2, ht_seed.2.2.1]; norm_num
  have hξT1 : IsTriangularRecurrence 3 18 (-819) 1 (fun n ↦ triangularReal (ξ n)) := by
    apply triangularReal_isTriangularRecurrence (by norm_num) hξ
    intro m hm
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · simp [hξ_seed.2.2.2.1, hξ_seed.1]; norm_num
    · simp [hξ_seed.2.2.2.2.1, hξ_seed.2.1]; norm_num
    · simp [hξ_seed.2.2.2.2.2, hξ_seed.2.2.1]; norm_num
  have hξT : IsTriangularRecurrence 3 18 72 10 (fun n ↦ triangularReal (ξ n)) := by
    intro n
    have hn := hξT1 n
    have hc : 1 * (triangularReal 18 - -819) = 10 * (triangularReal 18 - 72) := by
      simp only [triangularReal_apply]
      norm_num
    linarith [hn, hc]
  apply isTriangularMultiple_of_triangularRecurrence (by norm_num) htT hξT (-3)
  intro j hj
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.cast_zero, add_zero, ht_seed.1, hξ_seed.1, isTriangularMultiple_iff]; decide
  · rw [show (-3 : ℤ) + (1 : ℕ) = -2 by norm_num, ht_seed.2.1, hξ_seed.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-3 : ℤ) + (2 : ℕ) = -1 by norm_num, ht_seed.2.2.1, hξ_seed.2.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-3 : ℤ) + (3 : ℕ) = 0 by norm_num, ht_seed.2.2.2.1, hξ_seed.2.2.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-3 : ℤ) + (4 : ℕ) = 1 by norm_num, ht_seed.2.2.2.2.1, hξ_seed.2.2.2.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-3 : ℤ) + (5 : ℕ) = 2 by norm_num, ht_seed.2.2.2.2.2, hξ_seed.2.2.2.2.2,
      isTriangularMultiple_iff]; decide

/-! ### Section 2.5: Closed-form equations for `r = 4` (`\rho = 2`) -/

/-- Constant `A` for rank `r = 4` (`main.tex:354`). -/
noncomputable def rankFourConstA (α β t₁ t₂ t₃ : ℝ) : ℝ :=
  (α * (α ^ 3 - β ^ 4) + (2 * t₁ + 1) * α ^ 2 * (α - β ^ 4) +
    (2 * t₂ + 1) * α ^ 2 * (1 - α * β ^ 4) + (2 * t₃ + 1) * (α - 1)) / (8 * (α ^ 4 - β ^ 4))

/-- Constant `A'` for rank `r = 4` (`main.tex:355`). -/
noncomputable def rankFourConstA' (α β t₁ t₂ t₃ : ℝ) : ℝ :=
  (α * (α ^ 3 + β ^ 4) - (2 * t₁ + 1) * α ^ 2 * (α + β ^ 4) +
    (2 * t₂ + 1) * α ^ 2 * (1 + α * β ^ 4) - (2 * t₃ + 1) * (α + 1)) / (8 * (α ^ 4 - β ^ 4))

/-- Constant `A''` for rank `r = 4` (`main.tex:356`). -/
noncomputable def rankFourConstA'' (α β t₁ t₂ t₃ : ℝ) : ℝ :=
  (α ^ 4 + (2 * t₁ + 1) * α ^ 2 * β ^ 4 - (2 * t₂ + 1) * α ^ 2 - (2 * t₃ + 1)) /
    (4 * (α ^ 4 - β ^ 4))

/-- Constant `A'''` for rank `r = 4` (`main.tex:357`). -/
noncomputable def rankFourConstA''' (α β t₁ t₂ t₃ : ℝ) : ℝ :=
  α * (β ^ 4 + (2 * t₁ + 1) * α ^ 2 - (2 * t₂ + 1) * α ^ 2 * β ^ 4 - (2 * t₃ + 1)) /
    (4 * (α ^ 4 - β ^ 4))

/-- Constant `B` for rank `r = 4` (`main.tex:358`). -/
noncomputable def rankFourConstB (α β t₁ t₂ t₃ : ℝ) : ℝ :=
  (β * (α ^ 4 - β ^ 3) + (2 * t₁ + 1) * β ^ 2 * (α ^ 4 - β) +
    (2 * t₂ + 1) * β ^ 2 * (α ^ 4 * β - 1) - (2 * t₃ + 1) * (β - 1)) / (8 * (α ^ 4 - β ^ 4))

/-- Constant `B'` for rank `r = 4` (`main.tex:359`). -/
noncomputable def rankFourConstB' (α β t₁ t₂ t₃ : ℝ) : ℝ :=
  (-β * (α ^ 4 + β ^ 3) + (2 * t₁ + 1) * β ^ 2 * (α ^ 4 + β) -
    (2 * t₂ + 1) * β ^ 2 * (α ^ 4 * β + 1) + (2 * t₃ + 1) * (β + 1)) / (8 * (α ^ 4 - β ^ 4))

/-- Constant `B''` for rank `r = 4` (`main.tex:360`). -/
noncomputable def rankFourConstB'' (α β t₁ t₂ t₃ : ℝ) : ℝ :=
  (-β ^ 4 - (2 * t₁ + 1) * α ^ 4 * β ^ 2 + (2 * t₂ + 1) * β ^ 2 + (2 * t₃ + 1)) /
    (4 * (α ^ 4 - β ^ 4))

/-- Constant `B'''` for rank `r = 4` (`main.tex:361`). -/
noncomputable def rankFourConstB''' (α β t₁ t₂ t₃ : ℝ) : ℝ :=
  β * (-α ^ 4 - (2 * t₁ + 1) * β ^ 2 + (2 * t₂ + 1) * α ^ 4 * β ^ 2 + (2 * t₃ + 1)) /
    (4 * (α ^ 4 - β ^ 4))

/-- Complete closed-form sequence `t_n` for rank `r = 4` (`main.tex:337-338`). -/
@[expose] noncomputable def rankFourClosedForm (α β t₁ t₂ t₃ : ℝ) (n : ℤ) : ℝ :=
  (rankFourConstA α β t₁ t₂ t₃ + (-1 : ℝ) ^ n * rankFourConstA' α β t₁ t₂ t₃ +
    rankFourConstA'' α β t₁ t₂ t₃ * Real.cos ((n : ℝ) * Real.pi / 2) +
    rankFourConstA''' α β t₁ t₂ t₃ * Real.sin ((n : ℝ) * Real.pi / 2)) * α ^ n +
  (rankFourConstB α β t₁ t₂ t₃ + (-1 : ℝ) ^ n * rankFourConstB' α β t₁ t₂ t₃ +
    rankFourConstB'' α β t₁ t₂ t₃ * Real.cos ((n : ℝ) * Real.pi / 2) +
    rankFourConstB''' α β t₁ t₂ t₃ * Real.sin ((n : ℝ) * Real.pi / 2)) * β ^ n - 1 / 2

/-- Evaluation lemma for `rankFourClosedForm`. -/
@[simp]
theorem rankFourClosedForm_apply (α β t₁ t₂ t₃ : ℝ) (n : ℤ) :
    rankFourClosedForm α β t₁ t₂ t₃ n =
      (rankFourConstA α β t₁ t₂ t₃ + (-1 : ℝ) ^ n * rankFourConstA' α β t₁ t₂ t₃ +
        rankFourConstA'' α β t₁ t₂ t₃ * Real.cos ((n : ℝ) * Real.pi / 2) +
        rankFourConstA''' α β t₁ t₂ t₃ * Real.sin ((n : ℝ) * Real.pi / 2)) * α ^ n +
      (rankFourConstB α β t₁ t₂ t₃ + (-1 : ℝ) ^ n * rankFourConstB' α β t₁ t₂ t₃ +
        rankFourConstB'' α β t₁ t₂ t₃ * Real.cos ((n : ℝ) * Real.pi / 2) +
        rankFourConstB''' α β t₁ t₂ t₃ * Real.sin ((n : ℝ) * Real.pi / 2)) * β ^ n - 1 / 2 :=
  rfl

/-- Residue-class simplifications of `rankFourClosedForm` for `n \equiv 0, 1, 2, 3 \pmod 4`
(`main.tex:342-348`). -/
theorem rankFourClosedForm_mod_four (α β t₁ t₂ t₃ : ℝ) (q : ℤ) :
    rankFourClosedForm α β t₁ t₂ t₃ (4 * q) =
      (rankFourConstA α β t₁ t₂ t₃ + rankFourConstA' α β t₁ t₂ t₃ +
        rankFourConstA'' α β t₁ t₂ t₃) * α ^ (4 * q) +
      (rankFourConstB α β t₁ t₂ t₃ + rankFourConstB' α β t₁ t₂ t₃ +
        rankFourConstB'' α β t₁ t₂ t₃) * β ^ (4 * q) - 1 / 2 ∧
    rankFourClosedForm α β t₁ t₂ t₃ (4 * q + 1) =
      (rankFourConstA α β t₁ t₂ t₃ - rankFourConstA' α β t₁ t₂ t₃ +
        rankFourConstA''' α β t₁ t₂ t₃) * α ^ (4 * q + 1) +
      (rankFourConstB α β t₁ t₂ t₃ - rankFourConstB' α β t₁ t₂ t₃ +
        rankFourConstB''' α β t₁ t₂ t₃) * β ^ (4 * q + 1) - 1 / 2 ∧
    rankFourClosedForm α β t₁ t₂ t₃ (4 * q + 2) =
      (rankFourConstA α β t₁ t₂ t₃ + rankFourConstA' α β t₁ t₂ t₃ -
        rankFourConstA'' α β t₁ t₂ t₃) * α ^ (4 * q + 2) +
      (rankFourConstB α β t₁ t₂ t₃ + rankFourConstB' α β t₁ t₂ t₃ -
        rankFourConstB'' α β t₁ t₂ t₃) * β ^ (4 * q + 2) - 1 / 2 ∧
    rankFourClosedForm α β t₁ t₂ t₃ (4 * q + 3) =
      (rankFourConstA α β t₁ t₂ t₃ - rankFourConstA' α β t₁ t₂ t₃ -
        rankFourConstA''' α β t₁ t₂ t₃) * α ^ (4 * q + 3) +
      (rankFourConstB α β t₁ t₂ t₃ - rankFourConstB' α β t₁ t₂ t₃ -
        rankFourConstB''' α β t₁ t₂ t₃) * β ^ (4 * q + 3) - 1 / 2 := by
  have heven4 : Even (4 * q) := ⟨2 * q, by ring⟩
  have hodd1 : Odd (4 * q + 1) := ⟨2 * q, by ring⟩
  have heven2 : Even (4 * q + 2) := ⟨2 * q + 1, by ring⟩
  have hodd3 : Odd (4 * q + 3) := ⟨2 * q + 1, by ring⟩
  have harg0 : ((4 * q : ℤ) : ℝ) * Real.pi / 2 = 0 + q * (2 * Real.pi) := by push_cast; ring
  have harg1 : ((4 * q + 1 : ℤ) : ℝ) * Real.pi / 2 = Real.pi / 2 + q * (2 * Real.pi) := by
    push_cast; ring
  have harg2 : ((4 * q + 2 : ℤ) : ℝ) * Real.pi / 2 = Real.pi + q * (2 * Real.pi) := by
    push_cast; ring
  have harg3 : ((4 * q + 3 : ℤ) : ℝ) * Real.pi / 2 = 3 * Real.pi / 2 + q * (2 * Real.pi) := by
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rankFourClosedForm_apply, heven4.neg_one_zpow, harg0,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_zero, Real.sin_zero]
    ring
  · simp only [rankFourClosedForm_apply, hodd1.neg_one_zpow, harg1,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    ring
  · simp only [rankFourClosedForm_apply, heven2.neg_one_zpow, harg2,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_pi, Real.sin_pi]
    ring
  · have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    simp only [rankFourClosedForm_apply, hodd3.neg_one_zpow, harg3,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hc3, hs3]
    ring

/-- The `r = 4` closed-form sequence satisfies `IsRankRecurrence 4 \kappa` on `ℤ`
(`main.tex:337-338`). -/
theorem rankFourClosedForm_isRankRecurrence {κ α β t₁ t₂ t₃ : ℝ}
    (hsum : α ^ 4 + β ^ 4 = 2 * (κ + 1)) (hprod : (α * β) ^ 4 = 1)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsRankRecurrence 4 κ (rankFourClosedForm α β t₁ t₂ t₃) := by
  have heq : rankFourClosedForm α β t₁ t₂ t₃ =
      generalEvenComplete 2 α β (rankFourConstA α β t₁ t₂ t₃) (rankFourConstA' α β t₁ t₂ t₃)
        (rankFourConstB α β t₁ t₂ t₃) (rankFourConstB' α β t₁ t₂ t₃)
        (fun _ ↦ rankFourConstA'' α β t₁ t₂ t₃) (fun _ ↦ rankFourConstA''' α β t₁ t₂ t₃)
        (fun j ↦ if j = 1 then rankFourConstB'' α β t₁ t₂ t₃ else 0)
        (fun j ↦ if j = 1 then rankFourConstB''' α β t₁ t₂ t₃ else 0) := by
    ext n
    have hIcc1 : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
    simp only [rankFourClosedForm_apply, generalEvenComplete_def, generalEvenHomog_def,
      hIcc1, Finset.sum_singleton, ↓reduceIte, Nat.cast_ofNat]
    ring
  rw [heq]
  exact generalEvenComplete_isRankRecurrence (by norm_num) hα hβ hsum hprod _ _ _ _ _ _ _ _

/-- The `r = 4` closed-form constants (`main.tex:354-361`) satisfy all eight boundary conditions
`t_0 = t_{-1} = 0`, `t_1 = t_{-2} = t_1`, `t_2 = t_{-3} = t_2`, `t_3 = t_{-4} = t_3`. -/
theorem rankFourClosedForm_boundary {α β t₁ t₂ t₃ : ℝ}
    (hαβ : α * β = 1) (hne : α ^ 4 ≠ β ^ 4) :
    rankFourClosedForm α β t₁ t₂ t₃ 0 = 0 ∧
    rankFourClosedForm α β t₁ t₂ t₃ (-1) = 0 ∧
    rankFourClosedForm α β t₁ t₂ t₃ 1 = t₁ ∧
    rankFourClosedForm α β t₁ t₂ t₃ (-2) = t₁ ∧
    rankFourClosedForm α β t₁ t₂ t₃ 2 = t₂ ∧
    rankFourClosedForm α β t₁ t₂ t₃ (-3) = t₂ ∧
    rankFourClosedForm α β t₁ t₂ t₃ 3 = t₃ ∧
    rankFourClosedForm α β t₁ t₂ t₃ (-4) = t₃ := by
  have hα0 : α ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
  have hβeq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
  have hne8 : α ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hne
    rw [hβeq, inv_pow]
    have hα4 : α ^ 4 ≠ 0 := pow_ne_zero 4 hα0
    field_simp [hα4]
    linarith [show (α ^ 4) ^ 2 = α ^ 8 by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (rankFourClosedForm_mod_four α β t₁ t₂ t₃ 0).1
    simp only [mul_zero, zpow_zero, mul_one] at h
    rw [h]
    dsimp [rankFourConstA, rankFourConstA', rankFourConstA'',
      rankFourConstB, rankFourConstB', rankFourConstB'']
    rw [hβeq]
    field_simp [hα0, hne8]
    ring
  · have h := (rankFourClosedForm_mod_four α β t₁ t₂ t₃ (-1)).2.2.2
    have hidx : 4 * (-1 : ℤ) + 3 = -1 := by norm_num
    rw [hidx, zpow_neg_one] at h
    rw [h]
    dsimp [rankFourConstA, rankFourConstA', rankFourConstA''',
      rankFourConstB, rankFourConstB', rankFourConstB''']
    rw [hβeq]
    field_simp [hα0, hne8]
    ring
  · have h := (rankFourClosedForm_mod_four α β t₁ t₂ t₃ 0).2.1
    simp only [mul_zero, zero_add, zpow_one] at h
    rw [h]
    dsimp [rankFourConstA, rankFourConstA', rankFourConstA''',
      rankFourConstB, rankFourConstB', rankFourConstB''']
    rw [hβeq]
    field_simp [hα0, hne8]
    ring
  · have h := (rankFourClosedForm_mod_four α β t₁ t₂ t₃ (-1)).2.2.1
    have hidx : 4 * (-1 : ℤ) + 2 = -2 := by norm_num
    rw [hidx] at h
    rw [h, show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    dsimp [rankFourConstA, rankFourConstA', rankFourConstA'',
      rankFourConstB, rankFourConstB', rankFourConstB'']
    rw [hβeq]
    field_simp [hα0, hne8]
    ring
  · have h := (rankFourClosedForm_mod_four α β t₁ t₂ t₃ 0).2.2.1
    simp only [mul_zero, zero_add] at h
    rw [h, show (2 : ℤ) = (2 : ℕ) by norm_num, zpow_natCast]
    dsimp [rankFourConstA, rankFourConstA', rankFourConstA'',
      rankFourConstB, rankFourConstB', rankFourConstB'']
    rw [hβeq]
    field_simp [hα0, hne8]
    ring
  · have h := (rankFourClosedForm_mod_four α β t₁ t₂ t₃ (-1)).2.1
    have hidx : 4 * (-1 : ℤ) + 1 = -3 := by norm_num
    rw [hidx] at h
    rw [h, show (-3 : ℤ) = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    dsimp [rankFourConstA, rankFourConstA', rankFourConstA''',
      rankFourConstB, rankFourConstB', rankFourConstB''']
    rw [hβeq]
    field_simp [hα0, hne8]
    ring
  · have h := (rankFourClosedForm_mod_four α β t₁ t₂ t₃ 0).2.2.2
    simp only [mul_zero, zero_add] at h
    rw [h, show (3 : ℤ) = (3 : ℕ) by norm_num, zpow_natCast]
    dsimp [rankFourConstA, rankFourConstA', rankFourConstA''',
      rankFourConstB, rankFourConstB', rankFourConstB''']
    rw [hβeq]
    field_simp [hα0, hne8]
    ring
  · have h := (rankFourClosedForm_mod_four α β t₁ t₂ t₃ (-1)).1
    have hidx : 4 * (-1 : ℤ) = -4 := by norm_num
    rw [hidx] at h
    rw [h, show (-4 : ℤ) = -(4 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    dsimp [rankFourConstA, rankFourConstA', rankFourConstA'',
      rankFourConstB, rankFourConstB', rankFourConstB'']
    rw [hβeq]
    field_simp [hα0, hne8]
    ring

/-- Radical identity `(18 + 5 \sqrt{13}) ^ 2 = 649 + 180 \sqrt{13}` for `k = 13` (`main.tex:364`).
-/
theorem k13_alpha_pow_identity :
    (18 + 5 * Real.sqrt 13) ^ 2 = 649 + 180 * Real.sqrt 13 := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Radical identity `(5 \sqrt{13} - 18) ^ 2 = 649 - 180 \sqrt{13}` for `k = 13` (`main.tex:365`).
-/
theorem k13_beta_pow_identity :
    (5 * Real.sqrt 13 - 18) ^ 2 = 649 - 180 * Real.sqrt 13 := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Closed-form simplification `\alpha = (649 + 180 \sqrt{13})^{1/4} = \sqrt{18 + 5 \sqrt{13}}`
for `k = 13` (`main.tex:364`). -/
theorem k13_charRootAlpha_eq :
    charRootAlpha 4 648 = Real.sqrt (18 + 5 * Real.sqrt 13) := by
  have hrad : (648 + 1) + Real.sqrt (648 * (648 + 2)) = (18 + 5 * Real.sqrt 13) ^ 2 := by
    rw [show (648 : ℝ) * (648 + 2) = 180 ^ 2 * 13 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), k13_alpha_pow_identity]
    ring
  rw [charRootAlpha_def, Nat.cast_ofNat, hrad, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num
  exact (Real.sqrt_eq_rpow _).symm

/-- Closed-form simplification `\beta = (649 - 180 \sqrt{13})^{1/4} = \sqrt{5 \sqrt{13} - 18}`
for `k = 13` (`main.tex:365`; note `18 - 5 \sqrt{13} < 0` so
`(18 - 5 \sqrt{13})^2 = (5 \sqrt{13} - 18)^2`). -/
theorem k13_charRootBeta_eq :
    charRootBeta 4 648 = Real.sqrt (5 * Real.sqrt 13 - 18) := by
  have h18 : (18 : ℝ) < 5 * Real.sqrt 13 := by
    have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 13]
  have hrad : (648 + 1) - Real.sqrt (648 * (648 + 2)) = (5 * Real.sqrt 13 - 18) ^ 2 := by
    rw [show (648 : ℝ) * (648 + 2) = 180 ^ 2 * 13 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith [k13_beta_pow_identity]
  rw [charRootBeta_def, Nat.cast_ofNat, hrad, ← Real.rpow_natCast,
    ← Real.rpow_mul (by linarith)]
  norm_num
  exact (Real.sqrt_eq_rpow _).symm

/-- Agreement on `ℤ` between the `r = 4` closed-form formula (`t_1 = 3, t_2 = 21, t_3 = 234`)
and the integer-valued rank-`4` recurrence for `k = 13` (`\kappa = 648`, `main.tex:363-366`). -/
theorem k13_rankFourClosedForm_eq_int (n : ℤ) :
    rankFourClosedForm (charRootAlpha 4 648) (charRootBeta 4 648) 3 21 234 n =
      (mkRankRecurrenceInt 4 648 (-4)
        (fun j ↦ if j = -4 ∨ j = 3 then 234 else if j = -3 ∨ j = 2 then 21
          else if j = -2 ∨ j = 1 then 3 else 0) n : ℝ) := by
  have hα1 : 1 < charRootAlpha 4 648 := one_lt_charRootAlpha (by norm_num) (by norm_num)
  have hβ1 : charRootBeta 4 648 < 1 := charRootBeta_lt_one (by norm_num) (by norm_num)
  have hne : charRootAlpha 4 648 ^ 4 ≠ charRootBeta 4 648 ^ 4 := by
    have hα4 : 1 < charRootAlpha 4 648 ^ 4 := one_lt_pow₀ hα1 (by norm_num)
    have hβ4 : charRootBeta 4 648 ^ 4 < 1 :=
      pow_lt_one₀ (charRootBeta_pos 4 (by norm_num)).le hβ1 (by norm_num)
    exact ne_of_gt (lt_trans hβ4 hα4)
  have hbnd := rankFourClosedForm_boundary (t₁ := 3) (t₂ := 21) (t₃ := 234)
    (charRootAlpha_mul_charRootBeta (by norm_num) (by norm_num)) hne
  have hrec1 : IsRankRecurrence 4 648
      (rankFourClosedForm (charRootAlpha 4 648) (charRootBeta 4 648) 3 21 234) :=
    rankFourClosedForm_isRankRecurrence
      (charRootAlpha_pow_add_charRootBeta_pow (by norm_num) (by norm_num))
      (charRootAlpha_mul_charRootBeta_pow (by norm_num) (by norm_num))
      (charRootAlpha_ne_zero 4 (by norm_num)) (charRootBeta_ne_zero 4 (by norm_num))
  have hrec2 : IsRankRecurrence 4 648 (fun m ↦ (mkRankRecurrenceInt 4 648 (-4)
      (fun j ↦ if j = -4 ∨ j = 3 then 234 else if j = -3 ∨ j = 2 then 21
        else if j = -2 ∨ j = 1 then 3 else 0) m : ℝ)) :=
    mkRankRecurrenceInt_isRankRecurrence (by norm_num) 648 (-4) _
  refine isRankRecurrence_eq_of_eq_on_window (by norm_num) hrec1 hrec2 (-4) (fun j hj ↦ ?_) n
  rw [mkRankRecurrenceInt_seed (by norm_num) 648 (-4) _ hj]
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.cast_zero, add_zero, hbnd.2.2.2.2.2.2.2]; norm_num
  · rw [show (-4 : ℤ) + (1 : ℕ) = -3 by norm_num, hbnd.2.2.2.2.2.1]; norm_num
  · rw [show (-4 : ℤ) + (2 : ℕ) = -2 by norm_num, hbnd.2.2.2.1]; norm_num
  · rw [show (-4 : ℤ) + (3 : ℕ) = -1 by norm_num, hbnd.2.1]; norm_num
  · rw [show (-4 : ℤ) + (4 : ℕ) = 0 by norm_num, hbnd.1]; norm_num
  · rw [show (-4 : ℤ) + (5 : ℕ) = 1 by norm_num, hbnd.2.2.1]; norm_num
  · rw [show (-4 : ℤ) + (6 : ℕ) = 2 by norm_num, hbnd.2.2.2.2.1]; norm_num
  · rw [show (-4 : ℤ) + (7 : ℕ) = 3 by norm_num, hbnd.2.2.2.2.2.2.1]; norm_num

/-- Infinite integer solution family `(t_n, \xi_n)` for `k = 13` (`r = 4`, `\kappa = 648`,
`t_1 = 3, t_2 = 21, t_3 = 234`, `T_{845} = T_{-846} = 357435`, `T_{77} = T_{-78} = 3003`,
`T_{12} = 78`, `main.tex:363-366`): any integer sequences `t, \xi` satisfying the rank-`4`
recurrence with `\kappa = 648` and seeds `(-4, -3, -2, -1, 0, 1, 2, 3)` given by
`(234, 21, 3, 0, 0, 3, 21, 234)` and `(-846, -78, 12, 0, 0, 12, -78, -846)` satisfy
`T_{\xi_n} = 13 T_{t_n}` for all `n : ℤ`. -/
theorem k13_isTriangularMultiple_all {t ξ : ℤ → ℤ}
    (ht : IsRankRecurrence 4 648 (fun n ↦ (t n : ℝ)))
    (hξ : IsRankRecurrence 4 648 (fun n ↦ (ξ n : ℝ)))
    (ht_seed : t (-4) = 234 ∧ t (-3) = 21 ∧ t (-2) = 3 ∧ t (-1) = 0 ∧
      t 0 = 0 ∧ t 1 = 3 ∧ t 2 = 21 ∧ t 3 = 234)
    (hξ_seed : ξ (-4) = -846 ∧ ξ (-3) = -78 ∧ ξ (-2) = 12 ∧ ξ (-1) = 0 ∧
      ξ 0 = 0 ∧ ξ 1 = 12 ∧ ξ 2 = -78 ∧ ξ 3 = -846) :
    ∀ n : ℤ, IsTriangularMultiple 13 (t n) (ξ n) := by
  have htT : IsTriangularRecurrence 4 648 96876 1 (fun n ↦ triangularReal (t n)) := by
    apply triangularReal_isTriangularRecurrence (by norm_num) ht
    intro m hm
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · simp [ht_seed.2.2.2.2.1, ht_seed.1]; norm_num
    · simp [ht_seed.2.2.2.2.2.1, ht_seed.2.1]; norm_num
    · simp [ht_seed.2.2.2.2.2.2.1, ht_seed.2.2.1]; norm_num
    · simp [ht_seed.2.2.2.2.2.2.2, ht_seed.2.2.2.1]; norm_num
  have hξT1 : IsTriangularRecurrence 4 648 (-1263924) 1 (fun n ↦ triangularReal (ξ n)) := by
    apply triangularReal_isTriangularRecurrence (by norm_num) hξ
    intro m hm
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · simp [hξ_seed.2.2.2.2.1, hξ_seed.1]; norm_num
    · simp [hξ_seed.2.2.2.2.2.1, hξ_seed.2.1]; norm_num
    · simp [hξ_seed.2.2.2.2.2.2.1, hξ_seed.2.2.1]; norm_num
    · simp [hξ_seed.2.2.2.2.2.2.2, hξ_seed.2.2.2.1]; norm_num
  have hξT : IsTriangularRecurrence 4 648 96876 13 (fun n ↦ triangularReal (ξ n)) := by
    intro n
    have hn := hξT1 n
    have hc : 1 * (triangularReal 648 - -1263924) = 13 * (triangularReal 648 - 96876) := by
      simp only [triangularReal_apply]
      norm_num
    linarith [hn, hc]
  apply isTriangularMultiple_of_triangularRecurrence (by norm_num) htT hξT (-4)
  intro j hj
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.cast_zero, add_zero, ht_seed.1, hξ_seed.1, isTriangularMultiple_iff]; decide
  · rw [show (-4 : ℤ) + (1 : ℕ) = -3 by norm_num, ht_seed.2.1, hξ_seed.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-4 : ℤ) + (2 : ℕ) = -2 by norm_num, ht_seed.2.2.1, hξ_seed.2.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-4 : ℤ) + (3 : ℕ) = -1 by norm_num, ht_seed.2.2.2.1, hξ_seed.2.2.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-4 : ℤ) + (4 : ℕ) = 0 by norm_num, ht_seed.2.2.2.2.1, hξ_seed.2.2.2.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-4 : ℤ) + (5 : ℕ) = 1 by norm_num, ht_seed.2.2.2.2.2.1, hξ_seed.2.2.2.2.2.1,
      isTriangularMultiple_iff]; decide
  · rw [show (-4 : ℤ) + (6 : ℕ) = 2 by norm_num, ht_seed.2.2.2.2.2.2.1,
      hξ_seed.2.2.2.2.2.2.1, isTriangularMultiple_iff]; decide
  · rw [show (-4 : ℤ) + (7 : ℕ) = 3 by norm_num, ht_seed.2.2.2.2.2.2.2,
      hξ_seed.2.2.2.2.2.2.2, isTriangularMultiple_iff]; decide

end Papers.arxiv_2102_12392
