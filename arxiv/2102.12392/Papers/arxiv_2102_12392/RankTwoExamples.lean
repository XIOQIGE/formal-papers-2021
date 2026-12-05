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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Equations for Rank-`2` Triangular Multiples (`arXiv:2102.12392v1`, Section 2.3)

Closed-form index and triangular-number sequences for rank `r = 2` (`\rho = 1`) and the
specific multipliers `k = 5` and `k = 8` from Section 2.3 of Vladimir Pletser, *"Closed Form
Equations for Triangular Numbers Multiple of Other Triangular Numbers"* (`arXiv:2102.12392v1`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_12392.rankTwoConstA`, `rankTwoConstA'`, `rankTwoConstB`,
  `rankTwoConstB'` — the four constants `A, A', B, B'` solving the rank-`2` boundary conditions
  `t_0 = t_{-1} = 0` and `t_1 = t_{-2}` (`main.tex:226-229`).
- `Papers.arxiv_2102_12392.rankTwoClosedForm`,
  `Papers.arxiv_2102_12392.generalEvenComplete_one_eq_rankTwoClosedForm` — general rank-`2`
  closed form `(A + (-1)^n A') \alpha^n + (B + (-1)^n B') \beta^n - 1/2` (`main.tex:214`),
  specialization of `generalEvenComplete` at `\rho = 1`, boundary evaluations
  (`main.tex:219-222`), and recurrence proof (`IsRankRecurrence 2 \kappa`).
- `Papers.arxiv_2102_12392.k5_t`, `Papers.arxiv_2102_12392.k5_xi` — closed forms for `k = 5`
  (`main.tex:241-251`), parity specializations, and `T_{\xi_n} = 5 T_{t_n}`.
- `Papers.arxiv_2102_12392.k8_t`, `Papers.arxiv_2102_12392.k8_xi`,
  `Papers.arxiv_2102_12392.k8_Tt`, `Papers.arxiv_2102_12392.k8_Txi` — closed forms for
  `k = 8` (`main.tex:261-303`), parity specializations, triangular identities, and recurrences.
- `Papers.arxiv_2102_12392.k8_Txi_odd_paper`,
  `Papers.arxiv_2102_12392.k8_Txi_odd_paper_counterexample` — counterexample at `n = 1` to the
  un-squared `(5 \pm 4\sqrt{2})` printed in `main.tex:302`, alongside the `(5 \pm 4\sqrt{2})^2`
  repair.

## Source correspondence

- `main.tex` (`arXiv:2102.12392v1`), Section 2.3
  (`main.tex:206-304`):
  - General `r = 2` (`\rho = 1`) closed form and constants (`main.tex:206-230`).
  - Closed forms for `k = 5` (OEIS A077259, `main.tex:233-252`).
  - Closed forms for `k = 8` (OEIS A336623–A336626, `main.tex:254-304`).

## Formalization Notes

- `main.tex:302` prints `(5 + 4\sqrt{2})` and `(5 - 4\sqrt{2})` without squaring in the odd-`n`
  formula for `T_{\xi_n}` when `k = 8`. Expanding
  `11(1 \pm \sqrt{2})^2 + 6(4 \pm 3\sqrt{2}) = 57 \pm 40\sqrt{2} = (5 \pm 4\sqrt{2})^2` yields the
  repaired coefficient `(5 \pm 4\sqrt{2})^2`.
-/

public section

namespace Papers.arxiv_2102_12392

/-! ### Private algebraic helpers -/

private theorem sq_sqrt_five : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private theorem cube_sqrt_five : (√5) ^ 3 = 5 * √5 := by linear_combination √5 * sq_sqrt_five
private theorem pow_four_sqrt_five : (√5) ^ 4 = 25 := by
  linear_combination ((√5) ^ 2 + 5) * sq_sqrt_five

private theorem sq_sqrt_two : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem cube_sqrt_two : (√2) ^ 3 = 2 * √2 := by linear_combination √2 * sq_sqrt_two
private theorem pow_four_sqrt_two : (√2) ^ 4 = 4 := by
  linear_combination ((√2) ^ 2 + 2) * sq_sqrt_two
private theorem pow_five_sqrt_two : (√2) ^ 5 = 4 * √2 := by
  linear_combination ((√2) ^ 3 + 2 * √2) * sq_sqrt_two
private theorem pow_six_sqrt_two : (√2) ^ 6 = 8 := by
  linear_combination ((√2) ^ 4 + 2 * (√2) ^ 2 + 4) * sq_sqrt_two
private theorem pow_seven_sqrt_two : (√2) ^ 7 = 8 * √2 := by
  linear_combination ((√2) ^ 5 + 2 * (√2) ^ 3 + 4 * √2) * sq_sqrt_two
private theorem pow_eight_sqrt_two : (√2) ^ 8 = 16 := by
  linear_combination ((√2) ^ 6 + 2 * (√2) ^ 4 + 4 * (√2) ^ 2 + 8) * sq_sqrt_two

private theorem neg_one_zpow_sq (n : ℤ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, Even.neg_one_zpow (even_two_mul n)]

private theorem neg_one_zpow_sub_two (n : ℤ) : (-1 : ℝ) ^ (n - 2) = (-1 : ℝ) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num
private theorem neg_one_zpow_sub_four (n : ℤ) : (-1 : ℝ) ^ (n - 4) = (-1 : ℝ) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num
private theorem zpow_sub_two_eq {x : ℝ} (hx : x ≠ 0) (n : ℤ) :
    x ^ (n - 2) = x ^ (n - 4) * x ^ 2 := by
  have h : n - 2 = (n - 4) + 2 := by ring
  conv_lhs => rw [h]; rw [zpow_add₀ hx, zpow_ofNat]
private theorem zpow_eq_sub_four_mul {x : ℝ} (hx : x ≠ 0) (n : ℤ) :
    x ^ n = x ^ (n - 4) * x ^ 4 := by
  have h : n = (n - 4) + 4 := by ring
  conv_lhs => rw [h]; rw [zpow_add₀ hx, zpow_ofNat]

private theorem two_add_mul_two_sub_sqrt_five : (2 + √5) * (2 - √5) = -1 := by
  linear_combination -sq_sqrt_five
private theorem two_add_mul_two_sub_sqrt_five_zpow (n : ℤ) :
    (2 + √5) ^ n * (2 - √5) ^ n = (-1 : ℝ) ^ n := by
  rw [← mul_zpow, two_add_mul_two_sub_sqrt_five]

private theorem one_add_sqrt_two_ne_zero : 1 + √2 ≠ 0 := by positivity
private theorem one_add_mul_one_sub_sqrt_two : (1 + √2) * (1 - √2) = -1 := by
  linear_combination -sq_sqrt_two
private theorem one_sub_sqrt_two_ne_zero : 1 - √2 ≠ 0 := by
  intro h; have h0 := one_add_mul_one_sub_sqrt_two; rw [h, mul_zero] at h0; norm_num at h0
private theorem one_add_mul_one_sub_sqrt_two_zpow (n : ℤ) :
    (1 + √2) ^ n * (1 - √2) ^ n = (-1 : ℝ) ^ n := by
  rw [← mul_zpow, one_add_mul_one_sub_sqrt_two]
private theorem one_add_sqrt_two_zpow_two_mul (n : ℤ) :
    (1 + √2) ^ (2 * n) = (1 + √2) ^ (2 * n + 1) * (√2 - 1) := by
  rw [zpow_add₀ one_add_sqrt_two_ne_zero, zpow_one, mul_assoc]
  have h : (1 + √2) * (√2 - 1) = 1 := by linear_combination sq_sqrt_two
  rw [h, mul_one]
private theorem one_sub_sqrt_two_zpow_two_mul (n : ℤ) :
    (1 - √2) ^ (2 * n) = (1 - √2) ^ (2 * n + 1) * (-(1 + √2)) := by
  rw [zpow_add₀ one_sub_sqrt_two_ne_zero, zpow_one, mul_assoc]
  have h : (1 - √2) * (-(1 + √2)) = 1 := by linear_combination sq_sqrt_two
  rw [h, mul_one]
private theorem one_add_sqrt_two_zpow_sq_odd_exponent (n : ℤ) :
    ((1 + √2) ^ (2 * n + 1)) ^ 2 = (1 + √2) ^ (2 * (2 * n + 1)) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl
private theorem one_sub_sqrt_two_zpow_sq_odd_exponent (n : ℤ) :
    ((1 - √2) ^ (2 * n + 1)) ^ 2 = (1 - √2) ^ (2 * (2 * n + 1)) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl
private theorem one_add_sqrt_two_zpow_two_mul_two_add_one (n : ℤ) :
    (1 + √2) ^ (2 * (2 * n + 1)) = (1 + √2) ^ (4 * n) * (1 + √2) ^ 2 := by
  have h : 2 * (2 * n + 1) = 4 * n + 2 := by ring
  rw [h, zpow_add₀ one_add_sqrt_two_ne_zero, zpow_ofNat]
private theorem one_sub_sqrt_two_zpow_two_mul_two_add_one (n : ℤ) :
    (1 - √2) ^ (2 * (2 * n + 1)) = (1 - √2) ^ (4 * n) * (1 - √2) ^ 2 := by
  have h : 2 * (2 * n + 1) = 4 * n + 2 := by ring
  rw [h, zpow_add₀ one_sub_sqrt_two_ne_zero, zpow_ofNat]

/-! ### General `r = 2` (`\rho = 1`) closed-form solution (`main.tex:206-230`) -/

/-- Constant `A` in the general `r = 2` closed-form solution (`main.tex:226`). -/
@[expose] noncomputable def rankTwoConstA (α β t₁ : ℝ) : ℝ :=
  (α * (α + 1) * (1 - β ^ 2) + 2 * t₁ * (α - 1)) / (4 * (α ^ 2 - β ^ 2))
@[simp] theorem rankTwoConstA_apply (α β t₁ : ℝ) :
    rankTwoConstA α β t₁ =
      (α * (α + 1) * (1 - β ^ 2) + 2 * t₁ * (α - 1)) / (4 * (α ^ 2 - β ^ 2)) := rfl

/-- Constant `A'` in the general `r = 2` closed-form solution (`main.tex:227`). -/
@[expose] noncomputable def rankTwoConstA' (α β t₁ : ℝ) : ℝ :=
  (α * (α - 1) * (1 - β ^ 2) - 2 * t₁ * (α + 1)) / (4 * (α ^ 2 - β ^ 2))
@[simp] theorem rankTwoConstA'_apply (α β t₁ : ℝ) :
    rankTwoConstA' α β t₁ =
      (α * (α - 1) * (1 - β ^ 2) - 2 * t₁ * (α + 1)) / (4 * (α ^ 2 - β ^ 2)) := rfl

/-- Constant `B` in the general `r = 2` closed-form solution (`main.tex:228`). -/
@[expose] noncomputable def rankTwoConstB (α β t₁ : ℝ) : ℝ :=
  (β * (β + 1) * (α ^ 2 - 1) - 2 * t₁ * (β - 1)) / (4 * (α ^ 2 - β ^ 2))
@[simp] theorem rankTwoConstB_apply (α β t₁ : ℝ) :
    rankTwoConstB α β t₁ =
      (β * (β + 1) * (α ^ 2 - 1) - 2 * t₁ * (β - 1)) / (4 * (α ^ 2 - β ^ 2)) := rfl

/-- Constant `B'` in the general `r = 2` closed-form solution (`main.tex:229`). -/
@[expose] noncomputable def rankTwoConstB' (α β t₁ : ℝ) : ℝ :=
  (β * (β - 1) * (α ^ 2 - 1) + 2 * t₁ * (β + 1)) / (4 * (α ^ 2 - β ^ 2))
@[simp] theorem rankTwoConstB'_apply (α β t₁ : ℝ) :
    rankTwoConstB' α β t₁ =
      (β * (β - 1) * (α ^ 2 - 1) + 2 * t₁ * (β + 1)) / (4 * (α ^ 2 - β ^ 2)) := rfl

/-- Complete closed-form sequence for `r = 2` (`\rho = 1`) (`main.tex:214`). -/
@[expose] noncomputable def rankTwoClosedForm (α β t₁ : ℝ) (n : ℤ) : ℝ :=
  (rankTwoConstA α β t₁ + (-1 : ℝ) ^ n * rankTwoConstA' α β t₁) * α ^ n +
    (rankTwoConstB α β t₁ + (-1 : ℝ) ^ n * rankTwoConstB' α β t₁) * β ^ n - 1 / 2
@[simp] theorem rankTwoClosedForm_apply (α β t₁ : ℝ) (n : ℤ) :
    rankTwoClosedForm α β t₁ n =
      (rankTwoConstA α β t₁ + (-1 : ℝ) ^ n * rankTwoConstA' α β t₁) * α ^ n +
        (rankTwoConstB α β t₁ + (-1 : ℝ) ^ n * rankTwoConstB' α β t₁) * β ^ n - 1 / 2 := rfl

private theorem rankTwo_left_ne_zero {α β : ℝ} (hprod : (α * β) ^ 2 = 1) : α ≠ 0 := by
  intro h0; rw [h0, zero_mul] at hprod; norm_num at hprod
private theorem rankTwo_right_ne_zero {α β : ℝ} (hprod : (α * β) ^ 2 = 1) : β ≠ 0 := by
  intro h0; rw [h0, mul_zero] at hprod; norm_num at hprod
private theorem rankTwo_denom_ne_zero {α β : ℝ} (hne : α ^ 2 ≠ β ^ 2) :
    4 * (α ^ 2 - β ^ 2) ≠ 0 := by
  intro h0; apply hne; linarith

/-- Boundary condition `t_0 = 0` for `rankTwoClosedForm` (`main.tex:216, 219`). -/
theorem rankTwoClosedForm_zero {α β t₁ : ℝ} (hne : α ^ 2 ≠ β ^ 2) :
    rankTwoClosedForm α β t₁ 0 = 0 := by
  have hd := rankTwo_denom_ne_zero hne
  simp only [rankTwoClosedForm_apply, rankTwoConstA_apply, rankTwoConstA'_apply,
    rankTwoConstB_apply, rankTwoConstB'_apply, zpow_zero, one_mul, mul_one]
  field_simp [hd]; ring

/-- Boundary condition `t_{-1} = 0` for `rankTwoClosedForm` (`main.tex:216, 220`). -/
theorem rankTwoClosedForm_neg_one {α β t₁ : ℝ} (hprod : (α * β) ^ 2 = 1) (hne : α ^ 2 ≠ β ^ 2) :
    rankTwoClosedForm α β t₁ (-1) = 0 := by
  have hα := rankTwo_left_ne_zero hprod
  have hβ := rankTwo_right_ne_zero hprod
  have hd := rankTwo_denom_ne_zero hne
  simp only [rankTwoClosedForm_apply, rankTwoConstA_apply, rankTwoConstA'_apply,
    rankTwoConstB_apply, rankTwoConstB'_apply, zpow_neg, zpow_one]
  norm_num
  field_simp [hα, hβ, hd]; ring

/-- Boundary condition `t_1 = t_1` for `rankTwoClosedForm` (`main.tex:216, 221`). -/
theorem rankTwoClosedForm_one {α β t₁ : ℝ} (hne : α ^ 2 ≠ β ^ 2) :
    rankTwoClosedForm α β t₁ 1 = t₁ := by
  have hd := rankTwo_denom_ne_zero hne
  simp only [rankTwoClosedForm_apply, rankTwoConstA_apply, rankTwoConstA'_apply,
    rankTwoConstB_apply, rankTwoConstB'_apply, zpow_one]
  norm_num
  field_simp [hd]; ring

/-- Boundary condition `t_{-2} = t_1` for `rankTwoClosedForm` (`main.tex:216, 222`). -/
theorem rankTwoClosedForm_neg_two {α β t₁ : ℝ} (hprod : (α * β) ^ 2 = 1) (hne : α ^ 2 ≠ β ^ 2) :
    rankTwoClosedForm α β t₁ (-2) = t₁ := by
  have hα := rankTwo_left_ne_zero hprod
  have hβ := rankTwo_right_ne_zero hprod
  have hd := rankTwo_denom_ne_zero hne
  simp only [rankTwoClosedForm_apply, rankTwoConstA_apply, rankTwoConstA'_apply,
    rankTwoConstB_apply, rankTwoConstB'_apply, zpow_neg, zpow_ofNat]
  norm_num
  field_simp [hα, hβ, hd]
  have hprod' : α ^ 2 * β ^ 2 = 1 := by linear_combination hprod
  linear_combination -(8 * t₁ * (α ^ 2 - β ^ 2)) * hprod'

/-- Specialization of the general even-rank closed form (``) at `\rho = 1`
(`r = 2`) reduces to `rankTwoClosedForm` (`main.tex:210-214`). -/
theorem generalEvenComplete_one_eq_rankTwoClosedForm (α β t₁ : ℝ)
    (A'' A''' B'' B''' : ℕ → ℝ) (n : ℤ) :
    generalEvenComplete 1 α β (rankTwoConstA α β t₁) (rankTwoConstA' α β t₁)
      (rankTwoConstB α β t₁) (rankTwoConstB' α β t₁) A'' A''' B'' B''' n =
      rankTwoClosedForm α β t₁ n := by
  simp [generalEvenComplete_def, generalEvenHomog_def, rankTwoClosedForm_apply]

/-- Verification that `rankTwoClosedForm` satisfies the rank-`2` recurrence (``)
whenever `\alpha^2 + \beta^2 = 2(\kappa + 1)` and `(\alpha\beta)^2 = 1` (`main.tex:52, 214`). -/
theorem rankTwoClosedForm_isRankRecurrence {α β κ t₁ : ℝ}
    (hsum : α ^ 2 + β ^ 2 = 2 * (κ + 1)) (hprod : (α * β) ^ 2 = 1) :
    IsRankRecurrence 2 κ (rankTwoClosedForm α β t₁) := by
  have hα := rankTwo_left_ne_zero hprod
  have hβ := rankTwo_right_ne_zero hprod
  have hcharα : α ^ 4 - 2 * (κ + 1) * α ^ 2 + 1 = 0 := by
    linear_combination α ^ 2 * hsum - hprod
  have hcharβ : β ^ 4 - 2 * (κ + 1) * β ^ 2 + 1 = 0 := by
    linear_combination β ^ 2 * hsum - hprod
  have h4 : (2 : ℤ) * 2 = 4 := rfl
  intro n
  simp only [Nat.cast_ofNat, rankTwoClosedForm_apply, h4, neg_one_zpow_sub_two,
    neg_one_zpow_sub_four]
  rw [zpow_eq_sub_four_mul hα n, zpow_sub_two_eq hα n,
    zpow_eq_sub_four_mul hβ n, zpow_sub_two_eq hβ n]
  set cA := rankTwoConstA α β t₁ + (-1 : ℝ) ^ n * rankTwoConstA' α β t₁
  set cB := rankTwoConstB α β t₁ + (-1 : ℝ) ^ n * rankTwoConstB' α β t₁
  linear_combination cA * α ^ (n - 4) * hcharα + cB * β ^ (n - 4) * hcharβ

/-! ### Closed forms for `k = 5` (`main.tex:233-252`) -/

/-- Parameter identity `(2 + \sqrt{5})^2 = 9 + 4\sqrt{5}` (`main.tex:236`). -/
theorem sq_two_add_sqrt_five : (2 + √5) ^ 2 = 9 + 4 * √5 := by
  linear_combination sq_sqrt_five

/-- Parameter identity `(2 - \sqrt{5})^2 = 9 - 4\sqrt{5}` (`main.tex:237`). -/
theorem sq_two_sub_sqrt_five : (2 - √5) ^ 2 = 9 - 4 * √5 := by
  linear_combination sq_sqrt_five

/-- Closed-form sequence `t_n` for `k = 5` (`main.tex:241-242`, OEIS A077259). -/
@[expose] noncomputable def k5_t (n : ℤ) : ℝ :=
  (1 / 20) *
    (((5 + 2 * √5) - (-1 : ℝ) ^ n * √5) * (2 + √5) ^ n +
      ((5 - 2 * √5) + (-1 : ℝ) ^ n * √5) * (2 - √5) ^ n) - 1 / 2

@[simp]
theorem k5_t_apply (n : ℤ) :
    k5_t n =
      (1 / 20) *
        (((5 + 2 * √5) - (-1 : ℝ) ^ n * √5) * (2 + √5) ^ n +
          ((5 - 2 * √5) + (-1 : ℝ) ^ n * √5) * (2 - √5) ^ n) - 1 / 2 := rfl

/-- Matching `k5_t` with `rankTwoClosedForm (2 + \sqrt{5}) (2 - \sqrt{5}) 2`
(`main.tex:236-242`). -/
theorem k5_t_eq_rankTwoClosedForm (n : ℤ) :
    k5_t n = rankTwoClosedForm (2 + √5) (2 - √5) 2 n := by
  have hden' : 4 * ((2 + √5) ^ 2 - (2 - √5) ^ 2) = 32 * √5 := by ring
  have h5 : √5 ≠ 0 := by positivity
  simp only [k5_t_apply, rankTwoClosedForm_apply, rankTwoConstA_apply, rankTwoConstA'_apply,
    rankTwoConstB_apply, rankTwoConstB'_apply, hden']
  field_simp [h5]
  ring_nf
  simp only [sq_sqrt_five, cube_sqrt_five, pow_four_sqrt_five]
  ring

/-- Even-`n` formula for `k5_t` (`main.tex:246`). -/
theorem k5_t_even {n : ℤ} (hn : Even n) :
    k5_t n =
      (1 / 20) * ((5 + √5) * (2 + √5) ^ n + (5 - √5) * (2 - √5) ^ n) - 1 / 2 := by
  simp only [k5_t_apply, hn.neg_one_zpow]; ring

/-- Odd-`n` formula for `k5_t` (`main.tex:250`). -/
theorem k5_t_odd {n : ℤ} (hn : Odd n) :
    k5_t n =
      (1 / 20) * ((5 + 3 * √5) * (2 + √5) ^ n + (5 - 3 * √5) * (2 - √5) ^ n) - 1 / 2 := by
  simp only [k5_t_apply, hn.neg_one_zpow]; ring

/-- `k5_t` satisfies the rank-`2` recurrence (``) with `\kappa = 8`. -/
theorem k5_t_isRankRecurrence : IsRankRecurrence 2 8 k5_t := by
  have hrec := rankTwoClosedForm_isRankRecurrence (α := 2 + √5) (β := 2 - √5) (κ := 8) (t₁ := 2)
    (by linear_combination (2 : ℝ) * sq_sqrt_five)
    (by ring_nf; simp only [sq_sqrt_five, pow_four_sqrt_five]; norm_num)
  intro n; simpa only [k5_t_eq_rankTwoClosedForm] using hrec n

/-- Boundary values `k5_t 0 = 0`, `k5_t 1 = 2`, `k5_t 2 = 6`, and `k5_t 3 = 44`. -/
theorem k5_t_values :
    k5_t 0 = 0 ∧ k5_t 1 = 2 ∧ k5_t 2 = 6 ∧ k5_t 3 = 44 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [k5_t_even (by decide : Even (0 : ℤ))]; simp only [zpow_zero]; ring
  · rw [k5_t_odd (by decide : Odd (1 : ℤ))]; simp only [zpow_one]
    linear_combination (3 / 10 : ℝ) * sq_sqrt_five
  · rw [k5_t_even (by decide : Even (2 : ℤ)), zpow_ofNat, zpow_ofNat]
    ring_nf; simp only [sq_sqrt_five]; ring
  · rw [k5_t_odd (by decide : Odd (3 : ℤ)), zpow_ofNat, zpow_ofNat]
    ring_nf; simp only [sq_sqrt_five, pow_four_sqrt_five]; norm_num

/-- Closed-form sequence `\xi_n` associated to `k = 5`. -/
@[expose] noncomputable def k5_xi (n : ℤ) : ℝ :=
  (1 / 4) *
    (((2 + √5) - (-1 : ℝ) ^ n) * (2 + √5) ^ n +
      ((2 - √5) - (-1 : ℝ) ^ n) * (2 - √5) ^ n) - 1 / 2

@[simp]
theorem k5_xi_apply (n : ℤ) :
    k5_xi n =
      (1 / 4) *
        (((2 + √5) - (-1 : ℝ) ^ n) * (2 + √5) ^ n +
          ((2 - √5) - (-1 : ℝ) ^ n) * (2 - √5) ^ n) - 1 / 2 := rfl

/-- Initial values `k5_xi 0 = 0`, `k5_xi 1 = 5`, `k5_xi 2 = 14`, and `k5_xi 3 = 99`. -/
theorem k5_xi_values :
    k5_xi 0 = 0 ∧ k5_xi 1 = 5 ∧ k5_xi 2 = 14 ∧ k5_xi 3 = 99 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [k5_xi_apply, zpow_zero]; ring
  · simp only [k5_xi_apply, zpow_one]
    linear_combination (1 / 2 : ℝ) * sq_sqrt_five
  · rw [k5_xi_apply, Even.neg_one_zpow (by decide : Even (2 : ℤ)), zpow_ofNat, zpow_ofNat]
    ring_nf; simp only [sq_sqrt_five]; ring
  · rw [k5_xi_apply, Odd.neg_one_zpow (by decide : Odd (3 : ℤ)), zpow_ofNat, zpow_ofNat]
    ring_nf; simp only [sq_sqrt_five, pow_four_sqrt_five]; norm_num

/-- Exact triangular multiple relation `T_{\xi_n} = 5 T_{t_n}` for all `n : ℤ`. -/
theorem triangularReal_k5_xi_eq (n : ℤ) :
    triangularReal (k5_xi n) = 5 * triangularReal (k5_t n) := by
  have h8ξ := eight_mul_triangularReal_add_one (k5_xi n)
  have h8t := eight_mul_triangularReal_add_one (k5_t n)
  have hs := neg_one_zpow_sq n
  have hab := two_add_mul_two_sub_sqrt_five_zpow n
  set a : ℝ := (2 + √5) ^ n
  set b : ℝ := (2 - √5) ^ n
  set s : ℝ := (-1 : ℝ) ^ n
  have hdiff : (2 * k5_xi n + 1) ^ 2 - 5 * (2 * k5_t n + 1) ^ 2 = -4 := by
    simp only [k5_xi_apply, k5_t_apply]
    change (2 * ((1 / 4) * (((2 + √5) - s) * a + ((2 - √5) - s) * b) - 1 / 2) + 1) ^ 2 -
      5 * (2 * ((1 / 20) * (((5 + 2 * √5) - s * √5) * a +
        ((5 - 2 * √5) + s * √5) * b) - 1 / 2) + 1) ^ 2 = -4
    ring_nf
    simp only [mul_assoc, sq_sqrt_five, hab, ← sq, hs]
    ring
  linarith

/-! ### Closed forms for `k = 8` (`main.tex:254-304`) -/

/-- Parameter identity `((1 + \sqrt{2})^2)^2 = 17 + 12\sqrt{2}` (`main.tex:257`). -/
theorem pow_four_one_add_sqrt_two : ((1 + √2) ^ 2) ^ 2 = 17 + 12 * √2 := by
  ring_nf; simp only [sq_sqrt_two, cube_sqrt_two, pow_four_sqrt_two]; ring

/-- Parameter identity `((1 - \sqrt{2})^2)^2 = 17 - 12\sqrt{2}` (`main.tex:258`). -/
theorem pow_four_one_sub_sqrt_two : ((1 - √2) ^ 2) ^ 2 = 17 - 12 * √2 := by
  ring_nf; simp only [sq_sqrt_two, cube_sqrt_two, pow_four_sqrt_two]; ring

/-- Closed-form sequence `t_n` for `k = 8` (`main.tex:261-262`, OEIS A336623). -/
@[expose] noncomputable def k8_t (n : ℤ) : ℝ :=
  (1 / 8) *
    (((3 / 2) * (2 + √2) - (-1 : ℝ) ^ n * (1 + √2)) * (1 + √2) ^ (2 * n) +
      ((3 / 2) * (2 - √2) - (-1 : ℝ) ^ n * (1 - √2)) * (1 - √2) ^ (2 * n)) - 1 / 2

@[simp]
theorem k8_t_apply (n : ℤ) :
    k8_t n =
      (1 / 8) *
        (((3 / 2) * (2 + √2) - (-1 : ℝ) ^ n * (1 + √2)) * (1 + √2) ^ (2 * n) +
          ((3 / 2) * (2 - √2) - (-1 : ℝ) ^ n * (1 - √2)) * (1 - √2) ^ (2 * n)) - 1 / 2 := rfl

/-- Matching `k8_t` with `rankTwoClosedForm ((1 + \sqrt{2})^2) ((1 - \sqrt{2})^2) 5`
(`main.tex:257-262`). -/
theorem k8_t_eq_rankTwoClosedForm (n : ℤ) :
    k8_t n = rankTwoClosedForm ((1 + √2) ^ 2) ((1 - √2) ^ 2) 5 n := by
  have hp1 : ((1 + √2) ^ 2) ^ n = (1 + √2) ^ (2 * n) := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  have hp2 : ((1 - √2) ^ 2) ^ n = (1 - √2) ^ (2 * n) := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  have hden' : 4 * (((1 + √2) ^ 2) ^ 2 - ((1 - √2) ^ 2) ^ 2) = 96 * √2 := by
    rw [pow_four_one_add_sqrt_two, pow_four_one_sub_sqrt_two]; ring
  have h2 : √2 ≠ 0 := by positivity
  simp only [k8_t_apply, rankTwoClosedForm_apply, rankTwoConstA_apply, rankTwoConstA'_apply,
    rankTwoConstB_apply, rankTwoConstB'_apply, hp1, hp2, hden']
  field_simp [h2]
  ring_nf
  simp only [sq_sqrt_two, cube_sqrt_two, pow_four_sqrt_two, pow_five_sqrt_two,
    pow_six_sqrt_two, pow_eight_sqrt_two]
  ring

/-- Even-`n` formula for `k8_t` (`main.tex:266`). -/
theorem k8_t_even {n : ℤ} (hn : Even n) :
    k8_t n =
      (1 / 16) * ((4 + √2) * (1 + √2) ^ (2 * n) + (4 - √2) * (1 - √2) ^ (2 * n)) - 1 / 2 := by
  simp only [k8_t_apply, hn.neg_one_zpow]; ring

/-- Odd-`n` formula for `k8_t` (`main.tex:270`). -/
theorem k8_t_odd {n : ℤ} (hn : Odd n) :
    k8_t n =
      (1 / 16) *
        ((8 + 5 * √2) * (1 + √2) ^ (2 * n) + (8 - 5 * √2) * (1 - √2) ^ (2 * n)) - 1 / 2 := by
  simp only [k8_t_apply, hn.neg_one_zpow]; ring

/-- `k8_t` satisfies the rank-`2` recurrence (``) with `\kappa = 16`. -/
theorem k8_t_isRankRecurrence : IsRankRecurrence 2 16 k8_t := by
  have hrec := rankTwoClosedForm_isRankRecurrence
    (α := (1 + √2) ^ 2) (β := (1 - √2) ^ 2) (κ := 16) (t₁ := 5)
    (by ring_nf; simp only [sq_sqrt_two, pow_four_sqrt_two]; norm_num)
    (by ring_nf; simp only [sq_sqrt_two, pow_four_sqrt_two, pow_six_sqrt_two,
      pow_eight_sqrt_two]; norm_num)
  intro n; simpa only [k8_t_eq_rankTwoClosedForm] using hrec n

/-- Closed-form sequence `\xi_n` for `k = 8` (`main.tex:276`, OEIS A336625). -/
@[expose] noncomputable def k8_xi (n : ℤ) : ℝ :=
  (1 / 4) *
    ((3 - (-1 : ℝ) ^ n * √2) * (1 + √2) ^ (2 * n + 1) +
      (3 + (-1 : ℝ) ^ n * √2) * (1 - √2) ^ (2 * n + 1)) - 1 / 2

@[simp]
theorem k8_xi_apply (n : ℤ) :
    k8_xi n =
      (1 / 4) *
        ((3 - (-1 : ℝ) ^ n * √2) * (1 + √2) ^ (2 * n + 1) +
          (3 + (-1 : ℝ) ^ n * √2) * (1 - √2) ^ (2 * n + 1)) - 1 / 2 := rfl

/-- Even-`n` formula for `k8_xi` (`main.tex:280`, upper sign). -/
theorem k8_xi_even {n : ℤ} (hn : Even n) :
    k8_xi n =
      (1 / 4) *
        ((3 - √2) * (1 + √2) ^ (2 * n + 1) + (3 + √2) * (1 - √2) ^ (2 * n + 1)) - 1 / 2 := by
  simp only [k8_xi_apply, hn.neg_one_zpow]; ring

/-- Odd-`n` formula for `k8_xi` (`main.tex:280`, lower sign). -/
theorem k8_xi_odd {n : ℤ} (hn : Odd n) :
    k8_xi n =
      (1 / 4) *
        ((3 + √2) * (1 + √2) ^ (2 * n + 1) + (3 - √2) * (1 - √2) ^ (2 * n + 1)) - 1 / 2 := by
  simp only [k8_xi_apply, hn.neg_one_zpow]; ring

/-- `k8_xi` satisfies the rank-`2` recurrence (``) with `\kappa = 16`. -/
theorem k8_xi_isRankRecurrence : IsRankRecurrence 2 16 k8_xi := by
  have hchar1 : (1 + √2) ^ 8 - 34 * (1 + √2) ^ 4 + 1 = 0 := by
    ring_nf; simp only [sq_sqrt_two, cube_sqrt_two, pow_four_sqrt_two, pow_five_sqrt_two,
      pow_six_sqrt_two, pow_seven_sqrt_two, pow_eight_sqrt_two]; ring
  have hchar2 : (1 - √2) ^ 8 - 34 * (1 - √2) ^ 4 + 1 = 0 := by
    ring_nf; simp only [sq_sqrt_two, cube_sqrt_two, pow_four_sqrt_two, pow_five_sqrt_two,
      pow_six_sqrt_two, pow_seven_sqrt_two, pow_eight_sqrt_two]; ring
  have h4 : (2 : ℤ) * 2 = 4 := rfl
  intro n
  simp only [Nat.cast_ofNat, k8_xi_apply, h4, neg_one_zpow_sub_two, neg_one_zpow_sub_four]
  have he1 : 2 * (n - 2) + 1 = (2 * (n - 4) + 1) + 4 := by ring
  have he2 : 2 * n + 1 = (2 * (n - 4) + 1) + 8 := by ring
  conv_lhs => rw [he2]
  conv_rhs => rw [he1]
  rw [zpow_add₀ one_add_sqrt_two_ne_zero _ 8, zpow_add₀ one_add_sqrt_two_ne_zero _ 4,
    zpow_add₀ one_sub_sqrt_two_ne_zero _ 8, zpow_add₀ one_sub_sqrt_two_ne_zero _ 4,
    zpow_ofNat, zpow_ofNat, zpow_ofNat, zpow_ofNat]
  set u : ℝ := (1 + √2) ^ (2 * (n - 4) + 1)
  set v : ℝ := (1 - √2) ^ (2 * (n - 4) + 1)
  set s : ℝ := (-1 : ℝ) ^ n
  linear_combination (1 / 4 : ℝ) * (3 - s * √2) * u * hchar1 +
    (1 / 4 : ℝ) * (3 + s * √2) * v * hchar2

/-- Closed-form sequence `T_{t_n}` for `k = 8` (`main.tex:284-285`, OEIS A336624). -/
@[expose] noncomputable def k8_Tt (n : ℤ) : ℝ :=
  (1 / 256) *
    ((11 - (-1 : ℝ) ^ n * 6 * √2) * (1 + √2) ^ (2 * (2 * n + 1)) +
      (11 + (-1 : ℝ) ^ n * 6 * √2) * (1 - √2) ^ (2 * (2 * n + 1))) - 9 / 128

@[simp]
theorem k8_Tt_apply (n : ℤ) :
    k8_Tt n =
      (1 / 256) *
        ((11 - (-1 : ℝ) ^ n * 6 * √2) * (1 + √2) ^ (2 * (2 * n + 1)) +
          (11 + (-1 : ℝ) ^ n * 6 * √2) * (1 - √2) ^ (2 * (2 * n + 1))) - 9 / 128 := rfl

/-- Even-`n` formula for `k8_Tt` (`main.tex:289`, upper sign). -/
theorem k8_Tt_even {n : ℤ} (hn : Even n) :
    k8_Tt n =
      (1 / 256) *
        ((3 - √2) ^ 2 * (1 + √2) ^ (2 * (2 * n + 1)) +
          (3 + √2) ^ 2 * (1 - √2) ^ (2 * (2 * n + 1))) - 9 / 128 := by
  simp only [k8_Tt_apply, hn.neg_one_zpow]
  linear_combination (1 / 256 : ℝ) *
    (-(1 + √2) ^ (2 * (2 * n + 1)) - (1 - √2) ^ (2 * (2 * n + 1))) * sq_sqrt_two

/-- Odd-`n` formula for `k8_Tt` (`main.tex:289`, lower sign). -/
theorem k8_Tt_odd {n : ℤ} (hn : Odd n) :
    k8_Tt n =
      (1 / 256) *
        ((3 + √2) ^ 2 * (1 + √2) ^ (2 * (2 * n + 1)) +
          (3 - √2) ^ 2 * (1 - √2) ^ (2 * (2 * n + 1))) - 9 / 128 := by
  simp only [k8_Tt_apply, hn.neg_one_zpow]
  linear_combination (1 / 256 : ℝ) *
    (-(1 + √2) ^ (2 * (2 * n + 1)) - (1 - √2) ^ (2 * (2 * n + 1))) * sq_sqrt_two

/-- Exact identity `k8_Tt n = triangularReal (k8_t n)` for all `n : ℤ` (`main.tex:284`). -/
theorem k8_Tt_eq_triangularReal_k8_t (n : ℤ) :
    k8_Tt n = triangularReal (k8_t n) := by
  have h8t := eight_mul_triangularReal_add_one (k8_t n)
  have hs := neg_one_zpow_sq n
  have huv := one_add_mul_one_sub_sqrt_two_zpow (2 * n + 1)
  have ho : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_zpow ⟨n, rfl⟩
  rw [ho] at huv
  have hu2 := one_add_sqrt_two_zpow_sq_odd_exponent n
  have hv2 := one_sub_sqrt_two_zpow_sq_odd_exponent n
  have hkt : k8_t n =
      (1 / 16) * ((3 * √2 - 2 * (-1 : ℝ) ^ n) * (1 + √2) ^ (2 * n + 1) +
        (-3 * √2 - 2 * (-1 : ℝ) ^ n) * (1 - √2) ^ (2 * n + 1)) - 1 / 2 := by
    simp only [k8_t_apply]
    rw [one_add_sqrt_two_zpow_two_mul n, one_sub_sqrt_two_zpow_two_mul n]
    set u : ℝ := (1 + √2) ^ (2 * n + 1)
    set v : ℝ := (1 - √2) ^ (2 * n + 1)
    set s : ℝ := (-1 : ℝ) ^ n
    linear_combination (1 / 8 : ℝ) * ((3 / 2 - s) * u + (3 / 2 - s) * v) * sq_sqrt_two
  set u : ℝ := (1 + √2) ^ (2 * n + 1)
  set v : ℝ := (1 - √2) ^ (2 * n + 1)
  set s : ℝ := (-1 : ℝ) ^ n
  have hsq : (2 * k8_t n + 1) ^ 2 = 8 * k8_Tt n + 1 := by
    rw [hkt, k8_Tt_apply, ← hu2, ← hv2]
    change (2 * ((1 / 16) * ((3 * √2 - 2 * s) * u + (-3 * √2 - 2 * s) * v) - 1 / 2) + 1) ^ 2 =
      8 * ((1 / 256) * ((11 - s * 6 * √2) * u ^ 2 + (11 + s * 6 * √2) * v ^ 2) - 9 / 128) + 1
    ring_nf
    simp only [mul_assoc, sq_sqrt_two, huv, hs]
    ring
  linarith

/-- Closed-form sequence `T_{\xi_n}` for `k = 8` (`main.tex:293-294`, OEIS A336626). -/
@[expose] noncomputable def k8_Txi (n : ℤ) : ℝ :=
  (1 / 32) *
    ((11 * (1 + √2) ^ 2 - (-1 : ℝ) ^ n * 6 * (4 + 3 * √2)) * (1 + √2) ^ (4 * n) +
      (11 * (1 - √2) ^ 2 - (-1 : ℝ) ^ n * 6 * (4 - 3 * √2)) * (1 - √2) ^ (4 * n)) - 9 / 16

@[simp]
theorem k8_Txi_apply (n : ℤ) :
    k8_Txi n =
      (1 / 32) *
        ((11 * (1 + √2) ^ 2 - (-1 : ℝ) ^ n * 6 * (4 + 3 * √2)) * (1 + √2) ^ (4 * n) +
          (11 * (1 - √2) ^ 2 - (-1 : ℝ) ^ n * 6 * (4 - 3 * √2)) *
            (1 - √2) ^ (4 * n)) - 9 / 16 := rfl

/-- Even-`n` formula for `k8_Txi` (`main.tex:298`). -/
theorem k8_Txi_even {n : ℤ} (hn : Even n) :
    k8_Txi n =
      (1 / 32) *
        ((1 + 2 * √2) ^ 2 * (1 + √2) ^ (4 * n) +
          (1 - 2 * √2) ^ 2 * (1 - √2) ^ (4 * n)) - 9 / 16 := by
  simp only [k8_Txi_apply, hn.neg_one_zpow]
  linear_combination (7 / 32 : ℝ) *
    ((1 + √2) ^ (4 * n) + (1 - √2) ^ (4 * n)) * sq_sqrt_two

/-- Repaired odd-`n` formula for `k8_Txi` with `(5 \pm 4\sqrt{2})^2`, correcting the omitted
square in `main.tex:302`. -/
theorem k8_Txi_odd {n : ℤ} (hn : Odd n) :
    k8_Txi n =
      (1 / 32) *
        ((5 + 4 * √2) ^ 2 * (1 + √2) ^ (4 * n) +
          (5 - 4 * √2) ^ 2 * (1 - √2) ^ (4 * n)) - 9 / 16 := by
  simp only [k8_Txi_apply, hn.neg_one_zpow]
  linear_combination -(5 / 32 : ℝ) *
    ((1 + √2) ^ (4 * n) + (1 - √2) ^ (4 * n)) * sq_sqrt_two

/-- Exact relation `T_{\xi_n} = 8 T_{t_n}` for all `n : ℤ` (`main.tex:41, 293`). -/
theorem k8_Txi_eq_eight_mul_k8_Tt (n : ℤ) :
    k8_Txi n = 8 * k8_Tt n := by
  simp only [k8_Txi_apply, k8_Tt_apply]
  rw [one_add_sqrt_two_zpow_two_mul_two_add_one n, one_sub_sqrt_two_zpow_two_mul_two_add_one n]
  set u : ℝ := (1 + √2) ^ (4 * n)
  set v : ℝ := (1 - √2) ^ (4 * n)
  set s : ℝ := (-1 : ℝ) ^ n
  ring_nf
  simp only [sq_sqrt_two, cube_sqrt_two]
  ring

/-- Exact identity `k8_Txi n = triangularReal (k8_xi n)` for all `n : ℤ` (`main.tex:293`). -/
theorem k8_Txi_eq_triangularReal_k8_xi (n : ℤ) :
    k8_Txi n = triangularReal (k8_xi n) := by
  have h8ξ := eight_mul_triangularReal_add_one (k8_xi n)
  have hs := neg_one_zpow_sq n
  have huv := one_add_mul_one_sub_sqrt_two_zpow (2 * n + 1)
  have ho : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_zpow ⟨n, rfl⟩
  rw [ho] at huv
  have hu2 := one_add_sqrt_two_zpow_sq_odd_exponent n
  have hv2 := one_sub_sqrt_two_zpow_sq_odd_exponent n
  rw [k8_Txi_eq_eight_mul_k8_Tt]
  set u : ℝ := (1 + √2) ^ (2 * n + 1)
  set v : ℝ := (1 - √2) ^ (2 * n + 1)
  set s : ℝ := (-1 : ℝ) ^ n
  have hsq : (2 * k8_xi n + 1) ^ 2 = 8 * (8 * k8_Tt n) + 1 := by
    rw [k8_xi_apply, k8_Tt_apply, ← hu2, ← hv2]
    change (2 * ((1 / 4) * ((3 - s * √2) * u + (3 + s * √2) * v) - 1 / 2) + 1) ^ 2 =
      8 * (8 * ((1 / 256) * ((11 - s * 6 * √2) * u ^ 2 + (11 + s * 6 * √2) * v ^ 2) -
        9 / 128)) + 1
    ring_nf
    simp only [mul_assoc, sq_sqrt_two, huv, hs]
    ring
  linarith

/-- Induced rank-`2` recurrence (``) for `k8_Tt` with `\kappa = 16`,
`\gamma = t_1 t_2 = 55`, and `C = 1`. -/
theorem k8_Tt_isTriangularRecurrence :
    IsTriangularRecurrence 2 16 55 1 k8_Tt := by
  have hinv_neg2 : ((1 + √2) ^ 4)⁻¹ = (1 - √2) ^ 4 ∧ ((1 - √2) ^ 4)⁻¹ = (1 + √2) ^ 4 := by
    have h4 : ((1 + √2) * (1 - √2)) ^ 4 = 1 := by rw [one_add_mul_one_sub_sqrt_two]; norm_num
    exact ⟨inv_eq_of_mul_eq_one_right (by linear_combination h4),
      inv_eq_of_mul_eq_one_right (by linear_combination h4)⟩
  have hinv_neg1 : ((1 + √2) ^ 2)⁻¹ = (1 - √2) ^ 2 ∧ ((1 - √2) ^ 2)⁻¹ = (1 + √2) ^ 2 := by
    have h2 : ((1 + √2) * (1 - √2)) ^ 2 = 1 := by rw [one_add_mul_one_sub_sqrt_two]; norm_num
    exact ⟨inv_eq_of_mul_eq_one_right (by linear_combination h2),
      inv_eq_of_mul_eq_one_right (by linear_combination h2)⟩
  have hk8_0 : k8_t 0 = 0 := by
    rw [k8_t_even (by decide : Even (0 : ℤ))]; simp only [mul_zero, zpow_zero]; ring
  have hk8_neg2 : k8_t (-2) = 5 := by
    rw [k8_t_even (by decide : Even (-2 : ℤ))]
    have he : (2 : ℤ) * (-2) = -(4 : ℤ) := rfl
    rw [he, zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat, hinv_neg2.1, hinv_neg2.2]
    ring_nf; simp only [sq_sqrt_two]; norm_num
  have hk8_1 : k8_t 1 = 5 := by
    rw [k8_t_odd (by decide : Odd (1 : ℤ))]; simp only [mul_one, zpow_ofNat]
    ring_nf; simp only [sq_sqrt_two]; norm_num
  have hk8_neg1 : k8_t (-1) = 0 := by
    rw [k8_t_odd (by decide : Odd (-1 : ℤ))]
    have he : (2 : ℤ) * (-1) = -(2 : ℤ) := rfl
    rw [he, zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat, hinv_neg1.1, hinv_neg1.2]
    ring_nf; simp only [sq_sqrt_two]; norm_num
  have hrec := triangularReal_isTriangularRecurrence (r := 2) (by decide) (κ := 16) (γ := 55)
    k8_t_isRankRecurrence (by
      intro m hm
      interval_cases m
      · simp only [Nat.cast_zero, Nat.cast_ofNat]
        rw [show (0 : ℤ) - 2 = -2 by norm_num, hk8_0, hk8_neg2]; norm_num
      · simp only [Nat.cast_one, Nat.cast_ofNat]
        rw [show (1 : ℤ) - 2 = -1 by norm_num, hk8_1, hk8_neg1]; norm_num)
  intro n; simpa only [← k8_Tt_eq_triangularReal_k8_t] using hrec n

/-- Induced rank-`2` recurrence (``) for `k8_Txi` with `\kappa = 16`,
`\gamma = t_1 t_2 = 55`, and `C = 8`. -/
theorem k8_Txi_isTriangularRecurrence :
    IsTriangularRecurrence 2 16 55 8 k8_Txi := by
  have hscaled := k8_Tt_isTriangularRecurrence.smul 8
  intro n; simpa only [k8_Txi_eq_eight_mul_k8_Tt] using hscaled n

/-! ### Erratum counterexample for `main.tex:302` -/

/-- The un-squared odd-`n` formula for `T_{\xi_n}` (`k = 8`) printed in `main.tex:302`. -/
@[expose] noncomputable def k8_Txi_odd_paper (n : ℤ) : ℝ :=
  (1 / 32) *
    ((5 + 4 * √2) * (1 + √2) ^ (4 * n) + (5 - 4 * √2) * (1 - √2) ^ (4 * n)) - 9 / 16

@[simp]
theorem k8_Txi_odd_paper_apply (n : ℤ) :
    k8_Txi_odd_paper n =
      (1 / 32) *
        ((5 + 4 * √2) * (1 + √2) ^ (4 * n) + (5 - 4 * √2) * (1 - √2) ^ (4 * n)) - 9 / 16 := rfl

/-- Counterexample at `n = 1` showing that `main.tex:302` evaluates to `43 / 4` rather than
`T_{\xi_1} = T_{15} = 120` (`k8_Txi 1 = 120`). -/
theorem k8_Txi_odd_paper_counterexample :
    k8_Txi_odd_paper 1 = 43 / 4 ∧
      k8_Txi 1 = 120 ∧
      k8_Txi_odd_paper 1 ≠ k8_Txi 1 ∧
      k8_Txi_odd_paper 1 ≠ triangularReal (k8_xi 1) := by
  have hpaper : k8_Txi_odd_paper 1 = 43 / 4 := by
    simp only [k8_Txi_odd_paper_apply, mul_one, zpow_ofNat]
    ring_nf; simp only [sq_sqrt_two, pow_four_sqrt_two]; norm_num
  have htrue : k8_Txi 1 = 120 := by
    rw [k8_Txi_odd (by decide : Odd (1 : ℤ))]
    simp only [mul_one, zpow_ofNat]
    ring_nf; simp only [sq_sqrt_two, pow_four_sqrt_two, pow_six_sqrt_two]; norm_num
  refine ⟨hpaper, htrue, ?_, ?_⟩
  · rw [hpaper, htrue]; norm_num
  · rw [← k8_Txi_eq_triangularReal_k8_xi 1, hpaper, htrue]; norm_num

end Papers.arxiv_2102_12392
