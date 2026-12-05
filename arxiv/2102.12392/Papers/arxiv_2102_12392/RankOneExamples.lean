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
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Closed Form Equations for Rank-1 Cases (`arXiv:2102.12392v1`, Section 2.2)

General rank-`1` (`\rho = 0`) closed-form solution of the index recurrence (``)
together with explicit closed-form equations for `t_n`, `\xi_n`, `T_{t_n}`, and `T_{\xi_n}` in the
two rank-`1` multipliers `k = 2` (`\kappa = 2`) and `k = 3` (`\kappa = 1`), formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_12392.rankOneConstA`, `Papers.arxiv_2102_12392.rankOneConstB`,
  `Papers.arxiv_2102_12392.rankOneClosedForm` — general rank-`1` constants
  `A = \alpha (1 - \beta) / (2 (\alpha - \beta))`, `B = \beta (\alpha - 1) / (2 (\alpha - \beta))`,
  and closed-form sequence `A \alpha^n + B \beta^n - 1 / 2` (`main.tex:140-148`).
- `Papers.arxiv_2102_12392.generalOddComplete_zero_eq_rankOneClosedForm`,
  `Papers.arxiv_2102_12392.generalOddComplete_zero_rankOne` — specialization of the general
  odd-rank closed form (``) at `\rho = 0` (`r = 1`) to `rankOneClosedForm`
  (`main.tex:140-144`).
- `Papers.arxiv_2102_12392.rankOneClosedForm_isRankRecurrence` — verification that
  `rankOneClosedForm \alpha \beta` satisfies `IsRankRecurrence 1 \kappa` with boundary values `0`
  at `n = 0` and `n = -1`.
- `Papers.arxiv_2102_12392.k2_t`, `Papers.arxiv_2102_12392.k2_xi`,
  `Papers.arxiv_2102_12392.k2_Tt`, `Papers.arxiv_2102_12392.k2_Txi` — closed-form sequences
  for `k = 2` (`main.tex:159, 166, 171, 175`) and proofs of their rank-`1` index and triangular
  recurrences, triangular evaluations, and `T_{\xi_n} = 2 T_{t_n}`.
- `Papers.arxiv_2102_12392.k3_t`, `Papers.arxiv_2102_12392.k3_xi`,
  `Papers.arxiv_2102_12392.k3_Tt`, `Papers.arxiv_2102_12392.k3_Txi` — closed-form sequences
  for `k = 3` (`main.tex:187, 193, 198, 202`) and proofs of their rank-`1` index and triangular
  recurrences, triangular evaluations, and `T_{\xi_n} = 3 T_{t_n}`.

## Source correspondence

- `main.tex` (`arXiv:2102.12392v1`), Section 2.2
  (`main.tex:136-204`), Subsections 2.2.1 (`k = 2`) and 2.2.2 (`k = 3`).

## Formalization Notes

None in Section 2.2.
-/

public section

namespace Papers.arxiv_2102_12392

/-! ### General rank-`1` (`\rho = 0`) closed form (`main.tex:140-148`) -/

/-- First homogeneous coefficient `A = \alpha (1 - \beta) / (2 (\alpha - \beta))`
(`main.tex:147`). -/
@[expose] noncomputable def rankOneConstA (α β : ℝ) : ℝ :=
  α * (1 - β) / (2 * (α - β))

/-- Unfolding lemma for `rankOneConstA`. -/
theorem rankOneConstA_def (α β : ℝ) :
    rankOneConstA α β = α * (1 - β) / (2 * (α - β)) := rfl

/-- Second homogeneous coefficient `B = \beta (\alpha - 1) / (2 (\alpha - \beta))`
(`main.tex:148`). -/
@[expose] noncomputable def rankOneConstB (α β : ℝ) : ℝ :=
  β * (α - 1) / (2 * (α - β))

/-- Unfolding lemma for `rankOneConstB`. -/
theorem rankOneConstB_def (α β : ℝ) :
    rankOneConstB α β = β * (α - 1) / (2 * (α - β)) := rfl

/-- General rank-`1` closed-form sequence `A \alpha^n + B \beta^n - 1 / 2` (`main.tex:144`). -/
@[expose] noncomputable def rankOneClosedForm (α β : ℝ) (n : ℤ) : ℝ :=
  rankOneConstA α β * α ^ n + rankOneConstB α β * β ^ n - 1 / 2

/-- Evaluation lemma for `rankOneClosedForm`. -/
@[simp]
theorem rankOneClosedForm_apply (α β : ℝ) (n : ℤ) :
    rankOneClosedForm α β n = rankOneConstA α β * α ^ n + rankOneConstB α β * β ^ n - 1 / 2 :=
  rfl

/-- Boundary identity `A + B = 1 / 2` from `t_0 = 0` (`main.tex:146`). -/
theorem rankOneConstA_add_rankOneConstB {α β : ℝ} (hne : α ≠ β) :
    rankOneConstA α β + rankOneConstB α β = 1 / 2 := by
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hne
  rw [rankOneConstA_def, rankOneConstB_def]
  field_simp [hsub]
  ring

/-- Boundary identity `A \alpha^{-1} + B \beta^{-1} = 1 / 2` from `t_{-1} = 0` (`main.tex:147`). -/
theorem rankOneConstA_mul_inv_add_rankOneConstB_mul_inv {α β : ℝ}
    (hprod : α * β = 1) (hne : α ≠ β) :
    rankOneConstA α β * α ^ (-1 : ℤ) + rankOneConstB α β * β ^ (-1 : ℤ) = 1 / 2 := by
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hne
  have hα_inv : α ^ (-1 : ℤ) = β := by
    rw [zpow_neg_one]; exact inv_eq_of_mul_eq_one_right hprod
  have hβ_inv : β ^ (-1 : ℤ) = α := by
    rw [zpow_neg_one]; exact inv_eq_of_mul_eq_one_left hprod
  rw [hα_inv, hβ_inv, rankOneConstA_def, rankOneConstB_def]
  field_simp [hsub]
  linear_combination (α - β) * hprod

/-- Initial value `rankOneClosedForm \alpha \beta 0 = 0` (`main.tex:146`). -/
theorem rankOneClosedForm_zero {α β : ℝ} (hne : α ≠ β) :
    rankOneClosedForm α β 0 = 0 := by
  rw [rankOneClosedForm_apply, zpow_zero, zpow_zero, mul_one, mul_one]
  linarith [rankOneConstA_add_rankOneConstB hne]

/-- Initial value `rankOneClosedForm \alpha \beta (-1) = 0` (`main.tex:146`). -/
theorem rankOneClosedForm_neg_one {α β : ℝ} (hprod : α * β = 1) (hne : α ≠ β) :
    rankOneClosedForm α β (-1) = 0 := by
  rw [rankOneClosedForm_apply]
  linarith [rankOneConstA_mul_inv_add_rankOneConstB_mul_inv hprod hne]

/-- Specialization of the general odd-rank closed form (``) at `\rho = 0` (`r = 1`)
reduces to `rankOneClosedForm` (`main.tex:140-144`). -/
theorem generalOddComplete_zero_eq_rankOneClosedForm (α β A B : ℝ)
    (A' A'' B' B'' : ℕ → ℝ) (n : ℤ) :
    generalOddComplete 0 α β A B A' A'' B' B'' n =
      A * α ^ n + B * β ^ n - 1 / 2 := by
  simp [generalOddComplete_def, generalOddHomog_def]

/-- Specialization of `generalOddComplete` at `\rho = 0` with `A = rankOneConstA \alpha \beta`
and `B = rankOneConstB \alpha \beta` equals `rankOneClosedForm \alpha \beta`. -/
theorem generalOddComplete_zero_rankOne (α β : ℝ) (A' A'' B' B'' : ℕ → ℝ) (n : ℤ) :
    generalOddComplete 0 α β (rankOneConstA α β) (rankOneConstB α β) A' A'' B' B'' n =
      rankOneClosedForm α β n :=
  generalOddComplete_zero_eq_rankOneClosedForm α β _ _ A' A'' B' B'' n

private theorem linearComb_zpow_isRankRecurrence {r₁ r₂ κ c₁ c₂ : ℝ} {a b : ℤ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hsum : r₁ ^ a + r₂ ^ a = 2 * (κ + 1)) (hprod : r₁ ^ a * r₂ ^ a = 1) :
    IsRankRecurrence 1 κ (fun n ↦ c₁ * r₁ ^ (a * n + b) + c₂ * r₂ ^ (a * n + b) - 1 / 2) := by
  have hchar₁ : (r₁ ^ a) ^ 2 - 2 * (κ + 1) * r₁ ^ a + 1 = 0 := by
    linear_combination r₁ ^ a * hsum - hprod
  have hchar₂ : (r₂ ^ a) ^ 2 - 2 * (κ + 1) * r₂ ^ a + 1 = 0 := by
    linear_combination r₂ ^ a * hsum - hprod
  intro n
  simp only [Nat.cast_one]
  set m : ℤ := a * n + b - 2 * a
  have heq0 : a * n + b = m + a * 2 := by dsimp [m]; ring
  have heq1 : a * (n - 1) + b = m + a := by dsimp [m]; ring
  have heq2 : a * (n - 2 * 1) + b = m := by dsimp [m]; ring
  have hz1_0 : r₁ ^ (m + a * 2) = r₁ ^ m * (r₁ ^ a) ^ 2 := by
    rw [zpow_add₀ hr₁, zpow_mul]; norm_cast
  have hz1_1 : r₁ ^ (m + a) = r₁ ^ m * r₁ ^ a := zpow_add₀ hr₁ m a
  have hz2_0 : r₂ ^ (m + a * 2) = r₂ ^ m * (r₂ ^ a) ^ 2 := by
    rw [zpow_add₀ hr₂, zpow_mul]; norm_cast
  have hz2_1 : r₂ ^ (m + a) = r₂ ^ m * r₂ ^ a := zpow_add₀ hr₂ m a
  rw [heq0, heq1, heq2, hz1_0, hz1_1, hz2_0, hz2_1]
  linear_combination c₁ * r₁ ^ m * hchar₁ + c₂ * r₂ ^ m * hchar₂

/-- Any sequence `rankOneClosedForm \alpha \beta` with `\alpha + \beta = 2 (\kappa + 1)` and
`\alpha \beta = 1` solves the rank-`1` recurrence `IsRankRecurrence 1 \kappa` (`main.tex:144`). -/
theorem rankOneClosedForm_isRankRecurrence {α β κ : ℝ}
    (hsum : α + β = 2 * (κ + 1)) (hprod : α * β = 1) :
    IsRankRecurrence 1 κ (rankOneClosedForm α β) := by
  have hα : α ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hβ : β ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hrec := linearComb_zpow_isRankRecurrence
    (c₁ := rankOneConstA α β) (c₂ := rankOneConstB α β) (a := 1) (b := 0) hα hβ
    (by simpa only [zpow_one] using hsum) (by simpa only [zpow_one] using hprod)
  intro n
  have hn := hrec n
  simp only [one_mul, add_zero] at hn
  simpa only [rankOneClosedForm_apply] using hn

/-! ### Closed forms for `k = 2` (`main.tex:150-177`) -/

private theorem sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem one_add_sqrt_two_ne_zero : 1 + Real.sqrt 2 ≠ 0 := by
  have h : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem one_sub_sqrt_two_ne_zero : 1 - Real.sqrt 2 ≠ 0 := by
  intro h
  have hsq : Real.sqrt 2 ^ 2 = 1 ^ 2 := by linear_combination (1 + Real.sqrt 2) * (-h)
  linarith [sq_sqrt_two]

/-- Radical identity `3 + 2 \sqrt{2} = (1 + \sqrt{2})^2` (`main.tex:155`). -/
theorem three_add_two_sqrt_two_eq :
    3 + 2 * Real.sqrt 2 = (1 + Real.sqrt 2) ^ 2 := by
  linear_combination -sq_sqrt_two

/-- Radical identity `3 - 2 \sqrt{2} = (1 - \sqrt{2})^2` (`main.tex:155`). -/
theorem three_sub_two_sqrt_two_eq :
    3 - 2 * Real.sqrt 2 = (1 - Real.sqrt 2) ^ 2 := by
  linear_combination -sq_sqrt_two

/-- Radical identity `17 + 12 \sqrt{2} = (1 + \sqrt{2})^4` (`main.tex:169`). -/
theorem seventeen_add_twelve_sqrt_two_eq :
    17 + 12 * Real.sqrt 2 = (1 + Real.sqrt 2) ^ 4 := by
  linear_combination -(Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 8) * sq_sqrt_two

/-- Radical identity `17 - 12 \sqrt{2} = (1 - \sqrt{2})^4` (`main.tex:169`). -/
theorem seventeen_sub_twelve_sqrt_two_eq :
    17 - 12 * Real.sqrt 2 = (1 - Real.sqrt 2) ^ 4 := by
  linear_combination -(Real.sqrt 2 ^ 2 - 4 * Real.sqrt 2 + 8) * sq_sqrt_two

/-- First homogeneous coefficient `A = (2 + \sqrt{2}) / 8` for `k = 2` (`main.tex:156`). -/
theorem rankOneConstA_k2 :
    rankOneConstA (3 + 2 * Real.sqrt 2) (3 - 2 * Real.sqrt 2) = (2 + Real.sqrt 2) / 8 := by
  have hne : (3 + 2 * Real.sqrt 2) - (3 - 2 * Real.sqrt 2) ≠ 0 := by
    have h : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  rw [rankOneConstA_def]; field_simp [hne]
  linear_combination 24 * sq_sqrt_two

/-- Second homogeneous coefficient `B = (2 - \sqrt{2}) / 8` for `k = 2` (`main.tex:156`). -/
theorem rankOneConstB_k2 :
    rankOneConstB (3 + 2 * Real.sqrt 2) (3 - 2 * Real.sqrt 2) = (2 - Real.sqrt 2) / 8 := by
  have hne : (3 + 2 * Real.sqrt 2) - (3 - 2 * Real.sqrt 2) ≠ 0 := by
    have h : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  rw [rankOneConstB_def]; field_simp [hne]
  linear_combination -24 * sq_sqrt_two

/-- Closed-form sequence for `t_n` when `k = 2` (`main.tex:159`). -/
@[expose] noncomputable def k2_t (n : ℤ) : ℝ :=
  (1 / 8) * ((2 + Real.sqrt 2) * (1 + Real.sqrt 2) ^ (2 * n) +
    (2 - Real.sqrt 2) * (1 - Real.sqrt 2) ^ (2 * n)) - 1 / 2

/-- Evaluation lemma for `k2_t`. -/
@[simp]
theorem k2_t_apply (n : ℤ) :
    k2_t n = (1 / 8) * ((2 + Real.sqrt 2) * (1 + Real.sqrt 2) ^ (2 * n) +
      (2 - Real.sqrt 2) * (1 - Real.sqrt 2) ^ (2 * n)) - 1 / 2 := rfl

/-- Closed-form sequence for `\xi_n` when `k = 2` (`main.tex:166`). -/
@[expose] noncomputable def k2_xi (n : ℤ) : ℝ :=
  (1 / 4) * ((1 + Real.sqrt 2) ^ (2 * n + 1) + (1 - Real.sqrt 2) ^ (2 * n + 1)) - 1 / 2

/-- Evaluation lemma for `k2_xi`. -/
@[simp]
theorem k2_xi_apply (n : ℤ) :
    k2_xi n = (1 / 4) * ((1 + Real.sqrt 2) ^ (2 * n + 1) +
      (1 - Real.sqrt 2) ^ (2 * n + 1)) - 1 / 2 := rfl

/-- Closed-form sequence for `T_{t_n}` when `k = 2` (`main.tex:171`). -/
@[expose] noncomputable def k2_Tt (n : ℤ) : ℝ :=
  (1 / 64) * ((1 + Real.sqrt 2) ^ (4 * n + 2) + (1 - Real.sqrt 2) ^ (4 * n + 2)) - 3 / 32

/-- Evaluation lemma for `k2_Tt`. -/
@[simp]
theorem k2_Tt_apply (n : ℤ) :
    k2_Tt n = (1 / 64) * ((1 + Real.sqrt 2) ^ (4 * n + 2) +
      (1 - Real.sqrt 2) ^ (4 * n + 2)) - 3 / 32 := rfl

/-- Closed-form sequence for `T_{\xi_n}` when `k = 2` (`main.tex:175`). -/
@[expose] noncomputable def k2_Txi (n : ℤ) : ℝ :=
  (1 / 32) * ((1 + Real.sqrt 2) ^ (4 * n + 2) + (1 - Real.sqrt 2) ^ (4 * n + 2)) - 3 / 16

/-- Evaluation lemma for `k2_Txi`. -/
@[simp]
theorem k2_Txi_apply (n : ℤ) :
    k2_Txi n = (1 / 32) * ((1 + Real.sqrt 2) ^ (4 * n + 2) +
      (1 - Real.sqrt 2) ^ (4 * n + 2)) - 3 / 16 := rfl

/-- Specialization of `rankOneClosedForm` at `\alpha = 3 + 2\sqrt{2}`, `\beta = 3 - 2\sqrt{2}`
equals `k2_t` (`main.tex:155-159`). -/
theorem rankOneClosedForm_k2 (n : ℤ) :
    rankOneClosedForm (3 + 2 * Real.sqrt 2) (3 - 2 * Real.sqrt 2) n = k2_t n := by
  rw [rankOneClosedForm_apply, rankOneConstA_k2, rankOneConstB_k2,
    three_add_two_sqrt_two_eq, three_sub_two_sqrt_two_eq, k2_t_apply]
  have hp1 : ((1 + Real.sqrt 2) ^ 2) ^ n = (1 + Real.sqrt 2) ^ (2 * n) := by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  have hp2 : ((1 - Real.sqrt 2) ^ 2) ^ n = (1 - Real.sqrt 2) ^ (2 * n) := by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  rw [hp1, hp2]; ring

private theorem k2_roots_zpow_sum :
    (1 + Real.sqrt 2) ^ (2 : ℤ) + (1 - Real.sqrt 2) ^ (2 : ℤ) = 2 * (2 + 1) := by
  norm_cast; linear_combination 2 * sq_sqrt_two

private theorem k2_roots_zpow_prod :
    (1 + Real.sqrt 2) ^ (2 : ℤ) * (1 - Real.sqrt 2) ^ (2 : ℤ) = 1 := by
  norm_cast; linear_combination Real.sqrt 2 ^ 2 * sq_sqrt_two

/-- `k2_t` satisfies the rank-`1` recurrence (``) with `\kappa = 2`
(`main.tex:159`). -/
theorem k2_t_isRankRecurrence : IsRankRecurrence 1 2 k2_t := by
  have hrec := linearComb_zpow_isRankRecurrence
    (c₁ := (1 / 8) * (2 + Real.sqrt 2)) (c₂ := (1 / 8) * (2 - Real.sqrt 2))
    (a := 2) (b := 0) one_add_sqrt_two_ne_zero one_sub_sqrt_two_ne_zero
    k2_roots_zpow_sum k2_roots_zpow_prod
  intro n
  have hn := hrec n
  simp only [add_zero] at hn
  simp only [k2_t_apply]
  linarith

/-- Initial value `k2_t 0 = 0` (`main.tex:153`). -/
theorem k2_t_zero : k2_t 0 = 0 := by
  simp only [k2_t_apply, mul_zero, zpow_zero]; ring

/-- Initial value `k2_t 1 = 2` (`main.tex:153`). -/
theorem k2_t_one : k2_t 1 = 2 := by
  simp only [k2_t_apply, mul_one]; norm_cast; linear_combination sq_sqrt_two

/-- Initial value `k2_t (-1) = 0` (`main.tex:146`). -/
theorem k2_t_neg_one : k2_t (-1) = 0 := by
  have h := k2_t_isRankRecurrence 1
  have h12 : (1 : ℤ) - 2 * 1 = -1 := by norm_num
  simp only [Nat.cast_one, sub_self, k2_t_one, k2_t_zero] at h
  rw [h12] at h; linarith

/-- `k2_xi` satisfies the rank-`1` recurrence (``) with `\kappa = 2`
(`main.tex:166`). -/
theorem k2_xi_isRankRecurrence : IsRankRecurrence 1 2 k2_xi := by
  have hrec := linearComb_zpow_isRankRecurrence
    (c₁ := 1 / 4) (c₂ := 1 / 4) (a := 2) (b := 1)
    one_add_sqrt_two_ne_zero one_sub_sqrt_two_ne_zero k2_roots_zpow_sum k2_roots_zpow_prod
  intro n
  have hn := hrec n
  simp only [k2_xi_apply]; linarith

/-- Initial value `k2_xi 0 = 0` (`main.tex:166`). -/
theorem k2_xi_zero : k2_xi 0 = 0 := by
  simp only [k2_xi_apply, mul_zero, zero_add, zpow_one]; ring

/-- Initial value `k2_xi 1 = 3` (`main.tex:166`). -/
theorem k2_xi_one : k2_xi 1 = 3 := by
  simp only [k2_xi_apply, show (2 : ℤ) * 1 + 1 = 3 by norm_num]
  norm_cast; linear_combination (3 / 2 : ℝ) * sq_sqrt_two

/-- Initial value `k2_xi (-1) = -1` (`main.tex:166`). -/
theorem k2_xi_neg_one : k2_xi (-1) = -1 := by
  have h := k2_xi_isRankRecurrence 1
  have h12 : (1 : ℤ) - 2 * 1 = -1 := by norm_num
  simp only [Nat.cast_one, sub_self, k2_xi_one, k2_xi_zero] at h
  rw [h12] at h; linarith

private theorem k2_zpow_2n_prod (n : ℤ) :
    (1 + Real.sqrt 2) ^ (2 * n) * (1 - Real.sqrt 2) ^ (2 * n) = 1 := by
  rw [← mul_zpow,
    show (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 by linear_combination -sq_sqrt_two,
    zpow_mul]
  norm_cast; simp

private theorem k2_zpow_2n_add_one_prod (n : ℤ) :
    (1 + Real.sqrt 2) ^ (2 * n + 1) * (1 - Real.sqrt 2) ^ (2 * n + 1) = -1 := by
  rw [zpow_add₀ one_add_sqrt_two_ne_zero, zpow_add₀ one_sub_sqrt_two_ne_zero, zpow_one, zpow_one]
  calc
    (1 + Real.sqrt 2) ^ (2 * n) * (1 + Real.sqrt 2) *
        ((1 - Real.sqrt 2) ^ (2 * n) * (1 - Real.sqrt 2))
      = ((1 + Real.sqrt 2) ^ (2 * n) * (1 - Real.sqrt 2) ^ (2 * n)) *
          ((1 + Real.sqrt 2) * (1 - Real.sqrt 2)) := by ring
    _ = 1 * (-1) := by rw [k2_zpow_2n_prod]; linear_combination -sq_sqrt_two
    _ = -1 := by ring

/-- Verification that `k2_Tt n = triangularReal (k2_t n)` for all `n : ℤ` (`main.tex:171`). -/
theorem k2_Tt_eq_triangularReal (n : ℤ) :
    k2_Tt n = triangularReal (k2_t n) := by
  rw [k2_Tt_apply, triangularReal_def, k2_t_apply]
  set X : ℝ := (1 + Real.sqrt 2) ^ (2 * n)
  set Y : ℝ := (1 - Real.sqrt 2) ^ (2 * n)
  have hX2 : (1 + Real.sqrt 2) ^ (4 * n + 2) = (3 + 2 * Real.sqrt 2) * X ^ 2 := by
    rw [show (4 : ℤ) * n + 2 = 2 + (2 * n) * 2 by ring,
      zpow_add₀ one_add_sqrt_two_ne_zero, zpow_mul]
    norm_cast; rw [← three_add_two_sqrt_two_eq]
  have hY2 : (1 - Real.sqrt 2) ^ (4 * n + 2) = (3 - 2 * Real.sqrt 2) * Y ^ 2 := by
    rw [show (4 : ℤ) * n + 2 = 2 + (2 * n) * 2 by ring,
      zpow_add₀ one_sub_sqrt_two_ne_zero, zpow_mul]
    norm_cast; rw [← three_sub_two_sqrt_two_eq]
  rw [hX2, hY2]
  have hXY : X * Y = 1 := k2_zpow_2n_prod n
  linear_combination
    (-(1 / 128 : ℝ) * (X ^ 2 + Y ^ 2) + (1 / 64 : ℝ) * X * Y) * sq_sqrt_two -
      (1 / 32 : ℝ) * hXY

/-- `k2_Tt` satisfies the induced triangular recurrence (``) with `\kappa = 2`,
`\gamma = 0`, `C = 1` (`main.tex:168-171`). -/
theorem k2_Tt_isTriangularRecurrence : IsTriangularRecurrence 1 2 0 1 k2_Tt := by
  have h := triangularReal_isTriangularRecurrence_rankOne k2_t_isRankRecurrence k2_t_zero
    (by rw [k2_t_zero, k2_t_one]; norm_num) (by rw [k2_t_zero, zero_mul])
  intro n
  have hn := h n
  simp only [k2_Tt_eq_triangularReal] at hn ⊢; exact hn

/-- Verification that `k2_Txi n = triangularReal (k2_xi n)` for all `n : ℤ` (`main.tex:175`). -/
theorem k2_Txi_eq_triangularReal (n : ℤ) :
    k2_Txi n = triangularReal (k2_xi n) := by
  rw [k2_Txi_apply, triangularReal_def, k2_xi_apply]
  set U : ℝ := (1 + Real.sqrt 2) ^ (2 * n + 1)
  set V : ℝ := (1 - Real.sqrt 2) ^ (2 * n + 1)
  have hU2 : (1 + Real.sqrt 2) ^ (4 * n + 2) = U ^ 2 := by
    rw [show (4 : ℤ) * n + 2 = (2 * n + 1) * 2 by ring, zpow_mul]; norm_cast
  have hV2 : (1 - Real.sqrt 2) ^ (4 * n + 2) = V ^ 2 := by
    rw [show (4 : ℤ) * n + 2 = (2 * n + 1) * 2 by ring, zpow_mul]; norm_cast
  rw [hU2, hV2]
  have hUV : U * V = -1 := k2_zpow_2n_add_one_prod n
  linear_combination -(1 / 16 : ℝ) * hUV

/-- Closed-form verification of `T_{\xi_n} = 2 T_{t_n}` (``) for `k = 2`
(`main.tex:171, 175`). -/
theorem k2_Txi_eq_two_mul_k2_Tt (n : ℤ) :
    k2_Txi n = 2 * k2_Tt n := by
  rw [k2_Txi_apply, k2_Tt_apply]; ring

/-- `k2_Txi` satisfies the induced triangular recurrence (``) with `\kappa = 2`,
`\gamma = 0`, `C = 2` (`main.tex:173-175`). -/
theorem k2_Txi_isTriangularRecurrence : IsTriangularRecurrence 1 2 0 2 k2_Txi := by
  have h := k2_Tt_isTriangularRecurrence.smul 2
  intro n
  have hn := h n
  simp only [k2_Txi_eq_two_mul_k2_Tt]; exact hn

/-! ### Closed forms for `k = 3` (`main.tex:179-204`) -/

private theorem sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private theorem two_add_sqrt_three_ne_zero : 2 + Real.sqrt 3 ≠ 0 := by
  have h : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem two_sub_sqrt_three_ne_zero : 2 - Real.sqrt 3 ≠ 0 := by
  intro h
  have hsq : Real.sqrt 3 ^ 2 = 2 ^ 2 := by linear_combination (2 + Real.sqrt 3) * (-h)
  linarith [sq_sqrt_three]

/-- Radical identity `7 + 4 \sqrt{3} = (2 + \sqrt{3})^2` (`main.tex:196`). -/
theorem seven_add_four_sqrt_three_eq :
    7 + 4 * Real.sqrt 3 = (2 + Real.sqrt 3) ^ 2 := by
  linear_combination -sq_sqrt_three

/-- Radical identity `7 - 4 \sqrt{3} = (2 - \sqrt{3})^2` (`main.tex:196`). -/
theorem seven_sub_four_sqrt_three_eq :
    7 - 4 * Real.sqrt 3 = (2 - Real.sqrt 3) ^ 2 := by
  linear_combination -sq_sqrt_three

/-- First homogeneous coefficient `A = (3 + \sqrt{3}) / 12` for `k = 3` (`main.tex:184`). -/
theorem rankOneConstA_k3 :
    rankOneConstA (2 + Real.sqrt 3) (2 - Real.sqrt 3) = (3 + Real.sqrt 3) / 12 := by
  have hne : (2 + Real.sqrt 3) - (2 - Real.sqrt 3) ≠ 0 := by
    have h : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); linarith
  rw [rankOneConstA_def]; field_simp [hne]
  linear_combination 8 * sq_sqrt_three

/-- Second homogeneous coefficient `B = (3 - \sqrt{3}) / 12` for `k = 3` (`main.tex:184`). -/
theorem rankOneConstB_k3 :
    rankOneConstB (2 + Real.sqrt 3) (2 - Real.sqrt 3) = (3 - Real.sqrt 3) / 12 := by
  have hne : (2 + Real.sqrt 3) - (2 - Real.sqrt 3) ≠ 0 := by
    have h : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); linarith
  rw [rankOneConstB_def]; field_simp [hne]
  linear_combination -8 * sq_sqrt_three

/-- Closed-form sequence for `t_n` when `k = 3` (`main.tex:187`). -/
@[expose] noncomputable def k3_t (n : ℤ) : ℝ :=
  (1 / 12) * ((3 + Real.sqrt 3) * (2 + Real.sqrt 3) ^ n +
    (3 - Real.sqrt 3) * (2 - Real.sqrt 3) ^ n) - 1 / 2

/-- Evaluation lemma for `k3_t`. -/
@[simp]
theorem k3_t_apply (n : ℤ) :
    k3_t n = (1 / 12) * ((3 + Real.sqrt 3) * (2 + Real.sqrt 3) ^ n +
      (3 - Real.sqrt 3) * (2 - Real.sqrt 3) ^ n) - 1 / 2 := rfl

/-- Closed-form sequence for `\xi_n` when `k = 3` (`main.tex:193`). -/
@[expose] noncomputable def k3_xi (n : ℤ) : ℝ :=
  (1 / 4) * ((1 + Real.sqrt 3) * (2 + Real.sqrt 3) ^ n +
    (1 - Real.sqrt 3) * (2 - Real.sqrt 3) ^ n) - 1 / 2

/-- Evaluation lemma for `k3_xi`. -/
@[simp]
theorem k3_xi_apply (n : ℤ) :
    k3_xi n = (1 / 4) * ((1 + Real.sqrt 3) * (2 + Real.sqrt 3) ^ n +
      (1 - Real.sqrt 3) * (2 - Real.sqrt 3) ^ n) - 1 / 2 := rfl

/-- Closed-form sequence for `T_{t_n}` when `k = 3` (`main.tex:198`). -/
@[expose] noncomputable def k3_Tt (n : ℤ) : ℝ :=
  (1 / 48) * ((2 + Real.sqrt 3) ^ (2 * n + 1) + (2 - Real.sqrt 3) ^ (2 * n + 1)) - 1 / 12

/-- Evaluation lemma for `k3_Tt`. -/
@[simp]
theorem k3_Tt_apply (n : ℤ) :
    k3_Tt n = (1 / 48) * ((2 + Real.sqrt 3) ^ (2 * n + 1) +
      (2 - Real.sqrt 3) ^ (2 * n + 1)) - 1 / 12 := rfl

/-- Closed-form sequence for `T_{\xi_n}` when `k = 3` (`main.tex:202`). -/
@[expose] noncomputable def k3_Txi (n : ℤ) : ℝ :=
  (1 / 16) * ((2 + Real.sqrt 3) ^ (2 * n + 1) + (2 - Real.sqrt 3) ^ (2 * n + 1)) - 1 / 4

/-- Evaluation lemma for `k3_Txi`. -/
@[simp]
theorem k3_Txi_apply (n : ℤ) :
    k3_Txi n = (1 / 16) * ((2 + Real.sqrt 3) ^ (2 * n + 1) +
      (2 - Real.sqrt 3) ^ (2 * n + 1)) - 1 / 4 := rfl

/-- Specialization of `rankOneClosedForm` at `\alpha = 2 + \sqrt{3}`, `\beta = 2 - \sqrt{3}`
equals `k3_t` (`main.tex:182-187`). -/
theorem rankOneClosedForm_k3 (n : ℤ) :
    rankOneClosedForm (2 + Real.sqrt 3) (2 - Real.sqrt 3) n = k3_t n := by
  rw [rankOneClosedForm_apply, rankOneConstA_k3, rankOneConstB_k3, k3_t_apply]; ring

private theorem k3_roots_zpow_sum :
    (2 + Real.sqrt 3) ^ (1 : ℤ) + (2 - Real.sqrt 3) ^ (1 : ℤ) = 2 * (1 + 1) := by
  simp only [zpow_one]; ring

private theorem k3_roots_zpow_prod :
    (2 + Real.sqrt 3) ^ (1 : ℤ) * (2 - Real.sqrt 3) ^ (1 : ℤ) = 1 := by
  simp only [zpow_one]; linear_combination -sq_sqrt_three

/-- `k3_t` satisfies the rank-`1` recurrence (``) with `\kappa = 1`
(`main.tex:187`). -/
theorem k3_t_isRankRecurrence : IsRankRecurrence 1 1 k3_t := by
  have hrec := linearComb_zpow_isRankRecurrence
    (c₁ := (1 / 12) * (3 + Real.sqrt 3)) (c₂ := (1 / 12) * (3 - Real.sqrt 3))
    (a := 1) (b := 0) two_add_sqrt_three_ne_zero two_sub_sqrt_three_ne_zero
    k3_roots_zpow_sum k3_roots_zpow_prod
  intro n
  have hn := hrec n
  simp only [one_mul, add_zero] at hn
  simp only [k3_t_apply]; linarith

/-- Initial value `k3_t 0 = 0` (`main.tex:181`). -/
theorem k3_t_zero : k3_t 0 = 0 := by
  simp only [k3_t_apply, zpow_zero]; ring

/-- Initial value `k3_t 1 = 1` (`main.tex:181`). -/
theorem k3_t_one : k3_t 1 = 1 := by
  simp only [k3_t_apply, zpow_one]; linear_combination (1 / 6 : ℝ) * sq_sqrt_three

/-- Initial value `k3_t (-1) = 0` (`main.tex:146`). -/
theorem k3_t_neg_one : k3_t (-1) = 0 := by
  have h := k3_t_isRankRecurrence 1
  have h12 : (1 : ℤ) - 2 * 1 = -1 := by norm_num
  simp only [Nat.cast_one, sub_self, k3_t_one, k3_t_zero] at h
  rw [h12] at h; linarith

/-- `k3_xi` satisfies the rank-`1` recurrence (``) with `\kappa = 1`
(`main.tex:193`). -/
theorem k3_xi_isRankRecurrence : IsRankRecurrence 1 1 k3_xi := by
  have hrec := linearComb_zpow_isRankRecurrence
    (c₁ := (1 / 4) * (1 + Real.sqrt 3)) (c₂ := (1 / 4) * (1 - Real.sqrt 3))
    (a := 1) (b := 0) two_add_sqrt_three_ne_zero two_sub_sqrt_three_ne_zero
    k3_roots_zpow_sum k3_roots_zpow_prod
  intro n
  have hn := hrec n
  simp only [one_mul, add_zero] at hn
  simp only [k3_xi_apply]; linarith

/-- Initial value `k3_xi 0 = 0` (`main.tex:193`). -/
theorem k3_xi_zero : k3_xi 0 = 0 := by
  simp only [k3_xi_apply, zpow_zero]; ring

/-- Initial value `k3_xi 1 = 2` (`main.tex:193`). -/
theorem k3_xi_one : k3_xi 1 = 2 := by
  simp only [k3_xi_apply, zpow_one]; linear_combination (1 / 2 : ℝ) * sq_sqrt_three

/-- Initial value `k3_xi (-1) = -1` (`main.tex:193`). -/
theorem k3_xi_neg_one : k3_xi (-1) = -1 := by
  have h := k3_xi_isRankRecurrence 1
  have h12 : (1 : ℤ) - 2 * 1 = -1 := by norm_num
  simp only [Nat.cast_one, sub_self, k3_xi_one, k3_xi_zero] at h
  rw [h12] at h; linarith

private theorem k3_zpow_n_prod (n : ℤ) :
    (2 + Real.sqrt 3) ^ n * (2 - Real.sqrt 3) ^ n = 1 := by
  rw [← mul_zpow,
    show (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 by linear_combination -sq_sqrt_three,
    one_zpow]

/-- Verification that `k3_Tt n = triangularReal (k3_t n)` for all `n : ℤ` (`main.tex:198`). -/
theorem k3_Tt_eq_triangularReal (n : ℤ) :
    k3_Tt n = triangularReal (k3_t n) := by
  rw [k3_Tt_apply, triangularReal_def, k3_t_apply]
  set X : ℝ := (2 + Real.sqrt 3) ^ n
  set Y : ℝ := (2 - Real.sqrt 3) ^ n
  have hX2 : (2 + Real.sqrt 3) ^ (2 * n + 1) = (2 + Real.sqrt 3) * X ^ 2 := by
    rw [show (2 : ℤ) * n + 1 = 1 + n * 2 by ring,
      zpow_add₀ two_add_sqrt_three_ne_zero, zpow_one, zpow_mul]; norm_cast
  have hY2 : (2 - Real.sqrt 3) ^ (2 * n + 1) = (2 - Real.sqrt 3) * Y ^ 2 := by
    rw [show (2 : ℤ) * n + 1 = 1 + n * 2 by ring,
      zpow_add₀ two_sub_sqrt_three_ne_zero, zpow_one, zpow_mul]; norm_cast
  rw [hX2, hY2]
  have hXY : X * Y = 1 := k3_zpow_n_prod n
  linear_combination
    (-(1 / 288 : ℝ) * (X ^ 2 + Y ^ 2) + (1 / 144 : ℝ) * X * Y) * sq_sqrt_three -
      (1 / 24 : ℝ) * hXY

/-- `k3_Tt` satisfies the induced triangular recurrence (``) with `\kappa = 1`,
`\gamma = 0`, `C = 1` (`main.tex:195-198`). -/
theorem k3_Tt_isTriangularRecurrence : IsTriangularRecurrence 1 1 0 1 k3_Tt := by
  have h := triangularReal_isTriangularRecurrence_rankOne k3_t_isRankRecurrence k3_t_zero
    (by rw [k3_t_zero, k3_t_one]; norm_num) (by rw [k3_t_zero, zero_mul])
  intro n
  have hn := h n
  simp only [k3_Tt_eq_triangularReal] at hn ⊢; exact hn

/-- Verification that `k3_Txi n = triangularReal (k3_xi n)` for all `n : ℤ` (`main.tex:202`). -/
theorem k3_Txi_eq_triangularReal (n : ℤ) :
    k3_Txi n = triangularReal (k3_xi n) := by
  rw [k3_Txi_apply, triangularReal_def, k3_xi_apply]
  set X : ℝ := (2 + Real.sqrt 3) ^ n
  set Y : ℝ := (2 - Real.sqrt 3) ^ n
  have hX2 : (2 + Real.sqrt 3) ^ (2 * n + 1) = (2 + Real.sqrt 3) * X ^ 2 := by
    rw [show (2 : ℤ) * n + 1 = 1 + n * 2 by ring,
      zpow_add₀ two_add_sqrt_three_ne_zero, zpow_one, zpow_mul]; norm_cast
  have hY2 : (2 - Real.sqrt 3) ^ (2 * n + 1) = (2 - Real.sqrt 3) * Y ^ 2 := by
    rw [show (2 : ℤ) * n + 1 = 1 + n * 2 by ring,
      zpow_add₀ two_sub_sqrt_three_ne_zero, zpow_one, zpow_mul]; norm_cast
  rw [hX2, hY2]
  have hXY : X * Y = 1 := k3_zpow_n_prod n
  linear_combination
    -(1 / 32 : ℝ) * (X ^ 2 + Y ^ 2 - 2 * X * Y) * sq_sqrt_three + (1 / 8 : ℝ) * hXY

/-- Closed-form verification of `T_{\xi_n} = 3 T_{t_n}` (``) for `k = 3`
(`main.tex:198, 202`). -/
theorem k3_Txi_eq_three_mul_k3_Tt (n : ℤ) :
    k3_Txi n = 3 * k3_Tt n := by
  rw [k3_Txi_apply, k3_Tt_apply]; ring

/-- `k3_Txi` satisfies the induced triangular recurrence (``) with `\kappa = 1`,
`\gamma = 0`, `C = 3` (`main.tex:200-202`). -/
theorem k3_Txi_isTriangularRecurrence : IsTriangularRecurrence 1 1 0 3 k3_Txi := by
  have h := k3_Tt_isTriangularRecurrence.smul 3
  intro n
  have hn := h n
  simp only [k3_Txi_eq_three_mul_k3_Tt]; exact hn

end Papers.arxiv_2102_12392
