module

/-
Source paper attribution (adapted work):
- Title: Bi-seasonal discrete time risk model with income rate two
- Authors: Alina Alencenovič, Andrius Grigutis
- Source: arXiv:2104.14771 (v1), https://arxiv.org/abs/2104.14771
  DOI: https://doi.org/10.1080/03610926.2022.2026962
- Copyright © 2021 Alina Alencenovič, Andrius Grigutis. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2104_14771.UltimateCore

/-!
# Scalar Survival Systems and Closed-Form Initial Values (`s_0 = s_1 = 0`)

This module formalizes the scalar linear equations and closed-form initial-value formulas for the
ultimate-time survival probability $\varphi(u)$ of the bi-seasonal discrete-time risk model with
income rate $\kappa = 2$ when $s_0 = s_1 = 0$:

1. **Positive mass at two ($s_0 = s_1 = 0, s_2 > 0$)**: recurrent scalar sequences
   $(\hat{\alpha}_n, \hat{\delta}_n)$ under scenarios `s.1`–`s.2` and
   $(\tilde{\alpha}_n, \tilde{\delta}_n)$ under scenario `s.3`, linear representations of
   $\varphi(n)$ and $\varphi(n + 1) - \varphi(n)$, the remaining-values recurrence for $u \ge 2$,
   and strict alternating monotonicity implying $\hat{\alpha}_{n+1} - \hat{\alpha}_n \ne 0$ and
   $\tilde{\alpha}_{n+1} - \tilde{\alpha}_n \ne 0$.
2. **Positive mass at three ($s_0 = s_1 = s_2 = 0, s_3 > 0$)**: exact closed-form initial survival
   probabilities under scenarios `v.1`–`v.4` and the remaining-values recurrence for $u \ge 2$.

## Main declarations

- `Papers.arxiv_2104_14771.biseasonalAlphaHat`,
  `Papers.arxiv_2104_14771.biseasonalDeltaHat`,
  `Papers.arxiv_2104_14771.biseasonalAlphaTilde`,
  `Papers.arxiv_2104_14771.biseasonalDeltaTilde`: recurrent
  scalar coefficient sequences for $s_0 = s_1 = 0, s_2 > 0$.
- `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_of_two_le_of_pos_two`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_one_eq_hat`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_eq_linear_hat`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_sub_eq_hat`,
  `Papers.arxiv_2104_14771.IsScenarioS3.biseasonalSurvivalProb_two_zero`,
  `Papers.arxiv_2104_14771.IsScenarioS3.biseasonalSurvivalProb_two_eq_linear_tilde`,
  `Papers.arxiv_2104_14771.IsScenarioS3.biseasonalSurvivalProb_two_sub_eq_tilde`,
  `Papers.arxiv_2104_14771.biseasonalAlphaHat_succ_sub_ne_zero`,
  `Papers.arxiv_2104_14771.IsScenarioS3.biseasonalAlphaTilde_succ_sub_ne_zero`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_T_1x1`, and
  `IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_two_le_of_pos_two`
  (in `Papers.arxiv_2104_14771`):
  scalar survival representations, recurrence, and non-vanishing differences for $s_2 > 0$.
- `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_of_two_le_of_pos_three`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_zero_of_v2_or_v4`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_zero_eq_four_sub_of_v2_or_v4`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_one_of_v2_or_v4`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_one_eq_div_conv_sub_of_v2_or_v4`,
  `Papers.arxiv_2104_14771.IsScenarioV1.biseasonalSurvivalProb_two_zero`,
  `Papers.arxiv_2104_14771.IsScenarioV1.biseasonalSurvivalProb_two_one`,
  `Papers.arxiv_2104_14771.IsScenarioV3.biseasonalSurvivalProb_two_zero`,
  `Papers.arxiv_2104_14771.IsScenarioV3.biseasonalSurvivalProb_two_one`,
  `Papers.arxiv_2104_14771.IsScenarioV3.biseasonalSurvivalProb_two_two`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_T_0x0`, and
  `IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_two_le_of_pos_three`
  (in `Papers.arxiv_2104_14771`):
  closed-form initial values and remaining-values recurrence for $s_0 = s_1 = s_2 = 0, s_3 > 0$.
- `Papers.arxiv_2104_14771.exists_isScenarioS1_T1x1_unbound_sum_ne`,
  `Papers.arxiv_2104_14771.exists_isScenarioV2_biseasonalSurvivalProb_one_ne_printed`:
  counterexamples witnessing two typographical discrepancies in `arXiv:2104.14771v1`.

## Source correspondence

Anchored to
`Bi-seasonal_discrete_time_risk_model_with_income_rate_two.tex`
(`arXiv:2104.14771v1`):
- Recurrent sequences $\hat{\alpha}_n, \hat{\delta}_n, \tilde{\alpha}_n, \tilde{\delta}_n$ and
  Remark 5 (lines 387–414, 682–690):
  `Papers.arxiv_2104_14771.biseasonalAlphaHat`,
  `Papers.arxiv_2104_14771.biseasonalDeltaHat`,
  `Papers.arxiv_2104_14771.biseasonalAlphaTilde`,
  `Papers.arxiv_2104_14771.biseasonalDeltaTilde`,
  `Papers.arxiv_2104_14771.IsScenarioS1.biseasonalAlphaHat_one`,
  `Papers.arxiv_2104_14771.IsScenarioS2.biseasonalAlphaHat_one`,
  `Papers.arxiv_2104_14771.IsScenarioS1.biseasonalAlphaHat_of_two_le`,
  `Papers.arxiv_2104_14771.IsScenarioS2.biseasonalAlphaHat_of_two_le`.
- Scalar survival system Theorem 4, Eqs. (10)–(11), Eq. (16), Eq. (19), and alternating bounds
  (lines 416–435, 615–740):
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_T_1x1`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_sub_eq_hat`,
  `Papers.arxiv_2104_14771.IsScenarioS3.biseasonalSurvivalProb_two_sub_eq_tilde`,
  `Papers.arxiv_2104_14771.biseasonalAlphaHat_succ_sub_ne_zero`,
  `Papers.arxiv_2104_14771.IsScenarioS3.biseasonalAlphaTilde_succ_sub_ne_zero`.
- Closed-form initial values Theorem 5 (lines 466–482, 745–796):
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_T_0x0`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_zero_of_v2_or_v4`,
  `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_one_of_v2_or_v4`,
  `Papers.arxiv_2104_14771.IsScenarioV1.biseasonalSurvivalProb_two_one`,
  `Papers.arxiv_2104_14771.IsScenarioV3.biseasonalSurvivalProb_two_two`.

## Formalization notes

1. In `arXiv:2104.14771v1`, Section 2, line 432 (Theorem 4), the remaining-values recurrence
   for $\varphi(u)$ (`u \ge 2`) prints $\sum_{k=1}^{n-1} \varphi(k) s_{u+2-k}$ with an unbound
   upper summation limit $n - 1$; the intended upper limit is $u - 1$ (matching Section 3,
   line 649), proved in
   `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_of_two_le_of_pos_two` and
   witnessed at $u = 3, n = 2$ in
   `Papers.arxiv_2104_14771.exists_isScenarioS1_T1x1_unbound_sum_ne`.
2. In `arXiv:2104.14771v1`, Section 2, line 472 (Theorem 5), under scenarios `v.2` or `v.4`,
   $\varphi(1)$ is printed as $\varphi(0) / (x_1 y_0 + x_0 y_3)$ (whose denominator vanishes under
   `v.2`); Section 3, line 748 derives $\varphi(1) = \varphi(0) / (s_3 - x_3 y_0 - x_2 y_1) =
   \varphi(0) / (x_1 y_2 + x_0 y_3)$ (proved in
   `Papers.arxiv_2104_14771.biseasonalSurvivalProb_two_one_of_v2_or_v4` and witnessed in
   `Papers.arxiv_2104_14771.exists_isScenarioV2_biseasonalSurvivalProb_one_ne_printed`). Since
   $y_1 = 0$ under `v.2` and `v.4`, line 471 also simplifies to $\varphi(0) = 4 - \mathbb{E}S$.
-/

public section

namespace Papers.arxiv_2104_14771

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Part 1: Recurrent sequences for $s_0 = s_1 = 0, s_2 > 0$ -/

/-- Recurrent coefficient sequence $\hat{\alpha}_n$ under scenarios `s.1` and `s.2`
($s_0 = s_1 = 0, s_2 > 0$). -/
noncomputable def biseasonalAlphaHat (μX μY : Measure ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -1 / (natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2)
  | n + 2 => (1 / natPMF (μX ∗ μY) 2) * (biseasonalAlphaHat μX μY n -
      ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
        biseasonalAlphaHat μX μY k.1 * natPMF (μX ∗ μY) (n + 4 - k.1) +
      natPMF μX (n + 2) * natPMF μY 1 * biseasonalAlphaHat μX μY 1)
termination_by n => n
decreasing_by · omega
              · have := (Finset.mem_Icc.mp k.2).2; omega
              · omega

/-- At `n = 0`, $\hat{\alpha}_0 = 1$. -/
@[simp, grind =] theorem biseasonalAlphaHat_zero (μX μY : Measure ℕ) :
    biseasonalAlphaHat μX μY 0 = 1 := by simp [biseasonalAlphaHat]

/-- At `n = 1`, $\hat{\alpha}_1 = -1 / (\overline{X}(1) y_1 + s_2)$. -/
@[simp, grind =] theorem biseasonalAlphaHat_one (μX μY : Measure ℕ) :
    biseasonalAlphaHat μX μY 1 = -1 / (natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2) := by
  simp [biseasonalAlphaHat]

/-- Recurrence for $\hat{\alpha}_n$ when `2 ≤ n`. -/
@[simp, grind =] theorem biseasonalAlphaHat_of_two_le (μX μY : Measure ℕ) {n : ℕ} (hn : 2 ≤ n) :
    biseasonalAlphaHat μX μY n = (1 / natPMF (μX ∗ μY) 2) * (biseasonalAlphaHat μX μY (n - 2) -
      ∑ k ∈ Finset.Icc 1 (n - 1), biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (n + 2 - k) +
      natPMF μX n * natPMF μY 1 * biseasonalAlphaHat μX μY 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  conv_lhs => rw [biseasonalAlphaHat]
  rw [Finset.sum_attach (Finset.Icc 1 (m + 1))
    (fun k ↦ biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (m + 4 - k))]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, show m + 2 + 2 = m + 4 by omega]

/-- Recurrent coefficient sequence $\hat{\delta}_n$ under scenarios `s.1` and `s.2`
($s_0 = s_1 = 0, s_2 > 0$). -/
noncomputable def biseasonalDeltaHat (μX μY : Measure ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / (natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2)
  | n + 2 => (1 / natPMF (μX ∗ μY) 2) * (biseasonalDeltaHat μX μY n -
      ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
        biseasonalDeltaHat μX μY k.1 * natPMF (μX ∗ μY) (n + 4 - k.1) +
      natPMF μX (n + 2) * natPMF μY 1 * biseasonalDeltaHat μX μY 1)
termination_by n => n
decreasing_by · omega
              · have := (Finset.mem_Icc.mp k.2).2; omega
              · omega

/-- At `n = 0`, $\hat{\delta}_0 = 0$. -/
@[simp, grind =] theorem biseasonalDeltaHat_zero (μX μY : Measure ℕ) :
    biseasonalDeltaHat μX μY 0 = 0 := by simp [biseasonalDeltaHat]

/-- At `n = 1`, $\hat{\delta}_1 = 1 / (\overline{X}(1) y_1 + s_2)$. -/
@[simp, grind =] theorem biseasonalDeltaHat_one (μX μY : Measure ℕ) :
    biseasonalDeltaHat μX μY 1 = 1 / (natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2) := by
  simp [biseasonalDeltaHat]

/-- Recurrence for $\hat{\delta}_n$ when `2 ≤ n`. -/
@[simp, grind =] theorem biseasonalDeltaHat_of_two_le (μX μY : Measure ℕ) {n : ℕ} (hn : 2 ≤ n) :
    biseasonalDeltaHat μX μY n = (1 / natPMF (μX ∗ μY) 2) * (biseasonalDeltaHat μX μY (n - 2) -
      ∑ k ∈ Finset.Icc 1 (n - 1), biseasonalDeltaHat μX μY k * natPMF (μX ∗ μY) (n + 2 - k) +
      natPMF μX n * natPMF μY 1 * biseasonalDeltaHat μX μY 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  conv_lhs => rw [biseasonalDeltaHat]
  rw [Finset.sum_attach (Finset.Icc 1 (m + 1))
    (fun k ↦ biseasonalDeltaHat μX μY k * natPMF (μX ∗ μY) (m + 4 - k))]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, show m + 2 + 2 = m + 4 by omega]

section HatRemark5
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- Under scenario `s.1`, $\overline{X}(1) y_1 + s_2 = y_1$. -/
theorem IsScenarioS1.natTail_one_mul_add_conv_two (h : IsScenarioS1 μX μY) :
    natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2 = natPMF μY 1 := by
  obtain ⟨hx0, hy0, -, -⟩ := (isScenarioS1_iff μX μY).mp h
  rw [natTail_one μX, natPMF_conv_two μX μY, hx0, hy0]; ring

/-- Under scenario `s.1`, $\hat{\alpha}_1 = -1 / y_1$. -/
theorem IsScenarioS1.biseasonalAlphaHat_one (h : IsScenarioS1 μX μY) :
    biseasonalAlphaHat μX μY 1 = -1 / natPMF μY 1 := by
  rw [Papers.arxiv_2104_14771.biseasonalAlphaHat_one, h.natTail_one_mul_add_conv_two]

/-- Under scenario `s.1`, $\hat{\delta}_1 = 1 / y_1$. -/
theorem IsScenarioS1.biseasonalDeltaHat_one (h : IsScenarioS1 μX μY) :
    biseasonalDeltaHat μX μY 1 = 1 / natPMF μY 1 := by
  rw [Papers.arxiv_2104_14771.biseasonalDeltaHat_one, h.natTail_one_mul_add_conv_two]

/-- Under scenario `s.1`, $\hat{\alpha}_1 = -\hat{\delta}_1$. -/
theorem IsScenarioS1.biseasonalAlphaHat_one_eq_neg_deltaHat_one (h : IsScenarioS1 μX μY) :
    biseasonalAlphaHat μX μY 1 = -biseasonalDeltaHat μX μY 1 := by
  rw [h.biseasonalAlphaHat_one, h.biseasonalDeltaHat_one]; ring

/-- Under scenario `s.1`, for `2 ≤ n`,
$\hat{\alpha}_n = \frac{1}{s_2}(\hat{\alpha}_{n-2} - \sum_{k=1}^{n-1} \hat{\alpha}_k s_{n+2-k}
- x_n)$. -/
theorem IsScenarioS1.biseasonalAlphaHat_of_two_le (h : IsScenarioS1 μX μY) {n : ℕ} (hn : 2 ≤ n) :
    biseasonalAlphaHat μX μY n = (1 / natPMF (μX ∗ μY) 2) * (biseasonalAlphaHat μX μY (n - 2) -
      ∑ k ∈ Finset.Icc 1 (n - 1), biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (n + 2 - k) -
      natPMF μX n) := by
  have hy1 := ((isScenarioS1_iff μX μY).mp h).2.2.2.ne'
  rw [Papers.arxiv_2104_14771.biseasonalAlphaHat_of_two_le μX μY hn, h.biseasonalAlphaHat_one]
  congr 1; field_simp [hy1]; ring

/-- Under scenario `s.2`, $\overline{X}(1) y_1 + s_2 = x_0 y_2$. -/
theorem IsScenarioS2.natTail_one_mul_add_conv_two (h : IsScenarioS2 μX μY) :
    natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2 = natPMF μX 0 * natPMF μY 2 := by
  obtain ⟨-, hy0, hy1, -⟩ := (isScenarioS2_iff μX μY).mp h
  rw [natPMF_conv_two μX μY, hy0, hy1]; ring

/-- Under scenario `s.2`, $\hat{\alpha}_1 = -1 / (x_0 y_2)$. -/
theorem IsScenarioS2.biseasonalAlphaHat_one (h : IsScenarioS2 μX μY) :
    biseasonalAlphaHat μX μY 1 = -1 / (natPMF μX 0 * natPMF μY 2) := by
  rw [Papers.arxiv_2104_14771.biseasonalAlphaHat_one, h.natTail_one_mul_add_conv_two]

/-- Under scenario `s.2`, $\hat{\delta}_1 = 1 / (x_0 y_2)$. -/
theorem IsScenarioS2.biseasonalDeltaHat_one (h : IsScenarioS2 μX μY) :
    biseasonalDeltaHat μX μY 1 = 1 / (natPMF μX 0 * natPMF μY 2) := by
  rw [Papers.arxiv_2104_14771.biseasonalDeltaHat_one, h.natTail_one_mul_add_conv_two]

/-- Under scenario `s.2`, $\hat{\alpha}_1 = -\hat{\delta}_1$. -/
theorem IsScenarioS2.biseasonalAlphaHat_one_eq_neg_deltaHat_one (h : IsScenarioS2 μX μY) :
    biseasonalAlphaHat μX μY 1 = -biseasonalDeltaHat μX μY 1 := by
  rw [h.biseasonalAlphaHat_one, h.biseasonalDeltaHat_one]; ring

end HatRemark5

/-- Under scenario `s.2`, for `2 ≤ n`,
$\hat{\alpha}_n = \frac{1}{s_2}(\hat{\alpha}_{n-2} - \sum_{k=1}^{n-1} \hat{\alpha}_k s_{n+2-k})$. -/
theorem IsScenarioS2.biseasonalAlphaHat_of_two_le {μX μY : Measure ℕ} (h : IsScenarioS2 μX μY)
    {n : ℕ} (hn : 2 ≤ n) :
    biseasonalAlphaHat μX μY n = (1 / natPMF (μX ∗ μY) 2) * (biseasonalAlphaHat μX μY (n - 2) -
      ∑ k ∈ Finset.Icc 1 (n - 1), biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (n + 2 - k)) := by
  rw [Papers.arxiv_2104_14771.biseasonalAlphaHat_of_two_le μX μY hn,
    ((isScenarioS2_iff μX μY).mp h).2.2.1]; ring

/-- Under scenario `s.1` or `s.2`, $\hat{\alpha}_1$ equals the unreduced fraction display prior to
eliminating $y_0 = 0$. -/
theorem biseasonalAlphaHat_one_eq_unreduced {μX μY : Measure ℕ}
    (h : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) :
    biseasonalAlphaHat μX μY 1 =
      -(1 + natTail μX 1 * natPMF μY 0 / (natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0)) /
        (natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2 -
          natTail μX 1 * natPMF μY 0 *
            (natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1) /
            (natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0)) := by
  have hy0 := h.elim (fun h1 ↦ ((isScenarioS1_iff μX μY).mp h1).2.1)
    (fun h2 ↦ ((isScenarioS2_iff μX μY).mp h2).2.1)
  rw [biseasonalAlphaHat_one, hy0]; simp

/-- Under scenario `s.1` or `s.2`, $\hat{\delta}_1$ equals the unreduced fraction display prior to
eliminating $y_0 = 0$. -/
theorem biseasonalDeltaHat_one_eq_unreduced {μX μY : Measure ℕ}
    (h : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) :
    biseasonalDeltaHat μX μY 1 =
      1 / (natTail μX 2 * natPMF μY 0 + natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2 -
          natTail μX 1 * natPMF μY 0 *
            (natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1) /
            (natPMF (μX ∗ μY) 2 - natPMF μX 2 * natPMF μY 0)) := by
  have hy0 := h.elim (fun h1 ↦ ((isScenarioS1_iff μX μY).mp h1).2.1)
    (fun h2 ↦ ((isScenarioS2_iff μX μY).mp h2).2.1)
  rw [biseasonalDeltaHat_one, hy0]; simp

/-- Recurrent coefficient sequence $\tilde{\alpha}_n$ under scenario `s.3`
($s_0 = s_1 = 0, s_2 > 0$, indexed from $n = 1$ with $\tilde{\alpha}_0 = 0$). -/
noncomputable def biseasonalAlphaTilde (μX μY : Measure ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -(natPMF μY 0 + natPMF μY 1) / natPMF μY 0
  | n + 3 => (1 / natPMF (μX ∗ μY) 2) * (biseasonalAlphaTilde μX μY (n + 1) -
      ∑ k ∈ (Finset.Icc 1 (n + 2)).attach,
        biseasonalAlphaTilde μX μY k.1 * natPMF (μX ∗ μY) (n + 5 - k.1) +
      (natPMF μX (n + 4) - natPMF μX (n + 3)) * natPMF μY 0)
termination_by n => n
decreasing_by · omega
              · have := (Finset.mem_Icc.mp k.2).2; omega

/-- At `n = 0`, $\tilde{\alpha}_0 = 0$. -/
@[simp, grind =] theorem biseasonalAlphaTilde_zero (μX μY : Measure ℕ) :
    biseasonalAlphaTilde μX μY 0 = 0 := by simp [biseasonalAlphaTilde]

/-- At `n = 1`, $\tilde{\alpha}_1 = 1$. -/
@[simp, grind =] theorem biseasonalAlphaTilde_one (μX μY : Measure ℕ) :
    biseasonalAlphaTilde μX μY 1 = 1 := by simp [biseasonalAlphaTilde]

/-- At `n = 2`, $\tilde{\alpha}_2 = -(y_0 + y_1) / y_0$. -/
@[simp, grind =] theorem biseasonalAlphaTilde_two (μX μY : Measure ℕ) :
    biseasonalAlphaTilde μX μY 2 = -(natPMF μY 0 + natPMF μY 1) / natPMF μY 0 := by
  simp [biseasonalAlphaTilde]

/-- Recurrence for $\tilde{\alpha}_n$ when `3 ≤ n`. -/
@[simp, grind =] theorem biseasonalAlphaTilde_of_three_le (μX μY : Measure ℕ) {n : ℕ}
    (hn : 3 ≤ n) :
    biseasonalAlphaTilde μX μY n = (1 / natPMF (μX ∗ μY) 2) *
      (biseasonalAlphaTilde μX μY (n - 2) -
        ∑ k ∈ Finset.Icc 1 (n - 1), biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (n + 2 - k) +
        (natPMF μX (n + 1) - natPMF μX n) * natPMF μY 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  conv_lhs => rw [biseasonalAlphaTilde]
  rw [Finset.sum_attach (Finset.Icc 1 (m + 2))
    (fun k ↦ biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (m + 5 - k))]
  simp only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
    show m + 3 + 2 = m + 5 by omega, show m + 3 + 1 = m + 4 by omega]

/-- Recurrent coefficient sequence $\tilde{\delta}_n$ under scenario `s.3`
($s_0 = s_1 = 0, s_2 > 0$, indexed from $n = 1$ with $\tilde{\delta}_0 = 0$). -/
noncomputable def biseasonalDeltaTilde (μX μY : Measure ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1 / natPMF μY 0
  | n + 3 => (1 / natPMF (μX ∗ μY) 2) * (biseasonalDeltaTilde μX μY (n + 1) -
      ∑ k ∈ (Finset.Icc 1 (n + 2)).attach,
        biseasonalDeltaTilde μX μY k.1 * natPMF (μX ∗ μY) (n + 5 - k.1) +
      natPMF μX (n + 3))
termination_by n => n
decreasing_by · omega
              · have := (Finset.mem_Icc.mp k.2).2; omega

/-- At `n = 0`, $\tilde{\delta}_0 = 0$. -/
@[simp, grind =] theorem biseasonalDeltaTilde_zero (μX μY : Measure ℕ) :
    biseasonalDeltaTilde μX μY 0 = 0 := by simp [biseasonalDeltaTilde]

/-- At `n = 1`, $\tilde{\delta}_1 = 0$. -/
@[simp, grind =] theorem biseasonalDeltaTilde_one (μX μY : Measure ℕ) :
    biseasonalDeltaTilde μX μY 1 = 0 := by simp [biseasonalDeltaTilde]

/-- At `n = 2`, $\tilde{\delta}_2 = 1 / y_0$. -/
@[simp, grind =] theorem biseasonalDeltaTilde_two (μX μY : Measure ℕ) :
    biseasonalDeltaTilde μX μY 2 = 1 / natPMF μY 0 := by simp [biseasonalDeltaTilde]

/-- Recurrence for $\tilde{\delta}_n$ when `3 ≤ n`. -/
@[simp, grind =] theorem biseasonalDeltaTilde_of_three_le (μX μY : Measure ℕ) {n : ℕ}
    (hn : 3 ≤ n) :
    biseasonalDeltaTilde μX μY n = (1 / natPMF (μX ∗ μY) 2) *
      (biseasonalDeltaTilde μX μY (n - 2) -
        ∑ k ∈ Finset.Icc 1 (n - 1), biseasonalDeltaTilde μX μY k * natPMF (μX ∗ μY) (n + 2 - k) +
        natPMF μX n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  conv_lhs => rw [biseasonalDeltaTilde]
  rw [Finset.sum_attach (Finset.Icc 1 (m + 2))
    (fun k ↦ biseasonalDeltaTilde μX μY k * natPMF (μX ∗ μY) (m + 5 - k))]
  simp only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
    show m + 3 + 2 = m + 5 by omega]

/-! ### Scalar survival equations and remaining-values recurrence ($s_0 = s_1 = 0, s_2 > 0$) -/

private lemma sum_Icc_one_four (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

section ScalarSystemTwo
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- When $s_0 = s_1 = 0$ and $s_2 > 0$, for every `2 ≤ u`,
$\varphi(u) = \frac{1}{s_2}(\varphi(u - 2) - \sum_{k=1}^{u-1} \varphi(k) s_{u+2-k} +
(x_{u+1} y_0 + x_u y_1)\varphi(1) + x_u y_0 \varphi(2))$. -/
theorem biseasonalSurvivalProb_two_of_two_le_of_pos_two
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : 0 < natPMF (μX ∗ μY) 2) {u : ℕ} (hu : 2 ≤ u) :
    biseasonalSurvivalProb μX μY 2 u = (1 / natPMF (μX ∗ μY) 2) *
      (biseasonalSurvivalProb μX μY 2 (u - 2) -
        ∑ k ∈ Finset.Icc 1 (u - 1),
          biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u + 2 - k) +
        (natPMF μX (u + 1) * natPMF μY 0 + natPMF μX u * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        natPMF μX u * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2) := by
  have hsys := natPMF_conv_zero_mul_biseasonalSurvivalProb μX μY (n := u + 2) (by omega)
  rw [hs0, zero_mul, show u + 2 - 4 = u - 2 by omega, show u + 2 - 1 = u + 1 by omega,
    show u + 2 - 2 = u by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ u + 1),
    show u + 2 - (u + 1) = 1 by omega, hs1, mul_zero, add_zero, show u = (u - 1) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ (u - 1) + 1), show (u - 1) + 1 = u by omega,
    show u + 2 - u = 2 by omega] at hsys
  apply mul_left_cancel₀ hs2.ne'
  rw [← mul_assoc, mul_one_div_cancel hs2.ne', one_mul]; linarith

/-- Under scenario `s.1` or `s.2` and $\mathbb{E}S < 4$,
$\varphi(1) = \hat{\alpha}_1 \varphi(0) + \hat{\delta}_1 (4 - \mathbb{E}S)$. -/
theorem biseasonalSurvivalProb_two_one_eq_hat
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 1 =
      biseasonalAlphaHat μX μY 1 * biseasonalSurvivalProb μX μY 2 0 +
        biseasonalDeltaHat μX μY 1 * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  have hinit := initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral hnet
  obtain ⟨hden_eq, hden_pos, h2z, hy0⟩ :
      natPMF μX 0 * natPMF μY 2 + natPMF μY 0 + natPMF μY 1 =
        natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2 ∧
      0 < natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2 ∧
      natPMF μX 0 * natPMF μY 1 + natPMF μY 0 = 0 ∧ natPMF μY 0 = 0 := by
    rcases hscen with h1 | h2
    · obtain ⟨hx0, hy0, -, hy1⟩ := (isScenarioS1_iff μX μY).mp h1
      rw [h1.natTail_one_mul_add_conv_two, hx0, hy0]; exact ⟨by ring, hy1, by ring, rfl⟩
    · obtain ⟨hx0, hy0, hy1, hy2⟩ := (isScenarioS2_iff μX μY).mp h2
      rw [h2.natTail_one_mul_add_conv_two, hy0, hy1]
      exact ⟨by ring, mul_pos hx0 hy2, by ring, rfl⟩
  rw [hden_eq, h2z, hy0, mul_zero, zero_mul, zero_mul, add_zero, add_zero] at hinit
  have hden_ne := hden_pos.ne'
  rw [biseasonalAlphaHat_one, biseasonalDeltaHat_one]
  apply mul_left_cancel₀ hden_ne
  have hmul : (natTail μX 1 * natPMF μY 1 + natPMF (μX ∗ μY) 2) *
      biseasonalSurvivalProb μX μY 2 1 =
      (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) - biseasonalSurvivalProb μX μY 2 0 := by linarith
  rw [hmul]; field_simp [hden_ne]; ring

/-- Under scenario `s.1` or `s.2` and $\mathbb{E}S < 4$, for every `n : ℕ`,
$\varphi(n) = \hat{\alpha}_n \varphi(0) + \hat{\delta}_n (4 - \mathbb{E}S)$. -/
theorem biseasonalSurvivalProb_two_eq_linear_hat
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) (hnet : HasNetProfitCondition μX μY)
    (n : ℕ) :
    biseasonalSurvivalProb μX μY 2 n =
      biseasonalAlphaHat μX μY n * biseasonalSurvivalProb μX μY 2 0 +
        biseasonalDeltaHat μX μY n * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  obtain ⟨hs0, hs1, hs2⟩ :=
    (natPMF_conv_two_pos_iff_scenarios μX μY).mpr (hscen.imp id Or.inl)
  have hy0 := hscen.elim (fun h1 ↦ ((isScenarioS1_iff μX μY).mp h1).2.1)
    (fun h2 ↦ ((isScenarioS2_iff μX μY).mp h2).2.1)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp
    · exact biseasonalSurvivalProb_two_one_eq_hat hscen hnet
    · rw [biseasonalSurvivalProb_two_of_two_le_of_pos_two hs0 hs1 hs2 hn2, hy0,
        ih (n - 2) (by omega), biseasonalSurvivalProb_two_one_eq_hat hscen hnet,
        biseasonalAlphaHat_of_two_le μX μY hn2, biseasonalDeltaHat_of_two_le μX μY hn2]
      have hsum : ∑ k ∈ Finset.Icc 1 (n - 1),
            biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (n + 2 - k) =
          (∑ k ∈ Finset.Icc 1 (n - 1),
              biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (n + 2 - k)) *
            biseasonalSurvivalProb μX μY 2 0 +
          (∑ k ∈ Finset.Icc 1 (n - 1),
              biseasonalDeltaHat μX μY k * natPMF (μX ∗ μY) (n + 2 - k)) *
            (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ih k (by have := (Finset.mem_Icc.mp hk).2; omega)]; ring
      rw [hsum]; ring

/-- Under scenario `s.1` or `s.2` and $\mathbb{E}S < 4$, for every `n : ℕ`,
$(\hat{\alpha}_{n+1} - \hat{\alpha}_n)\varphi(0) + (\hat{\delta}_{n+1} - \hat{\delta}_n)
(4 - \mathbb{E}S) = \varphi(n + 1) - \varphi(n)$. -/
theorem biseasonalSurvivalProb_two_sub_eq_hat
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) (hnet : HasNetProfitCondition μX μY)
    (n : ℕ) :
    (biseasonalAlphaHat μX μY (n + 1) - biseasonalAlphaHat μX μY n) *
        biseasonalSurvivalProb μX μY 2 0 +
      (biseasonalDeltaHat μX μY (n + 1) - biseasonalDeltaHat μX μY n) *
        (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) =
      biseasonalSurvivalProb μX μY 2 (n + 1) - biseasonalSurvivalProb μX μY 2 n := by
  rw [biseasonalSurvivalProb_two_eq_linear_hat hscen hnet (n + 1),
    biseasonalSurvivalProb_two_eq_linear_hat hscen hnet n]; ring

/-- Under scenario `s.3`, $\varphi(0) = 0$. -/
theorem IsScenarioS3.biseasonalSurvivalProb_two_zero (hscen : IsScenarioS3 μX μY) :
    biseasonalSurvivalProb μX μY 2 0 = 0 := by
  obtain ⟨hs0, hs1, -⟩ := (natPMF_conv_two_pos_iff_scenarios μX μY).mpr (Or.inr (Or.inr hscen))
  obtain ⟨hx0, -, hx1, -⟩ := (isScenarioS3_iff μX μY).mp hscen
  have hmain := biseasonalSurvivalProb_two_eq_sum_Icc μX μY 0
  rw [show 0 + 4 = 4 from rfl, show 0 + 3 = 3 from rfl, show 0 + 2 = 2 from rfl,
    sum_Icc_one_four] at hmain
  simp only [show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl,
    Nat.sub_self] at hmain
  have hs2_eq : natPMF (μX ∗ μY) 2 = natPMF μX 2 * natPMF μY 0 := by linarith [hscen.sub_eq_zero]
  have hs3_sub := natPMF_conv_three_sub_two μX μY
  rw [hx0, hx1] at hs3_sub
  have hs3_eq : natPMF (μX ∗ μY) 3 =
      natPMF μX 3 * natPMF μY 0 + natPMF μX 2 * natPMF μY 1 := by linarith
  rw [hs0, hs1, hs2_eq, hs3_eq] at hmain; linarith

/-- Under scenario `s.3` and $\mathbb{E}S < 4$, for every `1 ≤ n`,
$\varphi(n) = \tilde{\alpha}_n \varphi(1) + \tilde{\delta}_n (4 - \mathbb{E}S)$. -/
theorem IsScenarioS3.biseasonalSurvivalProb_two_eq_linear_tilde
    (hscen : IsScenarioS3 μX μY) (hnet : HasNetProfitCondition μX μY) {n : ℕ} (hn : 1 ≤ n) :
    biseasonalSurvivalProb μX μY 2 n =
      biseasonalAlphaTilde μX μY n * biseasonalSurvivalProb μX μY 2 1 +
        biseasonalDeltaTilde μX μY n * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  obtain ⟨hs0, hs1, hs2⟩ := (natPMF_conv_two_pos_iff_scenarios μX μY).mpr (Or.inr (Or.inr hscen))
  obtain ⟨hx0, hy0_pos, -, -⟩ := (isScenarioS3_iff μX μY).mp hscen
  have hy0_ne := hy0_pos.ne'; have hs2_ne := hs2.ne'
  have hφ2 : biseasonalSurvivalProb μX μY 2 2 =
      biseasonalAlphaTilde μX μY 2 * biseasonalSurvivalProb μX μY 2 1 +
        biseasonalDeltaTilde μX μY 2 * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
    have hinit := initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral hnet
    rw [hscen.biseasonalSurvivalProb_two_zero, hx0] at hinit
    rw [biseasonalAlphaTilde_two, biseasonalDeltaTilde_two]
    apply mul_left_cancel₀ hy0_ne
    have h1 : natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 =
        (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) -
          (natPMF μY 0 + natPMF μY 1) * biseasonalSurvivalProb μX μY 2 1 := by linarith
    rw [h1]; field_simp [hy0_ne]; ring
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · simp
    · exact hφ2
    · rw [biseasonalSurvivalProb_two_of_two_le_of_pos_two hs0 hs1 hs2 (by omega),
        ih (n - 2) (by omega) (by omega), hφ2,
        biseasonalAlphaTilde_of_three_le μX μY hn3, biseasonalDeltaTilde_of_three_le μX μY hn3]
      have hsum : ∑ k ∈ Finset.Icc 1 (n - 1),
            biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (n + 2 - k) =
          (∑ k ∈ Finset.Icc 1 (n - 1),
              biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (n + 2 - k)) *
            biseasonalSurvivalProb μX μY 2 1 +
          (∑ k ∈ Finset.Icc 1 (n - 1),
              biseasonalDeltaTilde μX μY k * natPMF (μX ∗ μY) (n + 2 - k)) *
            (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; rw [ih k (by omega) hk1]; ring
      have htail : (natPMF μX (n + 1) * natPMF μY 0 + natPMF μX n * natPMF μY 1) *
            biseasonalSurvivalProb μX μY 2 1 +
          natPMF μX n * natPMF μY 0 *
            (biseasonalAlphaTilde μX μY 2 * biseasonalSurvivalProb μX μY 2 1 +
              biseasonalDeltaTilde μX μY 2 * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY))) =
          (natPMF μX (n + 1) - natPMF μX n) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 1 +
            natPMF μX n * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
        rw [biseasonalAlphaTilde_two, biseasonalDeltaTilde_two]; field_simp [hy0_ne]; ring
      rw [hsum]; field_simp [hs2_ne]; linarith [htail]

/-- Under scenario `s.3` and $\mathbb{E}S < 4$, for every `1 ≤ n`,
$(\tilde{\alpha}_{n+1} - \tilde{\alpha}_n)\varphi(1) + (\tilde{\delta}_{n+1} - \tilde{\delta}_n)
(4 - \mathbb{E}S) = \varphi(n + 1) - \varphi(n)$. -/
theorem IsScenarioS3.biseasonalSurvivalProb_two_sub_eq_tilde
    (hscen : IsScenarioS3 μX μY) (hnet : HasNetProfitCondition μX μY) {n : ℕ} (hn : 1 ≤ n) :
    (biseasonalAlphaTilde μX μY (n + 1) - biseasonalAlphaTilde μX μY n) *
        biseasonalSurvivalProb μX μY 2 1 +
      (biseasonalDeltaTilde μX μY (n + 1) - biseasonalDeltaTilde μX μY n) *
        (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) =
      biseasonalSurvivalProb μX μY 2 (n + 1) - biseasonalSurvivalProb μX μY 2 n := by
  rw [hscen.biseasonalSurvivalProb_two_eq_linear_tilde hnet (by omega : 1 ≤ n + 1),
    hscen.biseasonalSurvivalProb_two_eq_linear_tilde hnet hn]; ring

end ScalarSystemTwo

/-! ### Alternating bounds and non-vanishing differences -/

private lemma natPMF_two_add_sum_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Finset ℕ) (N : ℕ) (hA : ∀ k ∈ A, k + 3 ≤ N) :
    natPMF μ 2 + ∑ k ∈ A, natPMF μ (N - k) ≤ 1 := by
  have hinj : Set.InjOn (fun k ↦ N - k) A := fun a ha b hb hab ↦ by
    dsimp at hab; have := hA a ha; have := hA b hb; omega
  have hnotmem : 2 ∉ A.image (fun k ↦ N - k) := by
    simp only [Finset.mem_image, not_exists, not_and]; intro k hk; have := hA k hk; omega
  calc natPMF μ 2 + ∑ k ∈ A, natPMF μ (N - k)
      = ∑ u ∈ insert 2 (A.image (fun k ↦ N - k)), natPMF μ u := by
        rw [Finset.sum_insert hnotmem, Finset.sum_image hinj]
    _ ≤ 1 := sum_natPMF_le_one μ _

private lemma sum_filter_even_le (μ : Measure ℕ) (f : ℕ → ℝ) (m N : ℕ) {B : ℝ}
    (h : ∀ j ≤ m, f (2 * j) ≤ B) :
    ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Even, f k * natPMF μ (N - k) ≤
      B * ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter Even, natPMF μ (N - k) := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hkI, j, rfl⟩ := Finset.mem_filter.mp hk
  have hj : j ≤ m := by have := (Finset.mem_Icc.mp hkI).2; omega
  simpa only [show j + j = 2 * j by omega] using
    mul_le_mul_of_nonneg_right (h j hj) (natPMF_nonneg _ _)

private lemma sum_filter_odd_le (μ : Measure ℕ) (f : ℕ → ℝ) (m b N : ℕ) (hb : b ≤ 2 * m + 2)
    {B : ℝ} (h : ∀ j ≤ m, f (2 * j + 1) ≤ B) :
    ∑ k ∈ (Finset.Icc 1 b).filter (fun k ↦ ¬ Even k), f k * natPMF μ (N - k) ≤
      B * ∑ k ∈ (Finset.Icc 1 b).filter (fun k ↦ ¬ Even k), natPMF μ (N - k) := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hkI, hkOdd⟩ := Finset.mem_filter.mp hk
  have hodd : k % 2 = 1 := by rw [Nat.even_iff] at hkOdd; omega
  have hj : k / 2 ≤ m := by have := (Finset.mem_Icc.mp hkI).2; omega
  simpa only [show 2 * (k / 2) + 1 = k by omega] using
    mul_le_mul_of_nonneg_right (h (k / 2) hj) (natPMF_nonneg _ _)

private lemma sum_filter_odd_ge (μ : Measure ℕ) (f : ℕ → ℝ) (m N : ℕ) {B : ℝ}
    (h : ∀ j ≤ m, B ≤ f (2 * j + 1)) :
    B * ∑ k ∈ (Finset.Icc 1 (2 * m + 2)).filter (fun k ↦ ¬ Even k), natPMF μ (N - k) ≤
      ∑ k ∈ (Finset.Icc 1 (2 * m + 2)).filter (fun k ↦ ¬ Even k), f k * natPMF μ (N - k) := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hkI, hkOdd⟩ := Finset.mem_filter.mp hk
  have hodd : k % 2 = 1 := by rw [Nat.even_iff] at hkOdd; omega
  have hj : k / 2 ≤ m := by have := (Finset.mem_Icc.mp hkI).2; omega
  simpa only [show 2 * (k / 2) + 1 = k by omega] using
    mul_le_mul_of_nonneg_right (h (k / 2) hj) (natPMF_nonneg _ _)

private lemma alternating_bounds_of_step (f : ℕ → ℝ) (hf0 : 1 ≤ f 0) (hf1 : f 1 ≤ -1)
    (heven : ∀ m, (∀ j ≤ m, 1 ≤ f (2 * j) ∧ f (2 * j) ≤ f (2 * m)) →
      (∀ j ≤ m, f (2 * j + 1) ≤ -1 ∧ f (2 * m + 1) ≤ f (2 * j + 1)) →
      f (2 * m) ≤ f (2 * (m + 1)))
    (hodd : ∀ m, (∀ j ≤ m + 1, 1 ≤ f (2 * j) ∧ f (2 * j) ≤ f (2 * (m + 1))) →
      (∀ j ≤ m, f (2 * j + 1) ≤ -1 ∧ f (2 * m + 1) ≤ f (2 * j + 1)) →
      f (2 * (m + 1) + 1) ≤ f (2 * m + 1)) :
    ∀ m, (∀ j ≤ m, 1 ≤ f (2 * j) ∧ f (2 * j) ≤ f (2 * m)) ∧
      (∀ j ≤ m, f (2 * j + 1) ≤ -1 ∧ f (2 * m + 1) ≤ f (2 * j + 1)) := by
  intro m; induction m with
  | zero =>
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨hf0, le_rfl⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨hf1, le_rfl⟩
  | succ m ih =>
    have he := heven m ih.1 ih.2
    have hea : ∀ j ≤ m + 1, 1 ≤ f (2 * j) ∧ f (2 * j) ≤ f (2 * (m + 1)) := fun j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact ⟨(ih.1 m le_rfl).1.trans he, le_rfl⟩
      · exact ⟨(ih.1 j (by omega)).1, (ih.1 j (by omega)).2.trans he⟩
    have ho := hodd m hea ih.2
    refine ⟨hea, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact ⟨ho.trans (ih.2 m le_rfl).1, le_rfl⟩
    · exact ⟨(ih.2 j (by omega)).1, ho.trans (ih.2 j (by omega)).2⟩

section AlternatingBounds
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

private lemma biseasonalAlphaHat_alternating_aux
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) :
    ∀ m : ℕ,
      (∀ j ≤ m, 1 ≤ biseasonalAlphaHat μX μY (2 * j) ∧
        biseasonalAlphaHat μX μY (2 * j) ≤ biseasonalAlphaHat μX μY (2 * m)) ∧
      (∀ j ≤ m, biseasonalAlphaHat μX μY (2 * j + 1) ≤ -1 ∧
        biseasonalAlphaHat μX μY (2 * m + 1) ≤ biseasonalAlphaHat μX μY (2 * j + 1)) := by
  have hs2 := ((natPMF_conv_two_pos_iff_scenarios μX μY).mpr (hscen.imp id Or.inl)).2.2
  have hα1_le : biseasonalAlphaHat μX μY 1 ≤ -1 := by
    rcases hscen with h1 | h2
    · rw [h1.biseasonalAlphaHat_one, div_le_iff₀ ((isScenarioS1_iff μX μY).mp h1).2.2.2]
      linarith [natPMF_le_one μY 1]
    · obtain ⟨-, hy0, hy1, -⟩ := (isScenarioS2_iff μX μY).mp h2
      have hconv2 : natPMF μX 0 * natPMF μY 2 = natPMF (μX ∗ μY) 2 := by
        rw [natPMF_conv_two μX μY, hy0, hy1]; ring
      rw [h2.biseasonalAlphaHat_one, hconv2, div_le_iff₀ hs2]; linarith [natPMF_le_one (μX ∗ μY) 2]
  refine alternating_bounds_of_step (biseasonalAlphaHat μX μY) (by simp) hα1_le
    (fun m ih_even ih_odd ↦ ?_) (fun m heven_all ih_odd ↦ ?_)
  · let E := (Finset.Icc 1 (2 * m + 1)).filter Even
    let O := (Finset.Icc 1 (2 * m + 1)).filter (fun k ↦ ¬ Even k)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * m + 1)) Even
      (fun k ↦ biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (2 * m + 4 - k))).symm
    have hE_le := sum_filter_even_le (μX ∗ μY) (biseasonalAlphaHat μX μY) m (2 * m + 4)
      fun j hj ↦ (ih_even j hj).2
    have hprob := natPMF_two_add_sum_le_one (μX ∗ μY) E (2 * m + 4) fun k hk ↦ by
      obtain ⟨hkI, -⟩ := Finset.mem_filter.mp hk; have := (Finset.mem_Icc.mp hkI).2; omega
    have hO_term : ∀ k ∈ O,
        biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (2 * m + 4 - k) ≤ 0 := fun k hk ↦ by
      obtain ⟨hkI, hkOdd⟩ := Finset.mem_filter.mp hk
      have hodd : k % 2 = 1 := by rw [Nat.even_iff] at hkOdd; omega
      have hj : k / 2 ≤ m := by have := (Finset.mem_Icc.mp hkI).2; omega
      rw [show k = 2 * (k / 2) + 1 by omega]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(ih_odd _ hj).1]) (natPMF_nonneg _ _)
    have htail : 0 ≤ -∑ k ∈ O, biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (2 * m + 4 - k) +
        natPMF μX (2 * m + 2) * natPMF μY 1 * biseasonalAlphaHat μX μY 1 := by
      rcases hscen with h1 | h2
      · have hy1_pos := ((isScenarioS1_iff μX μY).mp h1).2.2.2
        rw [← Finset.add_sum_erase O _ (by simp [O] : 1 ∈ O)]
        have herase := Finset.sum_nonpos (s := O.erase 1) fun k hk ↦
          hO_term k (Finset.mem_of_mem_erase hk)
        have hconv_le := mul_natPMF_le_natPMF_conv μX μY (k := 2 * m + 2) (u := 2 * m + 3)
          (by omega)
        rw [show 2 * m + 3 - (2 * m + 2) = 1 by omega] at hconv_le
        have hdiv := (le_div_iff₀ hy1_pos).mpr hconv_le
        have hk1 : -(-1 / natPMF μY 1 * natPMF (μX ∗ μY) (2 * m + 3)) +
            natPMF μX (2 * m + 2) * natPMF μY 1 * (-1 / natPMF μY 1) =
            natPMF (μX ∗ μY) (2 * m + 3) / natPMF μY 1 - natPMF μX (2 * m + 2) := by
          field_simp [hy1_pos.ne']; ring
        simp only [h1.biseasonalAlphaHat_one, show 2 * m + 4 - 1 = 2 * m + 3 by omega]; linarith
      · rw [((isScenarioS2_iff μX μY).mp h2).2.2.1]; linarith [Finset.sum_nonpos hO_term]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      biseasonalAlphaHat_of_two_le μX μY (by omega : 2 ≤ 2 * m + 2)]
    simp only [show 2 * m + 2 - 2 = 2 * m by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
      show 2 * m + 2 + 2 = 2 * m + 4 by omega]
    rw [hsplit, one_div, le_inv_mul_iff₀ hs2]; nlinarith [(ih_even m le_rfl).1]
  · let E := (Finset.Icc 1 (2 * m + 2)).filter Even
    let O := (Finset.Icc 1 (2 * m + 2)).filter (fun k ↦ ¬ Even k)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * m + 2)) Even
      (fun k ↦ biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (2 * m + 5 - k))).symm
    have hE_nonneg : 0 ≤ ∑ k ∈ E,
        biseasonalAlphaHat μX μY k * natPMF (μX ∗ μY) (2 * m + 5 - k) :=
      Finset.sum_nonneg fun k hk ↦ by
        obtain ⟨hkI, j, rfl⟩ := Finset.mem_filter.mp hk
        simpa only [show j + j = 2 * j by omega] using mul_nonneg
          (by linarith [(heven_all j (by have := (Finset.mem_Icc.mp hkI).2; omega)).1])
          (natPMF_nonneg _ _)
    have hO_ge := sum_filter_odd_ge (μX ∗ μY) (biseasonalAlphaHat μX μY) m (2 * m + 5)
      fun j hj ↦ (ih_odd j hj).2
    have hprob := natPMF_two_add_sum_le_one (μX ∗ μY) O (2 * m + 5) fun k hk ↦ by
      obtain ⟨hkI, hkOdd⟩ := Finset.mem_filter.mp hk
      rw [Nat.even_iff] at hkOdd; have := (Finset.mem_Icc.mp hkI).2; omega
    have hlast : natPMF μX (2 * m + 3) * natPMF μY 1 * biseasonalAlphaHat μX μY 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (natPMF_nonneg _ _) (natPMF_nonneg _ _)) (by linarith [hα1_le])
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
      biseasonalAlphaHat_of_two_le μX μY (by omega : 2 ≤ 2 * m + 3)]
    simp only [show 2 * m + 3 - 2 = 2 * m + 1 by omega, show 2 * m + 3 - 1 = 2 * m + 2 by omega,
      show 2 * m + 3 + 2 = 2 * m + 5 by omega]
    rw [hsplit, one_div, inv_mul_le_iff₀ hs2]; nlinarith [(ih_odd m le_rfl).1]

/-- Under scenario `s.1` or `s.2`, $1 \le \hat{\alpha}_{2m}$ for all `m : ℕ`. -/
theorem one_le_biseasonalAlphaHat_even
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) (m : ℕ) :
    1 ≤ biseasonalAlphaHat μX μY (2 * m) :=
  ((biseasonalAlphaHat_alternating_aux hscen m).1 m le_rfl).1

/-- Under scenario `s.1` or `s.2`, $\hat{\alpha}_{2m} \le \hat{\alpha}_{2m + 2}$ for all `m : ℕ`. -/
theorem biseasonalAlphaHat_even_le_add_two
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) (m : ℕ) :
    biseasonalAlphaHat μX μY (2 * m) ≤ biseasonalAlphaHat μX μY (2 * m + 2) := by
  simpa only [show 2 * (m + 1) = 2 * m + 2 by omega] using
    ((biseasonalAlphaHat_alternating_aux hscen (m + 1)).1 m (by omega)).2

/-- Under scenario `s.1` or `s.2`, $\hat{\alpha}_{2m + 1} \le -1$ for all `m : ℕ`. -/
theorem biseasonalAlphaHat_odd_le_neg_one
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) (m : ℕ) :
    biseasonalAlphaHat μX μY (2 * m + 1) ≤ -1 :=
  ((biseasonalAlphaHat_alternating_aux hscen m).2 m le_rfl).1

/-- Under scenario `s.1` or `s.2`, $\hat{\alpha}_{2m + 3} \le \hat{\alpha}_{2m + 1}$ for all
`m : ℕ`. -/
theorem biseasonalAlphaHat_odd_add_two_le
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) (m : ℕ) :
    biseasonalAlphaHat μX μY (2 * m + 3) ≤ biseasonalAlphaHat μX μY (2 * m + 1) := by
  simpa only [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using
    ((biseasonalAlphaHat_alternating_aux hscen (m + 1)).2 m (by omega)).2

/-- Under scenario `s.1` or `s.2`, $\hat{\alpha}_{n + 1} - \hat{\alpha}_n \ne 0$ for all `n : ℕ`. -/
theorem biseasonalAlphaHat_succ_sub_ne_zero
    (hscen : IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) (n : ℕ) :
    biseasonalAlphaHat μX μY (n + 1) - biseasonalAlphaHat μX μY n ≠ 0 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · linarith [one_le_biseasonalAlphaHat_even hscen m, biseasonalAlphaHat_odd_le_neg_one hscen m]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    linarith [biseasonalAlphaHat_odd_le_neg_one hscen m,
      one_le_biseasonalAlphaHat_even hscen (m + 1)]

private lemma biseasonalAlphaTilde_alternating_aux (hscen : IsScenarioS3 μX μY) :
    ∀ m : ℕ,
      (∀ j ≤ m, 1 ≤ biseasonalAlphaTilde μX μY (2 * j + 1) ∧
        biseasonalAlphaTilde μX μY (2 * j + 1) ≤ biseasonalAlphaTilde μX μY (2 * m + 1)) ∧
      (∀ j ≤ m, biseasonalAlphaTilde μX μY (2 * j + 2) ≤ -1 ∧
        biseasonalAlphaTilde μX μY (2 * m + 2) ≤ biseasonalAlphaTilde μX μY (2 * j + 2)) := by
  have hs2 := ((natPMF_conv_two_pos_iff_scenarios μX μY).mpr (Or.inr (Or.inr hscen))).2.2
  have hα2_le : biseasonalAlphaTilde μX μY 2 ≤ -1 := by
    rw [biseasonalAlphaTilde_two, div_le_iff₀ ((isScenarioS3_iff μX μY).mp hscen).2.1]
    linarith [natPMF_nonneg μY 1]
  refine alternating_bounds_of_step (fun k ↦ biseasonalAlphaTilde μX μY (k + 1)) (by simp) hα2_le
    (fun m ih_odd ih_even ↦ ?_) (fun m hodd_all ih_even ↦ ?_)
  · let E := (Finset.Icc 1 (2 * m + 2)).filter Even
    let O := (Finset.Icc 1 (2 * m + 2)).filter (fun k ↦ ¬ Even k)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * m + 2)) Even
      (fun k ↦ biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (2 * m + 5 - k))).symm
    have hO_le := sum_filter_odd_le (μX ∗ μY) (biseasonalAlphaTilde μX μY) m (2 * m + 2)
      (2 * m + 5) le_rfl fun j hj ↦ (ih_odd j hj).2
    have hprob := natPMF_two_add_sum_le_one (μX ∗ μY) O (2 * m + 5) fun k hk ↦ by
      obtain ⟨hkI, hkOdd⟩ := Finset.mem_filter.mp hk
      rw [Nat.even_iff] at hkOdd; have := (Finset.mem_Icc.mp hkI).2; omega
    have h2mem : 2 ∈ E := by
      simp only [E, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, even_two⟩
    have herase : ∑ k ∈ E.erase 2,
        biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (2 * m + 5 - k) ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ by
        obtain ⟨hkI, j, rfl⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hkI
        rw [show j + j = 2 * (j - 1) + 1 + 1 by omega]
        exact mul_nonpos_of_nonpos_of_nonneg
          (by linarith [(ih_even (j - 1) (by omega)).1]) (natPMF_nonneg _ _)
    have hconv_le := mul_natPMF_le_natPMF_conv μX μY (k := 2 * m + 3) (u := 2 * m + 3) le_rfl
    rw [Nat.sub_self] at hconv_le
    have htail : 0 ≤ -∑ k ∈ E, biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (2 * m + 5 - k) +
        (natPMF μX (2 * m + 4) - natPMF μX (2 * m + 3)) * natPMF μY 0 := by
      rw [← Finset.add_sum_erase E _ h2mem, show 2 * m + 5 - 2 = 2 * m + 3 by omega]
      nlinarith [hα2_le, natPMF_nonneg μX (2 * m + 4), natPMF_nonneg μY 0,
        natPMF_nonneg (μX ∗ μY) (2 * m + 3)]
    change biseasonalAlphaTilde μX μY (2 * m + 1) ≤ biseasonalAlphaTilde μX μY (2 * (m + 1) + 1)
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega,
      biseasonalAlphaTilde_of_three_le μX μY (by omega : 3 ≤ 2 * m + 3)]
    simp only [show 2 * m + 3 - 2 = 2 * m + 1 by omega, show 2 * m + 3 - 1 = 2 * m + 2 by omega,
      show 2 * m + 3 + 2 = 2 * m + 5 by omega, show 2 * m + 3 + 1 = 2 * m + 4 by omega]
    rw [hsplit, one_div, le_inv_mul_iff₀ hs2]; nlinarith [(ih_odd m le_rfl).1]
  · let E := (Finset.Icc 1 (2 * m + 3)).filter Even
    let O := (Finset.Icc 1 (2 * m + 3)).filter (fun k ↦ ¬ Even k)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * m + 3)) Even
      (fun k ↦ biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (2 * m + 6 - k))).symm
    have hE_ge : biseasonalAlphaTilde μX μY (2 * m + 2) *
          ∑ k ∈ E, natPMF (μX ∗ μY) (2 * m + 6 - k) ≤
        ∑ k ∈ E, biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (2 * m + 6 - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hkI, j, rfl⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hkI
      simpa only [show j + j = 2 * (j - 1) + 1 + 1 by omega,
        show 2 * m + 2 = 2 * m + 1 + 1 by omega] using
        mul_le_mul_of_nonneg_right (ih_even (j - 1) (by omega)).2 (natPMF_nonneg _ _)
    have hprob := natPMF_two_add_sum_le_one (μX ∗ μY) E (2 * m + 6) fun k hk ↦ by
      obtain ⟨hkI, -⟩ := Finset.mem_filter.mp hk; have := (Finset.mem_Icc.mp hkI).2; omega
    have herase : 0 ≤ ∑ k ∈ O.erase 1,
        biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (2 * m + 6 - k) :=
      Finset.sum_nonneg fun k hk ↦ by
        obtain ⟨hkI, hkOdd⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)
        have hodd : k % 2 = 1 := by rw [Nat.even_iff] at hkOdd; omega
        have hj : k / 2 ≤ m + 1 := by have := (Finset.mem_Icc.mp hkI).2; omega
        rw [show k = 2 * (k / 2) + 1 by omega]
        exact mul_nonneg (by linarith [(hodd_all _ hj).1]) (natPMF_nonneg _ _)
    have hconv_le := mul_natPMF_le_natPMF_conv μX μY (k := 2 * m + 5) (u := 2 * m + 5) le_rfl
    rw [Nat.sub_self] at hconv_le
    have htail : -∑ k ∈ O, biseasonalAlphaTilde μX μY k * natPMF (μX ∗ μY) (2 * m + 6 - k) +
        (natPMF μX (2 * m + 5) - natPMF μX (2 * m + 4)) * natPMF μY 0 ≤ 0 := by
      rw [← Finset.add_sum_erase O _ (by simp [O] : 1 ∈ O)]
      simp only [biseasonalAlphaTilde_one, one_mul, show 2 * m + 6 - 1 = 2 * m + 5 by omega]
      nlinarith [natPMF_nonneg μX (2 * m + 4), natPMF_nonneg μY 0]
    change biseasonalAlphaTilde μX μY (2 * (m + 1) + 1 + 1) ≤
      biseasonalAlphaTilde μX μY (2 * m + 1 + 1)
    rw [show 2 * (m + 1) + 1 + 1 = 2 * m + 4 by omega,
      show 2 * m + 1 + 1 = 2 * m + 2 by omega,
      biseasonalAlphaTilde_of_three_le μX μY (by omega : 3 ≤ 2 * m + 4)]
    simp only [show 2 * m + 4 - 2 = 2 * m + 2 by omega, show 2 * m + 4 - 1 = 2 * m + 3 by omega,
      show 2 * m + 4 + 2 = 2 * m + 6 by omega, show 2 * m + 4 + 1 = 2 * m + 5 by omega]
    have hneg : biseasonalAlphaTilde μX μY (2 * m + 2) ≤ -1 := by
      simpa only [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using (ih_even m le_rfl).1
    rw [hsplit, one_div, inv_mul_le_iff₀ hs2]; nlinarith

/-- Under scenario `s.3`, $1 \le \tilde{\alpha}_{2m + 1}$ for all `m : ℕ`. -/
theorem IsScenarioS3.one_le_biseasonalAlphaTilde_odd (hscen : IsScenarioS3 μX μY) (m : ℕ) :
    1 ≤ biseasonalAlphaTilde μX μY (2 * m + 1) :=
  ((biseasonalAlphaTilde_alternating_aux hscen m).1 m le_rfl).1

/-- Under scenario `s.3`, $\tilde{\alpha}_{2m + 1} \le \tilde{\alpha}_{2m + 3}$ for all `m : ℕ`. -/
theorem IsScenarioS3.biseasonalAlphaTilde_odd_le_add_two (hscen : IsScenarioS3 μX μY) (m : ℕ) :
    biseasonalAlphaTilde μX μY (2 * m + 1) ≤ biseasonalAlphaTilde μX μY (2 * m + 3) := by
  simpa only [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using
    ((biseasonalAlphaTilde_alternating_aux hscen (m + 1)).1 m (by omega)).2

/-- Under scenario `s.3`, $\tilde{\alpha}_{2m + 2} \le -1$ for all `m : ℕ`. -/
theorem IsScenarioS3.biseasonalAlphaTilde_even_le_neg_one (hscen : IsScenarioS3 μX μY) (m : ℕ) :
    biseasonalAlphaTilde μX μY (2 * m + 2) ≤ -1 :=
  ((biseasonalAlphaTilde_alternating_aux hscen m).2 m le_rfl).1

/-- Under scenario `s.3`, $\tilde{\alpha}_{2m + 4} \le \tilde{\alpha}_{2m + 2}$ for all `m : ℕ`. -/
theorem IsScenarioS3.biseasonalAlphaTilde_even_add_two_le (hscen : IsScenarioS3 μX μY) (m : ℕ) :
    biseasonalAlphaTilde μX μY (2 * m + 4) ≤ biseasonalAlphaTilde μX μY (2 * m + 2) := by
  simpa only [show 2 * (m + 1) + 2 = 2 * m + 4 by omega] using
    ((biseasonalAlphaTilde_alternating_aux hscen (m + 1)).2 m (by omega)).2

/-- Under scenario `s.3`, $\tilde{\alpha}_{n + 1} - \tilde{\alpha}_n \ne 0$ for all `1 ≤ n`. -/
theorem IsScenarioS3.biseasonalAlphaTilde_succ_sub_ne_zero (hscen : IsScenarioS3 μX μY)
    {n : ℕ} (hn : 1 ≤ n) :
    biseasonalAlphaTilde μX μY (n + 1) - biseasonalAlphaTilde μX μY n ≠ 0 := by
  rcases Nat.even_or_odd' (n - 1) with ⟨m, hm | hm⟩
  · rw [show n = 2 * m + 1 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    linarith [hscen.one_le_biseasonalAlphaTilde_odd m, hscen.biseasonalAlphaTilde_even_le_neg_one m]
  · rw [show n = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega]
    linarith [hscen.biseasonalAlphaTilde_even_le_neg_one m,
      hscen.one_le_biseasonalAlphaTilde_odd (m + 1)]

/-- Unified statement for the scalar survival system when $s_0 = s_1 = 0$, $s_2 > 0$, and
$\mathbb{E}S < 4$: exhaustive split into scenarios `s.1`/`s.2` versus `s.3`, linear difference
identities, non-vanishing leading differences, and the remaining-values recurrence for `2 ≤ u`. -/
theorem biseasonalSurvivalProb_two_T_1x1
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : 0 < natPMF (μX ∗ μY) 2) (hnet : HasNetProfitCondition μX μY) :
    ((IsScenarioS1 μX μY ∨ IsScenarioS2 μX μY) ∧
        biseasonalSurvivalProb μX μY 2 1 =
          biseasonalAlphaHat μX μY 1 * biseasonalSurvivalProb μX μY 2 0 +
            biseasonalDeltaHat μX μY 1 * (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) ∧
        (∀ n : ℕ, (biseasonalAlphaHat μX μY (n + 1) - biseasonalAlphaHat μX μY n) *
            biseasonalSurvivalProb μX μY 2 0 +
          (biseasonalDeltaHat μX μY (n + 1) - biseasonalDeltaHat μX μY n) *
            (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) =
          biseasonalSurvivalProb μX μY 2 (n + 1) - biseasonalSurvivalProb μX μY 2 n) ∧
        (∀ n : ℕ, biseasonalAlphaHat μX μY (n + 1) - biseasonalAlphaHat μX μY n ≠ 0) ∨
      IsScenarioS3 μX μY ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
        (∀ n : ℕ, 1 ≤ n → (biseasonalAlphaTilde μX μY (n + 1) - biseasonalAlphaTilde μX μY n) *
            biseasonalSurvivalProb μX μY 2 1 +
          (biseasonalDeltaTilde μX μY (n + 1) - biseasonalDeltaTilde μX μY n) *
            (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) =
          biseasonalSurvivalProb μX μY 2 (n + 1) - biseasonalSurvivalProb μX μY 2 n) ∧
        (∀ n : ℕ, 1 ≤ n →
          biseasonalAlphaTilde μX μY (n + 1) - biseasonalAlphaTilde μX μY n ≠ 0)) ∧
    (∀ u : ℕ, 2 ≤ u → biseasonalSurvivalProb μX μY 2 u = (1 / natPMF (μX ∗ μY) 2) *
      (biseasonalSurvivalProb μX μY 2 (u - 2) -
        ∑ k ∈ Finset.Icc 1 (u - 1),
          biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u + 2 - k) +
        (natPMF μX (u + 1) * natPMF μY 0 + natPMF μX u * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        natPMF μX u * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2)) := by
  refine ⟨?_, fun u hu ↦ biseasonalSurvivalProb_two_of_two_le_of_pos_two hs0 hs1 hs2 hu⟩
  rcases (natPMF_conv_two_pos_iff_scenarios μX μY).mp ⟨hs0, hs1, hs2⟩ with h1 | h2 | h3
  · exact Or.inl ⟨Or.inl h1, biseasonalSurvivalProb_two_one_eq_hat (Or.inl h1) hnet,
      biseasonalSurvivalProb_two_sub_eq_hat (Or.inl h1) hnet,
      biseasonalAlphaHat_succ_sub_ne_zero (Or.inl h1)⟩
  · exact Or.inl ⟨Or.inr h2, biseasonalSurvivalProb_two_one_eq_hat (Or.inr h2) hnet,
      biseasonalSurvivalProb_two_sub_eq_hat (Or.inr h2) hnet,
      biseasonalAlphaHat_succ_sub_ne_zero (Or.inr h2)⟩
  · exact Or.inr ⟨h3, h3.biseasonalSurvivalProb_two_zero,
      fun _ hn ↦ h3.biseasonalSurvivalProb_two_sub_eq_tilde hnet hn,
      fun _ hn ↦ h3.biseasonalAlphaTilde_succ_sub_ne_zero hn⟩

end AlternatingBounds

private lemma isProbabilityMeasure_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {μ : Measure ℕ} (h : HasLaw X μ P) :
    IsProbabilityMeasure μ :=
  ⟨by rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Process-level remaining-values recurrence on an arbitrary probability space `(Ω, P)` when
$s_0 = s_1 = 0$ and $s_2 > 0$. -/
theorem IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_two_le_of_pos_two
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : 0 < natPMF (μX ∗ μY) 2) {u : ℕ} (hu : 2 ≤ u) :
    P.real (biseasonalSurvivalEvent u 2 Z) = (1 / natPMF (μX ∗ μY) 2) *
      (P.real (biseasonalSurvivalEvent (u - 2) 2 Z) -
        ∑ k ∈ Finset.Icc 1 (u - 1),
          P.real (biseasonalSurvivalEvent k 2 Z) * natPMF (μX ∗ μY) (u + 2 - k) +
        (natPMF μX (u + 1) * natPMF μY 0 + natPMF μX u * natPMF μY 1) *
          P.real (biseasonalSurvivalEvent 1 2 Z) +
        natPMF μX u * natPMF μY 0 * P.real (biseasonalSurvivalEvent 2 2 Z)) := by
  have _ := isProbabilityMeasure_of_hasLaw (hZ.hasLaw_odd 0)
  have _ := isProbabilityMeasure_of_hasLaw (hZ.hasLaw_even 0)
  simp_rw [hZ.measureReal_survivalEvent _ 2]
  exact biseasonalSurvivalProb_two_of_two_le_of_pos_two hs0 hs1 hs2 hu

private noncomputable def twoPointMeasure (p : ℝ) (a b : ℕ) : Measure ℕ :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b

private lemma isProbabilityMeasure_twoPointMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : ℕ) : IsProbabilityMeasure (twoPointMeasure p a b) :=
  ⟨by simp [twoPointMeasure, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]⟩

private lemma natPMF_twoPointMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℕ} (hab : a ≠ b)
    (u : ℕ) : natPMF (twoPointMeasure p a b) u =
      (if u = a then p else 0) + (if u = b then 1 - p else 0) := by
  rw [natPMF_def, measureReal_def, twoPointMeasure]
  by_cases hua : u = a
  · subst hua; simp [hab, hab.symm, ENNReal.toReal_ofReal hp0]
  · by_cases hub : u = b
    · subst hub; simp [hab, hab.symm, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    · simp [hua, hub, Ne.symm hua, Ne.symm hub]

private lemma lintegral_natCast_twoPointMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℕ) :
    (∫⁻ x : ℕ, (x : ℝ≥0∞) ∂twoPointMeasure p a b) =
      ENNReal.ofReal (p * (a : ℝ) + (1 - p) * (b : ℝ)) := by
  rw [twoPointMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (by fun_prop : Measurable fun x : ℕ ↦ (x : ℝ≥0∞)),
    lintegral_dirac' _ (by fun_prop : Measurable fun x : ℕ ↦ (x : ℝ≥0∞)),
    smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast b,
    ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Non-degenerate probability measures `μX, μY` in scenario `s.1` satisfying
`HasNetProfitCondition` for which, at `u = 3` and `n = 2`, replacing the upper summation limit
`u - 1` by `n - 1` in the `s_2 > 0` survival recurrence violates the equality. -/
theorem exists_isScenarioS1_T1x1_unbound_sum_ne :
    ∃ μX μY : Measure ℕ, IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      IsScenarioS1 μX μY ∧ 0 < natPMF μX 2 ∧ 0 < natPMF μY 2 ∧ HasNetProfitCondition μX μY ∧
      biseasonalSurvivalProb μX μY 2 3 ≠ (1 / natPMF (μX ∗ μY) 2) *
        (biseasonalSurvivalProb μX μY 2 (3 - 2) -
          ∑ k ∈ Finset.Icc 1 (2 - 1),
            biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (3 + 2 - k) +
          (natPMF μX (3 + 1) * natPMF μY 0 + natPMF μX 3 * natPMF μY 1) *
            biseasonalSurvivalProb μX μY 2 1 +
          natPMF μX 3 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2) := by
  let μ := twoPointMeasure (1 / 2) 1 2
  have hprob := isProbabilityMeasure_twoPointMeasure (p := 1 / 2) (by norm_num) (by norm_num) 1 2
  have hp := natPMF_twoPointMeasure (p := 1 / 2) (by norm_num) (by norm_num)
    (a := 1) (b := 2) (by decide)
  have hp0 : natPMF μ 0 = 0 := by rw [hp]; norm_num
  have hp1 : natPMF μ 1 = 1 / 2 := by rw [hp]; norm_num
  have hp2 : natPMF μ 2 = 1 / 2 := by rw [hp]; norm_num
  have hs1_scen := (isScenarioS1_iff μ μ).mpr ⟨hp0, hp0, by linarith, by linarith⟩
  have hlint_conv : (∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(μ ∗ μ)) = 3 := by
    rw [lintegral_natCast_conv μ μ,
      lintegral_natCast_twoPointMeasure (by norm_num) (by norm_num) 1 2,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hnpc : HasNetProfitCondition μ μ := by rw [hasNetProfitCondition_def, hlint_conv]; norm_num
  have hint_conv : (∫ m : ℕ, (m : ℝ) ∂(μ ∗ μ)) = 3 := by
    rw [integral_natCast_eq_toReal_lintegral hnpc.integrable, hlint_conv]; norm_num
  obtain ⟨hs0, hs1, hs2⟩ := (natPMF_conv_two_pos_iff_scenarios μ μ).mpr (Or.inl hs1_scen)
  have hs3_pos : 0 < natPMF (μ ∗ μ) 3 := by
    rw [natPMF_conv_three μ μ, hp0, hp1, hp2]; linarith [natPMF_nonneg μ 3]
  have hφ1_eq := biseasonalSurvivalProb_two_one_eq_hat (μX := μ) (μY := μ) (Or.inl hs1_scen) hnpc
  rw [hs1_scen.biseasonalAlphaHat_one, hs1_scen.biseasonalDeltaHat_one, hp1, hint_conv] at hφ1_eq
  have hφ2_pos : 0 < biseasonalSurvivalProb μ μ 2 2 := by
    linarith [biseasonalSurvivalProb_mono μ μ 2 (by omega : 0 ≤ 1),
      biseasonalSurvivalProb_mono μ μ 2 (by omega : 1 ≤ 2)]
  refine ⟨μ, μ, hprob, hprob, hs1_scen, by linarith, by linarith, hnpc, ?_⟩
  rw [biseasonalSurvivalProb_two_of_two_le_of_pos_two hs0 hs1 hs2 (by omega : 2 ≤ 3)]
  simp only [show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl, show 3 + 2 = 5 from rfl,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    show 5 - 2 = 3 from rfl]
  intro heq
  have hmul := congrArg (fun x ↦ natPMF (μ ∗ μ) 2 * x) heq
  dsimp at hmul
  have hzero : biseasonalSurvivalProb μ μ 2 2 * natPMF (μ ∗ μ) 3 = 0 := by
    field_simp [hs2.ne'] at hmul; linarith
  nlinarith

/-! ### Part 2: Closed-form initial values and recurrence ($s_0 = s_1 = s_2 = 0, s_3 > 0$) -/

section ScalarSystemThree
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- When $s_0 = s_1 = s_2 = 0$ and $s_3 > 0$, for every `2 ≤ u`,
$\varphi(u) = \frac{1}{s_3}(\varphi(u - 1) + (x_{u+2} y_0 + x_{u+1} y_1)\varphi(1) +
x_{u+1} y_0 \varphi(2) - \sum_{k=1}^{u-1} s_{u+3-k}\varphi(k))$. -/
theorem biseasonalSurvivalProb_two_of_two_le_of_pos_three
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : natPMF (μX ∗ μY) 2 = 0) (hs3 : 0 < natPMF (μX ∗ μY) 3) {u : ℕ} (hu : 2 ≤ u) :
    biseasonalSurvivalProb μX μY 2 u = (1 / natPMF (μX ∗ μY) 3) *
      (biseasonalSurvivalProb μX μY 2 (u - 1) +
        (natPMF μX (u + 2) * natPMF μY 0 + natPMF μX (u + 1) * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        natPMF μX (u + 1) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 -
        ∑ k ∈ Finset.Icc 1 (u - 1),
          natPMF (μX ∗ μY) (u + 3 - k) * biseasonalSurvivalProb μX μY 2 k) := by
  have hsys := natPMF_conv_zero_mul_biseasonalSurvivalProb μX μY (n := u + 3) (by omega)
  rw [hs0, zero_mul, show u + 3 - 4 = u - 1 by omega, show u + 3 - 1 = u + 2 by omega,
    show u + 3 - 2 = u + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ u + 2),
    show u + 3 - (u + 2) = 1 by omega, hs1, mul_zero, add_zero,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ u + 1), show u + 3 - (u + 1) = 2 by omega, hs2,
    mul_zero, add_zero, show u = (u - 1) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ (u - 1) + 1), show (u - 1) + 1 = u by omega,
    show u + 3 - u = 3 by omega] at hsys
  have hcomm : ∑ k ∈ Finset.Icc 1 (u - 1),
        biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (u + 3 - k) =
      ∑ k ∈ Finset.Icc 1 (u - 1),
        natPMF (μX ∗ μY) (u + 3 - k) * biseasonalSurvivalProb μX μY 2 k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm] at hsys
  apply mul_left_cancel₀ hs3.ne'
  rw [← mul_assoc, mul_one_div_cancel hs3.ne', one_mul]; linarith

/-- Under scenario `v.2` or `v.4`, $x_1 y_2 + x_0 y_3 > 0$. -/
theorem mul_add_mul_pos_of_v2_or_v4 (h : IsScenarioV2 μX μY ∨ IsScenarioV4 μX μY) :
    0 < natPMF μX 1 * natPMF μY 2 + natPMF μX 0 * natPMF μY 3 := by
  have hpos := h.elim IsScenarioV2.sub_two_pos IsScenarioV4.sub_two_pos
  rw [natPMF_conv_three_sub_two μX μY] at hpos; linarith

/-- Under scenario `v.2` or `v.4` and $\mathbb{E}S < 4$, $\varphi(0) = 4 - \mathbb{E}S$. -/
theorem biseasonalSurvivalProb_two_zero_eq_four_sub_of_v2_or_v4
    (h : IsScenarioV2 μX μY ∨ IsScenarioV4 μX μY) (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 0 = 4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY) := by
  have hinit := initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral hnet
  rcases h with h2 | h4
  · obtain ⟨hx0, hy0, hy1, -, -⟩ := (isScenarioV2_iff μX μY).mp h2
    rw [hx0, hy0, hy1] at hinit; linarith
  · obtain ⟨-, hy0, hy1, hy2, -⟩ := (isScenarioV4_iff μX μY).mp h4
    rw [hy0, hy1, hy2] at hinit; linarith

/-- Under scenario `v.2` or `v.4` and $\mathbb{E}S < 4$,
$\varphi(0) = \frac{4 - \mathbb{E}S}{1 + \overline{X}(1) y_1 / (x_1 y_2 + x_0 y_3)}$. -/
theorem biseasonalSurvivalProb_two_zero_of_v2_or_v4
    (h : IsScenarioV2 μX μY ∨ IsScenarioV4 μX μY) (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 0 = (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) /
      (1 + (natTail μX 1 * natPMF μY 1) /
        (natPMF μX 1 * natPMF μY 2 + natPMF μX 0 * natPMF μY 3)) := by
  have hy1 := h.elim (fun h2 ↦ ((isScenarioV2_iff μX μY).mp h2).2.2.1)
    (fun h4 ↦ ((isScenarioV4_iff μX μY).mp h4).2.2.1)
  rw [biseasonalSurvivalProb_two_zero_eq_four_sub_of_v2_or_v4 h hnet, hy1]; simp

private lemma biseasonalSurvivalProb_two_zero_eq_conv_sub_mul_one
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : natPMF (μX ∗ μY) 2 = 0) :
    biseasonalSurvivalProb μX μY 2 0 =
      (natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1) *
        biseasonalSurvivalProb μX μY 2 1 -
      natPMF μX 2 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 := by
  have hmain := biseasonalSurvivalProb_two_eq_sum_Icc μX μY 0
  rw [show 0 + 4 = 4 from rfl, show 0 + 3 = 3 from rfl, show 0 + 2 = 2 from rfl,
    sum_Icc_one_four] at hmain
  simp only [show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl,
    Nat.sub_self, hs0, hs1, hs2] at hmain; linarith

/-- Under scenario `v.2` or `v.4`, $\varphi(1) = \varphi(0) / (s_3 - x_3 y_0 - x_2 y_1)$. -/
theorem biseasonalSurvivalProb_two_one_eq_div_conv_sub_of_v2_or_v4
    (h : IsScenarioV2 μX μY ∨ IsScenarioV4 μX μY) :
    biseasonalSurvivalProb μX μY 2 1 = biseasonalSurvivalProb μX μY 2 0 /
      (natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 - natPMF μX 2 * natPMF μY 1) := by
  obtain ⟨hs0, hs1, hs2, -⟩ := (natPMF_conv_three_pos_iff_scenarios μX μY).mpr
    (h.elim (fun h2 ↦ Or.inr (Or.inl h2)) (fun h4 ↦ Or.inr (Or.inr (Or.inr h4))))
  have hy0 := h.elim (fun h2 ↦ ((isScenarioV2_iff μX μY).mp h2).2.1)
    (fun h4 ↦ ((isScenarioV4_iff μX μY).mp h4).2.1)
  have hpos := h.elim IsScenarioV2.sub_two_pos IsScenarioV4.sub_two_pos
  have h0 := biseasonalSurvivalProb_two_zero_eq_conv_sub_mul_one hs0 hs1 hs2
  have hz : natPMF μX 2 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 = 0 := by rw [hy0]; ring
  rw [eq_div_iff hpos.ne']; linarith

/-- Under scenario `v.2` or `v.4`, $\varphi(1) = \varphi(0) / (x_1 y_2 + x_0 y_3)$. -/
theorem biseasonalSurvivalProb_two_one_of_v2_or_v4
    (h : IsScenarioV2 μX μY ∨ IsScenarioV4 μX μY) :
    biseasonalSurvivalProb μX μY 2 1 = biseasonalSurvivalProb μX μY 2 0 /
      (natPMF μX 1 * natPMF μY 2 + natPMF μX 0 * natPMF μY 3) := by
  rw [biseasonalSurvivalProb_two_one_eq_div_conv_sub_of_v2_or_v4 h,
    natPMF_conv_three_sub_two μX μY, add_comm]

/-- Under scenario `v.1`, $\varphi(0) = 0$. -/
theorem IsScenarioV1.biseasonalSurvivalProb_two_zero (h : IsScenarioV1 μX μY) :
    biseasonalSurvivalProb μX μY 2 0 = 0 := by
  obtain ⟨hs0, hs1, hs2, -⟩ := (natPMF_conv_three_pos_iff_scenarios μX μY).mpr (Or.inl h)
  have h0 := biseasonalSurvivalProb_two_zero_eq_conv_sub_mul_one hs0 hs1 hs2
  rw [h.sub_two_eq_zero, ((isScenarioV1_iff μX μY).mp h).2.1] at h0; linarith

/-- Under scenario `v.1` and $\mathbb{E}S < 4$, $\varphi(1) = (4 - \mathbb{E}S) / y_1$. -/
theorem IsScenarioV1.biseasonalSurvivalProb_two_one (h : IsScenarioV1 μX μY)
    (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 1 = (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) / natPMF μY 1 := by
  obtain ⟨hx0, hy0, -, hy1_pos, -⟩ := (isScenarioV1_iff μX μY).mp h
  have hinit := initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral hnet
  rw [h.biseasonalSurvivalProb_two_zero, hx0, hy0] at hinit
  rw [eq_div_iff hy1_pos.ne']; linarith

/-- Under scenario `v.3`, $\varphi(0) = 0$. -/
theorem IsScenarioV3.biseasonalSurvivalProb_two_zero (h : IsScenarioV3 μX μY) :
    biseasonalSurvivalProb μX μY 2 0 = 0 := by
  obtain ⟨hs0, hs1, hs2, -⟩ :=
    (natPMF_conv_three_pos_iff_scenarios μX μY).mpr (Or.inr (Or.inr (Or.inl h)))
  have h0 := biseasonalSurvivalProb_two_zero_eq_conv_sub_mul_one hs0 hs1 hs2
  rw [h.sub_two_eq_zero, ((isScenarioV3_iff μX μY).mp h).2.2.2.1] at h0; linarith

/-- Under scenario `v.3`, $\varphi(1) = 0$. -/
theorem IsScenarioV3.biseasonalSurvivalProb_two_one (h : IsScenarioV3 μX μY) :
    biseasonalSurvivalProb μX μY 2 1 = 0 := by
  obtain ⟨hs0, hs1, hs2, -⟩ :=
    (natPMF_conv_three_pos_iff_scenarios μX μY).mpr (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨hx0, -, hx1, hx2, -⟩ := (isScenarioV3_iff μX μY).mp h
  have hmain := biseasonalSurvivalProb_two_eq_sum_Icc μX μY 1
  rw [show 1 + 4 = 5 from rfl, show 1 + 3 = 4 from rfl, show 1 + 2 = 3 from rfl,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 5), sum_Icc_one_four] at hmain
  simp only [show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl, show 5 - 3 = 2 from rfl,
    show 5 - 4 = 1 from rfl, Nat.sub_self, hs0, hs1, hs2] at hmain
  have hs3_eq : natPMF (μX ∗ μY) 3 = natPMF μX 3 * natPMF μY 0 := by linarith [h.sub_one_eq_zero]
  have hs4_eq : natPMF (μX ∗ μY) 4 = natPMF μX 3 * natPMF μY 1 + natPMF μX 4 * natPMF μY 0 := by
    rw [natPMF_conv_four μX μY, hx0, hx1, hx2]; ring
  rw [hs3_eq, hs4_eq] at hmain; linarith

/-- Under scenario `v.3` and $\mathbb{E}S < 4$, $\varphi(2) = (4 - \mathbb{E}S) / y_0$. -/
theorem IsScenarioV3.biseasonalSurvivalProb_two_two (h : IsScenarioV3 μX μY)
    (hnet : HasNetProfitCondition μX μY) :
    biseasonalSurvivalProb μX μY 2 2 = (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) / natPMF μY 0 := by
  obtain ⟨hx0, hy0_pos, -, -, -⟩ := (isScenarioV3_iff μX μY).mp h
  have hinit := initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral hnet
  rw [h.biseasonalSurvivalProb_two_zero, h.biseasonalSurvivalProb_two_one, hx0] at hinit
  rw [eq_div_iff hy0_pos.ne']; linarith

/-- Unified closed-form initial-value and recurrence statement when $s_0 = s_1 = s_2 = 0$,
$s_3 > 0$, and $\mathbb{E}S < 4$, decomposing exhaustively into scenarios `v.2`/`v.4`, `v.1`,
and `v.3` together with the remaining-values recurrence for `2 ≤ u`. -/
theorem biseasonalSurvivalProb_two_T_0x0
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : natPMF (μX ∗ μY) 2 = 0) (hs3 : 0 < natPMF (μX ∗ μY) 3)
    (hnet : HasNetProfitCondition μX μY) :
    (((IsScenarioV2 μX μY ∨ IsScenarioV4 μX μY) ∧
        biseasonalSurvivalProb μX μY 2 0 = (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) /
          (1 + (natTail μX 1 * natPMF μY 1) /
            (natPMF μX 1 * natPMF μY 2 + natPMF μX 0 * natPMF μY 3)) ∧
        biseasonalSurvivalProb μX μY 2 1 = biseasonalSurvivalProb μX μY 2 0 /
          (natPMF μX 1 * natPMF μY 2 + natPMF μX 0 * natPMF μY 3)) ∨
      (IsScenarioV1 μX μY ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
        biseasonalSurvivalProb μX μY 2 1 =
          (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) / natPMF μY 1) ∨
      (IsScenarioV3 μX μY ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
        biseasonalSurvivalProb μX μY 2 1 = 0 ∧
        biseasonalSurvivalProb μX μY 2 2 =
          (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) / natPMF μY 0)) ∧
    (∀ u : ℕ, 2 ≤ u → biseasonalSurvivalProb μX μY 2 u = (1 / natPMF (μX ∗ μY) 3) *
      (biseasonalSurvivalProb μX μY 2 (u - 1) +
        (natPMF μX (u + 2) * natPMF μY 0 + natPMF μX (u + 1) * natPMF μY 1) *
          biseasonalSurvivalProb μX μY 2 1 +
        natPMF μX (u + 1) * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 2 -
        ∑ k ∈ Finset.Icc 1 (u - 1),
          natPMF (μX ∗ μY) (u + 3 - k) * biseasonalSurvivalProb μX μY 2 k)) := by
  refine ⟨?_, fun u hu ↦ biseasonalSurvivalProb_two_of_two_le_of_pos_three hs0 hs1 hs2 hs3 hu⟩
  rcases (natPMF_conv_three_pos_iff_scenarios μX μY).mp ⟨hs0, hs1, hs2, hs3⟩ with
    hv1 | hv2 | hv3 | hv4
  · exact Or.inr (Or.inl ⟨hv1, hv1.biseasonalSurvivalProb_two_zero,
      hv1.biseasonalSurvivalProb_two_one hnet⟩)
  · exact Or.inl ⟨Or.inl hv2, biseasonalSurvivalProb_two_zero_of_v2_or_v4 (Or.inl hv2) hnet,
      biseasonalSurvivalProb_two_one_of_v2_or_v4 (Or.inl hv2)⟩
  · exact Or.inr (Or.inr ⟨hv3, hv3.biseasonalSurvivalProb_two_zero,
      hv3.biseasonalSurvivalProb_two_one, hv3.biseasonalSurvivalProb_two_two hnet⟩)
  · exact Or.inl ⟨Or.inr hv4, biseasonalSurvivalProb_two_zero_of_v2_or_v4 (Or.inr hv4) hnet,
      biseasonalSurvivalProb_two_one_of_v2_or_v4 (Or.inr hv4)⟩

end ScalarSystemThree

/-- Process-level remaining-values recurrence on an arbitrary probability space `(Ω, P)` when
$s_0 = s_1 = s_2 = 0$ and $s_3 > 0$. -/
theorem IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_two_le_of_pos_three
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : natPMF (μX ∗ μY) 2 = 0) (hs3 : 0 < natPMF (μX ∗ μY) 3) {u : ℕ} (hu : 2 ≤ u) :
    P.real (biseasonalSurvivalEvent u 2 Z) = (1 / natPMF (μX ∗ μY) 3) *
      (P.real (biseasonalSurvivalEvent (u - 1) 2 Z) +
        (natPMF μX (u + 2) * natPMF μY 0 + natPMF μX (u + 1) * natPMF μY 1) *
          P.real (biseasonalSurvivalEvent 1 2 Z) +
        natPMF μX (u + 1) * natPMF μY 0 * P.real (biseasonalSurvivalEvent 2 2 Z) -
        ∑ k ∈ Finset.Icc 1 (u - 1),
          natPMF (μX ∗ μY) (u + 3 - k) * P.real (biseasonalSurvivalEvent k 2 Z)) := by
  have _ := isProbabilityMeasure_of_hasLaw (hZ.hasLaw_odd 0)
  have _ := isProbabilityMeasure_of_hasLaw (hZ.hasLaw_even 0)
  simp_rw [hZ.measureReal_survivalEvent _ 2]
  exact biseasonalSurvivalProb_two_of_two_le_of_pos_three hs0 hs1 hs2 hs3 hu

/-- Non-degenerate probability measures `μX, μY` in scenario `v.2` satisfying
`HasNetProfitCondition` for which $x_1 y_0 + x_0 y_3 = 0$ while $\varphi(0) > 0$ and
$\varphi(1) > 0$, witnessing both $(x_1 y_0 + x_0 y_3) \varphi(1) \ne \varphi(0)$ and
$\varphi(1) \ne \varphi(0) / (x_1 y_0 + x_0 y_3)$. -/
theorem exists_isScenarioV2_biseasonalSurvivalProb_one_ne_printed :
    ∃ μX μY : Measure ℕ, IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      IsScenarioV2 μX μY ∧ 0 < natPMF μX 2 ∧ 0 < natPMF μY 3 ∧ HasNetProfitCondition μX μY ∧
      (natPMF μX 1 * natPMF μY 0 + natPMF μX 0 * natPMF μY 3) *
          biseasonalSurvivalProb μX μY 2 1 ≠ biseasonalSurvivalProb μX μY 2 0 ∧
      biseasonalSurvivalProb μX μY 2 1 ≠ biseasonalSurvivalProb μX μY 2 0 /
        (natPMF μX 1 * natPMF μY 0 + natPMF μX 0 * natPMF μY 3) := by
  let μX := twoPointMeasure (3 / 4) 1 2
  let μY := twoPointMeasure (3 / 4) 2 3
  have hprobX := isProbabilityMeasure_twoPointMeasure (p := 3 / 4) (by norm_num) (by norm_num) 1 2
  have hprobY := isProbabilityMeasure_twoPointMeasure (p := 3 / 4) (by norm_num) (by norm_num) 2 3
  have hpX := natPMF_twoPointMeasure (p := 3 / 4) (by norm_num) (by norm_num)
    (a := 1) (b := 2) (by decide)
  have hpY := natPMF_twoPointMeasure (p := 3 / 4) (by norm_num) (by norm_num)
    (a := 2) (b := 3) (by decide)
  have hx0 : natPMF μX 0 = 0 := by rw [hpX]; norm_num
  have hx1 : natPMF μX 1 = 3 / 4 := by rw [hpX]; norm_num
  have hx2 : natPMF μX 2 = 1 / 4 := by rw [hpX]; norm_num
  have hy0 : natPMF μY 0 = 0 := by rw [hpY]; norm_num
  have hy1 : natPMF μY 1 = 0 := by rw [hpY]; norm_num
  have hy2 : natPMF μY 2 = 3 / 4 := by rw [hpY]; norm_num
  have hy3 : natPMF μY 3 = 1 / 4 := by rw [hpY]; norm_num
  have hv2 := (isScenarioV2_iff μX μY).mpr ⟨hx0, hy0, hy1, by linarith, by linarith⟩
  have hlint_conv : (∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(μX ∗ μY)) = ENNReal.ofReal (7 / 2) := by
    rw [lintegral_natCast_conv μX μY,
      lintegral_natCast_twoPointMeasure (by norm_num) (by norm_num) 1 2,
      lintegral_natCast_twoPointMeasure (by norm_num) (by norm_num) 2 3,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hnpc : HasNetProfitCondition μX μY := by
    rw [hasNetProfitCondition_def, hlint_conv, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hint_conv : (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) = 7 / 2 := by
    rw [integral_natCast_eq_toReal_lintegral hnpc.integrable, hlint_conv,
      ENNReal.toReal_ofReal (by norm_num)]
  have hφ0 : biseasonalSurvivalProb μX μY 2 0 = 1 / 2 := by
    rw [biseasonalSurvivalProb_two_zero_eq_four_sub_of_v2_or_v4 (Or.inl hv2) hnpc, hint_conv]
    norm_num
  have hφ1 : biseasonalSurvivalProb μX μY 2 1 = 8 / 9 := by
    rw [biseasonalSurvivalProb_two_one_of_v2_or_v4 (Or.inl hv2), hφ0, hx0, hx1, hy2, hy3]
    norm_num
  refine ⟨μX, μY, hprobX, hprobY, hv2, by linarith, by linarith, hnpc, ?_, ?_⟩ <;>
    { rw [hx0, hy0, hφ0, hφ1]; norm_num }

end Papers.arxiv_2104_14771
