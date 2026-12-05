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

public import Papers.arxiv_2104_14771.DisplacedPoisson
public import Papers.arxiv_2104_14771.FiniteTime
public import Papers.arxiv_2104_14771.UltimateCore

/-!
# Violated Net Profit Condition and Displaced Poisson Instantiations

This module classifies ultimate-time survival probabilities $\varphi(u)$ for the bi-seasonal
discrete-time risk model at income rate $\kappa = 2$ when the net profit condition $\mathbb{E}S < 4$
is violated ($\mathbb{E}S \ge 4$), and instantiates the model on displaced Poisson claim
distributions $\mathcal{P}(r, \xi)$ across all support scenarios and numerical examples studied by
Alencenovič and Grigutis.

## Main declarations

- `four_le_lintegral_of_natPMF_conv_eq_zero`, `not_hasNetProfitCondition_of_natPMF_conv_eq_zero`,
  `four_lt_lintegral_of_natPMF_conv_eq_zero`: $s_0 = \dots = s_3 = 0 \implies \mathbb{E}S \ge 4$
  (and $\mathbb{E}S > 4$ when $s_4 < 1$).
- `biseasonalSurvivalProb_two_eq_zero_of_four_lt_lintegral`,
  `biseasonalSurvivalProb_two_eq_zero_of_four_lt_integral`,
  `biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_four`,
  `biseasonalSurvivalProb_two_eq_zero_of_integral_eq_four`: guaranteed ruin $\varphi(u) = 0$ when
  $\mathbb{E}S > 4$ or when $\mathbb{E}S = 4$ and $s_4 < 1$.
- `natPMF_eq_one_iff_eq_dirac`, `ae_biseasonalLaw_of_natPMF_eq_one`, `natPMF_conv_four_eq_one_iff`,
  `lintegral_natCast_conv_eq_four_of_natPMF_four_eq_one`,
  `biseasonalSurvivalProb_two_of_natPMF_four_zero`,
  `biseasonalSurvivalProb_two_of_natPMF_three_one`,
  `biseasonalSurvivalProb_two_of_natPMF_two_or_one_or_zero`,
  `biseasonalSurvivalProb_two_of_natPMF_conv_four_eq_one`,
  `biseasonalSurvivalProb_two_of_not_hasNetProfitCondition`,
  `IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_not_netProfit`: degenerate ($s_4 = 1$) and
  unified violated-net-profit survival classifications.
- `exists_displacedPoissonMeasure_system_four_sign_ne`,
  `displacedPoissonMeasure_one_zero_two_zero_props`,
  `displacedPoissonMeasure_one_one_nineteen_tenths_zero_props`,
  `displacedPoissonMeasure_one_one_nine_tenths_one_props`,
  `displacedPoissonMeasure_half_two_third_one_props`,
  `displacedPoissonMeasure_half_one_third_two_props`,
  `displacedPoissonMeasure_two_one_one_one_props`,
  `displacedPoissonMeasure_two_zero_two_zero_props`: displaced Poisson instantiations and witnesses.

## Source correspondence

Anchored to `Bi-seasonal_discrete_time_risk_model_with_income_rate_two.tex` (`arXiv:2104.14771v1`):
- Vanishing prefix $s_0 = \dots = s_3 = 0 \implies \mathbb{E}S \ge 4$ (Section 2, line 483):
  `four_le_lintegral_of_natPMF_conv_eq_zero`, `not_hasNetProfitCondition_of_natPMF_conv_eq_zero`,
  `four_lt_lintegral_of_natPMF_conv_eq_zero`.
- Violated net profit classification (Theorem 6, Eqs. (20)–(21), Section 2 lines 484–498,
  Section 3 lines 798–826):
  `biseasonalSurvivalProb_two_eq_zero_of_four_lt_lintegral`,
  `biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_four`, `natPMF_conv_four_eq_one_iff`,
  `biseasonalSurvivalProb_two_of_natPMF_four_zero`,
  `biseasonalSurvivalProb_two_of_natPMF_three_one`,
  `biseasonalSurvivalProb_two_of_natPMF_two_or_one_or_zero`,
  `biseasonalSurvivalProb_two_of_not_hasNetProfitCondition`,
  `IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_not_netProfit`.
- Displaced Poisson examples (Examples 1–5, Tables 1–5, Section 4 lines 840–970):
  `displacedPoissonMeasure_one_zero_two_zero_props` (Example 1),
  `displacedPoissonMeasure_one_one_nineteen_tenths_zero_props` (Example 2),
  `displacedPoissonMeasure_one_one_nine_tenths_one_props` (Example 3),
  `displacedPoissonMeasure_half_two_third_one_props` (Example 4),
  `displacedPoissonMeasure_half_one_third_two_props` (Table 4),
  `displacedPoissonMeasure_two_one_one_one_props` (Example 5),
  `displacedPoissonMeasure_two_zero_two_zero_props` (critical non-degenerate witness).

## Formalization notes

- In `arXiv:2104.14771v1`, Section 1, line 175 (Eq. (3)), the general-$n$ equation prints
  $-\varphi(n - 4)$ instead of $+\varphi(n - 4)$ on the right-hand side;
  `Papers.arxiv_2104_14771.exists_displacedPoissonMeasure_system_four_sign_ne` witnesses at
  $n = 4$ on $X, Y \sim \mathcal{P}(1/4, 0)$ ($s_0 > 0$, $\mathbb{E}S = 1/2 < 4$) that the
  $-\varphi(n - 4)$ form does not hold.
- In `arXiv:2104.14771v1`, Section 4, Example 4 (line 918) and Table 4 (lines 928–940), the text
  specifies $X \sim \mathcal{P}(1/2, 2)$ and $Y \sim \mathcal{P}(1/3, 1)$ (scenario `v.1`), for
  which $W(1) = 2 - X_1 \le 0$ at $u = 0$ gives $\varphi(0, T) = 0$ for all $T \ge 1$ and
  $\varphi(0) = 0$ (`Papers.arxiv_2104_14771.displacedPoissonMeasure_half_two_third_one_props`).
  The $u = 0$ entries $\varphi(0, 1) \approx 0.607 = e^{-1/2}$ and $\varphi(0) \approx 0.167 = 1/6$
  in Table 4 match instead the swapped-shift `v.2` pair $X \sim \mathcal{P}(1/2, 1)$ and
  $Y \sim \mathcal{P}(1/3, 2)$
  (`Papers.arxiv_2104_14771.displacedPoissonMeasure_half_one_third_two_props`).
-/

public section

namespace Papers.arxiv_2104_14771

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

/-! ### Vanishing low-order convolution masses and failure of the net profit condition -/

section ZeroPrefixExpectation
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

private lemma measure_Ioi_eq_one_of_natCDF_eq_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {u : ℕ} (h : natCDF μ u = 0) : μ (Set.Ioi u) = 1 := by
  have hreal : μ.real (Set.Ioi u) = 1 := by
    rw [← natTail_eq_measureReal_Ioi, natTail_def, h, sub_zero]
  rw [← ofReal_measureReal (μ := μ) (s := Set.Ioi u), hreal, ENNReal.ofReal_one]

private lemma natCDF_zero_through_three_of_natPMF_eq_zero {μ : Measure ℕ} [IsFiniteMeasure μ]
    (h0 : natPMF μ 0 = 0) (h1 : natPMF μ 1 = 0) (h2 : natPMF μ 2 = 0) (h3 : natPMF μ 3 = 0) :
    natCDF μ 0 = 0 ∧ natCDF μ 1 = 0 ∧ natCDF μ 2 = 0 ∧ natCDF μ 3 = 0 := by
  have hc0 : natCDF μ 0 = 0 := by rw [natCDF_zero, h0]
  have hc1 : natCDF μ 1 = 0 := by rw [natCDF_succ μ 0, hc0, h1, add_zero]
  have hc2 : natCDF μ 2 = 0 := by rw [natCDF_succ μ 1, hc1, h2, add_zero]
  exact ⟨hc0, hc1, hc2, by rw [natCDF_succ μ 2, hc2, h3, add_zero]⟩

/-- If $s_0 = s_1 = s_2 = s_3 = 0$ for $S = X + Y$, then $\mathbb{E}S \ge 4$ in `ENNReal`. -/
theorem four_le_lintegral_of_natPMF_conv_eq_zero
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : natPMF (μX ∗ μY) 2 = 0) (hs3 : natPMF (μX ∗ μY) 3 = 0) :
    4 ≤ ∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY) := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := natCDF_zero_through_three_of_natPMF_eq_zero hs0 hs1 hs2 hs3
  rw [lintegral_natCast_eq_tsum_Ioi]
  calc
    (4 : ENNReal) = ∑ u ∈ Finset.range 4, (μX ∗ μY) (Set.Ioi u) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, measure_Ioi_eq_one_of_natCDF_eq_zero hc0,
        measure_Ioi_eq_one_of_natCDF_eq_zero hc1, measure_Ioi_eq_one_of_natCDF_eq_zero hc2,
        measure_Ioi_eq_one_of_natCDF_eq_zero hc3]
      norm_num
    _ ≤ ∑' u : ℕ, (μX ∗ μY) (Set.Ioi u) := sum_le_tsum (Finset.range 4)

/-- If $s_0 = s_1 = s_2 = s_3 = 0$, the net profit condition $\mathbb{E}S < 4$ fails. -/
theorem not_hasNetProfitCondition_of_natPMF_conv_eq_zero
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : natPMF (μX ∗ μY) 2 = 0) (hs3 : natPMF (μX ∗ μY) 3 = 0) :
    ¬ HasNetProfitCondition μX μY :=
  (not_hasNetProfitCondition_iff μX μY).mpr
    (four_le_lintegral_of_natPMF_conv_eq_zero hs0 hs1 hs2 hs3)

/-- If $s_0 = s_1 = s_2 = s_3 = 0$ and $s_4 < 1$, then $\mathbb{E}S > 4$ strictly in `ENNReal`. -/
theorem four_lt_lintegral_of_natPMF_conv_eq_zero
    (hs0 : natPMF (μX ∗ μY) 0 = 0) (hs1 : natPMF (μX ∗ μY) 1 = 0)
    (hs2 : natPMF (μX ∗ μY) 2 = 0) (hs3 : natPMF (μX ∗ μY) 3 = 0)
    (hs4 : natPMF (μX ∗ μY) 4 < 1) :
    4 < ∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY) := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := natCDF_zero_through_three_of_natPMF_eq_zero hs0 hs1 hs2 hs3
  have hIoi4 : (μX ∗ μY) (Set.Ioi 4) = ENNReal.ofReal (1 - natPMF (μX ∗ μY) 4) := by
    rw [← ofReal_measureReal (μ := μX ∗ μY) (s := Set.Ioi 4), ← natTail_eq_measureReal_Ioi,
      natTail_def, natCDF_succ (μX ∗ μY) 3, hc3, zero_add]
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 - natPMF (μX ∗ μY) 4) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  rw [lintegral_natCast_eq_tsum_Ioi]
  calc
    (4 : ENNReal) < 4 + ENNReal.ofReal (1 - natPMF (μX ∗ μY) 4) :=
      ENNReal.lt_add_right (by norm_num) hpos.ne'
    _ = ∑ u ∈ Finset.range 5, (μX ∗ μY) (Set.Ioi u) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, measure_Ioi_eq_one_of_natCDF_eq_zero hc0,
        measure_Ioi_eq_one_of_natCDF_eq_zero hc1, measure_Ioi_eq_one_of_natCDF_eq_zero hc2,
        measure_Ioi_eq_one_of_natCDF_eq_zero hc3, hIoi4]
      norm_num
    _ ≤ ∑' u : ℕ, (μX ∗ μY) (Set.Ioi u) := sum_le_tsum (Finset.range 5)

end ZeroPrefixExpectation

/-! ### Supercritical case $\mathbb{E}S > 4$: guaranteed ruin -/

section FourLtExpectation
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- When $S = X + Y$ is integrable and $\mathbb{E}S > 4$, $\varphi(\infty) = 0$ at $\kappa = 2$. -/
theorem biseasonalUltimateLimit_two_eq_zero_of_four_lt_integral
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY))
    (hgt : 4 < ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) :
    biseasonalUltimateLimit μX μY 2 = 0 := by
  have heq := initial_biseasonalSurvivalProb_pmf_eq_mul_ultimateLimit hInt
  have hφ := biseasonalSurvivalProb_nonneg μX μY 2
  have hc1 : 0 ≤ natPMF μX 0 * natPMF μY 2 + natPMF μY 0 + natPMF μY 1 := by
    positivity [natPMF_nonneg μX 0, natPMF_nonneg μY 0, natPMF_nonneg μY 1, natPMF_nonneg μY 2]
  have hc2 : 0 ≤ natPMF μX 0 * natPMF μY 1 + natPMF μY 0 := by
    positivity [natPMF_nonneg μX 0, natPMF_nonneg μY 0, natPMF_nonneg μY 1]
  have hc3 : 0 ≤ natPMF μX 0 * natPMF μY 0 :=
    mul_nonneg (natPMF_nonneg μX 0) (natPMF_nonneg μY 0)
  have hlhs : 0 ≤ (4 - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) * biseasonalUltimateLimit μX μY 2 := by
    rw [← heq]; positivity [hφ 0, hφ 1, hφ 2, hφ 3]
  by_contra hne
  have hpos := lt_of_le_of_ne (biseasonalUltimateLimit_nonneg μX μY 2) (Ne.symm hne)
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hgt) hpos]

/-- When $S = X + Y$ is integrable and $\mathbb{E}S > 4$, $\varphi(u) = 0$ for all `u : ℕ` at
income rate $\kappa = 2$. -/
theorem biseasonalSurvivalProb_two_eq_zero_of_four_lt_integral
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY))
    (hgt : 4 < ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u = 0 :=
  le_antisymm ((biseasonalSurvivalProb_le_ultimateLimit μX μY 2 u).trans_eq
    (biseasonalUltimateLimit_two_eq_zero_of_four_lt_integral hInt hgt))
    (biseasonalSurvivalProb_nonneg μX μY 2 u)

/-- Whenever $4 < \int^- m, m \, d(\mu_X * \mu_Y)$, $\varphi(u) = 0$ for all `u : ℕ` at
income rate $\kappa = 2$. -/
theorem biseasonalSurvivalProb_two_eq_zero_of_four_lt_lintegral
    (hgt : 4 < ∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u = 0 := by
  by_cases hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)
  · rcases (four_lt_lintegral_natCast_iff (μX ∗ μY)).mp hgt with hnot | hgt_real
    · exact absurd hInt hnot
    · exact biseasonalSurvivalProb_two_eq_zero_of_four_lt_integral hInt hgt_real u
  · rw [integrable_natCast_iff_lintegral_lt_top, not_lt, top_le_iff] at hInt
    exact biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_top hInt u

/-- Whenever $4 < \int^- m, m \, d(\mu_X * \mu_Y)$, $\varphi(\infty) = 0$ at $\kappa = 2$. -/
theorem biseasonalUltimateLimit_two_eq_zero_of_four_lt_lintegral
    (hgt : 4 < ∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) :
    biseasonalUltimateLimit μX μY 2 = 0 := by
  rw [biseasonalUltimateLimit_def]
  simp [biseasonalSurvivalProb_two_eq_zero_of_four_lt_lintegral hgt]

end FourLtExpectation

/-! ### Critical non-degenerate case $\mathbb{E}S = 4$ and $s_4 < 1$: guaranteed ruin -/

section CriticalNonDegenerate
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

private lemma biseasonalSurvivalProb_two_eq_zero_of_lowest_conv_pos {m : ℕ} (hm : m ≤ 3)
    (hzero : ∀ j < m, natPMF (μX ∗ μY) j = 0) (hpos : 0 < natPMF (μX ∗ μY) m)
    (hφ012 : ∀ k ≤ 2, biseasonalSurvivalProb μX μY 2 k = 0)
    (hbase : ∀ k < 4 - m, biseasonalSurvivalProb μX μY 2 k = 0) (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u = 0 := by
  induction u using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 4 - m
    · exact hbase n hn
    · let v : ℕ := n - (4 - m)
      have hrec := biseasonalSurvivalProb_two_eq_sum_Icc μX μY v
      rw [ih v (by omega), hφ012 1 (by decide), hφ012 2 (by decide), mul_zero, mul_zero,
        sub_zero, sub_zero] at hrec
      have hsum : ∑ k ∈ Finset.Icc 1 (v + 4),
            biseasonalSurvivalProb μX μY 2 k * natPMF (μX ∗ μY) (v + 4 - k) =
          biseasonalSurvivalProb μX μY 2 n * natPMF (μX ∗ μY) m := by
        rw [Finset.sum_eq_single n]
        · rw [show v + 4 - n = m by omega]
        · intro k hk hkn
          rw [Finset.mem_Icc] at hk
          rcases lt_or_gt_of_ne hkn with hlt | hgt
          · rw [ih k hlt, zero_mul]
          · rw [hzero (v + 4 - k) (by omega), mul_zero]
        · exact fun hn_not ↦ False.elim (hn_not (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      rw [hsum] at hrec
      exact (mul_eq_zero.mp hrec.symm).resolve_right hpos.ne'

private lemma eq_zero_of_mul_eq_zero_left {a b : ℝ} (ha : 0 < a) (hab : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp hab).resolve_left ha.ne'

private lemma eq_zero_of_neg_add_mul_zero {a b c : ℝ} (hpos : 0 < a - b)
    (h : 0 = (-a + b) * c) : c = 0 :=
  eq_zero_of_mul_eq_zero_left hpos (by rw [show (a - b) * c = -((-a + b) * c) by ring, ← h,
    neg_zero])

/-- In the critical non-degenerate case $\int^- m, m \, d(\mu_X * \mu_Y) = 4$ with $s_4 < 1$,
$\varphi(u) = 0$ for every initial reserve `u : ℕ` at income rate $\kappa = 2$. -/
theorem biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_four
    (heq4 : (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = 4)
    (hs4 : natPMF (μX ∗ μY) 4 < 1) (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u = 0 := by
  obtain ⟨hInt, hint4⟩ := (lintegral_natCast_eq_four_iff_integral (μX ∗ μY)).mp heq4
  have hinit := initial_biseasonalSurvivalProb_pmf_eq_mul_ultimateLimit hInt
  rw [hint4, sub_self, zero_mul] at hinit
  have hφ_mono := biseasonalSurvivalProb_mono μX μY 2
  have hφ_nn := biseasonalSurvivalProb_nonneg μX μY 2
  have ht1 : 0 ≤ (natPMF μX 0 * natPMF μY 2 + natPMF μY 0 + natPMF μY 1) *
      biseasonalSurvivalProb μX μY 2 1 :=
    mul_nonneg (by positivity [natPMF_nonneg μX 0, natPMF_nonneg μY 0, natPMF_nonneg μY 1,
      natPMF_nonneg μY 2]) (hφ_nn 1)
  have ht2 : 0 ≤ (natPMF μX 0 * natPMF μY 1 + natPMF μY 0) * biseasonalSurvivalProb μX μY 2 2 :=
    mul_nonneg (by positivity [natPMF_nonneg μX 0, natPMF_nonneg μY 0, natPMF_nonneg μY 1])
      (hφ_nn 2)
  have ht3 : 0 ≤ natPMF μX 0 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 3 :=
    mul_nonneg (mul_nonneg (natPMF_nonneg μX 0) (natPMF_nonneg μY 0)) (hφ_nn 3)
  have hφ0 : biseasonalSurvivalProb μX μY 2 0 = 0 := by linarith [hφ_nn 0]
  have hm1 : (natPMF μX 0 * natPMF μY 2 + natPMF μY 0 + natPMF μY 1) *
      biseasonalSurvivalProb μX μY 2 1 = 0 := by linarith [hφ_nn 0]
  have hm2 : (natPMF μX 0 * natPMF μY 1 + natPMF μY 0) *
      biseasonalSurvivalProb μX μY 2 2 = 0 := by linarith [hφ_nn 0]
  have hm3 : natPMF μX 0 * natPMF μY 0 * biseasonalSurvivalProb μX μY 2 3 = 0 := by
    linarith [hφ_nn 0]
  have h012 (h2 : biseasonalSurvivalProb μX μY 2 2 = 0) :
      ∀ k ≤ 2, biseasonalSurvivalProb μX μY 2 k = 0 := fun k hk ↦
    le_antisymm ((hφ_mono hk).trans_eq h2) (hφ_nn k)
  rcases eq_or_lt_of_le (natPMF_nonneg (μX ∗ μY) 0) with hs0 | hs0_pos
  · have hs0' : natPMF (μX ∗ μY) 0 = 0 := hs0.symm
    rcases eq_or_lt_of_le (natPMF_nonneg (μX ∗ μY) 1) with hs1 | hs1_pos
    · have hs1' : natPMF (μX ∗ μY) 1 = 0 := hs1.symm
      rcases eq_or_lt_of_le (natPMF_nonneg (μX ∗ μY) 2) with hs2 | hs2_pos
      · have hs2' : natPMF (μX ∗ μY) 2 = 0 := hs2.symm
        rcases eq_or_lt_of_le (natPMF_nonneg (μX ∗ μY) 3) with hs3 | hs3_pos
        · exact False.elim
            ((four_lt_lintegral_of_natPMF_conv_eq_zero hs0' hs1' hs2' hs3.symm hs4).ne' heq4)
        · have hφ2 : biseasonalSurvivalProb μX μY 2 2 = 0 := by
            have hsys4 := natPMF_conv_zero_mul_biseasonalSurvivalProb_four μX μY
            have hsys5 := natPMF_conv_zero_mul_biseasonalSurvivalProb_five μX μY
            simp only [hs0', hs1', hs2', hφ0, zero_mul, zero_add, sub_zero] at hsys4 hsys5
            have hv24 (hy0_z : natPMF μY 0 = 0)
                (h2 : 0 < natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0 -
                  natPMF μX 2 * natPMF μY 1)
                (h1 : 0 < natPMF (μX ∗ μY) 3 - natPMF μX 3 * natPMF μY 0) :
                biseasonalSurvivalProb μX μY 2 2 = 0 := by
              simp only [hy0_z, neg_zero, mul_zero, zero_mul, add_zero, sub_zero] at hsys4 h2
              have hφ1 := eq_zero_of_neg_add_mul_zero h2 hsys4
              simp only [hφ1, mul_zero, zero_add] at hsys5
              exact eq_zero_of_neg_add_mul_zero h1 hsys5
            rcases (natPMF_conv_three_pos_iff_scenarios μX μY).mp ⟨hs0', hs1', hs2', hs3_pos⟩ with
              hv1 | hv2 | hv3 | hv4
            · obtain ⟨_, _, _, hy1_p, _⟩ := (isScenarioV1_iff μX μY).mp hv1
              have hφ1 := eq_zero_of_mul_eq_zero_left
                (by linarith [mul_nonneg (natPMF_nonneg μX 0) (natPMF_nonneg μY 2),
                  natPMF_nonneg μY 0]) hm1
              simp only [hφ1, mul_zero, zero_add] at hsys5
              exact eq_zero_of_neg_add_mul_zero hv1.sub_one_pos hsys5
            · exact hv24 ((isScenarioV2_iff μX μY).mp hv2).2.1 hv2.sub_two_pos hv2.sub_one_pos
            · obtain ⟨_, hy0_p, _, _, _⟩ := (isScenarioV3_iff μX μY).mp hv3
              exact eq_zero_of_mul_eq_zero_left
                (by linarith [mul_nonneg (natPMF_nonneg μX 0) (natPMF_nonneg μY 1)]) hm2
            · exact hv24 ((isScenarioV4_iff μX μY).mp hv4).2.1 hv4.sub_two_pos hv4.sub_one_pos
          exact biseasonalSurvivalProb_two_eq_zero_of_lowest_conv_pos (m := 3) (by decide)
            (fun j hj ↦ by
              rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption)
            hs3_pos (h012 hφ2) (fun k hk ↦ h012 hφ2 k (by omega)) u
      · have hφ2 : biseasonalSurvivalProb μX μY 2 2 = 0 := by
          have hsys4 := natPMF_conv_zero_mul_biseasonalSurvivalProb_four μX μY
          simp only [hs0', hs1', hφ0, zero_mul, zero_add, sub_zero] at hsys4
          rcases (natPMF_conv_two_pos_iff_scenarios μX μY).mp ⟨hs0', hs1', hs2_pos⟩ with
            hs_1 | hs_2 | hs_3
          · obtain ⟨_, _, _, hy1_p⟩ := (isScenarioS1_iff μX μY).mp hs_1
            have hφ1 := eq_zero_of_mul_eq_zero_left (by
              linarith [mul_nonneg (natPMF_nonneg μX 0) (natPMF_nonneg μY 2), natPMF_nonneg μY 0])
              hm1
            simp only [hφ1, mul_zero, zero_add] at hsys4
            exact eq_zero_of_neg_add_mul_zero hs_1.sub_pos hsys4
          · obtain ⟨hx0_p, _, _, hy2_p⟩ := (isScenarioS2_iff μX μY).mp hs_2
            have hφ1 := eq_zero_of_mul_eq_zero_left
              (by linarith [mul_pos hx0_p hy2_p, natPMF_nonneg μY 0, natPMF_nonneg μY 1]) hm1
            simp only [hφ1, mul_zero, zero_add] at hsys4
            exact eq_zero_of_neg_add_mul_zero hs_2.sub_pos hsys4
          · obtain ⟨_, hy0_p, _, _⟩ := (isScenarioS3_iff μX μY).mp hs_3
            exact eq_zero_of_mul_eq_zero_left
              (by linarith [mul_nonneg (natPMF_nonneg μX 0) (natPMF_nonneg μY 1)]) hm2
        exact biseasonalSurvivalProb_two_eq_zero_of_lowest_conv_pos (m := 2) (by decide)
          (fun j hj ↦ by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption)
          hs2_pos (h012 hφ2) (fun k hk ↦ h012 hφ2 k (by omega)) u
    · have hc2_pos : 0 < natPMF μX 0 * natPMF μY 1 + natPMF μY 0 := by
        have hle := mul_le_of_le_one_left (natPMF_nonneg μY 0) (natPMF_le_one μX 1)
        linarith [natPMF_conv_one μX μY]
      have hφ2 := eq_zero_of_mul_eq_zero_left hc2_pos hm2
      exact biseasonalSurvivalProb_two_eq_zero_of_lowest_conv_pos (m := 1) (by decide)
        (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj]; exact hs0')
        hs1_pos (h012 hφ2) (fun k hk ↦ h012 hφ2 k (by omega)) u
  · have hc3_pos : 0 < natPMF μX 0 * natPMF μY 0 := by rwa [← natPMF_conv_zero]
    have hφ3 := eq_zero_of_mul_eq_zero_left hc3_pos hm3
    have h0123 : ∀ k ≤ 3, biseasonalSurvivalProb μX μY 2 k = 0 := fun k hk ↦
      le_antisymm ((hφ_mono hk).trans_eq hφ3) (hφ_nn k)
    exact biseasonalSurvivalProb_two_eq_zero_of_lowest_conv_pos (m := 0) (by decide)
      (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) hs0_pos (fun k hk ↦ h0123 k (by omega))
      (fun k hk ↦ h0123 k (by omega)) u

/-- When $\int^- m, m \, d(\mu_X * \mu_Y) = 4$ and $s_4 < 1$, $\varphi(\infty) = 0$ at $\kappa = 2$.
-/
theorem biseasonalUltimateLimit_two_eq_zero_of_lintegral_eq_four
    (heq4 : (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = 4) (hs4 : natPMF (μX ∗ μY) 4 < 1) :
    biseasonalUltimateLimit μX μY 2 = 0 := by
  rw [biseasonalUltimateLimit_def]
  simp [biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_four heq4 hs4]

/-- Bochner-integral form of `biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_four`. -/
theorem biseasonalSurvivalProb_two_eq_zero_of_integral_eq_four
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY))
    (heq4 : (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) = 4) (hs4 : natPMF (μX ∗ μY) 4 < 1) (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u = 0 :=
  biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_four
    ((lintegral_natCast_eq_four_iff_integral (μX ∗ μY)).mpr ⟨hInt, heq4⟩) hs4 u

/-- Bochner-integral form of `biseasonalUltimateLimit_two_eq_zero_of_lintegral_eq_four`. -/
theorem biseasonalUltimateLimit_two_eq_zero_of_integral_eq_four
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY))
    (heq4 : (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) = 4) (hs4 : natPMF (μX ∗ μY) 4 < 1) :
    biseasonalUltimateLimit μX μY 2 = 0 :=
  biseasonalUltimateLimit_two_eq_zero_of_lintegral_eq_four
    ((lintegral_natCast_eq_four_iff_integral (μX ∗ μY)).mpr ⟨hInt, heq4⟩) hs4

end CriticalNonDegenerate

/-! ### Critical degenerate case $s_4 = 1$ and master violated-net-profit theorem -/

/-- A probability measure `μ` on `ℕ` assigns unit point mass `natPMF μ a = 1` to `a` if and only if
`μ = Measure.dirac a`. -/
theorem natPMF_eq_one_iff_eq_dirac (μ : Measure ℕ) [IsProbabilityMeasure μ] (a : ℕ) :
    natPMF μ a = 1 ↔ μ = Measure.dirac a := by
  refine ⟨fun ha ↦ Measure.ext fun s _ ↦ ?_, fun hμ ↦ by rw [hμ, natPMF_def]; simp⟩
  have hsing : μ {a} = 1 := by rw [← ofReal_natPMF, ha, ENNReal.ofReal_one]
  have hcompl : μ ({a}ᶜ) = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton a), hsing, tsub_self]
  by_cases has : a ∈ s
  · rw [Measure.dirac_apply_of_mem has]
    exact le_antisymm prob_le_one (hsing ▸ measure_mono (Set.singleton_subset_iff.mpr has))
  · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem has]
    have hsub : s ⊆ {a}ᶜ := fun x hx ↦
      Set.mem_compl_singleton_iff.mpr fun hxa ↦ has (hxa ▸ hx)
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hcompl)

private lemma ae_eq_of_hasLaw_of_natPMF_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {μ : Measure ℕ} {a : ℕ}
    (hX : HasLaw X μ P) (ha : natPMF μ a = 1) : ∀ᵐ ω ∂P, X ω = a := by
  have hm : NullMeasurableSet {ω | X ω = a} P :=
    hX.aemeasurable.nullMeasurable (measurableSet_singleton a)
  have hprob : P {ω | X ω = a} = 1 := by
    rw [← ofReal_measureReal, natPMF_eq_of_hasLaw hX a, ha, ENNReal.ofReal_one]
  rw [ae_iff]; change P ({ω | X ω = a}ᶜ) = 0; rw [prob_compl_eq_one_sub₀ hm, hprob, tsub_self]

private lemma eq_of_le_of_sum_le_one {s : Finset ℕ} {f g : ℕ → ℝ} (hle : ∀ k ∈ s, f k ≤ g k)
    (hf : ∑ k ∈ s, f k = 1) (hg : ∑ k ∈ s, g k ≤ 1) : ∀ k ∈ s, f k = g k := by
  have h0 : ∀ k ∈ s, g k - f k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ sub_nonneg.mpr (hle k hk)).mp
      (le_antisymm (by rw [Finset.sum_sub_distrib, hf]; exact sub_nonpos.mpr hg)
        (Finset.sum_nonneg fun k hk ↦ sub_nonneg.mpr (hle k hk)))
  exact fun k hk ↦ (sub_eq_zero.mp (h0 k hk)).symm

section CriticalDegenerate
variable {μX μY : Measure ℕ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- When `natPMF μX a = 1` and `natPMF μY b = 1`, almost every path under `biseasonalLaw μX μY`
alternates deterministically between `a` on even indices and `b` on odd indices. -/
theorem ae_biseasonalLaw_of_natPMF_eq_one {a b : ℕ}
    (hx : natPMF μX a = 1) (hy : natPMF μY b = 1) :
    ∀ᵐ ω ∂(biseasonalLaw μX μY), ∀ i : ℕ, ω (2 * i) = a ∧ ω (2 * i + 1) = b := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hX : HasLaw (fun ω : ℕ → ℕ ↦ ω (2 * i)) μX (biseasonalLaw μX μY) := by
    simpa only [even_two_mul i, ↓reduceIte] using hasLaw_eval_biseasonalLaw μX μY (2 * i)
  have hY : HasLaw (fun ω : ℕ → ℕ ↦ ω (2 * i + 1)) μY (biseasonalLaw μX μY) := by
    simpa only [Nat.not_even_two_mul_add_one i, ↓reduceIte] using
      hasLaw_eval_biseasonalLaw μX μY (2 * i + 1)
  exact (ae_eq_of_hasLaw_of_natPMF_eq_one hX hx).and (ae_eq_of_hasLaw_of_natPMF_eq_one hY hy)

/-- Exact five-case decomposition of $s_4 = 1$ into pairs of degenerate point-mass claim laws
summing to `4`. -/
theorem natPMF_conv_four_eq_one_iff :
    natPMF (μX ∗ μY) 4 = 1 ↔
      (natPMF μX 4 = 1 ∧ natPMF μY 0 = 1) ∨ (natPMF μX 3 = 1 ∧ natPMF μY 1 = 1) ∨
      (natPMF μX 2 = 1 ∧ natPMF μY 2 = 1) ∨ (natPMF μX 1 = 1 ∧ natPMF μY 3 = 1) ∨
      (natPMF μX 0 = 1 ∧ natPMF μY 4 = 1) := by
  constructor
  · intro hs4
    rw [natPMF_conv] at hs4
    have hX_eq := eq_of_le_of_sum_le_one
      (fun k _ ↦ mul_le_of_le_one_right (natPMF_nonneg μX k) (natPMF_le_one μY (4 - k)))
      hs4 (sum_range_natPMF_le_one μX 5)
    have hY_le : ∑ k ∈ Finset.range 5, natPMF μY (4 - k) ≤ 1 :=
      (Finset.sum_nbij' (fun k ↦ 4 - k) (fun j ↦ 4 - j)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun k hk ↦ by have := Finset.mem_range.mp hk; omega)
        (fun j hj ↦ by have := Finset.mem_range.mp hj; omega) (fun _ _ ↦ rfl)).trans_le
        (sum_range_natPMF_le_one μY 5)
    have hY_eq := eq_of_le_of_sum_le_one
      (fun k _ ↦ mul_le_of_le_one_left (natPMF_nonneg μY (4 - k)) (natPMF_le_one μX k))
      hs4 hY_le
    obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs4.trans_ne one_ne_zero)
    have hx_ne : natPMF μX k ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
    have hy1 : natPMF μY (4 - k) = 1 := (mul_eq_left₀ hx_ne).mp (hX_eq k hk)
    have hx1 : natPMF μX k = 1 := by rw [← hX_eq k hk, hY_eq k hk, hy1]
    rw [Finset.mem_range] at hk
    rcases (by omega : k = 4 ∨ k = 3 ∨ k = 2 ∨ k = 1 ∨ k = 0) with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hx1, hy1⟩
    · exact Or.inr (Or.inl ⟨hx1, hy1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx1, hy1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx1, hy1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx1, hy1⟩)))
  · have hstep {a : ℕ} (ha : a ≤ 4) (hx : natPMF μX a = 1) (hy : natPMF μY (4 - a) = 1) :
        natPMF (μX ∗ μY) 4 = 1 := by
      have hle := mul_natPMF_le_natPMF_conv μX μY (k := a) (u := 4) ha
      rw [hx, hy, mul_one] at hle
      exact le_antisymm (natPMF_le_one (μX ∗ μY) 4) hle
    rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
      exact hstep (by decide) hx hy

/-- When $s_4 = 1$, the `ENNReal` expectation of $S = X + Y$ equals `4`. -/
theorem lintegral_natCast_conv_eq_four_of_natPMF_four_eq_one (hs4 : natPMF (μX ∗ μY) 4 = 1) :
    (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = 4 := by
  rw [(natPMF_eq_one_iff_eq_dirac (μX ∗ μY) 4).mp hs4]
  simp [lintegral_dirac' _ (by fun_prop : Measurable fun m : ℕ ↦ (m : ENNReal))]

/-- When $s_4 = 1$, $S = X + Y$ is integrable and $\mathbb{E}S = 4$. -/
theorem integral_natCast_conv_eq_four_of_natPMF_four_eq_one (hs4 : natPMF (μX ∗ μY) 4 = 1) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY) ∧ (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) = 4 :=
  (lintegral_natCast_eq_four_iff_integral (μX ∗ μY)).mp
    (lintegral_natCast_conv_eq_four_of_natPMF_four_eq_one hs4)

private lemma biseasonalSurplus_canonical_of_periodic {a b : ℕ} (hab : a + b = 4)
    {ω : ℕ → ℕ} (hω : ∀ i : ℕ, ω (2 * i) = a ∧ ω (2 * i + 1) = b) (u : ℕ) :
    (∀ k : ℕ, biseasonalSurplus u 2 canonicalClaimSeq (2 * k) ω = (u : ℤ)) ∧
      (∀ k : ℕ,
        biseasonalSurplus u 2 canonicalClaimSeq (2 * k + 1) ω = (u : ℤ) + 2 - (a : ℤ)) := by
  have heven : ∀ k : ℕ, biseasonalSurplus u 2 canonicalClaimSeq (2 * k) ω = (u : ℤ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, biseasonalSurplus_succ,
        biseasonalSurplus_succ, ih, canonicalClaimSeq_succ, canonicalClaimSeq_succ,
        (hω k).1, (hω k).2]
      omega
  refine ⟨heven, fun k ↦ ?_⟩
  rw [biseasonalSurplus_succ, heven k, canonicalClaimSeq_succ, (hω k).1]; norm_num

private lemma biseasonalSurvivalProb_two_eq_ite_of_natPMF_eq_one {a b : ℕ}
    (hx : natPMF μX a = 1) (hy : natPMF μY b = 1) (hab : a + b = 4) (u : ℕ) :
    biseasonalSurvivalProb μX μY 2 u = if max 1 (a - 1) ≤ u then 1 else 0 := by
  let P := biseasonalLaw μX μY
  let E := biseasonalSurvivalEvent u 2 canonicalClaimSeq
  have hae := ae_biseasonalLaw_of_natPMF_eq_one hx hy
  split_ifs with hu
  · have hae_mem : ∀ᵐ ω ∂P, ω ∈ E := by
      filter_upwards [hae] with ω hω
      obtain ⟨heven, hodd⟩ := biseasonalSurplus_canonical_of_periodic hab hω u
      rw [mem_biseasonalSurvivalEvent]
      intro t ht1
      rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
      · rw [heven k]; omega
      · rw [hodd k]; omega
    have hcompl : P Eᶜ = 0 := ae_iff.mp hae_mem
    have hm : MeasurableSet E :=
      measurableSet_biseasonalSurvivalEvent u 2 measurable_canonicalClaimSeq
    have hone : P E = 1 := by
      rw [← compl_compl E, prob_compl_eq_one_sub hm.compl, hcompl, tsub_zero]
    rw [biseasonalSurvivalProb_def, measureReal_def, hone, ENNReal.toReal_one]
  · have hae_not : ∀ᵐ ω ∂P, ω ∉ E := by
      filter_upwards [hae] with ω hω hmem
      obtain ⟨heven, hodd⟩ := biseasonalSurplus_canonical_of_periodic hab hω u
      rw [mem_biseasonalSurvivalEvent] at hmem
      have h1 := hmem 1 le_rfl; have h2 := hmem 2 (by decide)
      rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, hodd 0] at h1
      rw [show (2 : ℕ) = 2 * 1 from rfl, heven 1] at h2
      omega
    have hzero : P E = 0 := by
      have h := ae_iff.mp hae_not
      rwa [show {ω | ¬ ω ∉ E} = E by ext; exact not_not] at h
    rw [biseasonalSurvivalProb_def, measureReal_def, hzero, ENNReal.toReal_zero]

/-- When $x_4 = 1$ and $y_0 = 1$, $\varphi(0) = \varphi(1) = \varphi(2) = 0$ and $\varphi(u) = 1$
for all $u \ge 3$ at income rate $\kappa = 2$. -/
theorem biseasonalSurvivalProb_two_of_natPMF_four_zero
    (hx : natPMF μX 4 = 1) (hy : natPMF μY 0 = 1) :
    biseasonalSurvivalProb μX μY 2 0 = 0 ∧ biseasonalSurvivalProb μX μY 2 1 = 0 ∧
      biseasonalSurvivalProb μX μY 2 2 = 0 ∧
      ∀ u : ℕ, 3 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1 := by
  have h := biseasonalSurvivalProb_two_eq_ite_of_natPMF_eq_one hx hy (by decide)
  exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2,
    fun u hu ↦ by simpa [hu] using h u⟩

/-- When $x_3 = 1$ and $y_1 = 1$, $\varphi(0) = \varphi(1) = 0$ and $\varphi(u) = 1$ for all
$u \ge 2$ at income rate $\kappa = 2$. -/
theorem biseasonalSurvivalProb_two_of_natPMF_three_one
    (hx : natPMF μX 3 = 1) (hy : natPMF μY 1 = 1) :
    biseasonalSurvivalProb μX μY 2 0 = 0 ∧ biseasonalSurvivalProb μX μY 2 1 = 0 ∧
      ∀ u : ℕ, 2 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1 := by
  have h := biseasonalSurvivalProb_two_eq_ite_of_natPMF_eq_one hx hy (by decide)
  exact ⟨by simpa using h 0, by simpa using h 1, fun u hu ↦ by simpa [hu] using h u⟩

/-- When $(x_2 = 1 \land y_2 = 1) \lor (x_1 = 1 \land y_3 = 1) \lor (x_0 = 1 \land y_4 = 1)$,
$\varphi(0) = 0$ and $\varphi(u) = 1$ for all $u \ge 1$ at income rate $\kappa = 2$. -/
theorem biseasonalSurvivalProb_two_of_natPMF_two_or_one_or_zero
    (hxy : (natPMF μX 2 = 1 ∧ natPMF μY 2 = 1) ∨ (natPMF μX 1 = 1 ∧ natPMF μY 3 = 1) ∨
      (natPMF μX 0 = 1 ∧ natPMF μY 4 = 1)) :
    biseasonalSurvivalProb μX μY 2 0 = 0 ∧
      ∀ u : ℕ, 1 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1 := by
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
  · have h := biseasonalSurvivalProb_two_eq_ite_of_natPMF_eq_one hx hy (by decide)
    exact ⟨by simpa using h 0, fun u hu ↦ by simpa [hu] using h u⟩

/-- Complete three-branch survival classification in the degenerate critical case $s_4 = 1$ at
income rate $\kappa = 2$. -/
theorem biseasonalSurvivalProb_two_of_natPMF_conv_four_eq_one (hs4 : natPMF (μX ∗ μY) 4 = 1) :
    (natPMF μX 4 = 1 ∧ natPMF μY 0 = 1 ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
      biseasonalSurvivalProb μX μY 2 1 = 0 ∧ biseasonalSurvivalProb μX μY 2 2 = 0 ∧
      ∀ u : ℕ, 3 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1) ∨
    (natPMF μX 3 = 1 ∧ natPMF μY 1 = 1 ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
      biseasonalSurvivalProb μX μY 2 1 = 0 ∧
      ∀ u : ℕ, 2 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1) ∨
    (((natPMF μX 2 = 1 ∧ natPMF μY 2 = 1) ∨ (natPMF μX 1 = 1 ∧ natPMF μY 3 = 1) ∨
      (natPMF μX 0 = 1 ∧ natPMF μY 4 = 1)) ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
      ∀ u : ℕ, 1 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1) := by
  rcases natPMF_conv_four_eq_one_iff.mp hs4 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | h2 | h1 | h0
  · exact Or.inl ⟨hx, hy, biseasonalSurvivalProb_two_of_natPMF_four_zero hx hy⟩
  · exact Or.inr (Or.inl ⟨hx, hy, biseasonalSurvivalProb_two_of_natPMF_three_one hx hy⟩)
  · exact Or.inr (Or.inr ⟨Or.inl h2,
      biseasonalSurvivalProb_two_of_natPMF_two_or_one_or_zero (Or.inl h2)⟩)
  · exact Or.inr (Or.inr ⟨Or.inr (Or.inl h1),
      biseasonalSurvivalProb_two_of_natPMF_two_or_one_or_zero (Or.inr (Or.inl h1))⟩)
  · exact Or.inr (Or.inr ⟨Or.inr (Or.inr h0),
      biseasonalSurvivalProb_two_of_natPMF_two_or_one_or_zero (Or.inr (Or.inr h0))⟩)

/-- Master classification of the ultimate-time survival probability $\varphi(u)$ at income rate
$\kappa = 2$ whenever the net profit condition `HasNetProfitCondition μX μY` is violated. -/
theorem biseasonalSurvivalProb_two_of_not_hasNetProfitCondition
    (hnot : ¬ HasNetProfitCondition μX μY) :
    (4 < (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) ∧
      ∀ u : ℕ, biseasonalSurvivalProb μX μY 2 u = 0) ∨
    ((∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = 4 ∧ natPMF (μX ∗ μY) 4 < 1 ∧
      ∀ u : ℕ, biseasonalSurvivalProb μX μY 2 u = 0) ∨
    ((∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = 4 ∧ natPMF (μX ∗ μY) 4 = 1 ∧
      ((natPMF μX 4 = 1 ∧ natPMF μY 0 = 1 ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
        biseasonalSurvivalProb μX μY 2 1 = 0 ∧ biseasonalSurvivalProb μX μY 2 2 = 0 ∧
        ∀ u : ℕ, 3 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1) ∨
      (natPMF μX 3 = 1 ∧ natPMF μY 1 = 1 ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
        biseasonalSurvivalProb μX μY 2 1 = 0 ∧
        ∀ u : ℕ, 2 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1) ∨
      (((natPMF μX 2 = 1 ∧ natPMF μY 2 = 1) ∨ (natPMF μX 1 = 1 ∧ natPMF μY 3 = 1) ∨
        (natPMF μX 0 = 1 ∧ natPMF μY 4 = 1)) ∧ biseasonalSurvivalProb μX μY 2 0 = 0 ∧
        ∀ u : ℕ, 1 ≤ u → biseasonalSurvivalProb μX μY 2 u = 1))) := by
  rcases eq_or_lt_of_le ((not_hasNetProfitCondition_iff μX μY).mp hnot) with heq4 | hgt
  · rcases lt_or_eq_of_le (natPMF_le_one (μX ∗ μY) 4) with hs4_lt | hs4_eq
    · exact Or.inr (Or.inl ⟨heq4.symm, hs4_lt,
        biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_four heq4.symm hs4_lt⟩)
    · exact Or.inr (Or.inr ⟨heq4.symm, hs4_eq,
        biseasonalSurvivalProb_two_of_natPMF_conv_four_eq_one hs4_eq⟩)
  · exact Or.inl ⟨hgt, biseasonalSurvivalProb_two_eq_zero_of_four_lt_lintegral hgt⟩

end CriticalDegenerate

/-! ### Process-level violated-net-profit survival transfer on arbitrary probability spaces -/

section ProcessViolatedNetProfit
variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Process-level guaranteed ruin $P(\bigcap_{t \ge 1} \{W(t) > 0\}) = 0$ when
$4 < \int^- m, m \, d(\mu_X * \mu_Y)$. -/
theorem IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_four_lt
    (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (hgt : 4 < ∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) (u : ℕ) :
    P.real (biseasonalSurvivalEvent u 2 Z) = 0 := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  rw [hZ.measureReal_survivalEvent, biseasonalSurvivalProb_two_eq_zero_of_four_lt_lintegral hgt]

/-- Process-level guaranteed ruin $P(\bigcap_{t \ge 1} \{W(t) > 0\}) = 0$ when
$\int^- m, m \, d(\mu_X * \mu_Y) = 4$ and $s_4 < 1$. -/
theorem IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_eq_four
    (hZ : IsBiseasonalClaimSeq Z μX μY P) (heq4 : (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = 4)
    (hs4 : natPMF (μX ∗ μY) 4 < 1) (u : ℕ) :
    P.real (biseasonalSurvivalEvent u 2 Z) = 0 := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  rw [hZ.measureReal_survivalEvent,
    biseasonalSurvivalProb_two_eq_zero_of_lintegral_eq_four heq4 hs4]

/-- Process-level master survival classification on an arbitrary probability space $(\Omega, P, Z)$
when `HasNetProfitCondition μX μY` is violated. -/
theorem IsBiseasonalClaimSeq.measureReal_survivalEvent_two_of_not_netProfit
    (hZ : IsBiseasonalClaimSeq Z μX μY P) (hnot : ¬ HasNetProfitCondition μX μY) :
    (4 < (∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) ∧
      ∀ u : ℕ, P.real (biseasonalSurvivalEvent u 2 Z) = 0) ∨
    ((∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = 4 ∧ natPMF (μX ∗ μY) 4 < 1 ∧
      ∀ u : ℕ, P.real (biseasonalSurvivalEvent u 2 Z) = 0) ∨
    ((∫⁻ m : ℕ, (m : ENNReal) ∂(μX ∗ μY)) = 4 ∧ natPMF (μX ∗ μY) 4 = 1 ∧
      ((natPMF μX 4 = 1 ∧ natPMF μY 0 = 1 ∧ P.real (biseasonalSurvivalEvent 0 2 Z) = 0 ∧
        P.real (biseasonalSurvivalEvent 1 2 Z) = 0 ∧ P.real (biseasonalSurvivalEvent 2 2 Z) = 0 ∧
        ∀ u : ℕ, 3 ≤ u → P.real (biseasonalSurvivalEvent u 2 Z) = 1) ∨
      (natPMF μX 3 = 1 ∧ natPMF μY 1 = 1 ∧ P.real (biseasonalSurvivalEvent 0 2 Z) = 0 ∧
        P.real (biseasonalSurvivalEvent 1 2 Z) = 0 ∧
        ∀ u : ℕ, 2 ≤ u → P.real (biseasonalSurvivalEvent u 2 Z) = 1) ∨
      (((natPMF μX 2 = 1 ∧ natPMF μY 2 = 1) ∨ (natPMF μX 1 = 1 ∧ natPMF μY 3 = 1) ∨
        (natPMF μX 0 = 1 ∧ natPMF μY 4 = 1)) ∧ P.real (biseasonalSurvivalEvent 0 2 Z) = 0 ∧
        ∀ u : ℕ, 1 ≤ u → P.real (biseasonalSurvivalEvent u 2 Z) = 1))) := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  simp_rw [hZ.measureReal_survivalEvent]
  exact biseasonalSurvivalProb_two_of_not_hasNetProfitCondition hnot

end ProcessViolatedNetProfit

/-! ### Displaced Poisson instantiations, support witnesses, and statement-discrepancy witnesses -/

@[simp, grind =]
theorem natPMF_displacedPoissonMeasure_of_lt (r : NNReal) {m ξ : ℕ} (hm : m < ξ) :
    natPMF (displacedPoissonMeasure r ξ) m = 0 := by
  rw [natPMF_def, displacedPoissonMeasure_real_singleton_of_lt r hm]

/-- For `ξ ≤ m`, `natPMF (displacedPoissonMeasure r ξ) m = exp (-r) * r ^ (m - ξ) / (m - ξ)!`. -/
theorem natPMF_displacedPoissonMeasure_of_le (r : NNReal) {m ξ : ℕ} (hm : ξ ≤ m) :
    natPMF (displacedPoissonMeasure r ξ) m =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m - ξ) / ((m - ξ)! : ℝ) := by
  rw [natPMF_def, displacedPoissonMeasure_real_singleton_of_le r hm]

@[simp, grind =]
theorem natPMF_displacedPoissonMeasure_self (r : NNReal) (ξ : ℕ) :
    natPMF (displacedPoissonMeasure r ξ) ξ = Real.exp (-(r : ℝ)) := by
  rw [natPMF_def, displacedPoissonMeasure_real_singleton_self]

/-- At the shift threshold `ξ`, `natPMF (displacedPoissonMeasure r ξ) ξ` is strictly positive. -/
theorem natPMF_displacedPoissonMeasure_self_pos (r : NNReal) (ξ : ℕ) :
    0 < natPMF (displacedPoissonMeasure r ξ) ξ := by
  rw [natPMF_def]; exact displacedPoissonMeasure_real_singleton_self_pos r ξ

/-- For positive rate `0 < r` and `ξ ≤ m`, `natPMF (displacedPoissonMeasure r ξ) m > 0`. -/
theorem natPMF_displacedPoissonMeasure_pos_of_le {r : NNReal} {m ξ : ℕ} (hr : 0 < r)
    (hm : ξ ≤ m) : 0 < natPMF (displacedPoissonMeasure r ξ) m := by
  rw [natPMF_def]; exact displacedPoissonMeasure_real_singleton_pos_of_le hr hm

/-- Characterization of `HasNetProfitCondition` for displaced Poisson laws $\mathcal{P}(r_1, \xi_1)$
and $\mathcal{P}(r_2, \xi_2)$ as $r_1 + r_2 + \xi_1 + \xi_2 < 4$. -/
@[simp, grind =]
theorem hasNetProfitCondition_displacedPoissonMeasure_iff (r₁ r₂ : NNReal) (ξ₁ ξ₂ : ℕ) :
    HasNetProfitCondition (displacedPoissonMeasure r₁ ξ₁) (displacedPoissonMeasure r₂ ξ₂) ↔
      (r₁ : ℝ) + (r₂ : ℝ) + (ξ₁ : ℝ) + (ξ₂ : ℝ) < 4 := by
  rw [hasNetProfitCondition_iff_integral, displacedPoissonMeasure_conv_displacedPoissonMeasure,
    and_iff_right (integrable_natCast_displacedPoissonMeasure _ _),
    integral_natCast_displacedPoissonMeasure]
  push_cast; rw [← add_assoc]

/-- Displaced Poisson instantiation $X \sim \mathcal{P}(1, 0)$, $Y \sim \mathcal{P}(2, 0)$:
$s_0 > 0$, $\mathbb{E}S = 3 < 4$, and $\varphi(0, 1) = 2 e^{-1}$. -/
theorem displacedPoissonMeasure_one_zero_two_zero_props :
    0 < natPMF (displacedPoissonMeasure 1 0 ∗ displacedPoissonMeasure 2 0) 0 ∧
      (∫ m : ℕ, (m : ℝ) ∂(displacedPoissonMeasure 1 0 ∗ displacedPoissonMeasure 2 0)) = 3 ∧
      HasNetProfitCondition (displacedPoissonMeasure 1 0) (displacedPoissonMeasure 2 0) ∧
      biseasonalFiniteSurvivalProb (displacedPoissonMeasure 1 0) (displacedPoissonMeasure 2 0)
        2 0 1 = 2 * Real.exp (-1) := by
  refine ⟨?_, ?_, by rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; norm_num, ?_⟩
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure]
    exact natPMF_displacedPoissonMeasure_self_pos _ 0
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure,
      integral_natCast_displacedPoissonMeasure]; norm_num
  · rw [biseasonalFiniteSurvivalProb_two_one, zero_add, natCDF_succ, natCDF_zero,
      natPMF_displacedPoissonMeasure_self 1 0,
      natPMF_displacedPoissonMeasure_of_le 1 (by decide : 0 ≤ 1)]; norm_num; ring

/-- Non-degenerate displaced Poisson laws $X, Y \sim \mathcal{P}(1/4, 0)$ satisfying $s_0 > 0$ and
`HasNetProfitCondition` on which the recurrence equation at $n = 4$ with $-\varphi(n - 4)$ in place
of $+\varphi(n - 4)$ is false. -/
theorem exists_displacedPoissonMeasure_system_four_sign_ne :
    ∃ r₁ r₂ : NNReal, 0 < r₁ ∧ 0 < r₂ ∧
      0 < natPMF (displacedPoissonMeasure r₁ 0 ∗ displacedPoissonMeasure r₂ 0) 0 ∧
      HasNetProfitCondition (displacedPoissonMeasure r₁ 0) (displacedPoissonMeasure r₂ 0) ∧
      natPMF (displacedPoissonMeasure r₁ 0 ∗ displacedPoissonMeasure r₂ 0) 0 *
          biseasonalSurvivalProb (displacedPoissonMeasure r₁ 0) (displacedPoissonMeasure r₂ 0)
            2 4 ≠
        (natPMF (displacedPoissonMeasure r₁ 0) (4 - 1) *
            natPMF (displacedPoissonMeasure r₂ 0) 0 +
          natPMF (displacedPoissonMeasure r₁ 0) (4 - 2) *
            natPMF (displacedPoissonMeasure r₂ 0) 1) *
          biseasonalSurvivalProb (displacedPoissonMeasure r₁ 0) (displacedPoissonMeasure r₂ 0)
            2 1 +
        natPMF (displacedPoissonMeasure r₁ 0) (4 - 2) *
          natPMF (displacedPoissonMeasure r₂ 0) 0 *
          biseasonalSurvivalProb (displacedPoissonMeasure r₁ 0) (displacedPoissonMeasure r₂ 0)
            2 2 -
        biseasonalSurvivalProb (displacedPoissonMeasure r₁ 0) (displacedPoissonMeasure r₂ 0)
          2 (4 - 4) -
        ∑ k ∈ Finset.Icc 1 (4 - 1),
          biseasonalSurvivalProb (displacedPoissonMeasure r₁ 0) (displacedPoissonMeasure r₂ 0)
            2 k *
          natPMF (displacedPoissonMeasure r₁ 0 ∗ displacedPoissonMeasure r₂ 0) (4 - k) := by
  refine ⟨1 / 4, 1 / 4, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure]
    exact natPMF_displacedPoissonMeasure_self_pos _ 0
  · rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; push_cast; norm_num
  · let μ := displacedPoissonMeasure (1 / 4) 0
    have hnpc : HasNetProfitCondition μ μ := by
      rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; push_cast; norm_num
    have hint_half : (∫ m : ℕ, (m : ℝ) ∂(μ ∗ μ)) = 1 / 2 := by
      dsimp [μ]; rw [displacedPoissonMeasure_conv_displacedPoissonMeasure,
        integral_natCast_displacedPoissonMeasure]; push_cast; norm_num
    have hsys := natPMF_conv_zero_mul_biseasonalSurvivalProb μ μ (n := 4) le_rfl
    change natPMF (μ ∗ μ) 0 * biseasonalSurvivalProb μ μ 2 4 ≠ _
    intro hbad; rw [hsys] at hbad; simp only [Nat.sub_self] at hbad
    linarith [one_sub_integral_le_biseasonalSurvivalProb_zero hnpc]

/-- Displaced Poisson instantiation $X \sim \mathcal{P}(1, 1)$, $Y \sim \mathcal{P}(19/10, 0)$:
$s_0 = 0$, $s_1 > 0$, $\mathbb{E}S = 39/10 < 4$, and $\varphi(0, 1) = e^{-1}$. -/
theorem displacedPoissonMeasure_one_one_nineteen_tenths_zero_props :
    natPMF (displacedPoissonMeasure 1 1 ∗ displacedPoissonMeasure (19 / 10) 0) 0 = 0 ∧
      0 < natPMF (displacedPoissonMeasure 1 1 ∗ displacedPoissonMeasure (19 / 10) 0) 1 ∧
      (∫ m : ℕ, (m : ℝ) ∂(displacedPoissonMeasure 1 1 ∗ displacedPoissonMeasure (19 / 10) 0)) =
        39 / 10 ∧
      HasNetProfitCondition (displacedPoissonMeasure 1 1) (displacedPoissonMeasure (19 / 10) 0) ∧
      biseasonalFiniteSurvivalProb (displacedPoissonMeasure 1 1)
        (displacedPoissonMeasure (19 / 10) 0) 2 0 1 = Real.exp (-1) := by
  refine ⟨by simp, ?_, ?_,
    by rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; push_cast; norm_num,
    by rw [biseasonalFiniteSurvivalProb_two_one, zero_add, natCDF_succ, natCDF_zero]; simp⟩
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure]
    exact natPMF_displacedPoissonMeasure_self_pos _ 1
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure,
      integral_natCast_displacedPoissonMeasure]; push_cast; norm_num

/-- Displaced Poisson instantiation $X \sim \mathcal{P}(1, 1)$, $Y \sim \mathcal{P}(9/10, 1)$
(scenario `s.1`): $s_0 = s_1 = 0$, $s_2 > 0$, $\mathbb{E}S = 39/10 < 4$, $\varphi(0, 1) = e^{-1}$.
-/
theorem displacedPoissonMeasure_one_one_nine_tenths_one_props :
    natPMF (displacedPoissonMeasure 1 1 ∗ displacedPoissonMeasure (9 / 10) 1) 0 = 0 ∧
      natPMF (displacedPoissonMeasure 1 1 ∗ displacedPoissonMeasure (9 / 10) 1) 1 = 0 ∧
      0 < natPMF (displacedPoissonMeasure 1 1 ∗ displacedPoissonMeasure (9 / 10) 1) 2 ∧
      (∫ m : ℕ, (m : ℝ) ∂(displacedPoissonMeasure 1 1 ∗ displacedPoissonMeasure (9 / 10) 1)) =
        39 / 10 ∧
      HasNetProfitCondition (displacedPoissonMeasure 1 1) (displacedPoissonMeasure (9 / 10) 1) ∧
      IsScenarioS1 (displacedPoissonMeasure 1 1) (displacedPoissonMeasure (9 / 10) 1) ∧
      biseasonalFiniteSurvivalProb (displacedPoissonMeasure 1 1)
        (displacedPoissonMeasure (9 / 10) 1) 2 0 1 = Real.exp (-1) := by
  refine ⟨by simp, by simp, ?_, ?_,
    by rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; push_cast; norm_num,
    (isScenarioS1_iff _ _).mpr ⟨natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_self_pos _ 1, natPMF_displacedPoissonMeasure_self_pos _ 1⟩,
    by rw [biseasonalFiniteSurvivalProb_two_one, zero_add, natCDF_succ, natCDF_zero]; simp⟩
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure]
    exact natPMF_displacedPoissonMeasure_self_pos _ 2
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure,
      integral_natCast_displacedPoissonMeasure]; push_cast; norm_num

/-- Joint satisfiability of scenarios `s.2` and `s.3` with `HasNetProfitCondition` on
$(\mathcal{P}(1, 0), \mathcal{P}(9/10, 2))$ and $(\mathcal{P}(1, 2), \mathcal{P}(9/10, 0))$. -/
theorem displacedPoissonMeasure_scenarioS2_and_scenarioS3_props :
    (IsScenarioS2 (displacedPoissonMeasure 1 0) (displacedPoissonMeasure (9 / 10) 2) ∧
      HasNetProfitCondition (displacedPoissonMeasure 1 0) (displacedPoissonMeasure (9 / 10) 2)) ∧
    (IsScenarioS3 (displacedPoissonMeasure 1 2) (displacedPoissonMeasure (9 / 10) 0) ∧
      HasNetProfitCondition (displacedPoissonMeasure 1 2)
        (displacedPoissonMeasure (9 / 10) 0)) := by
  refine ⟨⟨(isScenarioS2_iff _ _).mpr ⟨natPMF_displacedPoissonMeasure_self_pos _ 0,
    natPMF_displacedPoissonMeasure_of_lt _ (by decide),
    natPMF_displacedPoissonMeasure_of_lt _ (by decide),
    natPMF_displacedPoissonMeasure_self_pos _ 2⟩, ?_⟩,
    ⟨(isScenarioS3_iff _ _).mpr ⟨natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_self_pos _ 0,
      natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_self_pos _ 2⟩, ?_⟩⟩ <;>
  · rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; push_cast; norm_num

/-- Displaced Poisson instantiation $X \sim \mathcal{P}(1/2, 2)$, $Y \sim \mathcal{P}(1/3, 1)$
(scenario `v.1`): $s_0 = s_1 = s_2 = 0$, $s_3 > 0$, $\mathbb{E}S = 23/6 < 4$, $\varphi(0, T) = 0$
for all $T \ge 1$, and $\varphi(0) = 0$. -/
theorem displacedPoissonMeasure_half_two_third_one_props :
    natPMF (displacedPoissonMeasure (1 / 2) 2 ∗ displacedPoissonMeasure (1 / 3) 1) 0 = 0 ∧
      natPMF (displacedPoissonMeasure (1 / 2) 2 ∗ displacedPoissonMeasure (1 / 3) 1) 1 = 0 ∧
      natPMF (displacedPoissonMeasure (1 / 2) 2 ∗ displacedPoissonMeasure (1 / 3) 1) 2 = 0 ∧
      0 < natPMF (displacedPoissonMeasure (1 / 2) 2 ∗ displacedPoissonMeasure (1 / 3) 1) 3 ∧
      (∫ m : ℕ, (m : ℝ) ∂(displacedPoissonMeasure (1 / 2) 2 ∗
          displacedPoissonMeasure (1 / 3) 1)) = 23 / 6 ∧
      HasNetProfitCondition (displacedPoissonMeasure (1 / 2) 2)
        (displacedPoissonMeasure (1 / 3) 1) ∧
      IsScenarioV1 (displacedPoissonMeasure (1 / 2) 2) (displacedPoissonMeasure (1 / 3) 1) ∧
      (∀ {T : ℕ}, 1 ≤ T → biseasonalFiniteSurvivalProb (displacedPoissonMeasure (1 / 2) 2)
        (displacedPoissonMeasure (1 / 3) 1) 2 0 T = 0) ∧
      biseasonalSurvivalProb (displacedPoissonMeasure (1 / 2) 2)
        (displacedPoissonMeasure (1 / 3) 1) 2 0 = 0 := by
  let μX := displacedPoissonMeasure (1 / 2) 2; let μY := displacedPoissonMeasure (1 / 3) 1
  have hT1 : biseasonalFiniteSurvivalProb μX μY 2 0 1 = 0 := by
    rw [biseasonalFiniteSurvivalProb_two_one, zero_add, natCDF_succ, natCDF_zero]; simp [μX]
  have hT : ∀ {T : ℕ}, 1 ≤ T → biseasonalFiniteSurvivalProb μX μY 2 0 T = 0 := fun h1 ↦
    le_antisymm ((biseasonalFiniteSurvivalProb_antitone_T μX μY 2 0 h1).trans_eq hT1)
      (biseasonalFiniteSurvivalProb_nonneg μX μY 2 0 _)
  refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, (isScenarioV1_iff _ _).mpr
    ⟨natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_self_pos _ 1, natPMF_displacedPoissonMeasure_self_pos _ 2⟩,
    hT, le_antisymm ((biseasonalSurvivalProb_le_finiteSurvivalProb μX μY 2 0 1).trans_eq hT1)
      (biseasonalSurvivalProb_nonneg μX μY 2 0)⟩
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure]
    exact natPMF_displacedPoissonMeasure_self_pos _ 3
  · rw [displacedPoissonMeasure_conv_displacedPoissonMeasure,
      integral_natCast_displacedPoissonMeasure]; push_cast; norm_num
  · rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; push_cast; norm_num

/-- Swapped-shift displaced Poisson instantiation $X \sim \mathcal{P}(1/2, 1)$,
$Y \sim \mathcal{P}(1/3, 2)$ (scenario `v.2`): $\mathbb{E}S = 23/6 < 4$, $\varphi(0, 1) = e^{-1/2}$,
and $\varphi(0) = 1/6$. -/
theorem displacedPoissonMeasure_half_one_third_two_props :
    IsScenarioV2 (displacedPoissonMeasure (1 / 2) 1) (displacedPoissonMeasure (1 / 3) 2) ∧
      HasNetProfitCondition (displacedPoissonMeasure (1 / 2) 1)
        (displacedPoissonMeasure (1 / 3) 2) ∧
      biseasonalFiniteSurvivalProb (displacedPoissonMeasure (1 / 2) 1)
        (displacedPoissonMeasure (1 / 3) 2) 2 0 1 = Real.exp (-(1 / 2 : ℝ)) ∧
      biseasonalSurvivalProb (displacedPoissonMeasure (1 / 2) 1)
        (displacedPoissonMeasure (1 / 3) 2) 2 0 = 1 / 6 := by
  let μX := displacedPoissonMeasure (1 / 2) 1; let μY := displacedPoissonMeasure (1 / 3) 2
  have hnpc : HasNetProfitCondition μX μY := by
    dsimp [μX, μY]; rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; push_cast; norm_num
  have hint : (∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) = 23 / 6 := by
    dsimp [μX, μY]; rw [displacedPoissonMeasure_conv_displacedPoissonMeasure,
      integral_natCast_displacedPoissonMeasure]; push_cast; norm_num
  have hinit := initial_biseasonalSurvivalProb_pmf_eq_four_sub_integral hnpc
  have hx0 : natPMF μX 0 = 0 := by simp [μX]
  have hy0 : natPMF μY 0 = 0 := by simp [μY]
  have hy1 : natPMF μY 1 = 0 := by simp [μY]
  rw [hx0, hy0, hy1, hint] at hinit
  refine ⟨(isScenarioV2_iff _ _).mpr ⟨natPMF_displacedPoissonMeasure_of_lt _ (by decide),
    natPMF_displacedPoissonMeasure_of_lt _ (by decide),
    natPMF_displacedPoissonMeasure_of_lt _ (by decide),
    natPMF_displacedPoissonMeasure_self_pos _ 1, natPMF_displacedPoissonMeasure_self_pos _ 2⟩,
    hnpc, ?_, by linarith⟩
  rw [biseasonalFiniteSurvivalProb_two_one, zero_add, natCDF_succ, natCDF_zero,
    natPMF_displacedPoissonMeasure_of_lt _ (by decide), natPMF_displacedPoissonMeasure_self,
    zero_add]; push_cast; rfl

/-- Joint satisfiability of scenarios `v.3` and `v.4` with `HasNetProfitCondition` on
$(\mathcal{P}(1/2, 3), \mathcal{P}(1/3, 0))$ and $(\mathcal{P}(1/2, 0), \mathcal{P}(1/3, 3))$. -/
theorem displacedPoissonMeasure_scenarioV3_and_scenarioV4_props :
    (IsScenarioV3 (displacedPoissonMeasure (1 / 2) 3) (displacedPoissonMeasure (1 / 3) 0) ∧
      HasNetProfitCondition (displacedPoissonMeasure (1 / 2) 3)
        (displacedPoissonMeasure (1 / 3) 0)) ∧
    (IsScenarioV4 (displacedPoissonMeasure (1 / 2) 0) (displacedPoissonMeasure (1 / 3) 3) ∧
      HasNetProfitCondition (displacedPoissonMeasure (1 / 2) 0)
        (displacedPoissonMeasure (1 / 3) 3)) := by
  refine ⟨⟨(isScenarioV3_iff _ _).mpr ⟨natPMF_displacedPoissonMeasure_of_lt _ (by decide),
    natPMF_displacedPoissonMeasure_self_pos _ 0,
    natPMF_displacedPoissonMeasure_of_lt _ (by decide),
    natPMF_displacedPoissonMeasure_of_lt _ (by decide),
    natPMF_displacedPoissonMeasure_self_pos _ 3⟩, ?_⟩,
    ⟨(isScenarioV4_iff _ _).mpr ⟨natPMF_displacedPoissonMeasure_self_pos _ 0,
      natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_of_lt _ (by decide),
      natPMF_displacedPoissonMeasure_self_pos _ 3⟩, ?_⟩⟩ <;>
  · rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; push_cast; norm_num

/-- Supercritical displaced Poisson instantiation $X \sim \mathcal{P}(2, 1)$,
$Y \sim \mathcal{P}(1, 1)$: $\mathbb{E}S = 5 > 4$, `¬ HasNetProfitCondition`, and $\varphi(u) = 0$
for all `u : ℕ` at income rate $\kappa = 2$. -/
theorem displacedPoissonMeasure_two_one_one_one_props :
    (∫ m : ℕ, (m : ℝ) ∂(displacedPoissonMeasure 2 1 ∗ displacedPoissonMeasure 1 1)) = 5 ∧
      ¬ HasNetProfitCondition (displacedPoissonMeasure 2 1) (displacedPoissonMeasure 1 1) ∧
      ∀ u : ℕ, biseasonalSurvivalProb (displacedPoissonMeasure 2 1) (displacedPoissonMeasure 1 1)
        2 u = 0 := by
  have hint :
      (∫ m : ℕ, (m : ℝ) ∂(displacedPoissonMeasure 2 1 ∗ displacedPoissonMeasure 1 1)) = 5 := by
    rw [displacedPoissonMeasure_conv_displacedPoissonMeasure,
      integral_natCast_displacedPoissonMeasure]; norm_num
  have hInt : Integrable (fun m : ℕ ↦ (m : ℝ))
      (displacedPoissonMeasure 2 1 ∗ displacedPoissonMeasure 1 1) := by
    rw [displacedPoissonMeasure_conv_displacedPoissonMeasure]
    exact integrable_natCast_displacedPoissonMeasure _ _
  exact ⟨hint, by rw [hasNetProfitCondition_displacedPoissonMeasure_iff]; norm_num, fun u ↦
    biseasonalSurvivalProb_two_eq_zero_of_four_lt_integral hInt (by linarith) u⟩

/-- Critical non-degenerate displaced Poisson instantiation $X, Y \sim \mathcal{P}(2, 0)$:
$\mathbb{E}S = 4$, $s_4 < 1$, and $\varphi(u) = 0$ for all `u : ℕ` at income rate $\kappa = 2$. -/
theorem displacedPoissonMeasure_two_zero_two_zero_props :
    (∫ m : ℕ, (m : ℝ) ∂(displacedPoissonMeasure 2 0 ∗ displacedPoissonMeasure 2 0)) = 4 ∧
      natPMF (displacedPoissonMeasure 2 0 ∗ displacedPoissonMeasure 2 0) 4 < 1 ∧
      ∀ u : ℕ, biseasonalSurvivalProb (displacedPoissonMeasure 2 0) (displacedPoissonMeasure 2 0)
        2 u = 0 := by
  have hint :
      (∫ m : ℕ, (m : ℝ) ∂(displacedPoissonMeasure 2 0 ∗ displacedPoissonMeasure 2 0)) = 4 := by
    rw [displacedPoissonMeasure_conv_displacedPoissonMeasure,
      integral_natCast_displacedPoissonMeasure]; norm_num
  have hInt : Integrable (fun m : ℕ ↦ (m : ℝ))
      (displacedPoissonMeasure 2 0 ∗ displacedPoissonMeasure 2 0) := by
    rw [displacedPoissonMeasure_conv_displacedPoissonMeasure]
    exact integrable_natCast_displacedPoissonMeasure _ _
  have hs0 : 0 < natPMF (displacedPoissonMeasure 2 0 ∗ displacedPoissonMeasure 2 0) 0 := by
    rw [displacedPoissonMeasure_conv_displacedPoissonMeasure]
    exact natPMF_displacedPoissonMeasure_self_pos _ 0
  have hsum := sum_natPMF_le_one (displacedPoissonMeasure 2 0 ∗ displacedPoissonMeasure 2 0) {0, 4}
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 4)] at hsum
  have hs4 : natPMF (displacedPoissonMeasure 2 0 ∗ displacedPoissonMeasure 2 0) 4 < 1 := by linarith
  exact ⟨hint, hs4, fun u ↦
    biseasonalSurvivalProb_two_eq_zero_of_integral_eq_four hInt hint hs4 u⟩

end Papers.arxiv_2104_14771
