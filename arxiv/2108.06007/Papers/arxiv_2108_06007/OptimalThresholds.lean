module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.ClosedFormCost

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Closed-Form Optimal Thresholds, `E_s = 0` Case, and Line-Search Cutoff

Formalization of Section V Theorem 3 (`\label{coro:thetaropt}`, Eq. (29)), the zero-sensing-energy
specialization (`E_s = 0`, `AgeVSenergy.tex:517`), and the finite line-search cutoff `C`
(`AgeVSenergy.tex:519`) of `AgeVSenergy.tex` (`arXiv:2108.06007v1`)
under standard Lean axioms.

## Main declarations

- **Theorem 3 (`\label{coro:thetaropt}`, Eq. (29))**: `coeffA`, `coeffB`, `realOptThetaR`,
  `bestThetaR`, `realOptThetaR_pos`, `closedFormWeightedCost_sub_eq`,
  `closedFormWeightedCost_strictAnti_le_realOpt`, `closedFormWeightedCost_strictMono_ge_realOpt`,
  `closedFormWeightedCost_bestThetaR_le`, `opt_thetaR_mem_pair`,
  `opt_thetaR_of_optimal_twoThresholdPolicy`.
- **Zero sensing energy (`E_s = 0`)**: `closedFormWeightedCost_one_lt_of_eS_eq_zero`,
  `exists_singleThreshold_optimal_of_eS_eq_zero`.
- **Line-search cutoff**: `lineSearchCutoff`, `line_search_bound`,
  `exists_optimal_thresholds_le_lineSearchCutoff`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section V
`\label{sec:solve}`, lines 503–520).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory

/-! ### Theorem 3: Optimal `\theta_r` in Closed Form (`\label{coro:thetaropt}`, Eq. (29)) -/

/-- Auxiliary parameter `A = θ_t p^{θ_t} / (1 - p^{θ_t})` in Theorem 3. -/
noncomputable def coeffA (p : ℝ) (θT : ℕ) : ℝ :=
  (θT : ℝ) * p ^ θT / (1 - p ^ θT)

theorem coeffA_def (p : ℝ) (θT : ℕ) :
    coeffA p θT = (θT : ℝ) * p ^ θT / (1 - p ^ θT) := by
  unfold coeffA; rfl

/-- Auxiliary parameter `B = E_t / (1 - p) + E_s / (1 - p^{θ_t})` in Theorem 3. -/
noncomputable def coeffB (params : StatusUpdateParams) (θT : ℕ) : ℝ :=
  params.eT / (1 - params.p) + params.eS / (1 - params.p ^ θT)

theorem coeffB_def (params : StatusUpdateParams) (θT : ℕ) :
    coeffB params θT = params.eT / (1 - params.p) + params.eS / (1 - params.p ^ θT) := by
  unfold coeffB; rfl

/-- Continuous positive minimizer `\theta_r^* = \sqrt{A^2 + θ_t A + 2 ω B} - A` of `F(θ_t, ·)`. -/
noncomputable def realOptThetaR (params : StatusUpdateParams) (θT : ℕ) : ℝ :=
  let A := coeffA params.p θT
  let B := coeffB params θT
  Real.sqrt (A ^ 2 + (θT : ℝ) * A + 2 * params.ω * B) - A

theorem realOptThetaR_def (params : StatusUpdateParams) (θT : ℕ) :
    realOptThetaR params θT =
      Real.sqrt ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
        2 * params.ω * coeffB params θT) - coeffA params.p θT := by
  unfold realOptThetaR; rfl

/-- Best admissible integer receiver threshold `θ_r ≥ θ_t` selected from the two-element
floor/ceiling candidate set of Theorem 3. -/
noncomputable def bestThetaR (params : StatusUpdateParams) (θT : ℕ) : ℕ :=
  let rLo := max θT (Nat.floor (realOptThetaR params θT))
  let rHi := max θT (Nat.ceil (realOptThetaR params θT))
  if closedFormWeightedCost params θT rHi ≤ closedFormWeightedCost params θT rLo
  then rHi else rLo

theorem bestThetaR_def (params : StatusUpdateParams) (θT : ℕ) :
    bestThetaR params θT =
      let rLo := max θT (Nat.floor (realOptThetaR params θT))
      let rHi := max θT (Nat.ceil (realOptThetaR params θT))
      if closedFormWeightedCost params θT rHi ≤ closedFormWeightedCost params θT rLo
      then rHi else rLo := by
  unfold bestThetaR; rfl

private lemma coeffA_pos (params : StatusUpdateParams) {θT : ℕ} (hT : 1 ≤ θT) :
    0 < coeffA params.p θT := by
  rw [coeffA_def]
  exact div_pos (mul_pos (Nat.cast_pos.mpr hT) (pow_pos params.hp0 θT))
    (sub_pos.mpr (pow_lt_one₀ params.hp0.le params.hp1 (Nat.ne_of_gt hT)))

private lemma coeffB_pos (params : StatusUpdateParams) (θT : ℕ) :
    0 < coeffB params θT := by
  rw [coeffB_def]
  have h1 : 0 < params.eT / (1 - params.p) := div_pos params.heT (sub_pos.mpr params.hp1)
  have h2 : 0 ≤ params.eS / (1 - params.p ^ θT) :=
    div_nonneg params.heS (sub_nonneg.mpr (pow_le_one₀ params.hp0.le params.hp1.le))
  linarith

theorem realOptThetaR_pos (params : StatusUpdateParams) {θT : ℕ} (hT : 1 ≤ θT) :
    0 < realOptThetaR params θT := by
  rw [realOptThetaR_def]
  have hA := coeffA_pos params hT; have hB := coeffB_pos params θT
  have hT_pos : (0 : ℝ) < θT := Nat.cast_pos.mpr hT
  have hlt : (coeffA params.p θT) ^ 2 <
      (coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
        2 * params.ω * coeffB params θT := by
    nlinarith [params.hω]
  have hsq : coeffA params.p θT <
      Real.sqrt ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
        2 * params.ω * coeffB params θT) := by
    calc coeffA params.p θT
        = Real.sqrt ((coeffA params.p θT) ^ 2) := (Real.sqrt_sq hA.le).symm
      _ < Real.sqrt ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
          2 * params.ω * coeffB params θT) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith

private lemma closedFormWeightedCost_eq_add_div (params : StatusUpdateParams) {θT : ℕ}
    (hT : 1 ≤ θT) {r : ℕ} (hr : 1 ≤ r) :
    closedFormWeightedCost params θT r =
      1 / (1 - params.p) - coeffA params.p θT + ((r : ℝ) + coeffA params.p θT) / 2 +
        ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
          2 * params.ω * coeffB params θT) /
        (2 * ((r : ℝ) + coeffA params.p θT)) := by
  have hp1T : 1 - params.p ^ θT ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ params.hp0.le params.hp1 (Nat.ne_of_gt hT)).ne'
  have hp1 : 1 - params.p ≠ 0 := sub_ne_zero.mpr params.hp1.ne'
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrA : (r : ℝ) + coeffA params.p θT ≠ 0 := by linarith [coeffA_pos params hT]
  have hD : (r : ℝ) * (1 - params.p ^ θT) + (θT : ℝ) * params.p ^ θT ≠ 0 := by
    have h1 := sub_pos.mpr (pow_lt_one₀ params.hp0.le params.hp1 (Nat.ne_of_gt hT))
    nlinarith [pow_pos params.hp0 θT, Nat.cast_nonneg (α := ℝ) θT]
  rw [closedFormWeightedCost_def, closedFormAoIR_def, closedFormEnergy_def, coeffA_def, coeffB_def]
  field_simp; ring

/-- Exact finite-difference factorization of `r ↦ F(θ_t, r)` corresponding to Eq. (513). -/
theorem closedFormWeightedCost_sub_eq (params : StatusUpdateParams) {θT : ℕ} (hT : 1 ≤ θT)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    closedFormWeightedCost params θT r₂ - closedFormWeightedCost params θT r₁ =
      ((r₂ : ℝ) - (r₁ : ℝ)) * (((r₁ : ℝ) + coeffA params.p θT) * ((r₂ : ℝ) + coeffA params.p θT) -
        ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
          2 * params.ω * coeffB params θT)) /
      (2 * ((r₁ : ℝ) + coeffA params.p θT) * ((r₂ : ℝ) + coeffA params.p θT)) := by
  have hA := coeffA_pos params hT
  have hr₁_pos : (0 : ℝ) < r₁ := Nat.cast_pos.mpr hr₁
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have hr₁A : (r₁ : ℝ) + coeffA params.p θT ≠ 0 := by linarith
  have hr₂A : (r₂ : ℝ) + coeffA params.p θT ≠ 0 := by linarith
  rw [closedFormWeightedCost_eq_add_div params hT hr₂,
    closedFormWeightedCost_eq_add_div params hT hr₁]
  field_simp; ring

private lemma realOptThetaR_add_A_sq (params : StatusUpdateParams) {θT : ℕ} (hT : 1 ≤ θT) :
    (realOptThetaR params θT + coeffA params.p θT) ^ 2 =
      (coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
        2 * params.ω * coeffB params θT := by
  rw [realOptThetaR_def, sub_add_cancel]
  exact Real.sq_sqrt (by
    have := coeffA_pos params hT; have := coeffB_pos params θT
    nlinarith [params.hω, Nat.cast_nonneg (α := ℝ) θT])

/-- On `[1, realOptThetaR]`, `r ↦ closedFormWeightedCost params θT r` is strictly decreasing. -/
theorem closedFormWeightedCost_strictAnti_le_realOpt (params : StatusUpdateParams) {θT : ℕ}
    (hT : 1 ≤ θT) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hlt : r₁ < r₂)
    (hle : (r₂ : ℝ) ≤ realOptThetaR params θT) :
    closedFormWeightedCost params θT r₂ < closedFormWeightedCost params θT r₁ := by
  have hr₂ : 1 ≤ r₂ := le_trans hr₁ hlt.le
  have hA := coeffA_pos params hT
  have hdiff := closedFormWeightedCost_sub_eq params hT hr₁ hr₂
  have hr₁_pos : (0 : ℝ) < r₁ := Nat.cast_pos.mpr hr₁
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have hu₁ : 0 < (r₁ : ℝ) + coeffA params.p θT := by linarith
  have hu₂ : 0 < (r₂ : ℝ) + coeffA params.p θT := by linarith
  have hlt_real : (r₁ : ℝ) < (r₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hprod : ((r₁ : ℝ) + coeffA params.p θT) * ((r₂ : ℝ) + coeffA params.p θT) <
      (coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
        2 * params.ω * coeffB params θT := by
    rw [← realOptThetaR_add_A_sq params hT]
    have h1 : (r₁ : ℝ) + coeffA params.p θT < realOptThetaR params θT + coeffA params.p θT := by
      linarith
    have h2 : (r₂ : ℝ) + coeffA params.p θT ≤ realOptThetaR params θT + coeffA params.p θT := by
      linarith
    nlinarith
  have hnum_neg : ((r₂ : ℝ) - (r₁ : ℝ)) *
      (((r₁ : ℝ) + coeffA params.p θT) * ((r₂ : ℝ) + coeffA params.p θT) -
        ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
          2 * params.ω * coeffB params θT)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hneg : closedFormWeightedCost params θT r₂ - closedFormWeightedCost params θT r₁ < 0 := by
    rw [hdiff]; exact div_neg_of_neg_of_pos hnum_neg (by positivity)
  linarith

/-- On `[realOptThetaR, ∞)`, `r ↦ closedFormWeightedCost params θT r` is strictly increasing. -/
theorem closedFormWeightedCost_strictMono_ge_realOpt (params : StatusUpdateParams) {θT : ℕ}
    (hT : 1 ≤ θT) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hle : realOptThetaR params θT ≤ (r₁ : ℝ))
    (hlt : r₁ < r₂) :
    closedFormWeightedCost params θT r₁ < closedFormWeightedCost params θT r₂ := by
  have hr₂ : 1 ≤ r₂ := le_trans hr₁ hlt.le
  have hA := coeffA_pos params hT
  have hdiff := closedFormWeightedCost_sub_eq params hT hr₁ hr₂
  have hr₁_pos : (0 : ℝ) < r₁ := Nat.cast_pos.mpr hr₁
  have hr₂_pos : (0 : ℝ) < r₂ := Nat.cast_pos.mpr hr₂
  have hu₁ : 0 < (r₁ : ℝ) + coeffA params.p θT := by linarith
  have hu₂ : 0 < (r₂ : ℝ) + coeffA params.p θT := by linarith
  have hlt_real : (r₁ : ℝ) < (r₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hprod : (coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
      2 * params.ω * coeffB params θT <
      ((r₁ : ℝ) + coeffA params.p θT) * ((r₂ : ℝ) + coeffA params.p θT) := by
    rw [← realOptThetaR_add_A_sq params hT]
    have hr_pos : 0 < realOptThetaR params θT + coeffA params.p θT := by
      linarith [realOptThetaR_pos params hT]
    have h1 : realOptThetaR params θT + coeffA params.p θT ≤ (r₁ : ℝ) + coeffA params.p θT := by
      linarith
    have h2 : realOptThetaR params θT + coeffA params.p θT < (r₂ : ℝ) + coeffA params.p θT := by
      linarith
    nlinarith
  have hnum_pos : 0 < ((r₂ : ℝ) - (r₁ : ℝ)) *
      (((r₁ : ℝ) + coeffA params.p θT) * ((r₂ : ℝ) + coeffA params.p θT) -
        ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
          2 * params.ω * coeffB params θT)) :=
    mul_pos (by linarith) (by linarith)
  have hpos : 0 < closedFormWeightedCost params θT r₂ - closedFormWeightedCost params θT r₁ := by
    rw [hdiff]; exact div_pos hnum_pos (by positivity)
  linarith

/-- For any fixed `θT ≥ 1` and any `θR ≥ θT`, `bestThetaR params θT ≥ θT` and achieves
closed-form weighted cost at most `closedFormWeightedCost params θT θR`. -/
theorem closedFormWeightedCost_bestThetaR_le (params : StatusUpdateParams) {θT θR : ℕ}
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) :
    θT ≤ bestThetaR params θT ∧
      closedFormWeightedCost params θT (bestThetaR params θT) ≤
        closedFormWeightedCost params θT θR := by
  set rLo := max θT (Nat.floor (realOptThetaR params θT))
  set rHi := max θT (Nat.ceil (realOptThetaR params θT))
  have h1 : θT ≤ rLo := le_max_left _ _
  have h2 : θT ≤ rHi := le_max_left _ _
  have hle_best : θT ≤ bestThetaR params θT := by
    rw [bestThetaR_def]; dsimp only; split_ifs <;> assumption
  have hcand : min (closedFormWeightedCost params θT rHi) (closedFormWeightedCost params θT rLo) ≤
      closedFormWeightedCost params θT θR := by
    have hfloor : (Nat.floor (realOptThetaR params θT) : ℝ) ≤ realOptThetaR params θT :=
      Nat.floor_le (realOptThetaR_pos params hT).le
    have hceil : realOptThetaR params θT ≤ (Nat.ceil (realOptThetaR params θT) : ℝ) :=
      Nat.le_ceil _
    have hpair : θR < rLo ∨ rHi < θR ∨ θR = rLo ∨ θR = rHi := by
      have hc : Nat.ceil (realOptThetaR params θT) ≤ Nat.floor (realOptThetaR params θT) + 1 := by
        rw [Nat.ceil_le]; push_cast
        exact (Nat.lt_floor_add_one (realOptThetaR params θT)).le
      omega
    rcases hpair with hlt_lo | hgt_hi | rfl | rfl
    · have hrLo_eq : rLo = Nat.floor (realOptThetaR params θT) := by
        have : ¬ Nat.floor (realOptThetaR params θT) ≤ θT := by omega
        exact max_eq_right (le_of_not_ge this)
      have hrLo_le : (rLo : ℝ) ≤ realOptThetaR params θT := by rw [hrLo_eq]; exact hfloor
      have hlt_cost := closedFormWeightedCost_strictAnti_le_realOpt params hT
        (hT.trans hTR) hlt_lo hrLo_le
      exact (min_le_right _ _).trans hlt_cost.le
    · have hrHi_le : realOptThetaR params θT ≤ (rHi : ℝ) :=
        hceil.trans (Nat.cast_le.mpr (le_max_right _ _))
      have hlt_cost := closedFormWeightedCost_strictMono_ge_realOpt params hT
        (hT.trans h2) hrHi_le hgt_hi
      exact (min_le_left _ _).trans hlt_cost.le
    · exact min_le_right _ _
    · exact min_le_left _ _
  refine ⟨hle_best, ?_⟩
  rw [bestThetaR_def]; dsimp only
  split_ifs with h
  · exact (min_eq_left h).symm ▸ hcand
  · exact (min_eq_right (le_of_not_ge h)).symm ▸ hcand

/-- Theorem 3 (`\label{coro:thetaropt}`, Eq. (29), optimization statement): any minimizer
`θR ≥ θT` of `r ↦ closedFormWeightedCost params θT r` belongs to the two-element floor/ceiling
candidate set. -/
theorem opt_thetaR_mem_pair (params : StatusUpdateParams) {θT θR : ℕ}
    (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    (hmin : ∀ r : ℕ, θT ≤ r →
      closedFormWeightedCost params θT θR ≤ closedFormWeightedCost params θT r) :
    θR = max θT (Nat.ceil (realOptThetaR params θT)) ∨
      θR = max θT (Nat.floor (realOptThetaR params θT)) := by
  set rLo := max θT (Nat.floor (realOptThetaR params θT))
  set rHi := max θT (Nat.ceil (realOptThetaR params θT))
  have hfloor : (Nat.floor (realOptThetaR params θT) : ℝ) ≤ realOptThetaR params θT :=
    Nat.floor_le (realOptThetaR_pos params hT).le
  have hceil : realOptThetaR params θT ≤ (Nat.ceil (realOptThetaR params θT) : ℝ) := Nat.le_ceil _
  have hc : Nat.ceil (realOptThetaR params θT) ≤ Nat.floor (realOptThetaR params θT) + 1 := by
    rw [Nat.ceil_le]; push_cast
    exact (Nat.lt_floor_add_one (realOptThetaR params θT)).le
  by_contra hnot
  push Not at hnot
  have hcase : θR < rLo ∨ rHi < θR := by omega
  rcases hcase with hlt_lo | hgt_hi
  · have hrLo_eq : rLo = Nat.floor (realOptThetaR params θT) := by
      have : ¬ Nat.floor (realOptThetaR params θT) ≤ θT := by omega
      exact max_eq_right (le_of_not_ge this)
    have hlt_cost := closedFormWeightedCost_strictAnti_le_realOpt params hT
      (hT.trans hTR) hlt_lo (by rw [hrLo_eq]; exact hfloor)
    linarith [hmin rLo (le_max_left _ _)]
  · have hlt_cost := closedFormWeightedCost_strictMono_ge_realOpt params hT
      (hT.trans (le_max_left _ _)) (hceil.trans (Nat.cast_le.mpr (le_max_right _ _))) hgt_hi
    linarith [hmin rHi (le_max_left _ _)]

/-- Theorem 3 (`\label{coro:thetaropt}`, Eq. (29), MDP policy statement): if
`twoThresholdPolicy θT θR` is average-cost optimal for `prob:avgmin`, then `θR` satisfies
Eq. (29). -/
theorem opt_thetaR_of_optimal_twoThresholdPolicy (params : StatusUpdateParams)
    {θT θR : ℕ} (hT : 1 ≤ θT) (hTR : θT ≤ θR)
    (hopt : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost params π AoIState.init c → closedFormWeightedCost params θT θR - 1 / 2 ≤ c) :
    θR = max θT (Nat.ceil (realOptThetaR params θT)) ∨
      θR = max θT (Nat.floor (realOptThetaR params θT)) :=
  opt_thetaR_mem_pair params hT hTR fun _ hr ↦
    twoThreshold_minimizes_closedFormWeightedCost params hT hTR hopt hT hr

/-! ### Special Case `E_s = 0` (`AgeVSenergy.tex:517`) and Line Search (`AgeVSenergy.tex:519`) -/

private lemma coeffA_lt_at_one (params : StatusUpdateParams) {θT : ℕ} (hT : 2 ≤ θT) :
    coeffA params.p θT < coeffA params.p 1 := by
  have hp0 := params.hp0; have hp1 := params.hp1
  have h1p : 0 < 1 - params.p := sub_pos.mpr hp1
  have h1pT : 0 < 1 - params.p ^ θT :=
    sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (Nat.ne_of_gt (by omega)))
  rw [coeffA_def, coeffA_def, pow_one, Nat.cast_one, one_mul, div_lt_div_iff₀ h1pT h1p]
  have hgeom : 1 - params.p ^ θT = (1 - params.p) * ∑ k ∈ Finset.range θT, params.p ^ k := by
    rw [geom_sum_eq hp1.ne]; have : params.p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne; field_simp; ring
  have hsum_gt : (θT : ℝ) * params.p ^ (θT - 1) < ∑ k ∈ Finset.range θT, params.p ^ k := by
    have hmem0 : 0 ∈ Finset.range θT := Finset.mem_range.mpr (by omega)
    have hle : ∀ k ∈ Finset.range θT, params.p ^ (θT - 1) ≤ params.p ^ k := fun k hk ↦
      pow_le_pow_of_le_one hp0.le hp1.le (by rw [Finset.mem_range] at hk; omega)
    have hlt0 : params.p ^ (θT - 1) < params.p ^ 0 := by
      rw [pow_zero]; exact pow_lt_one₀ hp0.le hp1 (by omega)
    have hsum := Finset.sum_lt_sum hle ⟨0, hmem0, hlt0⟩
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum
  have hmul : (θT : ℝ) * params.p ^ (θT - 1) * (1 - params.p) < 1 - params.p ^ θT := by
    rw [hgeom]; nlinarith
  have hp_pow : params.p ^ θT = params.p * params.p ^ (θT - 1) := by
    rw [← pow_succ', show θT - 1 + 1 = θT by omega]
  rw [hp_pow]; nlinarith

/-- When `E_s = 0` (`AgeVSenergy.tex:517`), `θT = 1` strictly dominates every `2 ≤ θT ≤ θR`
in `closedFormWeightedCost`. -/
theorem closedFormWeightedCost_one_lt_of_eS_eq_zero (params : StatusUpdateParams)
    (heS : params.eS = 0) {θT θR : ℕ} (hT : 2 ≤ θT) (hTR : θT ≤ θR) :
    closedFormWeightedCost params 1 θR < closedFormWeightedCost params θT θR := by
  have hp0 := params.hp0; have hp1 := params.hp1
  have hA1 := coeffA_pos params (θT := 1) le_rfl
  have hAT := coeffA_pos params (θT := θT) (by omega)
  have hAlt := coeffA_lt_at_one params hT
  have h1p : 1 - params.p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have h1pT : 1 - params.p ^ θT ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hp0.le hp1 (Nat.ne_of_gt (by omega))).ne'
  have hr_pos : (0 : ℝ) < θR := Nat.cast_pos.mpr (by omega)
  have hT_pos : (1 : ℝ) < θT := by exact_mod_cast (by omega : 1 < θT)
  have hrA1 : (0 : ℝ) < (θR : ℝ) + coeffA params.p 1 := by linarith
  have hrAT : (0 : ℝ) < (θR : ℝ) + coeffA params.p θT := by linarith
  have hD : (θR : ℝ) * (1 - params.p ^ θT) + (θT : ℝ) * params.p ^ θT ≠ 0 :=
    (stationaryDenom_pos hp0 hp1 (by omega) hTR).ne'
  have hD1 : (θR : ℝ) * (1 - params.p) + params.p ≠ 0 := by
    have := stationaryDenom_pos hp0 hp1 le_rfl (by omega : 1 ≤ θR)
    simpa only [pow_one, Nat.cast_one, one_mul] using this.ne'
  have hΔ : closedFormAoIR params.p 1 θR < closedFormAoIR params.p θT θR := by
    have hrew1 : closedFormAoIR params.p 1 θR =
        ((θR : ℝ) ^ 2 + 1 * coeffA params.p 1) / (2 * ((θR : ℝ) + coeffA params.p 1)) +
          1 / (1 - params.p) := by
      have hne1 : (θR : ℝ) + coeffA params.p 1 ≠ 0 := hrA1.ne'
      rw [closedFormAoIR_def, coeffA_def, pow_one, Nat.cast_one]
      field_simp; ring
    have hrewT : closedFormAoIR params.p θT θR =
        ((θR : ℝ) ^ 2 + (θT : ℝ) * coeffA params.p θT) /
          (2 * ((θR : ℝ) + coeffA params.p θT)) + 1 / (1 - params.p) := by
      have hneT : (θR : ℝ) + coeffA params.p θT ≠ 0 := hrAT.ne'
      rw [closedFormAoIR_def, coeffA_def]
      field_simp; ring
    rw [hrew1, hrewT, add_lt_add_iff_right, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsub : 0 ≤ (θR : ℝ) - (θT : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hTR)
    have h1 : 0 < (θR : ℝ) * (((θR : ℝ) - (θT : ℝ)) * (coeffA params.p 1 - coeffA params.p θT) +
        ((θT : ℝ) - 1) * coeffA params.p 1) +
        ((θT : ℝ) - 1) * coeffA params.p 1 * coeffA params.p θT := by
      have ht1 := mul_nonneg hsub (sub_nonneg.mpr hAlt.le)
      have ht2 := mul_pos (sub_pos.mpr hT_pos) hA1
      have ht3 := mul_pos (mul_pos (sub_pos.mpr hT_pos) hA1) hAT
      nlinarith
    linarith
  have hE : closedFormEnergy params 1 θR < closedFormEnergy params θT θR := by
    have hrew1 : closedFormEnergy params 1 θR =
        (params.eT / (1 - params.p)) / ((θR : ℝ) + coeffA params.p 1) := by
      have hne1 : (θR : ℝ) + coeffA params.p 1 ≠ 0 := hrA1.ne'
      rw [closedFormEnergy_def, heS, coeffA_def, pow_one, Nat.cast_one]
      field_simp; ring
    have hrewT : closedFormEnergy params θT θR =
        (params.eT / (1 - params.p)) / ((θR : ℝ) + coeffA params.p θT) := by
      have hneT : (θR : ℝ) + coeffA params.p θT ≠ 0 := hrAT.ne'
      rw [closedFormEnergy_def, heS, coeffA_def]
      field_simp; ring
    rw [hrew1, hrewT]
    exact div_lt_div_of_pos_left (div_pos params.heT (sub_pos.mpr hp1)) hrAT (by linarith)
  rw [closedFormWeightedCost_def, closedFormWeightedCost_def]
  nlinarith [params.hω]

/-- When `E_s = 0` (`AgeVSenergy.tex:517`), there exists a single-threshold optimal stationary
policy with `θ_t = 1` (using only `.sleep` and `.senseTransmit`). -/
theorem exists_singleThreshold_optimal_of_eS_eq_zero (params : StatusUpdateParams)
    (heS : params.eS = 0) :
    ∃ (θR : ℕ) (h1R : 1 ≤ θR) (gStar : ℝ),
      gStar = closedFormWeightedCost params 1 θR - 1 / 2 ∧
      (∀ x₀ : AoIState,
        HasAvgCost params (twoThresholdPolicy 1 θR le_rfl h1R).toPolicy.toMarkov x₀ gStar) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState) {c : ℝ}, HasAvgCost params π x₀ c → gStar ≤ c) := by
  obtain ⟨θT, θR, hT, hTR, gStar, hg, havg, _, hopt⟩ :=
    exists_twoThreshold_optimal_avgPolicy params
  have h1 : θT = 1 := by
    by_contra hne
    have h2 : 2 ≤ θT := by omega
    have hlt := closedFormWeightedCost_one_lt_of_eS_eq_zero params heS h2 hTR
    have hcost := hasAvgCost_twoThresholdPolicy params 1 θR le_rfl (by omega) AoIState.init
    have hle :=
      hopt (twoThresholdPolicy 1 θR le_rfl (by omega)).toPolicy.toMarkov AoIState.init hcost
    linarith
  subst h1
  exact ⟨θR, hTR, gStar, hg, havg, hopt⟩

/-- Explicit constructive cutoff `C` exceeding `\sqrt{2 ω ((1 - p)^{-1} E_t + E_s)}`
(`AgeVSenergy.tex:519`) above which `θ_r = θ_t` and `θ_t ↦ F(θ_t, θ_t)` is strictly increasing. -/
noncomputable def lineSearchCutoff (params : StatusUpdateParams) : ℕ :=
  max 1 (Nat.floor (Real.sqrt (2 * params.ω * ((params.eT + params.eS) / (1 - params.p)))) + 1)

theorem lineSearchCutoff_def (params : StatusUpdateParams) :
    lineSearchCutoff params =
      max 1 (Nat.floor (Real.sqrt (2 * params.ω * ((params.eT + params.eS) / (1 - params.p)))) +
        1) := by
  unfold lineSearchCutoff; rfl

/-- Line-search cutoff property (`AgeVSenergy.tex:519`): `C > √(2ω((1-p)⁻¹ E_t + E_s))`, and
for all `θT ≥ C`: (i) `realOptThetaR params θT < θT`, so `bestThetaR params θT = θT` (attaining
`θ_r = θ_t`); and (ii) `θT ↦ closedFormWeightedCost params θT θT` is strictly increasing. -/
theorem line_search_bound (params : StatusUpdateParams) :
    let C := lineSearchCutoff params
    Real.sqrt (2 * params.ω * (params.eT / (1 - params.p) + params.eS)) < (C : ℝ) ∧
    (∀ θT : ℕ, C ≤ θT →
      realOptThetaR params θT < (θT : ℝ) ∧
      bestThetaR params θT = θT ∧
      (∀ θR : ℕ, θT ≤ θR →
        closedFormWeightedCost params θT θT ≤ closedFormWeightedCost params θT θR) ∧
      closedFormWeightedCost params θT θT < closedFormWeightedCost params (θT + 1) (θT + 1)) := by
  intro C
  have hω := params.hω; have heT := params.heT; have heS := params.heS
  have h1p : 0 < 1 - params.p := sub_pos.mpr params.hp1
  set M := 2 * params.ω * ((params.eT + params.eS) / (1 - params.p))
  have hM_nonneg : 0 ≤ M := by positivity
  have hC_gt_sqrtM : Real.sqrt M < (C : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.sqrt M)
    have hle : ((Nat.floor (Real.sqrt M) + 1 : ℕ) : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor (Real.sqrt M) + 1)
    push_cast at hle; linarith
  have hle_M : 2 * params.ω * (params.eT / (1 - params.p) + params.eS) ≤ M := by
    have h1 : params.eS ≤ params.eS / (1 - params.p) :=
      le_div_self heS h1p (sub_le_self 1 params.hp0.le)
    have h2 :
        params.eT / (1 - params.p) + params.eS ≤ (params.eT + params.eS) / (1 - params.p) := by
      rw [add_div]; linarith
    nlinarith
  have hC_gt_paper :
      Real.sqrt (2 * params.ω * (params.eT / (1 - params.p) + params.eS)) < (C : ℝ) :=
    lt_of_le_of_lt (Real.sqrt_le_sqrt hle_M) hC_gt_sqrtM
  refine ⟨hC_gt_paper, fun θT hθT ↦ ?_⟩
  have hT : 1 ≤ θT := (le_max_left 1 _).trans hθT
  have hθT_gt_sqrtM : Real.sqrt M < (θT : ℝ) := lt_of_lt_of_le hC_gt_sqrtM (Nat.cast_le.mpr hθT)
  have hM_lt_sq : M < (θT : ℝ) ^ 2 := by
    have := Real.sq_sqrt hM_nonneg
    nlinarith [Real.sqrt_nonneg M]
  have hB_le : coeffB params θT ≤ (params.eT + params.eS) / (1 - params.p) := by
    rw [coeffB_def]
    have hpow_le : params.p ^ θT ≤ params.p := by
      calc params.p ^ θT ≤ params.p ^ 1 := pow_le_pow_of_le_one params.hp0.le params.hp1.le hT
        _ = params.p := pow_one _
    have hden : 1 - params.p ≤ 1 - params.p ^ θT := by linarith
    have hes : params.eS / (1 - params.p ^ θT) ≤ params.eS / (1 - params.p) :=
      div_le_div_of_nonneg_left heS h1p hden
    rw [add_div]; linarith
  have hrOpt_lt : realOptThetaR params θT < (θT : ℝ) := by
    have hA := coeffA_pos params hT
    have hT_pos : (0 : ℝ) < θT := Nat.cast_pos.mpr hT
    have hsq_lt : (coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
        2 * params.ω * coeffB params θT < ((θT : ℝ) + coeffA params.p θT) ^ 2 := by
      have hωB : 2 * params.ω * coeffB params θT ≤ M :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
      have hTA : 0 < (θT : ℝ) * coeffA params.p θT := mul_pos hT_pos hA
      nlinarith
    have hsqrt_lt : Real.sqrt ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
        2 * params.ω * coeffB params θT) < (θT : ℝ) + coeffA params.p θT := by
      calc Real.sqrt ((coeffA params.p θT) ^ 2 + (θT : ℝ) * coeffA params.p θT +
            2 * params.ω * coeffB params θT)
          < Real.sqrt (((θT : ℝ) + coeffA params.p θT) ^ 2) :=
            Real.sqrt_lt_sqrt (by
              have := coeffB_pos params θT; nlinarith [sq_nonneg (coeffA params.p θT)]) hsq_lt
        _ = (θT : ℝ) + coeffA params.p θT := Real.sqrt_sq (by linarith)
    rw [realOptThetaR_def]; linarith
  have hbest_eq : bestThetaR params θT = θT := by
    have hfl_le : Nat.floor (realOptThetaR params θT) ≤ θT :=
      Nat.floor_le_of_le (by exact_mod_cast hrOpt_lt.le)
    have hce_le : Nat.ceil (realOptThetaR params θT) ≤ θT := Nat.ceil_le.mpr hrOpt_lt.le
    rw [bestThetaR_def]; dsimp only
    rw [max_eq_left hfl_le, max_eq_left hce_le, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hmin_r : ∀ θR : ℕ, θT ≤ θR →
      closedFormWeightedCost params θT θT ≤ closedFormWeightedCost params θT θR := fun θR hTR ↦ by
    simpa only [hbest_eq] using (closedFormWeightedCost_bestThetaR_le params hT hTR).2
  have hdiag_lt :
      closedFormWeightedCost params θT θT < closedFormWeightedCost params (θT + 1) (θT + 1) := by
    have hdiag_eq : ∀ k : ℕ, 1 ≤ k → closedFormWeightedCost params k k =
        (k : ℝ) / 2 + 1 / (1 - params.p) +
          params.ω * (((1 - params.p ^ k) / (1 - params.p) * params.eT + params.eS) / (k : ℝ)) :=
      fun k hk ↦ by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        rw [closedFormWeightedCost_def, closedFormAoIR_def, closedFormEnergy_def]
        have hden : (k : ℝ) * (1 - params.p ^ k) + (k : ℝ) * params.p ^ k = (k : ℝ) := by ring
        rw [hden, sub_self, mul_zero, zero_mul, zero_div, add_zero]
    rw [hdiag_eq θT hT, hdiag_eq (θT + 1) (Nat.succ_pos θT)]
    have hp0 := params.hp0
    have h1pne : 1 - params.p ≠ 0 := h1p.ne'
    have hT0 : (θT : ℝ) ≠ 0 := by positivity
    have hT10 : ((θT + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnum_le : ((1 - params.p ^ θT * ((θT : ℝ) * (1 - params.p) + 1)) / (1 - params.p) *
        params.eT + params.eS) ≤ (params.eT + params.eS) / (1 - params.p) := by
      have hterm_nonneg : 0 ≤ params.p ^ θT * ((θT : ℝ) * (1 - params.p) + 1) := by
        have := pow_nonneg hp0.le θT; positivity
      have h1 : (1 - params.p ^ θT * ((θT : ℝ) * (1 - params.p) + 1)) / (1 - params.p) *
          params.eT ≤ params.eT / (1 - params.p) := by
        calc (1 - params.p ^ θT * ((θT : ℝ) * (1 - params.p) + 1)) / (1 - params.p) * params.eT
            ≤ 1 / (1 - params.p) * params.eT :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) h1p.le) heT.le
          _ = params.eT / (1 - params.p) := by ring
      have h2 : params.eS ≤ params.eS / (1 - params.p) :=
        le_div_self heS h1p (sub_le_self 1 hp0.le)
      rw [add_div]; linarith
    have hdiff_diag :
        (((θT + 1 : ℕ) : ℝ) / 2 + 1 / (1 - params.p) + params.ω *
          (((1 - params.p ^ (θT + 1)) / (1 - params.p) * params.eT + params.eS) /
            ((θT + 1 : ℕ) : ℝ))) -
        ((θT : ℝ) / 2 + 1 / (1 - params.p) + params.ω *
          (((1 - params.p ^ θT) / (1 - params.p) * params.eT + params.eS) / (θT : ℝ))) =
        1 / 2 - params.ω *
          ((1 - params.p ^ θT * ((θT : ℝ) * (1 - params.p) + 1)) / (1 - params.p) * params.eT +
            params.eS) / ((θT : ℝ) * ((θT : ℝ) + 1)) := by
      push_cast; rw [pow_succ]; field_simp; ring
    have hbound : params.ω *
        ((1 - params.p ^ θT * ((θT : ℝ) * (1 - params.p) + 1)) / (1 - params.p) * params.eT +
          params.eS) / ((θT : ℝ) * ((θT : ℝ) + 1)) < 1 / 2 := by
      have hω_le : 2 * params.ω * ((1 - params.p ^ θT * ((θT : ℝ) * (1 - params.p) + 1)) /
          (1 - params.p) * params.eT + params.eS) ≤ M :=
        mul_le_mul_of_nonneg_left hnum_le (by positivity)
      have hden_gt : M < (θT : ℝ) * ((θT : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) θT]
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  exact ⟨hrOpt_lt, hbest_eq, hmin_r, hdiag_lt⟩

/-- Existence of an optimal threshold pair `(θT, θR)` with `1 ≤ θT ≤ lineSearchCutoff params`
and `θR = bestThetaR params θT` minimizing `closedFormWeightedCost` globally over
`1 ≤ θT' ≤ θR'`. -/
theorem exists_optimal_thresholds_le_lineSearchCutoff (params : StatusUpdateParams) :
    ∃ (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR),
      θT ≤ lineSearchCutoff params ∧
      θR = bestThetaR params θT ∧
      (∀ (θT' θR' : ℕ), 1 ≤ θT' → θT' ≤ θR' →
        closedFormWeightedCost params θT θR ≤ closedFormWeightedCost params θT' θR') ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState),
        avgCostLimsup params (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀ ≤
          avgCostLimsup params π x₀) := by
  set C := lineSearchCutoff params
  have hC1 : 1 ≤ C := le_max_left 1 _
  have ⟨_, hline⟩ := line_search_bound params
  have hdiag_mono : ∀ θT : ℕ, C ≤ θT →
      closedFormWeightedCost params C C ≤ closedFormWeightedCost params θT θT := by
    intro θT hCθ
    induction θT, hCθ using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hline k hk).2.2.2.le
  let S : Finset ℕ := Finset.Icc 1 C
  have hSne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hC1⟩⟩
  obtain ⟨θT, hmem, hminS⟩ :=
    S.exists_min_image (fun t ↦ closedFormWeightedCost params t (bestThetaR params t)) hSne
  have hT : 1 ≤ θT := (Finset.mem_Icc.mp hmem).1
  have hTC : θT ≤ C := (Finset.mem_Icc.mp hmem).2
  set θR := bestThetaR params θT
  have hTR : θT ≤ θR := (closedFormWeightedCost_bestThetaR_le params hT le_rfl).1
  have hglobal : ∀ θT' θR' : ℕ, 1 ≤ θT' → θT' ≤ θR' →
      closedFormWeightedCost params θT θR ≤ closedFormWeightedCost params θT' θR' := by
    intro θT' θR' hT' hTR'
    by_cases hC' : θT' ≤ C
    · have h1 := hminS θT' (Finset.mem_Icc.mpr ⟨hT', hC'⟩)
      have h2 := (closedFormWeightedCost_bestThetaR_le params hT' hTR').2
      exact h1.trans h2
    · have hgt : C ≤ θT' := Nat.le_of_not_ge hC'
      have hbestC : bestThetaR params C = C := (hline C le_rfl).2.1
      have h1 : closedFormWeightedCost params θT θR ≤ closedFormWeightedCost params C C := by
        simpa only [hbestC] using hminS C (Finset.mem_Icc.mpr ⟨hC1, le_rfl⟩)
      have h2 := hdiag_mono θT' hgt
      have h3 := (hline θT' hgt).2.2.1 θR' hTR'
      exact h1.trans (h2.trans h3)
  refine ⟨θT, θR, hT, hTR, hTC, rfl, hglobal, fun π x₀ ↦ ?_⟩
  obtain ⟨θT₀, θR₀, hT₀, hTR₀, _, _, havg₀, hlim₀, _⟩ :=
    exists_twoThreshold_optimal_avgPolicy params
  have hle_cost := hglobal θT₀ θR₀ hT₀ hTR₀
  have havg_this := hasAvgCost_twoThresholdPolicy params θT θR hT hTR x₀
  rw [avgCostLimsup_eq_ofReal_of_hasAvgCost params havg_this]
  have hlim_le : ENNReal.ofReal (closedFormWeightedCost params θT θR - 1 / 2) ≤
      avgCostLimsup params (twoThresholdPolicy θT₀ θR₀ hT₀ hTR₀).toPolicy.toMarkov x₀ := by
    rw [avgCostLimsup_eq_ofReal_of_hasAvgCost params (havg₀ x₀)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hlim_le.trans (hlim₀ π x₀)

end Papers.arxiv_2108_06007
