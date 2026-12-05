module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My A. Vu, Nam H. Nguyen, Hanh Le T. Nguyen,
   Anh N. Ta, Mong H. Nguyen, "Optimal fire allocation in a combat model of mixed NCW type",
   arXiv:2104.02983, https://arxiv.org/abs/2104.02983. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02983.Optimality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Numerical Benchmark Engagements for the Mixed NCW Lanchester Model

Formalization under standard Lean axioms of the three numerical benchmark combat engagements from
`BvsARN.tex` (Section 3):

- Case 1 (`case1Engagement`, `case1_threatRates`, `case1_optimalAllocation_eq`,
  `case1_optimal_maximizes_B`, `case1_optimal_beats_allocR`,
  `case1_optimal_strictly_beats_allocR`, `case1_exists_firstStage_witness`,
  `case1_exists_strict_firstStage_witness`): `b_2 = 9/20` dominates `b_1 = 1/5` and `b_3 = 1/25`,
  making `allocN` optimal and strictly superior to `allocR` on `(0, T]`.
- Case 2 (`case2Engagement`, `case2_threatRates`, `case2_optimalAllocation_eq`, `case2MixedAlloc`,
  `case2MixedAlloc_mem_admissibleAllocations`, `case2_optimal_maximizes_B`,
  `case2_optimal_beats_mixed`, `case2_optimal_strictly_beats_mixed`,
  `case2_exists_firstStage_witness`, `case2_exists_strict_firstStage_witness`): `b_1 = 1/5`
  dominates `b_2 = 3/25` and `b_3 = 1/25`, making `allocR` optimal and strictly superior to
  `case2MixedAlloc = (7/10, 1/5, 1/10)` on `(0, T]`.
- Case 3 (`case3Engagement`, `case3_threatRates`, `case3_optimalAllocation_eq`,
  `case3_optimal_maximizes_B`, `case3_optimal_beats_allocR`, `case3_optimal_beats_allocN`,
  `case3_optimal_strictly_beats_allocR`, `case3_optimal_strictly_beats_allocN`,
  `case3_exists_firstStage_witness`, `case3_exists_strict_firstStage_witness`): `b_3 = 3/10`
  dominates `b_1 = 1/5` and `b_2 = 2/25`, making `allocA` optimal and strictly superior to both
  `allocR` and `allocN` on `(0, T]`.

## Source correspondence

- `BvsARN.tex`, Section 3: numerical parameter tables, initial
  troop levels, threatening rates, optimal first-stage fire allocations, and contrasting strategies
  for the three benchmark engagements.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02983

/-! ### Private Trajectory Restriction, Positivity, and Optimality Helpers -/

private def ValidEngagement (E : CombatEngagement) : Prop :=
  0 ≤ E.alphaC ∧ E.alphaD ≤ E.alphaC ∧ 0 ≤ E.betaR ∧ 0 ≤ E.betaN ∧
  0 ≤ E.betaA ∧ 0 ≤ E.gammaA ∧ 0 < E.B0 ∧ 0 < E.R0 ∧ 0 < E.N0 ∧ 0 < E.A0

private lemma isFirstStageTrajOn_mono
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ} {π : Fin 3 → ℝ} {T₁ T₂ : ℝ}
    {B R N A : ℝ → ℝ} (hT : T₁ ≤ T₂)
    (htraj : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T₂ B R N A) :
    IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T₁ B R N A := by
  rcases htraj with ⟨⟨hB0, hR0, hN0, hA0, hBc, hRc, hNc, hAc, hBd, hRd, hNd, hAd⟩, hnn⟩
  refine ⟨⟨hB0, hR0, hN0, hA0,
    hBc.mono (Set.Icc_subset_Icc_right hT), hRc.mono (Set.Icc_subset_Icc_right hT),
    hNc.mono (Set.Icc_subset_Icc_right hT), hAc.mono (Set.Icc_subset_Icc_right hT),
    fun t ht ↦ hBd t (Set.Ioo_subset_Ioo_right hT ht),
    fun t ht ↦ hRd t (Set.Ioo_subset_Ioo_right hT ht),
    fun t ht ↦ hNd t (Set.Ioo_subset_Ioo_right hT ht),
    fun t ht ↦ hAd t (Set.Ioo_subset_Ioo_right hT ht)⟩,
    fun t ht ↦ hnn t (Set.Icc_subset_Icc_right hT ht)⟩

private lemma exists_subinterval_pos {B : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hBc : ContinuousOn B (Set.Icc 0 T)) (hB₀ : 0 < B 0) :
    ∃ T' > 0, T' ≤ T ∧ ∀ t ∈ Set.Icc 0 T', 0 < B t := by
  have hnhds : {t : ℝ | 0 < B t} ∈ nhdsWithin 0 (Set.Icc 0 T) :=
    (hBc 0 (Set.left_mem_Icc.mpr hT.le)).preimage_mem_nhdsWithin (Ioi_mem_nhds hB₀)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  refine ⟨min T (δ / 2), lt_min hT (half_pos hδ), min_le_left _ _, fun t ht ↦ ?_⟩
  refine hsub ⟨?_, ht.1, ht.2.trans (min_le_left _ _)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)

private lemma exists_joint_firstStage_two {E : CombatEngagement} (hE : ValidEngagement E)
    (π₁ π₂ : Fin 3 → ℝ) :
    ∃ T > 0, ∃ B₁ R₁ N₁ A₁ B₂ R₂ N₂ A₂ : ℝ → ℝ,
      IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
        E.B0 E.R0 E.N0 E.A0 π₁ T B₁ R₁ N₁ A₁ ∧
      IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
        E.B0 E.R0 E.N0 E.A0 π₂ T B₂ R₂ N₂ A₂ := by
  rcases hE with ⟨_, _, _, _, _, _, hB₀, hR₀, hN₀, hA₀⟩
  obtain ⟨T₁, hT₁, B₁, R₁, N₁, A₁, h₁⟩ := exists_firstStage_isMixedNCWTrajOn
    E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA E.B0 E.R0 E.N0 E.A0 π₁ hB₀ hR₀ hN₀ hA₀
  obtain ⟨T₂, hT₂, B₂, R₂, N₂, A₂, h₂⟩ := exists_firstStage_isMixedNCWTrajOn
    E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA E.B0 E.R0 E.N0 E.A0 π₂ hB₀ hR₀ hN₀ hA₀
  exact ⟨min T₁ T₂, lt_min hT₁ hT₂, B₁, R₁, N₁, A₁, B₂, R₂, N₂, A₂,
    isFirstStageTrajOn_mono (min_le_left _ _) h₁, isFirstStageTrajOn_mono (min_le_right _ _) h₂⟩

private lemma exists_strict_witness_two {E : CombatEngagement} (hE : ValidEngagement E)
    {πStar π : Fin 3 → ℝ}
    (hdom : ∀ {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ},
      IsMixedNCWTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
        E.B0 E.R0 E.N0 E.A0 πStar T BStar RStar NStar AStar →
      IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
        E.B0 E.R0 E.N0 E.A0 π T B R N A →
      (∀ t ∈ Set.Icc 0 T, 0 < B t) → ∀ t ∈ Set.Ioc 0 T, B t < BStar t) :
    ∃ T > 0, ∃ BStar RStar NStar AStar B R N A : ℝ → ℝ,
      IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
        E.B0 E.R0 E.N0 E.A0 πStar T BStar RStar NStar AStar ∧
      IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
        E.B0 E.R0 E.N0 E.A0 π T B R N A ∧
      (∀ t ∈ Set.Icc 0 T, 0 < B t) ∧ ∀ t ∈ Set.Ioc 0 T, B t < BStar t := by
  obtain ⟨T₀, hT₀, BStar, RStar, NStar, AStar, B, R, N, A, hStar, hAlt⟩ :=
    exists_joint_firstStage_two hE πStar π
  obtain ⟨T, hT, hTT₀, hBpos⟩ :=
    exists_subinterval_pos hT₀ hAlt.1.2.2.2.2.1 (hAlt.1.1 ▸ hE.2.2.2.2.2.2.1)
  have hStar' := isFirstStageTrajOn_mono hTT₀ hStar
  have hAlt' := isFirstStageTrajOn_mono hTT₀ hAlt
  exact ⟨T, hT, BStar, RStar, NStar, AStar, B, R, N, A, hStar', hAlt', hBpos,
    hdom hStar'.1 hAlt' hBpos⟩

private lemma combatEngagement_optimal_maximizes_B {E : CombatEngagement} (hE : ValidEngagement E)
    {πStar π : Fin 3 → ℝ}
    (hopt : optimalAllocation (threatRateR E.alphaC E.betaR)
      (threatRateN E.alphaD E.alphaC E.betaN E.R0 E.N0)
      (threatRateA E.gammaA E.betaA) = πStar)
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
      E.B0 E.R0 E.N0 E.A0 πStar T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
      E.B0 E.R0 E.N0 E.A0 π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t := by
  rcases hE with ⟨hαc, hα, hβR, hβN, hβA, hγA, _, hR₀, hN₀, _⟩
  exact E.optimalAllocation_maximizes_B hαc hα hβR hβN hβA hγA hR₀.le hN₀ hπ
    (hopt.symm ▸ htrajStar) htraj

private lemma combatEngagement_optimal_strictly_maximizes_B {E : CombatEngagement}
    (hE : ValidEngagement E) {πStar π : Fin 3 → ℝ}
    (hopt : optimalAllocation (threatRateR E.alphaC E.betaR)
      (threatRateN E.alphaD E.alphaC E.betaN E.R0 E.N0)
      (threatRateA E.gammaA E.betaA) = πStar)
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
      E.B0 E.R0 E.N0 E.A0 πStar T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn E.betaR E.betaA E.betaN E.alphaC E.alphaD E.gammaA
      E.B0 E.R0 E.N0 E.A0 π T B R N A)
    (hstrict : 0 < reducedC1 E.betaR E.betaN E.alphaC E.alphaD E.N0 π ∨
      reducedC2 E.betaR E.betaN E.betaA E.alphaC E.alphaD E.gammaA E.R0 E.N0 π <
        reducedC2 E.betaR E.betaN E.betaA E.alphaC E.alphaD E.gammaA E.R0 E.N0 πStar)
    (hBpos : ∀ t ∈ Set.Icc 0 T, 0 < B t) :
    ∀ t ∈ Set.Ioc 0 T, B t < BStar t := by
  rcases hE with ⟨hαc, hα, hβR, hβN, hβA, hγA, _, hR₀, hN₀, _⟩
  exact E.optimalAllocation_strictly_maximizes_B hαc hα hβR hβN hβA hγA hR₀.le hN₀ hπ
    (hopt.symm ▸ htrajStar) htraj (hopt.symm ▸ hstrict) hBpos

/-! ### First Benchmark Engagement -/

/-- First numerical benchmark engagement with attrition rates `\beta_R = 1/2`, `\beta_A = 1/5`,
`\beta_N = 3/10`, `\alpha_c = 2/5`, `\alpha_d = 3/20`, `\gamma_A = 1/5` and initial troop
strengths `B_0 = 170`, `R_0 = 120`, `N_0 = 20`, `A_0 = 50`. -/
noncomputable def case1Engagement : CombatEngagement :=
  { betaR := 1 / 2, betaA := 1 / 5, betaN := 3 / 10, alphaC := 2 / 5, alphaD := 3 / 20,
    gammaA := 1 / 5, B0 := 170, R0 := 120, N0 := 20, A0 := 50 }

/-- Definitional unfolding of `case1Engagement`. -/
theorem case1Engagement_def :
    case1Engagement =
      { betaR := 1 / 2, betaA := 1 / 5, betaN := 3 / 10, alphaC := 2 / 5, alphaD := 3 / 20,
        gammaA := 1 / 5, B0 := 170, R0 := 120, N0 := 20, A0 := 50 } :=
  rfl

private lemma case1_valid : ValidEngagement case1Engagement := by
  unfold ValidEngagement case1Engagement; norm_num

/-- Exact threatening rates `(b_1, b_2, b_3) = (1/5, 9/20, 1/25)` for the first benchmark
engagement `case1Engagement`. -/
theorem case1_threatRates :
    threatRateR case1Engagement.alphaC case1Engagement.betaR = 1 / 5 ∧
    threatRateN case1Engagement.alphaD case1Engagement.alphaC case1Engagement.betaN
      case1Engagement.R0 case1Engagement.N0 = 9 / 20 ∧
    threatRateA case1Engagement.gammaA case1Engagement.betaA = 1 / 25 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [case1Engagement, threatRateR_def, threatRateN_def, threatRateA_def]

/-- In `case1Engagement`, the supply-unit threatening rate `9/20` exceeds `1/5` and `1/25`, so
the canonical optimal first-stage allocation is `allocN = (0, 1, 0)`. -/
theorem case1_optimalAllocation_eq :
    optimalAllocation
      (threatRateR case1Engagement.alphaC case1Engagement.betaR)
      (threatRateN case1Engagement.alphaD case1Engagement.alphaC case1Engagement.betaN
        case1Engagement.R0 case1Engagement.N0)
      (threatRateA case1Engagement.gammaA case1Engagement.betaA) = allocN := by
  obtain ⟨hb₁, hb₂, hb₃⟩ := case1_threatRates
  rw [hb₁, hb₂, hb₃, optimalAllocation_def]
  split_ifs with h₁ h₂
  · linarith [h₁.1]
  · rfl
  · exact absurd (Or.inl ⟨by norm_num, by norm_num⟩) h₂

/-- For `case1Engagement`, concentrating all firepower on `N` via `allocN` maximizes the
remaining Blue force `B(t)` at every `t \in [0, T]` over all admissible first-stage trajectories. -/
theorem case1_optimal_maximizes_B
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn case1Engagement.betaR case1Engagement.betaA
      case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
      case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
      case1Engagement.N0 case1Engagement.A0 allocN T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn case1Engagement.betaR case1Engagement.betaA
      case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
      case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
      case1Engagement.N0 case1Engagement.A0 π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  combatEngagement_optimal_maximizes_B case1_valid case1_optimalAllocation_eq hπ htrajStar htraj

/-- In `case1Engagement`, the optimal pure supply-unit strategy `allocN` yields at least as many
remaining Blue troops `B(t)` at every `t \in [0, T]` as the pure armed-force strategy `allocR`. -/
theorem case1_optimal_beats_allocR
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (htrajStar : IsMixedNCWTrajOn case1Engagement.betaR case1Engagement.betaA
      case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
      case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
      case1Engagement.N0 case1Engagement.A0 allocN T BStar RStar NStar AStar)
    (htrajR : IsFirstStageTrajOn case1Engagement.betaR case1Engagement.betaA
      case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
      case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
      case1Engagement.N0 case1Engagement.A0 allocR T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  case1_optimal_maximizes_B allocR_mem_admissibleAllocations htrajStar htrajR

/-- In `case1Engagement`, whenever `0 < B(t)` on `[0, T]`, the optimal pure supply-unit strategy
`allocN` yields strictly more remaining Blue troops `B(t) < B^*(t)` at every `t \in (0, T]` than
the pure armed-force strategy `allocR`. -/
theorem case1_optimal_strictly_beats_allocR
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (htrajStar : IsMixedNCWTrajOn case1Engagement.betaR case1Engagement.betaA
      case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
      case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
      case1Engagement.N0 case1Engagement.A0 allocN T BStar RStar NStar AStar)
    (htrajR : IsFirstStageTrajOn case1Engagement.betaR case1Engagement.betaA
      case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
      case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
      case1Engagement.N0 case1Engagement.A0 allocR T B R N A)
    (hBpos : ∀ t ∈ Set.Icc 0 T, 0 < B t) :
    ∀ t ∈ Set.Ioc 0 T, B t < BStar t :=
  combatEngagement_optimal_strictly_maximizes_B case1_valid case1_optimalAllocation_eq
    allocR_mem_admissibleAllocations htrajStar htrajR
    (Or.inr (by norm_num [case1Engagement, reducedC2_apply, allocR_def, allocN_def])) hBpos

/-- Strict non-vacuity witness for `case1Engagement`: there exists `T > 0` admitting nonnegative
first-stage trajectories on `[0, T]` for both `allocN` and `allocR`, with `0 < B(t)` on `[0, T]`
and `B(t) < B^*(t)` throughout `(0, T]`. -/
theorem case1_exists_strict_firstStage_witness :
    ∃ T > 0, ∃ BStar RStar NStar AStar B R N A : ℝ → ℝ,
      IsFirstStageTrajOn case1Engagement.betaR case1Engagement.betaA
        case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
        case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
        case1Engagement.N0 case1Engagement.A0 allocN T BStar RStar NStar AStar ∧
      IsFirstStageTrajOn case1Engagement.betaR case1Engagement.betaA
        case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
        case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
        case1Engagement.N0 case1Engagement.A0 allocR T B R N A ∧
      (∀ t ∈ Set.Icc 0 T, 0 < B t) ∧
      ∀ t ∈ Set.Ioc 0 T, B t < BStar t :=
  exists_strict_witness_two case1_valid case1_optimal_strictly_beats_allocR

/-- Non-vacuity witness for `case1Engagement`: there exists `T > 0` admitting nonnegative
first-stage trajectories on `[0, T]` for both `allocN` and `allocR`, with `B(t) \le B^*(t)`
throughout `[0, T]`. -/
theorem case1_exists_firstStage_witness :
    ∃ T > 0, ∃ BStar RStar NStar AStar B R N A : ℝ → ℝ,
      IsFirstStageTrajOn case1Engagement.betaR case1Engagement.betaA
        case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
        case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
        case1Engagement.N0 case1Engagement.A0 allocN T BStar RStar NStar AStar ∧
      IsFirstStageTrajOn case1Engagement.betaR case1Engagement.betaA
        case1Engagement.betaN case1Engagement.alphaC case1Engagement.alphaD
        case1Engagement.gammaA case1Engagement.B0 case1Engagement.R0
        case1Engagement.N0 case1Engagement.A0 allocR T B R N A ∧
      ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t := by
  obtain ⟨T, hT, BStar, RStar, NStar, AStar, B, R, N, A, hStar, hR, _⟩ :=
    case1_exists_strict_firstStage_witness
  exact ⟨T, hT, BStar, RStar, NStar, AStar, B, R, N, A, hStar, hR,
    case1_optimal_beats_allocR hStar.1 hR⟩

/-! ### Second Benchmark Engagement -/

/-- Second numerical benchmark engagement with attrition rates `\beta_R = 1/2`, `\beta_A = 1/5`,
`\beta_N = 1/5`, `\alpha_c = 2/5`, `\alpha_d = 3/20`, `\gamma_A = 1/5` and initial troop
strengths `B_0 = 170`, `R_0 = 120`, `N_0 = 50`, `A_0 = 50`. -/
noncomputable def case2Engagement : CombatEngagement :=
  { betaR := 1 / 2, betaA := 1 / 5, betaN := 1 / 5, alphaC := 2 / 5, alphaD := 3 / 20,
    gammaA := 1 / 5, B0 := 170, R0 := 120, N0 := 50, A0 := 50 }

/-- Definitional unfolding of `case2Engagement`. -/
theorem case2Engagement_def :
    case2Engagement =
      { betaR := 1 / 2, betaA := 1 / 5, betaN := 1 / 5, alphaC := 2 / 5, alphaD := 3 / 20,
        gammaA := 1 / 5, B0 := 170, R0 := 120, N0 := 50, A0 := 50 } :=
  rfl

private lemma case2_valid : ValidEngagement case2Engagement := by
  unfold ValidEngagement case2Engagement; norm_num

/-- Exact threatening rates `(b_1, b_2, b_3) = (1/5, 3/25, 1/25)` for the second benchmark
engagement `case2Engagement`. -/
theorem case2_threatRates :
    threatRateR case2Engagement.alphaC case2Engagement.betaR = 1 / 5 ∧
    threatRateN case2Engagement.alphaD case2Engagement.alphaC case2Engagement.betaN
      case2Engagement.R0 case2Engagement.N0 = 3 / 25 ∧
    threatRateA case2Engagement.gammaA case2Engagement.betaA = 1 / 25 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [case2Engagement, threatRateR_def, threatRateN_def, threatRateA_def]

/-- In `case2Engagement`, the armed-force threatening rate `1/5` exceeds `3/25` and `1/25`, so the
canonical optimal first-stage allocation is `allocR = (1, 0, 0)`. -/
theorem case2_optimalAllocation_eq :
    optimalAllocation
      (threatRateR case2Engagement.alphaC case2Engagement.betaR)
      (threatRateN case2Engagement.alphaD case2Engagement.alphaC case2Engagement.betaN
        case2Engagement.R0 case2Engagement.N0)
      (threatRateA case2Engagement.gammaA case2Engagement.betaA) = allocR := by
  obtain ⟨hb₁, hb₂, hb₃⟩ := case2_threatRates
  rw [hb₁, hb₂, hb₃, optimalAllocation_def]
  split_ifs with h₁
  · rfl
  all_goals exact absurd ⟨by norm_num, by norm_num⟩ h₁

/-- Mixed contrasting fire allocation `(7/10, 1/5, 1/10)` splitting Blue firepower across `R`, `N`,
and `A`. -/
noncomputable def case2MixedAlloc : Fin 3 → ℝ := ![7 / 10, 1 / 5, 1 / 10]

/-- Definitional unfolding of `case2MixedAlloc`. -/
theorem case2MixedAlloc_def :
    case2MixedAlloc = ![7 / 10, 1 / 5, 1 / 10] :=
  rfl

/-- First coordinate of `case2MixedAlloc`. -/
@[simp] theorem case2MixedAlloc_zero : case2MixedAlloc 0 = 7 / 10 := rfl

/-- Second coordinate of `case2MixedAlloc`. -/
@[simp] theorem case2MixedAlloc_one : case2MixedAlloc 1 = 1 / 5 := rfl

/-- Third coordinate of `case2MixedAlloc`. -/
@[simp] theorem case2MixedAlloc_two : case2MixedAlloc 2 = 1 / 10 := rfl

/-- The mixed fire allocation `case2MixedAlloc = (7/10, 1/5, 1/10)` lies in
`admissibleAllocations`. -/
theorem case2MixedAlloc_mem_admissibleAllocations :
    case2MixedAlloc ∈ admissibleAllocations := by
  rw [mem_admissibleAllocations_iff_nonneg]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [case2MixedAlloc_def]
  · simp only [Fin.sum_univ_three, case2MixedAlloc_zero, case2MixedAlloc_one,
      case2MixedAlloc_two]
    norm_num

/-- For `case2Engagement`, concentrating all firepower on `R` via `allocR` maximizes the
remaining Blue force `B(t)` at every `t \in [0, T]` over all admissible first-stage trajectories. -/
theorem case2_optimal_maximizes_B
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn case2Engagement.betaR case2Engagement.betaA
      case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
      case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
      case2Engagement.N0 case2Engagement.A0 allocR T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn case2Engagement.betaR case2Engagement.betaA
      case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
      case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
      case2Engagement.N0 case2Engagement.A0 π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  combatEngagement_optimal_maximizes_B case2_valid case2_optimalAllocation_eq hπ htrajStar htraj

/-- In `case2Engagement`, the optimal pure strategy `allocR` yields at least as many remaining
Blue troops `B(t)` at every `t \in [0, T]` as the mixed strategy `case2MixedAlloc`. -/
theorem case2_optimal_beats_mixed
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (htrajStar : IsMixedNCWTrajOn case2Engagement.betaR case2Engagement.betaA
      case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
      case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
      case2Engagement.N0 case2Engagement.A0 allocR T BStar RStar NStar AStar)
    (htrajMixed : IsFirstStageTrajOn case2Engagement.betaR case2Engagement.betaA
      case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
      case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
      case2Engagement.N0 case2Engagement.A0 case2MixedAlloc T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  case2_optimal_maximizes_B case2MixedAlloc_mem_admissibleAllocations htrajStar htrajMixed

/-- In `case2Engagement`, whenever `0 < B(t)` on `[0, T]`, the optimal pure strategy `allocR`
yields strictly more remaining Blue troops `B(t) < B^*(t)` at every `t \in (0, T]` than the mixed
strategy `case2MixedAlloc`. -/
theorem case2_optimal_strictly_beats_mixed
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (htrajStar : IsMixedNCWTrajOn case2Engagement.betaR case2Engagement.betaA
      case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
      case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
      case2Engagement.N0 case2Engagement.A0 allocR T BStar RStar NStar AStar)
    (htrajMixed : IsFirstStageTrajOn case2Engagement.betaR case2Engagement.betaA
      case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
      case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
      case2Engagement.N0 case2Engagement.A0 case2MixedAlloc T B R N A)
    (hBpos : ∀ t ∈ Set.Icc 0 T, 0 < B t) :
    ∀ t ∈ Set.Ioc 0 T, B t < BStar t :=
  combatEngagement_optimal_strictly_maximizes_B case2_valid case2_optimalAllocation_eq
    case2MixedAlloc_mem_admissibleAllocations htrajStar htrajMixed
    (Or.inl (by norm_num [case2Engagement, reducedC1_apply, case2MixedAlloc_def])) hBpos

/-- Strict non-vacuity witness for `case2Engagement`: there exists `T > 0` admitting nonnegative
first-stage trajectories on `[0, T]` for both `allocR` and `case2MixedAlloc`, with `0 < B(t)` on
`[0, T]` and `B(t) < B^*(t)` throughout `(0, T]`. -/
theorem case2_exists_strict_firstStage_witness :
    ∃ T > 0, ∃ BStar RStar NStar AStar B R N A : ℝ → ℝ,
      IsFirstStageTrajOn case2Engagement.betaR case2Engagement.betaA
        case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
        case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
        case2Engagement.N0 case2Engagement.A0 allocR T BStar RStar NStar AStar ∧
      IsFirstStageTrajOn case2Engagement.betaR case2Engagement.betaA
        case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
        case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
        case2Engagement.N0 case2Engagement.A0 case2MixedAlloc T B R N A ∧
      (∀ t ∈ Set.Icc 0 T, 0 < B t) ∧
      ∀ t ∈ Set.Ioc 0 T, B t < BStar t :=
  exists_strict_witness_two case2_valid case2_optimal_strictly_beats_mixed

/-- Non-vacuity witness for `case2Engagement`: there exists `T > 0` admitting nonnegative
first-stage trajectories on `[0, T]` for both `allocR` and `case2MixedAlloc`, with
`B(t) \le B^*(t)` throughout `[0, T]`. -/
theorem case2_exists_firstStage_witness :
    ∃ T > 0, ∃ BStar RStar NStar AStar B R N A : ℝ → ℝ,
      IsFirstStageTrajOn case2Engagement.betaR case2Engagement.betaA
        case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
        case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
        case2Engagement.N0 case2Engagement.A0 allocR T BStar RStar NStar AStar ∧
      IsFirstStageTrajOn case2Engagement.betaR case2Engagement.betaA
        case2Engagement.betaN case2Engagement.alphaC case2Engagement.alphaD
        case2Engagement.gammaA case2Engagement.B0 case2Engagement.R0
        case2Engagement.N0 case2Engagement.A0 case2MixedAlloc T B R N A ∧
      ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t := by
  obtain ⟨T, hT, BStar, RStar, NStar, AStar, B, R, N, A, hStar, hMixed, _⟩ :=
    case2_exists_strict_firstStage_witness
  exact ⟨T, hT, BStar, RStar, NStar, AStar, B, R, N, A, hStar, hMixed,
    case2_optimal_beats_mixed hStar.1 hMixed⟩

/-! ### Third Benchmark Engagement -/

/-- Third numerical benchmark engagement with attrition rates `\beta_R = 1/2`, `\beta_A = 1/2`,
`\beta_N = 1/5`, `\alpha_c = 2/5`, `\alpha_d = 1/5`, `\gamma_A = 3/5` and initial troop
strengths `B_0 = 170`, `R_0 = 120`, `N_0 = 60`, `A_0 = 50`. -/
noncomputable def case3Engagement : CombatEngagement :=
  { betaR := 1 / 2, betaA := 1 / 2, betaN := 1 / 5, alphaC := 2 / 5, alphaD := 1 / 5,
    gammaA := 3 / 5, B0 := 170, R0 := 120, N0 := 60, A0 := 50 }

/-- Definitional unfolding of `case3Engagement`. -/
theorem case3Engagement_def :
    case3Engagement =
      { betaR := 1 / 2, betaA := 1 / 2, betaN := 1 / 5, alphaC := 2 / 5, alphaD := 1 / 5,
        gammaA := 3 / 5, B0 := 170, R0 := 120, N0 := 60, A0 := 50 } :=
  rfl

private lemma case3_valid : ValidEngagement case3Engagement := by
  unfold ValidEngagement case3Engagement; norm_num

/-- Exact threatening rates `(b_1, b_2, b_3) = (1/5, 2/25, 3/10)` for the third benchmark
engagement `case3Engagement`. -/
theorem case3_threatRates :
    threatRateR case3Engagement.alphaC case3Engagement.betaR = 1 / 5 ∧
    threatRateN case3Engagement.alphaD case3Engagement.alphaC case3Engagement.betaN
      case3Engagement.R0 case3Engagement.N0 = 2 / 25 ∧
    threatRateA case3Engagement.gammaA case3Engagement.betaA = 3 / 10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [case3Engagement, threatRateR_def, threatRateN_def, threatRateA_def]

/-- In `case3Engagement`, the independent-force threatening rate `3/10` exceeds `1/5` and `2/25`,
so the canonical optimal first-stage allocation is `allocA = (0, 0, 1)`. -/
theorem case3_optimalAllocation_eq :
    optimalAllocation
      (threatRateR case3Engagement.alphaC case3Engagement.betaR)
      (threatRateN case3Engagement.alphaD case3Engagement.alphaC case3Engagement.betaN
        case3Engagement.R0 case3Engagement.N0)
      (threatRateA case3Engagement.gammaA case3Engagement.betaA) = allocA := by
  obtain ⟨hb₁, hb₂, hb₃⟩ := case3_threatRates
  rw [hb₁, hb₂, hb₃, optimalAllocation_def]
  split_ifs with h₁ h₂
  · linarith [h₁.2]
  · rcases h₂ with ⟨h21, _⟩ | ⟨h23, _⟩ <;> linarith
  · rfl

/-- For `case3Engagement`, concentrating all firepower on `A` via `allocA` maximizes the
remaining Blue force `B(t)` at every `t \in [0, T]` over all admissible first-stage trajectories. -/
theorem case3_optimal_maximizes_B
    {π : Fin 3 → ℝ} {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (hπ : π ∈ admissibleAllocations)
    (htrajStar : IsMixedNCWTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocA T BStar RStar NStar AStar)
    (htraj : IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 π T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  combatEngagement_optimal_maximizes_B case3_valid case3_optimalAllocation_eq hπ htrajStar htraj

/-- In `case3Engagement`, the optimal pure strategy `allocA` yields at least as many remaining
Blue troops `B(t)` at every `t \in [0, T]` as the pure armed-force strategy `allocR`. -/
theorem case3_optimal_beats_allocR
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (htrajStar : IsMixedNCWTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocA T BStar RStar NStar AStar)
    (htrajR : IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocR T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  case3_optimal_maximizes_B allocR_mem_admissibleAllocations htrajStar htrajR

/-- In `case3Engagement`, the optimal pure strategy `allocA` yields at least as many remaining
Blue troops `B(t)` at every `t \in [0, T]` as the pure supply-unit strategy `allocN`. -/
theorem case3_optimal_beats_allocN
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (htrajStar : IsMixedNCWTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocA T BStar RStar NStar AStar)
    (htrajN : IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocN T B R N A) :
    ∀ t ∈ Set.Icc 0 T, B t ≤ BStar t :=
  case3_optimal_maximizes_B allocN_mem_admissibleAllocations htrajStar htrajN

/-- In `case3Engagement`, whenever `0 < B(t)` on `[0, T]`, the optimal pure strategy `allocA`
yields strictly more remaining Blue troops `B(t) < B^*(t)` at every `t \in (0, T]` than the pure
armed-force strategy `allocR`. -/
theorem case3_optimal_strictly_beats_allocR
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (htrajStar : IsMixedNCWTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocA T BStar RStar NStar AStar)
    (htrajR : IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocR T B R N A)
    (hBpos : ∀ t ∈ Set.Icc 0 T, 0 < B t) :
    ∀ t ∈ Set.Ioc 0 T, B t < BStar t :=
  combatEngagement_optimal_strictly_maximizes_B case3_valid case3_optimalAllocation_eq
    allocR_mem_admissibleAllocations htrajStar htrajR
    (Or.inr (by norm_num [case3Engagement, reducedC2_apply, allocR_def, allocA_def])) hBpos

/-- In `case3Engagement`, whenever `0 < B(t)` on `[0, T]`, the optimal pure strategy `allocA`
yields strictly more remaining Blue troops `B(t) < B^*(t)` at every `t \in (0, T]` than the pure
supply-unit strategy `allocN`. -/
theorem case3_optimal_strictly_beats_allocN
    {T : ℝ} {BStar RStar NStar AStar B R N A : ℝ → ℝ}
    (htrajStar : IsMixedNCWTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocA T BStar RStar NStar AStar)
    (htrajN : IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
      case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
      case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
      case3Engagement.N0 case3Engagement.A0 allocN T B R N A)
    (hBpos : ∀ t ∈ Set.Icc 0 T, 0 < B t) :
    ∀ t ∈ Set.Ioc 0 T, B t < BStar t :=
  combatEngagement_optimal_strictly_maximizes_B case3_valid case3_optimalAllocation_eq
    allocN_mem_admissibleAllocations htrajStar htrajN
    (Or.inr (by norm_num [case3Engagement, reducedC2_apply, allocN_def, allocA_def])) hBpos

/-- Strict non-vacuity witness for `case3Engagement`: there exists `T > 0` admitting nonnegative
first-stage trajectories on `[0, T]` for `allocA`, `allocR`, and `allocN`, with `0 < B_R(t)` and
`0 < B_N(t)` on `[0, T]` and both `B_R(t) < B^*(t)` and `B_N(t) < B^*(t)` on `(0, T]`. -/
theorem case3_exists_strict_firstStage_witness :
    ∃ T > 0, ∃ BStar RStar NStar AStar BR RR NR AR BN RN NN AN : ℝ → ℝ,
      IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
        case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
        case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
        case3Engagement.N0 case3Engagement.A0 allocA T BStar RStar NStar AStar ∧
      IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
        case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
        case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
        case3Engagement.N0 case3Engagement.A0 allocR T BR RR NR AR ∧
      IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
        case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
        case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
        case3Engagement.N0 case3Engagement.A0 allocN T BN RN NN AN ∧
      (∀ t ∈ Set.Icc 0 T, 0 < BR t ∧ 0 < BN t) ∧
      ∀ t ∈ Set.Ioc 0 T, BR t < BStar t ∧ BN t < BStar t := by
  obtain ⟨T₀, hT₀, BStar, RStar, NStar, AStar, BR, RR, NR, AR, hStar, hR⟩ :=
    exists_joint_firstStage_two case3_valid allocA allocR
  obtain ⟨T₃, hT₃, BN, RN, NN, AN, hN⟩ := exists_firstStage_isMixedNCWTrajOn
    case3Engagement.betaR case3Engagement.betaA case3Engagement.betaN case3Engagement.alphaC
    case3Engagement.alphaD case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
    case3Engagement.N0 case3Engagement.A0 allocN case3_valid.2.2.2.2.2.2.1
    case3_valid.2.2.2.2.2.2.2.1 case3_valid.2.2.2.2.2.2.2.2.1 case3_valid.2.2.2.2.2.2.2.2.2
  obtain ⟨T₁, hT₁, hT₁T₀, hBR₁⟩ :=
    exists_subinterval_pos hT₀ hR.1.2.2.2.2.1 (hR.1.1 ▸ case3_valid.2.2.2.2.2.2.1)
  obtain ⟨T₂, hT₂, hT₂T₃, hBN₂⟩ :=
    exists_subinterval_pos hT₃ hN.1.2.2.2.2.1 (hN.1.1 ▸ case3_valid.2.2.2.2.2.2.1)
  have hTT₀ : min T₁ T₂ ≤ T₀ := (min_le_left _ _).trans hT₁T₀
  have hStar' := isFirstStageTrajOn_mono hTT₀ hStar
  have hR' := isFirstStageTrajOn_mono hTT₀ hR
  have hN' := isFirstStageTrajOn_mono ((min_le_right T₁ T₂).trans hT₂T₃) hN
  have hBR : ∀ t ∈ Set.Icc 0 (min T₁ T₂), 0 < BR t :=
    fun t ht ↦ hBR₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hBN : ∀ t ∈ Set.Icc 0 (min T₁ T₂), 0 < BN t :=
    fun t ht ↦ hBN₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  exact ⟨min T₁ T₂, lt_min hT₁ hT₂, BStar, RStar, NStar, AStar, BR, RR, NR, AR, BN, RN, NN, AN,
    hStar', hR', hN', fun t ht ↦ ⟨hBR t ht, hBN t ht⟩, fun t ht ↦
      ⟨case3_optimal_strictly_beats_allocR hStar'.1 hR' hBR t ht,
       case3_optimal_strictly_beats_allocN hStar'.1 hN' hBN t ht⟩⟩

/-- Non-vacuity witness for `case3Engagement`: there exists `T > 0` admitting nonnegative
first-stage trajectories on `[0, T]` for `allocA`, `allocR`, and `allocN`, with both
`B_R(t) \le B^*(t)` and `B_N(t) \le B^*(t)` throughout `[0, T]`. -/
theorem case3_exists_firstStage_witness :
    ∃ T > 0, ∃ BStar RStar NStar AStar BR RR NR AR BN RN NN AN : ℝ → ℝ,
      IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
        case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
        case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
        case3Engagement.N0 case3Engagement.A0 allocA T BStar RStar NStar AStar ∧
      IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
        case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
        case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
        case3Engagement.N0 case3Engagement.A0 allocR T BR RR NR AR ∧
      IsFirstStageTrajOn case3Engagement.betaR case3Engagement.betaA
        case3Engagement.betaN case3Engagement.alphaC case3Engagement.alphaD
        case3Engagement.gammaA case3Engagement.B0 case3Engagement.R0
        case3Engagement.N0 case3Engagement.A0 allocN T BN RN NN AN ∧
      ∀ t ∈ Set.Icc 0 T, BR t ≤ BStar t ∧ BN t ≤ BStar t := by
  obtain ⟨T, hT, BStar, RStar, NStar, AStar, BR, RR, NR, AR, BN, RN, NN, AN,
      htrajStar, htrajR, htrajN, _, hstrict⟩ := case3_exists_strict_firstStage_witness
  exact ⟨T, hT, BStar, RStar, NStar, AStar, BR, RR, NR, AR, BN, RN, NN, AN,
    htrajStar, htrajR, htrajN, fun t ht ↦ ⟨case3_optimal_beats_allocR htrajStar.1 htrajR t ht,
      case3_optimal_beats_allocN htrajStar.1 htrajN t ht⟩⟩

end Papers.arxiv_2104_02983
end
