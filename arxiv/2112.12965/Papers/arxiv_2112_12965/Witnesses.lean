module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Chia Michael Yeh, Yan Zheng, Junpeng
   Wang, Huiyuan Chen, Zhongfang Zhuang, Wei Zhang, Eamonn Keogh, "Error-bounded Approximate
   Time Series Joins Using Compact Dictionary Representations of Time Series", arXiv:2112.12965,
   https://arxiv.org/abs/2112.12965. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12965.Algorithms
public import Papers.arxiv_2112_12965.Defs
public import Papers.arxiv_2112_12965.Guarantees
public import Papers.arxiv_2112_12965.Metrics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Non-Vacuity, Sharpness, and Counterexample Witnesses

This module provides concrete, non-degenerate intended-domain witnesses verifying that every
main theorem and definition in `Papers.arxiv_2112_12965` is jointly satisfiable and sharp:

* `learnDictionary_exceeds_n_div_m_counterexample`: an explicit 10-point time series (`m = 4`)
  on which an actual execution of Algorithm 1 (`learnDictionary` with exact Euclidean self-join
  `selfJoinMatrixProfileReal`) completes `3` non-excluded iterations (`chosen = [3, 6, 0]`),
  strictly exceeding the informal `n / m = 10 / 4 = 2.5` bound on `main.tex:471`.
* `witness_joint_guarantees_and_exact_discord`: concrete non-constant time series
  `T_B ∈ ℝ^6`, `T_A ∈ ℝ^5` (`m = 3`) and a proper compressed dictionary `D` (`0 < e_max ≤ 2`,
  `𝐃_{B,3} ⊊ 𝐁_3`) jointly satisfying Proposition 1, Guarantee 1, Guarantee 2, Algorithm 2
  exactness, and Exact Time Series Discord certification (`IsStrictDiscord`).
* `sharpness_discord_gap_eq_maxError`, `sharpness_discord_gap_lt_maxError`: boundary
  sharpness showing that `gap = e_max` fails strict uniqueness and `gap < e_max` can misidentify
  the true discord.
* `witness_zNormDist_pearsonCorr`: concrete non-constant, non-collinear length-3 subsequences
  witnessing `0 < seriesStd x`, `0 < seriesStd y`, `pearsonCorr x y = 1 / 2`, and
  `zNormDist x y = √3`.
* `witness_overlap_merge`: concrete overlapping slices in `T_B ∈ ℝ^6` where `Slice.merge`
  strictly reduces stored length (`6 < 8`) and drives `maxError` to `0`.
-/

public section

namespace Papers.arxiv_2112_12965

/-! ### 1. Concrete Algorithm 1 execution exceeding `n / m` (`main.tex:471`) -/

/-- Concrete 10-point time series `[0, 0, 0, 0, 10, 0, 0, 0, 0, 100]` witnessing `3 > 10 / 4`
non-excluded iterations of Algorithm 1 with subsequence length `m = 4`. -/
def counterexampleSeries : TimeSeries 10 :=
  WithLp.toLp 2 ![0, 0, 0, 0, 10, 0, 0, 0, 0, 100]

private theorem dist_sq_fin4 (x y : TimeSeries 4) :
    dist x y ^ 2 =
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem abs_sub_le_dist_fin4 (x y : TimeSeries 4) (k : Fin 4) :
    |x k - y k| ≤ dist x y := by
  rw [dist_eq_norm]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k

private theorem counterexample_dist_0_5 :
    dist (subsequence counterexampleSeries 4 (by omega) 0)
      (subsequence counterexampleSeries 4 (by omega) 5) = 0 := by
  rw [dist_eq_zero]
  ext k
  fin_cases k <;> simp [subsequence_apply, counterexampleSeries]

private theorem counterexample_dist_0_3 :
    dist (subsequence counterexampleSeries 4 (by omega) 0)
      (subsequence counterexampleSeries 4 (by omega) 3) = 10 := by
  have hsq : dist (subsequence counterexampleSeries 4 (by omega) 0)
      (subsequence counterexampleSeries 4 (by omega) 3) ^ 2 = 10 ^ 2 := by
    rw [dist_sq_fin4]
    simp [subsequence_apply, counterexampleSeries]
  nlinarith [dist_nonneg (x := subsequence counterexampleSeries 4 (by omega) 0)
    (y := subsequence counterexampleSeries 4 (by omega) 3)]

private theorem counterexample_dist_0_4 :
    dist (subsequence counterexampleSeries 4 (by omega) 0)
      (subsequence counterexampleSeries 4 (by omega) 4) = 10 := by
  have hsq : dist (subsequence counterexampleSeries 4 (by omega) 0)
      (subsequence counterexampleSeries 4 (by omega) 4) ^ 2 = 10 ^ 2 := by
    rw [dist_sq_fin4]
    simp [subsequence_apply, counterexampleSeries]
  nlinarith [dist_nonneg (x := subsequence counterexampleSeries 4 (by omega) 0)
    (y := subsequence counterexampleSeries 4 (by omega) 4)]

private theorem counterexample_dist_0_6 :
    dist (subsequence counterexampleSeries 4 (by omega) 0)
      (subsequence counterexampleSeries 4 (by omega) 6) = 100 := by
  have hsq : dist (subsequence counterexampleSeries 4 (by omega) 0)
      (subsequence counterexampleSeries 4 (by omega) 6) ^ 2 = 100 ^ 2 := by
    rw [dist_sq_fin4]
    simp [subsequence_apply, counterexampleSeries]
  nlinarith [dist_nonneg (x := subsequence counterexampleSeries 4 (by omega) 0)
    (y := subsequence counterexampleSeries 4 (by omega) 6)]

private theorem counterexample_dist_6_1 :
    dist (subsequence counterexampleSeries 4 (by omega) 6)
      (subsequence counterexampleSeries 4 (by omega) 1) = 90 := by
  have hsq : dist (subsequence counterexampleSeries 4 (by omega) 6)
      (subsequence counterexampleSeries 4 (by omega) 1) ^ 2 = 90 ^ 2 := by
    rw [dist_sq_fin4]
    simp only [subsequence_apply, counterexampleSeries]
    norm_num
  nlinarith [dist_nonneg (x := subsequence counterexampleSeries 4 (by omega) 6)
    (y := subsequence counterexampleSeries 4 (by omega) 1)]

private theorem counterexample_selfJoin_nonneg (i : Fin 7) :
    0 ≤ selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) i := by
  apply le_selfJoinMatrixProfileReal
  · fin_cases i
    · exact ⟨5, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  · intro _ _; exact dist_nonneg

private theorem counterexample_selfJoin_0 :
    selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 0 = 0 := by
  apply le_antisymm
  · calc
      selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 0
        ≤ dist (subsequence counterexampleSeries 4 (by omega) 0)
            (subsequence counterexampleSeries 4 (by omega) 5) :=
          selfJoinMatrixProfileReal_le counterexampleSeries (by omega) 0 5 (by decide)
      _ = 0 := counterexample_dist_0_5
  · exact counterexample_selfJoin_nonneg 0

private theorem counterexample_selfJoin_3 :
    selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 3 = 10 := by
  apply le_antisymm
  · calc
      selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 3
        ≤ dist (subsequence counterexampleSeries 4 (by omega) 3)
            (subsequence counterexampleSeries 4 (by omega) 0) :=
          selfJoinMatrixProfileReal_le counterexampleSeries (by omega) 3 0 (by decide)
      _ = 10 := by rw [dist_comm]; exact counterexample_dist_0_3
  · apply le_selfJoinMatrixProfileReal counterexampleSeries (by omega) 3 ⟨0, by decide⟩
    intro j hj
    fin_cases j
    · change 10 ≤ dist (subsequence counterexampleSeries 4 (by omega) 3)
        (subsequence counterexampleSeries 4 (by omega) 0)
      rw [dist_comm, counterexample_dist_0_3]
    · exact absurd (by decide : inExclusionZone 4 3 1) hj
    · exact absurd (by decide : inExclusionZone 4 3 2) hj
    · exact absurd (by decide : inExclusionZone 4 3 3) hj
    · exact absurd (by decide : inExclusionZone 4 3 4) hj
    · exact absurd (by decide : inExclusionZone 4 3 5) hj
    · change 10 ≤ dist (subsequence counterexampleSeries 4 (by omega) 3)
        (subsequence counterexampleSeries 4 (by omega) 6)
      calc
        (10 : ℝ) = |subsequence counterexampleSeries 4 (by omega) 3 1 -
            subsequence counterexampleSeries 4 (by omega) 6 1| := by
          simp only [subsequence_apply, counterexampleSeries]; norm_num
        _ ≤ dist (subsequence counterexampleSeries 4 (by omega) 3)
            (subsequence counterexampleSeries 4 (by omega) 6) :=
          abs_sub_le_dist_fin4 _ _ 1

private theorem counterexample_selfJoin_4 :
    selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 4 = 10 := by
  apply le_antisymm
  · calc
      selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 4
        ≤ dist (subsequence counterexampleSeries 4 (by omega) 4)
            (subsequence counterexampleSeries 4 (by omega) 0) :=
          selfJoinMatrixProfileReal_le counterexampleSeries (by omega) 4 0 (by decide)
      _ = 10 := by rw [dist_comm]; exact counterexample_dist_0_4
  · apply le_selfJoinMatrixProfileReal counterexampleSeries (by omega) 4 ⟨0, by decide⟩
    intro j hj
    fin_cases j
    · change 10 ≤ dist (subsequence counterexampleSeries 4 (by omega) 4)
        (subsequence counterexampleSeries 4 (by omega) 0)
      rw [dist_comm, counterexample_dist_0_4]
    · change 10 ≤ dist (subsequence counterexampleSeries 4 (by omega) 4)
        (subsequence counterexampleSeries 4 (by omega) 1)
      calc
        (10 : ℝ) = |subsequence counterexampleSeries 4 (by omega) 4 0 -
            subsequence counterexampleSeries 4 (by omega) 1 0| := by
          simp only [subsequence_apply, counterexampleSeries]; norm_num
        _ ≤ dist (subsequence counterexampleSeries 4 (by omega) 4)
            (subsequence counterexampleSeries 4 (by omega) 1) :=
          abs_sub_le_dist_fin4 _ _ 0
    · exact absurd (by decide : inExclusionZone 4 4 2) hj
    · exact absurd (by decide : inExclusionZone 4 4 3) hj
    · exact absurd (by decide : inExclusionZone 4 4 4) hj
    · exact absurd (by decide : inExclusionZone 4 4 5) hj
    · exact absurd (by decide : inExclusionZone 4 4 6) hj

private theorem counterexample_selfJoin_5 :
    selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 5 = 0 := by
  apply le_antisymm
  · calc
      selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 5
        ≤ dist (subsequence counterexampleSeries 4 (by omega) 5)
            (subsequence counterexampleSeries 4 (by omega) 0) :=
          selfJoinMatrixProfileReal_le counterexampleSeries (by omega) 5 0 (by decide)
      _ = 0 := by rw [dist_comm]; exact counterexample_dist_0_5
  · exact counterexample_selfJoin_nonneg 5

private theorem counterexample_selfJoin_6 :
    selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 6 = 90 := by
  apply le_antisymm
  · calc
      selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 6
        ≤ dist (subsequence counterexampleSeries 4 (by omega) 6)
            (subsequence counterexampleSeries 4 (by omega) 1) :=
          selfJoinMatrixProfileReal_le counterexampleSeries (by omega) 6 1 (by decide)
      _ = 90 := counterexample_dist_6_1
  · apply le_selfJoinMatrixProfileReal counterexampleSeries (by omega) 6 ⟨1, by decide⟩
    intro j hj
    fin_cases j
    · change 90 ≤ dist (subsequence counterexampleSeries 4 (by omega) 6)
        (subsequence counterexampleSeries 4 (by omega) 0)
      rw [dist_comm, counterexample_dist_0_6]; norm_num
    · change 90 ≤ dist (subsequence counterexampleSeries 4 (by omega) 6)
        (subsequence counterexampleSeries 4 (by omega) 1)
      rw [counterexample_dist_6_1]
    · change 90 ≤ dist (subsequence counterexampleSeries 4 (by omega) 6)
        (subsequence counterexampleSeries 4 (by omega) 2)
      calc
        (90 : ℝ) ≤ |subsequence counterexampleSeries 4 (by omega) 6 3 -
            subsequence counterexampleSeries 4 (by omega) 2 3| := by
          simp only [subsequence_apply, counterexampleSeries]; norm_num
        _ ≤ dist (subsequence counterexampleSeries 4 (by omega) 6)
            (subsequence counterexampleSeries 4 (by omega) 2) :=
          abs_sub_le_dist_fin4 _ _ 3
    · change 90 ≤ dist (subsequence counterexampleSeries 4 (by omega) 6)
        (subsequence counterexampleSeries 4 (by omega) 3)
      calc
        (90 : ℝ) ≤ |subsequence counterexampleSeries 4 (by omega) 6 3 -
            subsequence counterexampleSeries 4 (by omega) 3 3| := by
          simp only [subsequence_apply, counterexampleSeries]; norm_num
        _ ≤ dist (subsequence counterexampleSeries 4 (by omega) 6)
            (subsequence counterexampleSeries 4 (by omega) 3) :=
          abs_sub_le_dist_fin4 _ _ 3
    · exact absurd (by decide : inExclusionZone 4 6 4) hj
    · exact absurd (by decide : inExclusionZone 4 6 5) hj
    · exact absurd (by decide : inExclusionZone 4 6 6) hj

/-- **End-to-end Algorithm 1 counterexample to the literal `n / m` bound (`main.tex:471`)**:
running Algorithm 1 (`learnDictionary`) on `counterexampleSeries ∈ ℝ^{10}` with `m = 4`,
Euclidean distance, and exact self-join profile `selfJoinMatrixProfileReal` executes `3`
non-excluded iterations selecting indices `[3, 6, 0]`, strictly exceeding `10 / 4 = 2.5`. -/
theorem learnDictionary_exceeds_n_div_m_counterexample :
    let P_B := selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega)
    let st := learnDictionary (m := 4) dist counterexampleSeries (by omega) P_B (fun _ ↦ false) 7
    st.chosen = [3, 6, 0] ∧ (10 : ℝ) / (4 : ℝ) < (st.chosen.length : ℝ) := by
  dsimp only
  set P_B := selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega)
  rw [learnDictionary_eq_loop]
  -- Iteration 1: smallest-index argmin is `0` with value `0`.
  have hj1 : argminWithTop
      (processedMatrixProfile P_B (learnDictionaryInit 10 4).mergedDP
        (learnDictionaryInit 10 4).chosen 4) (Nat.succ_pos _) = 0 := by
    apply argminWithTop_eq_zero_of_le
    intro k
    rw [processedMatrixProfile_eq_coe _ _ _ _ (fun _ h ↦ by simp at h),
      processedMatrixProfile_eq_coe _ _ _ _ (fun _ h ↦ by simp at h)]
    simp only [learnDictionaryInit_mergedDP, sub_zero, WithTop.coe_le_coe]
    change selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) 0 ≤
      selfJoinMatrixProfileReal (m := 4) dist counterexampleSeries (by omega) k
    rw [counterexample_selfJoin_0]
    exact counterexample_selfJoin_nonneg k
  have hmore1 : ∃ k : Fin 7,
      ∀ c ∈ (0 : Fin 7) :: (learnDictionaryInit 10 4).chosen, ¬ inExclusionZone 4 c.1 k.1 := by
    rw [learnDictionaryInit_chosen]
    exact ⟨6, by decide⟩
  rw [learnDictionaryLoop_succ_continue dist counterexampleSeries (by omega) P_B (fun _ ↦ false)
    6 (learnDictionaryInit 10 4) hj1 rfl hmore1]
  -- Iteration 2: `0, 1, 2` excluded; `3, 4, 5` have value `0`; `6` has unique min `-10`.
  set st₂ : LearnState 10 4 :=
    ⟨0 :: (learnDictionaryInit 10 4).chosen,
      ⟨4, subsequence counterexampleSeries 4 (by omega) 0⟩ :: (learnDictionaryInit 10 4).dict,
      updateMergedDP dist counterexampleSeries (by omega) 0 (learnDictionaryInit 10 4), true⟩
  have hch₂ : st₂.chosen = [0] := by simp [st₂]
  have hS₂ : ∀ i : Fin 7, st₂.mergedDP i =
      dist (subsequence counterexampleSeries 4 (by omega) 0)
        (subsequence counterexampleSeries 4 (by omega) i) := fun i ↦
    updateMergedDP_of_false (m := 4) dist counterexampleSeries (by omega) 0
      (learnDictionaryInit_hasMergedDP 10 4) i
  have hP3 : P_B 3 = 10 := counterexample_selfJoin_3
  have hP4 : P_B 4 = 10 := counterexample_selfJoin_4
  have hP5 : P_B 5 = 0 := counterexample_selfJoin_5
  have hP6 : P_B 6 = 90 := counterexample_selfJoin_6
  have hj2 : argminWithTop
      (processedMatrixProfile P_B st₂.mergedDP st₂.chosen 4) (Nat.succ_pos _) = 6 := by
    apply argminWithTop_eq_of_strict_min
    intro k hk
    rw [hch₂]
    have h6 : processedMatrixProfile P_B st₂.mergedDP [0] 4 6 = ↑(-10 : ℝ) := by
      rw [processedMatrixProfile_eq_coe _ _ _ _ (by decide), hS₂ 6, hP6, counterexample_dist_0_6]
      norm_num
    rw [h6]
    fin_cases k
    · change ↑(-10 : ℝ) < processedMatrixProfile P_B st₂.mergedDP [0] 4 0
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
    · change ↑(-10 : ℝ) < processedMatrixProfile P_B st₂.mergedDP [0] 4 1
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
    · change ↑(-10 : ℝ) < processedMatrixProfile P_B st₂.mergedDP [0] 4 2
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
    · change ↑(-10 : ℝ) < processedMatrixProfile P_B st₂.mergedDP [0] 4 3
      rw [processedMatrixProfile_eq_coe _ _ _ _ (by decide), hS₂ 3, hP3, counterexample_dist_0_3,
        WithTop.coe_lt_coe]
      norm_num
    · change ↑(-10 : ℝ) < processedMatrixProfile P_B st₂.mergedDP [0] 4 4
      rw [processedMatrixProfile_eq_coe _ _ _ _ (by decide), hS₂ 4, hP4, counterexample_dist_0_4,
        WithTop.coe_lt_coe]
      norm_num
    · change ↑(-10 : ℝ) < processedMatrixProfile P_B st₂.mergedDP [0] 4 5
      rw [processedMatrixProfile_eq_coe _ _ _ _ (by decide), hS₂ 5, hP5, counterexample_dist_0_5,
        WithTop.coe_lt_coe]
      norm_num
    · exact absurd rfl hk
  have hmore2 : ∃ k : Fin 7, ∀ c ∈ (6 : Fin 7) :: st₂.chosen, ¬ inExclusionZone 4 c.1 k.1 := by
    rw [hch₂]
    exact ⟨3, by decide⟩
  rw [learnDictionaryLoop_succ_continue dist counterexampleSeries (by omega) P_B (fun _ ↦ false)
    5 st₂ hj2 rfl hmore2]
  -- Iteration 3: only index `3` remains finite; all indices become excluded afterwards.
  set st₃ : LearnState 10 4 :=
    ⟨6 :: st₂.chosen,
      ⟨4, subsequence counterexampleSeries 4 (by omega) 6⟩ :: st₂.dict,
      updateMergedDP dist counterexampleSeries (by omega) 6 st₂, true⟩
  have hch₃ : st₃.chosen = [6, 0] := by simp [st₃, hch₂]
  have hj3 : argminWithTop
      (processedMatrixProfile P_B st₃.mergedDP st₃.chosen 4) (Nat.succ_pos _) = 3 := by
    apply argminWithTop_eq_of_strict_min
    intro k hk
    rw [hch₃]
    rw [processedMatrixProfile_eq_coe _ _ _ _ (by decide)]
    fin_cases k
    · change ↑(P_B 3 - st₃.mergedDP 3) < processedMatrixProfile P_B st₃.mergedDP [6, 0] 4 0
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
    · change ↑(P_B 3 - st₃.mergedDP 3) < processedMatrixProfile P_B st₃.mergedDP [6, 0] 4 1
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
    · change ↑(P_B 3 - st₃.mergedDP 3) < processedMatrixProfile P_B st₃.mergedDP [6, 0] 4 2
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
    · exact absurd rfl hk
    · change ↑(P_B 3 - st₃.mergedDP 3) < processedMatrixProfile P_B st₃.mergedDP [6, 0] 4 4
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
    · change ↑(P_B 3 - st₃.mergedDP 3) < processedMatrixProfile P_B st₃.mergedDP [6, 0] 4 5
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
    · change ↑(P_B 3 - st₃.mergedDP 3) < processedMatrixProfile P_B st₃.mergedDP [6, 0] 4 6
      rw [processedMatrixProfile_eq_top _ _ _ _ (by decide)]; exact WithTop.coe_lt_top _
  have hexh3 : ∀ k : Fin 7, ∃ c ∈ (3 : Fin 7) :: st₃.chosen, inExclusionZone 4 c.1 k.1 := by
    rw [hch₃]
    intro k
    fin_cases k
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨3, by simp, by decide⟩
    · exact ⟨6, by simp, by decide⟩
    · exact ⟨6, by simp, by decide⟩
    · exact ⟨6, by simp, by decide⟩
  rw [learnDictionaryLoop_succ_exhaust dist counterexampleSeries (by omega) P_B (fun _ ↦ false)
    4 st₃ hj3 rfl hexh3]
  constructor
  · simp [hch₃]
  · simp [hch₃]
    norm_num

/-! ### 2. Joint Non-Vacuity Witness for Guarantees 1–2, Algorithm 2, and Exact Discord -/

/-- Concrete database time series `T_B = [0, 1, 0, 2, 0, 1] ∈ ℝ^6`. -/
def witnessTB : TimeSeries 6 :=
  WithLp.toLp 2 ![0, 1, 0, 2, 0, 1]

/-- Concrete query time series `T_A = [0, 1, 0, 2, 20] ∈ ℝ^5` with discord at index `2`. -/
def witnessTA : TimeSeries 5 :=
  WithLp.toLp 2 ![0, 1, 0, 2, 20]

/-- Concrete compressed 2-entry dictionary `D = [B_0, B_1]` extracted from `witnessTB` (`m = 3`). -/
def witnessDict : Dictionary :=
  [⟨3, subsequence witnessTB 3 (by omega) 0⟩, ⟨3, subsequence witnessTB 3 (by omega) 1⟩]

private theorem dist_sq_fin3 (x y : TimeSeries 3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem abs_sub_le_dist_fin3 (x y : TimeSeries 3) (k : Fin 3) :
    |x k - y k| ≤ dist x y := by
  rw [dist_eq_norm]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k

/-- **Joint non-vacuity witness**: on concrete non-constant time series `witnessTB ∈ ℝ^6`,
`witnessTA ∈ ℝ^5` (`m = 3`), and compressed proper dictionary `witnessDict`, all hypotheses
of Proposition 1, Lemma 1 / Guarantee 1, Lemma 2 / Guarantee 2, Algorithm 2 exactness, and
Exact Time Series Discord Discovery are jointly inhabited with `0 < e_max ≤ 2`, certifying
that index `2` is the unique strict discord of `matrixProfile dist witnessTA witnessTB`. -/
theorem witness_joint_guarantees_and_exact_discord :
    ∃ (hD : (dictAllSubsequences witnessDict 3).Nonempty),
      dictAllSubsequences witnessDict 3 ⊆ allSubsequencesSet witnessTB 3 (by omega) ∧
      0 < maxError (m := 3) dist witnessTB witnessDict (by omega) hD ∧
      maxError (m := 3) dist witnessTB witnessDict (by omega) hD ≤ 2 ∧
      NoFalseNegativeGuarantee (m := 3) dist witnessTB witnessDict (by omega) hD ∧
      MaxErrorGuarantee (m := 3) dist witnessTB witnessDict (by omega) hD ∧
      (∀ i : Fin 3, joinDictionary (m := 3) dist witnessTA witnessDict (by omega) i =
        ↑(approxMatrixProfile (m := 3) dist witnessTA witnessDict (by omega) hD i)) ∧
      IsStrictDiscord
        (matrixProfile (m := 3) dist witnessTA witnessTB (by omega) (by omega)) 2 := by
  have hD : (dictAllSubsequences witnessDict 3).Nonempty :=
    dictAllSubsequences_nonempty_iff.2
      ⟨⟨3, subsequence witnessTB 3 (by omega) 0⟩, by simp [witnessDict], le_rfl⟩
  have hsub : dictAllSubsequences witnessDict 3 ⊆ allSubsequencesSet witnessTB 3 (by omega) := by
    intro x hx
    obtain ⟨e, he, hlen, i, rfl⟩ := mem_dictAllSubsequences.1 hx
    simp only [witnessDict, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have hmem :=
        subsequence_mem_allSubsequencesSet (subsequence witnessTB 3 (by omega) 0) 3 hlen i
      rw [allSubsequencesSet_self, Finset.mem_singleton] at hmem
      rw [hmem]
      exact subsequence_mem_allSubsequencesSet witnessTB 3 (by omega) 0
    · have hmem :=
        subsequence_mem_allSubsequencesSet (subsequence witnessTB 3 (by omega) 1) 3 hlen i
      rw [allSubsequencesSet_self, Finset.mem_singleton] at hmem
      rw [hmem]
      exact subsequence_mem_allSubsequencesSet witnessTB 3 (by omega) 1
  have hmem0 : subsequence witnessTB 3 (by omega) 0 ∈ dictAllSubsequences witnessDict 3 := by
    refine mem_dictAllSubsequences.2
      ⟨⟨3, subsequence witnessTB 3 (by omega) 0⟩, by simp [witnessDict], le_rfl, 0, ?_⟩
    ext k; simp [subsequence_apply]
  have hmem1 : subsequence witnessTB 3 (by omega) 1 ∈ dictAllSubsequences witnessDict 3 := by
    refine mem_dictAllSubsequences.2
      ⟨⟨3, subsequence witnessTB 3 (by omega) 1⟩, by simp [witnessDict], le_rfl, 0, ?_⟩
    ext k; simp [subsequence_apply]
  have hdict_elem : ∀ y ∈ dictAllSubsequences witnessDict 3,
      y = subsequence witnessTB 3 (by omega) 0 ∨ y = subsequence witnessTB 3 (by omega) 1 := by
    intro y hy
    obtain ⟨e, he, hlen, i, rfl⟩ := mem_dictAllSubsequences.1 hy
    simp only [witnessDict, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · left
      have hmem :=
        subsequence_mem_allSubsequencesSet (subsequence witnessTB 3 (by omega) 0) 3 hlen i
      simpa only [allSubsequencesSet_self, Finset.mem_singleton] using hmem
    · right
      have hmem :=
        subsequence_mem_allSubsequencesSet (subsequence witnessTB 3 (by omega) 1) 3 hlen i
      simpa only [allSubsequencesSet_self, Finset.mem_singleton] using hmem
  have hemax_pos : 0 < maxError dist witnessTB witnessDict (by omega) hD := by
    have h2_ge : (1 : ℝ) ≤ nnDist dist (subsequence witnessTB 3 (by omega) 2)
        (dictAllSubsequences witnessDict 3) hD := by
      rw [le_nnDist_iff]
      intro y hy
      rcases hdict_elem y hy with rfl | rfl
      · have h := abs_sub_le_dist_fin3
          (subsequence witnessTB 3 (by omega) 2) (subsequence witnessTB 3 (by omega) 0) 1
        simp only [subsequence_apply, witnessTB] at h
        norm_num at h
        exact h
      · have h := abs_sub_le_dist_fin3
          (subsequence witnessTB 3 (by omega) 2) (subsequence witnessTB 3 (by omega) 1) 0
        simp only [subsequence_apply, witnessTB] at h
        norm_num at h
        exact h
    have hle := nnDist_le_maxError dist witnessTB witnessDict (by omega) hD
      (subsequence_mem_allSubsequencesSet witnessTB 3 (by omega) 2)
    linarith
  have hemax_le : maxError dist witnessTB witnessDict (by omega) hD ≤ 2 := by
    rw [maxError_le_iff]
    intro x hx
    obtain ⟨idx, rfl⟩ := (mem_allSubsequencesSet witnessTB 3 (by omega)).1 hx
    fin_cases idx
    · calc
        nnDist dist (subsequence witnessTB 3 (by omega) 0) (dictAllSubsequences witnessDict 3) hD
          ≤ dist (subsequence witnessTB 3 (by omega) 0) (subsequence witnessTB 3 (by omega) 0) :=
            nnDist_le dist _ hD hmem0
        _ ≤ 2 := by simp
    · calc
        nnDist dist (subsequence witnessTB 3 (by omega) 1) (dictAllSubsequences witnessDict 3) hD
          ≤ dist (subsequence witnessTB 3 (by omega) 1) (subsequence witnessTB 3 (by omega) 1) :=
            nnDist_le dist _ hD hmem1
        _ ≤ 2 := by simp
    · calc
        nnDist dist (subsequence witnessTB 3 (by omega) 2) (dictAllSubsequences witnessDict 3) hD
          ≤ dist (subsequence witnessTB 3 (by omega) 2) (subsequence witnessTB 3 (by omega) 0) :=
            nnDist_le dist _ hD hmem0
        _ ≤ 2 := by
            have hsq : dist (subsequence witnessTB 3 (by omega) 2)
                (subsequence witnessTB 3 (by omega) 0) ^ 2 = 1 := by
              rw [dist_sq_fin3]; simp only [subsequence_apply, witnessTB]; norm_num
            nlinarith [dist_nonneg (x := subsequence witnessTB 3 (by omega) 2)
              (y := subsequence witnessTB 3 (by omega) 0)]
    · calc
        nnDist dist (subsequence witnessTB 3 (by omega) 3) (dictAllSubsequences witnessDict 3) hD
          ≤ dist (subsequence witnessTB 3 (by omega) 3) (subsequence witnessTB 3 (by omega) 1) :=
            nnDist_le dist _ hD hmem1
        _ ≤ 2 := by
            have hsq : dist (subsequence witnessTB 3 (by omega) 3)
                (subsequence witnessTB 3 (by omega) 1) ^ 2 = 2 := by
              rw [dist_sq_fin3]; simp only [subsequence_apply, witnessTB]; norm_num
            nlinarith [dist_nonneg (x := subsequence witnessTB 3 (by omega) 3)
              (y := subsequence witnessTB 3 (by omega) 1)]
  have hP0 : approxMatrixProfile dist witnessTA witnessDict (by omega) hD 0 = 0 := by
    apply le_antisymm
    · rw [approxMatrixProfile_apply]
      have heq : subsequence witnessTA 3 (by omega) 0 = subsequence witnessTB 3 (by omega) 0 := by
        ext k; fin_cases k <;> simp [subsequence_apply, witnessTA, witnessTB]
      rw [heq]
      exact (nnDist_le dist _ hD hmem0).trans (by simp)
    · rw [approxMatrixProfile_apply]
      exact nnDist_nonneg (fun _ _ ↦ dist_nonneg) _ hD
  have hP1 : approxMatrixProfile dist witnessTA witnessDict (by omega) hD 1 = 0 := by
    apply le_antisymm
    · rw [approxMatrixProfile_apply]
      have heq : subsequence witnessTA 3 (by omega) 1 = subsequence witnessTB 3 (by omega) 1 := by
        ext k; fin_cases k <;> simp [subsequence_apply, witnessTA, witnessTB]
      rw [heq]
      exact (nnDist_le dist _ hD hmem1).trans (by simp)
    · rw [approxMatrixProfile_apply]
      exact nnDist_nonneg (fun _ _ ↦ dist_nonneg) _ hD
  have hP2 : (18 : ℝ) ≤ approxMatrixProfile dist witnessTA witnessDict (by omega) hD 2 := by
    rw [approxMatrixProfile_apply, le_nnDist_iff]
    intro y hy
    rcases hdict_elem y hy with rfl | rfl
    · calc
        (18 : ℝ) ≤ |subsequence witnessTA 3 (by omega) 2 2 -
            subsequence witnessTB 3 (by omega) 0 2| := by
          simp only [subsequence_apply, witnessTA, witnessTB]; norm_num
        _ ≤ dist (subsequence witnessTA 3 (by omega) 2) (subsequence witnessTB 3 (by omega) 0) :=
          abs_sub_le_dist_fin3 _ _ 2
    · calc
        (18 : ℝ) ≤ |subsequence witnessTA 3 (by omega) 2 2 -
            subsequence witnessTB 3 (by omega) 1 2| := by
          simp only [subsequence_apply, witnessTA, witnessTB]; norm_num
        _ ≤ dist (subsequence witnessTA 3 (by omega) 2) (subsequence witnessTB 3 (by omega) 1) :=
          abs_sub_le_dist_fin3 _ _ 2
  have hdisc :
      IsStrictDiscord
        (matrixProfile (m := 3) dist witnessTA witnessTB (by omega) (by omega)) 2 := by
    apply exact_discord_of_dictionary_gap_gt (m := 3) dist_triangle witnessTA witnessTB witnessDict
      (by omega) (by omega) hD hsub
    intro j hj
    fin_cases j
    · change maxError (m := 3) dist witnessTB witnessDict (by omega) hD <
        approxMatrixProfile (m := 3) dist witnessTA witnessDict (by omega) hD 2 -
          approxMatrixProfile (m := 3) dist witnessTA witnessDict (by omega) hD 0
      linarith
    · change maxError (m := 3) dist witnessTB witnessDict (by omega) hD <
        approxMatrixProfile (m := 3) dist witnessTA witnessDict (by omega) hD 2 -
          approxMatrixProfile (m := 3) dist witnessTA witnessDict (by omega) hD 1
      linarith
    · exact absurd rfl hj
  exact ⟨hD, hsub, hemax_pos, hemax_le,
    no_false_negative_guarantee dist witnessTB witnessDict (by omega) hD hsub,
    max_error_guarantee_euclidean witnessTB witnessDict (by omega) hD hsub,
    fun i ↦ joinDictionary_eq_approxMatrixProfile dist witnessTA witnessDict (by omega) hD i,
    hdisc⟩

/-! ### 3. Sharpness Witnesses for Exact Discord Discovery (`main.tex:275-302`) -/

/-- Boundary sharpness at `gap = e_max`: Guarantees 1 and 2 hold with `e_max = 1` and
`P̂[0] - P̂[1] = 1 = e_max`, yet `0` is NOT a strict discord because `P[0] = P[1] = 1`. -/
theorem sharpness_discord_gap_eq_maxError :
    ∃ (P P_hat : TimeSeries 2) (e_max : ℝ),
      (∀ k : Fin 2, P k ≤ P_hat k) ∧
      (∀ k : Fin 2, |P_hat k - P k| ≤ e_max) ∧
      P_hat 0 - P_hat 1 = e_max ∧
      IsDiscord P 0 ∧ ¬ IsStrictDiscord P 0 := by
  refine ⟨WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 1], 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> norm_num
  · norm_num
  · rw [isDiscord_iff]; intro k; fin_cases k <;> norm_num
  · rw [isStrictDiscord_iff]
    push Not
    exact ⟨1, by decide, by norm_num⟩

/-- Strictness below `e_max`: when `P̂[0] - P̂[1] < e_max`, index `0` need not even be a discord
of the exact profile `P`. -/
theorem sharpness_discord_gap_lt_maxError :
    ∃ (P P_hat : TimeSeries 2) (e_max : ℝ),
      (∀ k : Fin 2, P k ≤ P_hat k) ∧
      (∀ k : Fin 2, |P_hat k - P k| ≤ e_max) ∧
      0 < P_hat 0 - P_hat 1 ∧
      P_hat 0 - P_hat 1 < e_max ∧
      ¬ IsDiscord P 0 := by
  refine ⟨WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![2, (3 : ℝ) / 2], 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num
  · intro k; fin_cases k <;> norm_num
  · norm_num
  · norm_num
  · rw [isDiscord_iff]
    push Not
    exact ⟨1, by norm_num⟩

/-! ### 4. Concrete Witness for `$z$-Normalized` Distance and Pearson Correlation -/

/-- Non-vacuity witness for `Metrics.lean`: on non-constant, non-collinear subsequences
`x = [0, 1, 2]` and `y = [0, 2, 1]`, we have `0 < seriesStd x`, `0 < seriesStd y`,
`pearsonCorr x y = 1 / 2`, and `zNormDist x y = √3 = √(2 · 3 · (1 - 1 / 2))`. -/
theorem witness_zNormDist_pearsonCorr :
    let x : TimeSeries 3 := WithLp.toLp 2 ![0, 1, 2]
    let y : TimeSeries 3 := WithLp.toLp 2 ![0, 2, 1]
    0 < seriesStd x ∧ 0 < seriesStd y ∧
      pearsonCorr x y = (1 : ℝ) / 2 ∧
      zNormDist x y = Real.sqrt 3 := by
  dsimp only
  set x : TimeSeries 3 := WithLp.toLp 2 ![0, 1, 2]
  set y : TimeSeries 3 := WithLp.toLp 2 ![0, 2, 1]
  have hmx : seriesMean x = 1 := by
    rw [seriesMean_eq_sum_div, Fin.sum_univ_three]
    simp only [x]
    norm_num
  have hmy : seriesMean y = 1 := by
    rw [seriesMean_eq_sum_div, Fin.sum_univ_three]
    simp only [y]
    norm_num
  have hvx : seriesVar x = (2 : ℝ) / 3 := by
    rw [seriesVar_eq_sum_div, Fin.sum_univ_three, hmx]
    simp only [x]
    norm_num
  have hvy : seriesVar y = (2 : ℝ) / 3 := by
    rw [seriesVar_eq_sum_div, Fin.sum_univ_three, hmy]
    simp only [y]
    norm_num
  have hsx : 0 < seriesStd x := by
    rw [seriesStd_eq_sqrt, hvx]
    exact Real.sqrt_pos.2 (by norm_num)
  have hsy : 0 < seriesStd y := by
    rw [seriesStd_eq_sqrt, hvy]
    exact Real.sqrt_pos.2 (by norm_num)
  have hcorr : pearsonCorr x y = (1 : ℝ) / 2 := by
    have hprod : seriesStd x * seriesStd y = (2 : ℝ) / 3 := by
      rw [seriesStd_eq_sqrt, seriesStd_eq_sqrt, hvx, hvy, Real.mul_self_sqrt (by norm_num)]
    rw [pearsonCorr_eq_sum_div, Fin.sum_univ_three, hmx, hmy, hprod]
    simp only [x, y]
    norm_num
  have hdist : zNormDist x y = Real.sqrt 3 := by
    rw [zNormDist_eq_sqrt_pearsonCorr hsx hsy, hcorr]
    norm_num
  exact ⟨hsx, hsy, hcorr, hdist⟩

/-! ### 5. Concrete Witness for Overlap Merging (`main.tex:452-454`, Fig. 6) -/

/-- Non-vacuity witness for overlap merging: on `witnessTB ∈ ℝ^6`, merging overlapping slices
`[0, 4)` and `[2, 6)` strictly reduces stored size (`6 < 4 + 4`) and achieves `maxError = 0`. -/
theorem witness_overlap_merge :
    let s₁ : Slice 6 := ⟨0, 4, by omega⟩
    let s₂ : Slice 6 := ⟨2, 4, by omega⟩
    let merged := s₁.merge s₂
    merged.len < s₁.len + s₂.len ∧
      ∃ hD : (dictAllSubsequences [merged.toDictEntry witnessTB] 3).Nonempty,
        maxError dist witnessTB [merged.toDictEntry witnessTB] (by omega) hD = 0 := by
  dsimp only
  set s₁ : Slice 6 := ⟨0, 4, by omega⟩
  set s₂ : Slice 6 := ⟨2, 4, by omega⟩
  set merged := s₁.merge s₂
  have hlt : merged.len < s₁.len + s₂.len :=
    merge_len_lt_add_of_overlap (s₁ := s₁) (s₂ := s₂) (by simp [s₁, s₂])
  have hlen : 3 ≤ (merged.toDictEntry witnessTB).len := by
    simp [merged, s₁, s₂]
  have hD : (dictAllSubsequences [merged.toDictEntry witnessTB] 3).Nonempty :=
    dictAllSubsequences_nonempty_iff.2 ⟨merged.toDictEntry witnessTB, List.mem_cons_self, hlen⟩
  refine ⟨hlt, hD, ?_⟩
  apply maxError_eq_zero_of_subset (fun _ ↦ dist_self _) (fun _ _ ↦ dist_nonneg)
  intro x hx
  obtain ⟨i, rfl⟩ := (mem_allSubsequencesSet witnessTB 3 (by omega)).1 hx
  have hm_len : merged.len = 6 := by simp [merged, s₁, s₂]
  have hm_start : merged.start = 0 := by simp [merged, s₁, s₂]
  have hi_bound : i.1 < (merged.toDictEntry witnessTB).len - 3 + 1 := by
    rw [Slice.toDictEntry_len, hm_len]
    exact i.2
  refine mem_dictAllSubsequences.2
    ⟨merged.toDictEntry witnessTB, List.mem_cons_self, hlen, ⟨i.1, hi_bound⟩, ?_⟩
  ext k
  rw [subsequence_apply, subsequence_apply, Slice.toDictEntry_series_apply]
  exact congrArg (fun idx : Fin 6 ↦ witnessTB idx) (Fin.ext (by dsimp only; omega))

end Papers.arxiv_2112_12965
