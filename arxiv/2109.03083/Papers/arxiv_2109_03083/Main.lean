module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Cao, Felix Christian Clemen, Sean
   English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, Weian Yin, "Chasing the Threshold Bias of
   the 3-AP Game", arXiv:2109.03083, https://arxiv.org/abs/2109.03083. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03083.LowerBound
public import Papers.arxiv_2109_03083.UpperBound
public import Papers.arxiv_2109_03083.Variants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Threshold-Bias Bounds for the 3-AP Positional Game

Unified main theorems and concrete non-vacuity checks combining the Section 2 Maker strategy,
Section 3 two-phase Breaker strategy, and Section 4 cyclic and Schur game variants for Albert Cao,
Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, and Weian Yin,
*Chasing the Threshold Bias of the 3-AP Game* (`arXiv:2109.03083v2`), under standard Lean axioms.

## Main declarations

- **Main threshold-bias theorem (Theorem 1.1) and explicit bounds**:
  `Papers.arxiv_2109_03083.threeAPThresholdBias_bounds`,
  `Papers.arxiv_2109_03083.threeAPThresholdBias_explicit_bounds`,
  `Papers.arxiv_2109_03083.threeAPThresholdBias_abstract_bounds`,
  `Papers.arxiv_2109_03083.multiplicative_gap_bounds`.
- **Section 4 combined variant chains (equations (14) and (15))**:
  `Papers.arxiv_2109_03083.cyclicThreeAPThresholdBias_chain_of_odd`,
  `Papers.arxiv_2109_03083.cyclicThreeAPThresholdBias_chain`,
  `Papers.arxiv_2109_03083.schurThresholdBias_bounds`.
- **Joint finite-board non-vacuity check**:
  `Papers.arxiv_2109_03083.threeAPThresholdBias_board_hundred_bounds`.

## Source correspondence

- `main.tex`, Abstract (lines 66–68), Section 1 (Theorem 1.1,
  lines 96–102), and Section 4 (equations (14) and (15), lines 410–429).
  See `README.md#formalization-notes` for Section 4 parity and asymptotic-factor notes.
-/

public section

namespace Papers.arxiv_2109_03083

open Asymptotics Combinatorics Filter

/-- Main theorem of the paper: the threshold bias `q*(n)` of the `(1, q)`
`3`-AP Maker–Breaker game on `[n]` satisfies
`(1 + o(1)) * √(n / (3 + (3 / 2) * √3)) ≤ q*(n) ≤ √(2n) + O(1)`. -/
theorem threeAPThresholdBias_bounds :
    ∃ (o O : ℕ → ℝ),
      o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      O =O[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ n : ℕ,
        (1 + o n) * Real.sqrt ((n : ℝ) / (3 + (3 / 2 : ℝ) * Real.sqrt 3)) ≤
          (threeAPThresholdBias n : ℝ) ∧
        (threeAPThresholdBias n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + O n := by
  obtain ⟨o, ho, hLow⟩ := threeAPThresholdBias_lower_asymptotic
  obtain ⟨O, hO, hUp⟩ := threeAPThresholdBias_upper_asymptotic
  refine ⟨o, O, ho, hO, fun n ↦ ⟨?_, hUp n⟩⟩
  rw [← lowerBoundConst_def]
  exact hLow n

/-- Explicit non-asymptotic sandwich for every board size `n : ℕ`:
`√(n / (3 + (3 / 2) * √3)) - 2 ≤ q*(n) ≤ √(2n) + 5`. -/
theorem threeAPThresholdBias_explicit_bounds (n : ℕ) :
    Real.sqrt ((n : ℝ) / lowerBoundConst) - 2 ≤ (threeAPThresholdBias n : ℝ) ∧
      (threeAPThresholdBias n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 5 :=
  ⟨threeAPThresholdBias_ge_sqrt_sub_two n, threeAPThresholdBias_le_sqrt_two_mul_add_five n⟩

/-- Abstract form of the main threshold-bias bounds (`5.6 = 28 / 5 > 3 + (3 / 2) * √3`):
`(1 + o(1)) * √(n / 5.6) ≤ q*(n) ≤ √(2n) + O(1)`. -/
theorem threeAPThresholdBias_abstract_bounds :
    ∃ (o O : ℕ → ℝ),
      o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      O =O[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ n : ℕ,
        (1 + o n) * Real.sqrt ((n : ℝ) / (28 / 5 : ℝ)) ≤ (threeAPThresholdBias n : ℝ) ∧
        (threeAPThresholdBias n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + O n := by
  let o : ℕ → ℝ := fun n ↦ -2 / Real.sqrt ((n : ℝ) / (28 / 5 : ℝ))
  obtain ⟨O, hO, hUp⟩ := threeAPThresholdBias_upper_asymptotic
  refine ⟨o, O, ?_, hO, fun n ↦ ⟨?_, hUp n⟩⟩
  · rw [Pi.one_def, isLittleO_one_iff]
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 28 / 5) tendsto_natCast_atTop_atTop))
  · dsimp only [o]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnPos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hConstPos := lowerBoundConst_pos
      have hConstLt := lowerBoundConst_lt_five_point_six
      have hSqrtLe : Real.sqrt ((n : ℝ) / (28 / 5 : ℝ)) ≤ Real.sqrt ((n : ℝ) / lowerBoundConst) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hnPos.le hConstPos hConstLt.le)
      have hNe : Real.sqrt ((n : ℝ) / (28 / 5 : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos hnPos (by norm_num))).ne'
      have hEq : (1 + -2 / Real.sqrt ((n : ℝ) / (28 / 5 : ℝ))) *
          Real.sqrt ((n : ℝ) / (28 / 5 : ℝ)) =
          Real.sqrt ((n : ℝ) / (28 / 5 : ℝ)) - 2 := by field_simp [hNe]; ring
      rw [hEq]
      linarith [threeAPThresholdBias_ge_sqrt_sub_two n]

/-- Multiplicative-gap comparison noted after `\label{ourresult}` (Section 1, line 102): the prior
Kusch–Rué–Spiegel–Szabó asymptotic ratio `√3 / √(1 / 12)` equals `6`, whereas the new asymptotic
ratio `√2 / √(1 / (3 + (3 / 2) * √3)) = √(2 * lowerBoundConst)` lies in `(3.34, 3.35)`. -/
theorem multiplicative_gap_bounds :
    Real.sqrt (3 / (1 / 12 : ℝ)) = 6 ∧
      (334 / 100 : ℝ) < Real.sqrt (2 * lowerBoundConst) ∧
      Real.sqrt (2 * lowerBoundConst) < (335 / 100 : ℝ) := by
  have hSix : Real.sqrt (3 / (1 / 12 : ℝ)) = 6 := by
    rw [show (3 / (1 / 12 : ℝ)) = (6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hSq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hLow : (334 / 100 : ℝ) ^ 2 < 2 * lowerBoundConst := by
    rw [lowerBoundConst_def]
    have h1 : (51556 / 30000 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51556 / 30000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hHigh : 2 * lowerBoundConst < (335 / 100 : ℝ) ^ 2 := by
    rw [lowerBoundConst_def]
    have h2 : Real.sqrt 3 < (52225 / 30000 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 52225 / 30000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨hSix, ?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 334 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) hLow
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 335 / 100)]
    exact Real.sqrt_lt_sqrt (mul_nonneg zero_le_two lowerBoundConst_pos.le) hHigh

/-- Combined cyclic `3`-AP inequality chain `\eqref{3APZnz}` for odd `n`:
`(1 + o(1)) * √(n / (3 + (3 / 2) * √3)) ≤ q*(n) ≤ q_c*(n) ≤ √(3n)`. -/
theorem cyclicThreeAPThresholdBias_chain_of_odd :
    ∃ o : ℕ → ℝ,
      o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ (n : ℕ) [NeZero n], Odd n →
        (1 + o n) * Real.sqrt ((n : ℝ) / (3 + (3 / 2 : ℝ) * Real.sqrt 3)) ≤
          (threeAPThresholdBias n : ℝ) ∧
        threeAPThresholdBias n ≤ cyclicThreeAPThresholdBias n ∧
        (cyclicThreeAPThresholdBias n : ℝ) ≤ Real.sqrt (3 * (n : ℝ)) := by
  obtain ⟨o, ho, hLow⟩ := threeAPThresholdBias_lower_asymptotic
  refine ⟨o, ho, fun n _ hOdd ↦ ⟨?_,
    threeAPThresholdBias_le_cyclicThreeAPThresholdBias n,
    cyclicThreeAPThresholdBias_le_sqrt_three_mul_of_odd hOdd⟩⟩
  rw [← lowerBoundConst_def]
  exact hLow n

/-- Combined cyclic `3`-AP inequality chain valid for all `n ≥ 1` (including even `n` where
pair-degree reaches `4`): `(1 + o(1)) * √(n / (3 + (3 / 2) * √3)) ≤ q*(n) ≤ q_c*(n) ≤ 2 * √n`. -/
theorem cyclicThreeAPThresholdBias_chain :
    ∃ o : ℕ → ℝ,
      o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ (n : ℕ) [NeZero n],
        (1 + o n) * Real.sqrt ((n : ℝ) / (3 + (3 / 2 : ℝ) * Real.sqrt 3)) ≤
          (threeAPThresholdBias n : ℝ) ∧
        threeAPThresholdBias n ≤ cyclicThreeAPThresholdBias n ∧
        (cyclicThreeAPThresholdBias n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  obtain ⟨o, ho, hLow⟩ := threeAPThresholdBias_lower_asymptotic
  refine ⟨o, ho, fun n _ ↦ ⟨?_,
    threeAPThresholdBias_le_cyclicThreeAPThresholdBias n,
    cyclicThreeAPThresholdBias_le_two_mul_sqrt n⟩⟩
  rw [← lowerBoundConst_def]
  exact hLow n

/-- Combined Schur-game threshold-bias bounds `\eqref{Schurgame}`:
`(1 + o(1)) * √(n / 8) ≤ q_s*(n) ≤ √(2n)` for `1 ≤ n`. -/
theorem schurThresholdBias_bounds :
    ∃ o : ℕ → ℝ,
      o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ {n : ℕ}, 1 ≤ n →
        (1 + o n) * Real.sqrt ((n : ℝ) / 8) ≤ (schurThresholdBias n : ℝ) ∧
        (schurThresholdBias n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
  obtain ⟨o, ho, hLow⟩ := schurThresholdBias_lower_asymptotic
  exact ⟨o, ho, fun hn ↦ ⟨hLow _, schurThresholdBias_le_sqrt_two_mul hn⟩⟩

/-- Joint intended-domain non-vacuity check on `board 100`: Maker's greedy-reflection strategy wins
at bias `q = 2` while Breaker's two-phase middle-first strategy wins at bias `q = 19`, witnessing
`3 ≤ threeAPThresholdBias 100 ≤ 19`. -/
theorem threeAPThresholdBias_board_hundred_bounds :
    MakerWinsBiased 1 2 (board 100) (threeAPHypergraph 100).makerFamily ∧
      BreakerWinsBiased 1 19 (board 100) (threeAPHypergraph 100).makerFamily ∧
      3 ≤ threeAPThresholdBias 100 ∧
      threeAPThresholdBias 100 ≤ 19 := by
  have hMaker : MakerWinsBiased 1 2 (board 100) (threeAPHypergraph 100).makerFamily := by
    refine makerWins_threeAP_of_lowerBound (by decide) ?_
    have hLt := lowerBoundConst_lt_five_point_six
    norm_num at hLt ⊢
    linarith
  have hBreaker : BreakerWinsBiased 1 19 (board 100) (threeAPHypergraph 100).makerFamily := by
    refine breakerWins_threeAP_of_ge_sqrt_two_mul_add ?_
    have hSqrt : Real.sqrt (2 * (100 : ℝ)) ≤ 15 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)]
      exact Real.sqrt_le_sqrt (by norm_num)
    norm_num at hSqrt ⊢
    linarith
  have hGe3 : 3 ≤ threeAPThresholdBias 100 := by
    have hGt2 : 2 < threeAPThresholdBias 100 :=
      (lt_threeAPThresholdBias_iff (by decide)).mpr hMaker
    omega
  have hLe19 : threeAPThresholdBias 100 ≤ 19 :=
    (threeAPThresholdBias_le_iff (by decide)).mpr hBreaker
  exact ⟨hMaker, hBreaker, hGe3, hLe19⟩

end Papers.arxiv_2109_03083
