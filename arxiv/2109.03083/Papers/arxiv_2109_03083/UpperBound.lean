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

public import PaperLib.Combinatorics.PositionalGame.BiasedCriteria
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2109_03083.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound on the Threshold Bias of the 3-AP Positional Game

Formalization of the baseline Kusch–Rué–Spiegel–Szabó bounds and the two-phase Breaker strategy
proving $q^*(n) \le \sqrt{2n} + O(1)$ for the $(1, q)$-biased $3$-AP Maker–Breaker game on $[n]$,
following Albert Cao, Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt,
Leeann Xoubi, and Weian Yin, *Chasing the Threshold Bias of the 3-AP Game* (`arXiv:2109.03083`),
under standard Lean axioms.

## Main declarations

- **Pair-degree and baseline bounds**:
  `Papers.arxiv_2109_03083.pairDegree_arithProgs_three_le`,
  `Papers.arxiv_2109_03083.four_mul_card_arithProgs_three_ge`,
  `Papers.arxiv_2109_03083.krss_threeAPThresholdBias_bounds`.
- **Three-interval board partition and reflection**:
  `Papers.arxiv_2109_03083.upperI1`, `Papers.arxiv_2109_03083.upperI2`,
  `Papers.arxiv_2109_03083.upperI3`, `Papers.arxiv_2109_03083.reflectBoard`.
- **Middle-full threat geometry and pair-threat counting**:
  `Papers.arxiv_2109_03083.claim_middle_threats_le_two`,
  `Papers.arxiv_2109_03083.claim_opposite_side_threats_eq_zero`,
  `Papers.arxiv_2109_03083.card_threats_upperI3_le`,
  `Papers.arxiv_2109_03083.card_threats_upperI1_le`.
- **Auxiliary optimization function**:
  `Papers.arxiv_2109_03083.upperBoundAuxFun`,
  `Papers.arxiv_2109_03083.deriv_upperBoundAuxFun`,
  `Papers.arxiv_2109_03083.antitoneOn_upperBoundAuxFun`,
  `Papers.arxiv_2109_03083.upperBoundAuxFun_le_sqrt_two`.
- **Two-phase Breaker strategy and upper bound**:
  `Papers.arxiv_2109_03083.claim_middle_fill_turn_le`,
  `Papers.arxiv_2109_03083.claim_middle_fill_turn_sqrt_bound`,
  `Papers.arxiv_2109_03083.breakerWins_threeAP_of_ge_sqrt_two_mul_add`,
  `Papers.arxiv_2109_03083.threeAPThresholdBias_le_sqrt_two_mul_add_five`,
  `Papers.arxiv_2109_03083.threeAPThresholdBias_le_sqrt_add`,
  `Papers.arxiv_2109_03083.threeAPThresholdBias_upper_asymptotic`.

## Source correspondence

- `main.tex`, Section 1 (lines 88–101) and Section 3
  (`\label{upper}`, lines 165–398, including Figure 1 `\label{figurethreats}`, Claim 3.1,
  Claim 3.2, Claim 3.3 `\label{claimt^*}`, and `\label{equation main inequality upper bound}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_03083

open Combinatorics

/-! ### 1. Pair-Degree Bounds and Baseline Threshold Bounds -/

private lemma pairDegree_arithProgs_three_le_of_lt {n u v : ℕ} (huv : u < v) :
    ((Finset.arithProgs n 3).filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ 3 := by
  let S₃ : Finset (Finset ℕ) :=
    {{u, v, 2 * v - u}, {u, u + (v - u) / 2, v}, {2 * u - v, u, v}}
  have hSub : ((Finset.arithProgs n 3).filter fun T ↦ u ∈ T ∧ v ∈ T) ⊆ S₃ := by
    intro T hT
    obtain ⟨hT3, huT, hvT⟩ := Finset.mem_filter.mp hT
    obtain ⟨a, d, _, hd, _, rfl⟩ := mem_arithProgs_three_iff.mp hT3
    simp only [Finset.mem_insert, Finset.mem_singleton] at huT hvT
    simp only [S₃, Finset.mem_insert, Finset.mem_singleton]
    rcases huT with rfl | rfl | rfl <;> rcases hvT with h1 | h2 | h3 <;> try omega
    · left; have h3' : u + 2 * d = 2 * v - u := by omega
      rw [← h2, h3']
    · right; left; have hd' : (v - u) / 2 = d := by omega
      rw [hd', ← h3]
    · right; right; have ha' : a = 2 * (a + d) - v := by omega
      rw [← ha', ← h3]
  refine (Finset.card_le_card hSub).trans ?_
  dsimp only [S₃]
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans_eq (by simp)) 1)

/-- Any two distinct integers in `[n]` belong to at most three `3`-term arithmetic progressions in
`[n]`. -/
theorem pairDegree_arithProgs_three_le {n u v : ℕ} (huv : u ≠ v) :
    ((Finset.arithProgs n 3).filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ 3 := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact pairDegree_arithProgs_three_le_of_lt hlt
  · have hEq : ((Finset.arithProgs n 3).filter fun T ↦ u ∈ T ∧ v ∈ T) =
        ((Finset.arithProgs n 3).filter fun T ↦ v ∈ T ∧ u ∈ T) := by ext T; simp [and_comm]
    rw [hEq]; exact pairDegree_arithProgs_three_le_of_lt hgt

private lemma card_arithProgs_three_succ_ge (n : ℕ) :
    (Finset.arithProgs n 3).card + n / 2 ≤ (Finset.arithProgs (n + 1) 3).card := by
  let f : ℕ → Finset ℕ := fun d ↦ {n + 1 - 2 * d, n + 1 - d, n + 1}
  let N := (Finset.Icc 1 (n / 2)).image f
  have hSub1 : Finset.arithProgs n 3 ⊆ Finset.arithProgs (n + 1) 3 := fun T hT ↦ by
    obtain ⟨a, d, ha, hd, _, rfl⟩ := mem_arithProgs_three_iff.mp hT
    exact triple_mem_arithProgs_three ha hd (by omega)
  have hSub2 : N ⊆ Finset.arithProgs (n + 1) 3 := fun T hT ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    have hM := triple_mem_arithProgs_three (n := n + 1) (a := n + 1 - 2 * d) (d := d)
      (by omega) hd1 (by omega)
    have h1 : n + 1 - 2 * d + d = n + 1 - d := by omega
    have h2 : n + 1 - 2 * d + 2 * d = n + 1 := by omega
    rwa [h1, h2] at hM
  have hDisj : Disjoint (Finset.arithProgs n 3) N := Finset.disjoint_left.mpr fun T hTn hTN ↦ by
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hTN
    have hm : n + 1 ∈ f d := by simp [f]
    have := Finset.mem_Icc.mp (Finset.subset_Icc_of_mem_arithProgs hTn hm)
    omega
  have hInj : Set.InjOn f (Finset.Icc 1 (n / 2) : Set ℕ) := fun d₁ hd₁ d₂ hd₂ hEq ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hd₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hd₂
    have hm1 : n + 1 - d₁ ∈ f d₂ := by rw [← hEq]; simp [f]
    have hm2 : n + 1 - 2 * d₁ ∈ f d₂ := by rw [← hEq]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2; omega
  have hNcard : N.card = n / 2 := by rw [Finset.card_image_of_injOn hInj, Nat.card_Icc]; omega
  calc (Finset.arithProgs n 3).card + n / 2 = (Finset.arithProgs n 3 ∪ N).card := by
        rw [Finset.card_union_of_disjoint hDisj, hNcard]
    _ ≤ (Finset.arithProgs (n + 1) 3).card := Finset.card_le_card (Finset.union_subset hSub1 hSub2)

/-- Lower bound `n * (n - 2) ≤ 4 * #(arithProgs n 3)` on the number of `3`-term arithmetic
progressions in `[n]`. -/
theorem four_mul_card_arithProgs_three_ge (n : ℕ) :
    n * (n - 2) ≤ 4 * (Finset.arithProgs n 3).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 3 with hn3 | hn3
    · have h0 : n - 2 = 0 := by omega
      simp [h0]
    · rcases eq_or_lt_of_le hn3 with rfl | hn4
      · have hPos : 1 ≤ (Finset.arithProgs 3 3).card := Finset.card_pos.mpr
          ⟨_, triple_mem_arithProgs_three (n := 3) (a := 1) (d := 1) le_rfl le_rfl (by decide)⟩
        omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hm := ih m (by omega)
        have hs1 := card_arithProgs_three_succ_ge m
        have hs2 := card_arithProgs_three_succ_ge (m + 1)
        have hEq : (m + 1) + 1 = m + 2 := by omega
        rw [hEq] at hs2
        have hmul : (m + 2) * m = m * (m - 2) + 4 * m := by
          have hm2 : 2 ≤ m := by omega
          zify [hm2]; ring
        have hsub : m + 2 - 2 = m := by omega
        rw [hsub, hmul]; omega

/-- Baseline Kusch–Rué–Spiegel–Szabó bounds `√(n / 12 - 1 / 6) ≤ q*(n) ≤ √(3n)` on the threshold
bias of the `3`-AP game for `1 ≤ n`. -/
theorem krss_threeAPThresholdBias_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) / 12 - 1 / 6) ≤ (threeAPThresholdBias n : ℝ) ∧
      (threeAPThresholdBias n : ℝ) ≤ Real.sqrt (3 * (n : ℝ)) := by
  constructor
  · let q := threeAPThresholdBias n
    have hq1 : 1 ≤ q := one_le_threeAPThresholdBias n
    by_contra hLt; push Not at hLt
    have hArgPos : 0 < (n : ℝ) / 12 - 1 / 6 := by
      by_contra hLe; push Not at hLe
      linarith [Real.sqrt_eq_zero_of_nonpos hLe, Nat.cast_nonneg (α := ℝ) q]
    have hn2 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (n : ℝ))
    have hSqLt : (q : ℝ) ^ 2 < (n : ℝ) / 12 - 1 / 6 :=
      (sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) q]) hLt).trans_eq (Real.sq_sqrt hArgPos.le)
    have hCardGe : (n : ℝ) * ((n : ℝ) - 2) ≤ 4 * ((Finset.arithProgs n 3).card : ℝ) := by
      have hNat := four_mul_card_arithProgs_three_ge n
      have hCast : ((n * (n - 2) : ℕ) : ℝ) ≤ ((4 * (Finset.arithProgs n 3).card : ℕ) : ℝ) := by
        exact_mod_cast hNat
      rw [Nat.cast_mul, Nat.cast_sub hn2] at hCast; simpa using hCast
    have hStrict : 3 * (n : ℝ) * (q : ℝ) ^ 2 < ((Finset.arithProgs n 3).card : ℝ) := by
      have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have := mul_lt_mul_of_pos_left hSqLt (by positivity : (0 : ℝ) < 12 * (n : ℝ)); linarith
    refine (breakerWinsBiased_iff_not_makerWinsBiased.mp (breakerWins_threeAPThresholdBias n))
      (makerWinsBiased_of_pairDegree (k := 3) (d₂ := 3) hq1 (𝒢 := Finset.arithProgs n 3)
        (fun T hT ↦ by rw [board_def]; exact Finset.subset_Icc_of_mem_arithProgs hT)
        (fun T hT ↦ Finset.card_mem_arithProgs hT)
        (fun D ⟨T, hT, hTD⟩ ↦ mem_makerFamily_threeAPHypergraph_iff.mpr ⟨T, hT, hTD⟩)
        (fun u v huv ↦ pairDegree_arithProgs_three_le huv) ?_)
    rw [card_board]
    exact mul_lt_mul_of_pos_right hStrict (by positivity : (0 : ℝ) < ((q : ℝ) + 1) ^ 3)
  · let q := Nat.floor (Real.sqrt (3 * (n : ℝ)))
    have hq1 : 1 ≤ q := Nat.le_floor (by
      rw [Nat.cast_one, ← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
    have hSqNat : 3 * n < (q + 1) ^ 2 := by
      have hReal : (3 : ℝ) * (n : ℝ) < ((q : ℝ) + 1) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm.trans_lt
          (sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 * (n : ℝ))]) (Nat.lt_floor_add_one _))
      exact_mod_cast hReal
    have hBr : BreakerWinsBiased 1 q (board n) (threeAPHypergraph n).makerFamily :=
      breakerWinsBiased_of_pairDegree_mul_lt_sq_succ (d₂ := 3) hq1 (𝒢 := Finset.arithProgs n 3)
        (fun T hT ↦ by rw [board_def]; exact Finset.subset_Icc_of_mem_arithProgs hT)
        (fun T hT ↦ (Finset.card_mem_arithProgs hT).ge)
        (fun D hD ↦ mem_makerFamily_threeAPHypergraph_iff.mp hD)
        (fun u v huv ↦ pairDegree_arithProgs_three_le huv) (by rwa [card_board])
    exact (Nat.cast_le.mpr ((threeAPThresholdBias_le_iff hq1).mpr hBr)).trans
      (Nat.floor_le (Real.sqrt_nonneg _))

/-! ### 2. Three-Interval Partition and Board Reflection -/

/-- The left third `I₁ = [1, ⌊n / 3⌋] ∩ ℕ` of the board `[n]`. -/
def upperI1 (n : ℕ) : Finset ℕ := Finset.Icc 1 (n / 3)

theorem upperI1_def (n : ℕ) : upperI1 n = Finset.Icc 1 (n / 3) := by rfl

@[simp] theorem mem_upperI1_iff {n x : ℕ} : x ∈ upperI1 n ↔ 1 ≤ x ∧ x ≤ n / 3 := by
  rw [upperI1_def, Finset.mem_Icc]

@[simp] theorem card_upperI1 (n : ℕ) : (upperI1 n).card = n / 3 := by simp [upperI1]

/-- The middle third `I₂ = (⌊n / 3⌋, ⌈2n / 3⌉] ∩ ℕ` of the board `[n]`. -/
def upperI2 (n : ℕ) : Finset ℕ := Finset.Icc (n / 3 + 1) ((2 * n + 2) / 3)

theorem upperI2_def (n : ℕ) : upperI2 n = Finset.Icc (n / 3 + 1) ((2 * n + 2) / 3) := by rfl

@[simp] theorem mem_upperI2_iff {n x : ℕ} :
    x ∈ upperI2 n ↔ n / 3 + 1 ≤ x ∧ x ≤ (2 * n + 2) / 3 := by rw [upperI2_def, Finset.mem_Icc]

/-- Exact cardinality of `upperI2 n`. -/
theorem card_upperI2 (n : ℕ) : (upperI2 n).card = (2 * n + 2) / 3 - n / 3 := by
  rw [upperI2_def, Nat.card_Icc]; omega

/-- Upper bound `(upperI2 n).card ≤ (n + 4) / 3` on the size of the middle interval. -/
theorem card_upperI2_le (n : ℕ) : (upperI2 n).card ≤ (n + 4) / 3 := by rw [card_upperI2]; omega

/-- The right third `I₃ = (⌈2n / 3⌉, n] ∩ ℕ` of the board `[n]`. -/
def upperI3 (n : ℕ) : Finset ℕ := Finset.Icc ((2 * n + 2) / 3 + 1) n

theorem upperI3_def (n : ℕ) : upperI3 n = Finset.Icc ((2 * n + 2) / 3 + 1) n := by rfl

@[simp] theorem mem_upperI3_iff {n x : ℕ} :
    x ∈ upperI3 n ↔ (2 * n + 2) / 3 + 1 ≤ x ∧ x ≤ n := by rw [upperI3_def, Finset.mem_Icc]

@[simp] theorem card_upperI3 (n : ℕ) : (upperI3 n).card = n / 3 := by
  rw [upperI3_def, Nat.card_Icc]; omega

/-- Disjointness of `upperI1 n` and `upperI2 n`. -/
theorem disjoint_upperI1_upperI2 (n : ℕ) : Disjoint (upperI1 n) (upperI2 n) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_upperI1_iff] at h1; rw [mem_upperI2_iff] at h2; omega

/-- Disjointness of `upperI1 n` and `upperI3 n`. -/
theorem disjoint_upperI1_upperI3 (n : ℕ) : Disjoint (upperI1 n) (upperI3 n) :=
  Finset.disjoint_left.mpr fun _ h1 h3 ↦ by
    rw [mem_upperI1_iff] at h1; rw [mem_upperI3_iff] at h3; omega

/-- Disjointness of `upperI2 n` and `upperI3 n`. -/
theorem disjoint_upperI2_upperI3 (n : ℕ) : Disjoint (upperI2 n) (upperI3 n) :=
  Finset.disjoint_left.mpr fun _ h2 h3 ↦ by
    rw [mem_upperI2_iff] at h2; rw [mem_upperI3_iff] at h3; omega

/-- Partition identity `upperI1 n ∪ upperI2 n ∪ upperI3 n = board n`. -/
theorem upperI1_union_upperI2_union_upperI3 (n : ℕ) :
    upperI1 n ∪ upperI2 n ∪ upperI3 n = board n := by
  ext x; simp only [Finset.mem_union, mem_upperI1_iff, mem_upperI2_iff, mem_upperI3_iff,
    mem_board_iff]; omega

private lemma upperI1_subset_board (n : ℕ) : upperI1 n ⊆ board n := by
  rw [← upperI1_union_upperI2_union_upperI3]
  exact Finset.subset_union_left.trans Finset.subset_union_left

private lemma upperI2_subset_board (n : ℕ) : upperI2 n ⊆ board n := by
  rw [← upperI1_union_upperI2_union_upperI3]
  exact Finset.subset_union_right.trans Finset.subset_union_left

private lemma upperI3_subset_board (n : ℕ) : upperI3 n ⊆ board n := by
  rw [← upperI1_union_upperI2_union_upperI3]; exact Finset.subset_union_right

/-- Cardinality of `upperI1 n ∪ upperI2 n`. -/
theorem card_upperI1_union_upperI2 (n : ℕ) :
    (upperI1 n ∪ upperI2 n).card = (2 * n + 2) / 3 := by
  rw [Finset.card_union_of_disjoint (disjoint_upperI1_upperI2 n), card_upperI1, card_upperI2]; omega

/-- Cardinality of `upperI2 n ∪ upperI3 n`. -/
theorem card_upperI2_union_upperI3 (n : ℕ) :
    (upperI2 n ∪ upperI3 n).card = (2 * n + 2) / 3 := by
  rw [Finset.card_union_of_disjoint (disjoint_upperI2_upperI3 n), card_upperI2, card_upperI3]; omega

/-- Order-reversing reflection `x ↦ n + 1 - x` of a finite subset across `[n]`. -/
def reflectBoard (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun x ↦ n + 1 - x

theorem reflectBoard_def (n : ℕ) (S : Finset ℕ) :
    reflectBoard n S = S.image fun x ↦ n + 1 - x := by rfl

@[simp] theorem reflectBoard_empty (n : ℕ) : reflectBoard n ∅ = ∅ := by simp [reflectBoard]

private lemma reflectBoard_union (n : ℕ) (S T : Finset ℕ) :
    reflectBoard n (S ∪ T) = reflectBoard n S ∪ reflectBoard n T := Finset.image_union _ _

private lemma reflectBoard_mono {n : ℕ} {S T : Finset ℕ} (h : S ⊆ T) :
    reflectBoard n S ⊆ reflectBoard n T := Finset.image_subset_image h

/-- Board reflection maps subsets of `board n` into `board n`. -/
theorem reflectBoard_subset_board {n : ℕ} {S : Finset ℕ} (hS : S ⊆ board n) :
    reflectBoard n S ⊆ board n := fun _ hy ↦ by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨_, _⟩ := mem_board_iff.mp (hS hx); exact mem_board_iff.mpr ⟨by omega, by omega⟩

private lemma mem_reflectBoard_iff_of_subset_board {n x : ℕ} {S : Finset ℕ} (hS : S ⊆ board n)
    (hx : x ∈ board n) : x ∈ reflectBoard n S ↔ n + 1 - x ∈ S := by
  obtain ⟨_, _⟩ := mem_board_iff.mp hx
  simp only [reflectBoard_def, Finset.mem_image]
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hMem ↦ ⟨n + 1 - x, hMem, by omega⟩⟩
  obtain ⟨_, _⟩ := mem_board_iff.mp (hS hy)
  have hInv : n + 1 - x = y := by omega
  rwa [hInv]

private lemma ext_board {n : ℕ} {A B : Finset ℕ} (hA : A ⊆ board n) (hB : B ⊆ board n)
    (h : ∀ x ∈ board n, x ∈ A ↔ x ∈ B) : A = B :=
  Finset.ext fun x ↦ if hx : x ∈ board n then h x hx
    else ⟨fun ha ↦ absurd (hA ha) hx, fun hb ↦ absurd (hB hb) hx⟩

/-- On subsets of `board n`, `reflectBoard n` is an involution. -/
theorem reflectBoard_reflectBoard {n : ℕ} {S : Finset ℕ} (hS : S ⊆ board n) :
    reflectBoard n (reflectBoard n S) = S :=
  ext_board (reflectBoard_subset_board (reflectBoard_subset_board hS)) hS fun x hx ↦ by
    obtain ⟨_, _⟩ := mem_board_iff.mp hx
    rw [mem_reflectBoard_iff_of_subset_board (reflectBoard_subset_board hS) hx,
      mem_reflectBoard_iff_of_subset_board hS (mem_board_iff.mpr ⟨by omega, by omega⟩)]
    have hInv : n + 1 - (n + 1 - x) = x := by omega
    rw [hInv]

/-- On subsets of `board n`, `reflectBoard n` preserves cardinality. -/
theorem card_reflectBoard {n : ℕ} {S : Finset ℕ} (hS : S ⊆ board n) :
    (reflectBoard n S).card = S.card :=
  Finset.card_image_of_injOn fun _ hx _ hy hEq ↦ by
    obtain ⟨_, _⟩ := mem_board_iff.mp (hS hx); obtain ⟨_, _⟩ := mem_board_iff.mp (hS hy); omega

private lemma reflectBoard_inter {n : ℕ} {S T : Finset ℕ} (hS : S ⊆ board n) (hT : T ⊆ board n) :
    reflectBoard n (S ∩ T) = reflectBoard n S ∩ reflectBoard n T :=
  ext_board (reflectBoard_subset_board (Finset.inter_subset_left.trans hS))
    (Finset.inter_subset_left.trans (reflectBoard_subset_board hS)) fun x hx ↦ by
    rw [mem_reflectBoard_iff_of_subset_board (Finset.inter_subset_left.trans hS) hx,
      Finset.mem_inter, Finset.mem_inter,
      mem_reflectBoard_iff_of_subset_board hS hx, mem_reflectBoard_iff_of_subset_board hT hx]

private lemma reflectBoard_sdiff {n : ℕ} {S T : Finset ℕ} (hS : S ⊆ board n) (hT : T ⊆ board n) :
    reflectBoard n (S \ T) = reflectBoard n S \ reflectBoard n T :=
  ext_board (reflectBoard_subset_board (Finset.sdiff_subset.trans hS))
    (Finset.sdiff_subset.trans (reflectBoard_subset_board hS)) fun x hx ↦ by
    rw [mem_reflectBoard_iff_of_subset_board (Finset.sdiff_subset.trans hS) hx,
      Finset.mem_sdiff, Finset.mem_sdiff,
      mem_reflectBoard_iff_of_subset_board hS hx, mem_reflectBoard_iff_of_subset_board hT hx]

private lemma disjoint_reflectBoard {n : ℕ} {S T : Finset ℕ} (hS : S ⊆ board n) (hT : T ⊆ board n)
    (h : Disjoint S T) : Disjoint (reflectBoard n S) (reflectBoard n T) := by
  rw [Finset.disjoint_iff_inter_eq_empty] at h ⊢
  rw [← reflectBoard_inter hS hT, h, reflectBoard_empty]

@[simp] theorem reflectBoard_board (n : ℕ) : reflectBoard n (board n) = board n :=
  ext_board (reflectBoard_subset_board Finset.Subset.rfl) Finset.Subset.rfl fun x hx ↦ by
    rw [mem_reflectBoard_iff_of_subset_board Finset.Subset.rfl hx]
    obtain ⟨_, _⟩ := mem_board_iff.mp hx
    exact ⟨fun _ ↦ hx, fun _ ↦ mem_board_iff.mpr ⟨by omega, by omega⟩⟩

@[simp] theorem reflectBoard_upperI1 (n : ℕ) : reflectBoard n (upperI1 n) = upperI3 n :=
  ext_board (reflectBoard_subset_board (upperI1_subset_board n)) (upperI3_subset_board n)
    fun x hx ↦ by
      rw [mem_reflectBoard_iff_of_subset_board (upperI1_subset_board n) hx,
        mem_upperI1_iff, mem_upperI3_iff]
      obtain ⟨_, _⟩ := mem_board_iff.mp hx; omega

@[simp] theorem reflectBoard_upperI2 (n : ℕ) : reflectBoard n (upperI2 n) = upperI2 n :=
  ext_board (reflectBoard_subset_board (upperI2_subset_board n)) (upperI2_subset_board n)
    fun x hx ↦ by
      rw [mem_reflectBoard_iff_of_subset_board (upperI2_subset_board n) hx]
      simp only [mem_upperI2_iff]; obtain ⟨_, _⟩ := mem_board_iff.mp hx; omega

@[simp] theorem reflectBoard_upperI3 (n : ℕ) : reflectBoard n (upperI3 n) = upperI1 n := by
  rw [← reflectBoard_upperI1, reflectBoard_reflectBoard (upperI1_subset_board n)]

/-- Board reflection maps `3`-term arithmetic progressions in `[n]` to `3`-term arithmetic
progressions in `[n]`. -/
theorem reflectBoard_mem_arithProgs_three {n : ℕ} {T : Finset ℕ}
    (hT : T ∈ Finset.arithProgs n 3) : reflectBoard n T ∈ Finset.arithProgs n 3 := by
  obtain ⟨a, d, ha, hd, hhi, rfl⟩ := mem_arithProgs_three_iff.mp hT
  refine mem_arithProgs_three_iff.mpr ⟨n + 1 - (a + 2 * d), d, by omega, hd, by omega, ?_⟩
  ext x; simp only [reflectBoard_def, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨by rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> omega, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨a + 2 * d, Or.inr (Or.inr rfl), rfl⟩
  · exact ⟨a + d, Or.inr (Or.inl rfl), by omega⟩
  · exact ⟨a, Or.inl rfl, by omega⟩

private lemma reflectBoard_threat {n s : ℕ} {D : Finset ℕ}
    (h : ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D) :
    ∃ T ∈ Finset.arithProgs n 3, n + 1 - s ∈ T ∧ T \ {n + 1 - s} ⊆ reflectBoard n D := by
  obtain ⟨T, hT, hsT, hTD⟩ := h
  have hTB : T ⊆ board n := by rw [board_def]; exact Finset.subset_Icc_of_mem_arithProgs hT
  refine ⟨reflectBoard n T, reflectBoard_mem_arithProgs_three hT, Finset.mem_image_of_mem _ hsT, ?_⟩
  have hSing : reflectBoard n {s} = {n + 1 - s} := by simp [reflectBoard]
  rw [← hSing, ← reflectBoard_sdiff hTB (Finset.singleton_subset_iff.mpr (hTB hsT))]
  exact reflectBoard_mono hTD

/-! ### 3. Middle-Full Threat Geometry and Pair-Threat Counting -/

private lemma card_pair_le_two (a b : ℕ) : ({a, b} : Finset ℕ).card ≤ 2 :=
  (Finset.card_insert_le a ({b} : Finset ℕ)).trans_eq (by simp)

private lemma triple_swap_first_two (u v w : ℕ) : ({v, u, w} : Finset ℕ) = {u, v, w} := by
  ext x; simp; tauto

private lemma card_le_two_of_subset_triple_not_all {S : Finset ℕ} {w₁ w₂ w₃ : ℕ}
    (hSub : S ⊆ {w₁, w₂, w₃}) (hNotAll : ¬ (w₁ ∈ S ∧ w₂ ∈ S ∧ w₃ ∈ S)) : S.card ≤ 2 := by
  by_cases h1 : w₁ ∈ S
  · by_cases h2 : w₂ ∈ S
    · have h3 : w₃ ∉ S := fun h3 ↦ hNotAll ⟨h1, h2, h3⟩
      refine (Finset.card_le_card (t := {w₁, w₂}) fun x hx ↦ ?_).trans (card_pair_le_two w₁ w₂)
      have := hSub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      exact this.elim Or.inl fun h ↦ h.elim Or.inr fun h' ↦ absurd (h' ▸ hx) h3
    · refine (Finset.card_le_card (t := {w₁, w₃}) fun x hx ↦ ?_).trans (card_pair_le_two w₁ w₃)
      have := hSub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      exact this.elim Or.inl fun h ↦ h.elim (fun h' ↦ absurd (h' ▸ hx) h2) Or.inr
  · exact (Finset.card_le_card (t := {w₂, w₃}) fun x hx ↦
      (Finset.mem_insert.mp (hSub hx)).resolve_left (fun h ↦ h1 (h ▸ hx))).trans
        (card_pair_le_two w₂ w₃)

private lemma triple_ne_third {n u v w : ℕ}
    (hT : ({u, v, w} : Finset ℕ) ∈ Finset.arithProgs n 3) : w ≠ u ∧ w ≠ v := by
  have hCard : ({u, v, w} : Finset ℕ).card = 3 := Finset.card_mem_arithProgs hT
  have hLe := card_pair_le_two u v
  refine ⟨?_, ?_⟩
  · rintro rfl; have hEq : ({w, v, w} : Finset ℕ) = {w, v} := by ext x; simp; tauto
    rw [hEq] at hCard; omega
  · rintro rfl; have hEq : ({u, w, w} : Finset ℕ) = {u, w} := by ext x; simp
    rw [hEq] at hCard; omega

private lemma triple_arithProg_cases {n u v w : ℕ}
    (hT : ({u, v, w} : Finset ℕ) ∈ Finset.arithProgs n 3) (huv : u < v) :
    1 ≤ u ∧ v ≤ n ∧ 1 ≤ w ∧ w ≤ n ∧
      (w + v = 2 * u ∨ 2 * w = u + v ∨ w + u = 2 * v) := by
  have ⟨hwu, hwv⟩ := triple_ne_third hT
  obtain ⟨a, d, ha, hd, hhi, hEq⟩ := mem_arithProgs_three_iff.mp hT
  have hu : u ∈ ({a, a + d, a + 2 * d} : Finset ℕ) := by rw [← hEq]; simp
  have hv : v ∈ ({a, a + d, a + 2 * d} : Finset ℕ) := by rw [← hEq]; simp
  have hw : w ∈ ({a, a + d, a + 2 * d} : Finset ℕ) := by rw [← hEq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw; omega

private lemma pair_threats_filter_card_le {n u v : ℕ} (A : Finset ℕ) (huv : u ≠ v) :
    (A.filter fun s ↦ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤ 3 := by
  let f : ℕ → Finset ℕ := fun s ↦ {u, v, s}
  have hInj : Set.InjOn f
      ((A.filter fun s ↦ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3) : Set ℕ) := by
    intro s₁ hs₁ s₂ _ hEq
    have ⟨hus₁, hvs₁⟩ := triple_ne_third (Finset.mem_filter.mp hs₁).2
    have hs₁Mem : s₁ ∈ f s₂ := by rw [← hEq]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hs₁Mem
    exact hs₁Mem.elim (fun h ↦ absurd h hus₁) fun h ↦ h.elim (fun h' ↦ absurd h' hvs₁) id
  have hImgSub : ((A.filter fun s ↦
        ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).image f) ⊆
      (Finset.arithProgs n 3).filter fun T ↦ u ∈ T ∧ v ∈ T := fun T hT ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).2, by simp [f], by simp [f]⟩
  rw [← Finset.card_image_of_injOn hInj]
  exact (Finset.card_le_card hImgSub).trans (pairDegree_arithProgs_three_le huv)

private lemma claim_middle_threats_le_two_of_lt {n a b : ℕ} {M_all : Finset ℕ}
    (hMid : upperI2 n ⊆ M_all) (hab : a < b)
    (hCase : (a ∈ upperI1 n ∧ b ∈ upperI2 n) ∨ (a ∈ upperI2 n ∧ b ∈ upperI3 n)) :
    ((board n \ M_all).filter fun w ↦
      ({a, b, w} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤ 2 := by
  refine card_le_two_of_subset_triple_not_all
    (w₁ := 2 * a - b) (w₂ := (a + b) / 2) (w₃ := 2 * b - a) (fun w hw ↦ ?_) ?_
  · have hc := triple_arithProg_cases (Finset.mem_filter.mp hw).2 hab
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · rintro ⟨h1, h2, h3⟩
    have hc1 := triple_arithProg_cases (Finset.mem_filter.mp h1).2 hab
    have hc2 := triple_arithProg_cases (Finset.mem_filter.mp h2).2 hab
    have hc3 := triple_arithProg_cases (Finset.mem_filter.mp h3).2 hab
    have hn1 : 2 * a - b ∉ upperI2 n :=
      fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (hMid h)
    have hn2 : (a + b) / 2 ∉ upperI2 n :=
      fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (hMid h)
    have hn3 : 2 * b - a ∉ upperI2 n :=
      fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).1).2 (hMid h)
    rw [mem_upperI2_iff] at hn1 hn2 hn3
    rcases hCase with ⟨ha1, hb2⟩ | ⟨ha2, hb3⟩
    · obtain ⟨_, _⟩ := mem_upperI1_iff.mp ha1; obtain ⟨_, _⟩ := mem_upperI2_iff.mp hb2; omega
    · obtain ⟨_, _⟩ := mem_upperI2_iff.mp ha2; obtain ⟨_, _⟩ := mem_upperI3_iff.mp hb3; omega

/-- Once `upperI2 n` is fully occupied (`upperI2 n ⊆ M_all`), any point `m ∈ upperI1 n ∪ upperI3 n`
and any point `m' ∈ upperI2 n` form a `3`-AP with at most two unoccupied points in
`board n \ M_all`. -/
theorem claim_middle_threats_le_two {n m m' : ℕ} {M_all : Finset ℕ}
    (hMid : upperI2 n ⊆ M_all) (hm : m ∈ upperI1 n ∪ upperI3 n) (hm' : m' ∈ upperI2 n) :
    ((board n \ M_all).filter fun w ↦
      ({m, m', w} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤ 2 := by
  obtain ⟨_, _⟩ := mem_upperI2_iff.mp hm'
  rcases Finset.mem_union.mp hm with hm1 | hm3
  · obtain ⟨_, _⟩ := mem_upperI1_iff.mp hm1
    exact claim_middle_threats_le_two_of_lt hMid (by omega) (Or.inl ⟨hm1, hm'⟩)
  · obtain ⟨_, _⟩ := mem_upperI3_iff.mp hm3
    simpa only [triple_swap_first_two m' m] using
      claim_middle_threats_le_two_of_lt hMid (by omega) (Or.inr ⟨hm', hm3⟩)

/-- Once `upperI2 n` is fully occupied (`upperI2 n ⊆ M_all`), a point `m ∈ upperI1 n` and a point
`m' ∈ upperI3 n` form zero `3`-AP threats in `board n \ M_all`. -/
theorem claim_opposite_side_threats_eq_zero {n m m' : ℕ} {M_all : Finset ℕ}
    (hMid : upperI2 n ⊆ M_all) (hm : m ∈ upperI1 n) (hm' : m' ∈ upperI3 n) :
    ((board n \ M_all).filter fun w ↦ ({m, m', w} : Finset ℕ) ∈ Finset.arithProgs n 3) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro w hwB hT
  obtain ⟨_, _⟩ := mem_upperI1_iff.mp hm; obtain ⟨_, _⟩ := mem_upperI3_iff.mp hm'
  have hc := triple_arithProg_cases hT (by omega)
  have hwNot2 : w ∉ upperI2 n := fun h ↦ (Finset.mem_sdiff.mp hwB).2 (hMid h)
  rw [mem_upperI2_iff] at hwNot2; omega

private lemma pair_threats_upperI3_bounds {n u v : ℕ} :
    (u ∈ upperI2 n → v ∈ upperI3 n →
      ((upperI3 n).filter fun s ↦ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤ 2) ∧
    (u ∈ upperI2 n → v ∈ upperI2 n → u ≠ v →
      ((upperI3 n).filter fun s ↦ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤ 1) ∧
    (u ∈ upperI1 n → v ∈ upperI2 n →
      ((upperI3 n).filter fun s ↦ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤ 1) ∧
    (u ∈ upperI1 n → v ∈ upperI1 n → u ≠ v →
      ((upperI3 n).filter fun s ↦ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card = 0) ∧
    (u ∈ upperI1 n → v ∈ upperI3 n →
      ((upperI3 n).filter fun s ↦ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card = 0) := by
  refine ⟨fun hu hv ↦ ?_, fun hu hv huv ↦ ?_, fun hu hv ↦ ?_, fun hu hv huv ↦ ?_, fun hu hv ↦ ?_⟩
  · obtain ⟨_, _⟩ := mem_upperI2_iff.mp hu; obtain ⟨_, _⟩ := mem_upperI3_iff.mp hv
    refine (Finset.card_le_card (t := {(u + v) / 2, 2 * v - u}) fun s hs ↦ ?_).trans
      (card_pair_le_two _ _)
    obtain ⟨hs3, hT⟩ := Finset.mem_filter.mp hs; obtain ⟨_, _⟩ := mem_upperI3_iff.mp hs3
    have hc := triple_arithProg_cases hT (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · obtain ⟨_, _⟩ := mem_upperI2_iff.mp hu; obtain ⟨_, _⟩ := mem_upperI2_iff.mp hv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · refine (Finset.card_le_card (t := {2 * v - u}) fun s hs ↦ ?_).trans (by simp)
      obtain ⟨hs3, hT⟩ := Finset.mem_filter.mp hs; obtain ⟨_, _⟩ := mem_upperI3_iff.mp hs3
      have hc := triple_arithProg_cases hT hlt; simp only [Finset.mem_singleton]; omega
    · refine (Finset.card_le_card (t := {2 * u - v}) fun s hs ↦ ?_).trans (by simp)
      obtain ⟨hs3, hT⟩ := Finset.mem_filter.mp hs; obtain ⟨_, _⟩ := mem_upperI3_iff.mp hs3
      rw [← triple_swap_first_two u v] at hT; have hc := triple_arithProg_cases hT hgt
      simp only [Finset.mem_singleton]; omega
  · obtain ⟨_, _⟩ := mem_upperI1_iff.mp hu; obtain ⟨_, _⟩ := mem_upperI2_iff.mp hv
    refine (Finset.card_le_card (t := {2 * v - u}) fun s hs ↦ ?_).trans (by simp)
    obtain ⟨hs3, hT⟩ := Finset.mem_filter.mp hs; obtain ⟨_, _⟩ := mem_upperI3_iff.mp hs3
    have hc := triple_arithProg_cases hT (by omega); simp only [Finset.mem_singleton]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s hs3 hT
    obtain ⟨_, _⟩ := mem_upperI1_iff.mp hu; obtain ⟨_, _⟩ := mem_upperI1_iff.mp hv
    obtain ⟨_, _⟩ := mem_upperI3_iff.mp hs3
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hc := triple_arithProg_cases hT hlt; omega
    · rw [← triple_swap_first_two u v] at hT; have hc := triple_arithProg_cases hT hgt; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s hs3 hT
    obtain ⟨_, _⟩ := mem_upperI1_iff.mp hu; obtain ⟨_, _⟩ := mem_upperI3_iff.mp hv
    obtain ⟨_, _⟩ := mem_upperI3_iff.mp hs3
    have hc := triple_arithProg_cases hT (by omega); omega

private lemma inter_board_parts_union {n : ℕ} {D : Finset ℕ} (hD : D ⊆ board n) :
    (D ∩ upperI1 n) ∪ (D ∩ upperI2 n) ∪ (D ∩ upperI3 n) = D := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter]
  refine ⟨fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h, fun hx ↦ ?_⟩
  have hxB := hD hx; rw [← upperI1_union_upperI2_union_upperI3] at hxB
  rcases Finset.mem_union.mp hxB with hx12 | hx3
  · exact (Finset.mem_union.mp hx12).elim (fun h ↦ Or.inl (Or.inl ⟨hx, h⟩))
      (fun h ↦ Or.inl (Or.inr ⟨hx, h⟩))
  · exact Or.inr ⟨hx, hx3⟩

private lemma sum_over_board_parts {n : ℕ} {D : Finset ℕ} (hD : D ⊆ board n) (f : ℕ → ℕ) :
    ∑ u ∈ D, f u =
      (∑ u ∈ D ∩ upperI1 n, f u) + (∑ u ∈ D ∩ upperI2 n, f u) + (∑ u ∈ D ∩ upperI3 n, f u) := by
  have h12 : Disjoint (D ∩ upperI1 n) (D ∩ upperI2 n) :=
    (disjoint_upperI1_upperI2 n).mono Finset.inter_subset_right Finset.inter_subset_right
  have h123 : Disjoint ((D ∩ upperI1 n) ∪ (D ∩ upperI2 n)) (D ∩ upperI3 n) :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_upperI1_upperI3 n).mono Finset.inter_subset_right Finset.inter_subset_right,
       (disjoint_upperI2_upperI3 n).mono Finset.inter_subset_right Finset.inter_subset_right⟩
  conv_lhs => rw [← inter_board_parts_union hD]
  rw [Finset.sum_union h123, Finset.sum_union h12]

private lemma card_eq_sum_inter_parts {n : ℕ} {D : Finset ℕ} (hD : D ⊆ board n) :
    D.card = (D ∩ upperI1 n).card + (D ∩ upperI2 n).card + (D ∩ upperI3 n).card := by
  simpa using sum_over_board_parts hD (fun _ ↦ 1)

private lemma filter_triple_swap (A : Finset ℕ) (n u x : ℕ) :
    (A.filter fun s ↦ ({u, x, s} : Finset ℕ) ∈ Finset.arithProgs n 3) =
      (A.filter fun s ↦ ({x, u, s} : Finset ℕ) ∈ Finset.arithProgs n 3) := by
  ext s; simp only [Finset.mem_filter, triple_swap_first_two x u]

private lemma pairGenerated_insert_step (A : Finset ℕ) (n x : ℕ) (D : Finset ℕ) :
    (A.filter fun s ↦ ∃ u ∈ insert x D, ∃ v ∈ insert x D, u ≠ v ∧
        ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤
      (A.filter fun s ↦ ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧
        ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card +
      ∑ u ∈ D, (A.filter fun s ↦ ({u, x, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card := by
  refine ((Finset.card_le_card fun s hs ↦ ?_).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _)
  obtain ⟨hsA, u, hu, v, hv, huv, hT⟩ := Finset.mem_filter.mp hs
  rcases Finset.mem_insert.mp hu with rfl | huD
  · rcases Finset.mem_insert.mp hv with rfl | hvD
    · exact absurd rfl huv
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvD,
        Finset.mem_filter.mpr ⟨hsA, ?_⟩⟩)
      rwa [triple_swap_first_two]
  · rcases Finset.mem_insert.mp hv with rfl | hvD
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huD,
        Finset.mem_filter.mpr ⟨hsA, hT⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsA, u, huD, v, hvD, huv, hT⟩)

private lemma sum_part_le_mul (S : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ u ∈ S, f u ≤ c) :
    ∑ u ∈ S, f u ≤ c * S.card :=
  (Finset.sum_le_sum h).trans_eq (by simp [Nat.mul_comm])

private lemma card_pairGenerated_upperI3_le {n : ℕ} :
    ∀ {D : Finset ℕ}, D ⊆ board n →
      ((upperI3 n).filter fun s ↦
        ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤
      3 * (D ∩ upperI3 n).card.choose 2 + 2 * (D ∩ upperI2 n).card * (D ∩ upperI3 n).card +
        (D ∩ upperI2 n).card.choose 2 + (D ∩ upperI1 n).card * (D ∩ upperI2 n).card := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert x D hxNotD ih =>
    intro hInsB
    have hxB : x ∈ board n := hInsB (Finset.mem_insert_self x D)
    have hDB : D ⊆ board n := (Finset.subset_insert x D).trans hInsB
    have hIH := ih hDB
    let g : ℕ → ℕ := fun u ↦
      ((upperI3 n).filter fun s ↦ ({u, x, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card
    have hStep := pairGenerated_insert_step (upperI3 n) n x D
    change _ ≤ _ + ∑ u ∈ D, g u at hStep
    rw [sum_over_board_parts hDB g] at hStep
    rw [← upperI1_union_upperI2_union_upperI3] at hxB
    rcases Finset.mem_union.mp hxB with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · have h1 := sum_part_le_mul (D ∩ upperI1 n) g 0 fun u hu ↦
          (pair_threats_upperI3_bounds.2.2.2.1 (Finset.mem_inter.mp hu).2 hx1
            (fun h ↦ hxNotD (h ▸ (Finset.mem_inter.mp hu).1))).le
        have h2 := sum_part_le_mul (D ∩ upperI2 n) g 1 fun u hu ↦ by
          dsimp only [g]; rw [filter_triple_swap]
          exact pair_threats_upperI3_bounds.2.2.1 hx1 (Finset.mem_inter.mp hu).2
        have h3 := sum_part_le_mul (D ∩ upperI3 n) g 0 fun u hu ↦ by
          dsimp only [g]; rw [filter_triple_swap]
          exact (pair_threats_upperI3_bounds.2.2.2.2 hx1 (Finset.mem_inter.mp hu).2).le
        rw [Finset.insert_inter_of_mem hx1,
          Finset.insert_inter_of_notMem (Finset.disjoint_left.mp (disjoint_upperI1_upperI2 n) hx1),
          Finset.insert_inter_of_notMem (Finset.disjoint_left.mp (disjoint_upperI1_upperI3 n) hx1),
          Finset.card_insert_of_notMem (fun h ↦ hxNotD (Finset.mem_inter.mp h).1)]
        nlinarith [hStep, hIH, h1, h2, h3]
      · have h1 := sum_part_le_mul (D ∩ upperI1 n) g 1 fun u hu ↦
          pair_threats_upperI3_bounds.2.2.1 (Finset.mem_inter.mp hu).2 hx2
        have h2 := sum_part_le_mul (D ∩ upperI2 n) g 1 fun u hu ↦
          pair_threats_upperI3_bounds.2.1 (Finset.mem_inter.mp hu).2 hx2
            (fun h ↦ hxNotD (h ▸ (Finset.mem_inter.mp hu).1))
        have h3 := sum_part_le_mul (D ∩ upperI3 n) g 2 fun u hu ↦ by
          dsimp only [g]; rw [filter_triple_swap]
          exact pair_threats_upperI3_bounds.1 hx2 (Finset.mem_inter.mp hu).2
        have hCh2 : ((D ∩ upperI2 n).card + 1).choose 2 =
            (D ∩ upperI2 n).card + (D ∩ upperI2 n).card.choose 2 := by
          simpa using Nat.choose_succ_succ' (D ∩ upperI2 n).card 1
        rw [Finset.insert_inter_of_notMem
            (Finset.disjoint_right.mp (disjoint_upperI1_upperI2 n) hx2),
          Finset.insert_inter_of_mem hx2,
          Finset.insert_inter_of_notMem (Finset.disjoint_left.mp (disjoint_upperI2_upperI3 n) hx2),
          Finset.card_insert_of_notMem (fun h ↦ hxNotD (Finset.mem_inter.mp h).1), hCh2]
        nlinarith [hStep, hIH, h1, h2, h3]
    · have h1 := sum_part_le_mul (D ∩ upperI1 n) g 0 fun u hu ↦
        (pair_threats_upperI3_bounds.2.2.2.2 (Finset.mem_inter.mp hu).2 hx3).le
      have h2 := sum_part_le_mul (D ∩ upperI2 n) g 2 fun u hu ↦
        pair_threats_upperI3_bounds.1 (Finset.mem_inter.mp hu).2 hx3
      have h3 := sum_part_le_mul (D ∩ upperI3 n) g 3 fun u hu ↦
        pair_threats_filter_card_le (upperI3 n) (fun h ↦ hxNotD (h ▸ (Finset.mem_inter.mp hu).1))
      have hCh3 : ((D ∩ upperI3 n).card + 1).choose 2 =
          (D ∩ upperI3 n).card + (D ∩ upperI3 n).card.choose 2 := by
        simpa using Nat.choose_succ_succ' (D ∩ upperI3 n).card 1
      rw [Finset.insert_inter_of_notMem (Finset.disjoint_right.mp (disjoint_upperI1_upperI3 n) hx3),
        Finset.insert_inter_of_notMem (Finset.disjoint_right.mp (disjoint_upperI2_upperI3 n) hx3),
        Finset.insert_inter_of_mem hx3,
        Finset.card_insert_of_notMem (fun h ↦ hxNotD (Finset.mem_inter.mp h).1), hCh3]
      nlinarith [hStep, hIH, h1, h2, h3]

private lemma threat_exists_pair {n s : ℕ} {D : Finset ℕ}
    (h : ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D) :
    ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3 := by
  obtain ⟨T, hT, hsT, hTD⟩ := h
  have hDiffCard : (T \ {s}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hsT),
      Finset.card_mem_arithProgs hT, Finset.card_singleton]
  obtain ⟨u, v, huv, hPairEq⟩ := Finset.card_eq_two.mp hDiffCard
  have huMem : u ∈ T \ {s} := hPairEq ▸ Finset.mem_insert_self u {v}
  have hvMem : v ∈ T \ {s} := hPairEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hTeq : ({u, v, s} : Finset ℕ) = T := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact (Finset.mem_sdiff.mp huMem).1
      · exact (Finset.mem_sdiff.mp hvMem).1
      · exact hsT
    · intro hzT
      exact if hzs : z = s then Or.inr (Or.inr hzs) else
        have hzDiff : z ∈ T \ {s} := Finset.mem_sdiff.mpr ⟨hzT, Finset.notMem_singleton.mpr hzs⟩
        (Finset.mem_insert.mp (hPairEq ▸ hzDiff)).elim Or.inl
          (fun h ↦ Or.inr (Or.inl (Finset.mem_singleton.mp h)))
  exact ⟨u, hTD huMem, v, hTD hvMem, huv, hTeq ▸ hT⟩

/-- Total number of points in `upperI3 n \ D` completing a `3`-AP with a pair of points in
`D ⊆ board n` is at most `3 * C(m₃, 2) + 2 * m₂ * m₃ + C(m₂, 2) + m₁ * m₂`. -/
theorem card_threats_upperI3_le {n : ℕ} {D : Finset ℕ} (hD : D ⊆ board n) :
    ((upperI3 n \ D).filter fun s ↦ ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D).card ≤
      3 * (D ∩ upperI3 n).card.choose 2 + 2 * (D ∩ upperI2 n).card * (D ∩ upperI3 n).card +
        (D ∩ upperI2 n).card.choose 2 + (D ∩ upperI1 n).card * (D ∩ upperI2 n).card :=
  (Finset.card_le_card fun _ hs ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).1,
      threat_exists_pair (Finset.mem_filter.mp hs).2⟩).trans (card_pairGenerated_upperI3_le hD)

private lemma card_inter_reflect_parts {n : ℕ} {A : Finset ℕ} (hA : A ⊆ board n) :
    (reflectBoard n A ∩ upperI1 n).card = (A ∩ upperI3 n).card ∧
      (reflectBoard n A ∩ upperI2 n).card = (A ∩ upperI2 n).card ∧
      (reflectBoard n A ∩ upperI3 n).card = (A ∩ upperI1 n).card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← reflectBoard_upperI3, ← reflectBoard_inter hA (upperI3_subset_board n),
      card_reflectBoard (Finset.inter_subset_left.trans hA)]
  · conv_lhs => rw [← reflectBoard_upperI2]
    rw [← reflectBoard_inter hA (upperI2_subset_board n),
      card_reflectBoard (Finset.inter_subset_left.trans hA)]
  · rw [← reflectBoard_upperI1, ← reflectBoard_inter hA (upperI1_subset_board n),
      card_reflectBoard (Finset.inter_subset_left.trans hA)]

/-- Symmetric bound on the number of points in `upperI1 n \ D` completing a `3`-AP with a pair of
points in `D ⊆ board n`. -/
theorem card_threats_upperI1_le {n : ℕ} {D : Finset ℕ} (hD : D ⊆ board n) :
    ((upperI1 n \ D).filter fun s ↦ ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D).card ≤
      3 * (D ∩ upperI1 n).card.choose 2 + 2 * (D ∩ upperI2 n).card * (D ∩ upperI1 n).card +
        (D ∩ upperI2 n).card.choose 2 + (D ∩ upperI3 n).card * (D ∩ upperI2 n).card := by
  let D' := reflectBoard n D
  let L := (upperI1 n \ D).filter fun s ↦ ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D
  have hLsub : L ⊆ board n :=
    (Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans (upperI1_subset_board n))
  have hRefSub : reflectBoard n L ⊆
      (upperI3 n \ D').filter fun s ↦ ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D' := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hsSD, hEx⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨?_, reflectBoard_threat hEx⟩
    rw [← reflectBoard_upperI1, ← reflectBoard_sdiff (upperI1_subset_board n) hD]
    exact Finset.mem_image_of_mem _ hsSD
  have hrc := card_inter_reflect_parts hD
  calc L.card = (reflectBoard n L).card := (card_reflectBoard hLsub).symm
    _ ≤ ((upperI3 n \ D').filter fun s ↦
          ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D').card := Finset.card_le_card hRefSub
    _ ≤ 3 * (D' ∩ upperI3 n).card.choose 2 + 2 * (D' ∩ upperI2 n).card * (D' ∩ upperI3 n).card +
          (D' ∩ upperI2 n).card.choose 2 + (D' ∩ upperI1 n).card * (D' ∩ upperI2 n).card :=
        card_threats_upperI3_le (reflectBoard_subset_board hD)
    _ = 3 * (D ∩ upperI1 n).card.choose 2 + 2 * (D ∩ upperI2 n).card * (D ∩ upperI1 n).card +
          (D ∩ upperI2 n).card.choose 2 + (D ∩ upperI3 n).card * (D ∩ upperI2 n).card := by
        rw [hrc.1, hrc.2.1, hrc.2.2]

private lemma card_all_threats_le {n : ℕ} (D : Finset ℕ) :
    ((board n \ D).filter fun s ↦ ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D).card ≤
      3 * D.card.choose 2 := by
  have hPair (A : Finset ℕ) : ((board n).filter fun s ↦
      ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ({u, v, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card ≤
      3 * A.card.choose 2 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hxNot ih =>
      have hStep := pairGenerated_insert_step (board n) n x A
      have hSum := sum_part_le_mul A
        (fun u ↦ ((board n).filter fun s ↦ ({u, x, s} : Finset ℕ) ∈ Finset.arithProgs n 3).card)
        3 fun u hu ↦ pair_threats_filter_card_le (board n) (fun h ↦ hxNot (h ▸ hu))
      have hCh : (A.card + 1).choose 2 = A.card + A.card.choose 2 := by
        simpa using Nat.choose_succ_succ' A.card 1
      rw [Finset.card_insert_of_notMem hxNot, hCh]; omega
  exact (Finset.card_le_card fun _ hs ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).1,
      threat_exists_pair (Finset.mem_filter.mp hs).2⟩).trans (hPair D)

/-! ### 4. Auxiliary Function Analysis -/

/-- Auxiliary function `f(x) = (3 / (√2 - x)) * (2 / 3 - √2 * x + x^2 / 2) + 2 * x` governing the
scaled second-phase threat upper bound. -/
noncomputable def upperBoundAuxFun (x : ℝ) : ℝ :=
  (3 / (Real.sqrt 2 - x)) * (2 / 3 - Real.sqrt 2 * x + x ^ 2 / 2) + 2 * x

/-- Definitional unfolding of `upperBoundAuxFun`. -/
theorem upperBoundAuxFun_def (x : ℝ) :
    upperBoundAuxFun x =
      (3 / (Real.sqrt 2 - x)) * (2 / 3 - Real.sqrt 2 * x + x ^ 2 / 2) + 2 * x := by rfl

/-- Evaluation `upperBoundAuxFun 0 = √2`. -/
@[simp] theorem upperBoundAuxFun_zero : upperBoundAuxFun 0 = Real.sqrt 2 := by
  rw [upperBoundAuxFun_def]
  have hSq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hNe : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp; linarith [hSq]

/-- Rational simplification `upperBoundAuxFun x = √2 - x^2 / (2 * (√2 - x))` for `x ≠ √2`. -/
theorem upperBoundAuxFun_eq {x : ℝ} (hx : x ≠ Real.sqrt 2) :
    upperBoundAuxFun x = Real.sqrt 2 - x ^ 2 / (2 * (Real.sqrt 2 - x)) := by
  rw [upperBoundAuxFun_def]
  have hSubNe : Real.sqrt 2 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [hSubNe]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Pointwise derivative `f'(x) = x * (x - 2 * √2) / (2 * (√2 - x)^2)` for `x ≠ √2`. -/
theorem hasDerivAt_upperBoundAuxFun {x : ℝ} (hx : x ≠ Real.sqrt 2) :
    HasDerivAt upperBoundAuxFun
      (x * (x - 2 * Real.sqrt 2) / (2 * (Real.sqrt 2 - x) ^ 2)) x := by
  have hSubNe : Real.sqrt 2 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hNum : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x)
  have hDen : HasDerivAt (fun y : ℝ ↦ 2 * (Real.sqrt 2 - y)) (-2) x := by
    simpa using ((hasDerivAt_const x (Real.sqrt 2)).fun_sub (hasDerivAt_id' x)).const_mul 2
  have hQuot : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 - y ^ 2 / (2 * (Real.sqrt 2 - y)))
      (x * (x - 2 * Real.sqrt 2) / (2 * (Real.sqrt 2 - x) ^ 2)) x := by
    convert (hasDerivAt_const x (Real.sqrt 2)).fun_sub
      (hNum.fun_div hDen (mul_ne_zero two_ne_zero hSubNe)) using 1
    field_simp [hSubNe]; ring
  refine hQuot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy; exact upperBoundAuxFun_eq hy

/-- Derivative formula `deriv upperBoundAuxFun x = x * (x - 2 * √2) / (2 * (√2 - x)^2)`
for `x ≠ √2`. -/
theorem deriv_upperBoundAuxFun {x : ℝ} (hx : x ≠ Real.sqrt 2) :
    deriv upperBoundAuxFun x = x * (x - 2 * Real.sqrt 2) / (2 * (Real.sqrt 2 - x) ^ 2) :=
  (hasDerivAt_upperBoundAuxFun hx).deriv

/-- `upperBoundAuxFun` is antitone on `[0, 1]` because its derivative is nonpositive there. -/
theorem antitoneOn_upperBoundAuxFun : AntitoneOn upperBoundAuxFun (Set.Icc 0 1) := by
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hDiff : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ upperBoundAuxFun x := fun x hx ↦
    (hasDerivAt_upperBoundAuxFun (by linarith [hx.2])).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun x hx ↦ (hDiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hDiff x (interior_subset hx)).differentiableWithinAt) (fun x hx ↦ ?_)
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
  rw [deriv_upperBoundAuxFun (by linarith [hxIcc.2])]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hxIcc.1 (by linarith [hxIcc.2])) (by positivity)

/-- For every `c ∈ [0, 1]`, `upperBoundAuxFun c ≤ √2`. -/
theorem upperBoundAuxFun_le_sqrt_two {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    upperBoundAuxFun c ≤ Real.sqrt 2 :=
  (antitoneOn_upperBoundAuxFun ⟨le_rfl, zero_le_one⟩ ⟨hc0, hc1⟩ hc0).trans_eq upperBoundAuxFun_zero

/-! ### 5. Two-Phase Breaker Strategy and Main Upper Bound -/

/-- Free-move counting bound for filling the middle third: whenever `√(2n) + 4 ≤ q`, `3 * t ≤ q`,
and `q * t < (upperI2 n).card + 3 * t.choose 2`, the next turn still satisfies
`3 * (t + 1) ≤ q`. -/
theorem claim_middle_fill_turn_le {n q t : ℕ}
    (hq : Real.sqrt (2 * (n : ℝ)) + 4 ≤ (q : ℝ)) (ht : 3 * t ≤ q)
    (hFree : q * t < (upperI2 n).card + 3 * t.choose 2) : 3 * (t + 1) ≤ q := by
  have hq4 : 4 ≤ q := by exact_mod_cast (by linarith [Real.sqrt_nonneg (2 * (n : ℝ))] : (4 : ℝ) ≤ q)
  rcases eq_or_ne t 0 with rfl | ht0
  · omega
  · by_contra hGt
    have hSq : 2 * (n : ℝ) ≤ ((q : ℝ) - 4) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le
        (sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * (n : ℝ))]) (by linarith))
    have hqSq : 2 * n + 8 * q ≤ q ^ 2 + 16 := by exact_mod_cast (by linarith :
      2 * (n : ℝ) + 8 * (q : ℝ) ≤ (q : ℝ) ^ 2 + 16)
    have hI2 : 3 * (upperI2 n).card ≤ n + 4 := by have := card_upperI2_le n; omega
    have hCh : 2 * t.choose 2 = t * (t - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd]
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hFree6 : 6 * (q * t) + 6 ≤ 2 * n + 8 + 9 * (t * (t - 1)) := by omega
    have hr : q - 3 * t ≤ 2 := by omega
    zify [ht1, ht] at hqSq hFree6 hr hq4; nlinarith

/-- Continuous quadratic bound on any round `t ≤ q / 3` prior to filling the middle third:
`t ≤ q / 3 - √(q^2 - 2n - 12) / 3 ≤ q / 3`. -/
theorem claim_middle_fill_turn_sqrt_bound {n q t : ℕ} (ht : 3 * t ≤ q)
    (hQuad : (t : ℝ) * (q : ℝ) - (3 / 2 : ℝ) * (t : ℝ) ^ 2 ≤ (n : ℝ) / 3 + 2) :
    (t : ℝ) ≤ (q : ℝ) / 3 - Real.sqrt ((q : ℝ) ^ 2 - 2 * (n : ℝ) - 12) / 3 ∧
      (q : ℝ) / 3 - Real.sqrt ((q : ℝ) ^ 2 - 2 * (n : ℝ) - 12) / 3 ≤ (q : ℝ) / 3 := by
  have hDiffNonneg : (0 : ℝ) ≤ (q : ℝ) - 3 * (t : ℝ) := by
    have : (3 * t : ℝ) ≤ (q : ℝ) := by exact_mod_cast ht
    linarith
  have hSqrtLe : Real.sqrt ((q : ℝ) ^ 2 - 2 * (n : ℝ) - 12) ≤ (q : ℝ) - 3 * (t : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hDiffNonneg)
  exact ⟨by linarith, by linarith [Real.sqrt_nonneg ((q : ℝ) ^ 2 - 2 * (n : ℝ) - 12)]⟩

private lemma exists_breaker_reply_prioritize {U A P : Finset ℕ} {q : ℕ}
    (hAU : A ⊆ U) (hAq : A.card ≤ q) (hqU : q < U.card) :
    ∃ Q ⊆ U, A ⊆ Q ∧ Q.card = q ∧ (Q \ P ⊆ A ∨ U ∩ P ⊆ Q) := by
  let R_avail := (U \ A) ∩ P
  have hAR : Disjoint A R_avail := Finset.disjoint_left.mpr fun _ hxA hxR ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxR).1).2 hxA
  have hRsub : R_avail ⊆ U := Finset.inter_subset_left.trans Finset.sdiff_subset
  by_cases hRem : q - A.card ≤ R_avail.card
  · obtain ⟨R, hRsub', hRcard⟩ := Finset.exists_subset_card_eq hRem
    refine ⟨A ∪ R, Finset.union_subset hAU (hRsub'.trans hRsub), Finset.subset_union_left,
      by rw [Finset.card_union_of_disjoint (hAR.mono_right hRsub'), hRcard]; omega,
      Or.inl fun _ hx ↦ (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_right
        (fun hxR ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp (hRsub' hxR)).2)⟩
  · have hCardLt : (A ∪ R_avail).card < q := by rw [Finset.card_union_of_disjoint hAR]; omega
    have hDiffGe : q - (A ∪ R_avail).card ≤ (U \ (A ∪ R_avail)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset hAU hRsub)]; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hDiffGe
    have hDisjE : Disjoint (A ∪ R_avail) E := Finset.disjoint_left.mpr fun _ hx hxE ↦
      (Finset.mem_sdiff.mp (hEsub hxE)).2 hx
    refine ⟨A ∪ R_avail ∪ E,
      Finset.union_subset (Finset.union_subset hAU hRsub) (hEsub.trans Finset.sdiff_subset),
      Finset.subset_union_left.trans Finset.subset_union_left,
      by rw [Finset.card_union_of_disjoint hDisjE, hEcard]; omega, Or.inr fun x hx ↦ ?_⟩
    obtain ⟨hxU, hxP⟩ := Finset.mem_inter.mp hx
    exact if hxA : x ∈ A then Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
      else Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxU, hxA⟩, hxP⟩))

private lemma phase2_threat_bound_le_q {n q m₁ m₂ m₃ m₁s m₃s s3 : ℕ}
    (hq : Real.sqrt (2 * (n : ℝ)) + 4 ≤ (q : ℝ))
    (hm₁ : m₁s ≤ m₁) (hm₃ : m₃s ≤ m₃) (hStar : 3 * (m₁s + m₂ + m₃s) ≤ q)
    (hBoard : q * (m₁ + m₂ + m₃) ≤ (2 * n + 2) / 3 + s3)
    (hS3 : s3 ≤ 3 * m₃s.choose 2 + 2 * m₂ * m₃s + m₂.choose 2 + m₁s * m₂ + q +
      q * (m₃ - m₃s) + m₂ * (m₁ - m₁s)) : 3 * m₁ + 2 * m₂ ≤ q := by
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by linarith [Real.sqrt_nonneg (2 * (n : ℝ))]
  have hqPos : (0 : ℝ) < (q : ℝ) := by linarith
  have hChHalf (k : ℕ) : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    have hNat : 2 * k.choose 2 ≤ k * k := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
      exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
    have : (2 : ℝ) * (k.choose 2 : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hNat
    linarith [sq (k : ℝ)]
  have hDiv : (3 : ℝ) * (((2 * n + 2) / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    exact_mod_cast Nat.mul_div_le (2 * n + 2) 3
  have hRealBoard : (q : ℝ) * ((m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ)) ≤
      (2 * (n : ℝ) + 2) / 3 + (s3 : ℝ) := by
    have hCast : (q : ℝ) * ((m₁ : ℝ) + (m₂ : ℝ) + (m₃ : ℝ)) ≤
        (((2 * n + 2) / 3 : ℕ) : ℝ) + (s3 : ℝ) := by exact_mod_cast hBoard
    linarith
  have hRealS3 : (s3 : ℝ) ≤ (3 / 2 : ℝ) * (m₃s : ℝ) ^ 2 + 2 * (m₂ : ℝ) * (m₃s : ℝ) +
      (m₂ : ℝ) ^ 2 / 2 + (m₂ : ℝ) * (m₁ : ℝ) + (q : ℝ) + (q : ℝ) * ((m₃ : ℝ) - (m₃s : ℝ)) := by
    have hCast : (s3 : ℝ) ≤ 3 * (m₃s.choose 2 : ℝ) + 2 * (m₂ : ℝ) * (m₃s : ℝ) +
        (m₂.choose 2 : ℝ) + (m₁s : ℝ) * (m₂ : ℝ) + (q : ℝ) +
        (q : ℝ) * ((m₃ - m₃s : ℕ) : ℝ) + (m₂ : ℝ) * ((m₁ - m₁s : ℕ) : ℝ) := by exact_mod_cast hS3
    rw [Nat.cast_sub hm₃, Nat.cast_sub hm₁] at hCast; linarith [hChHalf m₃s, hChHalf m₂]
  have hStarR : 3 * ((m₁s : ℝ) + (m₂ : ℝ) + (m₃s : ℝ)) ≤ (q : ℝ) := by exact_mod_cast hStar
  have hm₁s0 : (0 : ℝ) ≤ (m₁s : ℝ) := Nat.cast_nonneg _
  have hm₂0 : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg _
  have hm₃s0 : (0 : ℝ) ≤ (m₃s : ℝ) := Nat.cast_nonneg _
  have hDenPos : (0 : ℝ) < (q : ℝ) - (m₂ : ℝ) := by linarith
  have hX3Term : 0 ≤ (m₃s : ℝ) * ((q : ℝ) - (3 / 2 : ℝ) * (m₃s : ℝ) - 2 * (m₂ : ℝ)) :=
    mul_nonneg hm₃s0 (by linarith)
  have hSqSlack : 2 * (n : ℝ) + 3 * (q : ℝ) + 2 ≤ (q : ℝ) ^ 2 := by
    have hSq : 2 * (n : ℝ) ≤ ((q : ℝ) - 4) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le
        (sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * (n : ℝ))]) (by linarith))
    linarith
  have hM1Div : 3 * (m₁ : ℝ) + 2 * (m₂ : ℝ) ≤
      (3 / ((q : ℝ) - (m₂ : ℝ))) * ((q : ℝ) ^ 2 / 3 - (q : ℝ) * (m₂ : ℝ) + (m₂ : ℝ) ^ 2 / 2) +
        2 * (m₂ : ℝ) := by
    have h1 := (le_div_iff₀ hDenPos).mpr (by nlinarith :
      (m₁ : ℝ) * ((q : ℝ) - (m₂ : ℝ)) ≤ (q : ℝ) ^ 2 / 3 - (q : ℝ) * (m₂ : ℝ) + (m₂ : ℝ) ^ 2 / 2)
    have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
    have hEq : 3 * (((q : ℝ) ^ 2 / 3 - (q : ℝ) * (m₂ : ℝ) + (m₂ : ℝ) ^ 2 / 2) /
        ((q : ℝ) - (m₂ : ℝ))) = (3 / ((q : ℝ) - (m₂ : ℝ))) *
          ((q : ℝ) ^ 2 / 3 - (q : ℝ) * (m₂ : ℝ) + (m₂ : ℝ) ^ 2 / 2) := by ring
    linarith
  let c : ℝ := Real.sqrt 2 * (m₂ : ℝ) / (q : ℝ)
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hc1 : c ≤ 1 := by
    have hSq2Lt3 : Real.sqrt 2 ≤ 3 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 3 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    dsimp only [c]; rw [div_le_one hqPos]; nlinarith
  have hScale : upperBoundAuxFun c * ((q : ℝ) / Real.sqrt 2) =
      (3 / ((q : ℝ) - (m₂ : ℝ))) * ((q : ℝ) ^ 2 / 3 - (q : ℝ) * (m₂ : ℝ) + (m₂ : ℝ) ^ 2 / 2) +
        2 * (m₂ : ℝ) := by
    have hSq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hSqrtNe : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hSubNe : Real.sqrt 2 - c ≠ 0 := by
      dsimp only [c]
      have hEq : Real.sqrt 2 - Real.sqrt 2 * (m₂ : ℝ) / (q : ℝ) =
          Real.sqrt 2 * ((q : ℝ) - (m₂ : ℝ)) / (q : ℝ) := by field_simp [hqPos.ne']
      rw [hEq]; exact div_ne_zero (mul_ne_zero hSqrtNe hDenPos.ne') hqPos.ne'
    rw [upperBoundAuxFun_def]; dsimp only [c] at hSubNe ⊢
    field_simp [hSubNe, hDenPos.ne', hSqrtNe, hqPos.ne']; nlinarith [hSq2]
  have hRealRes : 3 * (m₁ : ℝ) + 2 * (m₂ : ℝ) ≤ (q : ℝ) :=
    (hM1Div.trans_eq hScale.symm).trans
      ((mul_le_mul_of_nonneg_right (upperBoundAuxFun_le_sqrt_two hc0 hc1) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))))
  exact_mod_cast hRealRes

private def Phase2Snap (n q : ℕ) (D S D' S' : Finset ℕ) : Prop :=
  D' ⊆ D ∧ S' ⊆ S ∧ upperI2 n ⊆ D' ∪ S' ∧ 3 * D'.card ≤ q ∧
    (S' ∩ upperI3 n).card ≤ 3 * (D' ∩ upperI3 n).card.choose 2 +
      2 * (D' ∩ upperI2 n).card * (D' ∩ upperI3 n).card +
      (D' ∩ upperI2 n).card.choose 2 + (D' ∩ upperI1 n).card * (D' ∩ upperI2 n).card + q ∧
    (S' ∩ upperI1 n).card ≤ 3 * (D' ∩ upperI1 n).card.choose 2 +
      2 * (D' ∩ upperI2 n).card * (D' ∩ upperI1 n).card +
      (D' ∩ upperI2 n).card.choose 2 + (D' ∩ upperI3 n).card * (D' ∩ upperI2 n).card + q ∧
    (¬ upperI1 n ⊆ D ∪ S → (S ∩ upperI3 n).card ≤ (S' ∩ upperI3 n).card +
      q * ((D ∩ upperI3 n).card - (D' ∩ upperI3 n).card) +
      (D' ∩ upperI2 n).card * ((D ∩ upperI1 n).card - (D' ∩ upperI1 n).card)) ∧
    (¬ upperI3 n ⊆ D ∪ S → (S ∩ upperI1 n).card ≤ (S' ∩ upperI1 n).card +
      q * ((D ∩ upperI1 n).card - (D' ∩ upperI1 n).card) +
      (D' ∩ upperI2 n).card * ((D ∩ upperI3 n).card - (D' ∩ upperI3 n).card))

private def TwoPhaseInv (n q : ℕ) (D S : Finset ℕ) : Prop :=
  D ⊆ board n ∧ S ⊆ board n ∧ Disjoint D S ∧
    (∀ T ∈ Finset.arithProgs n 3, Disjoint T S → 2 ≤ (T \ D).card) ∧
    (board n \ (D ∪ S) = ∅ ∨
      (S.card = q * D.card ∧
        ((¬ upperI2 n ⊆ D ∪ S ∧ 3 * D.card ≤ q ∧
            ∀ s ∈ S \ upperI2 n, ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D) ∨
          (upperI2 n ⊆ D ∪ S ∧ ∃ D' S', Phase2Snap n q D S D' S'))))

private lemma phase2Snap_reflect {n q : ℕ} {D S D' S' : Finset ℕ}
    (hD : D ⊆ board n) (hS : S ⊆ board n) (hSnap : Phase2Snap n q D S D' S') :
    Phase2Snap n q (reflectBoard n D) (reflectBoard n S)
      (reflectBoard n D') (reflectBoard n S') := by
  obtain ⟨hD', hS', hMid, hCard, hB3, hB1, hInc3, hInc1⟩ := hSnap
  have hDrc := card_inter_reflect_parts hD; have hSrc := card_inter_reflect_parts hS
  have hD'rc := card_inter_reflect_parts (hD'.trans hD)
  have hS'rc := card_inter_reflect_parts (hS'.trans hS)
  refine ⟨reflectBoard_mono hD', reflectBoard_mono hS',
    by rw [← reflectBoard_upperI2, ← reflectBoard_union]; exact reflectBoard_mono hMid,
    by rwa [card_reflectBoard (hD'.trans hD)],
    by rw [hS'rc.2.2, hD'rc.1, hD'rc.2.1, hD'rc.2.2]; exact hB1,
    by rw [hS'rc.1, hD'rc.1, hD'rc.2.1, hD'rc.2.2]; exact hB3, fun hNot1 ↦ ?_, fun hNot3 ↦ ?_⟩
  · rw [hSrc.2.2, hS'rc.2.2, hDrc.1, hD'rc.1, hDrc.2.2, hD'rc.2.2, hD'rc.2.1]
    exact hInc1 fun h ↦ hNot1 (by
      rw [← reflectBoard_upperI3, ← reflectBoard_union]; exact reflectBoard_mono h)
  · rw [hSrc.1, hS'rc.1, hDrc.1, hD'rc.1, hDrc.2.2, hD'rc.2.2, hD'rc.2.1]
    exact hInc3 fun h ↦ hNot3 (by
      rw [← reflectBoard_upperI1, ← reflectBoard_union]; exact reflectBoard_mono h)

private lemma two_le_card_sdiff_after_blocking {n v : ℕ} {D S Q : Finset ℕ}
    (hSafe : ∀ T ∈ Finset.arithProgs n 3, Disjoint T S → 2 ≤ (T \ D).card)
    (hThQ : ((board n \ (insert v D ∪ S)).filter fun w ↦
        ∃ T ∈ Finset.arithProgs n 3, w ∈ T ∧ T \ {w} ⊆ insert v D) ⊆ Q) :
    ∀ T ∈ Finset.arithProgs n 3, Disjoint T (S ∪ Q) → 2 ≤ (T \ insert v D).card := by
  intro T hT hTSQ
  have hTS : Disjoint T S := hTSQ.mono_right Finset.subset_union_left
  have h2 : 2 ≤ (T \ D).card := hSafe T hT hTS
  have hSubDiff : T \ D ⊆ insert v (T \ insert v D) := fun x hx ↦ by
    obtain ⟨hxT, hxD⟩ := Finset.mem_sdiff.mp hx
    exact if hxv : x = v then Finset.mem_insert.mpr (Or.inl hxv)
      else Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨hxT, fun h ↦ (Finset.mem_insert.mp h).elim hxv hxD⟩))
  have hGe1 : 1 ≤ (T \ insert v D).card := by
    have := (Finset.card_le_card hSubDiff).trans (Finset.card_insert_le _ _); omega
  by_contra hLt2
  obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp (by omega : (T \ insert v D).card = 1)
  obtain ⟨hwT, hwNotD'⟩ := Finset.mem_sdiff.mp (hwEq ▸ Finset.mem_singleton_self w)
  have hwB : w ∈ board n := by rw [board_def]; exact Finset.subset_Icc_of_mem_arithProgs hT hwT
  have hwU' : w ∈ board n \ (insert v D ∪ S) := Finset.mem_sdiff.mpr ⟨hwB, fun h ↦
    (Finset.mem_union.mp h).elim hwNotD' (Finset.disjoint_left.mp hTS hwT)⟩
  have hTsub : T \ {w} ⊆ insert v D := fun z hz ↦ by
    obtain ⟨hzT, hzw⟩ := Finset.mem_sdiff.mp hz; by_contra hzNot
    have hzIn : z ∈ T \ insert v D := Finset.mem_sdiff.mpr ⟨hzT, hzNot⟩
    rw [hwEq, Finset.mem_singleton] at hzIn; exact hzw (Finset.mem_singleton.mpr hzIn)
  exact Finset.disjoint_left.mp (hTSQ.mono_right Finset.subset_union_right) hwT
    (hThQ (Finset.mem_filter.mpr ⟨hwU', T, hT, hwT, hTsub⟩))

private lemma threats_subset_biUnion_pairs {n v : ℕ} {D S : Finset ℕ}
    (hDisj : Disjoint (insert v D) S)
    (hSafe : ∀ T ∈ Finset.arithProgs n 3, Disjoint T S → 2 ≤ (T \ D).card) :
    ((board n \ (insert v D ∪ S)).filter fun w ↦
        ∃ T ∈ Finset.arithProgs n 3, w ∈ T ∧ T \ {w} ⊆ insert v D) ⊆
      D.biUnion fun u ↦ (board n \ (insert v D ∪ S)).filter fun w ↦
        ({u, v, w} : Finset ℕ) ∈ Finset.arithProgs n 3 := by
  intro w hw
  obtain ⟨hwU', T, hT, hwT, hTD'⟩ := Finset.mem_filter.mp hw
  have hTS : Disjoint T S := Finset.disjoint_left.mpr fun x hxT hxS ↦
    if hxw : x = w then (Finset.mem_sdiff.mp hwU').2 (Finset.mem_union_right _ (hxw ▸ hxS))
    else Finset.disjoint_left.mp hDisj
      (hTD' (Finset.mem_sdiff.mpr ⟨hxT, Finset.notMem_singleton.mpr hxw⟩)) hxS
  have h2 : 2 ≤ (T \ D).card := hSafe T hT hTS
  have hvT : v ∈ T := by
    by_contra hvNotT
    have hSubW : T \ D ⊆ {w} := fun x hx ↦ by
      obtain ⟨hxT, hxD⟩ := Finset.mem_sdiff.mp hx; by_contra hxw
      exact (Finset.mem_insert.mp (hTD' (Finset.mem_sdiff.mpr ⟨hxT, hxw⟩))).elim
        (fun h ↦ hvNotT (h ▸ hxT)) hxD
    have := (Finset.card_le_card hSubW).trans_eq (Finset.card_singleton w); omega
  have hvw : v ≠ w := fun h ↦
    (Finset.mem_sdiff.mp hwU').2 (Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl h.symm)))
  have hDiff2 : (T \ {w}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hwT),
      Finset.card_mem_arithProgs hT, Finset.card_singleton]
  have hvDiff : v ∈ T \ {w} := Finset.mem_sdiff.mpr ⟨hvT, Finset.notMem_singleton.mpr hvw⟩
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hvDiff, hDiff2])
  obtain ⟨huv, huDiff⟩ := Finset.mem_erase.mp (huEq ▸ Finset.mem_singleton_self u)
  have hTeq : ({u, v, w} : Finset ℕ) = T := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim (fun h ↦ h ▸ (Finset.mem_sdiff.mp huDiff).1)
      (fun h ↦ h.elim (fun h ↦ h ▸ hvT) (fun h ↦ h ▸ hwT)), fun hzT ↦ ?_⟩
    exact if hzw : z = w then Or.inr (Or.inr hzw) else if hzv : z = v then Or.inr (Or.inl hzv)
      else Or.inl (Finset.mem_singleton.mp (huEq ▸ Finset.mem_erase.mpr
        ⟨hzv, Finset.mem_sdiff.mpr ⟨hzT, Finset.notMem_singleton.mpr hzw⟩⟩))
  exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_insert.mp (hTD' huDiff)).resolve_left huv,
    Finset.mem_filter.mpr ⟨hwU', hTeq ▸ hT⟩⟩

private lemma finish_when_board_small {n q v : ℕ} {D S : Finset ℕ}
    (hDB : D ⊆ board n) (hSB : S ⊆ board n) (hDisj : Disjoint D S)
    (hSafe : ∀ T ∈ Finset.arithProgs n 3, Disjoint T S → 2 ≤ (T \ D).card)
    (hvU : v ∈ board n \ (D ∪ S)) (hUle : (board n \ (insert v D ∪ S)).card ≤ q) :
    ∃ Q ⊆ board n \ (insert v D ∪ S), Q.card = min q (board n \ (insert v D ∪ S)).card ∧
      TwoPhaseInv n q (insert v D) (S ∪ Q) := by
  have hvB : v ∈ board n := (Finset.mem_sdiff.mp hvU).1
  have hvNotS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right _ h)
  refine ⟨board n \ (insert v D ∪ S), Finset.Subset.rfl, (min_eq_right hUle).symm,
    Finset.insert_subset_iff.mpr ⟨hvB, hDB⟩, Finset.union_subset hSB Finset.sdiff_subset,
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_insert_left.mpr ⟨hvNotS, hDisj⟩,
      Finset.disjoint_left.mpr fun _ hxD hxU ↦
        (Finset.mem_sdiff.mp hxU).2 (Finset.mem_union_left _ hxD)⟩,
    two_le_card_sdiff_after_blocking hSafe (Finset.filter_subset _ _), Or.inl ?_⟩
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty,
    iff_false, not_and, not_or]; tauto

private lemma full_of_prio_right {n : ℕ} {D S Q P : Finset ℕ} (hPB : P ⊆ board n)
    (hFull : board n \ (D ∪ S) ∩ P ⊆ Q) : P ⊆ D ∪ (S ∪ Q) := fun x hxP ↦
  if hxIn : x ∈ D ∪ S then Finset.union_subset_union_right Finset.subset_union_left hxIn
  else Finset.mem_union_right _ (Finset.mem_union_right _
    (hFull (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hPB hxP, hxIn⟩, hxP⟩)))

private lemma card_union_inter_le_add_q {S Q I : Finset ℕ} {q : ℕ} (hQ : Q.card = q) :
    ((S ∪ Q) ∩ I).card ≤ (S ∩ I).card + q := by
  rw [Finset.union_inter_distrib_right]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_le_card Finset.inter_subset_left).trans_eq hQ) _)

private lemma step_reply_props {n q v : ℕ} {D S Q : Finset ℕ}
    (hDB : D ⊆ board n) (hSB : S ⊆ board n) (hDisj : Disjoint D S) (hScard : S.card = q * D.card)
    (hvU : v ∈ board n \ (D ∪ S)) (hQsub : Q ⊆ board n \ (insert v D ∪ S)) (hQcard : Q.card = q) :
    insert v D ⊆ board n ∧ S ∪ Q ⊆ board n ∧ Disjoint (insert v D) (S ∪ Q) ∧
      (S ∪ Q).card = q * (insert v D).card := by
  have hvB : v ∈ board n := (Finset.mem_sdiff.mp hvU).1
  have hvNotD : v ∉ D := fun h ↦ (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ h)
  have hvNotS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right _ h)
  have hDisjQ : Disjoint (insert v D) Q := Finset.disjoint_left.mpr fun _ hxD hxQ ↦
    (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hxD)
  have hDisjSQ : Disjoint S Q := Finset.disjoint_left.mpr fun _ hxS hxQ ↦
    (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_right _ hxS)
  refine ⟨Finset.insert_subset_iff.mpr ⟨hvB, hDB⟩,
    Finset.union_subset hSB (hQsub.trans Finset.sdiff_subset),
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_insert_left.mpr ⟨hvNotS, hDisj⟩, hDisjQ⟩, ?_⟩
  rw [Finset.card_union_of_disjoint hDisjSQ, Finset.card_insert_of_notMem hvNotD, hScard, hQcard]
  ring

private lemma phase2_step_left {n q v : ℕ} {D S D' S' : Finset ℕ}
    (hq : Real.sqrt (2 * (n : ℝ)) + 4 ≤ (q : ℝ))
    (hDB : D ⊆ board n) (hSB : S ⊆ board n) (hDisj : Disjoint D S)
    (hSafe : ∀ T ∈ Finset.arithProgs n 3, Disjoint T S → 2 ≤ (T \ D).card)
    (hScard : S.card = q * D.card) (hSnap : Phase2Snap n q D S D' S')
    (hvU : v ∈ board n \ (D ∪ S)) (hv1 : v ∈ upperI1 n) :
    ∃ Q ⊆ board n \ (insert v D ∪ S), Q.card = min q (board n \ (insert v D ∪ S)).card ∧
      TwoPhaseInv n q (insert v D) (S ∪ Q) := by
  by_cases hUle : (board n \ (insert v D ∪ S)).card ≤ q
  · exact finish_when_board_small hDB hSB hDisj hSafe hvU hUle
  have hqLt : q < (board n \ (insert v D ∪ S)).card := Nat.lt_of_not_ge hUle
  have hvNotD : v ∉ D := fun h ↦ (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ h)
  have hvNotS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right _ h)
  have hDisj' : Disjoint (insert v D) S := Finset.disjoint_insert_left.mpr ⟨hvNotS, hDisj⟩
  obtain ⟨hD', hS', hMid', hCard', hB3', hB1', hInc3', hInc1'⟩ := hSnap
  have hMidIns : upperI2 n ⊆ insert v D ∪ S :=
    (hMid'.trans (Finset.union_subset_union hD' hS')).trans
      (Finset.union_subset_union_left (Finset.subset_insert v D))
  have hNot1 : ¬ upperI1 n ⊆ D ∪ S := fun hSub ↦ (Finset.mem_sdiff.mp hvU).2 (hSub hv1)
  have hD'I2eq : D ∩ upperI2 n = D' ∩ upperI2 n :=
    Finset.Subset.antisymm (fun x hx ↦ by
      obtain ⟨hxD, hx2⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp (hMid' hx2)).resolve_right
        (fun hxS' ↦ Finset.disjoint_left.mp hDisj hxD (hS' hxS')), hx2⟩)
      (Finset.inter_subset_inter_right hD')
  let m₁ := (D ∩ upperI1 n).card; let m₂ := (D' ∩ upperI2 n).card; let m₃ := (D ∩ upperI3 n).card
  have hDcardParts : D.card = m₁ + m₂ + m₃ := by
    have := card_eq_sum_inter_parts hDB; rwa [hD'I2eq] at this
  have hD'cardParts : D'.card = (D' ∩ upperI1 n).card + m₂ + (D' ∩ upperI3 n).card :=
    card_eq_sum_inter_parts (hD'.trans hDB)
  have hBoardIneq : q * (m₁ + m₂ + m₃) ≤ (2 * n + 2) / 3 + (S ∩ upperI3 n).card := by
    have hS12 : (S \ upperI3 n).card ≤ (2 * n + 2) / 3 :=
      (Finset.card_le_card fun x hx ↦ by
        obtain ⟨hxS, hxNot3⟩ := Finset.mem_sdiff.mp hx
        have hxB := hSB hxS; rw [← upperI1_union_upperI2_union_upperI3] at hxB
        exact (Finset.mem_union.mp hxB).resolve_right hxNot3).trans_eq
        (card_upperI1_union_upperI2 n)
    have hSsplit := Finset.card_sdiff_add_card_inter S (upperI3 n)
    rw [hScard, hDcardParts] at hSsplit; omega
  have hThLeQ : 3 * m₁ + 2 * m₂ ≤ q :=
    phase2_threat_bound_le_q hq (Finset.card_le_card (Finset.inter_subset_inter_right hD'))
      (Finset.card_le_card (Finset.inter_subset_inter_right hD'))
      (by rwa [← hD'cardParts]) hBoardIneq
      (by have := hInc3' hNot1; dsimp only [m₁, m₂, m₃]; omega)
  let U' := board n \ (insert v D ∪ S)
  let A := U'.filter fun w ↦ ∃ T ∈ Finset.arithProgs n 3, w ∈ T ∧ T \ {w} ⊆ insert v D
  have hPairSub := threats_subset_biUnion_pairs hDisj' hSafe
  have hAcard : A.card ≤ 3 * m₁ + 2 * m₂ := by
    let g : ℕ → ℕ := fun u ↦ (U'.filter fun w ↦ ({u, v, w} : Finset ℕ) ∈ Finset.arithProgs n 3).card
    have hSum : A.card ≤ ∑ u ∈ D, g u := (Finset.card_le_card hPairSub).trans Finset.card_biUnion_le
    rw [sum_over_board_parts hDB g] at hSum
    have h1 := sum_part_le_mul (D ∩ upperI1 n) g 3 fun u hu ↦
      pair_threats_filter_card_le U' (fun h ↦ hvNotD (h ▸ (Finset.mem_inter.mp hu).1))
    have h2 := sum_part_le_mul (D ∩ upperI2 n) g 2 fun u hu ↦ by
      dsimp only [g]; rw [filter_triple_swap]
      exact claim_middle_threats_le_two hMidIns (Finset.mem_union_left _ hv1)
        (Finset.mem_inter.mp hu).2
    have h3 := sum_part_le_mul (D ∩ upperI3 n) g 0 fun u hu ↦ by
      dsimp only [g]; rw [filter_triple_swap,
        claim_opposite_side_threats_eq_zero hMidIns hv1 (Finset.mem_inter.mp hu).2]; simp
    rw [hD'I2eq] at hSum h2; rw [zero_mul] at h3; dsimp only [m₁, m₂]; omega
  have hAI3 : (A ∩ upperI3 n).card ≤ m₂ := by
    have hSub3 : A ∩ upperI3 n ⊆ (D ∩ upperI2 n).biUnion fun u ↦
        (upperI3 n).filter fun w ↦ ({v, u, w} : Finset ℕ) ∈ Finset.arithProgs n 3 := fun w hw ↦ by
      obtain ⟨hwA, hw3⟩ := Finset.mem_inter.mp hw
      obtain ⟨u, huD, hwF⟩ := Finset.mem_biUnion.mp (hPairSub hwA)
      have hT : ({v, u, w} : Finset ℕ) ∈ Finset.arithProgs n 3 := by
        rw [triple_swap_first_two]; exact (Finset.mem_filter.mp hwF).2
      have hMem : w ∈ (upperI3 n).filter fun s ↦
          ({v, u, s} : Finset ℕ) ∈ Finset.arithProgs n 3 := Finset.mem_filter.mpr ⟨hw3, hT⟩
      have huB := hDB huD; rw [← upperI1_union_upperI2_union_upperI3] at huB
      rcases Finset.mem_union.mp huB with hu12 | hu3
      · rcases Finset.mem_union.mp hu12 with hu1 | hu2
        · rw [Finset.card_eq_zero.mp (pair_threats_upperI3_bounds.2.2.2.1 hv1 hu1
            (fun h ↦ hvNotD (h ▸ huD)))] at hMem; exact absurd hMem (Finset.notMem_empty w)
        · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨huD, hu2⟩, hMem⟩
      · rw [Finset.card_eq_zero.mp (pair_threats_upperI3_bounds.2.2.2.2 hv1 hu3)] at hMem
        exact absurd hMem (Finset.notMem_empty w)
    have hSum := ((Finset.card_le_card hSub3).trans Finset.card_biUnion_le).trans
      (sum_part_le_mul (D ∩ upperI2 n)
        (fun u ↦ ((upperI3 n).filter fun w ↦ ({v, u, w} : Finset ℕ) ∈ Finset.arithProgs n 3).card)
        1 fun u hu ↦ pair_threats_upperI3_bounds.2.2.1 hv1 (Finset.mem_inter.mp hu).2)
    rwa [hD'I2eq, one_mul] at hSum
  obtain ⟨Q, hQsub, hAQ, hQcard, hQprio⟩ :=
    exists_breaker_reply_prioritize (P := upperI1 n) (Finset.filter_subset _ _)
      (hAcard.trans hThLeQ) hqLt
  obtain ⟨hInsB, hSQB, hDisjSQ', hSQcard⟩ :=
    step_reply_props hDB hSB hDisj hScard hvU hQsub hQcard
  have hI1ins : (insert v D ∩ upperI1 n).card = (D ∩ upperI1 n).card + 1 := by
    rw [Finset.insert_inter_of_mem hv1,
      Finset.card_insert_of_notMem (fun h ↦ hvNotD (Finset.mem_inter.mp h).1)]
  have hI3ins : (insert v D ∩ upperI3 n).card = (D ∩ upperI3 n).card := by
    rw [Finset.insert_inter_of_notMem (Finset.disjoint_left.mp (disjoint_upperI1_upperI3 n) hv1)]
  have hD'I1le : (D' ∩ upperI1 n).card ≤ (D ∩ upperI1 n).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hD')
  have hSubStep : (D ∩ upperI1 n).card + 1 - (D' ∩ upperI1 n).card =
      ((D ∩ upperI1 n).card - (D' ∩ upperI1 n).card) + 1 := by omega
  refine ⟨Q, hQsub, hQcard.trans (min_eq_left hqLt.le).symm, hInsB, hSQB, hDisjSQ',
    two_le_card_sdiff_after_blocking hSafe hAQ, Or.inr ⟨hSQcard, Or.inr ⟨hMidIns.trans
      (Finset.union_subset_union_right Finset.subset_union_left), D', S',
      hD'.trans (Finset.subset_insert v D), hS'.trans Finset.subset_union_left,
      hMid', hCard', hB3', hB1', fun hNot1' ↦ ?_, fun hNot3' ↦ ?_⟩⟩⟩
  · have hQ3le : (Q ∩ upperI3 n).card ≤ m₂ := hQprio.elim
      (fun hSpill ↦ (Finset.card_le_card (t := A ∩ upperI3 n) fun _ hx ↦
        Finset.mem_inter.mpr ⟨hSpill (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1,
          Finset.disjoint_right.mp (disjoint_upperI1_upperI3 n) (Finset.mem_inter.mp hx).2⟩),
          (Finset.mem_inter.mp hx).2⟩).trans hAI3)
      (fun hFull1 ↦ absurd (full_of_prio_right (upperI1_subset_board n) hFull1) hNot1')
    have hU3 : ((S ∪ Q) ∩ upperI3 n).card ≤ (S ∩ upperI3 n).card + (Q ∩ upperI3 n).card := by
      rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
    have hOld := hInc3' hNot1
    rw [hI1ins, hI3ins, hSubStep, Nat.mul_add, Nat.mul_one]; dsimp only [m₂] at hQ3le; omega
  · have hU1 := card_union_inter_le_add_q (S := S) (I := upperI1 n) hQcard
    have hOld := hInc1' fun hSub ↦ hNot3' (hSub.trans
      (Finset.union_subset_union (Finset.subset_insert v D) Finset.subset_union_left))
    rw [hI1ins, hI3ins, hSubStep, Nat.mul_add, Nat.mul_one]; omega

private lemma twoPhaseInv_reflect {n q : ℕ} {D S : Finset ℕ} (hInv : TwoPhaseInv n q D S) :
    TwoPhaseInv n q (reflectBoard n D) (reflectBoard n S) := by
  obtain ⟨hDB, hSB, hDisj, hSafe, hBody⟩ := hInv
  refine ⟨reflectBoard_subset_board hDB, reflectBoard_subset_board hSB,
    disjoint_reflectBoard hDB hSB hDisj, fun T hT hTS ↦ ?_, ?_⟩
  · have hTB : T ⊆ board n := by rw [board_def]; exact Finset.subset_Icc_of_mem_arithProgs hT
    have hDisjRef : Disjoint (reflectBoard n T) S := by
      have h := disjoint_reflectBoard hTB (reflectBoard_subset_board hSB) hTS
      rwa [reflectBoard_reflectBoard hSB] at h
    have h2 := hSafe (reflectBoard n T) (reflectBoard_mem_arithProgs_three hT) hDisjRef
    have hCardEq : (T \ reflectBoard n D).card = (reflectBoard n T \ D).card :=
      (card_reflectBoard (Finset.sdiff_subset.trans hTB)).symm.trans (by
        rw [reflectBoard_sdiff hTB (reflectBoard_subset_board hDB), reflectBoard_reflectBoard hDB])
    omega
  · rcases hBody with hEmpty | ⟨hScard, hPhase⟩
    · left; rw [← reflectBoard_board n, ← reflectBoard_union,
        ← reflectBoard_sdiff Finset.Subset.rfl (Finset.union_subset hDB hSB),
        hEmpty, reflectBoard_empty]
    · refine Or.inr ⟨by rw [card_reflectBoard hSB, card_reflectBoard hDB, hScard], ?_⟩
      rcases hPhase with ⟨hNotMid, hCard, hAll⟩ | ⟨hMid, D', S', hSnap⟩
      · refine Or.inl ⟨fun h ↦ hNotMid ?_, by rwa [card_reflectBoard hDB], fun s hs ↦ ?_⟩
        · have h' := reflectBoard_mono (n := n) h
          rwa [reflectBoard_upperI2, reflectBoard_union, reflectBoard_reflectBoard hDB,
            reflectBoard_reflectBoard hSB] at h'
        · rw [← reflectBoard_upperI2, ← reflectBoard_sdiff hSB (upperI2_subset_board n)] at hs
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs; exact reflectBoard_threat (hAll y hy)
      · exact Or.inr ⟨by
          rw [← reflectBoard_upperI2, ← reflectBoard_union]; exact reflectBoard_mono hMid,
          reflectBoard n D', reflectBoard n S', phase2Snap_reflect hDB hSB hSnap⟩

private lemma phase1_step {n q v : ℕ} {D S : Finset ℕ}
    (hq : Real.sqrt (2 * (n : ℝ)) + 4 ≤ (q : ℝ))
    (hDB : D ⊆ board n) (hSB : S ⊆ board n) (hDisj : Disjoint D S)
    (hSafe : ∀ T ∈ Finset.arithProgs n 3, Disjoint T S → 2 ≤ (T \ D).card)
    (hScard : S.card = q * D.card) (hNotMid : ¬ upperI2 n ⊆ D ∪ S) (h3D : 3 * D.card ≤ q)
    (hAll : ∀ s ∈ S \ upperI2 n, ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D)
    (hvU : v ∈ board n \ (D ∪ S)) :
    ∃ Q ⊆ board n \ (insert v D ∪ S), Q.card = min q (board n \ (insert v D ∪ S)).card ∧
      TwoPhaseInv n q (insert v D) (S ∪ Q) := by
  by_cases hUle : (board n \ (insert v D ∪ S)).card ≤ q
  · exact finish_when_board_small hDB hSB hDisj hSafe hvU hUle
  have hqLt : q < (board n \ (insert v D ∪ S)).card := Nat.lt_of_not_ge hUle
  have hvNotD : v ∉ D := fun h ↦ (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ h)
  have hvNotS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right _ h)
  have hDisj' : Disjoint (insert v D) S := Finset.disjoint_insert_left.mpr ⟨hvNotS, hDisj⟩
  have hSnotI2 : (S \ upperI2 n).card ≤ 3 * D.card.choose 2 :=
    (Finset.card_le_card (t := (board n \ D).filter fun s ↦
      ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D) fun s hs ↦
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSB (Finset.mem_sdiff.mp hs).1,
        Finset.disjoint_right.mp hDisj (Finset.mem_sdiff.mp hs).1⟩, hAll s hs⟩).trans
      (card_all_threats_le D)
  have hSI2lt : (S ∩ upperI2 n).card < (upperI2 n).card := by
    obtain ⟨w, hw2, hwNotDS⟩ := Finset.not_subset.mp hNotMid
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
      fun hEq ↦ hwNotDS (Finset.mem_union_right _ (Finset.mem_inter.mp (hEq.symm ▸ hw2)).1)⟩)
  have h3Next : 3 * (D.card + 1) ≤ q := claim_middle_fill_turn_le hq h3D
    (by have := Finset.card_sdiff_add_card_inter S (upperI2 n); omega)
  let U' := board n \ (insert v D ∪ S)
  let A := U'.filter fun w ↦ ∃ T ∈ Finset.arithProgs n 3, w ∈ T ∧ T \ {w} ⊆ insert v D
  have hAcard : A.card ≤ 3 * D.card :=
    ((Finset.card_le_card (threats_subset_biUnion_pairs hDisj' hSafe)).trans
      Finset.card_biUnion_le).trans (sum_part_le_mul D
        (fun u ↦ (U'.filter fun w ↦ ({u, v, w} : Finset ℕ) ∈ Finset.arithProgs n 3).card)
        3 fun u hu ↦ pair_threats_filter_card_le U' (fun h ↦ hvNotD (h ▸ hu)))
  obtain ⟨Q, hQsub, hAQ, hQcard, hQprio⟩ :=
    exists_breaker_reply_prioritize (P := upperI2 n) (Finset.filter_subset _ _)
      (hAcard.trans h3D) hqLt
  obtain ⟨hInsB, hSQB, hDisjSQ', hSQcard⟩ :=
    step_reply_props hDB hSB hDisj hScard hvU hQsub hQcard
  refine ⟨Q, hQsub, hQcard.trans (min_eq_left hqLt.le).symm, hInsB, hSQB, hDisjSQ',
    two_le_card_sdiff_after_blocking hSafe hAQ, Or.inr ⟨hSQcard, ?_⟩⟩
  by_cases hMidNext : upperI2 n ⊆ insert v D ∪ (S ∪ Q)
  · right
    have hSold {I : Finset ℕ} (hDisj2 : Disjoint (upperI2 n) I) :
        (S ∩ I).card ≤ ((I \ D).filter fun s ↦
          ∃ T ∈ Finset.arithProgs n 3, s ∈ T ∧ T \ {s} ⊆ D).card :=
      Finset.card_le_card fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hs).2,
          Finset.disjoint_right.mp hDisj (Finset.mem_inter.mp hs).1⟩,
          hAll s (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hs).1,
            Finset.disjoint_right.mp hDisj2 (Finset.mem_inter.mp hs).2⟩)⟩
    have hS3old := (hSold (disjoint_upperI2_upperI3 n)).trans (card_threats_upperI3_le hDB)
    have hS1old := (hSold (disjoint_upperI1_upperI2 n).symm).trans (card_threats_upperI1_le hDB)
    have hM (I : Finset ℕ) : (D ∩ I).card ≤ (insert v D ∩ I).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert v D))
    refine ⟨hMidNext, insert v D, S ∪ Q, Finset.Subset.rfl, Finset.Subset.rfl, hMidNext,
      by rwa [Finset.card_insert_of_notMem hvNotD], ?_, ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · have := Nat.choose_le_choose 2 (hM (upperI3 n))
      have := Nat.choose_le_choose 2 (hM (upperI2 n))
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hM (upperI2 n))) (hM (upperI3 n))
      have := Nat.mul_le_mul (hM (upperI1 n)) (hM (upperI2 n))
      have := card_union_inter_le_add_q (S := S) (I := upperI3 n) hQcard; omega
    · have := Nat.choose_le_choose 2 (hM (upperI1 n))
      have := Nat.choose_le_choose 2 (hM (upperI2 n))
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hM (upperI2 n))) (hM (upperI1 n))
      have := Nat.mul_le_mul (hM (upperI3 n)) (hM (upperI2 n))
      have := card_union_inter_le_add_q (S := S) (I := upperI1 n) hQcard; omega
  · left
    refine ⟨hMidNext, by rwa [Finset.card_insert_of_notMem hvNotD], fun s hs ↦ ?_⟩
    obtain ⟨hsSQ, hsNot2⟩ := Finset.mem_sdiff.mp hs
    rcases Finset.mem_union.mp hsSQ with hsS | hsQ
    · obtain ⟨T, hT, hsT, hTD⟩ := hAll s (Finset.mem_sdiff.mpr ⟨hsS, hsNot2⟩)
      exact ⟨T, hT, hsT, hTD.trans (Finset.subset_insert v D)⟩
    · exact hQprio.elim
        (fun hSpill ↦ (Finset.mem_filter.mp (hSpill (Finset.mem_sdiff.mpr ⟨hsQ, hsNot2⟩))).2)
        (fun hFull2 ↦ absurd (full_of_prio_right (upperI2_subset_board n) hFull2) hMidNext)

/-- Two-phase Breaker winning theorem: whenever `√(2n) + 4 ≤ q`, Breaker has a winning strategy in
the `(1, q)`-biased `3`-AP Maker–Breaker game on `[n]`. -/
theorem breakerWins_threeAP_of_ge_sqrt_two_mul_add {n q : ℕ}
    (hq : Real.sqrt (2 * (n : ℝ)) + 4 ≤ (q : ℝ)) :
    BreakerWinsBiased 1 q (board n) (threeAPHypergraph n).makerFamily := by
  intro k hk
  have hInv₀ : TwoPhaseInv n q ∅ ∅ := by
    refine ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      fun T hT _ ↦ by rw [Finset.sdiff_empty, Finset.card_mem_arithProgs hT]; omega, ?_⟩
    exact if hEmp : board n \ (∅ ∪ ∅) = ∅ then Or.inl hEmp
      else Or.inr ⟨by simp, if hMid0 : upperI2 n ⊆ ∅ ∪ ∅ then
        Or.inr ⟨hMid0, ∅, ∅, Finset.Subset.rfl, Finset.Subset.rfl, hMid0, by simp,
          by simp, by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
        else Or.inl ⟨hMid0, by simp, by simp⟩⟩
  refine not_biasedMakerWins_of_invariant (TwoPhaseInv n q) hInv₀ (fun D S hInv hD ↦ ?_)
    (fun D S P hInv hPsub hPcard hne ↦ ?_) k hk
  · obtain ⟨T, hT, hTD⟩ := mem_makerFamily_threeAPHypergraph_iff.mp hD
    have h2 := hInv.2.2.2.1 T hT (hInv.2.2.1.mono_left hTD)
    have h0 := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hTD); omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp
      (hPcard.trans (min_eq_left (Finset.card_pos.mpr hne)))
    have hvU : v ∈ board n \ (D ∪ S) := hPsub (Finset.mem_singleton_self v)
    have hIns : D ∪ ({v} : Finset ℕ) = insert v D := by ext x; simp
    have hNotWin : D ∪ {v} ∉ (threeAPHypergraph n).makerFamily := by
      rw [hIns, mem_makerFamily_threeAPHypergraph_iff]; rintro ⟨T, hT, hTD⟩
      have hvNotS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right _ h)
      have h2 := hInv.2.2.2.1 T hT
        ((Finset.disjoint_insert_left.mpr ⟨hvNotS, hInv.2.2.1⟩).mono_left hTD)
      have hLe1 : (T \ D).card ≤ 1 := (Finset.card_le_card (t := {v}) fun x hx ↦
        (Finset.mem_insert.mp (hTD (Finset.mem_sdiff.mp hx).1)).elim Finset.mem_singleton.mpr
          (fun h ↦ absurd h (Finset.mem_sdiff.mp hx).2)).trans_eq (Finset.card_singleton v)
      omega
    refine ⟨hNotWin, fun _ ↦ ?_⟩
    rw [hIns]; obtain ⟨hDB, hSB, hDisj, hSafe, hBody⟩ := hInv
    rcases hBody with hEmpty | ⟨hScard, hPhase⟩
    · exact absurd hEmpty hne.ne_empty
    · rcases hPhase with ⟨hNotMid, h3D, hAll⟩ | ⟨hMid, D', S', hSnap⟩
      · exact phase1_step hq hDB hSB hDisj hSafe hScard hNotMid h3D hAll hvU
      · have hvB : v ∈ board n := (Finset.mem_sdiff.mp hvU).1
        have hvNot2 : v ∉ upperI2 n := fun hv2 ↦ (Finset.mem_sdiff.mp hvU).2 (hMid hv2)
        have hvB' := hvB; rw [← upperI1_union_upperI2_union_upperI3] at hvB'
        rcases Finset.mem_union.mp hvB' with hv12 | hv3
        · exact phase2_step_left hq hDB hSB hDisj hSafe hScard hSnap hvU
            ((Finset.mem_union.mp hv12).resolve_right hvNot2)
        · have hvRef1 : n + 1 - v ∈ upperI1 n := by
            rw [← reflectBoard_upperI3]; exact Finset.mem_image_of_mem _ hv3
          have hvRefU : n + 1 - v ∈ board n \ (reflectBoard n D ∪ reflectBoard n S) := by
            rw [← reflectBoard_board n, ← reflectBoard_union,
              ← reflectBoard_sdiff Finset.Subset.rfl (Finset.union_subset hDB hSB)]
            exact Finset.mem_image_of_mem _ hvU
          have hInvRef := twoPhaseInv_reflect ⟨hDB, hSB, hDisj, hSafe,
            Or.inr ⟨hScard, Or.inr ⟨hMid, D', S', hSnap⟩⟩⟩
          obtain ⟨Q', hQ'sub, hQ'card, hInvQ'⟩ := phase2_step_left hq
            (reflectBoard_subset_board hDB) (reflectBoard_subset_board hSB)
            (disjoint_reflectBoard hDB hSB hDisj) hInvRef.2.2.2.1
            (by rw [card_reflectBoard hSB, card_reflectBoard hDB, hScard])
            (phase2Snap_reflect hDB hSB hSnap) hvRefU hvRef1
          have hRefIns : reflectBoard n (insert v D) = insert (n + 1 - v) (reflectBoard n D) := by
            simp [reflectBoard]
          have hRefU' : reflectBoard n (board n \ (insert v D ∪ S)) =
              board n \ (insert (n + 1 - v) (reflectBoard n D) ∪ reflectBoard n S) := by
            rw [reflectBoard_sdiff Finset.Subset.rfl
              (Finset.union_subset (Finset.insert_subset_iff.mpr ⟨hvB, hDB⟩) hSB),
              reflectBoard_board, reflectBoard_union, hRefIns]
          have hInvBack := twoPhaseInv_reflect hInvQ'
          rw [← hRefIns, reflectBoard_reflectBoard (Finset.insert_subset_iff.mpr ⟨hvB, hDB⟩),
            reflectBoard_union, reflectBoard_reflectBoard hSB] at hInvBack
          exact ⟨reflectBoard n Q', by
            rw [← reflectBoard_reflectBoard (Finset.sdiff_subset :
              board n \ (insert v D ∪ S) ⊆ board n), hRefU']
            exact reflectBoard_mono hQ'sub, by
            rw [card_reflectBoard (hQ'sub.trans Finset.sdiff_subset), hQ'card, ← hRefU',
              card_reflectBoard (Finset.sdiff_subset : board n \ (insert v D ∪ S) ⊆ board n)],
            hInvBack⟩

/-- Explicit additive upper bound `q*(n) ≤ √(2n) + 5` for every `n : ℕ`. -/
theorem threeAPThresholdBias_le_sqrt_two_mul_add_five (n : ℕ) :
    (threeAPThresholdBias n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 5 := by
  let q := Nat.ceil (Real.sqrt (2 * (n : ℝ)) + 4)
  have hqGe : Real.sqrt (2 * (n : ℝ)) + 4 ≤ (q : ℝ) := Nat.le_ceil _
  have hq1 : 1 ≤ q := by exact_mod_cast (by linarith [Real.sqrt_nonneg (2 * (n : ℝ))] : (1 : ℝ) ≤ q)
  have hLeQ : (threeAPThresholdBias n : ℝ) ≤ (q : ℝ) :=
    Nat.cast_le.mpr ((threeAPThresholdBias_le_iff hq1).mpr
      (breakerWins_threeAP_of_ge_sqrt_two_mul_add hqGe))
  linarith [Nat.ceil_lt_add_one (by linarith [Real.sqrt_nonneg (2 * (n : ℝ))] :
    0 ≤ Real.sqrt (2 * (n : ℝ)) + 4)]

/-- Uniform constant upper bound `∃ C ≥ 0, ∀ n, q*(n) ≤ √(2n) + C`. -/
theorem threeAPThresholdBias_le_sqrt_add :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (threeAPThresholdBias n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + C :=
  ⟨5, by norm_num, threeAPThresholdBias_le_sqrt_two_mul_add_five⟩

/-- Asymptotic upper bound `q*(n) ≤ √(2n) + O(1)` of Theorem 1.1. -/
theorem threeAPThresholdBias_upper_asymptotic :
    ∃ O : ℕ → ℝ, O =O[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ n : ℕ, (threeAPThresholdBias n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + O n :=
  ⟨fun _ ↦ 5, Asymptotics.isBigO_const_const (5 : ℝ) one_ne_zero Filter.atTop,
    threeAPThresholdBias_le_sqrt_two_mul_add_five⟩

end Papers.arxiv_2109_03083
