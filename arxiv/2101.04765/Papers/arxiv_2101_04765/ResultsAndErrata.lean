module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, Erick Moreno-Centeno,
   "Joint aggregation of cardinal and ordinal evaluations with an application to a student paper
   competition", arXiv:2101.04765 (v1), https://arxiv.org/abs/2101.04765. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04765.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 6 Results, Data Consistency, and PROMETHEE Discrepancy Analysis

This module formalizes the empirical results, arithmetic checks, Case-1 erratum disproofs, and
repaired PROMETHEE partial-order properties from Section 6 of Hochbaum and Moreno-Centeno,
*Joint aggregation of cardinal and ordinal evaluations with an application to a student paper
competition* (`arXiv:2101.04765v1`), proved under standard Lean axioms.

## Indexing convention

The 58 competition papers (`1..58`) are represented via 0-based `i : Fin 58`, so index `i`
corresponds to Paper `i.1 + 1` (for example, Paper 14 is index `13`, Paper 20 is index `19`,
Paper 54 is index `53`, and Paper 57 is index `56`).

## Main declarations

- **Table 4 data & consistency**: `spcConsensusRating`, `spcConsensusRank`, `spcCATRating`,
  `spcCATRank`, `scoreRank_spcCATRating_eq`, `spcConsensusRank_self_consistent`,
  `spcCAT_reverses_14_54`.
- **Tables 5–7 arithmetic**: `paper14FCScores`, `paper14JudgeAvgFC`, `paper14AdjustedFC`,
  `paper14Table7AdjustedFC`, `paper54FCScores`, `paper54JudgeAvgFC`, `paper54AdjustedFC`,
  `paper54Table7AdjustedFC`, `paper14_avgFC_eq`, `paper54_avgFC_eq`,
  `paper14_adjustedFC_approx`, `paper54_adjustedFC_approx`,
  `paper14_meanAdjustedFC_approx`, `paper54_meanAdjustedFC_approx`.
- **Literal-inequality disproofs (`prometheeLiteralPref`)**: `prometheeLiteralPref_paper14_paper54`,
  `prometheeLiteralPref_paper57_paper20_incomp`.
- **Repaired PROMETHEE `(P, T, I)` verification**: `spc_paper14_incomp_paper54`,
  `spc_paper57_incomp_paper14`, `spc_paper20_lowest`, `spcLowerBlock`, `spcMidBlock`,
  `spc_block_c_above_20`, `spc_block_c_below_mid`, `spc_block_c_below_rest`,
  `spc_midBlock_mutually_tied`, `spc_conflicts_iff`.

## Source correspondence

Corresponds to `2013-07-02.SPC.tex` (`arXiv:2101.04765v1`):
- Section 6, Table 4 (``, L1119–1163): `spcConsensusRating`,
  `spcConsensusRank`, `spcCATRating`, `spcCATRank`, `scoreRank_spcCATRating_eq`,
  `spcConsensusRank_self_consistent`, `spcCAT_reverses_14_54`.
- Section 6, Tables 5–7 (``, ``,
  ``, L1170–1263): `paper14_avgFC_eq`, `paper54_avgFC_eq`,
  `paper14_adjustedFC_approx`, `paper54_adjustedFC_approx`, `paper14_meanAdjustedFC_approx`,
  `paper54_meanAdjustedFC_approx`.
- Section 6 (L1266–1303, ``, `\eqref{eqn:partial}`): literal disproofs and
  repaired `(P, T, I)` partial-order results.

## Formalization Notes

1. In `\eqref{eqn:partial}` (L1087–1095), the printed inequalities for `a P b` compare `xo(a)` and
   `xo(b)` in the same direction as `xc(a)` and `xc(b)` (`prometheeLiteralPref`). On Table 4,
   this yields `14 P 54` (contradicting Section 6(a) `14 I 54` and the `54 → 14` arc in
   `fig:conflicts`) and makes Papers 57 and 20 incomparable (contradicting Section 6(b) that Paper
   20 is strictly lowest). Under the repaired `1 = best` convention (`prometheePref`), all
   claims in Section 6(a)–(c) and `fig:conflicts` hold.
2. In Section 6 item 3 (L1184), "judge 30, who evaluated paper 14" is a minor prose slip for
   Paper 54, as shown in Tables 5–7 and L1187–1188.
-/

public section

namespace Papers.arxiv_2101_04765

/-! ### Section 1: Table 4 Data and Consistency Checks (`Fin 58`) -/

section Table4Data

/-- Doubled consensus cardinal ratings `2 * x^(c)` for the 58 papers in Table 4 (`Fin 58`,
0-indexed so index `i` represents Paper `i.1 + 1`). -/
def spcConsensusRatingDoubled (i : Fin 58) : ℕ :=
  (#[6, 11, 10, 11, 9, 13, 13, 12, 11, 12,
     12, 10, 13, 15, 10, 8, 13, 7, 11, 5,
     9, 8, 9, 11, 10, 13, 15, 9, 12, 10,
     12, 11, 11, 13, 10, 11, 10, 6, 14, 10,
     13, 12, 12, 9, 11, 12, 12, 13, 15, 9,
     11, 9, 11, 14, 9, 13, 14, 12][i.1]'(by simp))

/-- Unapplied definitional equality for `spcConsensusRatingDoubled`. -/
lemma spcConsensusRatingDoubled_def :
    spcConsensusRatingDoubled = fun i : Fin 58 ↦
      (#[6, 11, 10, 11, 9, 13, 13, 12, 11, 12,
         12, 10, 13, 15, 10, 8, 13, 7, 11, 5,
         9, 8, 9, 11, 10, 13, 15, 9, 12, 10,
         12, 11, 11, 13, 10, 11, 10, 6, 14, 10,
         13, 12, 12, 9, 11, 12, 12, 13, 15, 9,
         11, 9, 11, 14, 9, 13, 14, 12][i.1]'(by simp)) := by
  funext i
  rw [spcConsensusRatingDoubled]

/-- Evaluation formula for `spcConsensusRatingDoubled`. -/
@[simp]
lemma spcConsensusRatingDoubled_apply (i : Fin 58) :
    spcConsensusRatingDoubled i =
      ([6, 11, 10, 11, 9, 13, 13, 12, 11, 12,
        12, 10, 13, 15, 10, 8, 13, 7, 11, 5,
        9, 8, 9, 11, 10, 13, 15, 9, 12, 10,
        12, 11, 11, 13, 10, 11, 10, 6, 14, 10,
        13, 12, 12, 9, 11, 12, 12, 13, 15, 9,
        11, 9, 11, 14, 9, 13, 14, 12][i.1]'(by simp)) := by
  rw [spcConsensusRatingDoubled]
  simp

/-- Consensus cardinal rating `x^(c)` for each of the 58 papers in Table 4 (`Fin 58`). -/
def spcConsensusRating (i : Fin 58) : ℚ :=
  (spcConsensusRatingDoubled i : ℚ) / 2

/-- Unapplied definitional equality for `spcConsensusRating`. -/
lemma spcConsensusRating_def :
    spcConsensusRating = fun i : Fin 58 ↦ (spcConsensusRatingDoubled i : ℚ) / 2 := by
  funext i
  rw [spcConsensusRating]

/-- Evaluation formula for `spcConsensusRating`. -/
@[simp]
lemma spcConsensusRating_apply (i : Fin 58) :
    spcConsensusRating i = (spcConsensusRatingDoubled i : ℚ) / 2 := by
  rw [spcConsensusRating]

/-- Strict ordering of `spcConsensusRating` reduces to `spcConsensusRatingDoubled`. -/
lemma spcConsensusRating_lt_iff (p q : Fin 58) :
    spcConsensusRating p < spcConsensusRating q ↔
      spcConsensusRatingDoubled p < spcConsensusRatingDoubled q := by
  rw [spcConsensusRating_apply, spcConsensusRating_apply,
    div_lt_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 2), Nat.cast_lt]

/-- Weak ordering of `spcConsensusRating` reduces to `spcConsensusRatingDoubled`. -/
lemma spcConsensusRating_le_iff (p q : Fin 58) :
    spcConsensusRating p ≤ spcConsensusRating q ↔
      spcConsensusRatingDoubled p ≤ spcConsensusRatingDoubled q := by
  rw [spcConsensusRating_apply, spcConsensusRating_apply,
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 2), Nat.cast_le]

/-- Equality of `spcConsensusRating` reduces to `spcConsensusRatingDoubled`. -/
lemma spcConsensusRating_eq_iff (p q : Fin 58) :
    spcConsensusRating p = spcConsensusRating q ↔
      spcConsensusRatingDoubled p = spcConsensusRatingDoubled q := by
  rw [spcConsensusRating_apply, spcConsensusRating_apply,
    div_left_inj₀ (by norm_num : (2 : ℚ) ≠ 0), Nat.cast_inj]

/-- Consensus ordinal ranking `x^(o)` for each of the 58 papers in Table 4 (`1 = best`). -/
def spcConsensusRank (i : Fin 58) : ℕ :=
  (#[41, 24, 41, 24, 41, 9, 24, 9, 9, 3,
     3, 24, 9, 9, 41, 53, 9, 53, 24, 53,
     41, 41, 41, 24, 24, 24, 9, 53, 9, 24,
     24, 24, 41, 3, 41, 24, 24, 41, 9, 41,
     3, 24, 9, 9, 24, 9, 9, 9, 2, 53,
     9, 41, 24, 3, 53, 3, 1, 24][i.1]'(by simp))

/-- Unapplied definitional equality for `spcConsensusRank`. -/
lemma spcConsensusRank_def :
    spcConsensusRank = fun i : Fin 58 ↦
      (#[41, 24, 41, 24, 41, 9, 24, 9, 9, 3,
         3, 24, 9, 9, 41, 53, 9, 53, 24, 53,
         41, 41, 41, 24, 24, 24, 9, 53, 9, 24,
         24, 24, 41, 3, 41, 24, 24, 41, 9, 41,
         3, 24, 9, 9, 24, 9, 9, 9, 2, 53,
         9, 41, 24, 3, 53, 3, 1, 24][i.1]'(by simp)) := by
  funext i
  rw [spcConsensusRank]

/-- Evaluation formula for `spcConsensusRank`. -/
@[simp]
lemma spcConsensusRank_apply (i : Fin 58) :
    spcConsensusRank i =
      ([41, 24, 41, 24, 41, 9, 24, 9, 9, 3,
        3, 24, 9, 9, 41, 53, 9, 53, 24, 53,
        41, 41, 41, 24, 24, 24, 9, 53, 9, 24,
        24, 24, 41, 3, 41, 24, 24, 41, 9, 41,
        3, 24, 9, 9, 24, 9, 9, 9, 2, 53,
        9, 41, 24, 3, 53, 3, 1, 24][i.1]'(by simp)) := by
  rw [spcConsensusRank]
  simp

/-- Combined aggregate rating `x^(cat)` for each of the 58 papers in Table 4 (`high = best`). -/
def spcCATRating (i : Fin 58) : ℕ :=
  (#[4, 5, 4, 5, 4, 6, 5, 6, 6, 7,
     7, 5, 6, 6, 4, 3, 6, 3, 5, 2,
     4, 4, 4, 5, 5, 5, 6, 3, 6, 5,
     5, 5, 4, 7, 4, 5, 5, 4, 6, 4,
     6, 5, 6, 5, 5, 6, 6, 6, 7, 3,
     6, 4, 5, 7, 3, 7, 8, 5][i.1]'(by simp))

/-- Unapplied definitional equality for `spcCATRating`. -/
lemma spcCATRating_def :
    spcCATRating = fun i : Fin 58 ↦
      (#[4, 5, 4, 5, 4, 6, 5, 6, 6, 7,
         7, 5, 6, 6, 4, 3, 6, 3, 5, 2,
         4, 4, 4, 5, 5, 5, 6, 3, 6, 5,
         5, 5, 4, 7, 4, 5, 5, 4, 6, 4,
         6, 5, 6, 5, 5, 6, 6, 6, 7, 3,
         6, 4, 5, 7, 3, 7, 8, 5][i.1]'(by simp)) := by
  funext i
  rw [spcCATRating]

/-- Evaluation formula for `spcCATRating`. -/
@[simp]
lemma spcCATRating_apply (i : Fin 58) :
    spcCATRating i =
      ([4, 5, 4, 5, 4, 6, 5, 6, 6, 7,
        7, 5, 6, 6, 4, 3, 6, 3, 5, 2,
        4, 4, 4, 5, 5, 5, 6, 3, 6, 5,
        5, 5, 4, 7, 4, 5, 5, 4, 6, 4,
        6, 5, 6, 5, 5, 6, 6, 6, 7, 3,
        6, 4, 5, 7, 3, 7, 8, 5][i.1]'(by simp)) := by
  rw [spcCATRating]
  simp

/-- Combined aggregate ranking `rank(x^(cat))` for each of the 58 papers in Table 4 (`1 = best`). -/
def spcCATRank (i : Fin 58) : ℕ :=
  (#[41, 23, 41, 23, 41, 8, 23, 8, 8, 2,
     2, 23, 8, 8, 41, 53, 8, 53, 23, 58,
     41, 41, 41, 23, 23, 23, 8, 53, 8, 23,
     23, 23, 41, 2, 41, 23, 23, 41, 8, 41,
     8, 23, 8, 23, 23, 8, 8, 8, 2, 53,
     8, 41, 23, 2, 53, 2, 1, 23][i.1]'(by simp))

/-- Unapplied definitional equality for `spcCATRank`. -/
lemma spcCATRank_def :
    spcCATRank = fun i : Fin 58 ↦
      (#[41, 23, 41, 23, 41, 8, 23, 8, 8, 2,
         2, 23, 8, 8, 41, 53, 8, 53, 23, 58,
         41, 41, 41, 23, 23, 23, 8, 53, 8, 23,
         23, 23, 41, 2, 41, 23, 23, 41, 8, 41,
         8, 23, 8, 23, 23, 8, 8, 8, 2, 53,
         8, 41, 23, 2, 53, 2, 1, 23][i.1]'(by simp)) := by
  funext i
  rw [spcCATRank]

/-- Evaluation formula for `spcCATRank`. -/
@[simp]
lemma spcCATRank_apply (i : Fin 58) :
    spcCATRank i =
      ([41, 23, 41, 23, 41, 8, 23, 8, 8, 2,
        2, 23, 8, 8, 41, 53, 8, 53, 23, 58,
        41, 41, 41, 23, 23, 23, 8, 53, 8, 23,
        23, 23, 41, 2, 41, 23, 23, 41, 8, 41,
        8, 23, 8, 23, 23, 8, 8, 8, 2, 53,
        8, 41, 23, 2, 53, 2, 1, 23][i.1]'(by simp)) := by
  rw [spcCATRank]
  simp

/-- Every consensus rating in Table 4 is a nonnegative half-integer. -/
theorem spcConsensusRating_half_integer (i : Fin 58) :
    ∃ n : ℕ, spcConsensusRating i = (n : ℚ) / 2 :=
  ⟨spcConsensusRatingDoubled i, spcConsensusRating_apply i⟩

/-- Across all 58 papers in Table 4, the induced complete ranking `scoreRank spcCATRating` agrees
exact-for-exact with the published `rank(x^(cat))` column `spcCATRank`. -/
theorem scoreRank_spcCATRating_eq :
    ∀ i : Fin 58, scoreRank spcCATRating i = spcCATRank i := by
  simp_rw [scoreRank_apply]
  decide

/-- The consensus ordinal ranking column `x^(o)` in Table 4 satisfies the complete-ranking
tie-counting identity `xo(i) = 1 + #{j : xo(j) < xo(i)}` for every paper `i`. -/
theorem spcConsensusRank_self_consistent :
    ∀ i : Fin 58, spcConsensusRank i =
      1 + (Finset.univ.filter fun j : Fin 58 ↦ spcConsensusRank j < spcConsensusRank i).card := by
  decide

/-- Paper 14 (index `13`) attains the highest consensus cardinal rating (`7.5`) in Table 4. -/
theorem spcConsensusRating_le_paper14 (p : Fin 58) :
    spcConsensusRating p ≤ spcConsensusRating 13 := by
  rw [spcConsensusRating_le_iff]
  revert p
  decide

/-- The CAT solution reverses the consensus cardinal comparison between Paper 14 (`13`) and Paper
54 (`53`): Paper 54 has a lower consensus rating (`7 < 7.5`), yet receives both a higher CAT
rating (`7 > 6`) and a better CAT rank (`2 < 8`). -/
theorem spcCAT_reverses_14_54 :
    spcConsensusRating 53 < spcConsensusRating 13 ∧
      spcCATRating 13 < spcCATRating 53 ∧ spcCATRank 53 < spcCATRank 13 := by
  simp only [spcConsensusRating_lt_iff]
  decide

end Table4Data

/-! ### Section 2: Tables 5–7 Arithmetic for Papers 14 and 54 -/

section Tables5to7

/-- Raw Field Contribution (FC) scores assigned to Paper 14 by its 5 judges (Table 5: judges 35,
23, 48, 57, 44). -/
def paper14FCScores (j : Fin 5) : ℚ :=
  ((#[6, 6, 7, 4, 5][j.1]'(by simp) : ℕ) : ℚ)

/-- Unapplied definitional equality for `paper14FCScores`. -/
lemma paper14FCScores_def :
    paper14FCScores = fun j : Fin 5 ↦ ((#[6, 6, 7, 4, 5][j.1]'(by simp) : ℕ) : ℚ) := by
  funext j
  rw [paper14FCScores]

/-- Evaluation formula for `paper14FCScores`. -/
@[simp]
lemma paper14FCScores_apply (j : Fin 5) :
    paper14FCScores j = (([6, 6, 7, 4, 5][j.1]'(by simp) : ℕ) : ℚ) := by
  rw [paper14FCScores]
  simp

/-- Average FC scores given by the 5 judges who evaluated Paper 14 (`[4.50, 4.25, 5.25, 5.75,
7.00]`, Table 6). -/
def paper14JudgeAvgFC (j : Fin 5) : ℚ :=
  ((#[18, 17, 21, 23, 28][j.1]'(by simp) : ℕ) : ℚ) / 4

/-- Unapplied definitional equality for `paper14JudgeAvgFC`. -/
lemma paper14JudgeAvgFC_def :
    paper14JudgeAvgFC = fun j : Fin 5 ↦
      ((#[18, 17, 21, 23, 28][j.1]'(by simp) : ℕ) : ℚ) / 4 := by
  funext j
  rw [paper14JudgeAvgFC]

/-- Evaluation formula for `paper14JudgeAvgFC`. -/
@[simp]
lemma paper14JudgeAvgFC_apply (j : Fin 5) :
    paper14JudgeAvgFC j = (([18, 17, 21, 23, 28][j.1]'(by simp) : ℕ) : ℚ) / 4 := by
  rw [paper14JudgeAvgFC]
  simp

/-- Exact rational adjusted FC scores for Paper 14 (`FC / judge average FC`). -/
def paper14AdjustedFC (j : Fin 5) : ℚ :=
  paper14FCScores j / paper14JudgeAvgFC j

/-- Unapplied definitional equality for `paper14AdjustedFC`. -/
lemma paper14AdjustedFC_def :
    paper14AdjustedFC = fun j : Fin 5 ↦ paper14FCScores j / paper14JudgeAvgFC j := by
  funext j
  rw [paper14AdjustedFC]

/-- Evaluation formula for `paper14AdjustedFC`. -/
@[simp]
lemma paper14AdjustedFC_apply (j : Fin 5) :
    paper14AdjustedFC j = paper14FCScores j / paper14JudgeAvgFC j := by
  rw [paper14AdjustedFC]

/-- Rounded Table 7 adjusted FC entries for Paper 14 (`[1.33, 1.41, 1.33, 0.70, 0.71]`). -/
def paper14Table7AdjustedFC (j : Fin 5) : ℚ :=
  ((#[133, 141, 133, 70, 71][j.1]'(by simp) : ℕ) : ℚ) / 100

/-- Unapplied definitional equality for `paper14Table7AdjustedFC`. -/
lemma paper14Table7AdjustedFC_def :
    paper14Table7AdjustedFC = fun j : Fin 5 ↦
      ((#[133, 141, 133, 70, 71][j.1]'(by simp) : ℕ) : ℚ) / 100 := by
  funext j
  rw [paper14Table7AdjustedFC]

/-- Evaluation formula for `paper14Table7AdjustedFC`. -/
@[simp]
lemma paper14Table7AdjustedFC_apply (j : Fin 5) :
    paper14Table7AdjustedFC j = (([133, 141, 133, 70, 71][j.1]'(by simp) : ℕ) : ℚ) / 100 := by
  rw [paper14Table7AdjustedFC]
  simp

/-- Raw Field Contribution (FC) scores assigned to Paper 54 by its 4 judges (Table 5: judges 30,
32, 25, 22). -/
def paper54FCScores (j : Fin 4) : ℚ :=
  ((#[5, 4, 6, 7][j.1]'(by simp) : ℕ) : ℚ)

/-- Unapplied definitional equality for `paper54FCScores`. -/
lemma paper54FCScores_def :
    paper54FCScores = fun j : Fin 4 ↦ ((#[5, 4, 6, 7][j.1]'(by simp) : ℕ) : ℚ) := by
  funext j
  rw [paper54FCScores]

/-- Evaluation formula for `paper54FCScores`. -/
@[simp]
lemma paper54FCScores_apply (j : Fin 4) :
    paper54FCScores j = (([5, 4, 6, 7][j.1]'(by simp) : ℕ) : ℚ) := by
  rw [paper54FCScores]
  simp

/-- Average FC scores given by the 4 judges who evaluated Paper 54 (`[3.60, 5.25, 4.00, 4.75]`,
Table 6). -/
def paper54JudgeAvgFC (j : Fin 4) : ℚ :=
  ((#[72, 105, 80, 95][j.1]'(by simp) : ℕ) : ℚ) / 20

/-- Unapplied definitional equality for `paper54JudgeAvgFC`. -/
lemma paper54JudgeAvgFC_def :
    paper54JudgeAvgFC = fun j : Fin 4 ↦
      ((#[72, 105, 80, 95][j.1]'(by simp) : ℕ) : ℚ) / 20 := by
  funext j
  rw [paper54JudgeAvgFC]

/-- Evaluation formula for `paper54JudgeAvgFC`. -/
@[simp]
lemma paper54JudgeAvgFC_apply (j : Fin 4) :
    paper54JudgeAvgFC j = (([72, 105, 80, 95][j.1]'(by simp) : ℕ) : ℚ) / 20 := by
  rw [paper54JudgeAvgFC]
  simp

/-- Exact rational adjusted FC scores for Paper 54 (`FC / judge average FC`). -/
def paper54AdjustedFC (j : Fin 4) : ℚ :=
  paper54FCScores j / paper54JudgeAvgFC j

/-- Unapplied definitional equality for `paper54AdjustedFC`. -/
lemma paper54AdjustedFC_def :
    paper54AdjustedFC = fun j : Fin 4 ↦ paper54FCScores j / paper54JudgeAvgFC j := by
  funext j
  rw [paper54AdjustedFC]

/-- Evaluation formula for `paper54AdjustedFC`. -/
@[simp]
lemma paper54AdjustedFC_apply (j : Fin 4) :
    paper54AdjustedFC j = paper54FCScores j / paper54JudgeAvgFC j := by
  rw [paper54AdjustedFC]

/-- Rounded Table 7 adjusted FC entries for Paper 54 (`[1.39, 0.76, 1.50, 1.47]`). -/
def paper54Table7AdjustedFC (j : Fin 4) : ℚ :=
  ((#[139, 76, 150, 147][j.1]'(by simp) : ℕ) : ℚ) / 100

/-- Unapplied definitional equality for `paper54Table7AdjustedFC`. -/
lemma paper54Table7AdjustedFC_def :
    paper54Table7AdjustedFC = fun j : Fin 4 ↦
      ((#[139, 76, 150, 147][j.1]'(by simp) : ℕ) : ℚ) / 100 := by
  funext j
  rw [paper54Table7AdjustedFC]

/-- Evaluation formula for `paper54Table7AdjustedFC`. -/
@[simp]
lemma paper54Table7AdjustedFC_apply (j : Fin 4) :
    paper54Table7AdjustedFC j = (([139, 76, 150, 147][j.1]'(by simp) : ℕ) : ℚ) / 100 := by
  rw [paper54Table7AdjustedFC]
  simp

/-- Exact judge-average FC values from Table 6 for Paper 14's judges match `[4.5, 4.25, 5.25, 5.75,
7]`. -/
theorem paper14JudgeAvgFC_values :
    paper14JudgeAvgFC 0 = 4.5 ∧ paper14JudgeAvgFC 1 = 4.25 ∧ paper14JudgeAvgFC 2 = 5.25 ∧
      paper14JudgeAvgFC 3 = 5.75 ∧ paper14JudgeAvgFC 4 = 7 := by
  simp only [paper14JudgeAvgFC_apply]
  norm_num

/-- Exact judge-average FC values from Table 6 for Paper 54's judges match `[3.6, 5.25, 4,
4.75]`. -/
theorem paper54JudgeAvgFC_values :
    paper54JudgeAvgFC 0 = 3.6 ∧ paper54JudgeAvgFC 1 = 5.25 ∧ paper54JudgeAvgFC 2 = 4 ∧
      paper54JudgeAvgFC 3 = 4.75 := by
  simp only [paper54JudgeAvgFC_apply]
  norm_num

/-- Average Field Contribution of Paper 14 is `28 / 5 = 5.6` (Section 6 item 2). -/
theorem paper14_avgFC_eq :
    (∑ j : Fin 5, paper14FCScores j) / 5 = (28 : ℚ) / 5 ∧ (28 : ℚ) / 5 = (5.6 : ℚ) := by
  rw [Fin.sum_univ_five]
  simp only [paper14FCScores_apply]
  norm_num

/-- Average Field Contribution of Paper 54 is `22 / 4 = 5.5` (Section 6 item 2). -/
theorem paper54_avgFC_eq :
    (∑ j : Fin 4, paper54FCScores j) / 4 = (22 : ℚ) / 4 ∧ (22 : ℚ) / 4 = (5.5 : ℚ) := by
  rw [Fin.sum_univ_four]
  simp only [paper54FCScores_apply]
  norm_num

/-- Each adjusted Field Contribution entry for Paper 14 matches Table 7 within `0.005`. -/
theorem paper14_adjustedFC_approx :
    ∀ j : Fin 5, |paper14AdjustedFC j - paper14Table7AdjustedFC j| ≤ 1 / 200 := by
  intro j
  simp only [paper14AdjustedFC_apply, paper14FCScores_apply, paper14JudgeAvgFC_apply,
    paper14Table7AdjustedFC_apply]
  fin_cases j <;> norm_num

/-- Each adjusted Field Contribution entry for Paper 54 matches Table 7 within `0.005`. -/
theorem paper54_adjustedFC_approx :
    ∀ j : Fin 4, |paper54AdjustedFC j - paper54Table7AdjustedFC j| ≤ 1 / 200 := by
  intro j
  simp only [paper54AdjustedFC_apply, paper54FCScores_apply, paper54JudgeAvgFC_apply,
    paper54Table7AdjustedFC_apply]
  fin_cases j <;> norm_num

/-- The mean adjusted Field Contribution of Paper 14 (`9013 / 8211`) matches the reported value
`1.10` within `0.005` (Section 6 item 3). -/
theorem paper14_meanAdjustedFC_approx :
    |(∑ j : Fin 5, paper14AdjustedFC j) / 5 - 1.10| ≤ 1 / 200 := by
  rw [Fin.sum_univ_five]
  simp only [paper14AdjustedFC_apply, paper14FCScores_apply, paper14JudgeAvgFC_apply]
  norm_num

/-- The mean adjusted Field Contribution of Paper 54 (`3067 / 2394`) matches the reported value
`1.28` within `0.005` (Section 6 item 3). -/
theorem paper54_meanAdjustedFC_approx :
    |(∑ j : Fin 4, paper54AdjustedFC j) / 4 - 1.28| ≤ 1 / 200 := by
  rw [Fin.sum_univ_four]
  simp only [paper54AdjustedFC_apply, paper54FCScores_apply, paper54JudgeAvgFC_apply]
  norm_num

/-- Comparison of raw score `5` for Paper 14 under lenient Judge 44 (`5 / 7 ≈ 0.71`) versus
Paper 54 under strict Judge 30 (`25 / 18 ≈ 1.39`, Section 6 item 3). -/
theorem paper14_judge44_vs_paper54_judge30 :
    paper14AdjustedFC 4 = 5 / 7 ∧ paper54AdjustedFC 0 = 25 / 18 ∧
      paper14AdjustedFC 4 < paper54AdjustedFC 0 := by
  simp only [paper14AdjustedFC_apply, paper14FCScores_apply, paper14JudgeAvgFC_apply,
    paper54AdjustedFC_apply, paper54FCScores_apply, paper54JudgeAvgFC_apply]
  norm_num

end Tables5to7

/-! ### Section 3: Case-1 Disproofs for Literal `\eqref{eqn:partial}` -/

section LiteralPrometheeDisproofs

/-- Under the literal printed inequalities `\eqref{eqn:partial}` (`prometheeLiteralPref`), Paper 14
(`xc = 7.5, xo = 9`) is strictly preferred to Paper 54 (`xc = 7, xo = 3`), contradicting both
Section 6(a) (`14 I 54`) and the `54 → 14` conflict edge in `fig:conflicts`. -/
theorem prometheeLiteralPref_paper14_paper54 :
    prometheeLiteralPref spcConsensusRating spcConsensusRank 13 53 := by
  rw [prometheeLiteralPref_iff]
  refine Or.inl ⟨?_, ?_⟩
  · rw [spcConsensusRating_lt_iff]
    decide
  · decide

/-- Under the literal printed inequalities `\eqref{eqn:partial}` (`prometheeLiteralPref`), Paper 57
(`xc = 7, xo = 1`) and Paper 20 (`xc = 2.5, xo = 53`) are incomparable, contradicting Section 6(b)
that Paper 20 receives the lowest consensus evaluation. -/
theorem prometheeLiteralPref_paper57_paper20_incomp :
    ¬ prometheeLiteralPref spcConsensusRating spcConsensusRank 56 19 ∧
      ¬ prometheeLiteralPref spcConsensusRating spcConsensusRank 19 56 ∧
      ¬ prometheeTie spcConsensusRating spcConsensusRank 56 19 := by
  simp only [prometheeLiteralPref_iff, prometheeTie_iff, spcConsensusRating_lt_iff,
    spcConsensusRating_le_iff, spcConsensusRating_eq_iff]
  decide

/-- Refutation of the universal lowest-paper property for Paper 20 under literal
`prometheeLiteralPref`. -/
theorem not_prometheeLiteralPref_all_gt_paper20 :
    ¬ ∀ p : Fin 58, p ≠ 19 → prometheeLiteralPref spcConsensusRating spcConsensusRank p 19 := by
  intro h
  exact prometheeLiteralPref_paper57_paper20_incomp.1 (h 56 (by decide))

end LiteralPrometheeDisproofs

/-! ### Section 4: Repaired PROMETHEE `(P, T, I)` Results (§6(a)–(c) and `fig:conflicts`) -/

section RepairedPROMETHEE

private lemma prometheePref_spc_iff (a b : Fin 58) :
    prometheePref spcConsensusRating spcConsensusRank a b ↔
      (spcConsensusRatingDoubled b < spcConsensusRatingDoubled a ∧
          spcConsensusRank a ≤ spcConsensusRank b) ∨
        (spcConsensusRatingDoubled b ≤ spcConsensusRatingDoubled a ∧
          spcConsensusRank a < spcConsensusRank b) := by
  rw [prometheePref_iff, spcConsensusRating_lt_iff, spcConsensusRating_le_iff]

private lemma prometheeTie_spc_iff (a b : Fin 58) :
    prometheeTie spcConsensusRating spcConsensusRank a b ↔
      spcConsensusRatingDoubled a = spcConsensusRatingDoubled b ∧
        spcConsensusRank a = spcConsensusRank b := by
  rw [prometheeTie_iff, spcConsensusRating_eq_iff]

private lemma prometheeIncomp_spc_iff (a b : Fin 58) :
    prometheeIncomp spcConsensusRating spcConsensusRank a b ↔
      (spcConsensusRatingDoubled a < spcConsensusRatingDoubled b ∧
          spcConsensusRank a < spcConsensusRank b) ∨
        (spcConsensusRatingDoubled b < spcConsensusRatingDoubled a ∧
          spcConsensusRank b < spcConsensusRank a) := by
  rw [prometheeIncomp_iff_conflict, spcConsensusRating_lt_iff, spcConsensusRating_lt_iff]

/-- Section 6(a): Paper 14 (`13`, `xc = 7.5, xo = 9`) and Paper 54 (`53`, `xc = 7, xo = 3`) are
incomparable in the repaired `(P, T, I)` partial order. -/
theorem spc_paper14_incomp_paper54 :
    prometheeIncomp spcConsensusRating spcConsensusRank 13 53 := by
  rw [prometheeIncomp_spc_iff]
  decide

/-- Figure 1 (`fig:conflicts`): Paper 57 (`56`, `xc = 7, xo = 1`) and Paper 14 (`13`, `xc = 7.5,
xo = 9`) are incomparable in `(P, T, I)`. -/
theorem spc_paper57_incomp_paper14 :
    prometheeIncomp spcConsensusRating spcConsensusRank 56 13 := by
  rw [prometheeIncomp_spc_iff]
  decide

/-- Section 6(b): Paper 20 (`19`, `xc = 2.5, xo = 53`) is strictly dominated in `P` by every other
paper in the competition. -/
theorem spc_paper20_lowest :
    ∀ p : Fin 58, p ≠ 19 → prometheePref spcConsensusRating spcConsensusRank p 19 := by
  simp_rw [prometheePref_spc_iff]
  decide

/-- Lower block of papers `{1, 38, 18, 16, 22, 28, 50, 55}` from Section 6(c) in 0-based `Fin 58`
indexing. -/
def spcLowerBlock : Finset (Fin 58) :=
  {0, 37, 17, 15, 21, 27, 49, 54}

/-- Definitional equality for `spcLowerBlock`. -/
lemma spcLowerBlock_def :
    spcLowerBlock = ({0, 37, 17, 15, 21, 27, 49, 54} : Finset (Fin 58)) := by
  rw [spcLowerBlock]

/-- Membership characterization for `spcLowerBlock`. -/
@[simp]
lemma mem_spcLowerBlock (i : Fin 58) :
    i ∈ spcLowerBlock ↔
      i = 0 ∨ i = 37 ∨ i = 17 ∨ i = 15 ∨ i = 21 ∨ i = 27 ∨ i = 49 ∨ i = 54 := by
  rw [spcLowerBlock_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Middle tie-block `{5, 21, 23, 52}` from Section 6(c) in 0-based `Fin 58` indexing. -/
def spcMidBlock : Finset (Fin 58) :=
  {4, 20, 22, 51}

/-- Definitional equality for `spcMidBlock`. -/
lemma spcMidBlock_def :
    spcMidBlock = ({4, 20, 22, 51} : Finset (Fin 58)) := by
  rw [spcMidBlock]

/-- Membership characterization for `spcMidBlock`. -/
@[simp]
lemma mem_spcMidBlock (i : Fin 58) :
    i ∈ spcMidBlock ↔ i = 4 ∨ i = 20 ∨ i = 22 ∨ i = 51 := by
  rw [spcMidBlock_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Section 6(c) part 1: every paper in `spcLowerBlock` is strictly preferred in `P` to Paper 20
(`19`). -/
theorem spc_block_c_above_20 :
    ∀ a ∈ spcLowerBlock, prometheePref spcConsensusRating spcConsensusRank a 19 := by
  simp_rw [mem_spcLowerBlock, prometheePref_spc_iff]
  decide

/-- Section 6(c) part 2: every paper in `spcLowerBlock` is strictly dominated in `P` by every
paper in `spcMidBlock`. -/
theorem spc_block_c_below_mid :
    ∀ a ∈ spcLowerBlock, ∀ b ∈ spcMidBlock,
      prometheePref spcConsensusRating spcConsensusRank b a := by
  simp_rw [mem_spcLowerBlock, mem_spcMidBlock, prometheePref_spc_iff]
  decide

/-- Section 6(c) part 3: every paper in `spcLowerBlock` is strictly dominated in `P` by every
paper outside `{20} ∪ spcLowerBlock ∪ spcMidBlock`. -/
theorem spc_block_c_below_rest :
    ∀ a ∈ spcLowerBlock, ∀ c : Fin 58, c ≠ 19 → c ∉ spcLowerBlock → c ∉ spcMidBlock →
      prometheePref spcConsensusRating spcConsensusRank c a := by
  simp_rw [mem_spcLowerBlock, mem_spcMidBlock, prometheePref_spc_iff]
  decide

/-- All papers in `spcMidBlock` (`{5, 21, 23, 52}`) share the exact same consensus rating (`4.5`)
and ranking (`41`), so they are mutually tied under `T`. -/
theorem spc_midBlock_mutually_tied :
    ∀ b₁ ∈ spcMidBlock, ∀ b₂ ∈ spcMidBlock,
      prometheeTie spcConsensusRating spcConsensusRank b₁ b₂ := by
  simp_rw [mem_spcMidBlock, prometheeTie_spc_iff]
  decide

/-- Characterization of edges in Figure 1 (`fig:conflicts`): two papers `p, q` are incomparable in
`(P, T, I)` if and only if one has a strictly lower consensus rating and a strictly better (smaller)
consensus rank than the other. -/
theorem spc_conflicts_iff :
    ∀ p q : Fin 58, prometheeIncomp spcConsensusRating spcConsensusRank p q ↔
      (spcConsensusRating p < spcConsensusRating q ∧ spcConsensusRank p < spcConsensusRank q) ∨
      (spcConsensusRating q < spcConsensusRating p ∧ spcConsensusRank q < spcConsensusRank p) := by
  intro p q
  exact prometheeIncomp_iff_conflict spcConsensusRating spcConsensusRank p q

end RepairedPROMETHEE

end Papers.arxiv_2101_04765

end
