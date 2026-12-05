module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songpon Sriwongsa and Pawaton Kaemawichanurat, "Quasi-strongly regular graphs of grade three with
diameter two", arXiv:2105.11787 (v1), https://arxiv.org/abs/2105.11787. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_11787.Defs

import Papers.arxiv_2105_11787.LowerBound
import Papers.arxiv_2105_11787.LowerExtremal
import Papers.arxiv_2105_11787.UpperBound
import Papers.arxiv_2105_11787.UpperExtremal
import Papers.arxiv_2105_11787.UpperFour

/-!
# Main Theorem and Corollaries for Grade-3 SQSR Graphs (`arXiv:2105.11787v1`)

Formalizes Theorem 1 (``) and Corollaries 1 and 2 from Section 2 of Sriwongsa and
Kaemawichanurat (*Quasi-strongly regular graphs of grade three with diameter two*,
`SQSR.tex`).

## Main declarations

- `Papers.arxiv_2105_11787.sqsrGradeThree_bounds`: sharp order bounds `2 * k + 3 ≤ n ∧ n ≤ k ^ 2 -
  4` for
  `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graphs with `k ≥ 4`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_eq_sq_sub_four_iff`: upper extremal characterization
  `n = k ^ 2 - 4 ↔ Nonempty (G ≃g sqsrG2)` for `k ≥ 4`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_eq_two_mul_add_three_iff`: lower extremal
  characterization
  `n = 2 * k + 3 ↔ Nonempty (G ≃g sqsrG1)` for `k ≥ 4`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_main`: combined sharp order bounds and extremal
  characterizations.
- `Papers.arxiv_2105_11787.sqsrGradeThree_iso_sqsrG1_or_sqsrG2_of_eq_four`: `k = 4` implies
  `Nonempty (G ≃g sqsrG1) ∨ Nonempty (G ≃g sqsrG2)`.
- `Papers.arxiv_2105_11787.sqsrGradeThree_bounds_of_ge_five`: `k ≥ 5` implies `2 * k + 4 ≤ n ∧ n ≤
  k ^ 2 - 5`.

## Source correspondence

From `SQSR.tex` (Section 2):
- Theorem 1 (Main Theorem, ``): `sqsrGradeThree_bounds`,
  `sqsrGradeThree_eq_sq_sub_four_iff`, `sqsrGradeThree_eq_two_mul_add_three_iff`,
  `sqsrGradeThree_main`.
- Corollary 1: `sqsrGradeThree_iso_sqsrG1_or_sqsrG2_of_eq_four`.
- Corollary 2: `sqsrGradeThree_bounds_of_ge_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11787

open SimpleGraph

section MainResults

variable {V : Type*} [Fintype V]

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` satisfies `2 * k + 3 ≤ n` and
`n ≤ k ^ 2 - 4`. -/
theorem sqsrGradeThree_bounds
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) :
    2 * k + 3 ≤ n ∧ n ≤ k ^ 2 - 4 :=
  ⟨sqsrGradeThree_two_mul_add_three_le_n hG hk, sqsrGradeThree_le_sq_sub_four hG hk⟩

/-- An `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` satisfies `n = k ^ 2 - 4` if and
only if it is isomorphic to `sqsrG2`. -/
theorem sqsrGradeThree_eq_sq_sub_four_iff
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) :
    n = k ^ 2 - 4 ↔ Nonempty (G ≃g sqsrG2) := by
  refine ⟨sqsrGradeThree_iso_sqsrG2_of_eq_sq_sub_four hG hk, fun ⟨φ⟩ ↦ ?_⟩
  have hn12 : n = 12 := by
    have hc1 := hG.isQSRWith.card_eq
    have hc2 := φ.card_eq
    simp only [Fintype.card_fin] at hc2
    omega
  have hk4 : k = 4 := by
    obtain ⟨v⟩ := sqsrGradeThree_nonempty hG
    have hd1 := hG.isQSRWith.degree_eq v
    have hd2 := φ.degree_eq v
    have hd3 := isSQSRWith_sqsrG2.isQSRWith.degree_eq (φ v)
    omega
  subst hk4
  omega

/-- An `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` satisfies `n = 2 * k + 3` if and
only if it is isomorphic to `sqsrG1`. -/
theorem sqsrGradeThree_eq_two_mul_add_three_iff
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) :
    n = 2 * k + 3 ↔ Nonempty (G ≃g sqsrG1) := by
  refine ⟨sqsrGradeThree_iso_sqsrG1_of_eq_two_mul_add_three hG hk, fun ⟨φ⟩ ↦ ?_⟩
  have hn11 : n = 11 := by
    have hc1 := hG.isQSRWith.card_eq
    have hc2 := φ.card_eq
    simp only [Fintype.card_fin] at hc2
    omega
  have hk4 : k = 4 := by
    obtain ⟨v⟩ := sqsrGradeThree_nonempty hG
    have hd1 := hG.isQSRWith.degree_eq v
    have hd2 := φ.degree_eq v
    have hd3 := isSQSRWith_sqsrG1.isQSRWith.degree_eq (φ v)
    omega
  omega

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` satisfies `2 * k + 3 ≤ n ≤
k ^ 2 - 4`, achieves the upper bound `n = k ^ 2 - 4` if and only if it is isomorphic to `sqsrG2`,
and achieves the lower bound `n = 2 * k + 3` if and only if it is isomorphic to `sqsrG1`. -/
theorem sqsrGradeThree_main
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 4 ≤ k) :
    (2 * k + 3 ≤ n ∧ n ≤ k ^ 2 - 4) ∧
      (n = k ^ 2 - 4 ↔ Nonempty (G ≃g sqsrG2)) ∧
      (n = 2 * k + 3 ↔ Nonempty (G ≃g sqsrG1)) :=
  ⟨sqsrGradeThree_bounds hG hk,
   sqsrGradeThree_eq_sq_sub_four_iff hG hk,
   sqsrGradeThree_eq_two_mul_add_three_iff hG hk⟩

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k = 4` is isomorphic to either `sqsrG1`
or `sqsrG2`. -/
theorem sqsrGradeThree_iso_sqsrG1_or_sqsrG2_of_eq_four
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : k = 4) :
    Nonempty (G ≃g sqsrG1) ∨ Nonempty (G ≃g sqsrG2) := by
  have hk_ge : 4 ≤ k := by omega
  obtain ⟨hlo, hhi⟩ := sqsrGradeThree_bounds hG hk_ge
  have hn_or : n = 2 * k + 3 ∨ n = k ^ 2 - 4 := by subst hk; omega
  rcases hn_or with h11 | h12
  · exact Or.inl ((sqsrGradeThree_eq_two_mul_add_three_iff hG hk_ge).mp h11)
  · exact Or.inr ((sqsrGradeThree_eq_sq_sub_four_iff hG hk_ge).mp h12)

/-- Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 5` satisfies `2 * k + 4 ≤ n` and
`n ≤ k ^ 2 - 5`. -/
theorem sqsrGradeThree_bounds_of_ge_five
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}
    (hG : G.IsSQSRWith n k 0 (sqsrGradeThreeTuple k)) (hk : 5 ≤ k) :
    2 * k + 4 ≤ n ∧ n ≤ k ^ 2 - 5 := by
  obtain ⟨hlo, hhi⟩ := sqsrGradeThree_bounds hG (by omega)
  have hne_lo : n ≠ 2 * k + 3 := fun heq ↦ by
    have hk4 := sqsrGradeThree_eq_four_of_eq_two_mul_add_three hG (by omega) heq
    omega
  have hne_hi : n ≠ k ^ 2 - 4 := fun heq ↦ by
    have hk4 := sqsrGradeThree_eq_four_of_upper_band hG (by omega) (by omega) (by omega)
    omega
  exact ⟨by omega, by omega⟩

/-- Concrete lower-extremal witness confirming that `sqsrG1` satisfies `SQSR(11, 4, 0; 3, 2, 1)`
with `11 = 2 * 4 + 3` and is not isomorphic to `sqsrG2`. -/
theorem sqsrG1_achieves_lower_bound :
    sqsrG1.IsSQSRWith (2 * 4 + 3) 4 0 (sqsrGradeThreeTuple 4) ∧
      ¬ Nonempty (sqsrG1 ≃g sqsrG2) := by
  refine ⟨isSQSRWith_sqsrG1, fun ⟨φ⟩ ↦ ?_⟩
  have hc := φ.card_eq
  simp at hc

/-- Concrete upper-extremal witness confirming that `sqsrG2` satisfies `SQSR(12, 4, 0; 3, 2, 1)`
with `12 = 4 ^ 2 - 4` and is not isomorphic to `sqsrG1`. -/
theorem sqsrG2_achieves_upper_bound :
    sqsrG2.IsSQSRWith (4 ^ 2 - 4) 4 0 (sqsrGradeThreeTuple 4) ∧
      ¬ Nonempty (sqsrG2 ≃g sqsrG1) := by
  refine ⟨isSQSRWith_sqsrG2, fun ⟨φ⟩ ↦ ?_⟩
  have hc := φ.card_eq
  simp at hc

end MainResults

end Papers.arxiv_2105_11787
