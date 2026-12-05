module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marbarisha M. Kharkongor and
   Joseph Varghese Kureethara, "Maximum Number of Non-Intersecting Diagonals in Square Arrays",
   arXiv:2102.00547, https://arxiv.org/abs/2102.00547 (International Journal of Mathematical
   Archive, Vol. 11, no. 2, pp. 13-21, 2020). Original paper copyright (c) 2020-2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Papers.arxiv_2102_00547.LArrangement
public import Papers.arxiv_2102_00547.PathUpperBound

import Mathlib.Tactic.Ring

/-!
# Main Theorems: Maximum Number of Non-Intersecting $l$-Diagonals in Square Arrays

Exact closed-form evaluations for `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals l n`
($D_l(n)$) when `1 ≤ l` and `l + 1 ∣ n`, specializations to `l = 1, 2, 3`, intended-domain
non-vacuity and higher-length benchmarks, and divisibility sharpness at `n = 4, l = 2`.

## Main declarations

- **General closed-form formula (`1 ≤ l`, `l + 1 ∣ n`)**:
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_eq_lArrangementCount`
  - `Papers.arxiv_2102_00547.mul_maxNonIntersectingDiagonals_add_eq`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_eq_nat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_eq_int`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_eq_rat`
- **Specializations for `l = 1`, `l = 2`, and `l = 3`**:
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_eq_nat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_eq_int`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_eq_rat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_eq_nat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_eq_int`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_eq_rat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_eq_nat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_eq_int`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_eq_rat`
- **Non-vacuity, higher-length evaluations, and divisibility sharpness**:
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_four`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_six`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_eight`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_four_ten`
  - `Papers.arxiv_2102_00547.exists_nonIntersecting_witness_two_six`
  - `Papers.arxiv_2102_00547.not_exists_nat_eq_formula_two_four`

## Source correspondence

Read against `main.tex` (`arXiv:2102.00547`):
- Abstract (`line 48`) and main conclusion (``, `lines 1048–1055`, especially
  `line 1054`, and `line 1086`):
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_eq_lArrangementCount`,
  `Papers.arxiv_2102_00547.mul_maxNonIntersectingDiagonals_add_eq`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_eq_nat`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_eq_int`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_eq_rat`.
- Exact evaluation for `l = 1` (``, `lines 771–784`, generalized to all `n` with
  `2 ∣ n`): `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_eq_nat`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_eq_int`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_eq_rat`.
- Exact evaluations for `l = 2` and `l = 3` (completing `` at `lines 785–901` and
  `` at `lines 903–1046` via the $L$-arrangement lower bound, generalized to all
  `n` with `3 ∣ n` and `4 ∣ n`):
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_eq_nat`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_eq_int`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_eq_rat`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_eq_nat`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_eq_int`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_eq_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00547

/-! ### 1. Main General Formula (`1 ≤ l`, `l + 1 ∣ n`) -/

section MainGeneralFormula

/-- When `1 ≤ l` and `l + 1 ∣ n`, the $L$-arrangement realizes the maximum number of
non-intersecting positive $l$-diagonals in an $n \times n$ square array:
`maxNonIntersectingDiagonals l n = lArrangementCount l n`. -/
theorem maxNonIntersectingDiagonals_eq_lArrangementCount {l n : ℕ} (hl : 1 ≤ l)
    (hdvd : l + 1 ∣ n) :
    maxNonIntersectingDiagonals l n = lArrangementCount l n := by
  apply le_antisymm
  · rw [lArrangementCount_eq_nat hl hdvd]
    exact maxNonIntersectingDiagonals_le_nat hl hdvd
  · exact lArrangementCount_le_maxNonIntersectingDiagonals l n

/-- Cleared-denominator natural-number identity for `maxNonIntersectingDiagonals l n` when `1 ≤ l`
and `l + 1 ∣ n`: `(l + 1) * maxNonIntersectingDiagonals l n + n * l = n ^ 2 + 2 * n`. -/
theorem mul_maxNonIntersectingDiagonals_add_eq {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (l + 1) * maxNonIntersectingDiagonals l n + n * l = n ^ 2 + 2 * n := by
  rw [maxNonIntersectingDiagonals_eq_lArrangementCount hl hdvd]
  exact mul_lArrangementCount_add_eq hl hdvd

/-- Exact natural-number formula for `maxNonIntersectingDiagonals l n` when `1 ≤ l` and
`l + 1 ∣ n`: `maxNonIntersectingDiagonals l n = (n ^ 2 + 2 * n - n * l) / (l + 1)`. -/
theorem maxNonIntersectingDiagonals_eq_nat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    maxNonIntersectingDiagonals l n = (n ^ 2 + 2 * n - n * l) / (l + 1) := by
  rw [maxNonIntersectingDiagonals_eq_lArrangementCount hl hdvd]
  exact lArrangementCount_eq_nat hl hdvd

/-- Exact integer formula for `maxNonIntersectingDiagonals l n` when `1 ≤ l` and `l + 1 ∣ n`:
`(maxNonIntersectingDiagonals l n : ℤ) = ((n : ℤ) ^ 2 - n * (l - 2)) / (l + 1)`. -/
theorem maxNonIntersectingDiagonals_eq_int {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (maxNonIntersectingDiagonals l n : ℤ) =
      ((n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2)) / ((l : ℤ) + 1) := by
  rw [maxNonIntersectingDiagonals_eq_lArrangementCount hl hdvd]
  exact lArrangementCount_eq_int hl hdvd

/-- Exact rational formula for `maxNonIntersectingDiagonals l n` when `1 ≤ l` and `l + 1 ∣ n`:
`(maxNonIntersectingDiagonals l n : ℚ) = ((n : ℚ) ^ 2 - n * (l - 2)) / (l + 1)`. -/
theorem maxNonIntersectingDiagonals_eq_rat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (maxNonIntersectingDiagonals l n : ℚ) =
      ((n : ℚ) ^ 2 - (n : ℚ) * ((l : ℚ) - 2)) / ((l : ℚ) + 1) := by
  rw [maxNonIntersectingDiagonals_eq_lArrangementCount hl hdvd]
  exact lArrangementCount_eq_rat hl hdvd

end MainGeneralFormula

/-! ### 2. Exact Evaluations for `l = 1`, `l = 2`, and `l = 3` -/

section SmallLengthFormulas

/-- Exact natural-number formula $D_1(n) = (n^2 + n) / 2$ for every `n : ℕ` divisible by `2`. -/
theorem maxNonIntersectingDiagonals_one_eq_nat {n : ℕ} (hdvd : 2 ∣ n) :
    maxNonIntersectingDiagonals 1 n = (n ^ 2 + n) / 2 := by
  have h := maxNonIntersectingDiagonals_eq_nat (l := 1) (n := n) le_rfl hdvd
  have hsub : n ^ 2 + 2 * n - n * 1 = n ^ 2 + n := by omega
  rw [hsub] at h
  exact h

/-- Exact integer formula $(D_1(n) : \mathbb{Z}) = (n^2 + n) / 2$ for every `n : ℕ` divisible by
`2`. -/
theorem maxNonIntersectingDiagonals_one_eq_int {n : ℕ} (hdvd : 2 ∣ n) :
    (maxNonIntersectingDiagonals 1 n : ℤ) = ((n : ℤ) ^ 2 + n) / 2 := by
  rw [maxNonIntersectingDiagonals_eq_int (l := 1) (n := n) le_rfl hdvd]
  congr 1
  push_cast
  ring

/-- Exact rational formula $(D_1(n) : \mathbb{Q}) = (n^2 + n) / 2$ for every `n : ℕ` divisible by
`2`. -/
theorem maxNonIntersectingDiagonals_one_eq_rat {n : ℕ} (hdvd : 2 ∣ n) :
    (maxNonIntersectingDiagonals 1 n : ℚ) = ((n : ℚ) ^ 2 + n) / 2 := by
  rw [maxNonIntersectingDiagonals_eq_rat (l := 1) (n := n) le_rfl hdvd]
  ring

/-- Exact natural-number formula $D_2(n) = n^2 / 3$ for every `n : ℕ` divisible by `3`. -/
theorem maxNonIntersectingDiagonals_two_eq_nat {n : ℕ} (hdvd : 3 ∣ n) :
    maxNonIntersectingDiagonals 2 n = n ^ 2 / 3 := by
  have h := maxNonIntersectingDiagonals_eq_nat (l := 2) (n := n) (by omega) hdvd
  have hsub : n ^ 2 + 2 * n - n * 2 = n ^ 2 := by omega
  rw [hsub] at h
  exact h

/-- Exact integer formula $(D_2(n) : \mathbb{Z}) = n^2 / 3$ for every `n : ℕ` divisible by `3`. -/
theorem maxNonIntersectingDiagonals_two_eq_int {n : ℕ} (hdvd : 3 ∣ n) :
    (maxNonIntersectingDiagonals 2 n : ℤ) = (n : ℤ) ^ 2 / 3 := by
  rw [maxNonIntersectingDiagonals_eq_int (l := 2) (n := n) (by omega) hdvd]
  rfl

/-- Exact rational formula $(D_2(n) : \mathbb{Q}) = n^2 / 3$ for every `n : ℕ` divisible by `3`. -/
theorem maxNonIntersectingDiagonals_two_eq_rat {n : ℕ} (hdvd : 3 ∣ n) :
    (maxNonIntersectingDiagonals 2 n : ℚ) = (n : ℚ) ^ 2 / 3 := by
  rw [maxNonIntersectingDiagonals_eq_rat (l := 2) (n := n) (by omega) hdvd]
  ring

/-- Exact natural-number formula $D_3(n) = (n^2 - n) / 4$ for every `n : ℕ` divisible by `4`. -/
theorem maxNonIntersectingDiagonals_three_eq_nat {n : ℕ} (hdvd : 4 ∣ n) :
    maxNonIntersectingDiagonals 3 n = (n ^ 2 - n) / 4 := by
  have h := maxNonIntersectingDiagonals_eq_nat (l := 3) (n := n) (by omega) hdvd
  have hsub : n ^ 2 + 2 * n - n * 3 = n ^ 2 - n := by omega
  rw [hsub] at h
  exact h

/-- Exact integer formula $(D_3(n) : \mathbb{Z}) = (n^2 - n) / 4$ for every `n : ℕ` divisible by
`4`. -/
theorem maxNonIntersectingDiagonals_three_eq_int {n : ℕ} (hdvd : 4 ∣ n) :
    (maxNonIntersectingDiagonals 3 n : ℤ) = ((n : ℤ) ^ 2 - n) / 4 := by
  rw [maxNonIntersectingDiagonals_eq_int (l := 3) (n := n) (by omega) hdvd]
  congr 1
  push_cast
  ring

/-- Exact rational formula $(D_3(n) : \mathbb{Q}) = (n^2 - n) / 4$ for every `n : ℕ` divisible by
`4`. -/
theorem maxNonIntersectingDiagonals_three_eq_rat {n : ℕ} (hdvd : 4 ∣ n) :
    (maxNonIntersectingDiagonals 3 n : ℚ) = ((n : ℚ) ^ 2 - n) / 4 := by
  rw [maxNonIntersectingDiagonals_eq_rat (l := 3) (n := n) (by omega) hdvd]
  ring

end SmallLengthFormulas

/-! ### 3. Intended-Domain Witnesses, Higher Length, and Divisibility Sharpness -/

section NonVacuityAndSharpness

/-- Concrete exact evaluation $D_1(4) = 10$ in a $4 \times 4$ square array. -/
theorem maxNonIntersectingDiagonals_one_four : maxNonIntersectingDiagonals 1 4 = 10 := by
  rw [maxNonIntersectingDiagonals_eq_lArrangementCount le_rfl ⟨2, rfl⟩,
    lArrangementCount_one_four]

/-- Concrete exact evaluation $D_2(6) = 12$ in a $6 \times 6$ square array. -/
theorem maxNonIntersectingDiagonals_two_six : maxNonIntersectingDiagonals 2 6 = 12 := by
  rw [maxNonIntersectingDiagonals_eq_lArrangementCount (by omega) ⟨2, rfl⟩,
    lArrangementCount_two_six]

/-- Concrete exact evaluation $D_3(8) = 14$ in an $8 \times 8$ square array. -/
theorem maxNonIntersectingDiagonals_three_eight : maxNonIntersectingDiagonals 3 8 = 14 := by
  rw [maxNonIntersectingDiagonals_eq_lArrangementCount (by omega) ⟨2, rfl⟩,
    lArrangementCount_three_eight]

/-- Concrete higher-length evaluation $D_4(10) = 16$ (`l = 4`, `n = 10`), showing the general
closed form holds beyond `l ≤ 3`. -/
theorem maxNonIntersectingDiagonals_four_ten : maxNonIntersectingDiagonals 4 10 = 16 := by
  rw [maxNonIntersectingDiagonals_eq_nat (l := 4) (n := 10) (by omega) ⟨2, rfl⟩]
  rfl

/-- Intended-domain joint non-vacuity witness: there exists an explicit non-intersecting
arrangement `S` of `12` positive $2$-diagonals in a $6 \times 6$ array, realizing
`maxNonIntersectingDiagonals 2 6 = 12`. -/
theorem exists_nonIntersecting_witness_two_six :
    ∃ S : Finset (PosDiagonal 6 2),
      IsNonIntersectingArrangement S ∧ S.card = 12 ∧ maxNonIntersectingDiagonals 2 6 = 12 := by
  refine ⟨lArrangement 6 2, isNonIntersectingArrangement_lArrangement 6 2, ?_,
    maxNonIntersectingDiagonals_two_six⟩
  rw [← lArrangementCount_def]
  exact lArrangementCount_two_six

/-- Divisibility sharpness witness at `n = 4, l = 2` (where `3 ∤ 4`): no natural number equals
`((4 : ℚ) ^ 2 - (4 : ℚ) * ((2 : ℚ) - 2)) / ((2 : ℚ) + 1) = 16 / 3`, so the divisibility hypothesis
`l + 1 ∣ n` is essential for the exact closed-form equality. -/
theorem not_exists_nat_eq_formula_two_four :
    ∀ m : ℕ, (m : ℚ) ≠ ((4 : ℚ) ^ 2 - (4 : ℚ) * ((2 : ℚ) - 2)) / ((2 : ℚ) + 1) := by
  intro m hm
  have hrhs : ((4 : ℚ) ^ 2 - (4 : ℚ) * ((2 : ℚ) - 2)) / ((2 : ℚ) + 1) = 16 / 3 := by ring
  rw [hrhs] at hm
  have hmul : (m : ℚ) * 3 = 16 := by
    calc
      (m : ℚ) * 3 = (16 / 3 : ℚ) * 3 := congrArg (· * (3 : ℚ)) hm
      _ = 16 := by ring
  have hnat : m * 3 = 16 := by exact_mod_cast hmul
  omega

end NonVacuityAndSharpness

end Papers.arxiv_2102_00547
