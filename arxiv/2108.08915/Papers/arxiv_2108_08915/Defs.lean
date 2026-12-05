module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Mohsin Ahmed, "Namaste Franklin, from
   the magic squares of Narayana Pandita", arXiv:2108.08915 (v1),
   https://arxiv.org/abs/2108.08915. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Function

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Magic, Franklin, and Narayana Squares

This module defines the basic matrix sum functionals and square predicates from Section 1 of
Maya Mohsin Ahmed, *Namaste Franklin, from the magic squares of Narayana Pandita*,
`arXiv:2108.08915v1`, over the canonical carrier `Matrix (Fin n) (Fin n) ℕ`.

## Main declarations

- `Papers.arxiv_2108_08915.magicPairSum`, `Papers.arxiv_2108_08915.magicSum`,
  `Papers.arxiv_2108_08915.halfSquarePlusOne`: the square parameters `N = n ^ 2 + 1`,
  `M = (n / 2) * (n ^ 2 + 1)`, and `m = n ^ 2 / 2 + 1`.
- `Papers.arxiv_2108_08915.rowSum`, `Papers.arxiv_2108_08915.colSum`,
  `Papers.arxiv_2108_08915.mainDiagSum`, `Papers.arxiv_2108_08915.antiDiagSum`:
  standard row, column, and diagonal sums.
- `Papers.arxiv_2108_08915.leftHalfRowSum`, `Papers.arxiv_2108_08915.rightHalfRowSum`,
  `Papers.arxiv_2108_08915.topHalfColSum`, `Papers.arxiv_2108_08915.bottomHalfColSum`:
  half-row and half-column sums.
- `Papers.arxiv_2108_08915.subSquare2x2Sum`, `Papers.arxiv_2108_08915.leftPandiagSum`,
  `Papers.arxiv_2108_08915.rightPandiagSum`, `Papers.arxiv_2108_08915.leftBendDiagSum`,
  `Papers.arxiv_2108_08915.rightBendDiagSum`, `Papers.arxiv_2108_08915.topBendDiagSum`,
  `Papers.arxiv_2108_08915.bottomBendDiagSum`: continuous (toroidal) `2 × 2` sub-square,
  pandiagonal, and bend diagonal sums.
- `Papers.arxiv_2108_08915.IsEntryBijection`, `Papers.arxiv_2108_08915.IsMagicSquare`,
  `Papers.arxiv_2108_08915.IsFranklinSquare`, `Papers.arxiv_2108_08915.IsNarayanaSquare`:
  predicates for entry-bijective, magic, Franklin, and Narayana squares.

## Source correspondence

- `franklinconstruct.tex` (`arXiv:2108.08915v1`), Section 1
  (``): Magic square definition, Definition 1.1 (Franklin Square),
  Definition 1.2 (Narayana Square), and Figures 1–3 (`bentdiag.eps`, `continuity.eps`,
  `pandiagonals.eps`).

## Formalization Notes

None in this module (definitions only).
-/

@[expose] public section

namespace Papers.arxiv_2108_08915

/-! ### Arithmetic Constants for Order `n = 2 ^ r` -/

section Constants

/-- The complementary pair sum `N = n ^ 2 + 1` of an `n × n` square. -/
def magicPairSum (n : ℕ) : ℕ := n ^ 2 + 1

/-- Definitional expansion of `magicPairSum`. -/
lemma magicPairSum_def (n : ℕ) : magicPairSum n = n ^ 2 + 1 := rfl

/-- The magic sum `M = (n / 2) * (n ^ 2 + 1)` of an `n × n` square. -/
def magicSum (n : ℕ) : ℕ := (n / 2) * (n ^ 2 + 1)

/-- Definitional expansion of `magicSum`. -/
lemma magicSum_def (n : ℕ) : magicSum n = (n / 2) * (n ^ 2 + 1) := rfl

/-- The auxiliary constant `m = n ^ 2 / 2 + 1`. -/
def halfSquarePlusOne (n : ℕ) : ℕ := n ^ 2 / 2 + 1

/-- Definitional expansion of `halfSquarePlusOne`. -/
lemma halfSquarePlusOne_def (n : ℕ) : halfSquarePlusOne n = n ^ 2 / 2 + 1 := rfl

/-- Relationship between `magicSum` and `magicPairSum`. -/
lemma magicSum_eq (n : ℕ) : magicSum n = (n / 2) * magicPairSum n := rfl

/-- For `r ≥ 3`, `8` divides `2 ^ r`. -/
lemma eight_dvd_two_pow {r : ℕ} (hr : 3 ≤ r) : 8 ∣ 2 ^ r := by
  have h : r = 3 + (r - 3) := by omega
  rw [h, pow_add]
  exact dvd_mul_right _ _

/-- For `r ≥ 3`, `4` divides `2 ^ r`. -/
lemma four_dvd_two_pow {r : ℕ} (hr : 3 ≤ r) : 4 ∣ 2 ^ r :=
  dvd_trans ⟨2, rfl⟩ (eight_dvd_two_pow hr)

/-- For `r ≥ 3`, `2` divides `2 ^ r`. -/
lemma two_dvd_two_pow {r : ℕ} (hr : 3 ≤ r) : 2 ∣ 2 ^ r :=
  dvd_trans ⟨4, rfl⟩ (eight_dvd_two_pow hr)

/-- Whenever `4 ∣ n`, `magicSum n` is even and `magicSum n / 2 = (n / 4) * magicPairSum n`. -/
lemma magicSum_div_two_of_four_dvd {n : ℕ} (hn : 4 ∣ n) :
    2 ∣ magicSum n ∧ magicSum n / 2 = (n / 4) * magicPairSum n := by
  rcases hn with ⟨k, rfl⟩
  have h1 : 4 * k / 2 = 2 * k := by omega
  have h2 : 4 * k / 4 = k := by omega
  rw [magicSum, magicPairSum, h1, h2]
  constructor
  · exact ⟨k * ((4 * k) ^ 2 + 1), by ring⟩
  · rw [mul_assoc]; exact Nat.mul_div_right _ (by decide)

end Constants

/-! ### Row, Column, Diagonal, and Half-Line Sums -/

section MatrixSums

/-- Sum of entries in row `i` of `A`. -/
def rowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin n, A i j

/-- Definitional expansion of `rowSum`. -/
lemma rowSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    rowSum A i = ∑ j : Fin n, A i j := rfl

/-- Sum of entries in column `j` of `A`. -/
def colSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) : ℕ :=
  ∑ i : Fin n, A i j

/-- Definitional expansion of `colSum`. -/
lemma colSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    colSum A j = ∑ i : Fin n, A i j := rfl

/-- Sum of entries on the main diagonal `i ↦ A i i`. -/
def mainDiagSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i : Fin n, A i i

/-- Definitional expansion of `mainDiagSum`. -/
lemma mainDiagSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    mainDiagSum A = ∑ i : Fin n, A i i := rfl

/-- Sum of entries on the anti-diagonal `i ↦ A i (Fin.rev i)`. -/
def antiDiagSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i : Fin n, A i (Fin.rev i)

/-- Definitional expansion of `antiDiagSum`. -/
lemma antiDiagSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    antiDiagSum A = ∑ i : Fin n, A i (Fin.rev i) := rfl

/-- Sum of the left half of row `i` (columns `< n / 2`). -/
def leftHalfRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n / 2), A i j

/-- Definitional expansion of `leftHalfRowSum`. -/
lemma leftHalfRowSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    leftHalfRowSum A i = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n / 2), A i j := rfl

/-- Sum of the right half of row `i` (columns `≥ n / 2`). -/
def rightHalfRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n / 2 ≤ j.val), A i j

/-- Definitional expansion of `rightHalfRowSum`. -/
lemma rightHalfRowSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    rightHalfRowSum A i = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n / 2 ≤ j.val), A i j :=
  rfl

/-- Sum of the top half of column `j` (rows `< n / 2`). -/
def topHalfColSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2), A i j

/-- Definitional expansion of `topHalfColSum`. -/
lemma topHalfColSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    topHalfColSum A j = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2), A i j := rfl

/-- Sum of the bottom half of column `j` (rows `≥ n / 2`). -/
def bottomHalfColSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val), A i j

/-- Definitional expansion of `bottomHalfColSum`. -/
lemma bottomHalfColSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    bottomHalfColSum A j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val), A i j := rfl

/-- Each row sum splits into left half-row sum plus right half-row sum. -/
lemma leftHalfRowSum_add_rightHalfRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    leftHalfRowSum A i + rightHalfRowSum A i = rowSum A i := by
  rw [leftHalfRowSum_def, rightHalfRowSum_def, rowSum_def]
  have hFilt : Finset.univ.filter (fun j : Fin n ↦ n / 2 ≤ j.val) =
      Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < n / 2) := by
    ext j; simp
  rw [hFilt]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < n / 2) (A i)

/-- Each column sum splits into top half-column sum plus bottom half-column sum. -/
lemma topHalfColSum_add_bottomHalfColSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    topHalfColSum A j + bottomHalfColSum A j = colSum A j := by
  rw [topHalfColSum_def, bottomHalfColSum_def, colSum_def]
  have hFilt : Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val) =
      Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n / 2) := by
    ext i; simp
  rw [hFilt]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < n / 2)
    (fun i ↦ A i j)

/-- Reindexing `leftHalfRowSum` over `Fin (n / 2)`. -/
lemma leftHalfRowSum_eq_sum_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    leftHalfRowSum A i = ∑ k : Fin (n / 2), A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt
      (Nat.div_le_self n 2)⟩ := by
  rw [leftHalfRowSum_def]
  refine Finset.sum_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin (n / 2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
    (fun k _ ↦ ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.div_le_self n 2)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Reindexing `rightHalfRowSum` over `Fin (n / 2)` when `2 ∣ n`. -/
lemma rightHalfRowSum_eq_sum_fin {n : ℕ} (hn : 2 ∣ n)
    (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    rightHalfRowSum A i = ∑ k : Fin (n / 2), A i ⟨n / 2 + k.val, by
      rcases hn with ⟨m, rfl⟩; have := k.isLt; omega⟩ := by
  rcases hn with ⟨m, rfl⟩
  rw [rightHalfRowSum_def]
  refine Finset.sum_bij
    (fun k hk ↦ (⟨k.val - 2 * m / 2, by
      have h1 := k.isLt; have h2 := (Finset.mem_filter.mp hk).2; omega⟩ : Fin (2 * m / 2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hval := Fin.mk.inj hab
      exact Fin.ext (by omega))
    (fun k _ ↦ ⟨⟨2 * m / 2 + k.val, by have := k.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      congr 1; ext; dsimp; omega)

/-- Reindexing `topHalfColSum` over `Fin (n / 2)`. -/
lemma topHalfColSum_eq_sum_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    topHalfColSum A j = ∑ k : Fin (n / 2), A ⟨k.val, Nat.lt_of_lt_of_le k.isLt
      (Nat.div_le_self n 2)⟩ j := by
  rw [topHalfColSum_def]
  refine Finset.sum_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin (n / 2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
    (fun k _ ↦ ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.div_le_self n 2)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Reindexing `bottomHalfColSum` over `Fin (n / 2)` when `2 ∣ n`. -/
lemma bottomHalfColSum_eq_sum_fin {n : ℕ} (hn : 2 ∣ n)
    (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) :
    bottomHalfColSum A j = ∑ k : Fin (n / 2), A ⟨n / 2 + k.val, by
      rcases hn with ⟨m, rfl⟩; have := k.isLt; omega⟩ j := by
  rcases hn with ⟨m, rfl⟩
  rw [bottomHalfColSum_def]
  refine Finset.sum_bij
    (fun k hk ↦ (⟨k.val - 2 * m / 2, by
      have h1 := k.isLt; have h2 := (Finset.mem_filter.mp hk).2; omega⟩ : Fin (2 * m / 2)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hval := Fin.mk.inj hab
      exact Fin.ext (by omega))
    (fun k _ ↦ ⟨⟨2 * m / 2 + k.val, by have := k.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      congr 1; ext; dsimp; omega)

end MatrixSums

/-! ### Continuous Sub-Squares, Pandiagonals, and Bend Diagonals -/

section ContinuousSums

/-- Sum of the toroidal `2 × 2` sub-square with top-left corner `(i, j)`. -/
def subSquare2x2Sum {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) : ℕ :=
  A i j + A (i + 1) j + A i (j + 1) + A (i + 1) (j + 1)

/-- Definitional expansion of `subSquare2x2Sum`. -/
lemma subSquare2x2Sum_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    subSquare2x2Sum A i j = A i j + A (i + 1) j + A i (j + 1) + A (i + 1) (j + 1) := rfl

/-- Sum of the left (down-right) pandiagonal starting at `(0, c)`. -/
def leftPandiagSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n) : ℕ :=
  ∑ k : Fin n, A k (c + k)

/-- Definitional expansion of `leftPandiagSum`. -/
lemma leftPandiagSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n) :
    leftPandiagSum A c = ∑ k : Fin n, A k (c + k) := rfl

/-- Sum of the right (down-left) pandiagonal starting at `(0, c)`. -/
def rightPandiagSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n) : ℕ :=
  ∑ k : Fin n, A k (c - k)

/-- Definitional expansion of `rightPandiagSum`. -/
lemma rightPandiagSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n) :
    rightPandiagSum A c = ∑ k : Fin n, A k (c - k) := rfl

@[simp, grind =]
lemma leftPandiagSum_zero {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℕ) :
    leftPandiagSum A 0 = mainDiagSum A := by
  simp [leftPandiagSum_def, mainDiagSum_def]

/-- The right pandiagonal starting at the last column equals the anti-diagonal. -/
lemma rightPandiagSum_last {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℕ) :
    rightPandiagSum A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = antiDiagSum A := by
  rw [rightPandiagSum_def, antiDiagSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext
  simp only [Fin.sub_def, Fin.val_rev]
  have hk : k.val < n := k.isLt
  have h1 : n - k.val + (n - 1) = (n - (k.val + 1)) + 1 * n := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Every shifted left pandiagonal starting at `(r, c)` equals `leftPandiagSum A (c - r)`. -/
lemma sum_leftPandiag_from {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℕ) (r c : Fin n) :
    (∑ k : Fin n, A (r + k) (c + k)) = leftPandiagSum A (c - r) := by
  rw [leftPandiagSum_def]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.addLeft r) (fun x ↦ A x (c - r + x)))
  congr 1
  simp only [Equiv.coe_addLeft]
  abel

/-- Every shifted right pandiagonal starting at `(r, c)` equals `rightPandiagSum A (c + r)`. -/
lemma sum_rightPandiag_from {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℕ) (r c : Fin n) :
    (∑ k : Fin n, A (r + k) (c - k)) = rightPandiagSum A (c + r) := by
  rw [rightPandiagSum_def]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.addLeft r) (fun x ↦ A x (c + r - x)))
  congr 1
  simp only [Equiv.coe_addLeft]
  abel

/-- Sum of the left bend diagonal (`>` shape) starting at rows `0` and `n - 1` in column `c`. -/
def leftBendDiagSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n) : ℕ :=
  ∑ k : Fin (n / 2),
    (A ⟨k.val, by have := k.isLt; omega⟩ (c + ⟨k.val, by have := k.isLt; omega⟩) +
      A ⟨n - 1 - k.val, by have := k.isLt; omega⟩ (c + ⟨k.val, by have := k.isLt; omega⟩))

/-- Definitional expansion of `leftBendDiagSum`. -/
lemma leftBendDiagSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n) :
    leftBendDiagSum A c = ∑ k : Fin (n / 2),
      (A ⟨k.val, by have := k.isLt; omega⟩ (c + ⟨k.val, by have := k.isLt; omega⟩) +
        A ⟨n - 1 - k.val, by have := k.isLt; omega⟩ (c + ⟨k.val, by have := k.isLt; omega⟩)) :=
  rfl

/-- Sum of the right bend diagonal (`<` shape) starting at rows `0` and `n - 1` in column `c`. -/
def rightBendDiagSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n) : ℕ :=
  ∑ k : Fin (n / 2),
    (A ⟨k.val, by have := k.isLt; omega⟩ (c - ⟨k.val, by have := k.isLt; omega⟩) +
      A ⟨n - 1 - k.val, by have := k.isLt; omega⟩ (c - ⟨k.val, by have := k.isLt; omega⟩))

/-- Definitional expansion of `rightBendDiagSum`. -/
lemma rightBendDiagSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c : Fin n) :
    rightBendDiagSum A c = ∑ k : Fin (n / 2),
      (A ⟨k.val, by have := k.isLt; omega⟩ (c - ⟨k.val, by have := k.isLt; omega⟩) +
        A ⟨n - 1 - k.val, by have := k.isLt; omega⟩ (c - ⟨k.val, by have := k.isLt; omega⟩)) :=
  rfl

/-- Sum of the top bend diagonal (`v` shape) starting at row `r` in columns `0` and `n - 1`. -/
def topBendDiagSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (r : Fin n) : ℕ :=
  ∑ k : Fin (n / 2),
    (A (r + ⟨k.val, by have := k.isLt; omega⟩) ⟨k.val, by have := k.isLt; omega⟩ +
      A (r + ⟨k.val, by have := k.isLt; omega⟩) ⟨n - 1 - k.val, by have := k.isLt; omega⟩)

/-- Definitional expansion of `topBendDiagSum`. -/
lemma topBendDiagSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (r : Fin n) :
    topBendDiagSum A r = ∑ k : Fin (n / 2),
      (A (r + ⟨k.val, by have := k.isLt; omega⟩) ⟨k.val, by have := k.isLt; omega⟩ +
        A (r + ⟨k.val, by have := k.isLt; omega⟩) ⟨n - 1 - k.val, by have := k.isLt; omega⟩) :=
  rfl

/-- Sum of the bottom bend diagonal (`^` shape) starting at row `r` in columns `0` and `n - 1`. -/
def bottomBendDiagSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (r : Fin n) : ℕ :=
  ∑ k : Fin (n / 2),
    (A (r - ⟨k.val, by have := k.isLt; omega⟩) ⟨k.val, by have := k.isLt; omega⟩ +
      A (r - ⟨k.val, by have := k.isLt; omega⟩) ⟨n - 1 - k.val, by have := k.isLt; omega⟩)

/-- Definitional expansion of `bottomBendDiagSum`. -/
lemma bottomBendDiagSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (r : Fin n) :
    bottomBendDiagSum A r = ∑ k : Fin (n / 2),
      (A (r - ⟨k.val, by have := k.isLt; omega⟩) ⟨k.val, by have := k.isLt; omega⟩ +
        A (r - ⟨k.val, by have := k.isLt; omega⟩) ⟨n - 1 - k.val, by have := k.isLt; omega⟩) :=
  rfl

end ContinuousSums

/-! ### Entry Bijection, Magic Squares, Franklin Squares, and Narayana Squares -/

section SquarePredicates

/-- Every integer in `{1, ..., n ^ 2}` occurs exactly once as an entry of `A`. -/
def IsEntryBijection {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ (Set.Icc 1 (n ^ 2))

/-- Characterization of `IsEntryBijection`. -/
@[simp, grind =]
lemma isEntryBijection_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    IsEntryBijection A ↔
      Set.BijOn (fun p : Fin n × Fin n ↦ A p.1 p.2) Set.univ (Set.Icc 1 (n ^ 2)) :=
  Iff.rfl

/-- Construct `IsEntryBijection` from entry bounds and an explicit inverse on `Fin (n ^ 2)`. -/
lemma isEntryBijection_of_inverse {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (inv : Fin (n ^ 2) → Fin n × Fin n)
    (hRange : ∀ p : Fin n × Fin n, 1 ≤ A p.1 p.2 ∧ A p.1 p.2 ≤ n ^ 2)
    (hLeft : ∀ p : Fin n × Fin n,
      inv ⟨A p.1 p.2 - 1, by have := hRange p; omega⟩ = p)
    (hRight : ∀ v : Fin (n ^ 2), A (inv v).1 (inv v).2 = v.val + 1) :
    IsEntryBijection A := by
  refine ⟨fun p _ ↦ hRange p, fun p _ q _ hpq ↦ ?_, fun v hv ↦ ?_⟩
  · dsimp only at hpq
    have h1 := hLeft p
    have h2 := hLeft q
    have hidx : (⟨A p.1 p.2 - 1, by have := hRange p; omega⟩ : Fin (n ^ 2)) =
        ⟨A q.1 q.2 - 1, by have := hRange q; omega⟩ := by
      apply Fin.ext; dsimp; rw [hpq]
    rw [← h1, hidx, h2]
  · have hv1 : 1 ≤ v := hv.1
    have hv2 : v ≤ n ^ 2 := hv.2
    refine ⟨inv ⟨v - 1, by omega⟩, Set.mem_univ _, ?_⟩
    simp only [hRight ⟨v - 1, by omega⟩]
    omega

/-- Finite-domain characterization of `IsEntryBijection` via boundedness and injectivity. -/
lemma isEntryBijection_iff_bounds_injective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    IsEntryBijection A ↔
      (∀ i j, 1 ≤ A i j ∧ A i j ≤ n ^ 2) ∧
        Function.Injective (fun p : Fin n × Fin n ↦ A p.1 p.2) := by
  constructor
  · intro h
    refine ⟨fun i j ↦ h.mapsTo (Set.mem_univ (i, j)), fun p q hpq ↦ ?_⟩
    exact h.injOn (Set.mem_univ p) (Set.mem_univ q) hpq
  · rintro ⟨hBnd, hInj⟩
    refine ⟨fun p _ ↦ hBnd p.1 p.2, fun p _ q _ hpq ↦ hInj hpq, ?_⟩
    have hSub : Finset.image (fun p : Fin n × Fin n ↦ A p.1 p.2) Finset.univ ⊆
        Finset.Icc 1 (n ^ 2) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      exact Finset.mem_Icc.mpr (hBnd p.1 p.2)
    have hCard : (Finset.image (fun p : Fin n × Fin n ↦ A p.1 p.2) Finset.univ).card =
        (Finset.Icc 1 (n ^ 2)).card := by
      rw [Finset.card_image_of_injective Finset.univ hInj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Nat.card_Icc, sq]
      omega
    have hEq := Finset.eq_of_subset_of_card_le hSub hCard.ge
    intro v hv
    have hv' : v ∈ Finset.image (fun p : Fin n × Fin n ↦ A p.1 p.2) Finset.univ := by
      rw [hEq]; exact Finset.mem_Icc.mpr hv
    rcases Finset.mem_image.mp hv' with ⟨p, _, hp⟩
    exact ⟨p, Set.mem_univ p, hp⟩

/-- Sum of all entries of an `IsEntryBijection` matrix equals `n ^ 2 * (n ^ 2 + 1) / 2`. -/
lemma IsEntryBijection.sum_all {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsEntryBijection A) :
    (∑ p : Fin n × Fin n, A p.1 p.2) = n ^ 2 * (n ^ 2 + 1) / 2 := by
  have hBij : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), A p.1 p.2 ∈ Finset.Icc 1 (n ^ 2) :=
    fun p _ ↦ Finset.mem_Icc.mpr (hA.mapsTo (Set.mem_univ p))
  have hInj : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      ∀ q ∈ (Finset.univ : Finset (Fin n × Fin n)), A p.1 p.2 = A q.1 q.2 → p = q :=
    fun p _ q _ hpq ↦ hA.injOn (Set.mem_univ p) (Set.mem_univ q) hpq
  rw [Finset.sum_bij (g := fun v ↦ v) (fun p _ ↦ A p.1 p.2) hBij hInj
    (fun v hv ↦ by
      rcases hA.surjOn (Finset.mem_Icc.mp hv) with ⟨p, _, hp⟩
      exact ⟨p, Finset.mem_univ p, hp⟩) (fun _ _ ↦ rfl)]
  have hIcc : ∑ v ∈ Finset.Icc 1 (n ^ 2), v = ∑ v ∈ Finset.range (n ^ 2 + 1), v := by
    have h0 : Finset.range (n ^ 2 + 1) = insert 0 (Finset.Icc 1 (n ^ 2)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp), zero_add]
  rw [hIcc, Finset.sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [mul_comm]

/-- If `2 ∣ n`, an `IsEntryBijection` matrix whose rows all have sum `S` satisfies
`S = magicSum n`. -/
lemma IsEntryBijection.rowSum_eq_magicSum {n : ℕ} (hn0 : 0 < n) (hn2 : 2 ∣ n)
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsEntryBijection A) {S : ℕ}
    (hRow : ∀ i, rowSum A i = S) : S = magicSum n := by
  have hTot : ∑ p : Fin n × Fin n, A p.1 p.2 = n * S := by
    rw [Fintype.sum_prod_type]
    simp_rw [← rowSum_def, hRow, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [hA.sum_all] at hTot
  rcases hn2 with ⟨k, rfl⟩
  have hk : 0 < k := by omega
  have hDiv : (2 * k) ^ 2 * ((2 * k) ^ 2 + 1) / 2 = (2 * k) * (k * ((2 * k) ^ 2 + 1)) := by
    have hEq : (2 * k) ^ 2 * ((2 * k) ^ 2 + 1) = 2 * ((2 * k) * (k * ((2 * k) ^ 2 + 1))) := by ring
    rw [hEq, Nat.mul_div_right _ (by decide)]
  rw [hDiv] at hTot
  have hS : S = k * ((2 * k) ^ 2 + 1) := Nat.mul_left_cancel hn0 hTot.symm
  rw [hS, magicSum]
  have hDiv2 : 2 * k / 2 = k := by omega
  rw [hDiv2]

/-- A traditional magic square: a square matrix over `ℕ` whose row sums, column sums,
main diagonal sum, and anti-diagonal sum all equal the same magic sum. -/
def IsMagicSquare {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ M : ℕ, (∀ i, rowSum A i = M) ∧ (∀ j, colSum A j = M) ∧
    mainDiagSum A = M ∧ antiDiagSum A = M

/-- Characterization of `IsMagicSquare`. -/
@[simp, grind =]
lemma isMagicSquare_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    IsMagicSquare A ↔
      ∃ M : ℕ, (∀ i, rowSum A i = M) ∧ (∀ j, colSum A j = M) ∧
        mainDiagSum A = M ∧ antiDiagSum A = M :=
  Iff.rfl

/-- An `n × n` Franklin square (`n = 2 ^ r`, `r ≥ 3`): entry bijection to `{1, ..., n ^ 2}`,
half-row and half-column sums equal to `magicSum n / 2`, continuous bend diagonals equal to
`magicSum n`, and continuous `2 × 2` sub-squares equal to `2 * magicPairSum n`. -/
def IsFranklinSquare {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∃ r : ℕ, 3 ≤ r ∧ n = 2 ^ r) ∧
  IsEntryBijection A ∧
  (∀ i, leftHalfRowSum A i = magicSum n / 2 ∧ rightHalfRowSum A i = magicSum n / 2) ∧
  (∀ j, topHalfColSum A j = magicSum n / 2 ∧ bottomHalfColSum A j = magicSum n / 2) ∧
  (∀ c, leftBendDiagSum A c = magicSum n ∧ rightBendDiagSum A c = magicSum n) ∧
  (∀ r, topBendDiagSum A r = magicSum n ∧ bottomBendDiagSum A r = magicSum n) ∧
  (∀ i j, subSquare2x2Sum A i j = 2 * magicPairSum n)

/-- Characterization of `IsFranklinSquare`. -/
@[simp, grind =]
lemma isFranklinSquare_iff {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℕ} :
    IsFranklinSquare A ↔
      (∃ r : ℕ, 3 ≤ r ∧ n = 2 ^ r) ∧
      IsEntryBijection A ∧
      (∀ i, leftHalfRowSum A i = magicSum n / 2 ∧ rightHalfRowSum A i = magicSum n / 2) ∧
      (∀ j, topHalfColSum A j = magicSum n / 2 ∧ bottomHalfColSum A j = magicSum n / 2) ∧
      (∀ c, leftBendDiagSum A c = magicSum n ∧ rightBendDiagSum A c = magicSum n) ∧
      (∀ r, topBendDiagSum A r = magicSum n ∧ bottomBendDiagSum A r = magicSum n) ∧
      (∀ i j, subSquare2x2Sum A i j = 2 * magicPairSum n) :=
  Iff.rfl

/-- In any Franklin square, every row sum equals `magicSum n`. -/
lemma IsFranklinSquare.rowSum_eq {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsFranklinSquare A) (i : Fin n) : rowSum A i = magicSum n := by
  rcases hA with ⟨⟨r, hr, rfl⟩, _, hHalfRow, _⟩
  rcases (magicSum_div_two_of_four_dvd (four_dvd_two_pow hr)).1 with ⟨k, hk⟩
  rw [← leftHalfRowSum_add_rightHalfRowSum, (hHalfRow i).1, (hHalfRow i).2, hk]
  omega

/-- In any Franklin square, every column sum equals `magicSum n`. -/
lemma IsFranklinSquare.colSum_eq {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsFranklinSquare A) (j : Fin n) : colSum A j = magicSum n := by
  rcases hA with ⟨⟨r, hr, rfl⟩, _, _, hHalfCol, _⟩
  rcases (magicSum_div_two_of_four_dvd (four_dvd_two_pow hr)).1 with ⟨k, hk⟩
  rw [← topHalfColSum_add_bottomHalfColSum, (hHalfCol j).1, (hHalfCol j).2, hk]
  omega

/-- An `n × n` Narayana square (`n = 2 ^ r`, `r ≥ 3`): entry bijection to `{1, ..., n ^ 2}`,
row and column sums equal to `magicSum n`, continuous pandiagonals equal to `magicSum n`,
and continuous `2 × 2` sub-squares equal to `2 * magicPairSum n`. -/
def IsNarayanaSquare {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∃ r : ℕ, 3 ≤ r ∧ n = 2 ^ r) ∧
  IsEntryBijection A ∧
  (∀ i, rowSum A i = magicSum n) ∧
  (∀ j, colSum A j = magicSum n) ∧
  (∀ c, leftPandiagSum A c = magicSum n ∧ rightPandiagSum A c = magicSum n) ∧
  (∀ i j, subSquare2x2Sum A i j = 2 * magicPairSum n)

/-- Characterization of `IsNarayanaSquare`. -/
@[simp, grind =]
lemma isNarayanaSquare_iff {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℕ} :
    IsNarayanaSquare A ↔
      (∃ r : ℕ, 3 ≤ r ∧ n = 2 ^ r) ∧
      IsEntryBijection A ∧
      (∀ i, rowSum A i = magicSum n) ∧
      (∀ j, colSum A j = magicSum n) ∧
      (∀ c, leftPandiagSum A c = magicSum n ∧ rightPandiagSum A c = magicSum n) ∧
      (∀ i j, subSquare2x2Sum A i j = 2 * magicPairSum n) :=
  Iff.rfl

/-- Every Narayana square is a traditional magic square with magic sum `magicSum n`. -/
theorem IsNarayanaSquare.isMagicSquare {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsNarayanaSquare A) : IsMagicSquare A := by
  rcases hA with ⟨⟨r, hr, hnr⟩, _, hRow, hCol, hPan, _⟩
  subst hnr
  have hnPos : 0 < 2 ^ r := pow_pos (by decide) r
  refine ⟨magicSum (2 ^ r), hRow, hCol, ?_, ?_⟩
  · simpa [leftPandiagSum_zero] using (hPan 0).1
  · rw [← rightPandiagSum_last]
    exact (hPan ⟨2 ^ r - 1, Nat.sub_lt hnPos Nat.one_pos⟩).2

end SquarePredicates

end Papers.arxiv_2108_08915
