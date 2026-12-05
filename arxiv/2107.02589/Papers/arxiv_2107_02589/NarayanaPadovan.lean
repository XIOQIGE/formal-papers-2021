module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, Kenneth Edwards,
   "Connections between two classes of generalized Fibonacci numbers squared and permanents of
   (0,1) Toeplitz matrices", arXiv:2107.02589, https://arxiv.org/abs/2107.02589, DOI:
   https://doi.org/10.1080/03081087.2022.2107979. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02589.HalfSquareIdentities
public import Papers.arxiv_2107_02589.AdjacentIdentities

/-!
# Identities Relating the Narayana's Cows and Padovan Numbers

This module formalizes Section 5 of Michael A. Allen and Kenneth Edwards,
*Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1)
Toeplitz matrices* (`arXiv:2107.02589`, `GenFibSqr_04.tex`),
defining the Narayana's cows sequence `narayanaCows` and Padovan sequence `padovanSeq` on
canonical `Finpartition.boardTilingCount` carriers, identifying them with `genFibPair 1 3` and
`genFibPair 2 3` and with `restrictedPermCount`, and deriving all six squared identities
(Identities 5.1–5.6) directly by specializing Sections 3 (`HalfSquareIdentities`) and 4
(`AdjacentIdentities`) at `m = 1`.

## Main declarations

* `narayanaCows`, `padovanSeq`: Narayana's cows numbers `c_n = s_n^{(1,3)}` and Padovan numbers
  `p_n = s_n^{(2,3)}` defined via `Finpartition.boardTilingCount`, with `_def`, `@[simp]`
  evaluations (`n < 0`, `n = 0..7`), positivity (`one_le_narayanaCows`), linear recurrences
  (`narayanaCows_recurrence`, `padovanSeq_recurrence`), and `genFibPair` bridges
  (`genFibPair_one_three_eq_narayanaCows`, `genFibPair_two_three_eq_padovanSeq`).
* `restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq`,
  `restrictedPermCount_neg_one_one_two_eq_padovanSeq`,
  `restrictedPermCount_neg_two_zero_one_eq_narayanaCows`,
  `restrictedPermCount_neg_one_zero_two_eq_narayanaCows`: Section 5 restricted permutation
  identifications `P_n^{\{-2,-1,1\}} = P_n^{\{-1,1,2\}} = p_n` and
  `P_n^{\{-2,0,1\}} = P_n^{\{-1,0,2\}} = c_n`.
* `narayanaCows_sq_eq`, `padovanSeq_sq_eq`: Identities 5.1 and 5.2, derived from
  `genFibPair_one_add_two_sq_eq` and `genFibPair_succ_add_two_sq_eq` at `m = 1`.
* `narayanaCows_add_three_sq_eq`, `one_le_narayanaCows_add_three_sq`,
  `narayanaCows_add_three_sq_sub_one_eq`, `narayanaCows_add_three_sq_sub_one_int`: Identity 5.3 for
  `c_{n+3}^2 - 1`, derived from `genFibPair_one_add_two_add_sq_eq` (and variants) at `m = 1`.
* `narayanaCows_three_mul_add_sq_eq`: Identity 5.4 for `c_{3n+j}^2` (`j < 3`), derived from
  `genFibPair_one_add_two_mul_add_sq_eq_int` at `m = 1`.
* `narayanaCows_sq_eq_self_add`, `narayanaCows_sq_eq_self_add_ite`,
  `narayanaCows_sq_eq_self_add_Icc`: Identity 5.5 for `c_n^2 - c_n`, derived from
  `genFibPair_one_add_two_sq_eq_self_add` (and `_ite`, `_Icc`) at `m = 1`.
* `padovanSeq_sq_eq_self_add`, `padovanSeq_sq_eq_self_add_ite`,
  `padovanSeq_sq_eq_self_add_Icc`: Identity 5.6 for `p_n^2 - p_n`, derived from
  `genFibPair_succ_add_two_sq_eq_self_add` (and `_ite`, `_Icc`) at `m = 1`.
* `narayanaPadovan_witness_five`, `narayanaPadovan_witness_six`,
  `narayanaPadovan_witness_seven`, `narayanaPadovan_sharpness`: concrete `n = 5, 6, 7`
  non-vacuity and hypothesis-sharpness checks.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`, Section 5):
* Lines 722–728: `narayanaCows`, `padovanSeq`, `genFibPair_one_three_eq_narayanaCows`,
  `genFibPair_two_three_eq_padovanSeq`,
  `restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq`,
  `restrictedPermCount_neg_one_one_two_eq_padovanSeq`,
  `restrictedPermCount_neg_two_zero_one_eq_narayanaCows`,
  `restrictedPermCount_neg_one_zero_two_eq_narayanaCows`.
* Identity 5.1: `narayanaCows_sq_eq`.
* Identity 5.2: `padovanSeq_sq_eq`.
* Identity 5.3: `narayanaCows_add_three_sq_eq`,
  `narayanaCows_add_three_sq_sub_one_eq`, `narayanaCows_add_three_sq_sub_one_int`.
* Identity 5.4: `narayanaCows_three_mul_add_sq_eq`.
* Identity 5.5: `narayanaCows_sq_eq_self_add`,
  `narayanaCows_sq_eq_self_add_ite`, `narayanaCows_sq_eq_self_add_Icc`.
* Identity 5.6: `padovanSeq_sq_eq_self_add`,
  `padovanSeq_sq_eq_self_add_ite`, `padovanSeq_sq_eq_self_add_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Narayana's Cows and Padovan Sequences on `Finpartition.boardTilingCount` -/

/-- Narayana's cows sequence `c_n = s_n^{(1,3)}`, realized as the integer-indexed `{1, 3}`-board
tiling count `Finpartition.boardTilingCount {1, 3} n`. -/
@[expose] noncomputable def narayanaCows (n : ℤ) : ℕ :=
  Finpartition.boardTilingCount ({1, 3} : Set ℕ) n

/-- Definitional unfolding of `narayanaCows`. -/
theorem narayanaCows_def (n : ℤ) :
    narayanaCows n = Finpartition.boardTilingCount ({1, 3} : Set ℕ) n := rfl

/-- Padovan sequence `p_n = s_n^{(2,3)}`, realized as the integer-indexed `{2, 3}`-board
tiling count `Finpartition.boardTilingCount {2, 3} n`. -/
@[expose] noncomputable def padovanSeq (n : ℤ) : ℕ :=
  Finpartition.boardTilingCount ({2, 3} : Set ℕ) n

/-- Definitional unfolding of `padovanSeq`. -/
theorem padovanSeq_def (n : ℤ) :
    padovanSeq n = Finpartition.boardTilingCount ({2, 3} : Set ℕ) n := rfl

@[simp]
theorem narayanaCows_of_neg {n : ℤ} (hn : n < 0) : narayanaCows n = 0 :=
  Finpartition.boardTilingCount_of_neg hn

@[simp]
theorem padovanSeq_of_neg {n : ℤ} (hn : n < 0) : padovanSeq n = 0 :=
  Finpartition.boardTilingCount_of_neg hn

@[simp, grind =]
theorem narayanaCows_zero : narayanaCows 0 = 1 :=
  Finpartition.boardTilingCount_zero ({1, 3} : Set ℕ)

@[simp, grind =]
theorem padovanSeq_zero : padovanSeq 0 = 1 :=
  Finpartition.boardTilingCount_zero ({2, 3} : Set ℕ)

/-- Definitional identification `genFibPair 1 3 n = narayanaCows n`. -/
theorem genFibPair_one_three_eq_narayanaCows (n : ℤ) :
    genFibPair 1 3 n = narayanaCows n := rfl

/-- Definitional identification `genFibPair 2 3 n = padovanSeq n`. -/
theorem genFibPair_two_three_eq_padovanSeq (n : ℤ) :
    genFibPair 2 3 n = padovanSeq n := rfl

/-- Positivity of `narayanaCows` on `ℕ`: `1 ≤ narayanaCows n` for all `n : ℕ`. -/
theorem one_le_narayanaCows (n : ℕ) : 1 ≤ narayanaCows n :=
  Finpartition.one_le_boardTilingCount_of_one_mem (by simp) n

/-- Linear recurrence for `narayanaCows` at `1 ≤ m`:
`narayanaCows m = narayanaCows (m - 1) + narayanaCows (m - 3)`. -/
theorem narayanaCows_recurrence_of_one_le {m : ℤ} (hm : 1 ≤ m) :
    narayanaCows m = narayanaCows (m - 1) + narayanaCows (m - 3) := by
  have hS : (({1, 3} : Finset ℕ) : Set ℕ) = ({1, 3} : Set ℕ) := by simp
  have h0 : (0 : ℕ) ∉ ({1, 3} : Finset ℕ) := by decide
  have hrec := Finpartition.boardTilingCount_finset_eq_sum h0 hm
  rw [hS, Finset.sum_pair (by decide)] at hrec
  simpa [narayanaCows] using hrec

/-- Linear recurrence for `narayanaCows` on `ℕ`:
`narayanaCows n = narayanaCows (n - 1) + narayanaCows (n - 3) + δ_{n,0}`. -/
theorem narayanaCows_recurrence (n : ℕ) :
    narayanaCows n =
      narayanaCows ((n : ℤ) - 1) + narayanaCows ((n : ℤ) - 3) + if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ k =>
    have hrec := narayanaCows_recurrence_of_one_le (m := ((k + 1 : ℕ) : ℤ)) (by omega)
    simpa [Nat.succ_ne_zero] using hrec

/-- Linear recurrence for `padovanSeq` at `1 ≤ m`:
`padovanSeq m = padovanSeq (m - 2) + padovanSeq (m - 3)`. -/
theorem padovanSeq_recurrence_of_one_le {m : ℤ} (hm : 1 ≤ m) :
    padovanSeq m = padovanSeq (m - 2) + padovanSeq (m - 3) := by
  have hS : (({2, 3} : Finset ℕ) : Set ℕ) = ({2, 3} : Set ℕ) := by simp
  have h0 : (0 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hrec := Finpartition.boardTilingCount_finset_eq_sum h0 hm
  rw [hS, Finset.sum_pair (by decide)] at hrec
  simpa [padovanSeq] using hrec

/-- Linear recurrence for `padovanSeq` on `ℕ`:
`padovanSeq n = padovanSeq (n - 2) + padovanSeq (n - 3) + δ_{n,0}`. -/
theorem padovanSeq_recurrence (n : ℕ) :
    padovanSeq n =
      padovanSeq ((n : ℤ) - 2) + padovanSeq ((n : ℤ) - 3) + if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ k =>
    have hrec := padovanSeq_recurrence_of_one_le (m := ((k + 1 : ℕ) : ℤ)) (by omega)
    simpa [Nat.succ_ne_zero] using hrec

@[simp] theorem narayanaCows_one : narayanaCows 1 = 1 := by
  rw [narayanaCows_recurrence_of_one_le le_rfl]; norm_num
@[simp] theorem narayanaCows_two : narayanaCows 2 = 1 := by
  rw [narayanaCows_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem narayanaCows_three : narayanaCows 3 = 2 := by
  rw [narayanaCows_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem narayanaCows_four : narayanaCows 4 = 3 := by
  rw [narayanaCows_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem narayanaCows_five : narayanaCows 5 = 4 := by
  rw [narayanaCows_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem narayanaCows_six : narayanaCows 6 = 6 := by
  rw [narayanaCows_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem narayanaCows_seven : narayanaCows 7 = 9 := by
  rw [narayanaCows_recurrence_of_one_le (by omega)]; norm_num

@[simp] theorem padovanSeq_one : padovanSeq 1 = 0 := by
  rw [padovanSeq_recurrence_of_one_le le_rfl]; norm_num
@[simp] theorem padovanSeq_two : padovanSeq 2 = 1 := by
  rw [padovanSeq_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem padovanSeq_three : padovanSeq 3 = 1 := by
  rw [padovanSeq_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem padovanSeq_four : padovanSeq 4 = 1 := by
  rw [padovanSeq_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem padovanSeq_five : padovanSeq 5 = 2 := by
  rw [padovanSeq_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem padovanSeq_six : padovanSeq 6 = 2 := by
  rw [padovanSeq_recurrence_of_one_le (by omega)]; norm_num
@[simp] theorem padovanSeq_seven : padovanSeq 7 = 3 := by
  rw [padovanSeq_recurrence_of_one_le (by omega)]; norm_num

/-! ### Connections with Strongly Restricted Permutations -/

private lemma restrictedPermCount_eq_padovanSeq_nat (k : ℕ) :
    restrictedPermCount ({-2, -1, 1} : Set ℤ) k = padovanSeq k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [restrictedPermCount_neg_two_neg_one_one_recurrence k, padovanSeq_recurrence k]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk
    · simp
    · simp
    · simp
    · have h2 : restrictedPermCount ({-2, -1, 1} : Set ℤ) ((k : ℤ) - 2) =
          padovanSeq ((k : ℤ) - 2) := by
        rw [show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega]; exact ih (k - 2) (by omega)
      have h3 : restrictedPermCount ({-2, -1, 1} : Set ℤ) ((k : ℤ) - 3) =
          padovanSeq ((k : ℤ) - 3) := by
        rw [show (k : ℤ) - 3 = ((k - 3 : ℕ) : ℤ) by omega]; exact ih (k - 3) (by omega)
      rw [h2, h3]

/-- Identification of the `{-2, -1, 1}`-restricted permutation count with `padovanSeq` for all
`n : ℤ`. -/
theorem restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq (n : ℤ) :
    restrictedPermCount ({-2, -1, 1} : Set ℤ) n = padovanSeq n := by
  cases n with
  | ofNat k => exact restrictedPermCount_eq_padovanSeq_nat k
  | negSucc k =>
    rw [restrictedPermCount_of_neg _ (Int.negSucc_lt_zero k),
      padovanSeq_of_neg (Int.negSucc_lt_zero k)]

/-- Identification of the `{-1, 1, 2}`-restricted permutation count with `padovanSeq` for all
`n : ℤ`. -/
theorem restrictedPermCount_neg_one_one_two_eq_padovanSeq (n : ℤ) :
    restrictedPermCount ({-1, 1, 2} : Set ℤ) n = padovanSeq n := by
  have hneg : ({x : ℤ | -x ∈ ({-1, 1, 2} : Set ℤ)} : Set ℤ) = {-2, -1, 1} := by
    ext x; simp; omega
  rw [← restrictedPermCount_neg_eq ({-1, 1, 2} : Set ℤ) n, hneg]
  exact restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq n

private lemma restrictedPermCount_eq_narayanaCows_nat (k : ℕ) :
    restrictedPermCount ({-2, 0, 1} : Set ℤ) k = narayanaCows k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [restrictedPermCount_neg_two_zero_one_recurrence k, narayanaCows_recurrence k]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk
    · simp
    · simp
    · rw [show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by decide,
        show ((2 : ℕ) : ℤ) - 3 = -1 by decide, ih 1 (by omega)]
      simp
    · have h1 : restrictedPermCount ({-2, 0, 1} : Set ℤ) ((k : ℤ) - 1) =
          narayanaCows ((k : ℤ) - 1) := by
        rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]; exact ih (k - 1) (by omega)
      have h3 : restrictedPermCount ({-2, 0, 1} : Set ℤ) ((k : ℤ) - 3) =
          narayanaCows ((k : ℤ) - 3) := by
        rw [show (k : ℤ) - 3 = ((k - 3 : ℕ) : ℤ) by omega]; exact ih (k - 3) (by omega)
      rw [h1, h3]

/-- Identification of the `{-2, 0, 1}`-restricted permutation count with `narayanaCows` for all
`n : ℤ`. -/
theorem restrictedPermCount_neg_two_zero_one_eq_narayanaCows (n : ℤ) :
    restrictedPermCount ({-2, 0, 1} : Set ℤ) n = narayanaCows n := by
  cases n with
  | ofNat k => exact restrictedPermCount_eq_narayanaCows_nat k
  | negSucc k =>
    rw [restrictedPermCount_of_neg _ (Int.negSucc_lt_zero k),
      narayanaCows_of_neg (Int.negSucc_lt_zero k)]

/-- Identification of the `{-1, 0, 2}`-restricted permutation count with `narayanaCows` for all
`n : ℤ`. -/
theorem restrictedPermCount_neg_one_zero_two_eq_narayanaCows (n : ℤ) :
    restrictedPermCount ({-1, 0, 2} : Set ℤ) n = narayanaCows n := by
  have hneg : ({x : ℤ | -x ∈ ({-1, 0, 2} : Set ℤ)} : Set ℤ) = {-2, 0, 1} := by
    ext x; simp; omega
  rw [← restrictedPermCount_neg_eq ({-1, 0, 2} : Set ℤ) n, hneg]
  exact restrictedPermCount_neg_two_zero_one_eq_narayanaCows n

/-! ### Identities 5.1–5.6: Specializations of Sections 3 and 4 at `m = 1` -/

/-- Identity 5.1: for all `n : ℕ`,
`c_n^2 = δ_{n,0} + c_{n-1}^2 + c_{n-3}^2 + 2 * ∑ l ∈ Finset.Icc 3 n, p_{l-1} * c_{n-l}^2`. -/
theorem narayanaCows_sq_eq (n : ℕ) :
    narayanaCows n ^ 2 =
      (if n = 0 then 1 else 0) + narayanaCows ((n : ℤ) - 1) ^ 2 +
        narayanaCows ((n : ℤ) - 3) ^ 2 +
        2 * ∑ l ∈ Finset.Icc 3 n,
          padovanSeq ((l : ℤ) - 1) * narayanaCows ((n : ℤ) - l) ^ 2 := by
  have h := genFibPair_one_add_two_sq_eq 1 n
  simpa only [show (1 : ℕ) + 2 = 3 by decide, Nat.cast_one, Nat.cast_ofNat,
    genFibPair_one_three_eq_narayanaCows,
    restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq] using h

/-- Identity 5.2: for all `n : ℕ`,
`p_n^2 = δ_{n,0} + p_{n-2}^2 + p_{n-3}^2 + 2 * ∑ l ∈ Finset.Icc 5 n, c_{l-5} * p_{n-l}^2`. -/
theorem padovanSeq_sq_eq (n : ℕ) :
    padovanSeq n ^ 2 =
      (if n = 0 then 1 else 0) + padovanSeq ((n : ℤ) - 2) ^ 2 +
        padovanSeq ((n : ℤ) - 3) ^ 2 +
        2 * ∑ l ∈ Finset.Icc 5 n,
          narayanaCows ((l : ℤ) - 5) * padovanSeq ((n : ℤ) - l) ^ 2 := by
  have h := genFibPair_succ_add_two_sq_eq (by decide : 1 ≤ 1) n
  have hset : ({-2, (1 : ℤ) - 1, (1 : ℤ)} : Set ℤ) = {-2, 0, 1} := by norm_num
  simp only [show (1 : ℕ) + 1 = 2 by decide, show (1 : ℕ) + 2 = 3 by decide,
    show 2 * (1 : ℕ) + 3 = 5 by decide, Nat.cast_one, Nat.cast_ofNat, hset,
    genFibPair_two_three_eq_padovanSeq,
    restrictedPermCount_neg_two_zero_one_eq_narayanaCows] at h
  rw [h]
  congr 1
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [show (l : ℤ) - 2 * 1 - 3 = (l : ℤ) - 5 by ring]

private lemma narayanaCows_add_three_sum_eq (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n,
        ((genFibPair 1 (1 + 2) k) ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 k,
            restrictedPermCount ({-2, -1, ((1 : ℕ) : ℤ)} : Set ℤ) (k + 1 + 1 - i : ℕ) *
              (genFibPair 1 (1 + 2) i) ^ 2)) =
      ∑ k ∈ Finset.Icc 0 n,
        (narayanaCows k ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 k, padovanSeq ((k : ℤ) + 2 - i) * narayanaCows i ^ 2) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [show (1 : ℕ) + 2 = 3 by decide, genFibPair_one_three_eq_narayanaCows]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  rw [show ((k + 1 + 1 - i : ℕ) : ℤ) = (k : ℤ) + 2 - i by omega,
    show ({-2, -1, ((1 : ℕ) : ℤ)} : Set ℤ) = {-2, -1, 1} by simp,
    restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq]

/-- Identity 5.3 (`\label{I:cn+3}`, additive form): for all `n : ℕ`,
`c_{n+3}^2 = 1 + ∑ k ∈ Finset.Icc 0 n, (c_k^2 + 2 * ∑ i ∈ Finset.Icc 0 k, p_{k+2-i} * c_i^2)`. -/
theorem narayanaCows_add_three_sq_eq (n : ℕ) :
    narayanaCows ((n : ℤ) + 3) ^ 2 =
      1 + ∑ k ∈ Finset.Icc 0 n,
        (narayanaCows k ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 k, padovanSeq ((k : ℤ) + 2 - i) * narayanaCows i ^ 2) := by
  have h := genFibPair_one_add_two_add_sq_eq 1 n
  rw [show (n : ℤ) + 3 = ((n + 1 + 2 : ℕ) : ℤ) by omega,
    ← genFibPair_one_three_eq_narayanaCows, show (3 : ℕ) = 1 + 2 by decide, h,
    narayanaCows_add_three_sum_eq]

/-- Positivity `1 ≤ narayanaCows (n + 3) ^ 2`, ensuring non-truncating `ℕ` subtraction in
`narayanaCows_add_three_sq_sub_one_eq`. -/
theorem one_le_narayanaCows_add_three_sq (n : ℕ) : 1 ≤ narayanaCows ((n : ℤ) + 3) ^ 2 := by
  have h := one_le_genFibPair_one_add_two_add_sq 1 n
  rw [show (1 : ℕ) + 2 = 3 by decide, show ((n + 1 + 2 : ℕ) : ℤ) = (n : ℤ) + 3 by omega,
    genFibPair_one_three_eq_narayanaCows] at h
  exact h

/-- Identity 5.3 (`\label{I:cn+3}`, `ℕ` subtraction form): for all `n : ℕ`,
`c_{n+3}^2 - 1 = ∑ k ∈ Finset.Icc 0 n, (c_k^2 + 2 * ∑ i ∈ Finset.Icc 0 k, p_{k+2-i} * c_i^2)`. -/
theorem narayanaCows_add_three_sq_sub_one_eq (n : ℕ) :
    narayanaCows ((n : ℤ) + 3) ^ 2 - 1 =
      ∑ k ∈ Finset.Icc 0 n,
        (narayanaCows k ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 k, padovanSeq ((k : ℤ) + 2 - i) * narayanaCows i ^ 2) := by
  have h := genFibPair_one_add_two_add_sq_sub_one_eq 1 n
  rw [show (n : ℤ) + 3 = ((n + 1 + 2 : ℕ) : ℤ) by omega,
    ← genFibPair_one_three_eq_narayanaCows, show (3 : ℕ) = 1 + 2 by decide, h,
    narayanaCows_add_three_sum_eq]

/-- Identity 5.3 (`\label{I:cn+3}`, `ℤ` subtraction form): for all `n : ℕ`,
`(c_{n+3} : ℤ)^2 - 1` equals the integer-cast sum over `k ∈ Finset.Icc 0 n`. -/
theorem narayanaCows_add_three_sq_sub_one_int (n : ℕ) :
    (narayanaCows ((n : ℤ) + 3) : ℤ) ^ 2 - 1 =
      ∑ k ∈ Finset.Icc 0 n,
        ((narayanaCows k : ℤ) ^ 2 +
          2 * ∑ i ∈ Finset.Icc 0 k,
            (padovanSeq ((k : ℤ) + 2 - i) : ℤ) * (narayanaCows i : ℤ) ^ 2) := by
  have h := genFibPair_one_add_two_add_sq_sub_one_int 1 n
  simp only [show (1 : ℕ) + 2 = 3 by decide, Nat.cast_one,
    genFibPair_one_three_eq_narayanaCows,
    restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq] at h
  rw [show (n : ℤ) + 3 = ((n + 1 + 2 : ℕ) : ℤ) by omega, h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2

/-- Identity 5.4: for all `n : ℕ` and `j < 3`,
`c_{3*n+j}^2 = δ_{j,0} + (1 - δ_{j,0}) c_{j-1}^2 + ∑ k ∈ Icc 1 n, (c_{3*k+j-1}^2 + 2 * ...)`. -/
theorem narayanaCows_three_mul_add_sq_eq (n : ℕ) {j : ℕ} (hj : j < 3) :
    narayanaCows (3 * (n : ℤ) + j) ^ 2 =
      (if j = 0 then 1 else 0) +
        (if j = 0 then 0 else 1) * narayanaCows ((j : ℤ) - 1) ^ 2 +
        ∑ k ∈ Finset.Icc 1 n,
          (narayanaCows (3 * (k : ℤ) + j - 1) ^ 2 +
            2 * ∑ i ∈ Finset.Icc 0 (3 * (k - 1) + j),
              padovanSeq (3 * (k : ℤ) + j - 1 - i) * narayanaCows i ^ 2) := by
  have h := genFibPair_one_add_two_mul_add_sq_eq_int 1 n (by omega : j ≤ 1 + 1)
  simp only [show (1 : ℕ) + 2 = 3 by decide, Nat.cast_one, Nat.cast_ofNat,
    genFibPair_one_three_eq_narayanaCows,
    restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq] at h
  rw [show 3 * (n : ℤ) + j = (n : ℤ) * 3 + j by ring, h]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 3 * (k : ℤ) + j - 1 = (k : ℤ) * 3 + j - 1 by ring,
    show 3 * (k - 1) + j = (k - 1) * 3 + j by ring]

/-- Identity 5.5: for all `n : ℕ`,
`c_n^2 = c_n + 2 * ∑ k ∈ Finset.range (n - 2), ∑ r ∈ Finset.Icc 3 (n - k),
p_{r-1} * c_k * c_{n-k-r}^2`. -/
theorem narayanaCows_sq_eq_self_add (n : ℕ) :
    narayanaCows n ^ 2 =
      narayanaCows n +
        2 * ∑ k ∈ Finset.range (n - 2), ∑ r ∈ Finset.Icc 3 (n - k),
          padovanSeq ((r : ℤ) - 1) * narayanaCows k * narayanaCows ((n : ℤ) - k - r) ^ 2 := by
  have h := genFibPair_one_add_two_sq_eq_self_add 1 n
  simpa only [show (1 : ℕ) + 1 = 2 by decide, show (1 : ℕ) + 2 = 3 by decide, Nat.cast_one,
    genFibPair_one_three_eq_narayanaCows,
    restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq] using h

/-- Identity 5.5 (`\label{I:c2-c}`, guarded `if 3 ≤ n` form with `Finset.Icc 0 (n - 3)`):
for all `n : ℕ`, `c_n^2 = c_n + if 3 ≤ n then 2 * ∑ k ∈ Icc 0 (n - 3), ... else 0`. -/
theorem narayanaCows_sq_eq_self_add_ite (n : ℕ) :
    narayanaCows n ^ 2 =
      narayanaCows n +
        if 3 ≤ n then
          2 * ∑ k ∈ Finset.Icc 0 (n - 3), ∑ r ∈ Finset.Icc 3 (n - k),
            padovanSeq ((r : ℤ) - 1) * narayanaCows k * narayanaCows ((n : ℤ) - k - r) ^ 2
        else 0 := by
  have h := genFibPair_one_add_two_sq_eq_self_add_ite 1 n
  simpa only [show (1 : ℕ) + 2 = 3 by decide, show n - 1 - 2 = n - 3 by omega, Nat.cast_one,
    genFibPair_one_three_eq_narayanaCows,
    restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq] using h

/-- Identity 5.5 (`\label{I:c2-c}`, `Finset.Icc 0 (n - 3)` form valid for all `n : ℕ` because
the `k = 0` inner sum `Finset.Icc 3 n` is empty when `n < 3`). -/
theorem narayanaCows_sq_eq_self_add_Icc (n : ℕ) :
    narayanaCows n ^ 2 =
      narayanaCows n +
        2 * ∑ k ∈ Finset.Icc 0 (n - 3), ∑ r ∈ Finset.Icc 3 (n - k),
          padovanSeq ((r : ℤ) - 1) * narayanaCows k * narayanaCows ((n : ℤ) - k - r) ^ 2 := by
  have h := genFibPair_one_add_two_sq_eq_self_add_Icc 1 n
  simpa only [show (1 : ℕ) + 2 = 3 by decide, show n - 1 - 2 = n - 3 by omega, Nat.cast_one,
    genFibPair_one_three_eq_narayanaCows,
    restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq] using h

/-- Identity 5.6: for all `n : ℕ`,
`p_n^2 = p_n + 2 * ∑ k ∈ Finset.range (n - 4), ∑ r ∈ Finset.Icc 5 (n - k),
c_{r-5} * p_k * p_{n-k-r}^2`. -/
theorem padovanSeq_sq_eq_self_add (n : ℕ) :
    padovanSeq n ^ 2 =
      padovanSeq n +
        2 * ∑ k ∈ Finset.range (n - 4), ∑ r ∈ Finset.Icc 5 (n - k),
          narayanaCows ((r : ℤ) - 5) * padovanSeq k * padovanSeq ((n : ℤ) - k - r) ^ 2 := by
  have h := genFibPair_succ_add_two_sq_eq_self_add (by decide : 1 ≤ 1) n
  have hset : ({-2, (1 : ℤ) - 1, (1 : ℤ)} : Set ℤ) = {-2, 0, 1} := by norm_num
  simp only [show (1 : ℕ) + 1 = 2 by decide, show (1 : ℕ) + 2 = 3 by decide,
    show 2 * (1 : ℕ) + 2 = 4 by decide, show 2 * (1 : ℕ) + 3 = 5 by decide,
    Nat.cast_one, hset, genFibPair_two_three_eq_padovanSeq,
    restrictedPermCount_neg_two_zero_one_eq_narayanaCows] at h
  rw [h]
  congr 1
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [show (r : ℤ) - 2 * 1 - 3 = (r : ℤ) - 5 by ring]

/-- Identity 5.6 (`\label{I:p2-p}`, guarded `if 5 ≤ n` form with `Finset.Icc 0 (n - 5)`):
for all `n : ℕ`, `p_n^2 = p_n + if 5 ≤ n then 2 * ∑ k ∈ Icc 0 (n - 5), ... else 0`. -/
theorem padovanSeq_sq_eq_self_add_ite (n : ℕ) :
    padovanSeq n ^ 2 =
      padovanSeq n +
        if 5 ≤ n then
          2 * ∑ k ∈ Finset.Icc 0 (n - 5), ∑ r ∈ Finset.Icc 5 (n - k),
            narayanaCows ((r : ℤ) - 5) * padovanSeq k * padovanSeq ((n : ℤ) - k - r) ^ 2
        else 0 := by
  have h := genFibPair_succ_add_two_sq_eq_self_add_ite (by decide : 1 ≤ 1) n
  have hset : ({-2, (1 : ℤ) - 1, (1 : ℤ)} : Set ℤ) = {-2, 0, 1} := by norm_num
  simp only [show (1 : ℕ) + 1 = 2 by decide, show (1 : ℕ) + 2 = 3 by decide,
    show 2 * (1 : ℕ) + 3 = 5 by decide, show n - 2 * 1 - 3 = n - 5 by omega,
    Nat.cast_one, hset, genFibPair_two_three_eq_padovanSeq,
    restrictedPermCount_neg_two_zero_one_eq_narayanaCows] at h
  rw [h]
  congr 1
  split_ifs with hn
  · refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [show (r : ℤ) - 2 * 1 - 3 = (r : ℤ) - 5 by ring]
  · rfl

/-- Identity 5.6 (`\label{I:p2-p}`, `Finset.Icc 0 (n - 5)` form valid for all `n : ℕ` because
the `k = 0` inner sum `Finset.Icc 5 n` is empty when `n < 5`). -/
theorem padovanSeq_sq_eq_self_add_Icc (n : ℕ) :
    padovanSeq n ^ 2 =
      padovanSeq n +
        2 * ∑ k ∈ Finset.Icc 0 (n - 5), ∑ r ∈ Finset.Icc 5 (n - k),
          narayanaCows ((r : ℤ) - 5) * padovanSeq k * padovanSeq ((n : ℤ) - k - r) ^ 2 := by
  have h := genFibPair_succ_add_two_sq_eq_self_add_Icc (by decide : 1 ≤ 1) n
  have hset : ({-2, (1 : ℤ) - 1, (1 : ℤ)} : Set ℤ) = {-2, 0, 1} := by norm_num
  simp only [show (1 : ℕ) + 1 = 2 by decide, show (1 : ℕ) + 2 = 3 by decide,
    show 2 * (1 : ℕ) + 3 = 5 by decide, show n - 2 * 1 - 3 = n - 5 by omega,
    Nat.cast_one, hset, genFibPair_two_three_eq_padovanSeq,
    restrictedPermCount_neg_two_zero_one_eq_narayanaCows] at h
  rw [h]
  congr 1
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [show (r : ℤ) - 2 * 1 - 3 = (r : ℤ) - 5 by ring]

/-! ### Concrete Non-Vacuity and Hypothesis-Sharpness Checks (`n = 5, 6, 7`) -/

/-- Joint non-vacuity check at `n = 5`: `c_5 = 4`, `p_5 = 2`, Toeplitz permanents and fence
tilings match, and all six Section 5 identities yield genuine nonzero sums. -/
theorem narayanaPadovan_witness_five :
    narayanaCows 5 = 4 ∧
      padovanSeq 5 = 2 ∧
      restrictedPermCount ({-2, 0, 1} : Set ℤ) 5 = 4 ∧
      (toeplitzIndicator ℕ ({-2, 0, 1} : Set ℤ) 5).permanent = 4 ∧
      #(wFenceTilings ({-2, 0, 1} : Set ℤ) 5) = 4 ∧
      restrictedPermCount ({-2, -1, 1} : Set ℤ) 5 = 2 ∧
      (toeplitzIndicator ℕ ({-2, -1, 1} : Set ℤ) 5).permanent = 2 ∧
      #(wFenceTilings ({-2, -1, 1} : Set ℤ) 5) = 2 ∧
      (∑ l ∈ Finset.Icc (3 : ℕ) 5,
        padovanSeq ((l : ℤ) - 1) * narayanaCows ((5 : ℤ) - l) ^ 2) = 3 ∧
      (∑ l ∈ Finset.Icc (5 : ℕ) 5,
        narayanaCows ((l : ℤ) - 5) * padovanSeq ((5 : ℤ) - l) ^ 2) = 1 ∧
      narayanaCows ((2 : ℤ) + 3) ^ 2 - 1 = 15 ∧
      narayanaCows (3 * (1 : ℤ) + 2) ^ 2 = 16 ∧
      (∑ k ∈ Finset.range (5 - 2), ∑ r ∈ Finset.Icc 3 (5 - k),
        padovanSeq ((r : ℤ) - 1) * narayanaCows k * narayanaCows ((5 : ℤ) - k - r) ^ 2) = 6 ∧
      (∑ k ∈ Finset.range (5 - 4), ∑ r ∈ Finset.Icc 5 (5 - k),
        narayanaCows ((r : ℤ) - 5) * padovanSeq k * padovanSeq ((5 : ℤ) - k - r) ^ 2) = 1 := by
  have hc : restrictedPermCount ({-2, 0, 1} : Set ℤ) ((5 : ℕ) : ℤ) = 4 :=
    (restrictedPermCount_neg_two_zero_one_eq_narayanaCows 5).trans narayanaCows_five
  have hp : restrictedPermCount ({-2, -1, 1} : Set ℤ) ((5 : ℕ) : ℤ) = 2 :=
    (restrictedPermCount_neg_two_neg_one_one_eq_padovanSeq 5).trans padovanSeq_five
  refine ⟨narayanaCows_five, padovanSeq_five, hc, ?_, ?_, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [permanent_toeplitzIndicator_eq_restrictedPermCount, hc]; rfl
  · rw [card_wFenceTilings_eq_restrictedPermCount, hc]
  · rw [permanent_toeplitzIndicator_eq_restrictedPermCount, hp]; rfl
  · rw [card_wFenceTilings_eq_restrictedPermCount, hp]
  · have h1 := narayanaCows_sq_eq 5
    rw [show ((5 : ℕ) : ℤ) = 5 by rfl] at h1; norm_num at h1; omega
  · norm_num
  · rw [show ((2 : ℤ) + 3) = 5 by decide, narayanaCows_five]; norm_num
  · rw [show (3 * (1 : ℤ) + 2) = 5 by decide, narayanaCows_five]; norm_num
  · have h5 := narayanaCows_sq_eq_self_add 5
    rw [show ((5 : ℕ) : ℤ) = 5 by rfl, narayanaCows_five] at h5; omega
  · have h6 := padovanSeq_sq_eq_self_add 5
    rw [show ((5 : ℕ) : ℤ) = 5 by rfl, padovanSeq_five] at h6; omega

/-- Joint non-vacuity check at `n = 6`: `c_6 = 6`, `p_6 = 2`, and all six Section 5 identities
evaluate with strictly positive convolution sums. -/
theorem narayanaPadovan_witness_six :
    narayanaCows 6 = 6 ∧
      padovanSeq 6 = 2 ∧
      (∑ l ∈ Finset.Icc (3 : ℕ) 6,
        padovanSeq ((l : ℤ) - 1) * narayanaCows ((6 : ℤ) - l) ^ 2) = 8 ∧
      (∑ l ∈ Finset.Icc (5 : ℕ) 6,
        narayanaCows ((l : ℤ) - 5) * padovanSeq ((6 : ℤ) - l) ^ 2) = 1 ∧
      narayanaCows ((3 : ℤ) + 3) ^ 2 - 1 = 35 ∧
      narayanaCows (3 * (2 : ℤ) + 0) ^ 2 = 36 ∧
      (∑ k ∈ Finset.range (6 - 2), ∑ r ∈ Finset.Icc 3 (6 - k),
        padovanSeq ((r : ℤ) - 1) * narayanaCows k * narayanaCows ((6 : ℤ) - k - r) ^ 2) = 15 ∧
      (∑ k ∈ Finset.range (6 - 4), ∑ r ∈ Finset.Icc 5 (6 - k),
        narayanaCows ((r : ℤ) - 5) * padovanSeq k * padovanSeq ((6 : ℤ) - k - r) ^ 2) = 1 := by
  refine ⟨narayanaCows_six, padovanSeq_six, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := narayanaCows_sq_eq 6
    rw [show ((6 : ℕ) : ℤ) = 6 by rfl] at h1; norm_num at h1; omega
  · have h2 := padovanSeq_sq_eq 6
    rw [show ((6 : ℕ) : ℤ) = 6 by rfl] at h2; norm_num at h2; omega
  · rw [show ((3 : ℤ) + 3) = 6 by decide, narayanaCows_six]; norm_num
  · rw [show (3 * (2 : ℤ) + 0) = 6 by decide, narayanaCows_six]; norm_num
  · have h5 := narayanaCows_sq_eq_self_add 6
    rw [show ((6 : ℕ) : ℤ) = 6 by rfl, narayanaCows_six] at h5; omega
  · have h6 := padovanSeq_sq_eq_self_add 6
    rw [show ((6 : ℕ) : ℤ) = 6 by rfl, padovanSeq_six] at h6; omega

/-- Joint non-vacuity check at `n = 7`: `c_7 = 9`, `p_7 = 3`, and all six Section 5 identities
evaluate with strictly positive convolution sums. -/
theorem narayanaPadovan_witness_seven :
    narayanaCows 7 = 9 ∧
      padovanSeq 7 = 3 ∧
      (∑ l ∈ Finset.Icc (3 : ℕ) 7,
        padovanSeq ((l : ℤ) - 1) * narayanaCows ((7 : ℤ) - l) ^ 2) = 18 ∧
      (∑ l ∈ Finset.Icc (5 : ℕ) 7,
        narayanaCows ((l : ℤ) - 5) * padovanSeq ((7 : ℤ) - l) ^ 2) = 2 ∧
      narayanaCows ((4 : ℤ) + 3) ^ 2 - 1 = 80 ∧
      narayanaCows (3 * (2 : ℤ) + 1) ^ 2 = 81 ∧
      (∑ k ∈ Finset.range (7 - 2), ∑ r ∈ Finset.Icc 3 (7 - k),
        padovanSeq ((r : ℤ) - 1) * narayanaCows k * narayanaCows ((7 : ℤ) - k - r) ^ 2) = 36 ∧
      (∑ k ∈ Finset.range (7 - 4), ∑ r ∈ Finset.Icc 5 (7 - k),
        narayanaCows ((r : ℤ) - 5) * padovanSeq k * padovanSeq ((7 : ℤ) - k - r) ^ 2) = 3 := by
  refine ⟨narayanaCows_seven, padovanSeq_seven, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := narayanaCows_sq_eq 7
    rw [show ((7 : ℕ) : ℤ) = 7 by rfl] at h1; norm_num at h1; omega
  · have h2 := padovanSeq_sq_eq 7
    rw [show ((7 : ℕ) : ℤ) = 7 by rfl] at h2; norm_num at h2; omega
  · rw [show ((4 : ℤ) + 3) = 7 by decide, narayanaCows_seven]; norm_num
  · rw [show (3 * (2 : ℤ) + 1) = 7 by decide, narayanaCows_seven]; norm_num
  · have h5 := narayanaCows_sq_eq_self_add 7
    rw [show ((7 : ℕ) : ℤ) = 7 by rfl, narayanaCows_seven] at h5; omega
  · have h6 := padovanSeq_sq_eq_self_add 7
    rw [show ((7 : ℕ) : ℤ) = 7 by rfl, padovanSeq_seven] at h6; omega

/-- Sharpness witnesses for Section 5 hypotheses and constants: `j < 3` is sharp in Identity 5.4
(`n = 0, j = 3` gives `4 ≠ 1`), the factor `2` is essential in Identities 5.1 and 5.2 at `n = 5`,
and `restrictedPermCount` strictly drops when removing `1` from `{-2, 0, 1}` or `{-2, -1, 1}` at
`n = 5`. -/
theorem narayanaPadovan_sharpness :
    narayanaCows (3 * (0 : ℤ) + 3) ^ 2 ≠
        (if (3 : ℕ) = 0 then 1 else 0) +
          (if (3 : ℕ) = 0 then 0 else 1) * narayanaCows ((3 : ℤ) - 1) ^ 2 +
          ∑ k ∈ Finset.Icc (1 : ℕ) 0,
            (narayanaCows (3 * (k : ℤ) + 3 - 1) ^ 2 +
              2 * ∑ i ∈ Finset.Icc 0 (3 * (k - 1) + 3),
                padovanSeq (3 * (k : ℤ) + 3 - 1 - i) * narayanaCows i ^ 2) ∧
      narayanaCows 5 ^ 2 ≠
        (if (5 : ℕ) = 0 then 1 else 0) + narayanaCows ((5 : ℤ) - 1) ^ 2 +
          narayanaCows ((5 : ℤ) - 3) ^ 2 +
          ∑ l ∈ Finset.Icc (3 : ℕ) 5,
            padovanSeq ((l : ℤ) - 1) * narayanaCows ((5 : ℤ) - l) ^ 2 ∧
      padovanSeq 5 ^ 2 ≠
        (if (5 : ℕ) = 0 then 1 else 0) + padovanSeq ((5 : ℤ) - 2) ^ 2 +
          padovanSeq ((5 : ℤ) - 3) ^ 2 +
          ∑ l ∈ Finset.Icc (5 : ℕ) 5,
            narayanaCows ((l : ℤ) - 5) * padovanSeq ((5 : ℤ) - l) ^ 2 ∧
      restrictedPermCount ({-2, 0} : Set ℤ) 5 < narayanaCows 5 ∧
      restrictedPermCount ({-2, -1} : Set ℤ) 5 < padovanSeq 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]; norm_num
  · rw [narayanaPadovan_witness_five.2.2.2.2.2.2.2.2.1]; norm_num
  · rw [narayanaPadovan_witness_five.2.2.2.2.2.2.2.2.2.1]; norm_num
  · have hle : restrictedPermCount ({-2, 0} : Set ℤ) ((5 : ℕ) : ℤ) ≤
        restrictedPermCount ({-2, -1, 0} : Set ℤ) ((5 : ℕ) : ℤ) :=
      restrictedPermCount_mono (by rintro x (rfl | rfl) <;> simp) ((5 : ℕ) : ℤ)
    rw [restrictedPermCount_neg_two_neg_one_zero] at hle
    change restrictedPermCount ({-2, 0} : Set ℤ) ((5 : ℕ) : ℤ) < narayanaCows 5
    rw [narayanaCows_five]
    exact lt_of_le_of_lt hle (by decide)
  · have h0 : restrictedPermCount ({-2, -1} : Set ℤ) ((5 : ℕ) : ℤ) = 0 := by
      rw [restrictedPermCount_ofNat, Finset.card_eq_zero]
      ext τ
      simp only [mem_restrictedPerms, isRestrictedBy_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, notMem_empty, iff_false]
      intro hτ; have h0 := hτ 0; omega
    change restrictedPermCount ({-2, -1} : Set ℤ) ((5 : ℕ) : ℤ) < padovanSeq 5
    rw [h0, padovanSeq_five]
    decide

end Papers.arxiv_2107_02589
