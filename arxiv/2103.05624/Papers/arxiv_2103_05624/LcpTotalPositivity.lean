module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, "Characterizing
   total positivity: single vector tests via Linear Complementarity, sign non-reversal, and
   variation diminution", arXiv:2103.05624, https://arxiv.org/abs/2103.05624 (published in
   Bull. London Math. Soc., 2022, DOI: https://doi.org/10.1112/blms.12601). Original paper
   copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.SignNonReversal
public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import PaperLib.Optimization.Complementarity.PositivelyBounded
import PaperLib.Optimization.Complementarity.QMatrix
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Linear Complementarity Characterizations of Total Positivity and Total Nonnegativity

Formalizes linear complementarity characterizations of order-bounded totally positive (`TP_k`)
matrices, single-vector LCP tests for `TP_k`, the resulting characterization of `TP_k` Pólya
frequency sequences, and sufficient conditions and partial converses for totally nonnegative
(`TN_k` / `TN`) matrices via the LCP, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_05624.lcpTestVec`, `Papers.arxiv_2103_05624.lcpTestVecOdd`,
  `Papers.arxiv_2103_05624.lcpTestVecRow`, `Papers.arxiv_2103_05624.lcpTestVecOddRow`,
  `Papers.arxiv_2103_05624.lcpTestRHS`,
  `Papers.arxiv_2103_05624.lcpTestVec_sub_lcpTestVecOdd`,
  `Papers.arxiv_2103_05624.lcpTestVecRow_sub_lcpTestVecOddRow`.
* `Papers.arxiv_2103_05624.HasAltPosZeroPattern`,
  `Papers.arxiv_2103_05624.HasAltZeroPosPattern`, `Papers.arxiv_2103_05624.lcpFeasibleRHS`,
  `Papers.arxiv_2103_05624.IsNondegenerateLCPSolution`,
  `Papers.arxiv_2103_05624.IsNondegenerateLCPVector`,
  `Papers.arxiv_2103_05624.isNondegenerateLCPSolution_iff_compl_support`,
  `Papers.arxiv_2103_05624.IsPolyaFreqSeqOfOrder`,
  `Papers.arxiv_2103_05624.isPolyaFreqSeqOfOrder_two_halfPow`.
* `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_tfae_lcp`,
  `Papers.arxiv_2103_05624.isPolyaFreqSeqOfOrder_iff_lcp`.
* `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_lcp`,
  `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_lcp_weighted`.
* `Papers.arxiv_2103_05624.exists_isTotallyNonneg_lcp_noSolution_finTwo`,
  `Papers.arxiv_2103_05624.lcpFeasibleRHS_eq_univ_iff_diag_pos_of_nonneg`,
  `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_of_lcp_mulVec_eq`,
  `Papers.arxiv_2103_05624.tnlcp_converse_counterexample`,
  `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_of_singleVector_lcp_mulVec_eq`,
  `Papers.arxiv_2103_05624.tnlcp1_converse_counterexample`,
  `Papers.arxiv_2103_05624.existsUnique_isLCPSolution_of_isTotallyNonneg_det_ne_zero`,
  `Papers.arxiv_2103_05624.mulVec_eq_of_isTotallyNonneg_isNondegenerateLCPVector`,
  `Papers.arxiv_2103_05624.mulVec_eq_of_isTotallyNonneg_colBasis_principalMinor_ne_zero`,
  `Papers.arxiv_2103_05624.exists_tn_det_zero_colBasis_principalMinor_ne_zero_finThree`,
  `Papers.arxiv_2103_05624.isLCPSolution_insertZero_of_nonneg`.

## Source correspondence

* Choudhury (`arXiv:2103.05624`, Sections 1 and 2):
  - Definition 1.1 & eq. `` -> `Papers.arxiv_2103_05624.lcpTestVec`,
    `Papers.arxiv_2103_05624.lcpTestVecOdd`, `Papers.arxiv_2103_05624.lcpTestRHS`,
    `Papers.arxiv_2103_05624.HasAltPosZeroPattern`,
    `Papers.arxiv_2103_05624.HasAltZeroPosPattern`,
    `Papers.arxiv_2103_05624.IsPolyaFreqSeqOfOrder`.
  - Theorem A (``) ->
    `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_tfae_lcp`.
  - Theorem B (``) ->
    `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_lcp`.
  - Corollary 1.2 -> `Papers.arxiv_2103_05624.isPolyaFreqSeqOfOrder_iff_lcp`.
  - Remark 2.4 -> `Papers.arxiv_2103_05624.lcpTestVecRow`,
    `Papers.arxiv_2103_05624.lcpTestVecOddRow`,
    `Papers.arxiv_2103_05624.isTotallyPositiveOfOrder_iff_singleVector_lcp_weighted`.
  - Section 2.1 example & `Q_A` remark -> `Papers.arxiv_2103_05624.lcpFeasibleRHS`,
    `Papers.arxiv_2103_05624.exists_isTotallyNonneg_lcp_noSolution_finTwo`,
    `Papers.arxiv_2103_05624.lcpFeasibleRHS_eq_univ_iff_diag_pos_of_nonneg`.
  - Proposition 2.6 (``) ->
    `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_of_lcp_mulVec_eq`.
  - Example 2.7 -> `Papers.arxiv_2103_05624.tnlcp_converse_counterexample`.
  - Proposition 2.8 (``) ->
    `Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_of_singleVector_lcp_mulVec_eq`.
  - Remark 2.9 -> `Papers.arxiv_2103_05624.tnlcp1_converse_counterexample`.
  - Corollary of Karlin's lemma (``) ->
    `Papers.arxiv_2103_05624.existsUnique_isLCPSolution_of_isTotallyNonneg_det_ne_zero`.
  - Nondegeneracy definitions & Lemma 2.11 ->
    `Papers.arxiv_2103_05624.IsNondegenerateLCPSolution`,
    `Papers.arxiv_2103_05624.IsNondegenerateLCPVector`,
    `Papers.arxiv_2103_05624.isNondegenerateLCPSolution_iff_compl_support`,
    `Papers.arxiv_2103_05624.mulVec_eq_of_isTotallyNonneg_isNondegenerateLCPVector`.
  - Theorem 2.12 ->
    `Papers.arxiv_2103_05624.mulVec_eq_of_isTotallyNonneg_colBasis_principalMinor_ne_zero`,
    `Papers.arxiv_2103_05624.exists_tn_det_zero_colBasis_principalMinor_ne_zero_finThree`.
  - Remark 2.13 -> `Papers.arxiv_2103_05624.isLCPSolution_insertZero_of_nonneg`.

## Formalization Notes

* In Lemma 2.11, the statement writes `A_r z^1 = A_r z^2` while the matrix is denoted `A`; the
  proof establishes `A z^1 = A z^2`, which is formalized here.
* The dimension bounds `k ≤ m` and `k ≤ n` in Theorems A–B and Propositions 2.6 and 2.8 are
  unnecessary in Lean since quantifiers over `r × r` submatrices are vacuous for `r > min m n`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05624

open Matrix
open scoped Matrix BigOperators

/-! ### 1. LCP test vectors, sign patterns, nondegeneracy, and Pólya frequency sequences -/

section Definitions

/-- Row-`i` even-indexed cofactor vector `(A^{i,0}, 0, A^{i,2}, 0, ...)` (`0`-based). -/
def lcpTestVecRow {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (i : Fin (s + 1)) :
    Fin (s + 1) → ℝ := fun j ↦ if Even j.1 then (A.submatrix i.succAbove j.succAbove).det else 0

theorem lcpTestVecRow_def {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (i : Fin (s + 1)) :
    lcpTestVecRow A i =
      fun j ↦ if Even j.1 then (A.submatrix i.succAbove j.succAbove).det else 0 := rfl

@[simp, grind =]
theorem lcpTestVecRow_apply {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (i j : Fin (s + 1)) : lcpTestVecRow A i j =
      if Even j.1 then (A.submatrix i.succAbove j.succAbove).det else 0 := rfl

/-- Row-`i` odd-indexed cofactor vector `(0, A^{i,1}, 0, A^{i,3}, ...)` (`0`-based). -/
def lcpTestVecOddRow {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (i : Fin (s + 1)) :
    Fin (s + 1) → ℝ := fun j ↦ if Odd j.1 then (A.submatrix i.succAbove j.succAbove).det else 0

theorem lcpTestVecOddRow_def {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (i : Fin (s + 1)) :
    lcpTestVecOddRow A i =
      fun j ↦ if Odd j.1 then (A.submatrix i.succAbove j.succAbove).det else 0 := rfl

@[simp, grind =]
theorem lcpTestVecOddRow_apply {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (i j : Fin (s + 1)) : lcpTestVecOddRow A i j =
      if Odd j.1 then (A.submatrix i.succAbove j.succAbove).det else 0 := rfl

/-- Single-vector LCP test vector `x^A = (A^{0,0}, 0, A^{0,2}, 0, ...)` (with `A^{0,0} = 1`
when `r = 1`). -/
def lcpTestVec : {r : ℕ} → Matrix (Fin r) (Fin r) ℝ → (Fin r → ℝ)
  | 0, _ => Fin.elim0
  | _ + 1, A => lcpTestVecRow A 0

theorem lcpTestVec_def {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) :
    lcpTestVec A = lcpTestVecRow A 0 := rfl

@[simp, grind =]
theorem lcpTestVec_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : lcpTestVec A = Fin.elim0 := rfl

@[simp, grind =]
theorem lcpTestVec_apply {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (j : Fin (s + 1)) :
    lcpTestVec A j =
      if Even j.1 then (A.submatrix (0 : Fin (s + 1)).succAbove j.succAbove).det else 0 := rfl

/-- Complementary odd-indexed cofactor vector `z^A = (0, A^{0,1}, 0, A^{0,3}, ...)`. -/
def lcpTestVecOdd : {r : ℕ} → Matrix (Fin r) (Fin r) ℝ → (Fin r → ℝ)
  | 0, _ => Fin.elim0
  | _ + 1, A => lcpTestVecOddRow A 0

theorem lcpTestVecOdd_def {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) :
    lcpTestVecOdd A = lcpTestVecOddRow A 0 := rfl

@[simp, grind =]
theorem lcpTestVecOdd_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : lcpTestVecOdd A = Fin.elim0 := rfl

@[simp, grind =]
theorem lcpTestVecOdd_apply {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (j : Fin (s + 1)) :
    lcpTestVecOdd A j =
      if Odd j.1 then (A.submatrix (0 : Fin (s + 1)).succAbove j.succAbove).det else 0 := rfl

/-- For even `i`, `lcpTestVecRow A i - lcpTestVecOddRow A i = A.adjugate *ᵥ Pi.single i 1`. -/
theorem lcpTestVecRow_sub_lcpTestVecOddRow {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    {i : Fin (s + 1)} (hi : Even i.1) :
    lcpTestVecRow A i - lcpTestVecOddRow A i = A.adjugate *ᵥ Pi.single i 1 := by
  ext j
  simp only [Pi.sub_apply, lcpTestVecRow_apply, lcpTestVecOddRow_apply, mulVec_single,
    Pi.smul_apply, smul_eq_mul, col_apply, op_smul_eq_smul, adjugate_fin_succ_eq_det_submatrix]
  rw [pow_add, hi.neg_one_pow, one_mul]
  rcases Nat.even_or_odd j.1 with hj | hj
  · rw [ite_eq_left hj, ite_eq_right (Nat.not_odd_iff_even.mpr hj), sub_zero, hj.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hj), ite_eq_left hj, zero_sub, hj.neg_one_pow]; ring

/-- The difference `lcpTestVec A - lcpTestVecOdd A` equals the zeroth column of `A.adjugate`. -/
theorem lcpTestVec_sub_lcpTestVecOdd {s : ℕ} (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) :
    lcpTestVec A - lcpTestVecOdd A = A.adjugate *ᵥ Pi.single 0 1 :=
  lcpTestVecRow_sub_lcpTestVecOddRow A Even.zero

/-- Single-vector LCP test right-hand side `q^A := -(A *ᵥ x^A)`. -/
def lcpTestRHS {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Fin r → ℝ := -(A *ᵥ lcpTestVec A)

theorem lcpTestRHS_def {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    lcpTestRHS A = -(A *ᵥ lcpTestVec A) := rfl

@[simp, grind =]
theorem lcpTestRHS_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    lcpTestRHS A i = -(A *ᵥ lcpTestVec A) i := rfl

/-- Alternating positive-zero pattern `(+, 0, +, 0, ...)` (`0`-based: `> 0` even, `= 0` odd). -/
def HasAltPosZeroPattern {r : ℕ} (z : Fin r → ℝ) : Prop :=
  ∀ j : Fin r, if Even j.1 then 0 < z j else z j = 0

theorem hasAltPosZeroPattern_def {r : ℕ} (z : Fin r → ℝ) :
    HasAltPosZeroPattern z ↔ ∀ j : Fin r, if Even j.1 then 0 < z j else z j = 0 := Iff.rfl

@[simp, grind =]
theorem hasAltPosZeroPattern_iff {r : ℕ} {z : Fin r → ℝ} :
    HasAltPosZeroPattern z ↔ ∀ j : Fin r, if Even j.1 then 0 < z j else z j = 0 := Iff.rfl

/-- Alternating zero-positive pattern `(0, +, 0, +, ...)` (`0`-based: `= 0` even, `> 0` odd). -/
def HasAltZeroPosPattern {r : ℕ} (z : Fin r → ℝ) : Prop :=
  ∀ j : Fin r, if Even j.1 then z j = 0 else 0 < z j

theorem hasAltZeroPosPattern_def {r : ℕ} (z : Fin r → ℝ) :
    HasAltZeroPosPattern z ↔ ∀ j : Fin r, if Even j.1 then z j = 0 else 0 < z j := Iff.rfl

@[simp, grind =]
theorem hasAltZeroPosPattern_iff {r : ℕ} {z : Fin r → ℝ} :
    HasAltZeroPosPattern z ↔ ∀ j : Fin r, if Even j.1 then z j = 0 else 0 < z j := Iff.rfl

/-- The set `Q_A` of right-hand sides `q : Fin r → ℝ` for which `LCP(A, q)` has a solution. -/
def lcpFeasibleRHS {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Set (Fin r → ℝ) :=
  {q | ∃ x, Complementarity.IsLCPSolution A q x}

theorem lcpFeasibleRHS_def {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    lcpFeasibleRHS A = {q | ∃ x, Complementarity.IsLCPSolution A q x} := rfl

@[simp, grind =]
theorem mem_lcpFeasibleRHS_iff {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} {q : Fin r → ℝ} :
    q ∈ lcpFeasibleRHS A ↔ ∃ x, Complementarity.IsLCPSolution A q x := Iff.rfl

/-- A solution `x` of `LCP(A, q)` is **nondegenerate** if `x i ≠ (A *ᵥ x + q) i` for all `i`. -/
def IsNondegenerateLCPSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q x : Fin n → ℝ) : Prop :=
  Complementarity.IsLCPSolution A q x ∧ ∀ i, x i ≠ (A *ᵥ x + q) i

theorem isNondegenerateLCPSolution_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q x : Fin n → ℝ) :
    IsNondegenerateLCPSolution A q x ↔
      Complementarity.IsLCPSolution A q x ∧ ∀ i, x i ≠ (A *ᵥ x + q) i := Iff.rfl

@[simp, grind =]
theorem isNondegenerateLCPSolution_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q x : Fin n → ℝ} :
    IsNondegenerateLCPSolution A q x ↔
      Complementarity.IsLCPSolution A q x ∧ ∀ i, x i ≠ (A *ᵥ x + q) i := Iff.rfl

/-- An LCP solution `x` is nondegenerate iff `x` and `A *ᵥ x + q` have complementary supports. -/
theorem isNondegenerateLCPSolution_iff_compl_support {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q x : Fin n → ℝ} (hx : Complementarity.IsLCPSolution A q x) :
    IsNondegenerateLCPSolution A q x ↔ ∀ i, x i ≠ 0 ↔ (A *ᵥ x + q) i = 0 := by
  rw [Complementarity.isLCPSolution_iff] at hx; rcases hx with ⟨hx_nn, hy_nn, hcomp⟩
  refine ⟨fun h i ↦ ⟨fun hxi ↦ (mul_eq_zero.mp (hcomp i)).resolve_left hxi,
      fun hyi hxi ↦ h.2 i (hxi.trans hyi.symm)⟩,
    fun h ↦ ⟨Complementarity.isLCPSolution_iff.mpr ⟨hx_nn, hy_nn, hcomp⟩, fun i heq ↦ ?_⟩⟩
  by_cases hxi : x i = 0
  · exact ((h i).mpr (hxi ▸ heq.symm)) hxi
  · exact hxi (heq.trans ((h i).mp hxi))

/-- `q : Fin n → ℝ` is **nondegenerate** w.r.t. `A` if every solution of `LCP(A, q)` is. -/
def IsNondegenerateLCPVector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ x, Complementarity.IsLCPSolution A q x → ∀ i, x i ≠ (A *ᵥ x + q) i

theorem isNondegenerateLCPVector_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    IsNondegenerateLCPVector A q ↔
      ∀ x, Complementarity.IsLCPSolution A q x → ∀ i, x i ≠ (A *ᵥ x + q) i := Iff.rfl

@[simp, grind =]
theorem isNondegenerateLCPVector_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} :
    IsNondegenerateLCPVector A q ↔
      ∀ x, Complementarity.IsLCPSolution A q x → ∀ i, x i ≠ (A *ᵥ x + q) i := Iff.rfl

/-- `c : ℤ → ℝ` is a **`TP_k` Pólya frequency sequence** if every `r × r` minor `(c (m i - n j))`
(`1 ≤ r ≤ k`, `StrictMono m`, `StrictMono n`) is strictly positive. -/
def IsPolyaFreqSeqOfOrder (k : ℕ) (c : ℤ → ℝ) : Prop :=
  ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃m n : Fin r → ℤ⦄, StrictMono m → StrictMono n →
    0 < (Matrix.of fun i j ↦ c (m i - n j)).det

theorem isPolyaFreqSeqOfOrder_def (k : ℕ) (c : ℤ → ℝ) :
    IsPolyaFreqSeqOfOrder k c ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃m n : Fin r → ℤ⦄, StrictMono m → StrictMono n →
        0 < (Matrix.of fun i j ↦ c (m i - n j)).det := Iff.rfl

@[simp, grind =]
theorem isPolyaFreqSeqOfOrder_iff {k : ℕ} {c : ℤ → ℝ} :
    IsPolyaFreqSeqOfOrder k c ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃m n : Fin r → ℤ⦄, StrictMono m → StrictMono n →
        0 < (Matrix.of fun i j ↦ c (m i - n j)).det := Iff.rfl

/-- Concrete `TP_2` Pólya frequency sequence `n ↦ (1 / 2 : ℝ) ^ (n.natAbs ^ 2)`. -/
theorem isPolyaFreqSeqOfOrder_two_halfPow :
    IsPolyaFreqSeqOfOrder 2 fun n : ℤ ↦ (1 / 2 : ℝ) ^ (n.natAbs ^ 2) := by
  intro r hr1 hr2 m n hm hn
  interval_cases r
  · rw [det_fin_one, of_apply]; positivity
  · rw [det_fin_two, of_apply, of_apply, of_apply, of_apply, ← pow_add, ← pow_add]
    refine sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) ?_)
    have hm01 : m 0 < m 1 := hm (by decide)
    have hn01 : n 0 < n 1 := hn (by decide)
    zify; simp only [sq_abs]; nlinarith

end Definitions

/-! ### 2. Shared helpers for sign splitting, weighted cofactor LCPs, and `Fin 3` checks -/

section Helpers

private lemma altSignOrthant_posPart_negPart_patterns {r : ℕ} {x : Fin r → ℝ}
    (hx : x ∈ altSignOrthant r) :
    let xp : Fin r → ℝ := fun i ↦ max (x i) 0
    let xm : Fin r → ℝ := fun i ↦ max (-x i) 0
    (HasAltPosZeroPattern xp ∧ HasAltZeroPosPattern xm) ∨
      (HasAltPosZeroPattern xm ∧ HasAltZeroPosPattern xp) := by
  intro xp xm
  have hpar : (∀ j : Fin r, if Even j.1 then 0 < x j else x j < 0) ∨
      (∀ j : Fin r, if Even j.1 then x j < 0 else 0 < x j) := by
    cases r with
    | zero => exact Or.inl fun j ↦ Fin.elim0 j
    | succ s =>
      have hstep : ∀ k (hk : k < s + 1),
          (0 < x 0 → if Even k then 0 < x ⟨k, hk⟩ else x ⟨k, hk⟩ < 0) ∧
          (x 0 < 0 → if Even k then x ⟨k, hk⟩ < 0 else 0 < x ⟨k, hk⟩) := by
        intro k; induction k with
        | zero => intro _; exact ⟨fun h ↦ by simpa using h, fun h ↦ by simpa using h⟩
        | succ k ih =>
          intro hk; have ⟨ihp, ihn⟩ := ih (Nat.lt_of_succ_lt hk)
          have hmul : x ⟨k, Nat.lt_of_succ_lt hk⟩ * x ⟨k + 1, hk⟩ < 0 := hx.2 _ _ rfl
          have hneg : ∀ {a b : ℝ}, a * b < 0 → 0 < a → b < 0 := fun hab ha ↦
            by by_contra h; push Not at h; linarith [mul_nonneg ha.le h]
          have hpos : ∀ {a b : ℝ}, a * b < 0 → a < 0 → 0 < b := fun hab ha ↦
            by by_contra h; push Not at h; linarith [mul_nonneg_of_nonpos_of_nonpos ha.le h]
          by_cases he : Even k
          · have ho : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr he.add_one
            exact ⟨fun h0 ↦ by simpa [ho] using hneg hmul (by simpa [he] using ihp h0),
              fun h0 ↦ by simpa [ho] using hpos hmul (by simpa [he] using ihn h0)⟩
          · have he' : Even (k + 1) := Nat.even_add_one.mpr he
            exact ⟨fun h0 ↦ by simpa [he'] using hpos hmul (by simpa [he] using ihp h0),
              fun h0 ↦ by simpa [he'] using hneg hmul (by simpa [he] using ihn h0)⟩
      rcases lt_or_gt_of_ne (hx.1 0) with hneg | hpos
      · exact Or.inr fun j ↦ (hstep j.1 j.2).2 hneg
      · exact Or.inl fun j ↦ (hstep j.1 j.2).1 hpos
  rcases hpar with h | h
  · refine Or.inl ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> have hj := h j <;>
      by_cases he : Even j.1 <;> simp only [he, ↓reduceIte] at hj ⊢
    · simp [xp, max_eq_left hj.le, hj]
    · simp [xp, max_eq_right hj.le]
    · simp [xm, max_eq_right (neg_nonpos.mpr hj.le)]
    · simp [xm, max_eq_left (neg_nonneg.mpr hj.le), hj]
  · refine Or.inr ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> have hj := h j <;>
      by_cases he : Even j.1 <;> simp only [he, ↓reduceIte] at hj ⊢
    · simp [xm, max_eq_left (neg_nonneg.mpr hj.le), hj]
    · simp [xm, max_eq_right (neg_nonpos.mpr hj.le)]
    · simp [xp, max_eq_right hj.le]
    · simp [xp, max_eq_left hj.le, hj]

private lemma posPart_sub_negPart {r : ℕ} (v : Fin r → ℝ) :
    (fun i ↦ max (v i) 0) - (fun i ↦ max (-v i) 0) = v := funext fun i ↦ by
  simp only [Pi.sub_apply]
  rcases le_total (v i) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
  · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring

private lemma signSplit_lcp {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) {x : Fin r → ℝ}
    (hrev : ∀ i, x i * (B *ᵥ x) i ≤ 0) :
    let xp : Fin r → ℝ := fun i ↦ max (x i) 0
    let xm : Fin r → ℝ := fun i ↦ max (-x i) 0
    let vp : Fin r → ℝ := fun i ↦ max ((B *ᵥ x) i) 0
    let vm : Fin r → ℝ := fun i ↦ max (-(B *ᵥ x) i) 0
    let q : Fin r → ℝ := vp - B *ᵥ xp
    B *ᵥ xp + q = vp ∧ B *ᵥ xm + q = vm ∧
      Complementarity.IsLCPSolution B q xp ∧ Complementarity.IsLCPSolution B q xm := by
  intro xp xm vp vm q
  have hx_split : xp - xm = x := posPart_sub_negPart x
  have hv_split : vp - vm = B *ᵥ x := posPart_sub_negPart (B *ᵥ x)
  have hBp : B *ᵥ xp + q = vp := by ext i; simp [q]
  have hBm : B *ᵥ xm + q = vm := by
    have hsub : B *ᵥ xm - B *ᵥ xp = -(B *ᵥ x) := by
      rw [← mulVec_sub, show xm - xp = -x by rw [← hx_split]; abel, mulVec_neg]
    ext i; have h1 := congrFun hsub i; have h2 := congrFun hv_split i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, q] at h1 h2 ⊢; linarith
  refine ⟨hBp, hBm, ?_, ?_⟩
  · rw [Complementarity.isLCPSolution_iff, hBp]
    refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun i ↦ ?_⟩
    rcases le_or_gt (x i) 0 with hle | hgt
    · simp [xp, max_eq_right hle]
    · dsimp only [vp]; rw [max_eq_right (nonpos_of_mul_nonpos_right (hrev i) hgt), mul_zero]
  · rw [Complementarity.isLCPSolution_iff, hBm]
    refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun i ↦ ?_⟩
    rcases le_or_gt (-x i) 0 with hle | hgt
    · simp [xm, max_eq_right hle]
    · have hvi : 0 ≤ (B *ᵥ x) i := by
        by_contra hneg
        linarith [mul_pos_of_neg_of_neg (by linarith : x i < 0) (not_le.mp hneg), hrev i]
      dsimp only [vm]; rw [max_eq_right (neg_nonpos.mpr hvi), mul_zero]

private lemma weighted_lcpTest_sub {s : ℕ} (B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    {w : Fin (s + 1) → ℝ} (hw_even : ∀ i, ¬ Even i.1 → w i = 0) :
    B *ᵥ (∑ i : Fin (s + 1), w i • lcpTestVecRow B i) -
      B *ᵥ (∑ i : Fin (s + 1), w i • lcpTestVecOddRow B i) = B.det • w := by
  have hdiff : (∑ i : Fin (s + 1), w i • lcpTestVecRow B i) -
      (∑ i : Fin (s + 1), w i • lcpTestVecOddRow B i) =
      ∑ i : Fin (s + 1), w i • (lcpTestVecRow B i - lcpTestVecOddRow B i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  rw [← mulVec_sub, hdiff, mulVec_sum]
  have hterm : ∑ i : Fin (s + 1), B *ᵥ (w i • (lcpTestVecRow B i - lcpTestVecOddRow B i)) =
      ∑ i : Fin (s + 1), w i • (B.det • Pi.single i (1 : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [mulVec_smul]
      by_cases hi : Even i.1
      · rw [lcpTestVecRow_sub_lcpTestVecOddRow B hi, mulVec_mulVec, mul_adjugate,
          smul_mulVec, one_mulVec]
      · rw [hw_even i hi, zero_smul, zero_smul]
  rw [hterm]; ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [mul_comm]

private lemma weighted_lcpTest_solutions_of_det_nonpos {s : ℕ}
    {B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hmin : ∀ i j : Fin (s + 1), 0 ≤ (B.submatrix i.succAbove j.succAbove).det)
    (hdet : B.det ≤ 0) {w : Fin (s + 1) → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_even : ∀ i, ¬ Even i.1 → w i = 0) :
    let xw := ∑ i : Fin (s + 1), w i • lcpTestVecRow B i
    let zw := ∑ i : Fin (s + 1), w i • lcpTestVecOddRow B i
    Complementarity.IsLCPSolution B (-(B *ᵥ xw)) xw ∧
      Complementarity.IsLCPSolution B (-(B *ᵥ xw)) zw := by
  intro xw zw
  have hy_eq : B *ᵥ zw + -(B *ᵥ xw) = -(B.det • w) := by
    ext j; have hj := congrFun (weighted_lcpTest_sub B hw_even) j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    linarith
  refine ⟨Complementarity.isLCPSolution_iff.mpr ⟨fun j ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩,
    ?_⟩
  · simp only [xw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lcpTestVecRow_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (by split_ifs <;> simp [hmin i j])
  · rw [Complementarity.isLCPSolution_iff, hy_eq]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp only [zw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lcpTestVecOddRow_apply]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (by split_ifs <;> simp [hmin i j])
    · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_nonneg]
      exact mul_nonpos_of_nonpos_of_nonneg hdet (hw_nn j)
    · by_cases hj : Even j.1
      · have hzw0 : zw j = 0 := by
          simp only [zw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lcpTestVecOddRow_apply,
            Nat.not_odd_iff_even.mpr hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [hzw0, zero_mul]
      · simp [hw_even j hj]

private def finThreeMat (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂ | 1, 0 => a₁₀ | 1, 1 => a₁₁
  | 1, 2 => a₁₂ | 2, 0 => a₂₀ | 2, 1 => a₂₁ | _, _ => a₂₂

private lemma isTotallyNonneg_finThree_of {a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ}
    (h1 : 0 ≤ a₀₀ ∧ 0 ≤ a₀₁ ∧ 0 ≤ a₀₂ ∧ 0 ≤ a₁₀ ∧ 0 ≤ a₁₁ ∧ 0 ≤ a₁₂ ∧
      0 ≤ a₂₀ ∧ 0 ≤ a₂₁ ∧ 0 ≤ a₂₂)
    (h2 : 0 ≤ a₀₀ * a₁₁ - a₀₁ * a₁₀ ∧ 0 ≤ a₀₀ * a₁₂ - a₀₂ * a₁₀ ∧ 0 ≤ a₀₁ * a₁₂ - a₀₂ * a₁₁ ∧
      0 ≤ a₀₀ * a₂₁ - a₀₁ * a₂₀ ∧ 0 ≤ a₀₀ * a₂₂ - a₀₂ * a₂₀ ∧ 0 ≤ a₀₁ * a₂₂ - a₀₂ * a₂₁ ∧
      0 ≤ a₁₀ * a₂₁ - a₁₁ * a₂₀ ∧ 0 ≤ a₁₀ * a₂₂ - a₁₂ * a₂₀ ∧ 0 ≤ a₁₁ * a₂₂ - a₁₂ * a₂₁)
    (h3 : 0 ≤ a₀₀ * a₁₁ * a₂₂ - a₀₀ * a₁₂ * a₂₁ - a₀₁ * a₁₀ * a₂₂ +
      a₀₁ * a₁₂ * a₂₀ + a₀₂ * a₁₀ * a₂₁ - a₀₂ * a₁₁ * a₂₀) :
    (finThreeMat a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hk : k ≤ 3 := by simpa using Fintype.card_le_of_injective rows hrows.injective
  interval_cases k
  · simp [det_isEmpty]
  · rw [det_fin_one, submatrix_apply]; generalize rows 0 = i; generalize cols 0 = j
    fin_cases i <;> fin_cases j <;> simp only [finThreeMat, of_apply] <;> tauto
  · rw [det_fin_two]
    have hr : rows 0 < rows 1 := hrows (by decide : (0 : Fin 2) < 1)
    have hc : cols 0 < cols 1 := hcols (by decide : (0 : Fin 2) < 1)
    simp only [submatrix_apply]
    generalize rows 0 = r0 at hr ⊢; generalize rows 1 = r1 at hr ⊢
    generalize cols 0 = c0 at hc ⊢; generalize cols 1 = c1 at hc ⊢
    fin_cases r0 <;> fin_cases r1 <;> (try exact absurd hr (by decide))
    all_goals fin_cases c0 <;> fin_cases c1 <;> (try exact absurd hc (by decide))
    all_goals simp only [finThreeMat, of_apply]; tauto
  · have hrid : rows = id := by
      have h01 : (rows 0).1 < (rows 1).1 := hrows (by decide)
      have h12 : (rows 1).1 < (rows 2).1 := hrows (by decide)
      ext i; fin_cases i <;> simp <;> omega
    have hcid : cols = id := by
      have h01 : (cols 0).1 < (cols 1).1 := hcols (by decide)
      have h12 : (cols 1).1 < (cols 2).1 := hcols (by decide)
      ext i; fin_cases i <;> simp <;> omega
    rw [hrid, hcid, submatrix_id_id, det_fin_three]; simpa [finThreeMat] using h3

private lemma finThreeMat_mulVec_apply (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ)
    (z : Fin 3 → ℝ) :
    finThreeMat a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ *ᵥ z =
      ![a₀₀ * z 0 + a₀₁ * z 1 + a₀₂ * z 2,
        a₁₀ * z 0 + a₁₁ * z 1 + a₁₂ * z 2,
        a₂₀ * z 0 + a₂₁ * z 1 + a₂₂ * z 2] := by
  ext i; fin_cases i <;> simp [finThreeMat, mulVec, dotProduct, Fin.sum_univ_three]

end Helpers

/-! ### 3. LCP characterizations of `TP_k` and `TP_k` Pólya frequency sequences -/

section TotalPositivityLCP

/-- **LCP characterization of `TP_k`**: for `1 ≤ k` and `A : Matrix (Fin m) (Fin n) ℝ`, the
following are equivalent: (1) `A.IsTotallyPositiveOfOrder k`; (2) every `r × r` submatrix
(`1 ≤ r ≤ k`) admits a unique LCP solution for all `q`; (3) every contiguous `r × r` submatrix
(`1 ≤ r ≤ k`) admits a unique LCP solution for all `q < 0`; (4) no contiguous `r × r` submatrix
(`2 ≤ r ≤ k`) has both `(+, 0, +, ...)` and `(0, +, 0, ...)` solutions for some `q < 0`, and every
`1 × 1` submatrix has an LCP solution for some `q < 0`. -/
theorem isTotallyPositiveOfOrder_tfae_lcp {m n k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    List.TFAE [
      A.IsTotallyPositiveOfOrder k,
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
        StrictMono rows → StrictMono cols → ∀ q : Fin r → ℝ,
          ∃! x, Complementarity.IsLCPSolution (A.submatrix rows cols) q x,
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        ∀ q : Fin r → ℝ, (∀ i, q i < 0) →
          ∃! x, Complementarity.IsLCPSolution (A.contiguousSubmatrix r hi hj) q x,
      (∀ ⦃r : ℕ⦄, 2 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        ∀ q : Fin r → ℝ, (∀ i, q i < 0) →
          ¬ ∃ z₁ z₂,
              Complementarity.IsLCPSolution (A.contiguousSubmatrix r hi hj) q z₁ ∧
              Complementarity.IsLCPSolution (A.contiguousSubmatrix r hi hj) q z₂ ∧
              HasAltPosZeroPattern z₁ ∧ HasAltZeroPosPattern z₂) ∧
      (∀ (i : Fin m) (j : Fin n),
        ∃ q : Fin 1 → ℝ, (∀ t, q t < 0) ∧
          ∃ x, Complementarity.IsLCPSolution (Matrix.of fun (_ _ : Fin 1) ↦ A i j) q x)
    ] := by
  tfae_have 1 → 2 := fun hA r _ hrk rows cols hrows hcols q ↦ by
    have hTP : (A.submatrix rows cols).IsTotallyPositive :=
      (isTotallyPositive_iff_ofOrder (A.submatrix rows cols) le_rfl).mpr
        ((hA.submatrix hrows hcols).mono (by simpa using hrk))
    exact hTP.isPMatrix.existsUnique_isLCPSolution q
  tfae_have 2 → 3 := fun h r hr1 hrk i₀ j₀ hi hj q _ ↦ by
    rw [contiguousSubmatrix_def]
    exact h hr1 hrk (fun a b hab ↦ by change i₀ + a.1 < i₀ + b.1; omega)
      (fun a b hab ↦ by change j₀ + a.1 < j₀ + b.1; omega) q
  tfae_have 3 → 4 := fun h ↦
    ⟨fun r hr2 hrk i₀ j₀ hi hj q hq ⟨z₁, z₂, hz₁, hz₂, hp₁, hp₂⟩ ↦ by
      have heq := congrFun ((h (by omega) hrk hi hj q hq).unique hz₁ hz₂) ⟨0, by omega⟩
      have hpos : 0 < z₁ ⟨0, by omega⟩ := by simpa using hp₁ ⟨0, by omega⟩
      have hzero : z₂ ⟨0, by omega⟩ = 0 := by simpa using hp₂ ⟨0, by omega⟩
      linarith,
    fun i j ↦ by
      have hi : i.1 + 1 ≤ m := by omega
      have hj : j.1 + 1 ≤ n := by omega
      have hmat : A.contiguousSubmatrix 1 hi hj = Matrix.of fun (_ _ : Fin 1) ↦ A i j := by
        ext a b; fin_cases a; fin_cases b; simp [contiguousSubmatrix_apply]
      obtain ⟨x, hx, _⟩ := h le_rfl hk hi hj (fun _ ↦ -1) (fun _ ↦ by norm_num)
      exact ⟨fun _ ↦ -1, fun _ ↦ by norm_num, x, hmat ▸ hx⟩⟩
  tfae_have 4 → 1 := fun ⟨hge2, h1⟩ ↦ by
    have hpos_entry : ∀ (i : Fin m) (j : Fin n), 0 < A i j := fun i j ↦ by
      by_contra hle; push Not at hle
      obtain ⟨q, hq, x, hx⟩ := h1 i j; rw [Complementarity.isLCPSolution_iff] at hx
      have hrow := hx.2.1 0
      simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_one, of_apply] at hrow
      linarith [mul_nonpos_of_nonpos_of_nonneg hle (hx.1 0), hq 0]
    refine ((isTotallyPositiveOfOrder_tfae_signNonReversal k A).out 3 1).mp ?_
    intro r hr1 hrk i₀ j₀ hi hj x hx _
    let B := A.contiguousSubmatrix r hi hj
    have hB_pos : ∀ a b, 0 < B a b := fun a b ↦ hpos_entry _ _
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · refine ⟨0, ?_⟩; simp only [mulVec, dotProduct, Fin.sum_univ_one]
      rw [show x 0 * (B 0 0 * x 0) = B 0 0 * (x 0 * x 0) by ring]
      exact mul_pos (hB_pos 0 0) (mul_self_pos.mpr (hx.1 0))
    · by_contra hno; push Not at hno
      have hsplit := signSplit_lcp B hno
      let xp : Fin r → ℝ := fun i ↦ max (x i) 0; let xm : Fin r → ℝ := fun i ↦ max (-x i) 0
      let q : Fin r → ℝ := (fun i ↦ max ((B *ᵥ x) i) 0) - B *ᵥ xp
      have h01 : x ⟨0, by omega⟩ * x ⟨1, by omega⟩ < 0 := hx.2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
      have hmul_pos : ∀ (u : Fin r → ℝ), (∀ t, 0 ≤ u t) → (∃ j, 0 < u j) →
          ∀ i, 0 < (B *ᵥ u) i := fun u hu ⟨j, hj⟩ i ↦ by
        simp only [mulVec, dotProduct]
        exact lt_of_lt_of_le (mul_pos (hB_pos i j) hj)
          (Finset.single_le_sum (fun t _ ↦ mul_nonneg (hB_pos i t).le (hu t)) (Finset.mem_univ j))
      have hBxp_pos : ∀ i, 0 < (B *ᵥ xp) i := hmul_pos xp (fun _ ↦ le_max_right _ _) (by
        rcases lt_or_gt_of_ne (hx.1 ⟨0, by omega⟩) with h0 | h0
        · refine ⟨⟨1, by omega⟩, by simp [xp, show 0 < x ⟨1, by omega⟩ by
            by_contra hle; push Not at hle; linarith [mul_nonneg_of_nonpos_of_nonpos h0.le hle]]⟩
        · exact ⟨⟨0, by omega⟩, by simp [xp, h0]⟩)
      have hBxm_pos : ∀ i, 0 < (B *ᵥ xm) i := hmul_pos xm (fun _ ↦ le_max_right _ _) (by
        rcases lt_or_gt_of_ne (hx.1 ⟨0, by omega⟩) with h0 | h0
        · exact ⟨⟨0, by omega⟩, by simp [xm, h0]⟩
        · refine ⟨⟨1, by omega⟩, by simp [xm, show x ⟨1, by omega⟩ < 0 by
            by_contra hge; push Not at hge; linarith [mul_nonneg h0.le hge]]⟩)
      have hq_neg : ∀ i, q i < 0 := fun i ↦ by
        rcases le_total ((B *ᵥ x) i) 0 with hv | hv
        · have hi := congrFun hsplit.1 i
          simp only [Pi.add_apply, max_eq_right hv] at hi; linarith [hBxp_pos i]
        · have hi := congrFun hsplit.2.1 i
          simp only [Pi.add_apply, max_eq_right (neg_nonpos.mpr hv)] at hi; linarith [hBxm_pos i]
      rcases altSignOrthant_posPart_negPart_patterns hx with ⟨hp, hm⟩ | ⟨hm, hp⟩
      · exact hge2 hr2 hrk hi hj q hq_neg ⟨xp, xm, hsplit.2.2.1, hsplit.2.2.2, hp, hm⟩
      · exact hge2 hr2 hrk hi hj q hq_neg ⟨xm, xp, hsplit.2.2.2, hsplit.2.2.1, hm, hp⟩
  tfae_finish

/-- **LCP characterization of `TP_k` Pólya frequency sequences**: `c : ℤ → ℝ` is a `TP_k` Pólya
frequency sequence iff for every `1 ≤ r ≤ k`, `l : ℤ`, and strictly negative `q : Fin r → ℝ`, the
Toeplitz LCP with matrix `(c (l + i - j))` has a unique solution. -/
theorem isPolyaFreqSeqOfOrder_iff_lcp (k : ℕ) (c : ℤ → ℝ) :
    IsPolyaFreqSeqOfOrder k c ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ (l : ℤ) (q : Fin r → ℝ), (∀ i, q i < 0) →
        ∃! x : Fin r → ℝ,
          (∀ i, 0 ≤ x i) ∧
          (∀ i, 0 ≤ (∑ j : Fin r, c (l + (i.1 : ℤ) - (j.1 : ℤ)) * x j) + q i) ∧
          (∀ i, x i * ((∑ j : Fin r, c (l + (i.1 : ℤ) - (j.1 : ℤ)) * x j) + q i) = 0) := by
  constructor
  · intro hc r hr1 hrk l q _
    let T : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ c (l + (i.1 : ℤ) - (j.1 : ℤ))
    have hTP : T.IsTotallyPositive := fun s rows cols hrows hcols ↦ by
      cases s with
      | zero => simp [det_isEmpty]
      | succ s =>
        have hsr : s + 1 ≤ r := by simpa using Fintype.card_le_of_injective rows hrows.injective
        have hsub : T.submatrix rows cols = Matrix.of fun i j ↦
            c ((l + ((rows i).1 : ℤ)) - ((cols j).1 : ℤ)) := by ext i j; simp [T, add_sub_assoc]
        rw [hsub]; exact hc (Nat.succ_pos s) (hsr.trans hrk)
          (fun a b hab ↦ by have hlt : (rows a).1 < (rows b).1 := hrows hab; omega)
          (fun a b hab ↦ by have hlt : (cols a).1 < (cols b).1 := hcols hab; omega)
    simpa [Complementarity.isLCPSolution_iff, T, mulVec, dotProduct] using
      hTP.isPMatrix.existsUnique_isLCPSolution q
  · intro hlcp r hr1 hrk m n hm hn
    let a : ℤ := m ⟨0, by omega⟩; let b : ℤ := m ⟨r - 1, by omega⟩
    let u : ℤ := n ⟨0, by omega⟩; let v : ℤ := n ⟨r - 1, by omega⟩
    have hm_b : ∀ i : Fin r, a ≤ m i ∧ m i ≤ b := fun i ↦
      ⟨hm.monotone (show (⟨0, by omega⟩ : Fin r) ≤ i by change 0 ≤ i.1; omega),
        hm.monotone (show i ≤ ⟨r - 1, by omega⟩ by change i.1 ≤ r - 1; omega)⟩
    have hn_b : ∀ j : Fin r, u ≤ n j ∧ n j ≤ v := fun j ↦
      ⟨hn.monotone (show (⟨0, by omega⟩ : Fin r) ≤ j by change 0 ≤ j.1; omega),
        hn.monotone (show j ≤ ⟨r - 1, by omega⟩ by change j.1 ≤ r - 1; omega)⟩
    let A : Matrix (Fin ((b - a).toNat + 1)) (Fin ((v - u).toNat + 1)) ℝ :=
      Matrix.of fun p q ↦ c ((a + (p.1 : ℤ)) - (u + (q.1 : ℤ)))
    have hA_tp : A.IsTotallyPositiveOfOrder k := by
      refine ((isTotallyPositiveOfOrder_tfae_lcp (hr1.trans hrk) A).out 3 1).mp ?_
      intro s hs1 hsk i₀ j₀ hi hj q hq
      have hmat : A.contiguousSubmatrix s hi hj =
          Matrix.of fun p t ↦ c ((a + (i₀ : ℤ) - u - (j₀ : ℤ)) + (p.1 : ℤ) - (t.1 : ℤ)) := by
        ext p t; simp only [contiguousSubmatrix_apply, A, of_apply, Nat.cast_add]; congr 1; ring
      rw [hmat]; simpa [Complementarity.isLCPSolution_iff, mulVec, dotProduct] using
        hlcp hs1 hsk (a + (i₀ : ℤ) - u - (j₀ : ℤ)) q hq
    let rows : Fin r → Fin ((b - a).toNat + 1) :=
      fun i ↦ ⟨(m i - a).toNat, by have := hm_b i; omega⟩
    let cols : Fin r → Fin ((v - u).toNat + 1) :=
      fun j ↦ ⟨(n j - u).toNat, by have := hn_b j; omega⟩
    have hsub : A.submatrix rows cols = Matrix.of fun i j ↦ c (m i - n j) := by
      ext i j; have hi := hm_b i; have hj := hn_b j
      simp only [submatrix_apply, A, rows, cols, of_apply]; congr 1; omega
    rw [← hsub]
    exact hA_tp hrk
      (fun i j hij ↦ by
        have := hm_b i; have := hm_b j; have := hm hij
        change (m i - a).toNat < (m j - a).toNat; omega)
      (fun i j hij ↦ by
        have := hn_b i; have := hn_b j; have := hn hij
        change (n i - u).toNat < (n j - u).toNat; omega)

/-- **Weighted single-vector LCP characterization of `TP_k`**: `A : Matrix (Fin m) (Fin n) ℝ` is
`TP_k` iff for every contiguous `(s + 1) × (s + 1)` submatrix `B` (`s + 1 ≤ k`) and nonnegative
even-supported weight vector `w` with some positive even weight,
`xw = ∑ i, w i • lcpTestVecRow B i` is the unique solution of `LCP(B, -(B *ᵥ xw))`. -/
theorem isTotallyPositiveOfOrder_iff_singleVector_lcp_weighted {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (w : ∀ (s : ℕ) (i₀ j₀ : ℕ), i₀ + (s + 1) ≤ m → j₀ + (s + 1) ≤ n → Fin (s + 1) → ℝ)
    (hw_nn : ∀ s i₀ j₀ hi hj i, 0 ≤ w s i₀ j₀ hi hj i)
    (hw_even : ∀ s i₀ j₀ hi hj i, ¬ Even i.1 → w s i₀ j₀ hi hj i = 0)
    (hw_pos : ∀ s i₀ j₀ hi hj, ∃ i, Even i.1 ∧ 0 < w s i₀ j₀ hi hj i) :
    A.IsTotallyPositiveOfOrder k ↔
      ∀ ⦃s : ℕ⦄, s + 1 ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + (s + 1) ≤ m) (hj : j₀ + (s + 1) ≤ n),
        let B := A.contiguousSubmatrix (s + 1) hi hj
        let xw := ∑ i : Fin (s + 1), w s i₀ j₀ hi hj i • lcpTestVecRow B i
        Complementarity.IsLCPSolution B (-(B *ᵥ xw)) xw ∧
          ∀ z, Complementarity.IsLCPSolution B (-(B *ᵥ xw)) z → z = xw := by
  constructor
  · intro hA s hsk i₀ j₀ hi hj; dsimp only
    let B := A.contiguousSubmatrix (s + 1) hi hj
    let xw := ∑ i : Fin (s + 1), w s i₀ j₀ hi hj i • lcpTestVecRow B i
    have hB_TP : B.IsTotallyPositive := (isTotallyPositive_iff_ofOrder B le_rfl).mpr (by
      dsimp only [B]; rw [contiguousSubmatrix_def]
      exact (hA.submatrix (fun a b hab ↦ by change i₀ + a.1 < i₀ + b.1; omega)
        (fun a b hab ↦ by change j₀ + a.1 < j₀ + b.1; omega)).mono (by simpa using hsk))
    have hsol : Complementarity.IsLCPSolution B (-(B *ᵥ xw)) xw :=
      Complementarity.isLCPSolution_iff.mpr ⟨fun j ↦ by
        simp only [xw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lcpTestVecRow_apply]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn s i₀ j₀ hi hj i) (by
          split_ifs
          · exact (hB_TP (Fin.strictMono_succAbove i) (Fin.strictMono_succAbove j)).le
          · exact le_rfl),
        fun _ ↦ by simp, fun _ ↦ by simp⟩
    exact ⟨hsol, fun z hz ↦
      (hB_TP.isPMatrix.existsUnique_isLCPSolution (-(B *ᵥ xw))).unique hz hsol⟩
  · intro h; rw [isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder]
    have hrec : ∀ t : ℕ, t ≤ k → A.HasPosContiguousMinorsOfOrder t := by
      intro t; induction t with
      | zero =>
        intro _ j hj _ _ _ _; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0; simp [det_isEmpty]
      | succ s ih =>
        intro hsk j hjs i₀ j₀ hi hj
        rcases lt_or_eq_of_le hjs with hlt | rfl
        · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hi hj
        · have hTPs : A.IsTotallyPositiveOfOrder s :=
            (isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder s A).mpr
              (ih (Nat.le_of_succ_le hsk))
          let B := A.contiguousSubmatrix (s + 1) hi hj
          have hmin_pos : ∀ i j : Fin (s + 1), 0 < (B.submatrix i.succAbove j.succAbove).det := by
            have hB_TPs : B.IsTotallyPositiveOfOrder s := by
              dsimp only [B]; rw [contiguousSubmatrix_def]
              exact hTPs.submatrix (fun a b hab ↦ by change i₀ + a.1 < i₀ + b.1; omega)
                (fun a b hab ↦ by change j₀ + a.1 < j₀ + b.1; omega)
            exact fun i j ↦ hB_TPs le_rfl (Fin.strictMono_succAbove i) (Fin.strictMono_succAbove j)
          by_contra hle; push Not at hle
          have hsols := weighted_lcpTest_solutions_of_det_nonpos
            (fun i j ↦ (hmin_pos i j).le) hle (hw_nn s i₀ j₀ hi hj) (hw_even s i₀ j₀ hi hj)
          have h0 := congrFun ((h hsk hi hj).2 _ hsols.2) 0
          have hzw0 : (∑ i : Fin (s + 1), w s i₀ j₀ hi hj i • lcpTestVecOddRow B i) 0 = 0 := by
            simp [Finset.sum_apply, lcpTestVecOddRow_apply]
          obtain ⟨i₁, _, hi₁_pos⟩ := hw_pos s i₀ j₀ hi hj
          have hxw0 : 0 < (∑ i : Fin (s + 1), w s i₀ j₀ hi hj i • lcpTestVecRow B i) 0 := by
            rw [Finset.sum_apply]
            refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦ ?_) (Finset.mem_univ i₁))
            · simpa [lcpTestVecRow_apply] using mul_pos hi₁_pos (hmin_pos i₁ 0)
            · simpa [lcpTestVecRow_apply] using
                mul_nonneg (hw_nn s i₀ j₀ hi hj i) (hmin_pos i 0).le
          linarith
    exact hrec k le_rfl

/-- **Single-vector LCP characterization of `TP_k`**: `A : Matrix (Fin m) (Fin n) ℝ` is `TP_k` iff
for every contiguous `r × r` submatrix `B` (`1 ≤ r ≤ k`), `lcpTestVec B` is the unique solution
of `LCP(B, lcpTestRHS B)`. -/
theorem isTotallyPositiveOfOrder_iff_singleVector_lcp {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A.IsTotallyPositiveOfOrder k ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        Complementarity.IsLCPSolution (A.contiguousSubmatrix r hi hj)
          (lcpTestRHS (A.contiguousSubmatrix r hi hj))
          (lcpTestVec (A.contiguousSubmatrix r hi hj)) ∧
        ∀ z, Complementarity.IsLCPSolution (A.contiguousSubmatrix r hi hj)
          (lcpTestRHS (A.contiguousSubmatrix r hi hj)) z →
          z = lcpTestVec (A.contiguousSubmatrix r hi hj) := by
  let w : ∀ (s : ℕ) (i₀ j₀ : ℕ), i₀ + (s + 1) ≤ m → j₀ + (s + 1) ≤ n → Fin (s + 1) → ℝ :=
    fun _ _ _ _ _ ↦ Pi.single 0 1
  rw [isTotallyPositiveOfOrder_iff_singleVector_lcp_weighted k A w
    (fun _ _ _ _ _ i ↦ by dsimp only [w]; by_cases hi0 : i = 0 <;> simp [hi0])
    (fun _ _ _ _ _ i hi ↦ by
      have hne : i ≠ 0 := fun h0 ↦ hi (by simp [h0]); simp [w, hne])
    (fun _ _ _ _ _ ↦ ⟨0, Even.zero, by simp [w]⟩)]
  have hsum : ∀ (s : ℕ) (B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ),
      (∑ i : Fin (s + 1), (Pi.single 0 (1 : ℝ) : Fin (s + 1) → ℝ) i • lcpTestVecRow B i) =
        lcpTestVec B := fun s B ↦ by
    rw [Finset.sum_eq_single (0 : Fin (s + 1)) (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]; simp [lcpTestVec_def]
  exact ⟨fun h r hr1 hrk i₀ j₀ hi hj ↦ by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simpa [w, hsum, lcpTestRHS_def] using h hrk hi hj,
    fun h s hsk i₀ j₀ hi hj ↦
      by simpa [w, hsum, lcpTestRHS_def] using h (Nat.succ_pos s) hsk hi hj⟩

end TotalPositivityLCP

/-! ### 4. Totally nonnegative matrices and the LCP -/

section TotallyNonnegLCP

/-- `A = [[0, 1], [0, 0]]` is totally nonnegative yet `LCP(A, ![0, -1])` has no solution. -/
theorem exists_isTotallyNonneg_lcp_noSolution_finTwo :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ),
      A.IsTotallyNonneg ∧ q ∉ lcpFeasibleRHS A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let q : Fin 2 → ℝ := ![0, -1]
  refine ⟨A, q, fun k rows cols hrows hcols ↦ ?_, ?_⟩
  · have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective rows hrows.injective
    interval_cases k
    · simp [det_isEmpty]
    · rw [det_fin_one]; dsimp [A]; split_ifs <;> norm_num
    · have hrid : rows = id := by
        have hlt : (rows 0).1 < (rows 1).1 := hrows (by decide)
        ext i; fin_cases i <;> simp <;> omega
      have hcid : cols = id := by
        have hlt : (cols 0).1 < (cols 1).1 := hcols (by decide)
        ext i; fin_cases i <;> simp <;> omega
      rw [hrid, hcid, submatrix_id_id, det_fin_two]; norm_num [A]
  · rintro ⟨x, hx⟩; rw [Complementarity.isLCPSolution_iff] at hx
    have h1 := hx.2.1 1; simp [A, q, mulVec, dotProduct] at h1; linarith

/-- For entrywise nonnegative `A : Matrix (Fin n) (Fin n) ℝ`, `lcpFeasibleRHS A = Set.univ` iff
every diagonal entry of `A` is strictly positive. -/
theorem lcpFeasibleRHS_eq_univ_iff_diag_pos_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : lcpFeasibleRHS A = Set.univ ↔ ∀ i, 0 < A i i := by
  rw [← isQMatrix_iff_diag_pos_of_nonneg hA, isQMatrix_iff, Set.eq_univ_iff_forall]; rfl

/-- **Sufficient LCP condition for `TN_k`**: `A : Matrix (Fin m) (Fin n) ℝ` is `TN_k` if every
`r × r` submatrix (`2 ≤ r ≤ k`) maps complementary-pattern solutions for nonpositive `q` to the
same image, and every `1 × 1` submatrix maps any two solutions for a given `q` to the same image. -/
theorem isTotallyNonnegOfOrder_of_lcp_mulVec_eq {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hge2 : ∀ ⦃r : ℕ⦄, 2 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
      StrictMono rows → StrictMono cols → ∀ q ∈ lcpFeasibleRHS (A.submatrix rows cols),
        (∀ i, q i ≤ 0) → ∀ z₁ z₂,
          Complementarity.IsLCPSolution (A.submatrix rows cols) q z₁ →
          Complementarity.IsLCPSolution (A.submatrix rows cols) q z₂ →
          HasAltPosZeroPattern z₁ → HasAltZeroPosPattern z₂ →
          (A.submatrix rows cols) *ᵥ z₁ = (A.submatrix rows cols) *ᵥ z₂)
    (h1 : ∀ (i : Fin m) (j : Fin n),
      ∀ q ∈ lcpFeasibleRHS (Matrix.of fun (_ _ : Fin 1) ↦ A i j), ∀ z₁ z₂,
        Complementarity.IsLCPSolution (Matrix.of fun (_ _ : Fin 1) ↦ A i j) q z₁ →
        Complementarity.IsLCPSolution (Matrix.of fun (_ _ : Fin 1) ↦ A i j) q z₂ →
        (Matrix.of fun (_ _ : Fin 1) ↦ A i j) *ᵥ z₁ =
          (Matrix.of fun (_ _ : Fin 1) ↦ A i j) *ᵥ z₂) :
    A.IsTotallyNonnegOfOrder k := by
  have hA_nn : ∀ (i : Fin m) (j : Fin n), 0 ≤ A i j := fun i j ↦ by
    by_contra hneg; push Not at hneg
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ A i j
    let q : Fin 1 → ℝ := fun _ ↦ -A i j
    have hz₁ : Complementarity.IsLCPSolution A₁ q (fun _ ↦ 1) :=
      Complementarity.isLCPSolution_iff.mpr ⟨fun _ ↦ zero_le_one,
        fun t ↦ by fin_cases t; simp [A₁, q, mulVec, dotProduct],
        fun t ↦ by fin_cases t; simp [A₁, q, mulVec, dotProduct]⟩
    have hz₂ : Complementarity.IsLCPSolution A₁ q (fun _ ↦ 0) :=
      Complementarity.isLCPSolution_iff.mpr ⟨fun _ ↦ le_rfl,
        fun t ↦ by fin_cases t; simp [A₁, q, mulVec, dotProduct, hneg.le], fun _ ↦ by simp⟩
    have heq := congrFun (h1 i j q ⟨_, hz₁⟩ _ _ hz₁ hz₂) 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, of_apply, mul_one, mul_zero] at heq; linarith
  refine ((isTotallyNonnegOfOrder_tfae_nonStrictSignNonReversal k A).out 3 1).mp ?_
  intro r hr1 hrk rows cols hrows hcols x hx _
  let B := A.submatrix rows cols; have hB_nn : ∀ a b, 0 ≤ B a b := fun a b ↦ hA_nn _ _
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · refine ⟨0, hx.1 0, ?_⟩; simp only [mulVec, dotProduct, Fin.sum_univ_one]
    rw [show x 0 * (B 0 0 * x 0) = B 0 0 * (x 0 * x 0) by ring]
    exact mul_nonneg (hB_nn 0 0) (mul_self_nonneg _)
  · by_contra hno; push Not at hno
    have hrev : ∀ i, x i * (B *ᵥ x) i < 0 := fun i ↦ hno i (hx.1 i)
    have hsplit := signSplit_lcp B fun i ↦ (hrev i).le
    let xp : Fin r → ℝ := fun i ↦ max (x i) 0; let xm : Fin r → ℝ := fun i ↦ max (-x i) 0
    let vp : Fin r → ℝ := fun i ↦ max ((B *ᵥ x) i) 0
    let vm : Fin r → ℝ := fun i ↦ max (-(B *ᵥ x) i) 0
    let q : Fin r → ℝ := vp - B *ᵥ xp
    have hq_np : ∀ i, q i ≤ 0 := fun i ↦ by
      have hnn : ∀ u : Fin r → ℝ, (∀ t, 0 ≤ u t) → 0 ≤ (B *ᵥ u) i := fun u hu ↦ by
        simp only [mulVec, dotProduct]
        exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hB_nn i t) (hu t)
      rcases le_total ((B *ᵥ x) i) 0 with hv | hv
      · have hi := congrFun hsplit.1 i; simp only [Pi.add_apply, max_eq_right hv] at hi
        linarith [hnn xp fun _ ↦ le_max_right _ _]
      · have hi := congrFun hsplit.2.1 i
        simp only [Pi.add_apply, max_eq_right (neg_nonpos.mpr hv)] at hi
        linarith [hnn xm fun _ ↦ le_max_right _ _]
    have hB_eq : B *ᵥ xp = B *ᵥ xm := by
      rcases altSignOrthant_posPart_negPart_patterns hx with ⟨hp, hm⟩ | ⟨hm, hp⟩
      · exact hge2 hr2 hrk hrows hcols q ⟨xp, hsplit.2.2.1⟩ hq_np xp xm
          hsplit.2.2.1 hsplit.2.2.2 hp hm
      · exact (hge2 hr2 hrk hrows hcols q ⟨xm, hsplit.2.2.2⟩ hq_np xm xp
          hsplit.2.2.2 hsplit.2.2.1 hm hp).symm
    have hv0 : B *ᵥ x = 0 := by
      have hBp : B *ᵥ xp + q = vp := hsplit.1; have hBm : B *ᵥ xm + q = vm := hsplit.2.1
      have hsub : vp - vm = B *ᵥ x := posPart_sub_negPart (B *ᵥ x)
      rw [← hsub, ← hBp, ← hBm, hB_eq, sub_self]
    have h0 := hrev ⟨0, by omega⟩; rw [hv0, Pi.zero_apply, mul_zero] at h0; exact lt_irrefl 0 h0

/-- Counterexample showing the converse of
`Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_of_lcp_mulVec_eq` fails:
`A = [[2, 1, 1], [2, 1, 1], [1, 1, 1]]` is `TN`, `q = ![-3, -3, -2] ≤ 0`, and `z₁ = ![1, 0, 1]`,
`z₂ = ![0, 3, 0]` solve `LCP(A, q)` with complementary patterns yet `A *ᵥ z₁ ≠ A *ᵥ z₂`. -/
theorem tnlcp_converse_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (q z₁ z₂ : Fin 3 → ℝ),
      A.IsTotallyNonneg ∧ (∀ i, q i ≤ 0) ∧
      Complementarity.IsLCPSolution A q z₁ ∧ Complementarity.IsLCPSolution A q z₂ ∧
      HasAltPosZeroPattern z₁ ∧ HasAltZeroPosPattern z₂ ∧ A *ᵥ z₁ ≠ A *ᵥ z₂ := by
  let A := finThreeMat 2 1 1 2 1 1 1 1 1
  let q : Fin 3 → ℝ := ![-3, -3, -2]
  let z₁ : Fin 3 → ℝ := ![1, 0, 1]; let z₂ : Fin 3 → ℝ := ![0, 3, 0]
  have hAz₁ : A *ᵥ z₁ = ![3, 3, 2] := by
    rw [finThreeMat_mulVec_apply]; ext i; fin_cases i <;> norm_num [z₁]
  have hAz₂ : A *ᵥ z₂ = ![3, 3, 3] := by
    rw [finThreeMat_mulVec_apply]; ext i; fin_cases i <;> norm_num [z₂]
  refine ⟨A, q, z₁, z₂, isTotallyNonneg_finThree_of (by norm_num) (by norm_num) (by norm_num),
    fun i ↦ by fin_cases i <;> norm_num [q], ?_, ?_, fun j ↦ by fin_cases j <;> simp [z₁],
    fun j ↦ by fin_cases j <;> simp [z₂], fun heq ↦ by
      rw [hAz₁, hAz₂] at heq; have h2 := congrFun heq 2; norm_num at h2⟩
  · rw [Complementarity.isLCPSolution_iff, hAz₁]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [z₁], fun i ↦ by fin_cases i <;> norm_num [q],
      fun i ↦ by fin_cases i <;> norm_num [z₁, q]⟩
  · rw [Complementarity.isLCPSolution_iff, hAz₂]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [z₂], fun i ↦ by fin_cases i <;> norm_num [q],
      fun i ↦ by fin_cases i <;> norm_num [z₂, q]⟩

/-- **Single-vector sufficient LCP condition for `TN_k`**: `A : Matrix (Fin m) (Fin n) ℝ` is `TN_k`
if for every `r × r` submatrix `B` (`1 ≤ r ≤ k`), any two solutions `z₁, z₂` of
`LCP(B, lcpTestRHS B)` satisfy `B *ᵥ z₁ = B *ᵥ z₂`. -/
theorem isTotallyNonnegOfOrder_of_singleVector_lcp_mulVec_eq {m n : ℕ} (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → Fin m⦄ ⦃cols : Fin r → Fin n⦄,
      StrictMono rows → StrictMono cols → ∀ z₁ z₂,
        Complementarity.IsLCPSolution (A.submatrix rows cols)
          (lcpTestRHS (A.submatrix rows cols)) z₁ →
        Complementarity.IsLCPSolution (A.submatrix rows cols)
          (lcpTestRHS (A.submatrix rows cols)) z₂ →
        (A.submatrix rows cols) *ᵥ z₁ = (A.submatrix rows cols) *ᵥ z₂) :
    A.IsTotallyNonnegOfOrder k := by
  have hrec : ∀ t : ℕ, t ≤ k → A.IsTotallyNonnegOfOrder t := by
    intro t; induction t with
    | zero =>
      intro _ j hj _ _ _ _; have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; simp [det_isEmpty]
    | succ s ih =>
      intro hsk j hjs rows cols hrows hcols
      rcases lt_or_eq_of_le hjs with hlt | rfl
      · exact ih (Nat.le_of_succ_le hsk) (Nat.lt_succ_iff.mp hlt) hrows hcols
      · let B := A.submatrix rows cols
        have hmin : ∀ i j : Fin (s + 1), 0 ≤ (B.submatrix i.succAbove j.succAbove).det :=
          fun i j ↦ (ih (Nat.le_of_succ_le hsk)).submatrix hrows hcols le_rfl
            (Fin.strictMono_succAbove i) (Fin.strictMono_succAbove j)
        by_contra hneg; push Not at hneg
        let w : Fin (s + 1) → ℝ := Pi.single 0 1
        have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; by_cases hi0 : i = 0 <;> simp [hi0]
        have hw_even : ∀ i, ¬ Even i.1 → w i = 0 := fun i hi ↦ by
          have hne : i ≠ 0 := fun h0 ↦ hi (by simp [h0]); simp [w, hne]
        have hsols := weighted_lcpTest_solutions_of_det_nonpos hmin hneg.le hw_nn hw_even
        have hsumx : (∑ i : Fin (s + 1), w i • lcpTestVecRow B i) = lcpTestVec B := by
          rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [w, Pi.single_eq_of_ne hi])
            (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]; simp [w, lcpTestVec_def]
        have hsumz : (∑ i : Fin (s + 1), w i • lcpTestVecOddRow B i) = lcpTestVecOdd B := by
          rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [w, Pi.single_eq_of_ne hi])
            (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]; simp [w, lcpTestVecOdd_def]
        rw [hsumx, hsumz] at hsols
        have heq := h (Nat.succ_pos s) hsk hrows hcols _ _ hsols.1 hsols.2
        have hsub := weighted_lcpTest_sub B hw_even
        rw [hsumx, hsumz, heq, sub_self] at hsub
        have h0 := congrFun hsub 0
        simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, w, Pi.single_eq_same, mul_one] at h0
        linarith
  exact hrec k le_rfl

/-- Counterexample showing the converse of
`Papers.arxiv_2103_05624.isTotallyNonnegOfOrder_of_singleVector_lcp_mulVec_eq` fails:
`A = [[0, 0, 0], [2, 2, 1], [1, 1, 1]]` is `TN`, `z₁ = ![1, 0, 0]` and `z₂ = ![2, 0, 0]` both
solve `LCP(A, lcpTestRHS A)`, yet `A *ᵥ z₁ ≠ A *ᵥ z₂`. -/
theorem tnlcp1_converse_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (z₁ z₂ : Fin 3 → ℝ),
      A.IsTotallyNonneg ∧
      Complementarity.IsLCPSolution A (lcpTestRHS A) z₁ ∧
      Complementarity.IsLCPSolution A (lcpTestRHS A) z₂ ∧ A *ᵥ z₁ ≠ A *ᵥ z₂ := by
  let A := finThreeMat 0 0 0 2 2 1 1 1 1
  let z₁ : Fin 3 → ℝ := ![1, 0, 0]; let z₂ : Fin 3 → ℝ := ![2, 0, 0]
  have hxA : lcpTestVec A = z₁ := by
    ext j; fin_cases j
    · simp only [lcpTestVec_apply, Even.zero, ↓reduceIte, det_fin_two, submatrix_apply,
        Fin.succAbove, z₁]; norm_num [A, finThreeMat]
    · simp [lcpTestVec_apply, z₁]
    · simp only [lcpTestVec_apply, show Even 2 from ⟨1, rfl⟩, ↓reduceIte, det_fin_two,
        submatrix_apply, Fin.succAbove, z₁]; norm_num [A, finThreeMat]
  have hAz₁ : A *ᵥ z₁ = ![0, 2, 1] := by
    rw [finThreeMat_mulVec_apply]; ext i; fin_cases i <;> norm_num [z₁]
  have hAz₂ : A *ᵥ z₂ = ![0, 4, 2] := by
    rw [finThreeMat_mulVec_apply]; ext i; fin_cases i <;> norm_num [z₂]
  have hqA : lcpTestRHS A = ![0, -2, -1] := by
    ext i; rw [lcpTestRHS_apply, hxA, hAz₁]; fin_cases i <;> norm_num
  refine ⟨A, z₁, z₂, isTotallyNonneg_finThree_of (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, fun heq ↦ by rw [hAz₁, hAz₂] at heq; have h1 := congrFun heq 1; norm_num at h1⟩
  · rw [Complementarity.isLCPSolution_iff, hqA, hAz₁]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [z₁], fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [z₁]⟩
  · rw [Complementarity.isLCPSolution_iff, hqA, hAz₂]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [z₂], fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [z₂]⟩

/-- Every nonsingular square totally nonnegative real matrix yields a unique solution to
`LCP(A, q)` for every `q : Fin n → ℝ`. -/
theorem existsUnique_isLCPSolution_of_isTotallyNonneg_det_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) (q : Fin n → ℝ) :
    ∃! x : Fin n → ℝ, Complementarity.IsLCPSolution A q x :=
  (hA.isPMatrix_of_det_ne_zero hdet).existsUnique_isLCPSolution q

/-- Partial converse for nondegenerate right-hand sides: if `A : Matrix (Fin n) (Fin n) ℝ` is `TN`
and `q` is nondegenerate w.r.t. `A`, then any complementary-pattern solutions `z₁, z₂` of
`LCP(A, q)` satisfy `A *ᵥ z₁ = A *ᵥ z₂`. -/
theorem mulVec_eq_of_isTotallyNonneg_isNondegenerateLCPVector {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTotallyNonneg) {q : Fin n → ℝ}
    (hq : IsNondegenerateLCPVector A q) {z₁ z₂ : Fin n → ℝ}
    (hz₁ : Complementarity.IsLCPSolution A q z₁) (hz₂ : Complementarity.IsLCPSolution A q z₂)
    (hp₁ : HasAltPosZeroPattern z₁) (hp₂ : HasAltZeroPosPattern z₂) : A *ᵥ z₁ = A *ᵥ z₂ := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ s =>
    exfalso
    have hns : A.HasNonStrictSignNonReversalOn Set.univ := by
      have hTFAE := ((isTotallyNonnegOfOrder_tfae_nonStrictSignNonReversal (s + 1) A).out 1 2).mp
        (((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA).ofOrder (s + 1))
      simpa [submatrix_id_id] using hTFAE (Nat.succ_pos s) le_rfl strictMono_id strictMono_id
    let z : Fin (s + 1) → ℝ := z₁ - z₂
    have hcomp₁ := (isNondegenerateLCPSolution_iff_compl_support hz₁).mp ⟨hz₁, hq z₁ hz₁⟩
    have hcomp₂ := (isNondegenerateLCPSolution_iff_compl_support hz₂).mp ⟨hz₂, hq z₂ hz₂⟩
    have hrev : ∀ i : Fin (s + 1), z i * (A *ᵥ z) i < 0 := fun i ↦ by
      rw [show (A *ᵥ z) i = (A *ᵥ z₁ + q) i - (A *ᵥ z₂ + q) i by simp [z, mulVec_sub]]
      by_cases hi : Even i.1
      · have hz₁p : 0 < z₁ i := by simpa [hi] using hp₁ i
        have hz₂0 : z₂ i = 0 := by simpa [hi] using hp₂ i
        have hy₁0 : (A *ᵥ z₁ + q) i = 0 := (hcomp₁ i).mp hz₁p.ne'
        have hy₂p : 0 < (A *ᵥ z₂ + q) i := lt_of_le_of_ne
          ((Complementarity.isLCPSolution_iff.mp hz₂).2.1 i)
          (Ne.symm fun hy0 ↦ (hcomp₂ i).mpr hy0 hz₂0)
        simp only [z, Pi.sub_apply, hz₂0, sub_zero, hy₁0, zero_sub]
        exact mul_neg_of_pos_of_neg hz₁p (neg_lt_zero.mpr hy₂p)
      · have hz₁0 : z₁ i = 0 := by simpa [hi] using hp₁ i
        have hz₂p : 0 < z₂ i := by simpa [hi] using hp₂ i
        have hy₁p : 0 < (A *ᵥ z₁ + q) i := lt_of_le_of_ne
          ((Complementarity.isLCPSolution_iff.mp hz₁).2.1 i)
          (Ne.symm fun hy0 ↦ (hcomp₁ i).mpr hy0 hz₁0)
        have hy₂0 : (A *ᵥ z₂ + q) i = 0 := (hcomp₂ i).mp hz₂p.ne'
        simp only [z, Pi.sub_apply, hz₁0, zero_sub, hy₂0, sub_zero]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hz₂p) hy₁p
    obtain ⟨i, _, hi_nn⟩ := hns z (Set.mem_univ z) fun h0 ↦ by
      have h00 := hrev 0; rw [h0, Pi.zero_apply, zero_mul] at h00; exact lt_irrefl 0 h00
    exact (not_lt_of_ge hi_nn) (hrev i)

private lemma exists_linearIndependent_support_mulVec_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℝ) :
    ∃ x : Fin n → ℝ, A *ᵥ x = A *ᵥ z ∧ (∀ j, x j ≠ 0 → 0 < x j * z j) ∧
      LinearIndependent ℝ (fun j : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) ↦ Aᵀ j.1) := by
  classical
  have hstrong : ∀ N : ℕ, ∀ x : Fin n → ℝ,
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ N →
      ∃ x' : Fin n → ℝ, A *ᵥ x' = A *ᵥ x ∧ (∀ j, x' j ≠ 0 → 0 < x' j * x j) ∧
        LinearIndependent ℝ (fun j : (Finset.univ.filter fun i : Fin n ↦ x' i ≠ 0) ↦ Aᵀ j.1) := by
    intro N; induction N with
    | zero =>
      intro x hxN
      have hx0 : x = 0 := by
        ext i; by_contra hne
        have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
        omega
      refine ⟨x, rfl, fun j hj ↦ mul_self_pos.mpr hj, Fintype.linearIndependent_iff.mpr fun _ _ j ↦
        False.elim (by simpa [hx0] using j.2)⟩
    | succ N ih =>
      intro x hxN
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
      by_cases hli : LinearIndependent ℝ (fun j : S ↦ Aᵀ j.1)
      · exact ⟨x, rfl, fun j hj ↦ mul_self_pos.mpr hj, hli⟩
      · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
        obtain ⟨c, hc_sum, j₁, hj₁⟩ := hli
        let v : Fin n → ℝ := fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0
        have hAv : A *ᵥ v = 0 := by
          ext i; have hi := congrFun hc_sum i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply,
            Pi.zero_apply] at hi
          simp only [mulVec, dotProduct, Pi.zero_apply]
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [v, hj]),
            ← Finset.sum_coe_sort S]
          convert hi using 1
          exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.2, mul_comm]
        let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ v j ≠ 0
        have hTS : T ⊆ S := fun j hj ↦ by
          by_contra hjS; have hmem := (Finset.mem_filter.mp hj).2; simp [v, hjS] at hmem
        obtain ⟨j₀, hj₀T, hj₀_min⟩ := Finset.exists_min_image T (fun j ↦ |x j| / |v j|)
          ⟨j₁.1, by simp [T, v, j₁.2, hj₁]⟩
        let t : ℝ := x j₀ / v j₀; let x₁ : Fin n → ℝ := x - t • v
        have hAx₁ : A *ᵥ x₁ = A *ᵥ x := by
          rw [show x₁ = x - t • v from rfl, mulVec_sub, mulVec_smul, hAv, smul_zero, sub_zero]
        have hx₁_j₀ : x₁ j₀ = 0 := by
          simp [x₁, t, div_mul_cancel₀ _ (Finset.mem_filter.mp hj₀T).2]
        have hx₁_sign : ∀ j, x₁ j ≠ 0 → 0 < x₁ j * x j := fun j hj₁ ↦ by
          by_cases hvj : v j = 0
          · have hxj : x₁ j = x j := by simp [x₁, hvj]
            rw [hxj]; exact mul_self_pos.mpr (hxj ▸ hj₁)
          · have hjT : j ∈ T := by simp [T, hvj]
            have habs : |t * v j| ≤ |x j| := by
              rw [abs_mul]
              exact (le_div_iff₀ (abs_pos.mpr hvj)).mp (by simpa [t, abs_div] using hj₀_min j hjT)
            have hnn : 0 ≤ x₁ j * x j := by
              have hprod : (t * v j) * x j ≤ x j * x j := calc
                (t * v j) * x j ≤ |(t * v j) * x j| := le_abs_self _
                _ = |t * v j| * |x j| := abs_mul _ _
                _ ≤ |x j| * |x j| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
                _ = x j * x j := abs_mul_abs_self _
              have hexp : x₁ j * x j = x j * x j - (t * v j) * x j := by
                simp only [x₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
              linarith
            exact lt_of_le_of_ne hnn
              (Ne.symm (mul_ne_zero hj₁ (Finset.mem_filter.mp (hTS hjT)).2))
        let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ 0
        have hS₁S : S₁ ⊂ S := by
          rw [Finset.ssubset_iff_of_subset fun j hj ↦ by
            have hpos := hx₁_sign j (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 ↦ by
              rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos⟩]
          exact ⟨j₀, hTS hj₀T, by simp [S₁, hx₁_j₀]⟩
        obtain ⟨x', hAx', hx'_sign, hx'_li⟩ :=
          ih x₁ (Nat.le_of_lt_succ ((Finset.card_lt_card hS₁S).trans_le hxN))
        refine ⟨x', hAx'.trans hAx₁, fun j hj' ↦ ?_, hx'_li⟩
        have h1 : 0 < x' j * x₁ j := hx'_sign j hj'
        have hx₁_ne : x₁ j ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
        have hprod : 0 < (x' j * x j) * (x₁ j * x₁ j) := by
          have := mul_pos h1 (hx₁_sign j hx₁_ne); linarith
        exact pos_of_mul_pos_left hprod (mul_self_nonneg (x₁ j))
  exact hstrong (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card z le_rfl

/-- **Partial converse under column-basis principal nonsingularity**: if
`A : Matrix (Fin n) (Fin n) ℝ` is `TN` and every column-space basis indexes an invertible
principal submatrix, then for every `q : Fin n → ℝ` any two solutions `z₁, z₂` of `LCP(A, q)`
satisfy `A *ᵥ z₁ = A *ᵥ z₂`. -/
theorem mulVec_eq_of_isTotallyNonneg_colBasis_principalMinor_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsTotallyNonneg)
    (hcol : ∀ s : Finset (Fin n),
      LinearIndependent ℝ (fun j : s ↦ Aᵀ j.1) →
      Submodule.span ℝ (Set.range fun j : s ↦ Aᵀ j.1) = Submodule.span ℝ (Set.range Aᵀ) →
      A.principalMinor s ≠ 0)
    {q z₁ z₂ : Fin n → ℝ}
    (hz₁ : Complementarity.IsLCPSolution A q z₁) (hz₂ : Complementarity.IsLCPSolution A q z₂) :
    A *ᵥ z₁ = A *ᵥ z₂ := by
  classical
  by_contra hne
  let z : Fin n → ℝ := z₁ - z₂; let y₁ : Fin n → ℝ := A *ᵥ z₁ + q
  let y₂ : Fin n → ℝ := A *ᵥ z₂ + q; let y : Fin n → ℝ := y₁ - y₂
  have hAz : A *ᵥ z = y := by ext i; simp [z, y, y₁, y₂, mulVec_sub]
  have hy_ne : y ≠ 0 := fun h0 ↦ hne (by
    ext i; have hi := congrFun h0 i
    simp only [y, y₁, y₂, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi; linarith)
  have hzy : ∀ i, z i * y i ≤ 0 := fun i ↦ by
    rw [Complementarity.isLCPSolution_iff] at hz₁ hz₂
    have hexp : z i * y i = z₁ i * y₁ i + z₂ i * y₂ i - (z₁ i * y₂ i + z₂ i * y₁ i) := by
      simp only [z, y, y₁, y₂, Pi.sub_apply]; ring
    rw [hexp, hz₁.2.2 i, hz₂.2.2 i, add_zero, zero_sub, neg_nonpos]
    exact add_nonneg (mul_nonneg (hz₁.1 i) (hz₂.2.1 i)) (mul_nonneg (hz₂.1 i) (hz₁.2.1 i))
  obtain ⟨x, hAx, hx_sign, hx_li⟩ := exists_linearIndependent_support_mulVec_eq A z
  rw [hAz] at hAx
  let Sx : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  have hSx_ne : Sx.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hx0 : x = 0 := by
      ext i; by_contra hi
      have hmem : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at hmem; exact Finset.notMem_empty i hmem
    rw [hx0, mulVec_zero] at hAx; exact hy_ne hAx.symm
  obtain ⟨b, -, hSx_sub, hspan_sub, hb_li⟩ :=
    exists_linearIndepOn_extension (K := ℝ) (v := Aᵀ) (s := (Sx : Set (Fin n)))
      (t := Set.univ) hx_li (Set.subset_univ _)
  let B : Finset (Fin n) := b.toFinset
  have hSxB : Sx ⊆ B := fun j hj ↦ Set.mem_toFinset.mpr (hSx_sub hj)
  have hB_li : LinearIndependent ℝ (fun j : B ↦ Aᵀ j.1) :=
    hb_li.comp (fun j : B ↦ (⟨j.1, Set.mem_toFinset.mp j.2⟩ : b))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun u : b ↦ u.1) h))
  have hB_span : Submodule.span ℝ (Set.range fun j : B ↦ Aᵀ j.1) =
      Submodule.span ℝ (Set.range Aᵀ) := by
    refine le_antisymm (Submodule.span_mono fun _ ⟨j, hj⟩ ↦ ⟨j.1, hj⟩) (Submodule.span_le.mpr ?_)
    have himg : Aᵀ '' b = Set.range fun j : B ↦ Aᵀ j.1 :=
      Set.ext fun v ↦ ⟨fun ⟨a, ha, hv⟩ ↦ ⟨⟨a, Set.mem_toFinset.mpr ha⟩, hv⟩,
        fun ⟨j, hv⟩ ↦ ⟨j.1, Set.mem_toFinset.mp j.2, hv⟩⟩
    rintro _ ⟨k, rfl⟩; rw [← himg]; exact hspan_sub ⟨k, Set.mem_univ k, rfl⟩
  let eB : Fin B.card ≃ B := (B.orderIsoOfFin rfl).toEquiv
  let A_B_fin : Matrix (Fin B.card) (Fin B.card) ℝ :=
    A.submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)
  have hAB_TN : A_B_fin.IsTotallyNonneg := (isTotallyNonnegRect_iff_isTotallyNonneg A_B_fin).mp
    (((isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA).submatrix
      (B.orderEmbOfFin rfl).strictMono (B.orderEmbOfFin rfl).strictMono)
  have hAB_det : A_B_fin.det ≠ 0 := by
    have hdet_eq : A.principalMinor B = A_B_fin.det := by
      rw [principalMinor_def, ← det_submatrix_equiv_self eB
        (A.submatrix (Subtype.val : B → Fin n) Subtype.val), submatrix_submatrix]; rfl
    rw [← hdet_eq]; exact hcol B hB_li hB_span
  have hAB_P : (A.submatrix (Subtype.val : B → Fin n) Subtype.val).IsPMatrix :=
    (isPMatrix_submatrix_equiv_iff eB).mp (hAB_TN.isPMatrix_of_det_ne_zero hAB_det)
  have hASx_P : (A.submatrix (Subtype.val : Sx → Fin n) Subtype.val).IsPMatrix := by
    let inc : Sx → B := fun j ↦ ⟨j.1, hSxB j.2⟩
    have hsub := hAB_P.submatrix_injective (e := inc)
      (fun _ _ hab ↦ Subtype.ext (congrArg (fun u : B ↦ u.1) hab))
    have hmat : (A.submatrix (Subtype.val : B → Fin n) Subtype.val).submatrix inc inc =
        A.submatrix (Subtype.val : Sx → Fin n) Subtype.val := rfl
    rwa [hmat] at hsub
  let xSx : Sx → ℝ := fun j ↦ x j.1
  have hxSx_ne : xSx ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hSx_ne; intro h0
    exact (Finset.mem_filter.mp hj₀).2 (congrFun h0 ⟨j₀, hj₀⟩)
  obtain ⟨j, hj_pos⟩ := hASx_P.exists_mul_mulVec_pos hxSx_ne
  have hmv_eq : ((A.submatrix (Subtype.val : Sx → Fin n) Subtype.val) *ᵥ xSx) j = y j.1 := by
    rw [← hAx]; simp only [mulVec, dotProduct, submatrix_apply, xSx]
    rw [Finset.sum_coe_sort Sx (fun k ↦ A j.1 k * x k)]
    exact Finset.sum_subset (Finset.subset_univ Sx) fun k _ hk ↦ by
      have hxk : x k = 0 := by simpa [Sx] using hk
      rw [hxk, mul_zero]
  rw [hmv_eq] at hj_pos
  have hprod_pos : 0 < (x j.1 * x j.1) * (z j.1 * y j.1) := by
    have := mul_pos hj_pos (hx_sign j.1 (Finset.mem_filter.mp j.2).2); linarith
  have hprod_np : (x j.1 * x j.1) * (z j.1 * y j.1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (hzy j.1)
  linarith

/-- Non-vacuity witness on `Fin 3` for
`Papers.arxiv_2103_05624.mulVec_eq_of_isTotallyNonneg_colBasis_principalMinor_ne_zero`: the
singular `TN` matrix `[[1, 1, 0], [1, 1, 0], [0, 0, 1]]` satisfies column-basis principal
nonsingularity and hence maps any two solutions of `LCP(A, q)` to the same image. -/
theorem exists_tn_det_zero_colBasis_principalMinor_ne_zero_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsTotallyNonneg ∧ A.det = 0 ∧
      (∀ s : Finset (Fin 3),
        LinearIndependent ℝ (fun j : s ↦ Aᵀ j.1) →
        Submodule.span ℝ (Set.range fun j : s ↦ Aᵀ j.1) = Submodule.span ℝ (Set.range Aᵀ) →
        A.principalMinor s ≠ 0) ∧
      (∀ (q z₁ z₂ : Fin 3 → ℝ),
        Complementarity.IsLCPSolution A q z₁ → Complementarity.IsLCPSolution A q z₂ →
        A *ᵥ z₁ = A *ᵥ z₂) := by
  let A := finThreeMat 1 1 0 1 1 0 0 0 1
  have hTN : A.IsTotallyNonneg :=
    isTotallyNonneg_finThree_of (by norm_num) (by norm_num) (by norm_num)
  have hcol : ∀ s : Finset (Fin 3),
      LinearIndependent ℝ (fun j : s ↦ Aᵀ j.1) →
      Submodule.span ℝ (Set.range fun j : s ↦ Aᵀ j.1) = Submodule.span ℝ (Set.range Aᵀ) →
      A.principalMinor s ≠ 0 := fun s hs_li hs_span ↦ by
    have hnot01 : ¬ ((0 : Fin 3) ∈ s ∧ (1 : Fin 3) ∈ s) := fun ⟨h0, h1⟩ ↦ by
      have heq : Aᵀ (0 : Fin 3) = Aᵀ (1 : Fin 3) := by
        ext i; fin_cases i <;> norm_num [A, finThreeMat]
      have hval : (0 : Fin 3) = 1 :=
        congrArg Subtype.val (hs_li.injective (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩) heq)
      exact absurd hval (by decide)
    have hcoord_span : ∀ (k : Fin 3), (∀ j ∈ s, Aᵀ j k = 0) → Aᵀ k k = 0 := fun k hzero ↦ by
      let W : Submodule ℝ (Fin 3 → ℝ) :=
        { carrier := {v | v k = 0}
          add_mem' := fun {a b} ha hb ↦ by
            have ha' : a k = 0 := ha; have hb' : b k = 0 := hb
            change (a + b) k = 0; simp [ha', hb']
          zero_mem' := rfl
          smul_mem' := fun c {a} ha ↦ by
            have ha' : a k = 0 := ha; change (c • a) k = 0; simp [ha'] }
      exact (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hzero j.1 j.2 :
        Submodule.span ℝ (Set.range fun j : s ↦ Aᵀ j.1) ≤ W)
        (by rw [hs_span]; exact Submodule.subset_span ⟨k, rfl⟩)
    have hmem2 : (2 : Fin 3) ∈ s := by
      by_contra h2
      have h0 := hcoord_span 2 fun j hj ↦ by
        have hne : j ≠ 2 := fun h ↦ h2 (h ▸ hj); fin_cases j <;> simp_all [A, finThreeMat]
      norm_num [A, finThreeMat] at h0
    have hmem01 : (0 : Fin 3) ∈ s ∨ (1 : Fin 3) ∈ s := by
      by_contra hnone; push Not at hnone
      have h0 := hcoord_span 0 fun j hj ↦ by
        fin_cases j
        · exact absurd hj hnone.1
        · exact absurd hj hnone.2
        · norm_num [A, finThreeMat]
      norm_num [A, finThreeMat] at h0
    have hpm_pair : ∀ (a : Fin 3), a < 2 →
        A.principalMinor ({a, 2} : Finset (Fin 3)) = A a a * A 2 2 - A a 2 * A 2 a := fun a ha ↦ by
      have hcard : ({a, 2} : Finset (Fin 3)).card = 2 := Finset.card_pair ha.ne
      let f : Fin 2 → Fin 3 := fun i ↦ if i = 0 then a else 2
      have hord : ⇑(({a, 2} : Finset (Fin 3)).orderEmbOfFin hcard) = f :=
        (Finset.orderEmbOfFin_unique hcard (fun i ↦ by fin_cases i <;> simp [f])
          (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f])).symm
      rw [principalMinor_def,
        ← det_submatrix_equiv_self (({a, 2} : Finset (Fin 3)).orderIsoOfFin hcard).toEquiv
          (A.submatrix (Subtype.val : ({a, 2} : Finset (Fin 3)) → Fin 3) Subtype.val),
        submatrix_submatrix]
      change (A.submatrix (({a, 2} : Finset (Fin 3)).orderEmbOfFin hcard)
        (({a, 2} : Finset (Fin 3)).orderEmbOfFin hcard)).det = _
      rw [hord, det_fin_two]; simp [f]
    rcases hmem01 with h0 | h1
    · have hs_eq : s = {0, 2} := by
        ext j; fin_cases j <;> simp [h0, hmem2, show (1 : Fin 3) ∉ s from fun h1 ↦ hnot01 ⟨h0, h1⟩]
      rw [hs_eq, hpm_pair 0 (by decide)]; norm_num [A, finThreeMat]
    · have hs_eq : s = {1, 2} := by
        ext j; fin_cases j <;> simp [h1, hmem2, show (0 : Fin 3) ∉ s from fun h0 ↦ hnot01 ⟨h0, h1⟩]
      rw [hs_eq, hpm_pair 1 (by decide)]; norm_num [A, finThreeMat]
  exact ⟨A, hTN, by rw [det_fin_three]; norm_num [A, finThreeMat], hcol,
    fun q z₁ z₂ hz₁ hz₂ ↦
      mulVec_eq_of_isTotallyNonneg_colBasis_principalMinor_ne_zero hTN hcol hz₁ hz₂⟩

/-- **Zero-insertion reduction for nonnegative LCPs**: if `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`
is entrywise nonnegative, `0 ≤ q i₀`, and `x₂` solves the reduced problem
`LCP(A.submatrix i₀.succAbove i₀.succAbove, q ∘ i₀.succAbove)`, then inserting `0` at `i₀` yields
a solution `i₀.insertNth 0 x₂` of `LCP(A, q)`. -/
theorem isLCPSolution_insertZero_of_nonneg {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {q : Fin (n + 1) → ℝ} (i₀ : Fin (n + 1)) (hq : 0 ≤ q i₀)
    {x₂ : Fin n → ℝ}
    (hx₂ : Complementarity.IsLCPSolution
      (A.submatrix i₀.succAbove i₀.succAbove) (q ∘ i₀.succAbove) x₂) :
    Complementarity.IsLCPSolution A q (i₀.insertNth 0 x₂) := by
  rw [Complementarity.isLCPSolution_iff] at hx₂ ⊢; rcases hx₂ with ⟨hx₂_nn, hy₂_nn, hcomp₂⟩
  have hmv : ∀ i : Fin (n + 1),
      (A *ᵥ i₀.insertNth 0 x₂) i = ∑ k : Fin n, A i (i₀.succAbove k) * x₂ k := fun i ↦ by
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.insertNth_apply_succAbove]
  have hmv_sub : ∀ k : Fin n, (A *ᵥ i₀.insertNth 0 x₂) (i₀.succAbove k) =
      ((A.submatrix i₀.succAbove i₀.succAbove) *ᵥ x₂) k := fun k ↦ by
    rw [hmv]; simp [mulVec, dotProduct]
  refine ⟨fun i ↦ Fin.succAboveCases i₀ (by simp) (fun k ↦ by simpa using hx₂_nn k) i,
    fun i ↦ Fin.succAboveCases i₀ (by
        rw [Pi.add_apply, hmv i₀]
        exact add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i₀ _) (hx₂_nn k)) hq)
      (fun k ↦ by rw [Pi.add_apply, hmv_sub k]; exact hy₂_nn k) i,
    fun i ↦ Fin.succAboveCases i₀ (by simp)
      (fun k ↦ by rw [Fin.insertNth_apply_succAbove, Pi.add_apply, hmv_sub k]; exact hcomp₂ k) i⟩

end TotallyNonnegLCP

end Papers.arxiv_2103_05624
