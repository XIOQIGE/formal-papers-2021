module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Gordon, Kevin Shu, "On the
   computational equivalence of co-NP refutations of a matrix being a P-matrix",
   arXiv:2110.05644, https://arxiv.org/abs/2110.05644. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05644.USOToMinor
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable rational linear algebra primitives and specifications (`arXiv:2110.05644`)

Defines the executable table, bitmask, and rational-list primitives used by the polynomial-time
reductions of `arXiv:2110.05644`, and proves their exact algebraic specifications with respect to
`Matrix (Fin n) (Fin n) ℚ`, `Finset (Fin n)`, and `Fin n → ℚ`.

## Main definitions

* `toSquareMatrix`, `finsetOfMask`, `maskOfFinset`, `vecOfList`, `listOfVec`: semantic bridges
  between encoded tables/bitmasks/lists and `Matrix (Fin n) (Fin n) ℚ`, `Finset (Fin n)`, and
  `Fin n → ℚ`.
* `principalSubtable`, `complementaryTable`, `ratDetIntSign`, `principalMinorSign`, `ratSolveVec`,
  `ratKernelVec`, `ratSumList`, `ratAbsSumList`, `ratListMulVec`, `ratSignConjugate`,
  `ratMatrixBitSize`, `nondegVecList`, `ratSchurComplementTable`, `ratSchurVecList`.

## Main results

* `principalMinorSign_pos_iff`, `principalMinorSign_eq_zero_iff`, `principalMinorSign_nonpos_iff`,
  `principalMinorSign_neg_iff`: exact sign characterization of principal minors via Bird's integer
  determinant (`Cslib.Circuits.Rational.detRows`).
* `ratSolveVec_spec_of_det_ne_zero`, `ratKernelVec_spec_of_det_eq_zero`: exact specs for
  Bareiss–Jordan linear solving and kernel vectors.
* `ratSchurComplementTable_toMatrix`, `ratSchurVecList_eq`, `nondegVecList_eq`: exact algebraic
  specs for Schur complements and the non-degenerate vector `q_j = 2^{-4(j+1)σ}`.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix Cslib.LinearAlgebra

private theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem getD_map {α β : Type*} (f : α → β) (l : List α) (d : β) {i : ℕ}
    (hi : i < l.length) :
    (l.map f).getD i d = f (l[i]'hi) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]

private theorem inv_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℚ) (e : β ≃ α) (hA : A.det ≠ 0) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  refine Matrix.inv_eq_left_inv (A := A.submatrix e e) (B := A⁻¹.submatrix e e) ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Fintype.sum_equiv e (fun k ↦ A⁻¹ (e i) (e k) * A (e k) (e j))
    (fun k ↦ A⁻¹ (e i) k * A k (e j)) (fun _ ↦ rfl)]
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hij := congrFun (congrFun hmul (e i)) (e j)
  simpa only [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hij

/-! ### Semantic bridges between encoded lists/tables and matrices/sets/vectors -/

section Bridges

/-- Square rational matrix read from the leading `M.numRows × M.numRows` entries of `M`. -/
@[expose] def toSquareMatrix (M : RatTable) : Matrix (Fin M.numRows) (Fin M.numRows) ℚ :=
  Matrix.of fun i j ↦ M.entry i.val j.val

theorem toSquareMatrix_apply (M : RatTable) (i j : Fin M.numRows) :
    toSquareMatrix M i j = M.entry i.val j.val := rfl

/-- Subset of `Fin n` encoded by a Boolean mask `mask : List Bool`. -/
@[expose] def finsetOfMask (n : ℕ) (mask : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ mask.getD i.val false

/-- Canonical length-`n` Boolean mask encoding a subset `α : Finset (Fin n)`. -/
@[expose] def maskOfFinset {n : ℕ} (α : Finset (Fin n)) : List Bool :=
  (List.range n).map fun i ↦ decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ α)

/-- Rational vector `Fin n → ℚ` decoded from `xs : List ℚ` (padding missing entries with `0`). -/
@[expose] def vecOfList (n : ℕ) (xs : List ℚ) : Fin n → ℚ :=
  fun i ↦ xs.getD i.val 0

theorem vecOfList_apply (n : ℕ) (xs : List ℚ) (i : Fin n) :
    vecOfList n xs i = xs.getD i.val 0 := rfl

/-- Canonical length-`n` list encoding of a vector `v : Fin n → ℚ`. -/
@[expose] def listOfVec {n : ℕ} (v : Fin n → ℚ) : List ℚ :=
  (List.finRange n).map v

/-- Sorted list of indices `< n` selected by `mask`. -/
@[expose] def selectedIndices (n : ℕ) (mask : List Bool) : List ℕ :=
  (List.range n).filter fun i ↦ mask.getD i false

/-- Erase index `k` from a length-`n` bitmask. -/
@[expose] def maskErase (n : ℕ) (mask : List Bool) (k : ℕ) : List Bool :=
  (List.range n).map fun i ↦ if i = k then false else mask.getD i false

/-- Flip index `k` in a length-`n` bitmask. -/
@[expose] def maskFlip (n : ℕ) (mask : List Bool) (k : ℕ) : List Bool :=
  (List.range n).map fun i ↦ if i = k then !(mask.getD i false) else mask.getD i false

/-- Symmetric difference of two length-`n` bitmasks. -/
@[expose] def maskSymmDiff (n : ℕ) (m₁ m₂ : List Bool) : List Bool :=
  (List.range n).map fun i ↦ (m₁.getD i false) != (m₂.getD i false)

/-- Union of two length-`n` bitmasks. -/
@[expose] def maskUnion (n : ℕ) (m₁ m₂ : List Bool) : List Bool :=
  (List.range n).map fun i ↦ (m₁.getD i false) || (m₂.getD i false)

/-- Intersection of two length-`n` bitmasks. -/
@[expose] def maskInter (n : ℕ) (m₁ m₂ : List Bool) : List Bool :=
  (List.range n).map fun i ↦ (m₁.getD i false) && (m₂.getD i false)

/-- Complement of a length-`n` bitmask. -/
@[expose] def maskNot (n : ℕ) (mask : List Bool) : List Bool :=
  (List.range n).map fun i ↦ !(mask.getD i false)

/-- Strict positive-support mask `{i < n | 0 < x[i]}`. -/
@[expose] def maskPosSupp (n : ℕ) (x : List ℚ) : List Bool :=
  (List.range n).map fun i ↦ decide (0 < x.getD i 0)

/-- Normalize a mask to exact length `n`. -/
@[expose] def maskNorm (n : ℕ) (mask : List Bool) : List Bool :=
  (List.range n).map fun i ↦ mask.getD i false

/-- Standard basis vector `e_k ∈ ℚ^n` as a length-`n` list. -/
@[expose] def unitList (n k : ℕ) : List ℚ :=
  (List.range n).map fun i ↦ if i = k then 1 else 0

theorem mem_finsetOfMask {n : ℕ} {mask : List Bool} {i : Fin n} :
    i ∈ finsetOfMask n mask ↔ mask.getD i.val false = true := by
  simp [finsetOfMask]

theorem finsetOfMask_maskOfFinset {n : ℕ} (α : Finset (Fin n)) :
    finsetOfMask n (maskOfFinset α) = α := by
  ext i
  rw [mem_finsetOfMask]
  unfold maskOfFinset
  rw [getD_map_range _ false i.isLt]
  simp

theorem finsetOfMask_maskNorm (n : ℕ) (mask : List Bool) :
    finsetOfMask n (maskNorm n mask) = finsetOfMask n mask := by
  ext i
  rw [mem_finsetOfMask, mem_finsetOfMask]
  unfold maskNorm
  rw [getD_map_range _ false i.isLt]

theorem finsetOfMask_maskErase (n : ℕ) (mask : List Bool) (k : Fin n) :
    finsetOfMask n (maskErase n mask k.val) = (finsetOfMask n mask).erase k := by
  ext i
  rw [mem_finsetOfMask, Finset.mem_erase, mem_finsetOfMask]
  unfold maskErase
  rw [getD_map_range _ false i.isLt]
  by_cases hik : i = k
  · subst hik; simp
  · have hval : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    simp [hik, hval]

theorem finsetOfMask_maskFlip (n : ℕ) (mask : List Bool) (k : Fin n) :
    finsetOfMask n (maskFlip n mask k.val) = symmDiff (finsetOfMask n mask) {k} := by
  ext i
  rw [mem_finsetOfMask, Finset.mem_symmDiff, mem_finsetOfMask, Finset.mem_singleton]
  unfold maskFlip
  rw [getD_map_range _ false i.isLt]
  by_cases hik : i = k
  · subst hik
    cases h : mask.getD i.val false <;> simp
  · have hval : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    simp [hik, hval]

theorem finsetOfMask_maskSymmDiff (n : ℕ) (m₁ m₂ : List Bool) :
    finsetOfMask n (maskSymmDiff n m₁ m₂) = symmDiff (finsetOfMask n m₁) (finsetOfMask n m₂) := by
  ext i
  rw [mem_finsetOfMask, Finset.mem_symmDiff, mem_finsetOfMask, mem_finsetOfMask]
  unfold maskSymmDiff
  rw [getD_map_range _ false i.isLt]
  cases m₁.getD i.val false <;> cases m₂.getD i.val false <;> simp

theorem finsetOfMask_maskUnion (n : ℕ) (m₁ m₂ : List Bool) :
    finsetOfMask n (maskUnion n m₁ m₂) = finsetOfMask n m₁ ∪ finsetOfMask n m₂ := by
  ext i
  rw [mem_finsetOfMask, Finset.mem_union, mem_finsetOfMask, mem_finsetOfMask]
  unfold maskUnion
  rw [getD_map_range _ false i.isLt]
  cases m₁.getD i.val false <;> cases m₂.getD i.val false <;> simp

theorem finsetOfMask_maskInter (n : ℕ) (m₁ m₂ : List Bool) :
    finsetOfMask n (maskInter n m₁ m₂) = finsetOfMask n m₁ ∩ finsetOfMask n m₂ := by
  ext i
  rw [mem_finsetOfMask, Finset.mem_inter, mem_finsetOfMask, mem_finsetOfMask]
  unfold maskInter
  rw [getD_map_range _ false i.isLt]
  cases m₁.getD i.val false <;> cases m₂.getD i.val false <;> simp

theorem finsetOfMask_maskNot (n : ℕ) (mask : List Bool) :
    finsetOfMask n (maskNot n mask) = (finsetOfMask n mask)ᶜ := by
  ext i
  rw [mem_finsetOfMask, Finset.mem_compl, mem_finsetOfMask]
  unfold maskNot
  rw [getD_map_range _ false i.isLt]
  cases mask.getD i.val false <;> simp

theorem finsetOfMask_maskPosSupp (n : ℕ) (x : List ℚ) :
    finsetOfMask n (maskPosSupp n x) = posSupp (vecOfList n x) := by
  ext i
  rw [mem_finsetOfMask, mem_posSupp]
  unfold maskPosSupp vecOfList
  rw [getD_map_range _ false i.isLt]
  simp

theorem maskNorm_length (n : ℕ) (mask : List Bool) :
    (maskNorm n mask).length = n := by
  simp [maskNorm]

theorem maskNorm_getD (n : ℕ) (mask : List Bool) {i : ℕ} (hi : i < n) :
    (maskNorm n mask).getD i false = mask.getD i false := by
  unfold maskNorm
  exact getD_map_range _ false hi

theorem maskNorm_getElem (n : ℕ) (mask : List Bool) {i : ℕ} (hi : i < (maskNorm n mask).length) :
    (maskNorm n mask)[i] = mask.getD i false := by
  simp [maskNorm]

theorem maskErase_length (n : ℕ) (mask : List Bool) (k : ℕ) :
    (maskErase n mask k).length = n := by
  simp [maskErase]

theorem maskFlip_length (n : ℕ) (mask : List Bool) (k : ℕ) :
    (maskFlip n mask k).length = n := by
  simp [maskFlip]

theorem maskPosSupp_length (n : ℕ) (x : List ℚ) :
    (maskPosSupp n x).length = n := by
  simp [maskPosSupp]

theorem vecOfList_listOfVec {n : ℕ} (v : Fin n → ℚ) :
    vecOfList n (listOfVec v) = v := by
  ext i
  simp [vecOfList, listOfVec, List.getD_eq_getElem?_getD]

theorem vecOfList_unitList {n : ℕ} (k : Fin n) :
    vecOfList n (unitList n k.val) = Pi.single k (1 : ℚ) := by
  ext i
  simp only [vecOfList, unitList, Pi.single_apply]
  rw [getD_map_range _ 0 i.isLt]
  by_cases hik : i = k
  · subst hik; simp
  · have hval : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    simp [hik, hval]

theorem mem_selectedIndices {n : ℕ} {mask : List Bool} {i : ℕ} :
    i ∈ selectedIndices n mask ↔ ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ finsetOfMask n mask := by
  simp only [selectedIndices, List.mem_filter, List.mem_range, finsetOfMask, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨hlt, hm⟩ ↦ ⟨hlt, hm⟩, fun ⟨hlt, hm⟩ ↦ ⟨hlt, hm⟩⟩

theorem selectedIndices_nodup (n : ℕ) (mask : List Bool) :
    (selectedIndices n mask).Nodup :=
  List.nodup_range.filter _

theorem selectedIndices_lt {n : ℕ} {mask : List Bool} {i : ℕ}
    (hi : i ∈ selectedIndices n mask) : i < n :=
  List.mem_range.mp (List.mem_filter.mp hi).1

/-- Bijection between `Fin (selectedIndices n mask).length` and `↥(finsetOfMask n mask)`. -/
def selectedIndicesEquiv (n : ℕ) (mask : List Bool) :
    Fin (selectedIndices n mask).length ≃ ↥(finsetOfMask n mask) :=
  (List.Nodup.getEquiv (selectedIndices n mask) (selectedIndices_nodup n mask)).trans
    { toFun := fun x ↦
        have hm := mem_selectedIndices.mp x.2
        ⟨⟨x.1, hm.1⟩, hm.2⟩
      invFun := fun y ↦ ⟨y.1.val, mem_selectedIndices.mpr ⟨y.1.isLt, y.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem selectedIndicesEquiv_val (n : ℕ) (mask : List Bool)
    (a : Fin (selectedIndices n mask).length) :
    ((selectedIndicesEquiv n mask a).1 : Fin n).val = (selectedIndices n mask)[a.val] := by
  unfold selectedIndicesEquiv
  rfl

theorem selectedIndices_length (n : ℕ) (mask : List Bool) :
    (selectedIndices n mask).length = (finsetOfMask n mask).card := by
  have h := Fintype.card_congr (selectedIndicesEquiv n mask)
  simpa using h

end Bridges

/-! ### Principal subtables, complementary tables, and determinant sign -/

section MatrixTables

/-- Principal submatrix table `M|_{mask}` indexed by `selectedIndices M.numRows mask`. -/
@[expose] def principalSubtable (M : RatTable) (mask : List Bool) : RatTable :=
  let idxs := selectedIndices M.numRows mask
  let k := idxs.length
  ⟨k, k, idxs.map fun r ↦ idxs.map fun c ↦ M.entry r c⟩

/-- Complementary matrix table `𝒞(mask, M)` (`col c = -M_{•,c}` if `c ∈ mask`, else `e_c`). -/
@[expose] def complementaryTable (M : RatTable) (mask : List Bool) : RatTable :=
  let n := M.numRows
  ⟨n, n, (List.range n).map fun r ↦
    (List.range n).map fun c ↦
      if mask.getD c false then -(M.entry r c) else if r = c then 1 else 0⟩

/-- Integer determinant of `clearDenoms M` (has the exact same sign as `M.toMatrix.det` for square
`M`, since every row multiplier is strictly positive). -/
@[expose] def ratDetIntSign (M : RatTable) : ℤ :=
  Cslib.Circuits.Rational.detRows (clearDenoms M).rows

/-- Integer with the exact same sign as `det((toSquareMatrix M)|_{finsetOfMask n mask})`. -/
@[expose] def principalMinorSign (M : RatTable) (mask : List Bool) : ℤ :=
  ratDetIntSign (principalSubtable M mask)

/-- Canonical solution vector of `A *ᵥ x = b` via Bareiss–Jordan elimination (`[]` if none). -/
@[expose] def ratSolveVec (A : RatTable) (b : List ℚ) : List ℚ :=
  (ratSolve ⟨A, b⟩).solution.getD []

/-- First kernel basis vector of `A` via Bareiss–Jordan elimination (`[]` if trivial kernel). -/
@[expose] def ratKernelVec (A : RatTable) : List ℚ :=
  (ratKernelBasis A).headD []

/-- Sum of a list of rational numbers by left fold. -/
@[expose] def ratSumList (xs : List ℚ) : ℚ :=
  xs.foldl (fun acc q ↦ acc + q) 0

/-- Sum of absolute values of a list of rational numbers. -/
@[expose] def ratAbsSumList (xs : List ℚ) : ℚ :=
  ratSumList (xs.map fun q ↦ if q < 0 then -q else q)

/-- Matrix-vector product `M *ᵥ x` on `RatTable` and `List ℚ`. -/
@[expose] def ratListMulVec (M : RatTable) (x : List ℚ) : List ℚ :=
  (List.range M.numRows).map fun r ↦
    ratSumList ((List.range M.numRows).map fun c ↦ M.entry r c * x.getD c 0)

/-- Sign-conjugate table `D M D` where `D_{ii} = -1` if `x[i] < 0` and `+1` otherwise. -/
@[expose] def ratSignConjugate (M : RatTable) (x : List ℚ) : RatTable :=
  let n := M.numRows
  ⟨n, n, (List.range n).map fun r ↦
    (List.range n).map fun c ↦
      let sr : ℚ := if x.getD r 0 < 0 then -1 else 1
      let sc : ℚ := if x.getD c 0 < 0 then -1 else 1
      sr * M.entry r c * sc⟩

/-- Binary bit-size of a single rational number `q`: `|q.num|.size + q.den.size`. -/
@[expose] def ratBitSizeComp (q : ℚ) : ℕ :=
  q.num.natAbs.size + q.den.size

/-- Total binary bit-size of the leading `n × n` block of `M`. -/
@[expose] def ratMatrixBitSize (M : RatTable) : ℕ :=
  ((List.range M.numRows).map fun i ↦
    ((List.range M.numRows).map fun j ↦ ratBitSizeComp (M.entry i j)).sum).sum

/-- Polynomial-bit-size non-degenerate vector `[2^{-4(j+1)σ}]_{j < d}` (`main.tex` L989). -/
@[expose] def nondegVecList (d σ : ℕ) : List ℚ :=
  (List.range d).map fun j ↦ ((2 : ℚ) ^ (4 * (j + 1) * σ))⁻¹

/-- Principal Schur complement table `M / M|_S` indexed by `selectedIndices n (maskNot n S)`. -/
@[expose] def ratSchurComplementTable (M : RatTable) (maskS : List Bool) : RatTable :=
  let n := M.numRows
  let sIdxs := selectedIndices n maskS
  let scIdxs := selectedIndices n (maskNot n maskS)
  let mS := principalSubtable M maskS
  let k := scIdxs.length
  let uCols := scIdxs.map fun c ↦ ratSolveVec mS (sIdxs.map fun r ↦ M.entry r c)
  ⟨k, k, scIdxs.map fun r ↦
    (List.range k).map fun b ↦
      let c := scIdxs.getD b 0
      let u := uCols.getD b []
      M.entry r c -
        ratSumList ((List.range sIdxs.length).map fun t ↦ M.entry r (sIdxs.getD t 0) * u.getD t 0)⟩

/-- Induced RHS vector `q_{Sᶜ} - M_{Sᶜ, S} (M|_S)⁻¹ q_S` indexed by `Sᶜ`. -/
@[expose] def ratSchurVecList (M : RatTable) (q : List ℚ) (maskS : List Bool) : List ℚ :=
  let n := M.numRows
  let sIdxs := selectedIndices n maskS
  let scIdxs := selectedIndices n (maskNot n maskS)
  let mS := principalSubtable M maskS
  let uq := ratSolveVec mS (sIdxs.map fun r ↦ q.getD r 0)
  scIdxs.map fun r ↦
    q.getD r 0 -
      ratSumList ((List.range sIdxs.length).map fun t ↦ M.entry r (sIdxs.getD t 0) * uq.getD t 0)

/-! ### Exact algebraic specifications of all linear algebra primitives -/

theorem ratSumList_eq_list_sum (xs : List ℚ) : ratSumList xs = xs.sum := by
  have h : ∀ (l : List ℚ) (a : ℚ), l.foldl (fun acc q ↦ acc + q) a = a + l.sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih =>
      intro a
      simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]
  simpa [ratSumList] using h xs 0

theorem ratSumList_map_range (n : ℕ) (f : ℕ → ℚ) :
    ratSumList ((List.range n).map f) = ∑ i : Fin n, f i.val := by
  rw [ratSumList_eq_list_sum]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

theorem ratAbsSumList_eq_sum (xs : List ℚ) :
    ratAbsSumList xs = (xs.map fun q ↦ |q|).sum := by
  rw [ratAbsSumList, ratSumList_eq_list_sum]
  congr 1
  refine List.map_congr_left fun q _ ↦ ?_
  by_cases hq : q < 0
  · simp [hq, abs_of_neg hq]
  · simp [hq, abs_of_nonneg (not_lt.mp hq)]

theorem principalSubtable_dims (M : RatTable) (mask : List Bool) :
    (principalSubtable M mask).numRows = (selectedIndices M.numRows mask).length ∧
      (principalSubtable M mask).numCols = (selectedIndices M.numRows mask).length :=
  ⟨rfl, rfl⟩

theorem principalSubtable_toMatrix_apply (M : RatTable) (mask : List Bool)
    (a b : Fin (selectedIndices M.numRows mask).length) :
    (principalSubtable M mask).toMatrix a b =
      toSquareMatrix M (selectedIndicesEquiv M.numRows mask a).1
        (selectedIndicesEquiv M.numRows mask b).1 := by
  change (((selectedIndices M.numRows mask).map fun r ↦
    (selectedIndices M.numRows mask).map fun c ↦ M.entry r c).getD a.val []).getD b.val 0 =
    M.entry ((selectedIndicesEquiv M.numRows mask a).1).val
      ((selectedIndicesEquiv M.numRows mask b).1).val
  rw [getD_map _ _ [] a.isLt, getD_map _ _ 0 b.isLt, selectedIndicesEquiv_val,
    selectedIndicesEquiv_val]

theorem principalSubtable_det_eq (M : RatTable) (mask : List Bool) :
    (principalSubtable M mask).toMatrix.det =
      (toSquareMatrix M).principalMinor (finsetOfMask M.numRows mask) := by
  let e := selectedIndicesEquiv M.numRows mask
  have hmat : (principalSubtable M mask).toMatrix =
      ((toSquareMatrix M).submatrix (Subtype.val : ↥(finsetOfMask M.numRows mask) → Fin M.numRows)
        Subtype.val).submatrix e e := by
    ext a b
    exact principalSubtable_toMatrix_apply M mask a b
  rw [hmat]
  exact (Matrix.det_submatrix_equiv_self e _).trans (Matrix.principalMinor_def _ _).symm

theorem complementaryTable_dims (M : RatTable) (mask : List Bool) :
    (complementaryTable M mask).numRows = M.numRows ∧
      (complementaryTable M mask).numCols = M.numRows :=
  ⟨rfl, rfl⟩

theorem complementaryTable_toMatrix (M : RatTable) (mask : List Bool) :
    (complementaryTable M mask).toMatrix =
      complementaryMatrix (finsetOfMask M.numRows mask) (toSquareMatrix M) := by
  ext r c
  let r' : Fin M.numRows := r
  let c' : Fin M.numRows := c
  change (((List.range M.numRows).map fun r'' ↦ (List.range M.numRows).map fun c'' ↦
      if mask.getD c'' false then -(M.entry r'' c'') else if r'' = c'' then 1 else 0).getD r'.val
    []).getD c'.val 0 = complementaryMatrix (finsetOfMask M.numRows mask) (toSquareMatrix M) r' c'
  rw [getD_map_range _ [] r'.isLt, getD_map_range _ 0 c'.isLt]
  simp only [complementaryMatrix_apply, toSquareMatrix, Matrix.of_apply, mem_finsetOfMask]
  have hrc : (r'.val = c'.val) ↔ (r' = c') := Fin.ext_iff.symm
  simp only [hrc]

theorem ratDetIntSign_cast_eq {M : RatTable} (hsq : M.numRows = M.numCols) :
    ((ratDetIntSign M : ℤ) : ℚ) =
      (∏ i : Fin M.numRows, (rowMultiplier M i : ℚ)) * (toSquareMatrix M).det := by
  unfold ratDetIntSign
  rw [Cslib.Circuits.Rational.detRows_eq_det_ofRows]
  have hlen : (clearDenoms M).rows.length = M.numRows := (clearDenoms_wellFormed M).1
  let e : Fin (clearDenoms M).rows.length ≃ Fin M.numRows := finCongr hlen
  let A_int : Matrix (Fin M.numRows) (Fin M.numRows) ℤ :=
    Matrix.of fun i j ↦ (clearDenoms M).toMatrix i (j.cast hsq)
  have hmat_int : Cslib.Circuits.Rational.ofRows (clearDenoms M).rows = A_int.submatrix e e := by
    ext i j
    rfl
  rw [hmat_int, Matrix.det_submatrix_equiv_self e]
  have hdet_map : (A_int.det : ℚ) = ((Int.castRingHom ℚ).mapMatrix A_int).det :=
    RingHom.map_det (Int.castRingHom ℚ) A_int
  rw [hdet_map]
  have hcast : (Int.castRingHom ℚ).mapMatrix A_int =
      Matrix.diagonal (fun i : Fin M.numRows ↦ (rowMultiplier M i : ℚ)) * toSquareMatrix M := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, A_int,
      Matrix.of_apply, Matrix.diagonal_mul, toSquareMatrix]
    exact clearDenoms_toMatrix_apply M i (j.cast hsq)
  rw [hcast, Matrix.det_mul, Matrix.det_diagonal]

private theorem prod_rowMultiplier_pos (M : RatTable) :
    (0 : ℚ) < ∏ i : Fin M.numRows, (rowMultiplier M i : ℚ) := by
  refine Finset.prod_pos fun i _ ↦ ?_
  exact Nat.cast_pos.mpr (rowMultiplier_pos M i)

theorem ratDetIntSign_pos_iff {M : RatTable} (hsq : M.numRows = M.numCols) :
    0 < ratDetIntSign M ↔ 0 < (toSquareMatrix M).det := by
  have hP := prod_rowMultiplier_pos M
  have heq := ratDetIntSign_cast_eq hsq
  constructor
  · intro h
    have hq : (0 : ℚ) < (ratDetIntSign M : ℚ) := Int.cast_pos.mpr h
    rw [heq] at hq
    exact pos_of_mul_pos_right hq hP.le
  · intro h
    have hq : (0 : ℚ) < (ratDetIntSign M : ℚ) := by rw [heq]; exact mul_pos hP h
    exact Int.cast_pos.mp hq

theorem ratDetIntSign_eq_zero_iff {M : RatTable} (hsq : M.numRows = M.numCols) :
    ratDetIntSign M = 0 ↔ (toSquareMatrix M).det = 0 := by
  have hP := ne_of_gt (prod_rowMultiplier_pos M)
  have heq := ratDetIntSign_cast_eq hsq
  constructor
  · intro h
    have hq : (ratDetIntSign M : ℚ) = 0 := by exact_mod_cast h
    rw [heq] at hq
    exact (mul_eq_zero.mp hq).resolve_left hP
  · intro h
    have hq : (ratDetIntSign M : ℚ) = 0 := by rw [heq, h, mul_zero]
    exact Int.cast_eq_zero.mp hq

theorem ratDetIntSign_nonpos_iff {M : RatTable} (hsq : M.numRows = M.numCols) :
    ratDetIntSign M ≤ 0 ↔ (toSquareMatrix M).det ≤ 0 := by
  rw [← not_lt, ← not_lt, ratDetIntSign_pos_iff hsq]

theorem ratDetIntSign_neg_iff {M : RatTable} (hsq : M.numRows = M.numCols) :
    ratDetIntSign M < 0 ↔ (toSquareMatrix M).det < 0 := by
  have hP := prod_rowMultiplier_pos M
  have heq := ratDetIntSign_cast_eq hsq
  constructor
  · intro h
    have hq : (ratDetIntSign M : ℚ) < 0 := Int.cast_lt_zero.mpr h
    rw [heq] at hq
    nlinarith
  · intro h
    have hq : (ratDetIntSign M : ℚ) < 0 := by rw [heq]; exact mul_neg_of_pos_of_neg hP h
    exact Int.cast_lt_zero.mp hq

theorem principalMinorSign_pos_iff (M : RatTable) (mask : List Bool) :
    0 < principalMinorSign M mask ↔
      0 < (toSquareMatrix M).principalMinor (finsetOfMask M.numRows mask) := by
  have h1 := ratDetIntSign_pos_iff (M := principalSubtable M mask) rfl
  have h2 : toSquareMatrix (principalSubtable M mask) = (principalSubtable M mask).toMatrix := rfl
  rw [principalMinorSign, h1, h2, principalSubtable_det_eq]

theorem principalMinorSign_eq_zero_iff (M : RatTable) (mask : List Bool) :
    principalMinorSign M mask = 0 ↔
      (toSquareMatrix M).principalMinor (finsetOfMask M.numRows mask) = 0 := by
  have h1 := ratDetIntSign_eq_zero_iff (M := principalSubtable M mask) rfl
  have h2 : toSquareMatrix (principalSubtable M mask) = (principalSubtable M mask).toMatrix := rfl
  rw [principalMinorSign, h1, h2, principalSubtable_det_eq]

theorem principalMinorSign_nonpos_iff (M : RatTable) (mask : List Bool) :
    principalMinorSign M mask ≤ 0 ↔
      (toSquareMatrix M).principalMinor (finsetOfMask M.numRows mask) ≤ 0 := by
  rw [← not_lt, ← not_lt, principalMinorSign_pos_iff]

theorem principalMinorSign_neg_iff (M : RatTable) (mask : List Bool) :
    principalMinorSign M mask < 0 ↔
      (toSquareMatrix M).principalMinor (finsetOfMask M.numRows mask) < 0 := by
  have h1 := ratDetIntSign_neg_iff (M := principalSubtable M mask) rfl
  have h2 : toSquareMatrix (principalSubtable M mask) = (principalSubtable M mask).toMatrix := rfl
  rw [principalMinorSign, h1, h2, principalSubtable_det_eq]

theorem ratSolveVec_spec_of_det_ne_zero {A : RatTable} (hsq : A.numRows = A.numCols)
    (hdet : (toSquareMatrix A).det ≠ 0) (b : List ℚ) :
    (ratSolveVec A b).length = A.numRows ∧
      vecOfList A.numRows (ratSolveVec A b) =
        (toSquareMatrix A)⁻¹ *ᵥ vecOfList A.numRows b := by
  have hAmat : A.toMatrix = (toSquareMatrix A).submatrix id (Fin.cast hsq.symm) := by
    ext i j
    simp [Cslib.RowTable.toMatrix_apply, toSquareMatrix]
  let xstar : Fin A.numCols → ℚ :=
    fun j ↦ ((toSquareMatrix A)⁻¹ *ᵥ vecOfList A.numRows b) (j.cast hsq.symm)
  have hex : ∃ x : Fin A.numCols → ℚ, A.toMatrix *ᵥ x = vecOfList A.numRows b := by
    refine ⟨xstar, ?_⟩
    ext i
    have hmul : (toSquareMatrix A *ᵥ ((toSquareMatrix A)⁻¹ *ᵥ vecOfList A.numRows b)) i =
        vecOfList A.numRows b i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [← hmul]
    simp only [Matrix.mulVec, dotProduct, hAmat, Matrix.submatrix_apply, id_eq, xstar]
    exact Fintype.sum_equiv (finCongr hsq.symm) _ _ fun j ↦ rfl
  have hspec := ratSolve_spec ⟨A, b⟩
  dsimp only at hspec
  have hsome : (ratSolve ⟨A, b⟩).solution ≠ none := by
    intro hnone
    exact (hspec.2.mp hnone) hex
  rcases hopt : (ratSolve ⟨A, b⟩).solution with _ | sol
  · exact (hsome hopt).elim
  · obtain ⟨hlen, hsol⟩ := hspec.1 sol hopt
    have hvec_eq : ratSolveVec A b = sol := by simp [ratSolveVec, hopt]
    rw [hvec_eq]
    refine ⟨by omega, ?_⟩
    have hAx : toSquareMatrix A *ᵥ vecOfList A.numRows sol = vecOfList A.numRows b := by
      ext i
      have hi : (A.toMatrix *ᵥ fun j : Fin A.numCols ↦ sol.getD j.val 0) i =
          b.getD i.val 0 := congrFun hsol i
      change (toSquareMatrix A *ᵥ vecOfList A.numRows sol) i = b.getD i.val 0
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct, hAmat, Matrix.submatrix_apply, id_eq, vecOfList]
      exact (Fintype.sum_equiv (finCongr hsq.symm) _ _ fun j ↦ rfl).symm
    rw [← hAx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]

private theorem headD_eq_getElem_zero {α : Type*} {l : List α} (d : α) (h : 0 < l.length) :
    l.headD d = l[0]'h := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

theorem ratKernelVec_spec_of_det_eq_zero {A : RatTable} (hsq : A.numRows = A.numCols)
    (hdet : (toSquareMatrix A).det = 0) :
    (ratKernelVec A).length = A.numRows ∧
      vecOfList A.numRows (ratKernelVec A) ≠ 0 ∧
      toSquareMatrix A *ᵥ vecOfList A.numRows (ratKernelVec A) = 0 := by
  have hspec := rationalElim_spec A
  have hAmat : A.toMatrix = (toSquareMatrix A).submatrix id (Fin.cast hsq.symm) := by
    ext i j
    simp [Cslib.RowTable.toMatrix_apply, toSquareMatrix]
  have hker_nontriv : ∃ v : Fin A.numCols → ℚ, v ≠ 0 ∧ A.toMatrix *ᵥ v = 0 := by
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨fun j ↦ w (j.cast hsq.symm), ?_, ?_⟩
    · intro h0
      apply hw0
      ext i
      have := congrFun h0 (i.cast hsq)
      simpa using this
    · ext i
      have hi := congrFun hw i
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct, hAmat, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv (finCongr hsq.symm) _ _ fun j ↦ rfl
  have hker_pos : 0 < (rationalElim A).kernelBasis.length := by
    by_contra h0
    have hlen0 : (rationalElim A).kernelBasis.length = 0 := Nat.eq_zero_of_not_pos h0
    obtain ⟨v, hv0, hv⟩ := hker_nontriv
    have hv_mem : v ∈ LinearMap.ker A.toMatrix.mulVecLin := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv
    rw [← hspec.2.2.2.2.2.2.2.2.2.2.2.2] at hv_mem
    have hempty : Set.range (fun idx : Fin (rationalElim A).kernelBasis.length ↦
        fun j : Fin A.numCols ↦ (rationalElim A).kernelBasis[idx.val].getD j.val 0) = ∅ := by
      ext x
      simp [hlen0]
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hv_mem
    exact hv0 hv_mem
  have hker_eq : ratKernelVec A = (rationalElim A).kernelBasis[0]'hker_pos := by
    unfold ratKernelVec ratKernelBasis
    exact headD_eq_getElem_zero [] hker_pos
  have hlen_v : (ratKernelVec A).length = A.numRows := by
    rw [hker_eq]
    have hv_mem : (rationalElim A).kernelBasis[0]'hker_pos ∈ (rationalElim A).kernelBasis :=
      List.getElem_mem hker_pos
    have hmem' : (rationalElim A).kernelBasis[0]'hker_pos ∈
        (computeNonPivotCols A.numCols (bareissElim (clearDenoms A)).pivotCols).map
          (buildKernelVec (bareissElim (clearDenoms A))) := hv_mem
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem'
    rw [← hj]
    have hinv := bareissElim_inv (clearDenoms_wellFormed A)
    simp only [buildKernelVec, List.length_map, List.length_range]
    rw [hinv.dims.2]
    exact hsq.symm
  have hli := hspec.2.2.2.2.2.2.2.2.2.2.2.1
  have hspan := hspec.2.2.2.2.2.2.2.2.2.2.2.2
  let idx0 : Fin (rationalElim A).kernelBasis.length := ⟨0, hker_pos⟩
  have hne0_col : (fun j : Fin A.numCols ↦ (ratKernelVec A).getD j.val 0) ≠ 0 := by
    have h := hli.ne_zero idx0
    simpa only [idx0, hker_eq] using h
  have hker_col : A.toMatrix *ᵥ (fun j : Fin A.numCols ↦ (ratKernelVec A).getD j.val 0) = 0 := by
    have hmem : (fun j : Fin A.numCols ↦ (rationalElim A).kernelBasis[idx0.val].getD j.val 0) ∈
        LinearMap.ker A.toMatrix.mulVecLin := by
      rw [← hspan]
      exact Submodule.subset_span ⟨idx0, rfl⟩
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, idx0, hker_eq] using hmem
  refine ⟨hlen_v, ?_, ?_⟩
  · intro h0
    apply hne0_col
    ext j
    have := congrFun h0 (j.cast hsq.symm)
    simpa [vecOfList] using this
  · ext i
    have hi := congrFun hker_col i
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct, hAmat, Matrix.submatrix_apply, id_eq, vecOfList]
    exact (Fintype.sum_equiv (finCongr hsq.symm) _ _ fun j ↦ rfl).symm

theorem ratListMulVec_eq (M : RatTable) (x : List ℚ) :
    (ratListMulVec M x).length = M.numRows ∧
      vecOfList M.numRows (ratListMulVec M x) =
        toSquareMatrix M *ᵥ vecOfList M.numRows x := by
  refine ⟨by simp [ratListMulVec], ?_⟩
  ext i
  simp only [vecOfList, ratListMulVec, Matrix.mulVec, dotProduct, toSquareMatrix, Matrix.of_apply]
  rw [getD_map_range _ 0 i.isLt, ratSumList_map_range]

theorem ratSignConjugate_toMatrix (M : RatTable) (x : List ℚ) :
    toSquareMatrix (ratSignConjugate M x) =
      signatureMatrix (fun i : Fin M.numRows ↦ decide (x.getD i.val 0 < 0)) *
        toSquareMatrix M *
        signatureMatrix (fun i : Fin M.numRows ↦ decide (x.getD i.val 0 < 0)) := by
  ext r c
  let r' : Fin M.numRows := r
  let c' : Fin M.numRows := c
  let D : Matrix (Fin M.numRows) (Fin M.numRows) ℚ :=
    signatureMatrix (fun i : Fin M.numRows ↦ decide (x.getD i.val 0 < 0))
  change (((List.range M.numRows).map fun r'' ↦ (List.range M.numRows).map fun c'' ↦
      (if x.getD r'' 0 < 0 then (-1 : ℚ) else 1) * M.entry r'' c'' *
        (if x.getD c'' 0 < 0 then (-1 : ℚ) else 1)).getD r'.val []).getD c'.val 0 =
    (D * toSquareMatrix M * D) r' c'
  rw [getD_map_range _ [] r'.isLt, getD_map_range _ 0 c'.isLt]
  dsimp only [D]
  rw [signatureMatrix_conj_apply]
  simp [toSquareMatrix]

theorem ratMatrixBitSize_eq (M : RatTable) :
    ratMatrixBitSize M = matrixBitSize (toSquareMatrix M) := by
  change ((List.range M.numRows).map fun r ↦
      ((List.range M.numRows).map fun c ↦ ratBitSize (M.entry r c)).sum).sum =
    ∑ i : Fin M.numRows, ∑ j : Fin M.numRows, ratBitSize (M.entry i.val j.val)
  have hsum_nat : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
    intro n f
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih, Fin.sum_univ_castSucc]
      rfl
  rw [hsum_nat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsum_nat]

theorem nondegVecList_eq (d σ : ℕ) :
    (nondegVecList d σ).length = d ∧ vecOfList d (nondegVecList d σ) = nondegVec d σ := by
  refine ⟨by simp [nondegVecList], ?_⟩
  ext j
  simp only [vecOfList, nondegVecList, nondegVec_apply]
  rw [getD_map_range _ 0 j.isLt, _root_.zpow_neg, ← zpow_natCast]
  push_cast
  rfl

/-- Bijection between `Fin (selectedIndices n (maskNot n S)).length` and `↥(finsetOfMask n S)ᶜ`. -/
def complIndicesEquiv (n : ℕ) (maskS : List Bool) :
    Fin (selectedIndices n (maskNot n maskS)).length ≃ ↥(finsetOfMask n maskS)ᶜ :=
  (selectedIndicesEquiv n (maskNot n maskS)).trans
    (Equiv.subtypeEquivRight fun i ↦ by rw [finsetOfMask_maskNot])

theorem complIndicesEquiv_val (n : ℕ) (maskS : List Bool)
    (a : Fin (selectedIndices n (maskNot n maskS)).length) :
    ((complIndicesEquiv n maskS a).1 : Fin n).val =
      (selectedIndices n (maskNot n maskS))[a.val] := by
  simp [complIndicesEquiv, selectedIndicesEquiv_val]

theorem ratSchurComplementTable_toMatrix {M : RatTable} {maskS : List Bool}
    (hS : (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskS) ≠ 0) :
    let eC := complIndicesEquiv M.numRows maskS
    (ratSchurComplementTable M maskS).numRows =
      (selectedIndices M.numRows (maskNot M.numRows maskS)).length ∧
    (ratSchurComplementTable M maskS).numCols =
      (selectedIndices M.numRows (maskNot M.numRows maskS)).length ∧
    toSquareMatrix (ratSchurComplementTable M maskS) =
      (principalSchurComplement (toSquareMatrix M) (finsetOfMask M.numRows maskS)).submatrix
        eC eC := by
  intro eC
  refine ⟨rfl, rfl, ?_⟩
  let n := M.numRows
  let S := finsetOfMask n maskS
  let sIdxs := selectedIndices n maskS
  let scIdxs := selectedIndices n (maskNot n maskS)
  let mS := principalSubtable M maskS
  let eS := selectedIndicesEquiv n maskS
  have hmS_det : (toSquareMatrix mS).det ≠ 0 := by
    have h2 : toSquareMatrix mS = mS.toMatrix := rfl
    rw [h2, principalSubtable_det_eq]
    exact hS
  have hmS_sub : toSquareMatrix mS =
      (principalSubmatrix (toSquareMatrix M) S).submatrix eS eS := by
    ext r c
    exact principalSubtable_toMatrix_apply M maskS r c
  have hMS_det_sub : (principalSubmatrix (toSquareMatrix M) S).det ≠ 0 := by
    change ((toSquareMatrix M).submatrix Subtype.val Subtype.val).det ≠ 0
    rwa [← Matrix.principalMinor_def]
  have hinv_sub : (toSquareMatrix mS)⁻¹ =
      ((principalSubmatrix (toSquareMatrix M) S)⁻¹).submatrix eS eS := by
    rw [hmS_sub]
    exact inv_submatrix_equiv _ eS hMS_det_sub
  ext a b
  let a' : Fin scIdxs.length := a
  let b' : Fin scIdxs.length := b
  have hea : (eC a').1.val = scIdxs[a'.val] := complIndicesEquiv_val M.numRows maskS a'
  have heb : (eC b').1.val = scIdxs[b'.val] := complIndicesEquiv_val M.numRows maskS b'
  change ((scIdxs.map fun r ↦
    (List.range scIdxs.length).map fun j ↦
      let c := scIdxs.getD j 0
      let u := (scIdxs.map fun c' ↦ ratSolveVec mS (sIdxs.map fun r' ↦ M.entry r' c')).getD j []
      M.entry r c -
        ratSumList ((List.range sIdxs.length).map fun t ↦
          M.entry r (sIdxs.getD t 0) * u.getD t 0)).getD a'.val []).getD b'.val 0 =
    (principalSchurComplement (toSquareMatrix M) S) (eC a') (eC b')
  rw [getD_map _ _ [] a'.isLt, getD_map_range _ 0 b'.isLt]
  dsimp only
  rw [List.getD_eq_getElem _ _ b'.isLt, getD_map _ _ [] b'.isLt, ratSumList_map_range,
    principalSchurComplement_apply]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, toSquareMatrix, Matrix.of_apply]
  have hsolve : vecOfList sIdxs.length
        (ratSolveVec mS (sIdxs.map fun r ↦ M.entry r scIdxs[b'.val])) =
      (toSquareMatrix mS)⁻¹ *ᵥ
        vecOfList sIdxs.length (sIdxs.map fun r ↦ M.entry r scIdxs[b'.val]) :=
    (ratSolveVec_spec_of_det_ne_zero (A := mS) rfl hmS_det
      (sIdxs.map fun r ↦ M.entry r scIdxs[b'.val])).2
  rw [hea, heb]
  congr 1
  calc
    ∑ t : Fin sIdxs.length, M.entry scIdxs[a'.val] (sIdxs.getD t.val 0) *
        (ratSolveVec mS (sIdxs.map fun r ↦ M.entry r scIdxs[b'.val])).getD t.val 0
      = ∑ t : Fin sIdxs.length, M.entry scIdxs[a'.val] (eS t).1.val *
          ((toSquareMatrix mS)⁻¹ *ᵥ
            vecOfList sIdxs.length (sIdxs.map fun r ↦ M.entry r scIdxs[b'.val])) t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have h1 : sIdxs.getD t.val 0 = (eS t).1.val := by
          rw [List.getD_eq_getElem _ _ t.isLt, selectedIndicesEquiv_val]
        have h2 := congrFun hsolve t
        simp only [vecOfList] at h2
        rw [h1, h2]
    _ = ∑ t : Fin sIdxs.length, M.entry scIdxs[a'.val] (eS t).1.val *
          ∑ u : Fin sIdxs.length,
            (principalSubmatrix (toSquareMatrix M) S)⁻¹ (eS t) (eS u) *
              M.entry (eS u).1.val scIdxs[b'.val] := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        simp only [Matrix.mulVec, dotProduct, hinv_sub, vecOfList]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hu : (eS u).1.val = sIdxs[u.val] := selectedIndicesEquiv_val M.numRows maskS u
        change (principalSubmatrix (toSquareMatrix M) S)⁻¹
            (eS t) (eS u) * (sIdxs.map fun r ↦ M.entry r scIdxs[b'.val]).getD u.val 0 = _
        rw [getD_map _ _ 0 u.isLt, hu]
        rfl
    _ = ∑ u : Fin sIdxs.length,
          (∑ t : Fin sIdxs.length, M.entry scIdxs[a'.val] (eS t).1.val *
            (principalSubmatrix (toSquareMatrix M) S)⁻¹
              (eS t) (eS u)) *
          M.entry (eS u).1.val scIdxs[b'.val] := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ u : ↥S,
          (∑ t : ↥S, M.entry scIdxs[a'.val] t.1.val *
            (principalSubmatrix (toSquareMatrix M) S)⁻¹ t u) *
          M.entry u.1.val scIdxs[b'.val] := by
        refine Fintype.sum_equiv eS _ _ fun u ↦ ?_
        congr 1
        exact Fintype.sum_equiv eS _ _ fun t ↦ rfl

theorem ratSchurVecList_eq {M : RatTable} {q : List ℚ} {maskS : List Bool}
    (hS : (toSquareMatrix M).principalMinor (finsetOfMask M.numRows maskS) ≠ 0) :
    let eC := complIndicesEquiv M.numRows maskS
    (ratSchurVecList M q maskS).length =
      (selectedIndices M.numRows (maskNot M.numRows maskS)).length ∧
    vecOfList (selectedIndices M.numRows (maskNot M.numRows maskS)).length
      (ratSchurVecList M q maskS) =
      fun a ↦ schurVec (toSquareMatrix M) (finsetOfMask M.numRows maskS)
        (vecOfList M.numRows q) (eC a) := by
  intro eC
  refine ⟨by simp [ratSchurVecList], ?_⟩
  let n := M.numRows
  let S := finsetOfMask n maskS
  let sIdxs := selectedIndices n maskS
  let scIdxs := selectedIndices n (maskNot n maskS)
  let mS := principalSubtable M maskS
  let eS := selectedIndicesEquiv n maskS
  have hmS_det : (toSquareMatrix mS).det ≠ 0 := by
    have h2 : toSquareMatrix mS = mS.toMatrix := rfl
    rw [h2, principalSubtable_det_eq]
    exact hS
  have hmS_sub : toSquareMatrix mS =
      (principalSubmatrix (toSquareMatrix M) S).submatrix eS eS := by
    ext r c
    exact principalSubtable_toMatrix_apply M maskS r c
  have hMS_det_sub : (principalSubmatrix (toSquareMatrix M) S).det ≠ 0 := by
    change ((toSquareMatrix M).submatrix Subtype.val Subtype.val).det ≠ 0
    rwa [← Matrix.principalMinor_def]
  have hinv_sub : (toSquareMatrix mS)⁻¹ =
      ((principalSubmatrix (toSquareMatrix M) S)⁻¹).submatrix eS eS := by
    rw [hmS_sub]
    exact inv_submatrix_equiv _ eS hMS_det_sub
  have hsolve : vecOfList sIdxs.length (ratSolveVec mS (sIdxs.map fun r ↦ q.getD r 0)) =
      (toSquareMatrix mS)⁻¹ *ᵥ vecOfList sIdxs.length (sIdxs.map fun r ↦ q.getD r 0) :=
    (ratSolveVec_spec_of_det_ne_zero (A := mS) rfl hmS_det
      (sIdxs.map fun r ↦ q.getD r 0)).2
  ext a
  have hea : (eC a).1.val = scIdxs[a.val] := complIndicesEquiv_val M.numRows maskS a
  change (scIdxs.map fun r ↦
    q.getD r 0 -
      ratSumList ((List.range sIdxs.length).map fun t ↦
        M.entry r (sIdxs.getD t 0) *
          (ratSolveVec mS (sIdxs.map fun r' ↦ q.getD r' 0)).getD t 0)).getD a.val 0 =
    schurVec (toSquareMatrix M) S (vecOfList n q) (eC a)
  rw [getD_map _ _ 0 a.isLt, ratSumList_map_range, schurVec_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, toSquareMatrix, Matrix.of_apply,
    vecOfList]
  rw [hea]
  congr 1
  calc
    ∑ t : Fin sIdxs.length, M.entry scIdxs[a.val] (sIdxs.getD t.val 0) *
        (ratSolveVec mS (sIdxs.map fun r ↦ q.getD r 0)).getD t.val 0
      = ∑ t : Fin sIdxs.length, M.entry scIdxs[a.val] (eS t).1.val *
          ((toSquareMatrix mS)⁻¹ *ᵥ vecOfList sIdxs.length (sIdxs.map fun r ↦ q.getD r 0)) t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have h1 : sIdxs.getD t.val 0 = (eS t).1.val := by
          rw [List.getD_eq_getElem _ _ t.isLt, selectedIndicesEquiv_val]
        have h2 := congrFun hsolve t
        simp only [vecOfList] at h2
        rw [h1, h2]
    _ = ∑ t : Fin sIdxs.length, M.entry scIdxs[a.val] (eS t).1.val *
          ∑ u : Fin sIdxs.length,
            (principalSubmatrix (toSquareMatrix M) S)⁻¹ (eS t) (eS u) *
              q.getD (eS u).1.val 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        simp only [Matrix.mulVec, dotProduct, hinv_sub, vecOfList]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hu : (eS u).1.val = sIdxs[u.val] := selectedIndicesEquiv_val M.numRows maskS u
        change (principalSubmatrix (toSquareMatrix M) S)⁻¹
            (eS t) (eS u) * (sIdxs.map fun r ↦ q.getD r 0).getD u.val 0 = _
        rw [getD_map _ _ 0 u.isLt, hu]
        rfl
    _ = ∑ t : ↥S, M.entry scIdxs[a.val] t.1.val *
          ∑ u : ↥S,
            (principalSubmatrix (toSquareMatrix M) S)⁻¹ t u *
              q.getD u.1.val 0 := by
        refine Fintype.sum_equiv eS _ _ fun t ↦ ?_
        congr 1
        exact Fintype.sum_equiv eS _ _ fun u ↦ rfl

end MatrixTables

end Papers.arxiv_2110_05644
