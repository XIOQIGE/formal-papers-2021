module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl,
   "Sign-restricted matrices of 0's, 1's, and −1's", arXiv:2101.04150 (arXiv:2101.04150v1),
   https://arxiv.org/abs/2101.04150, DOI: https://doi.org/10.1016/j.laa.2021.01.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AlternatingSignMatrix.Basic
public import PaperLib.Combinatorics.GaleRyser.Basic

/-!
# Sign-Restricted Matrices: Foundational Definitions, Column Alternation, and Line Sums

Foundational carriers, predicates, column-alternation characterizations, canonical staircase
realizations, and entry-count bounds for sign-restricted matrices (Brualdi and Dahl, 2021,
`arXiv:2101.04150v1`).

An $m \times n$ integer matrix $A$ is **sign-restricted** (`IsSignRestricted`) if its entries
lie in $\{-1, 0, 1\}$, every partial column sum $\sum_{p \le i} A_{p,j}$ equals $0$ or $1$, and
every partial row sum $\sum_{q \le j} A_{i,q}$ is nonnegative. The subclass of $\{0, 1\}$-valued
sign-restricted matrices (`IsNonnegSignRestricted`) consists of $\{0, 1\}$-matrices with
column sums at most $1$, generalizing subpermutation matrices (`IsSubpermutationMatrix`).

## Main declarations

* Entry counts and partial sums: `IsSignValued`, `oneCount`, `negOneCount`,
  `nonzeroCount`, `partialColSum`, `partialRowSum`.
* Core predicates: `IsSignRestricted`, `IsNonnegSignRestricted`,
  `isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one`,
  `IsSubpermutationMatrix`, `isSubpermutationMatrix_int_iff`.
* Column-alternation and structural properties: `IsSignRestricted.colSum_eq_zero_or_one`,
  `IsSignRestricted.isAlternatingOneList_col_of_colSum_eq_one`,
  `IsSignRestricted.isAlternatingOneList_col_iff_colSum_eq_one`,
  `IsSignRestricted.col_nonzero_alternating`,
  `IsSignRestricted.colSum_eq_one_iff_getLast`,
  `IsSignRestricted.colSum_eq_zero_iff_getLast`,
  `IsSignRestricted.rowSum_nonneg`, `IsSignRestricted.rowSum_le_cols`,
  `IsSignRestricted.sum_rowSum_eq_card_colSum_eq_one`,
  `isSignRestricted_of_isAlternatingSign`,
  `isSignRestricted_and_partialRowSum_and_sums_iff_isAlternatingSign`,
  `AlternatingSignMatrix_isSignRestricted_submatrix_castLE`,
  `isSignRestricted_fin_one_iff`, `isNonnegSignRestricted_fin_one_iff`,
  `exOneA1`, `exOneA2`, `exOneA3`,
  `not_isSignRestricted_transpose_exOneA1`,
  `exists_isSignRestricted_and_not_transpose`.
* Canonical staircase matrix, line-sum characterization, and entry-count bounds:
  `staircaseSRM`, `eq_staircaseSRM_of_isNonnegSignRestricted`,
  `existsUnique_isNonnegSignRestricted_staircase`,
  `exists_isNonnegSignRestricted_rowSum_colSum_iff`,
  `exists_isSignRestricted_rowSum_colSum_iff`,
  `exists_isSignRestricted_rowSum_colSum_iff_exists_isNonnegSignRestricted`,
  `upsilonMatrix`, `sum_rowSum_le_of_isSignRestricted`,
  `sum_rowSum_upsilonMatrix`, `negOneCount_le_oneCount_of_isSignRestricted`,
  `oneCount_sub_negOneCount_le_of_isSignRestricted`,
  `oneCount_sub_negOneCount_upsilonMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`):
* Section 1 (``, lines 112--145) and Example 1.1 (``):
  `IsSignValued`, `partialColSum`, `partialRowSum`,
  `IsSignRestricted`, `IsNonnegSignRestricted`, `IsSubpermutationMatrix`,
  `IsSignRestricted.isAlternatingOneList_col_of_colSum_eq_one`,
  `IsSignRestricted.col_nonzero_alternating`,
  `IsSignRestricted.colSum_eq_one_iff_getLast`,
  `IsSignRestricted.colSum_eq_zero_iff_getLast`,
  `exOneA1`, `exOneA2`, `exOneA3`, and basic line/transpose/ASM properties.
* Section 2 (``), Proposition 2.1 (``, Eq.
  ``, lines 159--179), line 253, and Section 3 (``,
  line 391): `staircaseSRM`, `existsUnique_isNonnegSignRestricted_staircase`,
  `exists_isNonnegSignRestricted_rowSum_colSum_iff`,
  `exists_isSignRestricted_rowSum_colSum_iff`,
  `exists_isSignRestricted_rowSum_colSum_iff_exists_isNonnegSignRestricted`,
  `upsilonMatrix`, `sum_rowSum_le_of_isSignRestricted`,
  `sum_rowSum_upsilonMatrix`, `negOneCount_le_oneCount_of_isSignRestricted`,
  `oneCount_sub_negOneCount_le_of_isSignRestricted`,
  `oneCount_sub_negOneCount_upsilonMatrix`.

## Formalization Notes

* Line 178 of `main.tex` writes $\sum_{i=1}^n r_i$ for the sum of all row sums of an $m \times n$
  sign-restricted matrix, immediately clarified in the next sentence as $\sum_i r_i = \sum_j s_j
  \le n$ attained at $R = (n, 0, \ldots, 0)$ of length $m$; formalized with exact row index `Fin m`
  in `sum_rowSum_le_of_isSignRestricted` and `sum_rowSum_upsilonMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Matrix

/-! ### 1. Sign-valued matrices and entry counts -/

section SignValued
variable {α β α' β' R : Type*}

/-- A matrix `A : Matrix α β R` is `{-1, 0, 1}`-valued (`IsSignValued`) if every entry equals
`-1`, `0`, or `1`. -/
def IsSignValued [Zero R] [One R] [Neg R] (A : Matrix α β R) : Prop :=
  ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1

theorem isSignValued_def [Zero R] [One R] [Neg R] (A : Matrix α β R) :
    IsSignValued A ↔ ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := Iff.rfl

@[simp, grind =] theorem isSignValued_iff [Zero R] [One R] [Neg R] {A : Matrix α β R} :
    IsSignValued A ↔ ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := Iff.rfl

/-- Computable decidability of `IsSignValued` on `Fin m × Fin n` matrices with decidable
scalar equality. -/
instance instDecidableIsSignValued {m n : ℕ} [Zero R] [One R] [Neg R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin n) R) : Decidable (IsSignValued A) :=
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) :=
    fun _ ↦ inferInstance
  decidable_of_iff (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) isSignValued_iff.symm

/-- Every `{0, 1}`-valued matrix is `{-1, 0, 1}`-valued. -/
theorem isSignValued_of_isZeroOneValued [Zero R] [One R] [Neg R] {A : Matrix α β R}
    (hA : A.IsZeroOneValued) : IsSignValued A :=
  fun i j ↦ Or.inr (isZeroOneValued_iff.mp hA i j)

/-- The zero matrix is `{-1, 0, 1}`-valued. -/
theorem isSignValued_zero [Zero R] [One R] [Neg R] : IsSignValued (0 : Matrix α β R) :=
  fun _ _ ↦ Or.inr (Or.inl rfl)

/-- Transposing a `{-1, 0, 1}`-valued matrix preserves `IsSignValued`. -/
theorem IsSignValued.transpose [Zero R] [One R] [Neg R] {A : Matrix α β R}
    (hA : IsSignValued A) : IsSignValued Aᵀ := fun i j ↦ hA j i

@[grind =] theorem isSignValued_transpose_iff [Zero R] [One R] [Neg R] {A : Matrix α β R} :
    IsSignValued Aᵀ ↔ IsSignValued A := ⟨fun h i j ↦ h j i, IsSignValued.transpose⟩

/-- Extracting a submatrix preserves `IsSignValued`. -/
theorem IsSignValued.submatrix [Zero R] [One R] [Neg R] {A : Matrix α β R}
    (hA : IsSignValued A) (f : α' → α) (g : β' → β) : IsSignValued (A.submatrix f g) :=
  fun i j ↦ hA (f i) (g j)

/-- Negating a `{-1, 0, 1}`-valued matrix over a subtraction monoid preserves `IsSignValued`. -/
theorem IsSignValued.neg [SubtractionMonoid R] [One R] {A : Matrix α β R}
    (hA : IsSignValued A) : IsSignValued (-A) := fun i j ↦ by
  rcases hA i j with h | h | h
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inl (by simp [h]))
  · exact Or.inl (by simp [h])

/-- An integer matrix is `{-1, 0, 1}`-valued if and only if every entry lies in `[-1, 1]`. -/
theorem isSignValued_int_iff_icc (A : Matrix α β ℤ) :
    IsSignValued A ↔ ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1 := by
  rw [isSignValued_iff]
  exact ⟨fun h i j ↦ by rcases h i j with h' | h' | h' <;> omega,
    fun h i j ↦ by have := h i j; omega⟩

/-- Number of entries equal to `1` in a finite matrix `A`. -/
def oneCount [Fintype α] [Fintype β] [One R] [DecidableEq R] (A : Matrix α β R) : ℕ :=
  (univ.filter fun p : α × β ↦ A p.1 p.2 = 1).card

theorem oneCount_def [Fintype α] [Fintype β] [One R] [DecidableEq R] (A : Matrix α β R) :
    oneCount A = (univ.filter fun p : α × β ↦ A p.1 p.2 = 1).card := rfl

/-- Number of entries equal to `-1` in a finite matrix `A`. -/
def negOneCount [Fintype α] [Fintype β] [One R] [Neg R] [DecidableEq R] (A : Matrix α β R) : ℕ :=
  (univ.filter fun p : α × β ↦ A p.1 p.2 = -1).card

theorem negOneCount_def [Fintype α] [Fintype β] [One R] [Neg R] [DecidableEq R]
    (A : Matrix α β R) : negOneCount A = (univ.filter fun p : α × β ↦ A p.1 p.2 = -1).card := rfl

/-- Number of nonzero entries in a finite matrix `A`. -/
def nonzeroCount [Fintype α] [Fintype β] [Zero R] [DecidableEq R] (A : Matrix α β R) : ℕ :=
  (univ.filter fun p : α × β ↦ A p.1 p.2 ≠ 0).card

theorem nonzeroCount_def [Fintype α] [Fintype β] [Zero R] [DecidableEq R] (A : Matrix α β R) :
    nonzeroCount A = (univ.filter fun p : α × β ↦ A p.1 p.2 ≠ 0).card := rfl

/-- For a `{-1, 0, 1}`-valued integer matrix, the number of nonzero entries equals the sum of its
`1`-count and its `(-1)`-count. -/
theorem IsSignValued.nonzeroCount_eq_oneCount_add_negOneCount [Fintype α] [Fintype β]
    {A : Matrix α β ℤ} (hA : IsSignValued A) : nonzeroCount A = oneCount A + negOneCount A := by
  classical
  rw [nonzeroCount_def, oneCount_def, negOneCount_def, ← card_union_of_disjoint]
  · congr 1; ext ⟨i, j⟩; rcases hA i j with h | h | h <;> simp [h]
  · rw [disjoint_filter]; intro _ _ h1 hm1; omega

/-- For a `{-1, 0, 1}`-valued integer matrix, the sum of all row sums equals
`(# of 1s) - (# of -1s)` in `ℤ`. -/
theorem IsSignValued.sum_rowSum_eq_oneCount_sub_negOneCount [Fintype α] [Fintype β]
    {A : Matrix α β ℤ} (hA : IsSignValued A) :
    ∑ i, A.rowSum i = (oneCount A : ℤ) - (negOneCount A : ℤ) := by
  have hpt : ∀ p : α × β, A p.1 p.2 =
      (if A p.1 p.2 = 1 then (1 : ℤ) else 0) - (if A p.1 p.2 = -1 then (1 : ℤ) else 0) :=
    fun p ↦ by rcases hA p.1 p.2 with h | h | h <;> simp [h]
  calc ∑ i, A.rowSum i = ∑ p : α × β, A p.1 p.2 := by
        simp only [rowSum_apply]
        exact (Fintype.sum_prod_type fun p : α × β ↦ A p.1 p.2).symm
    _ = ∑ p : α × β, ((if A p.1 p.2 = 1 then (1 : ℤ) else 0) -
          (if A p.1 p.2 = -1 then (1 : ℤ) else 0)) := sum_congr rfl fun p _ ↦ hpt p
    _ = (oneCount A : ℤ) - (negOneCount A : ℤ) := by
        rw [sum_sub_distrib]; simp [oneCount_def, negOneCount_def]

end SignValued

/-! ### 2. Partial column sums and partial row sums -/

section PartialSums
variable {m n : ℕ} {R S : Type*}

/-- The `(i, j)` partial column sum `∑_{p ≤ i} A p j` of an `m × n` matrix `A`. -/
def partialColSum [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) : R :=
  ∑ p : Fin m with p ≤ i, A p j

/-- The `(i, j)` partial row sum `∑_{q ≤ j} A i q` of an `m × n` matrix `A`. -/
def partialRowSum [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) : R :=
  ∑ q : Fin n with q ≤ j, A i q

theorem partialColSum_def [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R) :
    partialColSum A = fun i j ↦ ∑ p : Fin m with p ≤ i, A p j := rfl

theorem partialRowSum_def [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R) :
    partialRowSum A = fun i j ↦ ∑ q : Fin n with q ≤ j, A i q := rfl

theorem partialColSum_apply [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : partialColSum A i j = ∑ p : Fin m with p ≤ i, A p j := rfl

theorem partialRowSum_apply [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : partialRowSum A i j = ∑ q : Fin n with q ≤ j, A i q := rfl

@[simp, grind =] theorem zero_partialColSum [AddCommMonoid R] (i : Fin m) (j : Fin n) :
    partialColSum (0 : Matrix (Fin m) (Fin n) R) i j = 0 := by simp [partialColSum_apply]

@[simp, grind =] theorem zero_partialRowSum [AddCommMonoid R] (i : Fin m) (j : Fin n) :
    partialRowSum (0 : Matrix (Fin m) (Fin n) R) i j = 0 := by simp [partialRowSum_apply]

@[simp, grind =] theorem partialColSum_add [AddCommMonoid R] (A B : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    partialColSum (A + B) i j = partialColSum A i j + partialColSum B i j := by
  simp [partialColSum_apply, sum_add_distrib]

@[simp, grind =] theorem partialRowSum_add [AddCommMonoid R] (A B : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    partialRowSum (A + B) i j = partialRowSum A i j + partialRowSum B i j := by
  simp [partialRowSum_apply, sum_add_distrib]

@[simp, grind =] theorem partialColSum_neg [AddCommGroup R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : partialColSum (-A) i j = -(partialColSum A) i j := by
  simp [partialColSum_apply, sum_neg_distrib]

@[simp, grind =] theorem partialRowSum_neg [AddCommGroup R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) : partialRowSum (-A) i j = -(partialRowSum A) i j := by
  simp [partialRowSum_apply, sum_neg_distrib]

@[simp, grind =] theorem partialColSum_sub [AddCommGroup R] (A B : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    partialColSum (A - B) i j = partialColSum A i j - partialColSum B i j := by
  simp [partialColSum_apply, sum_sub_distrib]

@[simp, grind =] theorem partialRowSum_sub [AddCommGroup R] (A B : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    partialRowSum (A - B) i j = partialRowSum A i j - partialRowSum B i j := by
  simp [partialRowSum_apply, sum_sub_distrib]

@[simp, grind =] theorem partialColSum_smul [AddCommMonoid R] [DistribSMul S R] (c : S)
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    partialColSum (c • A) i j = c • partialColSum A i j := by simp [partialColSum_apply, smul_sum]

@[simp, grind =] theorem partialRowSum_smul [AddCommMonoid R] [DistribSMul S R] (c : S)
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    partialRowSum (c • A) i j = c • partialRowSum A i j := by simp [partialRowSum_apply, smul_sum]

@[simp, grind =] theorem partialColSum_transpose [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R)
    (j : Fin n) (i : Fin m) : partialColSum Aᵀ j i = partialRowSum A i j := rfl

@[simp, grind =] theorem partialRowSum_transpose [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R)
    (j : Fin n) (i : Fin m) : partialRowSum Aᵀ j i = partialColSum A i j := rfl

@[simp, grind =] theorem partialColSum_map_intCast [AddCommGroupWithOne R]
    (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    partialColSum (A.map (Int.cast : ℤ → R)) i j = ((partialColSum A i j : ℤ) : R) := by
  simp [partialColSum_apply]

@[simp, grind =] theorem partialRowSum_map_intCast [AddCommGroupWithOne R]
    (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    partialRowSum (A.map (Int.cast : ℤ → R)) i j = ((partialRowSum A i j : ℤ) : R) := by
  simp [partialRowSum_apply]

/-- At row `0`, `partialColSum` equals the top-row entry `A 0 j`. -/
@[simp, grind =] theorem partialColSum_zero [AddCommMonoid R]
    (A : Matrix (Fin (m + 1)) (Fin n) R) (j : Fin n) : partialColSum A 0 j = A 0 j := by
  have hset : univ.filter (fun p : Fin (m + 1) ↦ p ≤ 0) = {0} := by ext; simp
  rw [partialColSum_apply, hset, sum_singleton]

/-- At column `0`, `partialRowSum` equals the leftmost-column entry `A i 0`. -/
@[simp, grind =] theorem partialRowSum_zero [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) : partialRowSum A i 0 = A i 0 :=
  partialColSum_zero Aᵀ i

private lemma filter_le_succ_eq {k : ℕ} (i : Fin k) :
    univ.filter (fun p : Fin (k + 1) ↦ p ≤ i.succ) =
      insert i.succ (univ.filter (fun p : Fin (k + 1) ↦ p ≤ i.castSucc)) := by
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff]
  omega

/-- Step recurrence for `partialColSum` along `Fin.succ`. -/
theorem partialColSum_succ [AddCommMonoid R] (A : Matrix (Fin (m + 1)) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    partialColSum A i.succ j = partialColSum A i.castSucc j + A i.succ j := by
  rw [partialColSum_apply, partialColSum_apply, filter_le_succ_eq i, sum_insert, add_comm]
  simp [Fin.le_def, Fin.val_castSucc]

/-- Step recurrence for `partialRowSum` along `Fin.succ`. -/
theorem partialRowSum_succ [AddCommMonoid R] (A : Matrix (Fin m) (Fin (n + 1)) R)
    (i : Fin m) (j : Fin n) :
    partialRowSum A i j.succ = partialRowSum A i j.castSucc + A i j.succ :=
  partialColSum_succ Aᵀ j i

/-- When `i` dominates all row indices, `partialColSum A i j = A.colSum j`. -/
theorem partialColSum_eq_colSum_of_forall_le [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R)
    {i : Fin m} (hi : ∀ p : Fin m, p ≤ i) (j : Fin n) : partialColSum A i j = A.colSum j := by
  have hset : univ.filter (fun p : Fin m ↦ p ≤ i) = univ := by ext p; simp [hi p]
  rw [partialColSum_apply, colSum_apply, hset]

/-- When `j` dominates all column indices, `partialRowSum A i j = A.rowSum i`. -/
theorem partialRowSum_eq_rowSum_of_forall_le [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) {j : Fin n} (hj : ∀ q : Fin n, q ≤ j) : partialRowSum A i j = A.rowSum i :=
  partialColSum_eq_colSum_of_forall_le Aᵀ hj i

/-- At the bottom row `Fin.last m`, `partialColSum` equals the full column sum `colSum`. -/
@[simp, grind =] theorem partialColSum_last_eq_colSum [AddCommMonoid R]
    (A : Matrix (Fin (m + 1)) (Fin n) R) (j : Fin n) :
    partialColSum A (Fin.last m) j = A.colSum j :=
  partialColSum_eq_colSum_of_forall_le A Fin.le_last j

/-- At the rightmost column `Fin.last n`, `partialRowSum` equals the full row sum `rowSum`. -/
@[simp, grind =] theorem partialRowSum_last_eq_rowSum [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) :
    partialRowSum A i (Fin.last n) = A.rowSum i :=
  partialRowSum_eq_rowSum_of_forall_le A i Fin.le_last

/-- Restricting to a leading `r × s` submatrix via `Fin.castLE` commutes with `partialColSum`. -/
@[simp, grind =] theorem partialColSum_submatrix_castLE [AddCommMonoid R] {r s : ℕ}
    (hr : r ≤ m) (hs : s ≤ n) (A : Matrix (Fin m) (Fin n) R) (i : Fin r) (j : Fin s) :
    partialColSum (A.submatrix (Fin.castLE hr) (Fin.castLE hs)) i j =
      partialColSum A (Fin.castLE hr i) (Fin.castLE hs j) := by
  rw [partialColSum_apply, partialColSum_apply]
  refine sum_bij (fun p _ ↦ Fin.castLE hr p) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ (Fin.castLEEmb hr).injective h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
  · simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_castLE] at hp
    exact ⟨⟨p.1, lt_of_le_of_lt hp i.2⟩,
      by simp only [mem_filter, mem_univ, true_and]; exact Fin.le_def.mpr hp, rfl⟩

/-- Restricting to a leading `r × s` submatrix via `Fin.castLE` commutes with `partialRowSum`. -/
@[simp, grind =] theorem partialRowSum_submatrix_castLE [AddCommMonoid R] {r s : ℕ}
    (hr : r ≤ m) (hs : s ≤ n) (A : Matrix (Fin m) (Fin n) R) (i : Fin r) (j : Fin s) :
    partialRowSum (A.submatrix (Fin.castLE hr) (Fin.castLE hs)) i j =
      partialRowSum A (Fin.castLE hr i) (Fin.castLE hs j) :=
  partialColSum_submatrix_castLE hs hr Aᵀ j i

end PartialSums

/-! ### 3. Sign-restricted, nonnegative sign-restricted, and subpermutation matrices -/

section SignRestricted

/-- An `m × n` integer matrix `A` is **sign-restricted** (`IsSignRestricted`) if its entries lie in
`{-1, 0, 1}`, every partial column sum equals `0` or `1`, and every partial row sum is
nonnegative. -/
def IsSignRestricted {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsSignValued A ∧ (∀ i j, partialColSum A i j = 0 ∨ partialColSum A i j = 1) ∧
    ∀ i j, 0 ≤ partialRowSum A i j

theorem isSignRestricted_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsSignRestricted A ↔ IsSignValued A ∧
      (∀ i j, partialColSum A i j = 0 ∨ partialColSum A i j = 1) ∧
      ∀ i j, 0 ≤ partialRowSum A i j := Iff.rfl

@[simp, grind =] theorem isSignRestricted_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    IsSignRestricted A ↔ IsSignValued A ∧
      (∀ i j, partialColSum A i j = 0 ∨ partialColSum A i j = 1) ∧
      ∀ i j, 0 ≤ partialRowSum A i j := Iff.rfl

/-- Computable decidability of `IsSignRestricted`. -/
instance instDecidableIsSignRestricted {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsSignRestricted A) :=
  have : ∀ i : Fin m, Decidable (∀ j : Fin n,
      partialColSum A i j = 0 ∨ partialColSum A i j = 1) := fun _ ↦ inferInstance
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, 0 ≤ partialRowSum A i j) :=
    fun _ ↦ inferInstance
  decidable_of_iff _ isSignRestricted_iff.symm

/-- Every integer matrix whose partial column sums all lie in `{0, 1}` is `{-1, 0, 1}`-valued. -/
theorem isSignValued_of_partialColSum_eq_zero_or_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hcol : ∀ i j, partialColSum A i j = 0 ∨ partialColSum A i j = 1) : IsSignValued A := by
  rcases m with _ | m
  · intro i; exact i.elim0
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · have h0 := hcol 0 j; rw [partialColSum_zero] at h0; exact Or.inr h0
    · have h1 := hcol i'.succ j; have h2 := hcol i'.castSucc j
      rw [partialColSum_succ] at h1; omega

/-- Characterization of `IsSignRestricted` purely in terms of partial sum inequalities. -/
theorem isSignRestricted_iff_partialSums {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsSignRestricted A ↔
      (∀ i j, 0 ≤ partialColSum A i j ∧ partialColSum A i j ≤ 1) ∧
        ∀ i j, 0 ≤ partialRowSum A i j := by
  have hcol01 : (∀ i j, partialColSum A i j = 0 ∨ partialColSum A i j = 1) ↔
      ∀ i j, 0 ≤ partialColSum A i j ∧ partialColSum A i j ≤ 1 :=
    ⟨fun h i j ↦ by rcases h i j with h' | h' <;> omega,
      fun h i j ↦ by have := h i j; omega⟩
  rw [isSignRestricted_iff, ← hcol01]
  exact ⟨fun ⟨_, hc, hr⟩ ↦ ⟨hc, hr⟩,
    fun ⟨hc, hr⟩ ↦ ⟨isSignValued_of_partialColSum_eq_zero_or_one hc, hc, hr⟩⟩

/-- An `m × n` integer matrix `A` is a **nonnegative sign-restricted matrix**
(`IsNonnegSignRestricted`) if it is both sign-restricted and `{0, 1}`-valued. -/
def IsNonnegSignRestricted {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsSignRestricted A ∧ A.IsZeroOneValued

theorem isNonnegSignRestricted_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsNonnegSignRestricted A ↔ IsSignRestricted A ∧ A.IsZeroOneValued := Iff.rfl

/-- Computable decidability of `IsNonnegSignRestricted`. -/
instance instDecidableIsNonnegSignRestricted {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsNonnegSignRestricted A) :=
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, A i j = 0 ∨ A i j = 1) :=
    fun _ ↦ inferInstance
  have : Decidable A.IsZeroOneValued :=
    decidable_of_iff (∀ i j, A i j = 0 ∨ A i j = 1) isZeroOneValued_iff.symm
  decidable_of_iff (IsSignRestricted A ∧ A.IsZeroOneValued) (isNonnegSignRestricted_def A).symm

theorem IsNonnegSignRestricted.isSignRestricted {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsNonnegSignRestricted A) : IsSignRestricted A := hA.1

theorem IsNonnegSignRestricted.isZeroOneValued {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsNonnegSignRestricted A) : A.IsZeroOneValued := hA.2

/-- A matrix `A` is a nonnegative sign-restricted matrix if and only if it is `{0, 1}`-valued and
every column sum is at most `1`. -/
@[simp, grind =] theorem isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} :
    IsNonnegSignRestricted A ↔ A.IsZeroOneValued ∧ ∀ j, A.colSum j ≤ 1 := by
  rw [isNonnegSignRestricted_def, isSignRestricted_iff]
  refine ⟨fun ⟨⟨_, hcol, _⟩, h01⟩ ↦ ⟨h01, fun j ↦ ?_⟩,
    fun ⟨h01, hcol⟩ ↦ ⟨⟨(isSignValued_of_isZeroOneValued h01), fun i j ↦ ?_, fun i j ↦ ?_⟩, h01⟩⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [colSum_apply]
    · have heq := partialColSum_eq_colSum_of_forall_le A
        (i := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
        (fun p ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt p.2)) j
      rcases hcol ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j with h0 | h1 <;> omega
  · have hnn : ∀ p : Fin m, 0 ≤ A p j := fun p ↦ by
      rcases isZeroOneValued_iff.mp h01 p j with h | h <;> omega
    have hlo : 0 ≤ partialColSum A i j := sum_nonneg fun p _ ↦ hnn p
    have hhi : partialColSum A i j ≤ A.colSum j := sum_le_univ_sum_of_nonneg hnn
    have hj := hcol j; omega
  · exact sum_nonneg fun q _ ↦ by rcases isZeroOneValued_iff.mp h01 i q with h | h <;> omega

/-- A matrix `A : Matrix α β R` is a **subpermutation matrix** (`IsSubpermutationMatrix`) if it
is the `{0, 1}` indicator matrix `f.toMatrix` of some partial bijection `f : α ≃. β`. -/
def IsSubpermutationMatrix {α β R : Type*} [DecidableEq β] [Zero R] [One R]
    (A : Matrix α β R) : Prop := ∃ f : α ≃. β, f.toMatrix = A

theorem isSubpermutationMatrix_def {α β R : Type*} [DecidableEq β] [Zero R] [One R]
    (A : Matrix α β R) : IsSubpermutationMatrix A ↔ ∃ f : α ≃. β, f.toMatrix = A := Iff.rfl

@[simp, grind =] theorem isSubpermutationMatrix_iff {α β R : Type*} [DecidableEq β]
    [Zero R] [One R] {A : Matrix α β R} :
    IsSubpermutationMatrix A ↔ ∃ f : α ≃. β, f.toMatrix = A := Iff.rfl

/-- Every zero matrix is a subpermutation matrix. -/
theorem isSubpermutationMatrix_zero {α β R : Type*} [DecidableEq β] [Zero R] [One R] :
    IsSubpermutationMatrix (0 : Matrix α β R) := ⟨⊥, PEquiv.toMatrix_bot⟩

/-- Every permutation matrix is a subpermutation matrix. -/
theorem isSubpermutationMatrix_of_isPermutationMatrix {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    {A : Matrix ι ι R} (hA : A.IsPermutationMatrix) : IsSubpermutationMatrix A := by
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_def A).mp hA; exact ⟨σ.toPEquiv, rfl⟩

private lemma eq_of_apply_eq_one_of_sum_le_one {γ : Type*} [Fintype γ] {v : γ → ℤ}
    (hnn : ∀ x, 0 ≤ v x) (hsum : ∑ x, v x ≤ 1) {x₁ x₂ : γ} (h₁ : v x₁ = 1) (h₂ : v x₂ = 1) :
    x₁ = x₂ := by
  classical
  by_contra hne
  have h2 : (2 : ℤ) ≤ ∑ x, v x :=
    calc (2 : ℤ) = ∑ x ∈ ({x₁, x₂} : Finset γ), v x := by rw [sum_pair hne, h₁, h₂]; norm_num
      _ ≤ ∑ x, v x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hnn x
  omega

/-- Over `ℤ` on finite index types, a matrix is a subpermutation matrix if and only if it is
`{0, 1}`-valued and every row sum and column sum is at most `1`. -/
theorem isSubpermutationMatrix_int_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℤ} :
    IsSubpermutationMatrix A ↔
      A.IsZeroOneValued ∧ (∀ i, A.rowSum i ≤ 1) ∧ ∀ j, A.colSum j ≤ 1 := by
  classical
  refine ⟨?_, fun ⟨h01, hrow, hcol⟩ ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    refine ⟨isZeroOneValued_iff.mpr fun i j ↦ by
        simp only [PEquiv.toMatrix_apply]; split_ifs <;> simp,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [rowSum_apply]; rcases hfi : f i with _ | b <;> simp [PEquiv.toMatrix_apply, hfi]
    · rw [colSum_apply]
      have hmem : ∀ i, j ∈ f i ↔ i ∈ f.symm j := fun _ ↦ f.mem_iff_mem.symm
      simp_rw [PEquiv.toMatrix_apply, hmem]
      rcases f.symm j with _ | a <;> simp
  · have h01' := isZeroOneValued_iff.mp h01
    have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by rcases h01' i j with h | h <;> omega
    have hru : ∀ i j₁ j₂, A i j₁ = 1 → A i j₂ = 1 → j₁ = j₂ := fun i _ _ ↦
      eq_of_apply_eq_one_of_sum_le_one (hnn i) (hrow i)
    have hcu : ∀ j i₁ i₂, A i₁ j = 1 → A i₂ j = 1 → i₁ = i₂ := fun j _ _ ↦
      eq_of_apply_eq_one_of_sum_le_one (fun i ↦ hnn i j) (hcol j)
    have hl : ∀ i j,
        (if h : ∃ j', A i j' = 1 then some (Classical.choose h) else none) = some j ↔
          A i j = 1 := fun i j ↦ by
      split_ifs with h
      · exact Option.some_inj.trans ⟨fun heq ↦ heq ▸ Classical.choose_spec h,
          hru i _ j (Classical.choose_spec h)⟩
      · exact ⟨by simp, fun hij ↦ False.elim (h ⟨j, hij⟩)⟩
    have hr : ∀ i j,
        (if h : ∃ i', A i' j = 1 then some (Classical.choose h) else none) = some i ↔
          A i j = 1 := fun i j ↦ by
      split_ifs with h
      · exact Option.some_inj.trans ⟨fun heq ↦ heq ▸ Classical.choose_spec h,
          hcu j _ i (Classical.choose_spec h)⟩
      · exact ⟨by simp, fun hij ↦ False.elim (h ⟨i, hij⟩)⟩
    let f : α ≃. β :=
      { toFun := fun i ↦ if h : ∃ j, A i j = 1 then some (Classical.choose h) else none
        invFun := fun j ↦ if h : ∃ i, A i j = 1 then some (Classical.choose h) else none
        inv := fun i j ↦ (hr i j).trans (hl i j).symm }
    refine ⟨f, Matrix.ext fun i j ↦ ?_⟩
    rw [PEquiv.toMatrix_apply]
    change (if (if h : ∃ j', A i j' = 1 then some (Classical.choose h) else none) = some j
      then (1 : ℤ) else 0) = A i j
    rcases h01' i j with h | h <;> simp [hl i j, h]

/-- Every `m × n` integer subpermutation matrix is a nonnegative sign-restricted matrix. -/
theorem IsSubpermutationMatrix.isNonnegSignRestricted {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsSubpermutationMatrix A) : IsNonnegSignRestricted A := by
  obtain ⟨h01, _, hcol⟩ := isSubpermutationMatrix_int_iff.mp hA
  exact isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one.mpr ⟨h01, hcol⟩

/-- Every `m × n` integer subpermutation matrix is sign-restricted. -/
theorem IsSubpermutationMatrix.isSignRestricted {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsSubpermutationMatrix A) : IsSignRestricted A :=
  hA.isNonnegSignRestricted.isSignRestricted

/-- Every `n × n` integer permutation matrix is a nonnegative sign-restricted matrix. -/
theorem isNonnegSignRestricted_of_isPermutationMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsPermutationMatrix) : IsNonnegSignRestricted A :=
  (isSubpermutationMatrix_of_isPermutationMatrix hA).isNonnegSignRestricted

/-- Every `n × n` integer permutation matrix is sign-restricted. -/
theorem isSignRestricted_of_isPermutationMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsPermutationMatrix) : IsSignRestricted A :=
  (isNonnegSignRestricted_of_isPermutationMatrix hA).isSignRestricted

/-- The zero `m × n` integer matrix is a nonnegative sign-restricted matrix. -/
theorem isNonnegSignRestricted_zero {m n : ℕ} :
    IsNonnegSignRestricted (0 : Matrix (Fin m) (Fin n) ℤ) :=
  isSubpermutationMatrix_zero.isNonnegSignRestricted

/-- The zero `m × n` integer matrix is sign-restricted. -/
theorem isSignRestricted_zero {m n : ℕ} :
    IsSignRestricted (0 : Matrix (Fin m) (Fin n) ℤ) :=
  isNonnegSignRestricted_zero.isSignRestricted

end SignRestricted

/-! ### 4. Structural properties, column alternation, and benchmark examples -/

section StructuralProperties

private lemma sum_le_eq_take_ofFn_sum {m : ℕ} (v : Fin m → ℤ) (i : Fin m) :
    (∑ p : Fin m with p ≤ i, v p) = ((List.ofFn v).take (i.1 + 1)).sum := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [List.ofFn_succ, sum_filter, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [Fin.le_zero_iff, ite_true, Fin.succ_ne_zero, ite_false, sum_const_zero,
        add_zero, Fin.val_zero, zero_add, List.take_succ_cons, List.take_zero, List.sum_singleton]
    · simp only [Fin.zero_le, ite_true, Fin.succ_le_succ_iff, ← sum_filter, Fin.val_succ,
        List.take_succ_cons, List.sum_cons, ih (fun p ↦ v p.succ) i']

private lemma take_ofFn_sum_eq_zero_or_one {m : ℕ} {v : Fin m → ℤ}
    (hv_pref : ∀ i : Fin m,
      (∑ p : Fin m with p ≤ i, v p) = 0 ∨ (∑ p : Fin m with p ≤ i, v p) = 1)
    (k : ℕ) (hk : k ≤ (List.ofFn v).length) :
    ((List.ofFn v).take k).sum = 0 ∨ ((List.ofFn v).take k).sum = 1 := by
  rw [List.length_ofFn] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hi : k - 1 < m := by omega
    have hsum := sum_le_eq_take_ofFn_sum v ⟨k - 1, hi⟩
    simp only [Nat.sub_add_cancel hkpos] at hsum
    exact hsum ▸ hv_pref ⟨k - 1, hi⟩

private lemma isChain_left_of_append {α : Type*} {R : α → α → Prop} :
    ∀ (l₁ l₂ : List α), (l₁ ++ l₂).IsChain R → l₁.IsChain R
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | a :: b :: rest, l₂, h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
    exact ⟨h.1, isChain_left_of_append (b :: rest) l₂ h.2⟩

private lemma getLast_append_singleton {α : Type*} :
    ∀ (l : List α) (a : α) (h : l ++ [a] ≠ []), (l ++ [a]).getLast h = a
  | [], _, _ => rfl
  | _ :: rest, a, _ => by
    have hne : rest ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    exact (List.getLast_cons hne).trans (getLast_append_singleton rest a hne)

namespace IsSignRestricted
variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}

theorem isSignValued (hA : IsSignRestricted A) : IsSignValued A := hA.1

theorem entry_mem (hA : IsSignRestricted A) (i : Fin m) (j : Fin n) :
    A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := hA.1 i j

theorem entry_ge_neg_one (hA : IsSignRestricted A) (i : Fin m) (j : Fin n) : -1 ≤ A i j :=
  ((isSignValued_int_iff_icc A).mp hA.1 i j).1

theorem entry_le_one (hA : IsSignRestricted A) (i : Fin m) (j : Fin n) : A i j ≤ 1 :=
  ((isSignValued_int_iff_icc A).mp hA.1 i j).2

theorem partialColSum_eq_zero_or_one (hA : IsSignRestricted A) (i : Fin m) (j : Fin n) :
    partialColSum A i j = 0 ∨ partialColSum A i j = 1 := hA.2.1 i j

theorem partialColSum_nonneg (hA : IsSignRestricted A) (i : Fin m) (j : Fin n) :
    0 ≤ partialColSum A i j := by rcases hA.partialColSum_eq_zero_or_one i j with h | h <;> omega

theorem partialColSum_le_one (hA : IsSignRestricted A) (i : Fin m) (j : Fin n) :
    partialColSum A i j ≤ 1 := by rcases hA.partialColSum_eq_zero_or_one i j with h | h <;> omega

theorem partialRowSum_nonneg (hA : IsSignRestricted A) (i : Fin m) (j : Fin n) :
    0 ≤ partialRowSum A i j := hA.2.2 i j

/-- Every entry in the top row (`0 : Fin (m + 1)`) of a sign-restricted matrix is `0` or `1`. -/
theorem first_row_eq_zero_or_one {A : Matrix (Fin (m + 1)) (Fin n) ℤ} (hA : IsSignRestricted A)
    (j : Fin n) : A 0 j = 0 ∨ A 0 j = 1 := by
  simpa only [partialColSum_zero] using hA.partialColSum_eq_zero_or_one 0 j

/-- When `0 < m`, every entry in row `⟨0, hm⟩` of a sign-restricted matrix is `0` or `1`. -/
theorem apply_first_row_eq_zero_or_one (hA : IsSignRestricted A) (hm : 0 < m) (j : Fin n) :
    A ⟨0, hm⟩ j = 0 ∨ A ⟨0, hm⟩ j = 1 := by
  have hset : univ.filter (fun p : Fin m ↦ p ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
    ext p; simp [Fin.le_def, Fin.ext_iff]
  simpa only [partialColSum_apply, hset, sum_singleton] using
    hA.partialColSum_eq_zero_or_one ⟨0, hm⟩ j

/-- Every entry in the leftmost column (`0 : Fin (n + 1)`) of a sign-restricted matrix is `0` or
`1`. -/
theorem first_col_eq_zero_or_one {A : Matrix (Fin m) (Fin (n + 1)) ℤ} (hA : IsSignRestricted A)
    (i : Fin m) : A i 0 = 0 ∨ A i 0 = 1 := by
  have hnn : 0 ≤ A i 0 := by simpa only [partialRowSum_zero] using hA.partialRowSum_nonneg i 0
  rcases hA.entry_mem i 0 with h | h | h <;> omega

/-- When `0 < n`, every entry in column `⟨0, hn⟩` of a sign-restricted matrix is `0` or `1`. -/
theorem apply_first_col_eq_zero_or_one (hA : IsSignRestricted A) (hn : 0 < n) (i : Fin m) :
    A i ⟨0, hn⟩ = 0 ∨ A i ⟨0, hn⟩ = 1 := by
  have hset : univ.filter (fun q : Fin n ↦ q ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
    ext q; simp [Fin.le_def, Fin.ext_iff]
  have hnn : 0 ≤ A i ⟨0, hn⟩ := by
    simpa only [partialRowSum_apply, hset, sum_singleton] using hA.partialRowSum_nonneg i ⟨0, hn⟩
  rcases hA.entry_mem i ⟨0, hn⟩ with h | h | h <;> omega

/-- Every full column sum of a sign-restricted matrix equals `0` or `1`. -/
theorem colSum_eq_zero_or_one (hA : IsSignRestricted A) (j : Fin n) :
    A.colSum j = 0 ∨ A.colSum j = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl (by simp [colSum_apply])
  · rw [← partialColSum_eq_colSum_of_forall_le A
      (i := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      (fun p ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt p.2)) j]
    exact hA.partialColSum_eq_zero_or_one ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j

theorem colSum_nonneg (hA : IsSignRestricted A) (j : Fin n) : 0 ≤ A.colSum j := by
  rcases hA.colSum_eq_zero_or_one j with h | h <;> omega

theorem colSum_le_one (hA : IsSignRestricted A) (j : Fin n) : A.colSum j ≤ 1 := by
  rcases hA.colSum_eq_zero_or_one j with h | h <;> omega

/-- If column `j` of a sign-restricted matrix `A` has full column sum `1`, then its sequence of
nonzero entries (read top to bottom) is a `1`-starting, `1`-ending alternating sign list. -/
theorem isAlternatingOneList_col_of_colSum_eq_one (hA : IsSignRestricted A) {j : Fin n}
    (hj : A.colSum j = 1) :
    List.IsAlternatingOneList (nonzeroVecEntries (fun i ↦ A i j)) := by
  rw [nonzeroVecEntries_def]
  have hmem : ∀ x ∈ List.ofFn (fun i ↦ A i j), x = -1 ∨ x = 0 ∨ x = 1 := by
    simp only [List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact hA.entry_mem i j
  have hpref := take_ofFn_sum_eq_zero_or_one (fun i ↦ hA.partialColSum_eq_zero_or_one i j)
  have hsum : (List.ofFn (fun i ↦ A i j)).sum = 1 := by
    rw [List.sum_ofFn, ← colSum_apply]; exact hj
  exact ((List.isAlternatingOneList_filter_iff _).mp ⟨hmem, hpref, hsum⟩).2

private theorem isAlternatingOneList_col_append_one_of_colSum_eq_zero
    (hA : IsSignRestricted A) {j : Fin n} (hj : A.colSum j = 0) :
    List.IsAlternatingOneList (nonzeroVecEntries (fun i ↦ A i j) ++ [1]) := by
  have hfilt : (List.ofFn (fun i ↦ A i j) ++ [1]).filter (· ≠ 0) =
      nonzeroVecEntries (fun i ↦ A i j) ++ [1] := by
    rw [List.filter_append, ← nonzeroVecEntries_def]; rfl
  rw [← hfilt]
  have hmem : ∀ x ∈ List.ofFn (fun i ↦ A i j) ++ [1], x = -1 ∨ x = 0 ∨ x = 1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx1; exact hA.entry_mem i j
    · exact Or.inr (Or.inr (List.mem_singleton.mp hx2))
  have hsum0 : (List.ofFn (fun i ↦ A i j)).sum = 0 := by
    rw [List.sum_ofFn, ← colSum_apply]; exact hj
  have hsum : (List.ofFn (fun i ↦ A i j) ++ [1]).sum = 1 := by simp [hsum0]
  have hpref : ∀ k : ℕ, k ≤ (List.ofFn (fun i ↦ A i j) ++ [1]).length →
      ((List.ofFn (fun i ↦ A i j) ++ [1]).take k).sum = 0 ∨
        ((List.ofFn (fun i ↦ A i j) ++ [1]).take k).sum = 1 := by
    intro k hk
    by_cases hkl : k ≤ (List.ofFn (fun i ↦ A i j)).length
    · rw [List.take_append_of_le_length hkl]
      exact take_ofFn_sum_eq_zero_or_one (fun i ↦ hA.partialColSum_eq_zero_or_one i j) k hkl
    · have hkeq : k = (List.ofFn (fun i ↦ A i j) ++ [1]).length := by
        simp only [List.length_append, List.length_singleton] at hk ⊢; omega
      rw [hkeq, List.take_length, hsum]
      exact Or.inr rfl
  exact ((List.isAlternatingOneList_filter_iff _).mp ⟨hmem, hpref, hsum⟩).2

private theorem col_decomp_of_colSum_eq_zero (hA : IsSignRestricted A) {j : Fin n}
    (hj : A.colSum j = 0) :
    nonzeroVecEntries (fun i ↦ A i j) = [] ∨
      ∃ m' : List ℤ, List.IsAlternatingOneList m' ∧
        nonzeroVecEntries (fun i ↦ A i j) = m' ++ [-1] := by
  set l := nonzeroVecEntries (fun i ↦ A i j)
  have hrev : List.IsAlternatingOneList (1 :: l.reverse) := by
    simpa using (hA.isAlternatingOneList_col_append_one_of_colSum_eq_zero hj).reverse
  generalize h1r : (1 :: l.reverse : List ℤ) = u at hrev
  rcases hrev with _ | @⟨m'', hm''⟩
  · injection h1r with _ hr
    exact Or.inl (List.reverse_eq_nil_iff.mp hr)
  · injection h1r with _ hr
    refine Or.inr ⟨m''.reverse, hm''.reverse, ?_⟩
    simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse hr

/-- In any column `j` of a sign-restricted matrix `A`, every nonzero entry is `1` or `-1`, the
first nonzero entry (if any) is `1`, and consecutive nonzero entries alternate in sign
(`a + b = 0`). -/
theorem col_nonzero_alternating (hA : IsSignRestricted A) (j : Fin n) :
    (∀ x ∈ nonzeroVecEntries (fun i ↦ A i j), x = 1 ∨ x = -1) ∧
      (∀ h : nonzeroVecEntries (fun i ↦ A i j) ≠ [],
        (nonzeroVecEntries (fun i ↦ A i j)).head h = 1) ∧
      (nonzeroVecEntries (fun i ↦ A i j)).IsChain (fun a b ↦ a + b = 0) := by
  rcases hA.colSum_eq_zero_or_one j with hj0 | hj1
  · have happ := hA.isAlternatingOneList_col_append_one_of_colSum_eq_zero hj0
    refine ⟨fun x hx ↦ (happ.mem_neg_one_or_one (List.mem_append_left [1] hx)).symm, ?_,
      (isChain_left_of_append _ [1] happ.isChain_neg).imp fun _ _ h ↦ by omega⟩
    rcases hA.col_decomp_of_colSum_eq_zero hj0 with hnil | ⟨m', hm', hlm⟩
    · exact fun hne ↦ absurd hnil hne
    · rw [hlm]; rcases hm' with _ | _ <;> exact fun _ ↦ rfl
  · have hl := hA.isAlternatingOneList_col_of_colSum_eq_one hj1
    exact ⟨fun x hx ↦ (hl.mem_neg_one_or_one hx).symm, fun _ ↦ hl.head,
      hl.isChain_neg.imp fun _ _ h ↦ by omega⟩

/-- Column `j` of a sign-restricted matrix `A` has full column sum `1` if and only if it has a
nonzero entry and its last nonzero entry is `1`. -/
theorem colSum_eq_one_iff_getLast (hA : IsSignRestricted A) (j : Fin n) :
    A.colSum j = 1 ↔
      ∃ h : nonzeroVecEntries (fun i ↦ A i j) ≠ [],
        (nonzeroVecEntries (fun i ↦ A i j)).getLast h = 1 := by
  refine ⟨fun hj1 ↦ ?_, ?_⟩
  · have hl := hA.isAlternatingOneList_col_of_colSum_eq_one hj1
    exact ⟨hl.ne_nil, hl.getLast⟩
  · rintro ⟨hne, hlast⟩
    rcases hA.colSum_eq_zero_or_one j with hj0 | hj1
    · rcases hA.col_decomp_of_colSum_eq_zero hj0 with hnil | ⟨m', _, hlm⟩
      · exact absurd hnil hne
      · have hlast' : (nonzeroVecEntries (fun i ↦ A i j)).getLast hne = -1 := by
          clear hlast; revert hne; rw [hlm]
          exact fun h ↦ getLast_append_singleton m' (-1) h
        omega
    · exact hj1

/-- Column `j` of a sign-restricted matrix `A` has full column sum `0` if and only if either all
its entries are `0` or its last nonzero entry is `-1`. -/
theorem colSum_eq_zero_iff_getLast (hA : IsSignRestricted A) (j : Fin n) :
    A.colSum j = 0 ↔
      nonzeroVecEntries (fun i ↦ A i j) = [] ∨
        ∃ h : nonzeroVecEntries (fun i ↦ A i j) ≠ [],
          (nonzeroVecEntries (fun i ↦ A i j)).getLast h = -1 := by
  refine ⟨fun hj0 ↦ ?_, fun h0 ↦ ?_⟩
  · rcases hA.col_decomp_of_colSum_eq_zero hj0 with hnil | ⟨m', _, hlm⟩
    · exact Or.inl hnil
    · refine Or.inr ?_
      rw [hlm]
      exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        getLast_append_singleton m' (-1) _⟩
  · rcases hA.colSum_eq_zero_or_one j with hj0 | hj1
    · exact hj0
    · obtain ⟨hne', hlast'⟩ := (hA.colSum_eq_one_iff_getLast j).mp hj1
      rcases h0 with hnil | ⟨hne, hlast⟩
      · exact absurd hnil hne'
      · have heq : (nonzeroVecEntries (fun i ↦ A i j)).getLast hne =
            (nonzeroVecEntries (fun i ↦ A i j)).getLast hne' := rfl
        omega

/-- The nonzero entries of column `j` in a sign-restricted matrix `A` form a
`List.IsAlternatingOneList` if and only if `A.colSum j = 1`. -/
theorem isAlternatingOneList_col_iff_colSum_eq_one (hA : IsSignRestricted A) (j : Fin n) :
    List.IsAlternatingOneList (nonzeroVecEntries (fun i ↦ A i j)) ↔ A.colSum j = 1 :=
  ⟨fun hl ↦ (hA.colSum_eq_one_iff_getLast j).mpr ⟨hl.ne_nil, hl.getLast⟩,
    hA.isAlternatingOneList_col_of_colSum_eq_one⟩

/-- When `0 < n`, the first column `⟨0, hn⟩` of a sign-restricted matrix has column sum at most
`1`. -/
theorem colSum_first_col_le_one (hA : IsSignRestricted A) (hn : 0 < n) :
    A.colSum ⟨0, hn⟩ ≤ 1 := hA.colSum_le_one ⟨0, hn⟩

/-- When `0 < n`, the first column `⟨0, hn⟩` of a sign-restricted matrix contains at most one `1`.
-/
theorem card_first_col_eq_one_le_one (hA : IsSignRestricted A) (hn : 0 < n) :
    (univ.filter fun i : Fin m ↦ A i ⟨0, hn⟩ = 1).card ≤ 1 := by
  have hpt : ∀ i : Fin m, A i ⟨0, hn⟩ = if A i ⟨0, hn⟩ = 1 then 1 else 0 := fun i ↦ by
    rcases hA.apply_first_col_eq_zero_or_one hn i with h | h <;> simp [h]
  have hcs : A.colSum ⟨0, hn⟩ = ((univ.filter fun i : Fin m ↦ A i ⟨0, hn⟩ = 1).card : ℤ) := by
    rw [colSum_apply, sum_congr rfl fun i _ ↦ hpt i]; simp
  have hle := hA.colSum_first_col_le_one hn; omega

/-- When `0 < n`, the first column `⟨0, hn⟩` of a sign-restricted matrix contains at most one
nonzero entry. -/
theorem card_first_col_ne_zero_le_one (hA : IsSignRestricted A) (hn : 0 < n) :
    (univ.filter fun i : Fin m ↦ A i ⟨0, hn⟩ ≠ 0).card ≤ 1 := by
  have hset : (univ.filter fun i : Fin m ↦ A i ⟨0, hn⟩ ≠ 0) =
      univ.filter fun i : Fin m ↦ A i ⟨0, hn⟩ = 1 := by
    ext i; rcases hA.apply_first_col_eq_zero_or_one hn i with h | h <;> simp [h]
  rw [hset]; exact hA.card_first_col_eq_one_le_one hn

/-- Every full row sum of a sign-restricted matrix is nonnegative. -/
theorem rowSum_nonneg (hA : IsSignRestricted A) (i : Fin m) : 0 ≤ A.rowSum i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rowSum_apply]
  · rw [← partialRowSum_eq_rowSum_of_forall_le A i
      (j := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (fun q ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt q.2))]
    exact hA.partialRowSum_nonneg i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Every full row sum of an `m × n` sign-restricted matrix is at most `n`. -/
theorem rowSum_le_cols (hA : IsSignRestricted A) (i : Fin m) : A.rowSum i ≤ n := by
  rw [rowSum_apply]
  calc ∑ j : Fin n, A i j ≤ ∑ _j : Fin n, (1 : ℤ) := sum_le_sum fun j _ ↦ hA.entry_le_one i j
    _ = n := by simp

/-- For any sign-restricted matrix `A`, the sum of all row sums equals the number of columns whose
column sum is `1`. -/
theorem sum_rowSum_eq_card_colSum_eq_one (hA : IsSignRestricted A) :
    ∑ i, A.rowSum i = (univ.filter fun j : Fin n ↦ A.colSum j = 1).card := by
  rw [sum_rowSum_eq_sum_colSum]
  have hpt : ∀ j : Fin n, A.colSum j = if A.colSum j = 1 then 1 else 0 := fun j ↦ by
    rcases hA.colSum_eq_zero_or_one j with h | h <;> simp [h]
  rw [sum_congr rfl fun j _ ↦ hpt j]; simp

/-- Any leading `r × s` submatrix of a sign-restricted matrix is sign-restricted. -/
theorem submatrix_castLE {r s : ℕ} (hA : IsSignRestricted A) (hr : r ≤ m) (hs : s ≤ n) :
    IsSignRestricted (A.submatrix (Fin.castLE hr) (Fin.castLE hs)) :=
  isSignRestricted_iff.mpr ⟨hA.isSignValued.submatrix _ _,
    fun i j ↦ by rw [partialColSum_submatrix_castLE]; exact hA.partialColSum_eq_zero_or_one _ _,
    fun i j ↦ by rw [partialRowSum_submatrix_castLE]; exact hA.partialRowSum_nonneg _ _⟩

/-- If every partial row sum of a sign-restricted matrix `A` equals `0` or `1`, then `Aᵀ` is also
sign-restricted. -/
theorem transpose_of_partialRowSum_eq_zero_or_one (hA : IsSignRestricted A)
    (hrow : ∀ i j, partialRowSum A i j = 0 ∨ partialRowSum A i j = 1) :
    IsSignRestricted Aᵀ :=
  isSignRestricted_iff.mpr
    ⟨hA.isSignValued.transpose, fun j i ↦ hrow i j, fun j i ↦ hA.partialColSum_nonneg i j⟩

/-- If every partial row sum of `A` equals `0` or `1`, then every full row sum of `A` equals `0`
or `1`. -/
theorem rowSum_eq_zero_or_one_of_partialRowSum (hA : IsSignRestricted A)
    (hrow : ∀ i j, partialRowSum A i j = 0 ∨ partialRowSum A i j = 1) (i : Fin m) :
    A.rowSum i = 0 ∨ A.rowSum i = 1 :=
  (hA.transpose_of_partialRowSum_eq_zero_or_one hrow).colSum_eq_zero_or_one i

end IsSignRestricted

/-- Every alternating sign matrix is sign-restricted. -/
theorem isSignRestricted_of_isAlternatingSign {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsAlternatingSign) : IsSignRestricted A := by
  obtain ⟨hent, hrowp, hcolp, _, _⟩ := (isAlternatingSign_iff A).mp hA
  refine ⟨hent, hcolp, fun i j ↦ ?_⟩
  rw [partialRowSum_apply]
  rcases hrowp i j with h | h <;> omega

/-- A square integer matrix is an alternating sign matrix if and only if it is sign-restricted,
all partial row sums lie in `{0, 1}`, and all full row and column sums equal `1`. -/
theorem isSignRestricted_and_partialRowSum_and_sums_iff_isAlternatingSign {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) :
    (IsSignRestricted A ∧ (∀ i j, partialRowSum A i j = 0 ∨ partialRowSum A i j = 1) ∧
      (∀ i, A.rowSum i = 1) ∧ ∀ j, A.colSum j = 1) ↔ A.IsAlternatingSign := by
  rw [isSignRestricted_iff, isAlternatingSign_iff]
  simp only [partialRowSum_apply, partialColSum_apply, rowSum_apply, colSum_apply]
  exact ⟨fun ⟨⟨hent, hcolp, _⟩, hrowp, hrow, hcol⟩ ↦ ⟨hent, hrowp, hcolp, hrow, hcol⟩,
    fun ⟨hent, hrowp, hcolp, hrow, hcol⟩ ↦
      ⟨⟨hent, hcolp, fun i j ↦ by rcases hrowp i j with h | h <;> omega⟩, hrowp, hrow, hcol⟩⟩

/-- Any leading `r × s` submatrix (`Fin.castLE`) of a matrix satisfying `IsAlternatingSign` is
sign-restricted. -/
theorem isSignRestricted_submatrix_castLE_of_isAlternatingSign {n r s : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsAlternatingSign) (hr : r ≤ n) (hs : s ≤ n) :
    IsSignRestricted (A.submatrix (Fin.castLE hr) (Fin.castLE hs)) :=
  (isSignRestricted_of_isAlternatingSign hA).submatrix_castLE hr hs

/-- Any leading `r × s` submatrix (`Fin.castLE`) of a bundled `AlternatingSignMatrix` is
sign-restricted. -/
theorem AlternatingSignMatrix_isSignRestricted_submatrix_castLE {n r s : ℕ}
    (A : AlternatingSignMatrix n) (hr : r ≤ n) (hs : s ≤ n) :
    IsSignRestricted (A.toMatrix.submatrix (Fin.castLE hr) (Fin.castLE hs)) :=
  isSignRestricted_submatrix_castLE_of_isAlternatingSign A.isAlternatingSign hr hs

/-- A `1 × n` integer matrix is sign-restricted if and only if it is `{0, 1}`-valued. -/
@[grind =] theorem isSignRestricted_fin_one_iff {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ} :
    IsSignRestricted A ↔ A.IsZeroOneValued := by
  refine ⟨fun hA ↦ isZeroOneValued_iff.mpr fun i j ↦ ?_, fun h01 ↦ ?_⟩
  · rw [Fin.eq_zero i]; exact hA.first_row_eq_zero_or_one j
  · refine (isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one.mpr ⟨h01, fun j ↦ ?_⟩).1
    rw [colSum_apply, Fin.sum_univ_one]
    rcases isZeroOneValued_iff.mp h01 0 j with h | h <;> omega

/-- A `1 × n` integer matrix is a nonnegative sign-restricted matrix if and only if it is
`{0, 1}`-valued. -/
@[grind =] theorem isNonnegSignRestricted_fin_one_iff {n : ℕ}
    {A : Matrix (Fin 1) (Fin n) ℤ} : IsNonnegSignRestricted A ↔ A.IsZeroOneValued := by
  rw [isNonnegSignRestricted_def, isSignRestricted_fin_one_iff, and_self]

/-- First concrete benchmark sign-restricted matrix `((0, 1, 1), (1, -1, 0), (0, 1, -1))` of size
`3 × 3`. -/
def exOneA1 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, 1, 1], ![1, -1, 0], ![0, 1, -1]]

/-- Second concrete benchmark sign-restricted matrix
`((0, 1, 0, 1), (1, -1, 1, -1), (0, 1, -1, 1))` of size `3 × 4`. -/
def exOneA2 : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, 0, 1], ![1, -1, 1, -1], ![0, 1, -1, 1]]

/-- Third concrete benchmark sign-restricted matrix
`((0, 1, 1), (1, -1, 0), (0, 1, -1), (0, 0, 1))` of size `4 × 3`. -/
def exOneA3 : Matrix (Fin 4) (Fin 3) ℤ :=
  Matrix.of ![![0, 1, 1], ![1, -1, 0], ![0, 1, -1], ![0, 0, 1]]

/-- `exOneA1` is sign-restricted, contains `-1` entries, and has row sums `(2, 0, 0)` and column
sums `(1, 1, 0)`. -/
theorem isSignRestricted_exOneA1 :
    IsSignRestricted exOneA1 ∧ exOneA1 1 1 = -1 ∧
      exOneA1.rowSum = ![2, 0, 0] ∧ exOneA1.colSum = ![1, 1, 0] :=
  ⟨by decide, rfl, by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩

/-- `exOneA2` is sign-restricted, contains `-1` entries, and has row sums `(2, 0, 1)` and column
sums `(1, 1, 0, 1)`. -/
theorem isSignRestricted_exOneA2 :
    IsSignRestricted exOneA2 ∧ exOneA2 1 1 = -1 ∧
      exOneA2.rowSum = ![2, 0, 1] ∧ exOneA2.colSum = ![1, 1, 0, 1] :=
  ⟨by decide, rfl, by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩

/-- `exOneA3` is sign-restricted, contains `-1` entries, and has row sums `(2, 0, 0, 1)` and column
sums `(1, 1, 1)`. -/
theorem isSignRestricted_exOneA3 :
    IsSignRestricted exOneA3 ∧ exOneA3 1 1 = -1 ∧
      exOneA3.rowSum = ![2, 0, 0, 1] ∧ exOneA3.colSum = ![1, 1, 1] :=
  ⟨by decide, rfl, by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩

/-- The transpose of `exOneA1` is not sign-restricted. -/
theorem not_isSignRestricted_transpose_exOneA1 : ¬ IsSignRestricted exOneA1ᵀ := by decide

/-- Witness that the transpose of a sign-restricted matrix need not be sign-restricted. -/
theorem exists_isSignRestricted_and_not_transpose :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, IsSignRestricted A ∧ ¬ IsSignRestricted Aᵀ :=
  ⟨exOneA1, isSignRestricted_exOneA1.1, not_isSignRestricted_transpose_exOneA1⟩

end StructuralProperties

/-! ### 5. Canonical staircase matrix, line-sum characterization, and entry-count bounds -/

section StaircaseAndBounds

/-- The canonical `{0, 1}`-valued **staircase sign-restricted matrix** associated with target row
sum vector `R : Fin m → ℤ` and `{0, 1}` column sum vector `S : Fin n → ℤ`: ignoring zero columns
(`S j = 0`), row `i` places `1`s in the `R i` consecutive active columns indexed by
`[∑_{i' < i} R i', ∑_{i' ≤ i} R i')`. -/
def staircaseSRM {m n : ℕ} (R : Fin m → ℤ) (S : Fin n → ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if S j = 1 ∧ (∑ i' : Fin m with i' < i, R i') ≤ (∑ j' : Fin n with j' < j, S j') ∧
        (∑ j' : Fin n with j' < j, S j') < (∑ i' : Fin m with i' ≤ i, R i') then 1 else 0

theorem staircaseSRM_def {m n : ℕ} (R : Fin m → ℤ) (S : Fin n → ℤ) :
    staircaseSRM R S = Matrix.of fun i j ↦
      if S j = 1 ∧ (∑ i' : Fin m with i' < i, R i') ≤ (∑ j' : Fin n with j' < j, S j') ∧
          (∑ j' : Fin n with j' < j, S j') < (∑ i' : Fin m with i' ≤ i, R i') then 1 else 0 := rfl

@[simp, grind =] theorem staircaseSRM_apply {m n : ℕ} (R : Fin m → ℤ) (S : Fin n → ℤ)
    (i : Fin m) (j : Fin n) :
    staircaseSRM R S i j =
      if S j = 1 ∧ (∑ i' : Fin m with i' < i, R i') ≤ (∑ j' : Fin n with j' < j, S j') ∧
          (∑ j' : Fin n with j' < j, S j') < (∑ i' : Fin m with i' ≤ i, R i') then 1 else 0 := rfl

/-- `staircaseSRM R S` is always `{0, 1}`-valued. -/
theorem isZeroOneValued_staircaseSRM {m n : ℕ} (R : Fin m → ℤ) (S : Fin n → ℤ) :
    (staircaseSRM R S).IsZeroOneValued :=
  isZeroOneValued_iff.mpr fun i j ↦ by rw [staircaseSRM_apply]; split_ifs <;> simp

private lemma sum_lt_add_self {k : ℕ} (v : Fin k → ℤ) (i : Fin k) :
    (∑ i' : Fin k with i' < i, v i') + v i = ∑ i' : Fin k with i' ≤ i, v i' := by
  have hset : univ.filter (fun i' : Fin k ↦ i' ≤ i) =
      insert i (univ.filter (fun i' : Fin k ↦ i' < i)) := by
    ext i'
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff]
    omega
  rw [hset, sum_insert (by simp), add_comm]

private lemma sum_le_subset_lt {k : ℕ} {v : Fin k → ℤ} (hv : ∀ i, 0 ≤ v i) {i₁ i₂ : Fin k}
    (hlt : i₁ < i₂) : (∑ i' : Fin k with i' ≤ i₁, v i') ≤ ∑ i' : Fin k with i' < i₂, v i' :=
  sum_le_sum_of_subset_of_nonneg
    (fun i' hi' ↦ by
      simp only [mem_filter, mem_univ, true_and] at hi' ⊢
      exact lt_of_le_of_lt hi' hlt)
    (fun i' _ _ ↦ hv i')

/-- `staircaseSRM R S` always satisfies the staircase monotonicity property: whenever
`A i j = 1`, `A k l = 1`, and `j < l`, one has `i ≤ k`. -/
theorem staircase_staircaseSRM {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, 0 ≤ S j) :
    ∀ i j k l, staircaseSRM R S i j = 1 → staircaseSRM R S k l = 1 → j < l → i ≤ k := by
  intro i j k l hij hkl hjl
  rw [staircaseSRM_apply] at hij hkl
  split_ifs at hij with hi
  · split_ifs at hkl with hk
    · obtain ⟨_, hlo_i, _⟩ := hi
      obtain ⟨_, _, hhi_k⟩ := hk
      have hle_j : (∑ j' : Fin n with j' < j, S j') ≤ ∑ j' : Fin n with j' < l, S j' :=
        sum_le_sum_of_subset_of_nonneg
          (fun j' hj' ↦ by
            simp only [mem_filter, mem_univ, true_and] at hj' ⊢
            exact lt_trans hj' hjl)
          (fun j' _ _ ↦ hS j')
      by_contra hnot
      have hRk := sum_le_subset_lt hR (lt_of_not_ge hnot)
      omega
    · omega
  · omega

/-- When `R ≥ 0`, `S` is `{0, 1}`-valued, and `∑ R = ∑ S`, the column sums of `staircaseSRM R S`
equal `S`. -/
theorem colSum_staircaseSRM {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, S j = 0 ∨ S j = 1) (hRS : ∑ i, R i = ∑ j, S j) :
    (staircaseSRM R S).colSum = S := by
  ext j; rw [colSum_apply]
  have hSnn : ∀ j', 0 ≤ S j' := fun j' ↦ by rcases hS j' with h | h <;> omega
  rcases hS j with hSj0 | hSj1
  · simp [staircaseSRM_apply, hSj0]
  · rw [hSj1]
    set x := ∑ j' : Fin n with j' < j, S j'
    have hx_nn : 0 ≤ x := sum_nonneg fun j' _ ↦ hSnn j'
    have hx_lt : x < ∑ i' : Fin m, R i' := by
      have h1 : x + 1 = ∑ j' : Fin n with j' ≤ j, S j' := by
        simpa [x, hSj1] using sum_lt_add_self S j
      have h2 := sum_le_univ_sum_of_nonneg hSnn (s := univ.filter (· ≤ j)); omega
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; simp at hx_lt; omega
    let F := univ.filter fun i : Fin m ↦ x < ∑ i' : Fin m with i' ≤ i, R i'
    have hF_ne : F.Nonempty := by
      refine ⟨⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hall : univ.filter (fun i' : Fin m ↦ i' ≤ ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩) =
          univ := by
        ext i'
        simp only [mem_filter, mem_univ, true_and, iff_true]
        exact Fin.le_def.mpr (Nat.le_sub_one_of_lt i'.2)
      simpa [hall] using hx_lt
    let i₀ := F.min' hF_ne
    have hi₀_hi : x < ∑ i' : Fin m with i' ≤ i₀, R i' := (mem_filter.mp (min'_mem F hF_ne)).2
    have hi₀_lo : (∑ i' : Fin m with i' < i₀, R i') ≤ x := by
      rcases Nat.eq_zero_or_pos i₀.1 with hi0 | hipos
      · have hemp : univ.filter (fun i' : Fin m ↦ i' < i₀) = ∅ := by
          ext i'; simp [Fin.lt_def, hi0]
        simpa [hemp] using hx_nn
      · let iprev : Fin m := ⟨i₀.1 - 1, lt_trans (Nat.sub_lt hipos zero_lt_one) i₀.2⟩
        have hlt_prev : iprev < i₀ := Fin.lt_def.mpr (Nat.sub_lt hipos zero_lt_one)
        have hnot_mem : iprev ∉ F := fun hmem ↦ not_lt_of_ge (min'_le F iprev hmem) hlt_prev
        simp only [F, mem_filter, mem_univ, true_and, not_lt] at hnot_mem
        have hset : univ.filter (fun i' : Fin m ↦ i' < i₀) =
            univ.filter (fun i' : Fin m ↦ i' ≤ iprev) := by
          ext i'
          simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, iprev]
          omega
        rwa [hset]
    rw [sum_eq_single i₀]
    · simp [staircaseSRM_apply, hSj1, x, hi₀_lo, hi₀_hi]
    · intro i _ hne
      rw [staircaseSRM_apply]
      split_ifs with hcond
      · obtain ⟨_, hlo, hhi⟩ := hcond
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := sum_le_subset_lt hR hlt;
          have := sum_le_subset_lt hR hgt] <;> omega
      · rfl
    · simp

/-- When `R ≥ 0`, `S` is `{0, 1}`-valued, and `∑ R = ∑ S`, `staircaseSRM R S` is a nonnegative
sign-restricted matrix. -/
theorem isNonnegSignRestricted_staircaseSRM {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, S j = 0 ∨ S j = 1) (hRS : ∑ i, R i = ∑ j, S j) :
    IsNonnegSignRestricted (staircaseSRM R S) := by
  rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one, colSum_staircaseSRM hR hS hRS]
  exact ⟨isZeroOneValued_staircaseSRM R S, fun j ↦ by rcases hS j with h | h <;> omega⟩

private lemma card_active_interval {n : ℕ} (S : Fin n → ℤ) (hS : ∀ j, S j = 0 ∨ S j = 1)
    (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ∑ j, S j) :
    (∑ j : Fin n, if S j = 1 ∧ a ≤ (∑ j' : Fin n with j' < j, S j') ∧
        (∑ j' : Fin n with j' < j, S j') < b then (1 : ℤ) else 0) = b - a := by
  induction n generalizing a b with
  | zero => simp at hb ⊢; omega
  | succ n ih =>
    let S' : Fin n → ℤ := Fin.init S
    have hS' : ∀ k : Fin n, S' k = 0 ∨ S' k = 1 := fun k ↦ hS k.castSucc
    have hS'nn : ∀ k : Fin n, 0 ≤ S' k := fun k ↦ by rcases hS' k with h | h <;> omega
    have hcast_lt : ∀ k : Fin n,
        (∑ j' : Fin (n + 1) with j' < k.castSucc, S j') = ∑ k' : Fin n with k' < k, S' k' := by
      intro k
      rw [sum_filter, Fin.sum_univ_castSucc, sum_filter]
      simp [S', Fin.init, not_lt.mpr (Fin.le_last k.castSucc)]
    have hlast_lt : (∑ j' : Fin (n + 1) with j' < Fin.last n, S j') = ∑ k : Fin n, S' k := by
      rw [sum_filter, Fin.sum_univ_castSucc]; simp [S', Fin.init, Fin.castSucc_lt_last]
    have htot : ∑ j : Fin (n + 1), S j = (∑ k : Fin n, S' k) + S (Fin.last n) :=
      Fin.sum_univ_castSucc S
    rw [Fin.sum_univ_castSucc]; simp_rw [hcast_lt, hlast_lt]
    change (∑ k : Fin n, if S' k = 1 ∧ a ≤ (∑ k' : Fin n with k' < k, S' k') ∧
          (∑ k' : Fin n with k' < k, S' k') < b then (1 : ℤ) else 0) +
        (if S (Fin.last n) = 1 ∧ a ≤ ∑ k : Fin n, S' k ∧ (∑ k : Fin n, S' k) < b then 1 else 0) =
      b - a
    set T := ∑ k : Fin n, S' k
    rcases hS (Fin.last n) with h0 | h1
    · rw [ih S' hS' a b ha hab (by omega)]; simp [h0]
    · by_cases hbT : b ≤ T
      · rw [ih S' hS' a b ha hab hbT]; simp [h1, not_lt.mpr hbT]
      · have hb_eq : b = T + 1 := by omega
        subst hb_eq
        by_cases haT : a ≤ T
        · have hcongr : ∀ k : Fin n,
              (S' k = 1 ∧ a ≤ (∑ k' : Fin n with k' < k, S' k') ∧
                (∑ k' : Fin n with k' < k, S' k') < T + 1) ↔
              (S' k = 1 ∧ a ≤ (∑ k' : Fin n with k' < k, S' k') ∧
                (∑ k' : Fin n with k' < k, S' k') < T) := fun k ↦
            and_congr_right fun hk1 ↦ and_congr_right fun _ ↦ by
              have := sum_lt_add_self S' k
              have := sum_le_univ_sum_of_nonneg hS'nn (s := univ.filter (· ≤ k)); omega
          simp_rw [hcongr]
          rw [ih S' hS' a T ha haT le_rfl]; simp [h1, haT]; omega
        · have ha_eq : a = T + 1 := by omega
          subst ha_eq; simp

/-- When `R ≥ 0`, `S` is `{0, 1}`-valued, and `∑ R = ∑ S`, the row sums of `staircaseSRM R S`
equal `R`. -/
theorem rowSum_staircaseSRM {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, S j = 0 ∨ S j = 1) (hRS : ∑ i, R i = ∑ j, S j) :
    (staircaseSRM R S).rowSum = R := by
  ext i; rw [rowSum_apply]; simp only [staircaseSRM_apply]
  have ha : 0 ≤ ∑ i' : Fin m with i' < i, R i' := sum_nonneg fun i' _ ↦ hR i'
  have hab : (∑ i' : Fin m with i' < i, R i') ≤ ∑ i' : Fin m with i' ≤ i, R i' := by
    have := sum_lt_add_self R i; have := hR i; omega
  have hb : (∑ i' : Fin m with i' ≤ i, R i') ≤ ∑ j : Fin n, S j := by
    rw [← hRS]; exact sum_le_univ_sum_of_nonneg hR
  rw [card_active_interval S hS _ _ ha hab hb]; have := sum_lt_add_self R i; omega

/-- Any nonnegative sign-restricted matrix with row sums `R`, column sums `S`, and the staircase
property equals `staircaseSRM R S`. -/
theorem eq_staircaseSRM_of_isNonnegSignRestricted {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {R : Fin m → ℤ} {S : Fin n → ℤ} (hA : IsNonnegSignRestricted A)
    (hrow : A.rowSum = R) (hcol : A.colSum = S)
    (hstair : ∀ i j k l, A i j = 1 → A k l = 1 → j < l → i ≤ k) :
    A = staircaseSRM R S := by
  subst hrow hcol
  have h01 := isZeroOneValued_iff.mp hA.isZeroOneValued
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by rcases h01 i j with h | h <;> omega
  have hR := hA.isSignRestricted.rowSum_nonneg
  have hS := hA.isSignRestricted.colSum_eq_zero_or_one
  have hRS := sum_rowSum_eq_sum_colSum A
  have hB01 := isZeroOneValued_iff.mp (isZeroOneValued_staircaseSRM A.rowSum A.colSum)
  have hBcol := colSum_staircaseSRM hR hS hRS
  have himp : ∀ i j, A i j = 1 → staircaseSRM A.rowSum A.colSum i j = 1 := by
    intro i j hij1
    have hSj1 : A.colSum j = 1 := by
      have hge1 : 1 ≤ A.colSum j := by
        rw [colSum_apply, ← hij1]; exact single_le_sum (fun p _ ↦ hAnn p j) (mem_univ i)
      have := hA.isSignRestricted.colSum_le_one j; omega
    have hcol_zero : ∀ p : Fin m, p ≠ i → A p j = 0 := fun p hpne ↦
      (h01 p j).resolve_right fun hp1 ↦
        hpne (eq_of_apply_eq_one_of_sum_le_one (fun r ↦ hAnn r j)
          (hA.isSignRestricted.colSum_le_one j) hp1 hij1)
    have hzero_tr : ∀ p q, p < i → j ≤ q → A p q = 0 := fun p q hpi hjq ↦ by
      rcases eq_or_lt_of_le hjq with rfl | hjq_lt
      · exact hcol_zero p (ne_of_lt hpi)
      · exact (h01 p q).resolve_right fun hpq1 ↦ not_le_of_gt hpi (hstair i j p q hij1 hpq1 hjq_lt)
    have hzero_bl : ∀ p q, i < p → q ≤ j → A p q = 0 := fun p q hip hqj ↦ by
      rcases eq_or_lt_of_le hqj with rfl | hqj_lt
      · exact hcol_zero p (ne_of_gt hip)
      · exact (h01 p q).resolve_right fun hpq1 ↦ not_le_of_gt hip (hstair p q i j hpq1 hij1 hqj_lt)
    have hlo : (∑ i' : Fin m with i' < i, A.rowSum i') ≤
        ∑ j' : Fin n with j' < j, A.colSum j' := by
      simp only [rowSum_apply, colSum_apply]
      calc ∑ i' : Fin m with i' < i, ∑ q : Fin n, A i' q
          = ∑ q : Fin n, ∑ i' : Fin m with i' < i, A i' q := sum_comm
        _ = ∑ q : Fin n with q < j, ∑ i' : Fin m with i' < i, A i' q := by
            rw [← sum_subset (subset_univ _)]; intro q _ hq
            simp only [mem_filter, mem_univ, true_and, not_lt] at hq
            exact sum_eq_zero fun p hp ↦ hzero_tr p q (mem_filter.mp hp).2 hq
        _ ≤ ∑ q : Fin n with q < j, ∑ i' : Fin m, A i' q :=
            sum_le_sum fun q _ ↦ sum_le_univ_sum_of_nonneg fun p ↦ hAnn p q
    have hhi : (∑ j' : Fin n with j' < j, A.colSum j') <
        ∑ i' : Fin m with i' ≤ i, A.rowSum i' := by
      have h1 : (∑ j' : Fin n with j' < j, A.colSum j') + 1 =
          ∑ j' : Fin n with j' ≤ j, A.colSum j' := by simpa [hSj1] using sum_lt_add_self A.colSum j
      suffices (∑ j' : Fin n with j' ≤ j, A.colSum j') ≤
          ∑ i' : Fin m with i' ≤ i, A.rowSum i' by omega
      simp only [rowSum_apply, colSum_apply]
      calc ∑ j' : Fin n with j' ≤ j, ∑ p : Fin m, A p j'
          = ∑ j' : Fin n with j' ≤ j, ∑ p : Fin m with p ≤ i, A p j' := by
            refine sum_congr rfl fun q hq ↦ (sum_subset (subset_univ _) ?_).symm
            intro p _ hp; simp only [mem_filter, mem_univ, true_and, not_le] at hp hq
            exact hzero_bl p q hp hq
        _ = ∑ p : Fin m with p ≤ i, ∑ j' : Fin n with j' ≤ j, A p j' := sum_comm
        _ ≤ ∑ p : Fin m with p ≤ i, ∑ j' : Fin n, A p j' :=
            sum_le_sum fun p _ ↦ sum_le_univ_sum_of_nonneg fun q ↦ hAnn p q
    simp [staircaseSRM_apply, hSj1, hlo, hhi]
  ext i j
  rcases hS j with hSj0 | hSj1
  · have hA0 : A i j = 0 := (h01 i j).resolve_right fun h1 ↦ by
      have : 1 ≤ A.colSum j := by
        rw [colSum_apply, ← h1]; exact single_le_sum (fun p _ ↦ hAnn p j) (mem_univ i)
      omega
    rw [hA0]; simp [staircaseSRM_apply, hSj0]
  · rcases h01 i j with hA0 | hA1
    · rw [hA0]; refine ((hB01 i j).resolve_right fun hB1 ↦ ?_).symm
      have hexA : ∃ p : Fin m, A p j = 1 := by
        by_contra! hall
        have hall0 : ∀ p, A p j = 0 := fun p ↦ (h01 p j).resolve_right (hall p)
        have : A.colSum j = 0 := by simp [colSum_apply, hall0]
        omega
      obtain ⟨p, hp1⟩ := hexA
      have hp_eq : p = i := eq_of_apply_eq_one_of_sum_le_one
        (v := fun r ↦ staircaseSRM A.rowSum A.colSum r j)
        (fun r ↦ by rcases hB01 r j with h | h <;> omega)
        (by have := congrFun hBcol j; rw [colSum_apply] at this; omega)
        (himp p j hp1) hB1
      rw [hp_eq, hA0] at hp1; exact zero_ne_one hp1
    · rw [hA1, himp i j hA1]

/-- For nonnegative `R`, `{0, 1}`-valued `S`, and `∑ R = ∑ S`, `staircaseSRM R S` is the unique
nonnegative sign-restricted matrix with row sums `R`, column sums `S`, and the staircase
property. -/
theorem existsUnique_isNonnegSignRestricted_staircase {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, S j = 0 ∨ S j = 1) (hRS : ∑ i, R i = ∑ j, S j) :
    ∃! A : Matrix (Fin m) (Fin n) ℤ,
      IsNonnegSignRestricted A ∧ A.rowSum = R ∧ A.colSum = S ∧
        ∀ i j k l, A i j = 1 → A k l = 1 → j < l → i ≤ k :=
  ⟨staircaseSRM R S,
    ⟨isNonnegSignRestricted_staircaseSRM hR hS hRS,
      rowSum_staircaseSRM hR hS hRS, colSum_staircaseSRM hR hS hRS,
      staircase_staircaseSRM hR fun j ↦ by rcases hS j with h | h <;> omega⟩,
    fun _ ⟨hA, hr, hc, hst⟩ ↦ eq_staircaseSRM_of_isNonnegSignRestricted hA hr hc hst⟩

/-- Nonnegative integer vectors `R` and `S` are the row and column sum vectors of an `m × n`
nonnegative sign-restricted matrix if and only if `S` is `{0, 1}`-valued and `∑ R = ∑ S`. -/
theorem exists_isNonnegSignRestricted_rowSum_colSum_iff {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, 0 ≤ S j) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ,
      IsNonnegSignRestricted A ∧ A.rowSum = R ∧ A.colSum = S) ↔
      (∀ j, S j = 0 ∨ S j = 1) ∧ ∑ i, R i = ∑ j, S j := by
  refine ⟨?_, fun ⟨hS01, hRS⟩ ↦ ⟨staircaseSRM R S,
    isNonnegSignRestricted_staircaseSRM hR hS01 hRS,
    rowSum_staircaseSRM hR hS01 hRS, colSum_staircaseSRM hR hS01 hRS⟩⟩
  rintro ⟨A, hA, rfl, rfl⟩
  exact ⟨fun j ↦ by have := hS j; have := hA.isSignRestricted.colSum_le_one j; omega,
    sum_rowSum_eq_sum_colSum A⟩

/-- Nonnegative integer vectors `R` and `S` are the row and column sum vectors of an `m × n`
sign-restricted matrix if and only if `S` is `{0, 1}`-valued and `∑ R = ∑ S`. -/
theorem exists_isSignRestricted_rowSum_colSum_iff {m n : ℕ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hR : ∀ i, 0 ≤ R i) (hS : ∀ j, 0 ≤ S j) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ,
      IsSignRestricted A ∧ A.rowSum = R ∧ A.colSum = S) ↔
      (∀ j, S j = 0 ∨ S j = 1) ∧ ∑ i, R i = ∑ j, S j := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨A, hA, rfl, rfl⟩
    exact ⟨fun j ↦ by have := hS j; have := hA.colSum_le_one j; omega, sum_rowSum_eq_sum_colSum A⟩
  · obtain ⟨A, hA, hr, hc⟩ := (exists_isNonnegSignRestricted_rowSum_colSum_iff hR hS).mpr h
    exact ⟨A, hA.isSignRestricted, hr, hc⟩

/-- Vectors `R` and `S` are realizable as the row and column sums of a sign-restricted matrix if
and only if they are realizable by a nonnegative sign-restricted matrix. -/
theorem exists_isSignRestricted_rowSum_colSum_iff_exists_isNonnegSignRestricted {m n : ℕ}
    (R : Fin m → ℤ) (S : Fin n → ℤ) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ, IsSignRestricted A ∧ A.rowSum = R ∧ A.colSum = S) ↔
      ∃ A : Matrix (Fin m) (Fin n) ℤ, IsNonnegSignRestricted A ∧ A.rowSum = R ∧ A.colSum = S := by
  refine ⟨?_, fun ⟨A, hA, hr, hc⟩ ↦ ⟨A, hA.isSignRestricted, hr, hc⟩⟩
  rintro ⟨A, hA, rfl, rfl⟩
  exact ⟨staircaseSRM A.rowSum A.colSum,
    isNonnegSignRestricted_staircaseSRM hA.rowSum_nonneg hA.colSum_eq_zero_or_one
      (sum_rowSum_eq_sum_colSum A),
    rowSum_staircaseSRM hA.rowSum_nonneg hA.colSum_eq_zero_or_one (sum_rowSum_eq_sum_colSum A),
    colSum_staircaseSRM hA.rowSum_nonneg hA.colSum_eq_zero_or_one (sum_rowSum_eq_sum_colSum A)⟩

/-- The `m × n` integer matrix `Υ_{m,n}` (`upsilonMatrix m n`) with `1`s throughout row `0` and
`0`s in all remaining rows. -/
def upsilonMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0

theorem upsilonMatrix_def (m n : ℕ) :
    upsilonMatrix m n = Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0 := rfl

@[simp, grind =] theorem upsilonMatrix_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    upsilonMatrix m n i j = if i.1 = 0 then 1 else 0 := rfl

/-- `upsilonMatrix m n` is `{0, 1}`-valued. -/
theorem isZeroOneValued_upsilonMatrix (m n : ℕ) : (upsilonMatrix m n).IsZeroOneValued :=
  isZeroOneValued_iff.mpr fun i j ↦ by rw [upsilonMatrix_apply]; split_ifs <;> simp

/-- When `0 < m`, every column sum of `upsilonMatrix m n` equals `1`. -/
@[simp, grind =] theorem colSum_upsilonMatrix_of_pos {m n : ℕ} (hm : 0 < m) (j : Fin n) :
    (upsilonMatrix m n).colSum j = 1 := by
  rw [colSum_apply, sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hne; have hi : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0); simp [hi]
  · simp

/-- `upsilonMatrix m n` is a nonnegative sign-restricted matrix for all `m, n`. -/
theorem isNonnegSignRestricted_upsilonMatrix (m n : ℕ) :
    IsNonnegSignRestricted (upsilonMatrix m n) := by
  rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one]
  refine ⟨isZeroOneValued_upsilonMatrix m n, fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [colSum_apply]
  · simp [colSum_upsilonMatrix_of_pos hm]

/-- `upsilonMatrix m n` is sign-restricted for all `m, n`. -/
theorem isSignRestricted_upsilonMatrix (m n : ℕ) : IsSignRestricted (upsilonMatrix m n) :=
  (isNonnegSignRestricted_upsilonMatrix m n).isSignRestricted

/-- The sum of all row sums in any `m × n` sign-restricted matrix is at most `n`. -/
theorem sum_rowSum_le_of_isSignRestricted {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsSignRestricted A) : ∑ i, A.rowSum i ≤ n := by
  rw [sum_rowSum_eq_sum_colSum]
  calc ∑ j : Fin n, A.colSum j ≤ ∑ _j : Fin n, (1 : ℤ) := sum_le_sum fun j _ ↦ hA.colSum_le_one j
    _ = n := by simp

/-- When `0 < m`, `upsilonMatrix m n` attains the upper bound `∑ i, rowSum i = n`. -/
@[simp, grind =] theorem sum_rowSum_upsilonMatrix {m n : ℕ} (hm : 0 < m) :
    ∑ i, (upsilonMatrix m n).rowSum i = n := by
  rw [sum_rowSum_eq_sum_colSum]; simp [colSum_upsilonMatrix_of_pos hm]

/-- In any sign-restricted matrix, `negOneCount ≤ oneCount`. -/
theorem negOneCount_le_oneCount_of_isSignRestricted {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsSignRestricted A) : negOneCount A ≤ oneCount A := by
  have hsum : 0 ≤ ∑ i, A.rowSum i := sum_nonneg fun i _ ↦ hA.rowSum_nonneg i
  rw [hA.isSignValued.sum_rowSum_eq_oneCount_sub_negOneCount] at hsum; omega

/-- In any `m × n` sign-restricted matrix `A`, `(# of 1s) - (# of -1s) ≤ n`. -/
theorem oneCount_sub_negOneCount_le_of_isSignRestricted {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsSignRestricted A) : (oneCount A : ℤ) - (negOneCount A : ℤ) ≤ n := by
  rw [← hA.isSignValued.sum_rowSum_eq_oneCount_sub_negOneCount]
  exact sum_rowSum_le_of_isSignRestricted hA

/-- When `0 < m`, `upsilonMatrix m n` attains `(# of 1s) - (# of -1s) = n` with `0` entries equal
to `-1`. -/
theorem oneCount_sub_negOneCount_upsilonMatrix {m n : ℕ} (hm : 0 < m) :
    negOneCount (upsilonMatrix m n) = 0 ∧ oneCount (upsilonMatrix m n) = n ∧
      (oneCount (upsilonMatrix m n) : ℤ) - (negOneCount (upsilonMatrix m n) : ℤ) = n := by
  have hneg : negOneCount (upsilonMatrix m n) = 0 := by
    rw [negOneCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, j⟩ _; rw [upsilonMatrix_apply]; split_ifs <;> decide
  have hdiff : (oneCount (upsilonMatrix m n) : ℤ) - (negOneCount (upsilonMatrix m n) : ℤ) = n := by
    rw [← (isSignRestricted_upsilonMatrix m n).isSignValued.sum_rowSum_eq_oneCount_sub_negOneCount,
      sum_rowSum_upsilonMatrix hm]
  exact ⟨hneg, by omega, hdiff⟩

end StaircaseAndBounds

end Papers.arxiv_2101_04150
