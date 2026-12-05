module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Lu, "On the Column and Row Ranks of a
   Matrix", arXiv:2112.06638 (v1), https://arxiv.org/abs/2112.06638. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Column Space, Row Space, Elementary Rank Equality, and Fundamental Theorem of Linear Algebra

This module formalizes Sections 1 and 2 of Jun Lu, *On the Column and Row Ranks of a Matrix*
(`arXiv:2112.06638v1`):
1. The fundamental subspaces (`colSpace`, `rowSpace`, `nullSpace`, `leftNullSpace`), column and
   row ranks (`colRank`, `rowRank`), full-rank characterization (`IsFullRank`), rank-one outer
   products (`rank_vecMulVec_eq_one`), and block-padding constructors (`blockDiagZero`,
   `blockPadRows`, `blockPadCols`).
2. The first (elementary) proof that row rank equals column rank (`rowRank_eq_colRank_elementary`)
   by mapping a basis of the row space to linearly independent vectors in the column space via
   orthogonality of the null space and row space, together with the basis-transfer byproducts.
3. The Fundamental Theorem of Linear Algebra (`fundamental_theorem_of_linear_algebra`): orthogonal
   complementarity of $\mathcal{N}(\mathbf{A})$ with $\mathcal{C}(\mathbf{A}^\top)$ in
   $\mathbb{R}^n$ and of $\mathcal{N}(\mathbf{A}^\top)$ with $\mathcal{C}(\mathbf{A})$ in
   $\mathbb{R}^m$, together with the dimension formulas
   $\dim(\mathcal{N}(\mathbf{A})) + \dim(\mathcal{C}(\mathbf{A}^\top)) = n$ and
   $\dim(\mathcal{N}(\mathbf{A}^\top)) + \dim(\mathcal{C}(\mathbf{A})) = m$.

## Main declarations

- `Papers.arxiv_2112_06638.colSpace`, `Papers.arxiv_2112_06638.rowSpace`,
  `Papers.arxiv_2112_06638.nullSpace`, `Papers.arxiv_2112_06638.leftNullSpace`: the four
  fundamental subspaces of a real matrix.
- `Papers.arxiv_2112_06638.colRank`, `Papers.arxiv_2112_06638.rowRank`,
  `Papers.arxiv_2112_06638.IsFullRank`, `Papers.arxiv_2112_06638.rank_vecMulVec_eq_one`:
  column rank, row rank, full rank, and rank-one outer products.
- `Papers.arxiv_2112_06638.blockDiagZero`, `Papers.arxiv_2112_06638.blockPadRows`,
  `Papers.arxiv_2112_06638.blockPadCols`: zero-padded rectangular block embeddings.
- `Papers.arxiv_2112_06638.dotProduct_eq_zero_of_mem_nullSpace_of_mem_rowSpace`,
  `Papers.arxiv_2112_06638.linearIndependent_mulVec_of_linearIndependent_mem_rowSpace`,
  `Papers.arxiv_2112_06638.rowRank_eq_colRank_elementary`,
  `Papers.arxiv_2112_06638.basis_colSpace_of_basis_rowSpace`,
  `Papers.arxiv_2112_06638.basis_rowSpace_of_basis_colSpace`,
  `Papers.arxiv_2112_06638.basis_rowSpace_of_isUnit_of_basis_colSpace`: elementary proof of
  row-rank/column-rank equality and basis-transfer byproducts.
- `Papers.arxiv_2112_06638.toEuclideanSubspace`,
  `Papers.arxiv_2112_06638.toEuclideanSubspace_nullSpace_eq_orthogonal`,
  `Papers.arxiv_2112_06638.toEuclideanSubspace_leftNullSpace_eq_orthogonal`,
  `Papers.arxiv_2112_06638.finrank_nullSpace_add_rowRank`,
  `Papers.arxiv_2112_06638.finrank_leftNullSpace_add_colRank`,
  `Papers.arxiv_2112_06638.fundamental_theorem_of_linear_algebra`: Fundamental Theorem of
  Linear Algebra.

## Source correspondence

Corresponds to `matrixRank.tex` (`arXiv:2112.06638v1`):
- Section 1 (lines 328–341): `colSpace`, `rowSpace`,
  `colRank`, `rowRank`, `IsFullRank`, `isFullRank_iff_col_or_row_linearIndependent`,
  `rank_vecMulVec_eq_one`, and Theorem .
- Section 2 (`An Elementary Way`, lines 352–369):
  `dotProduct_eq_zero_of_mem_nullSpace_of_mem_rowSpace`,
  `linearIndependent_mulVec_of_linearIndependent_mem_rowSpace`, `rowRank_le_colRank_elementary`,
  `rowRank_eq_colRank_elementary` (Proof 1 of Theorem ),
  `basis_colSpace_of_basis_rowSpace`, `basis_rowSpace_of_basis_colSpace`,
  `basis_rowSpace_of_isUnit_of_basis_colSpace`.
- Section 2.1 (lines 371–406):
  `toEuclideanSubspace`, `toEuclideanSubspace_nullSpace_eq_orthogonal`,
  `toEuclideanSubspace_leftNullSpace_eq_orthogonal`, `isCompl_rowSpace_nullSpace`,
  `isCompl_colSpace_leftNullSpace`, `finrank_nullSpace_add_rowRank`,
  `finrank_leftNullSpace_add_colRank`, and `fundamental_theorem_of_linear_algebra`
  (Theorem ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_06638

open Matrix Submodule

section FundamentalSubspaces

variable {m n : ℕ}

/-- The column space $\mathcal{C}(\mathbf{A})$ of an $m \times n$ real matrix $\mathbf{A}$,
defined as the subspace of $\mathbb{R}^m$ spanned by the columns of $\mathbf{A}$. -/
def colSpace (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Set.range A.col)

/-- Definitional expansion of `colSpace`. -/
theorem colSpace_def (A : Matrix (Fin m) (Fin n) ℝ) :
    colSpace A = Submodule.span ℝ (Set.range A.col) := rfl

/-- The column space of `A` coincides with the range of `A.mulVecLin`. -/
@[simp, grind =]
theorem colSpace_eq_range_mulVecLin (A : Matrix (Fin m) (Fin n) ℝ) :
    colSpace A = LinearMap.range A.mulVecLin := by
  ext y
  rw [colSpace_def, LinearMap.mem_range]
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨j, rfl⟩ := hz
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    | zero => exact ⟨0, mulVec_zero A⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, mulVec_add A x y⟩
    | smul c _ _ hx =>
      obtain ⟨x, rfl⟩ := hx
      exact ⟨c • x, mulVec_smul A c x⟩
  · rintro ⟨x, rfl⟩
    have hvec : A *ᵥ x = ∑ j : Fin n, x j • A.col j := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [Matrix.mulVecLin_apply, hvec]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (x j) (Submodule.subset_span ⟨j, rfl⟩)

/-- A vector belongs to `colSpace A` if and only if it is `A *ᵥ x` for some `x`. -/
theorem mem_colSpace_iff (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    y ∈ colSpace A ↔ ∃ x : Fin n → ℝ, A *ᵥ x = y := by
  rw [colSpace_eq_range_mulVecLin, LinearMap.mem_range]
  rfl

/-- The row space of an $m \times n$ real matrix $\mathbf{A}$, defined as the subspace of
$\mathbb{R}^n$ spanned by the rows of $\mathbf{A}$. -/
def rowSpace (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range A.row)

/-- Definitional expansion of `rowSpace`. -/
theorem rowSpace_def (A : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace A = Submodule.span ℝ (Set.range A.row) := rfl

/-- The row space of `A` equals the column space $\mathcal{C}(\mathbf{A}^\top)$ of `Aᵀ`. -/
@[simp, grind =]
theorem rowSpace_eq_colSpace_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace A = colSpace Aᵀ := rfl

/-- The row space of `A` coincides with the range of `Aᵀ.mulVecLin`. -/
theorem rowSpace_eq_range_mulVecLin_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace A = LinearMap.range Aᵀ.mulVecLin :=
  colSpace_eq_range_mulVecLin Aᵀ

/-- The null space $\mathcal{N}(\mathbf{A})$ of an $m \times n$ real matrix $\mathbf{A}$,
consisting of all $x \in \mathbb{R}^n$ with $\mathbf{A} x = 0$. -/
def nullSpace (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker A.mulVecLin

/-- Definitional expansion of `nullSpace`. -/
theorem nullSpace_def (A : Matrix (Fin m) (Fin n) ℝ) :
    nullSpace A = LinearMap.ker A.mulVecLin := rfl

/-- Membership in `nullSpace A` is equivalent to `A *ᵥ x = 0`. -/
@[simp, grind =]
theorem mem_nullSpace_iff (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ nullSpace A ↔ A *ᵥ x = 0 :=
  Iff.rfl

/-- The left null space $\mathcal{N}(\mathbf{A}^\top)$ of an $m \times n$ real matrix $\mathbf{A}$,
consisting of all $y \in \mathbb{R}^m$ with $\mathbf{A}^\top y = 0$. -/
def leftNullSpace (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin m → ℝ) :=
  nullSpace Aᵀ

/-- Definitional expansion of `leftNullSpace`. -/
theorem leftNullSpace_def (A : Matrix (Fin m) (Fin n) ℝ) :
    leftNullSpace A = nullSpace Aᵀ := rfl

/-- Membership in `leftNullSpace A` is equivalent to `Aᵀ *ᵥ y = 0`. -/
@[simp, grind =]
theorem mem_leftNullSpace_iff (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    y ∈ leftNullSpace A ↔ Aᵀ *ᵥ y = 0 :=
  Iff.rfl

/-- The column rank of `A`, defined as the dimension of its column space
$\mathcal{C}(\mathbf{A})$. -/
noncomputable def colRank (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ (colSpace A)

/-- Definitional expansion of `colRank`. -/
theorem colRank_def (A : Matrix (Fin m) (Fin n) ℝ) :
    colRank A = Module.finrank ℝ (colSpace A) := rfl

/-- The column rank of `A` equals `A.rank`. -/
theorem colRank_eq_rank (A : Matrix (Fin m) (Fin n) ℝ) : colRank A = A.rank := by
  rw [colRank_def, colSpace_eq_range_mulVecLin, Matrix.rank]

/-- The column rank of an $m \times n$ matrix is at most `m`. -/
theorem colRank_le_height (A : Matrix (Fin m) (Fin n) ℝ) : colRank A ≤ m := by
  rw [colRank_eq_rank]
  exact A.rank_le_height

/-- The column rank of an $m \times n$ matrix is at most `n`. -/
theorem colRank_le_width (A : Matrix (Fin m) (Fin n) ℝ) : colRank A ≤ n := by
  rw [colRank_eq_rank]
  exact A.rank_le_width

/-- The row rank of `A`, defined as the dimension of its row space
$\mathcal{C}(\mathbf{A}^\top)$. -/
noncomputable def rowRank (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ (rowSpace A)

/-- Definitional expansion of `rowRank`. -/
theorem rowRank_def (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank A = Module.finrank ℝ (rowSpace A) := rfl

/-- The row rank of `A` equals the column rank of `Aᵀ`. -/
theorem rowRank_eq_colRank_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank A = colRank Aᵀ := rfl

/-- The row rank of an $m \times n$ matrix is at most `m`. -/
theorem rowRank_le_height (A : Matrix (Fin m) (Fin n) ℝ) : rowRank A ≤ m := by
  rw [rowRank_eq_colRank_transpose]
  exact colRank_le_width Aᵀ

/-- The row rank of an $m \times n$ matrix is at most `n`. -/
theorem rowRank_le_width (A : Matrix (Fin m) (Fin n) ℝ) : rowRank A ≤ n := by
  rw [rowRank_eq_colRank_transpose]
  exact colRank_le_height Aᵀ

/-- A matrix $\mathbf{A} \in \mathbb{R}^{m \times n}$ has full rank if its rank equals
$\min\{m, n\}$. -/
def IsFullRank (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A.rank = min m n

/-- Definitional expansion of `IsFullRank`. -/
theorem isFullRank_def (A : Matrix (Fin m) (Fin n) ℝ) :
    IsFullRank A ↔ A.rank = min m n := Iff.rfl

@[simp, grind =]
theorem isFullRank_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    IsFullRank A ↔ A.rank = min m n := Iff.rfl

/-- An $m \times n$ real matrix has full rank $\min\{m, n\}$ if and only if either all its columns
are linearly independent or all its rows are linearly independent. -/
theorem isFullRank_iff_col_or_row_linearIndependent (A : Matrix (Fin m) (Fin n) ℝ) :
    IsFullRank A ↔ LinearIndependent ℝ A.col ∨ LinearIndependent ℝ A.row := by
  rw [isFullRank_iff]
  have hcol_iff : LinearIndependent ℝ A.col ↔ A.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, Fintype.card_fin, eq_comm]
  have hrow_iff : LinearIndependent ℝ A.row ↔ A.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, Fintype.card_fin, eq_comm]
  rw [hcol_iff, hrow_iff]
  have hle_m : A.rank ≤ m := A.rank_le_height
  have hle_n : A.rank ≤ n := A.rank_le_width
  omega

/-- For nonzero vectors $u \in \mathbb{R}^m$ and $v \in \mathbb{R}^n$, the outer-product matrix
$u v^\top$ has rank $1$. -/
theorem rank_vecMulVec_eq_one {u : Fin m → ℝ} {v : Fin n → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le u v) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  change u i ≠ 0 at hi
  change v j ≠ 0 at hj
  by_contra hlt
  have hzero : (Matrix.vecMulVec u v).rank = 0 := by omega
  have hrange : LinearMap.range (Matrix.vecMulVec u v).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hzero
  have hmem : (Matrix.vecMulVec u v) *ᵥ Pi.single j 1 ∈
      LinearMap.range (Matrix.vecMulVec u v).mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hrange, Submodule.mem_bot] at hmem
  have hij := congrFun hmem i
  have hij_mul : u i * v j = 0 := by
    simpa [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply] using hij
  exact mul_ne_zero hi hj hij_mul

end FundamentalSubspaces

section BlockEmbeddings

/-- Embeds an $r \times r$ matrix $\mathbf{B}$ into the top-left $r \times r$ block of an
$m \times n$ matrix ($r \le m$, $r \le n$), padding all remaining entries with zeros. -/
def blockDiagZero {m n r : ℕ} (_hrm : r ≤ m) (_hrn : r ≤ n) (B : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦
    if hi : (i : ℕ) < r then
      if hj : (j : ℕ) < r then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

/-- Definitional expansion of `blockDiagZero`. -/
theorem blockDiagZero_def {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    blockDiagZero hrm hrn B = Matrix.of fun (i : Fin m) (j : Fin n) ↦
      if hi : (i : ℕ) < r then
        if hj : (j : ℕ) < r then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else 0 := rfl

/-- Entry-level evaluation of `blockDiagZero`. -/
theorem blockDiagZero_apply {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin m) (j : Fin n) :
    blockDiagZero hrm hrn B i j =
      if hi : (i : ℕ) < r then
        if hj : (j : ℕ) < r then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else 0 := rfl

/-- Evaluation of `blockDiagZero` inside the top-left $r \times r$ block. -/
@[simp, grind =]
theorem blockDiagZero_apply_lt {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) {i : Fin m} {j : Fin n} (hi : (i : ℕ) < r) (hj : (j : ℕ) < r) :
    blockDiagZero hrm hrn B i j = B ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  simp [blockDiagZero_apply, hi, hj]

/-- Evaluation of `blockDiagZero` on embedded indices `Fin.castLE`. -/
@[grind =]
theorem blockDiagZero_apply_castLE {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    blockDiagZero hrm hrn B (Fin.castLE hrm i) (Fin.castLE hrn j) = B i j := by
  simp [blockDiagZero_apply_lt]

/-- `blockDiagZero` vanishes in rows $i \ge r$. -/
theorem blockDiagZero_apply_of_ge_left {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) {i : Fin m} (hi : r ≤ (i : ℕ)) (j : Fin n) :
    blockDiagZero hrm hrn B i j = 0 := by
  simp [blockDiagZero_apply, Nat.not_lt.mpr hi]

/-- `blockDiagZero` vanishes in columns $j \ge r$. -/
theorem blockDiagZero_apply_of_ge_right {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) (i : Fin m) {j : Fin n} (hj : r ≤ (j : ℕ)) :
    blockDiagZero hrm hrn B i j = 0 := by
  by_cases hi : (i : ℕ) < r <;> simp [blockDiagZero_apply, hi, Nat.not_lt.mpr hj]

/-- Transposing `blockDiagZero` transposes the top-left block and swaps dimensions. -/
theorem blockDiagZero_transpose {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    (blockDiagZero hrm hrn B)ᵀ = blockDiagZero hrn hrm Bᵀ := by
  ext j i
  by_cases hj : (j : ℕ) < r <;> by_cases hi : (i : ℕ) < r <;>
    simp [blockDiagZero_apply, hi, hj]

/-- Extracting the leading $r \times r$ submatrix of `blockDiagZero` recovers `B`. -/
@[simp]
theorem submatrix_blockDiagZero_castLE {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    (blockDiagZero hrm hrn B).submatrix (Fin.castLE hrm) (Fin.castLE hrn) = B := by
  ext i j
  exact blockDiagZero_apply_castLE hrm hrn B i j

private lemma sum_fin_castLE {m r : ℕ} (hrm : r ≤ m) (f : Fin m → ℝ)
    (hf : ∀ k : Fin m, r ≤ (k : ℕ) → f k = 0) :
    ∑ k : Fin m, f k = ∑ i : Fin r, f (Fin.castLE hrm i) := by
  have hsub : Finset.univ.image (Fin.castLE hrm) ⊆ (Finset.univ : Finset (Fin m)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hrm hab]
  · intro k _ hk
    apply hf k
    by_contra hlt
    exact hk (Finset.mem_image.mpr ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- Multiplying `U * blockDiagZero hrm hrn B * V` reduces to the product of the leading `r`
columns of `U`, `B`, and the leading `r` rows of `V`. -/
theorem mul_blockDiagZero_mul_eq_submatrix {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (U : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    U * blockDiagZero hrm hrn B * V =
      U.submatrix id (Fin.castLE hrm) * B * V.submatrix (Fin.castLE hrn) id := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [sum_fin_castLE hrn _ fun l hl ↦ by
    have : (U * blockDiagZero hrm hrn B) a l = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [blockDiagZero_apply_of_ge_right hrm hrn B k hl, mul_zero]
    rw [this, zero_mul]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [sum_fin_castLE hrm _ fun k hk ↦ by
    rw [blockDiagZero_apply_of_ge_left hrm hrn B hk (Fin.castLE hrn j), mul_zero]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockDiagZero_apply_castLE]
  rfl

/-- `blockDiagZero` preserves matrix rank. -/
theorem rank_blockDiagZero {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    (blockDiagZero hrm hrn B).rank = B.rank := by
  refine le_antisymm ?_ ?_
  · let P : Matrix (Fin m) (Fin r) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hrm)
    let Q : Matrix (Fin r) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hrn) id
    have hfac : blockDiagZero hrm hrn B = P * B * Q := by
      simpa [P, Q] using mul_blockDiagZero_mul_eq_submatrix hrm hrn 1 B 1
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc B.rank = ((blockDiagZero hrm hrn B).submatrix (Fin.castLE hrm) (Fin.castLE hrn)).rank := by
          rw [submatrix_blockDiagZero_castLE]
      _ ≤ (blockDiagZero hrm hrn B).rank := Matrix.rank_submatrix_le _ _ _

/-- Places a $k \times n$ matrix $\mathbf{R}_0$ ($k \le m$) in the top $k$ rows of an $m \times n$
matrix and pads the bottom $m - k$ rows with zeros. -/
def blockPadRows {m n k : ℕ} (_hkm : k ≤ m) (R₀ : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦ if hi : (i : ℕ) < k then R₀ ⟨i.1, hi⟩ j else 0

/-- Definitional expansion of `blockPadRows`. -/
theorem blockPadRows_def {m n k : ℕ} (hkm : k ≤ m) (R₀ : Matrix (Fin k) (Fin n) ℝ) :
    blockPadRows hkm R₀ =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦ if hi : (i : ℕ) < k then R₀ ⟨i.1, hi⟩ j else 0 := rfl

/-- Entry-level evaluation of `blockPadRows`. -/
theorem blockPadRows_apply {m n k : ℕ} (hkm : k ≤ m) (R₀ : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    blockPadRows hkm R₀ i j = if hi : (i : ℕ) < k then R₀ ⟨i.1, hi⟩ j else 0 := rfl

/-- Evaluation of `blockPadRows` in the top $k$ rows ($i < k$). -/
@[simp, grind =]
theorem blockPadRows_apply_lt {m n k : ℕ} (hkm : k ≤ m) (R₀ : Matrix (Fin k) (Fin n) ℝ)
    {i : Fin m} (hi : (i : ℕ) < k) (j : Fin n) :
    blockPadRows hkm R₀ i j = R₀ ⟨i.1, hi⟩ j := by
  simp [blockPadRows_apply, hi]

/-- Evaluation of `blockPadRows` at `Fin.castLE hkm i`. -/
@[grind =]
theorem blockPadRows_apply_castLE {m n k : ℕ} (hkm : k ≤ m) (R₀ : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin k) (j : Fin n) :
    blockPadRows hkm R₀ (Fin.castLE hkm i) j = R₀ i j := by
  simp [blockPadRows_apply_lt]

/-- `blockPadRows` vanishes in rows $i \ge k$. -/
theorem blockPadRows_apply_of_ge {m n k : ℕ} (hkm : k ≤ m) (R₀ : Matrix (Fin k) (Fin n) ℝ)
    {i : Fin m} (hi : k ≤ (i : ℕ)) (j : Fin n) :
    blockPadRows hkm R₀ i j = 0 := by
  simp [blockPadRows_apply, Nat.not_lt.mpr hi]

/-- Multiplying `Q * blockPadRows hkm R₀` reduces to the product of the leading `k` columns of `Q`
with `R₀`. -/
theorem mul_blockPadRows_eq_submatrix {l m n k : ℕ} (hkm : k ≤ m)
    (Q : Matrix (Fin l) (Fin m) ℝ) (R₀ : Matrix (Fin k) (Fin n) ℝ) :
    Q * blockPadRows hkm R₀ = Q.submatrix id (Fin.castLE hkm) * R₀ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [sum_fin_castLE hkm _ fun i hi ↦ by rw [blockPadRows_apply_of_ge hkm R₀ hi b, mul_zero]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockPadRows_apply_castLE]
  rfl

/-- Places an $m \times k$ matrix $\mathbf{L}_0$ ($k \le n$) in the left $k$ columns of an
$m \times n$ matrix and pads the right $n - k$ columns with zeros. -/
def blockPadCols {m n k : ℕ} (hkn : k ≤ n) (L₀ : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (blockPadRows hkn L₀ᵀ)ᵀ

/-- Definitional expansion of `blockPadCols`. -/
theorem blockPadCols_def {m n k : ℕ} (hkn : k ≤ n) (L₀ : Matrix (Fin m) (Fin k) ℝ) :
    blockPadCols hkn L₀ = (blockPadRows hkn L₀ᵀ)ᵀ := rfl

/-- Evaluation of `blockPadCols` in the left $k$ columns ($j < k$). -/
@[simp, grind =]
theorem blockPadCols_apply_lt {m n k : ℕ} (hkn : k ≤ n) (L₀ : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) {j : Fin n} (hj : (j : ℕ) < k) :
    blockPadCols hkn L₀ i j = L₀ i ⟨j.1, hj⟩ := by
  simp [blockPadCols_def, hj]

/-- Evaluation of `blockPadCols` at `Fin.castLE hkn j`. -/
@[grind =]
theorem blockPadCols_apply_castLE {m n k : ℕ} (hkn : k ≤ n) (L₀ : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) (j : Fin k) :
    blockPadCols hkn L₀ i (Fin.castLE hkn j) = L₀ i j := by
  rw [blockPadCols_def, transpose_apply, blockPadRows_apply_castLE]
  rfl

/-- `blockPadCols` vanishes in columns $j \ge k$. -/
theorem blockPadCols_apply_of_ge {m n k : ℕ} (hkn : k ≤ n) (L₀ : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin m) {j : Fin n} (hj : k ≤ (j : ℕ)) :
    blockPadCols hkn L₀ i j = 0 := by
  simp [blockPadCols_def, blockPadRows_apply_of_ge hkn L₀ᵀ hj i]

/-- Transposing `blockPadCols` gives `blockPadRows` of the transpose. -/
theorem blockPadCols_transpose {m n k : ℕ} (hkn : k ≤ n) (L₀ : Matrix (Fin m) (Fin k) ℝ) :
    (blockPadCols hkn L₀)ᵀ = blockPadRows hkn L₀ᵀ :=
  transpose_transpose _

/-- Transposing `blockPadRows` gives `blockPadCols` of the transpose. -/
theorem blockPadRows_transpose {m n k : ℕ} (hkm : k ≤ m) (R₀ : Matrix (Fin k) (Fin n) ℝ) :
    (blockPadRows hkm R₀)ᵀ = blockPadCols hkm R₀ᵀ := by
  simp [blockPadCols_def]

/-- Multiplying `blockPadCols hkn L₀ * Q` reduces to the product of `L₀` with the leading `k`
rows of `Q`. -/
theorem blockPadCols_mul_eq_submatrix {m n k p : ℕ} (hkn : k ≤ n)
    (L₀ : Matrix (Fin m) (Fin k) ℝ) (Q : Matrix (Fin n) (Fin p) ℝ) :
    blockPadCols hkn L₀ * Q = L₀ * Q.submatrix (Fin.castLE hkn) id := by
  apply transpose_injective
  rw [transpose_mul, blockPadCols_transpose, mul_blockPadRows_eq_submatrix, transpose_mul]
  rfl

end BlockEmbeddings

section ElementaryWay

variable {m n : ℕ}

/-- Every vector in the null space $\mathcal{N}(\mathbf{A})$ is orthogonal (under dot product) to
every vector in the row space $\mathcal{C}(\mathbf{A}^\top)$ of $\mathbf{A}$. -/
theorem dotProduct_eq_zero_of_mem_nullSpace_of_mem_rowSpace (A : Matrix (Fin m) (Fin n) ℝ)
    {x y : Fin n → ℝ} (hx : x ∈ nullSpace A) (hy : y ∈ rowSpace A) :
    x ⬝ᵥ y = 0 := by
  rw [mem_nullSpace_iff] at hx
  rw [rowSpace_def] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    rw [dotProduct_comm]
    exact congrFun hx i
  | zero => exact dotProduct_zero x
  | add u v _ _ hu hv => rw [dotProduct_add, hu, hv, add_zero]
  | smul c u _ hu => rw [dotProduct_smul, hu, smul_zero]

/-- If $r_1, \dots, r_k \in \mathcal{C}(\mathbf{A}^\top)$ are linearly independent vectors in the
row space of $\mathbf{A}$, then $\mathbf{A} r_1, \dots, \mathbf{A} r_k$ are linearly independent
vectors in the column space $\mathcal{C}(\mathbf{A})$. -/
theorem linearIndependent_mulVec_of_linearIndependent_mem_rowSpace
    (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} {r : Fin k → (Fin n → ℝ)}
    (hr_mem : ∀ i, r i ∈ rowSpace A) (hr_li : LinearIndependent ℝ r) :
    LinearIndependent ℝ (fun i ↦ A *ᵥ r i) := by
  rw [Fintype.linearIndependent_iff] at hr_li ⊢
  intro g hg
  let v : Fin n → ℝ := ∑ i, g i • r i
  have hv_row : v ∈ rowSpace A :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hr_mem i)
  have hv_null : v ∈ nullSpace A := by
    rw [mem_nullSpace_iff, mulVec_sum]
    simpa only [mulVec_smul] using hg
  have hv_dot : v ⬝ᵥ v = 0 :=
    dotProduct_eq_zero_of_mem_nullSpace_of_mem_rowSpace A hv_null hv_row
  have hv_zero : v = 0 := dotProduct_self_eq_zero.mp hv_dot
  exact hr_li g hv_zero

/-- Elementary inequality $\dim(\mathcal{C}(\mathbf{A}^\top)) \le \dim(\mathcal{C}(\mathbf{A}))$:
mapping a basis of the row space by $\mathbf{A}$ yields linearly independent columns in
$\mathcal{C}(\mathbf{A})$. -/
theorem rowRank_le_colRank_elementary (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank A ≤ colRank A := by
  let b := Module.finBasis ℝ (rowSpace A)
  let r : Fin (rowRank A) → (Fin n → ℝ) := fun i ↦ (b i : Fin n → ℝ)
  have hr_mem : ∀ i, r i ∈ rowSpace A := fun i ↦ (b i).2
  have hr_li : LinearIndependent ℝ r :=
    b.linearIndependent.map' (rowSpace A).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hAr_li : LinearIndependent ℝ (fun i ↦ A *ᵥ r i) :=
    linearIndependent_mulVec_of_linearIndependent_mem_rowSpace A hr_mem hr_li
  let w : Fin (rowRank A) → colSpace A := fun i ↦
    ⟨A *ᵥ r i, (mem_colSpace_iff A (A *ᵥ r i)).mpr ⟨r i, rfl⟩⟩
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff] at hAr_li ⊢
    intro g hg
    have hg' := congrArg (colSpace A).subtype hg
    rw [map_sum, map_zero] at hg'
    simp only [LinearMap.map_smul, Submodule.coe_subtype] at hg'
    exact hAr_li g hg'
  simpa [colRank_def] using hw_li.fintype_card_le_finrank

/-- **Row Rank Equals Column Rank (Elementary Proof)** (First Way): for every matrix $\mathbf{A}
\in \mathbb{R}^{m \times n}$, the dimension of its row
space equals the dimension of its column space. -/
theorem rowRank_eq_colRank_elementary (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank A = colRank A :=
  le_antisymm (rowRank_le_colRank_elementary A) (rowRank_le_colRank_elementary Aᵀ)

/-- Byproduct of the elementary proof: if $\{r_1, \dots, r_r\}$ is a basis of the row space of
$\mathbf{A}$, then $\{\mathbf{A} r_1, \dots, \mathbf{A} r_r\}$ is a basis of the column space of
$\mathbf{A}$. -/
noncomputable def basis_colSpace_of_basis_rowSpace (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Module.Basis (Fin (rowRank A)) ℝ (rowSpace A)) :
    Module.Basis (Fin (rowRank A)) ℝ (colSpace A) :=
  let r : Fin (rowRank A) → (Fin n → ℝ) := fun i ↦ (b i : Fin n → ℝ)
  have hr_li : LinearIndependent ℝ r :=
    b.linearIndependent.map' (rowSpace A).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hAr_li : LinearIndependent ℝ (fun i ↦ A *ᵥ r i) :=
    linearIndependent_mulVec_of_linearIndependent_mem_rowSpace A (fun i ↦ (b i).2) hr_li
  let w : Fin (rowRank A) → colSpace A := fun i ↦
    ⟨A *ᵥ r i, (mem_colSpace_iff A (A *ᵥ r i)).mpr ⟨r i, rfl⟩⟩
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff] at hAr_li ⊢
    intro g hg
    have hg' := congrArg (colSpace A).subtype hg
    rw [map_sum, map_zero] at hg'
    simp only [LinearMap.map_smul, Submodule.coe_subtype] at hg'
    exact hAr_li g hg'
  have hw_span : ⊤ ≤ Submodule.span ℝ (Set.range w) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hw_li, Fintype.card_fin,
      ← colRank_def, rowRank_eq_colRank_elementary A]
  Module.Basis.mk hw_li hw_span

/-- Evaluation of `basis_colSpace_of_basis_rowSpace` on basis index `i`. -/
@[simp]
theorem basis_colSpace_of_basis_rowSpace_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Module.Basis (Fin (rowRank A)) ℝ (rowSpace A)) (i : Fin (rowRank A)) :
    (basis_colSpace_of_basis_rowSpace A b i : Fin m → ℝ) = A *ᵥ (b i : Fin n → ℝ) := by
  simp [basis_colSpace_of_basis_rowSpace]

/-- Byproduct of the elementary proof: if $\{c_1, \dots, c_r\}$ is a basis of the column space of
$\mathbf{A}$, then $\{\mathbf{A}^\top c_1, \dots, \mathbf{A}^\top c_r\}$ is a basis of the row
space of $\mathbf{A}$. -/
noncomputable def basis_rowSpace_of_basis_colSpace (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Module.Basis (Fin (colRank A)) ℝ (colSpace A)) :
    Module.Basis (Fin (colRank A)) ℝ (rowSpace A) :=
  basis_colSpace_of_basis_rowSpace Aᵀ b

/-- Byproduct for square nonsingular matrices: if $\mathbf{A} \in \mathbb{R}^{n \times n}$ is
invertible (`IsUnit A`) and $\{c_1, \dots, c_n\}$ is a basis of the column space of $\mathbf{A}$,
then $\{\mathbf{A}^{-1} c_1, \dots, \mathbf{A}^{-1} c_n\}$ is a basis of the row space of
$\mathbf{A}$. -/
noncomputable def basis_rowSpace_of_isUnit_of_basis_colSpace {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (b : Module.Basis (Fin n) ℝ (colSpace A)) :
    Module.Basis (Fin n) ℝ (rowSpace A) :=
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let c : Fin n → (Fin n → ℝ) := fun i ↦ (b i : Fin n → ℝ)
  have hc_li : LinearIndependent ℝ c :=
    b.linearIndependent.map' (colSpace A).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hrow_top : rowSpace A = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rowRank_def, rowRank_eq_colRank_elementary, colRank_eq_rank,
      Matrix.rank_of_isUnit A hA, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]
  let w : Fin n → rowSpace A := fun i ↦ ⟨A⁻¹ *ᵥ c i, hrow_top ▸ Submodule.mem_top⟩
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff] at hc_li ⊢
    intro g hg
    have hg' := congrArg (rowSpace A).subtype hg
    rw [map_sum, map_zero] at hg'
    simp only [LinearMap.map_smul, Submodule.coe_subtype] at hg'
    have hsum : A⁻¹ *ᵥ (∑ i, g i • c i) = 0 := by
      rw [mulVec_sum]
      simpa only [mulVec_smul] using hg'
    have hmul : ∑ i, g i • c i = 0 := by
      calc ∑ i, g i • c i = 1 *ᵥ (∑ i, g i • c i) := (one_mulVec _).symm
        _ = (A * A⁻¹) *ᵥ (∑ i, g i • c i) := by rw [Matrix.mul_nonsing_inv A hdet]
        _ = A *ᵥ (A⁻¹ *ᵥ (∑ i, g i • c i)) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hsum, mulVec_zero]
    exact hc_li g hmul
  have hw_span : ⊤ ≤ Submodule.span ℝ (Set.range w) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hw_li, Fintype.card_fin,
      hrow_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
  Module.Basis.mk hw_li hw_span

end ElementaryWay

section FundamentalTheorem

variable {m n : ℕ}

/-- Embeds a submodule $W \le \mathbb{R}^n$ into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def toEuclideanSubspace (W : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  W.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

/-- Membership in `toEuclideanSubspace W` is equivalent to membership of `.ofLp` in `W`. -/
@[simp, grind =]
theorem mem_toEuclideanSubspace_iff (W : Submodule ℝ (Fin n → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ toEuclideanSubspace W ↔ x.ofLp ∈ W := by
  simp [toEuclideanSubspace]

/-- `toEuclideanSubspace` preserves `Module.finrank`. -/
theorem finrank_toEuclideanSubspace (W : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (toEuclideanSubspace W) = Module.finrank ℝ W :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.finrank_map_eq W

/-- In `EuclideanSpace ℝ (Fin n)`, the null space $\mathcal{N}(\mathbf{A})$ is the exact
orthogonal complement of the row space $\mathcal{C}(\mathbf{A}^\top)$. -/
theorem toEuclideanSubspace_nullSpace_eq_orthogonal (A : Matrix (Fin m) (Fin n) ℝ) :
    toEuclideanSubspace (nullSpace A) = (toEuclideanSubspace (rowSpace A))ᗮ := by
  ext x
  rw [mem_toEuclideanSubspace_iff, Submodule.mem_orthogonal]
  constructor
  · intro hx y hy
    rw [mem_toEuclideanSubspace_iff] at hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_eq_zero_of_mem_nullSpace_of_mem_rowSpace A hx hy
  · intro horth
    rw [mem_nullSpace_iff]
    ext i
    have hrow : WithLp.toLp 2 (A.row i) ∈ toEuclideanSubspace (rowSpace A) := by
      rw [mem_toEuclideanSubspace_iff, rowSpace_def]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hi := horth (WithLp.toLp 2 (A.row i)) hrow
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      dotProduct_comm] at hi
    exact hi

/-- In `EuclideanSpace ℝ (Fin m)`, the left null space $\mathcal{N}(\mathbf{A}^\top)$ is the
exact orthogonal complement of the column space $\mathcal{C}(\mathbf{A})$. -/
theorem toEuclideanSubspace_leftNullSpace_eq_orthogonal (A : Matrix (Fin m) (Fin n) ℝ) :
    toEuclideanSubspace (leftNullSpace A) = (toEuclideanSubspace (colSpace A))ᗮ := by
  simpa only [leftNullSpace_def, rowSpace_eq_colSpace_transpose, Matrix.transpose_transpose] using
    toEuclideanSubspace_nullSpace_eq_orthogonal Aᵀ

/-- Basis of $\mathbb{R}^n$ formed by combining a basis of the row space
$\mathcal{C}(\mathbf{A}^\top)$ and a basis of the null space $\mathcal{N}(\mathbf{A})$. -/
noncomputable def fundamentalBasisDomain (A : Matrix (Fin m) (Fin n) ℝ) :
    Module.Basis (Fin (rowRank A) ⊕ Fin (Module.finrank ℝ (nullSpace A))) ℝ (Fin n → ℝ) :=
  let bR : Module.Basis (Fin (rowRank A)) ℝ (rowSpace A) := Module.finBasis ℝ (rowSpace A)
  let bN := Module.finBasis ℝ (nullSpace A)
  let bC := basis_colSpace_of_basis_rowSpace A bR
  let f : Fin (rowRank A) ⊕ Fin (Module.finrank ℝ (nullSpace A)) → (Fin n → ℝ) :=
    Sum.elim (fun i ↦ (bR i : Fin n → ℝ)) (fun j ↦ (bN j : Fin n → ℝ))
  have hf_li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    let uR : Fin n → ℝ := ∑ i, g (Sum.inl i) • (bR i : Fin n → ℝ)
    let uN : Fin n → ℝ := ∑ j, g (Sum.inr j) • (bN j : Fin n → ℝ)
    have huR_mem : uR ∈ rowSpace A :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bR i).2
    have huN_mem : uN ∈ nullSpace A :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bN j).2
    have hsum : uR + uN = 0 := hg
    have huR_eq : uR = -uN := eq_neg_of_add_eq_zero_left hsum
    have huR_null : uR ∈ nullSpace A := huR_eq ▸ Submodule.neg_mem _ huN_mem
    have huR_zero : uR = 0 :=
      dotProduct_self_eq_zero.mp
        (dotProduct_eq_zero_of_mem_nullSpace_of_mem_rowSpace A huR_null huR_mem)
    have huN_zero : uN = 0 := by
      have : -uN = 0 := huR_eq ▸ huR_zero
      exact neg_eq_zero.mp this
    have hbR_li : LinearIndependent ℝ (fun i ↦ (bR i : Fin n → ℝ)) :=
      bR.linearIndependent.map' (rowSpace A).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hbN_li : LinearIndependent ℝ (fun j ↦ (bN j : Fin n → ℝ)) :=
      bN.linearIndependent.map' (nullSpace A).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    intro s
    cases s with
    | inl i => exact Fintype.linearIndependent_iff.mp hbR_li _ huR_zero i
    | inr j => exact Fintype.linearIndependent_iff.mp hbN_li _ huN_zero j
  have hf_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro x _
    have hAx : A *ᵥ x ∈ colSpace A := (mem_colSpace_iff A (A *ᵥ x)).mpr ⟨x, rfl⟩
    let c := bC.repr ⟨A *ᵥ x, hAx⟩
    have hAx_eq : A *ᵥ x = ∑ i, c i • (A *ᵥ (bR i : Fin n → ℝ)) := by
      have h1 := congrArg (colSpace A).subtype (bC.sum_repr ⟨A *ᵥ x, hAx⟩)
      rw [map_sum] at h1
      simp only [LinearMap.map_smul, Submodule.coe_subtype] at h1
      refine h1.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp only [bC, c]
      rw [basis_colSpace_of_basis_rowSpace_apply]
    let z : Fin n → ℝ := x - ∑ i, c i • (bR i : Fin n → ℝ)
    have hz_null : z ∈ nullSpace A := by
      rw [mem_nullSpace_iff, mulVec_sub, mulVec_sum]
      simp only [mulVec_smul]
      exact sub_eq_zero.mpr hAx_eq
    let d := bN.repr ⟨z, hz_null⟩
    have hz_eq : z = ∑ j, d j • (bN j : Fin n → ℝ) := by
      have h1 := congrArg (nullSpace A).subtype (bN.sum_repr ⟨z, hz_null⟩)
      rw [map_sum] at h1
      simpa only [LinearMap.map_smul, Submodule.coe_subtype] using h1.symm
    have hx_eq : x = (∑ i, c i • f (Sum.inl i)) + (∑ j, d j • f (Sum.inr j)) := by
      calc x = (∑ i, c i • (bR i : Fin n → ℝ)) + z := (add_sub_cancel _ _).symm
        _ = (∑ i, c i • f (Sum.inl i)) + (∑ j, d j • f (Sum.inr j)) := by rw [hz_eq]; rfl
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_) (Submodule.sum_mem _ fun j _ ↦ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  Module.Basis.mk hf_li hf_span

/-- Rank-nullity dimension identity for the row space and null space:
$\dim(\mathcal{N}(\mathbf{A})) + \dim(\mathcal{C}(\mathbf{A}^\top)) = n$. -/
theorem finrank_nullSpace_add_rowRank (A : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (nullSpace A) + rowRank A = n := by
  have hcard := Module.finrank_eq_card_basis (fundamentalBasisDomain A)
  simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- Rank-nullity dimension identity for the column space and left null space:
$\dim(\mathcal{N}(\mathbf{A}^\top)) + \dim(\mathcal{C}(\mathbf{A})) = m$. -/
theorem finrank_leftNullSpace_add_colRank (A : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (leftNullSpace A) + colRank A = m :=
  finrank_nullSpace_add_rowRank Aᵀ

/-- The row space $\mathcal{C}(\mathbf{A}^\top)$ and null space $\mathcal{N}(\mathbf{A})$ are
complementary subspaces of $\mathbb{R}^n$. -/
theorem isCompl_rowSpace_nullSpace (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompl (rowSpace A) (nullSpace A) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr ?_
  · rw [← rowRank_def, Module.finrank_pi, Fintype.card_fin, add_comm]
    exact (finrank_nullSpace_add_rowRank A).ge
  · refine Submodule.disjoint_def.mpr fun x hxR hxN ↦ ?_
    exact dotProduct_self_eq_zero.mp
      (dotProduct_eq_zero_of_mem_nullSpace_of_mem_rowSpace A hxN hxR)

/-- The column space $\mathcal{C}(\mathbf{A})$ and left null space $\mathcal{N}(\mathbf{A}^\top)$
are complementary subspaces of $\mathbb{R}^m$. -/
theorem isCompl_colSpace_leftNullSpace (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompl (colSpace A) (leftNullSpace A) := by
  simpa only [leftNullSpace_def, rowSpace_eq_colSpace_transpose, Matrix.transpose_transpose] using
    isCompl_rowSpace_nullSpace Aᵀ

/-- **Fundamental Theorem of Linear Algebra**:
for any matrix $\mathbf{A} \in \mathbb{R}^{m \times n}$ of rank $r := \mathrm{rank}(\mathbf{A})$:
1. $\mathcal{N}(\mathbf{A})$ is the orthogonal complement of $\mathcal{C}(\mathbf{A}^\top)$ in
   $\mathbb{R}^n$, with $\dim(\mathcal{N}(\mathbf{A})) + \dim(\mathcal{C}(\mathbf{A}^\top)) = n$;
2. $\mathcal{N}(\mathbf{A}^\top)$ is the orthogonal complement of $\mathcal{C}(\mathbf{A})$ in
   $\mathbb{R}^m$, with $\dim(\mathcal{N}(\mathbf{A}^\top)) + \dim(\mathcal{C}(\mathbf{A})) = m$;
3. $\dim(\mathcal{C}(\mathbf{A}^\top)) = \dim(\mathcal{C}(\mathbf{A})) = r$,
   $\dim(\mathcal{N}(\mathbf{A})) = n - r$, and $\dim(\mathcal{N}(\mathbf{A}^\top)) = m - r$. -/
theorem fundamental_theorem_of_linear_algebra (A : Matrix (Fin m) (Fin n) ℝ) :
    toEuclideanSubspace (nullSpace A) = (toEuclideanSubspace (rowSpace A))ᗮ ∧
      Module.finrank ℝ (nullSpace A) + rowRank A = n ∧
      toEuclideanSubspace (leftNullSpace A) = (toEuclideanSubspace (colSpace A))ᗮ ∧
      Module.finrank ℝ (leftNullSpace A) + colRank A = m ∧
      rowRank A = A.rank ∧ colRank A = A.rank ∧
      Module.finrank ℝ (nullSpace A) = n - A.rank ∧
      Module.finrank ℝ (leftNullSpace A) = m - A.rank := by
  have hcol : colRank A = A.rank := colRank_eq_rank A
  have hrow : rowRank A = A.rank := (rowRank_eq_colRank_elementary A).trans hcol
  have hdimN : Module.finrank ℝ (nullSpace A) + rowRank A = n := finrank_nullSpace_add_rowRank A
  have hdimLN : Module.finrank ℝ (leftNullSpace A) + colRank A = m :=
    finrank_leftNullSpace_add_colRank A
  exact ⟨toEuclideanSubspace_nullSpace_eq_orthogonal A, hdimN,
    toEuclideanSubspace_leftNullSpace_eq_orthogonal A, hdimLN,
    hrow, hcol, by omega, by omega⟩

end FundamentalTheorem

end Papers.arxiv_2112_06638
