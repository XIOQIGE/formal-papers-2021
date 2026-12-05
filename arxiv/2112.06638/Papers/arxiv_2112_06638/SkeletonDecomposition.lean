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

public import Papers.arxiv_2112_06638.CRAndRankDecomposition

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer

/-!
# Skeleton / CUR Decomposition, Invertible Intersection, and Concrete Witnesses

This module formalizes Section 5 of Jun Lu, *On the Column and Row Ranks of a Matrix*
(`arXiv:2112.06638v1`), together with end-to-end intended-domain non-vacuity and sharpness
witnesses across all sections of the paper:
1. Skeleton / CUR decomposition (`exists_skeleton_decomposition`,
   `skeleton_decomposition_of_isUnit`): every $m \times n$ real matrix $\mathbf{A}$ of rank $r$
   factors as $\mathbf{A} = \mathbf{C} \mathbf{U}^{-1} \mathbf{R}$, where $\mathbf{C} =
   \mathbf{A}[:, J] \in \mathbb{R}^{m \times r}$ consists of $r$ linearly independent columns,
   $\mathbf{R} = \mathbf{A}[I, :] \in \mathbb{R}^{r \times n}$ consists of $r$ linearly
   independent rows, and $\mathbf{U} = \mathbf{A}[I, J] \in \mathbb{R}^{r \times r}$ is
   nonsingular.
2. Invertible intersection corollary (`linearIndependent_intersection_col`,
   `isUnit_intersection_of_independent_cols_and_rows`): whenever $\mathbf{A} \in \mathbb{R}^{m
   \times n}$ has rank $r$, $\mathbf{C} = \mathbf{A}[:, J]$ has $r$ linearly independent columns,
   and $\mathbf{R} = \mathbf{A}[I, :]$ has $r$ linearly independent rows, the intersection
   submatrix $\mathbf{U} = \mathbf{A}[I, J]$ is invertible and
   $\mathbf{A} = \mathbf{C} \mathbf{U}^{-1} \mathbf{R}$.
3. Intended-domain non-vacuity witness on a rectangular rank-deficient $3 \times 4$ matrix of
   rank $2$ (`witnessMatrix`, `witnessMatrix_rank_eq_two`, `witnessMatrix_skeleton_decomposition`,
   `witnessMatrix_joint_decompositions`) and sharpness counterexample for dependent selections
   (`exists_singular_intersection_of_dependent_cols`).

## Main declarations

- `Papers.arxiv_2112_06638.exists_skeleton_decomposition`,
  `Papers.arxiv_2112_06638.skeleton_decomposition_of_isUnit`: Skeleton / CUR decomposition.
- `Papers.arxiv_2112_06638.linearIndependent_intersection_col`,
  `Papers.arxiv_2112_06638.isUnit_intersection_of_independent_cols_and_rows`: invertibility
  of the $r \times r$ intersection submatrix for arbitrary independent column and row selections.
- `Papers.arxiv_2112_06638.witnessMatrix`,
  `Papers.arxiv_2112_06638.witnessMatrix_rank_eq_two`,
  `Papers.arxiv_2112_06638.witnessMatrix_skeleton_decomposition`,
  `Papers.arxiv_2112_06638.witnessMatrix_joint_decompositions`,
  `Papers.arxiv_2112_06638.exists_singular_intersection_of_dependent_cols`: concrete
  intended-domain witnesses and sharpness counterexamples.

## Source correspondence

Corresponds to `matrixRank.tex` (`arXiv:2112.06638v1`):
- Section 5 (`Skeleton/CUR Decomposition`, lines 1066–1158):
  `exists_skeleton_decomposition` (Theorem ),
  `skeleton_decomposition_of_isUnit` (line 1124),
  `linearIndependent_intersection_col` (lines 1149–1155), and
  `isUnit_intersection_of_independent_cols_and_rows`
  (Corollary ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_06638

open Matrix Submodule

section SkeletonDecomposition

variable {m n r : ℕ}

/-- **Skeleton / CUR Decomposition**: any matrix
$\mathbf{A} \in \mathbb{R}^{m \times n}$ of rank $r := \mathrm{rank}(\mathbf{A})$ can be factored
as
$$\mathbf{A} = \mathbf{C} \mathbf{U}^{-1} \mathbf{R},$$
where $\mathbf{C} = \mathbf{A}[:, J] \in \mathbb{R}^{m \times r}$ consists of $r$ linearly
independent columns of $\mathbf{A}$, $\mathbf{R} = \mathbf{A}[I, :] \in \mathbb{R}^{r \times n}$
consists of $r$ linearly independent rows of $\mathbf{A}$, and
$\mathbf{U} = \mathbf{A}[I, J] \in \mathbb{R}^{r \times r}$ is the nonsingular submatrix on
their intersection. -/
theorem exists_skeleton_decomposition (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (I : Fin A.rank ↪ Fin m) (J : Fin A.rank ↪ Fin n),
      let C := A.submatrix id J
      let R := A.submatrix I id
      let U := A.submatrix I J
      LinearIndependent ℝ C.col ∧
      LinearIndependent ℝ R.row ∧
      IsUnit U ∧
      A = C * U⁻¹ * R := by
  obtain ⟨I, J, hU_det⟩ := Matrix.exists_row_col_basis_submatrix A
  have hr : Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
  have hU_unit : IsUnit (A.submatrix I J) := (Matrix.isUnit_iff_isUnit_det _).mpr hU_det
  have hC_rank : (A.submatrix id J).rank = Fintype.card (Fin A.rank) :=
    (Matrix.rank_submatrix_col_eq_of_isUnit_det hr hU_det).trans hr.symm
  have hR_rank : (A.submatrix I id).rank = Fintype.card (Fin A.rank) :=
    (Matrix.rank_submatrix_row_eq_of_isUnit_det hr hU_det).trans hr.symm
  have hC_li : LinearIndependent ℝ (A.submatrix id J).col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols, hC_rank]
  have hR_li : LinearIndependent ℝ (A.submatrix I id).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, hR_rank]
  have hfac : A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id = A := by
    simpa only [Matrix.mul_assoc] using Matrix.submatrix_col_mul_inv_mul_submatrix_eq hr hU_det
  exact ⟨I, J, hC_li, hR_li, hU_unit, hfac.symm⟩

/-- Square nonsingular special case of Skeleton Decomposition (Section 5, line 1124): when
$\mathbf{A} \in \mathbb{R}^{n \times n}$ is invertible (`IsUnit A`), choosing all rows and
columns ($\mathbf{C} = \mathbf{R} = \mathbf{U} = \mathbf{A}$) reduces the decomposition to
$\mathbf{A} = \mathbf{A} \mathbf{A}^{-1} \mathbf{A}$. -/
theorem skeleton_decomposition_of_isUnit {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A.rank = n ∧ A = A * A⁻¹ * A := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨by simpa using Matrix.rank_of_isUnit A hA, ?_⟩
  rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mul]

/-- Intermediate column-independence step in the proof of Corollary
 (lines 1149–1155): when $\mathbf{A}$ has rank $r$,
$\mathbf{C} = \mathbf{A}[:, J]$ has $r$ linearly independent columns, and
$\mathbf{R} = \mathbf{A}[I, :]$ has $r$ linearly independent rows, every column of $\mathbf{R}$
lies in the column space of $\mathbf{U} = \mathbf{A}[I, J]$, so the columns of $\mathbf{U}$ are
linearly independent. -/
theorem linearIndependent_intersection_col (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = r) {I : Fin r ↪ Fin m} {J : Fin r ↪ Fin n}
    (hC : LinearIndependent ℝ (A.submatrix id J).col)
    (hR : LinearIndependent ℝ (A.submatrix I id).row) :
    LinearIndependent ℝ (A.submatrix I J).col := by
  have hC_span : Submodule.span ℝ (Set.range (A.submatrix id J).col) = colSpace A := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [colSpace_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨J k, rfl⟩
    · rw [← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hC, Fintype.card_fin,
        ← colRank_def, colRank_eq_rank, hA]
  have hU_span : colSpace (A.submatrix I J) = colSpace (A.submatrix I id) := by
    refine le_antisymm ?_ ?_
    · rw [colSpace_def, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [colSpace_def]
      exact Submodule.subset_span ⟨J k, rfl⟩
    · rw [colSpace_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hcol_mem : A.col j ∈ Submodule.span ℝ (Set.range (A.submatrix id J).col) := by
        rw [hC_span, colSpace_def]
        exact Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hcol_mem
      rw [SetLike.mem_coe, mem_colSpace_iff]
      refine ⟨x, ?_⟩
      ext k
      have hk := congrFun hx (I k)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
  have hU_colRank : colRank (A.submatrix I J) = r := by
    rw [colRank_def, hU_span, ← colRank_def, ← rowRank_eq_colRank_elementary, rowRank_def,
      rowSpace_def, ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hR,
      Fintype.card_fin]
  exact linearIndependent_iff_card_eq_finrank_span.mpr ((Fintype.card_fin r).trans hU_colRank.symm)

/-- **Invertible Intersection Corollary**: if
$\mathbf{A} \in \mathbb{R}^{m \times n}$ has rank $r$, $\mathbf{C} = \mathbf{A}[:, J]$ contains
$r$ linearly independent columns of $\mathbf{A}$, and $\mathbf{R} = \mathbf{A}[I, :]$ contains
$r$ linearly independent rows of $\mathbf{A}$, then the $r \times r$ intersection submatrix
$\mathbf{U} = \mathbf{A}[I, J]$ is invertible and $\mathbf{A} = \mathbf{C} \mathbf{U}^{-1}
\mathbf{R}$. -/
theorem isUnit_intersection_of_independent_cols_and_rows (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = r) {I : Fin r ↪ Fin m} {J : Fin r ↪ Fin n}
    (hC : LinearIndependent ℝ (A.submatrix id J).col)
    (hR : LinearIndependent ℝ (A.submatrix I id).row) :
    IsUnit (A.submatrix I J) ∧
      A = (A.submatrix id J) * (A.submatrix I J)⁻¹ * (A.submatrix I id) := by
  have hr : Fintype.card (Fin r) = A.rank := (Fintype.card_fin r).trans hA.symm
  have hC_rank : (A.submatrix id J).rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp hC, Fintype.card_fin, hA]
  have hR_rank : (A.submatrix I id).rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp hR, Fintype.card_fin, hA]
  have hU_det : IsUnit (A.submatrix I J).det :=
    Matrix.isUnit_det_submatrix_of_rank_eq hr hR_rank hC_rank
  have hU_unit : IsUnit (A.submatrix I J) := (Matrix.isUnit_iff_isUnit_det _).mpr hU_det
  have hfac : A.submatrix id J * (A.submatrix I J)⁻¹ * A.submatrix I id = A := by
    simpa only [Matrix.mul_assoc] using Matrix.submatrix_col_mul_inv_mul_submatrix_eq hr hU_det
  exact ⟨hU_unit, hfac.symm⟩

end SkeletonDecomposition

section Witnesses

/-- Concrete rectangular rank-deficient witness matrix $\mathbf{A}_0 \in \mathbb{R}^{3 \times 4}$
of rank $2$, with linearly independent columns $\{1, 2\}$ and linearly independent rows $\{0, 2\}$
whose $2 \times 2$ intersection submatrix $\begin{bmatrix} 0 & 2 \\ 1 & 3 \end{bmatrix}$ has
determinant $-2 \neq 0$. -/
def witnessMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 2, 1], ![0, 1, 1, 2], ![1, 1, 3, 3]]

/-- `witnessMatrix` has rank $2$ (strictly less than $\min\{3, 4\} = 3$, hence rank-deficient). -/
theorem witnessMatrix_rank_eq_two :
    witnessMatrix.rank = 2 ∧ ¬ IsFullRank witnessMatrix := by
  let I₀ : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  let J₀ : Fin 2 ↪ Fin 4 := ⟨![1, 2], by decide⟩
  have hU_det_val : (witnessMatrix.submatrix I₀ J₀).det = -2 := by
    rw [Matrix.det_fin_two]
    norm_num [witnessMatrix, I₀, J₀]
  have hU_det : IsUnit (witnessMatrix.submatrix I₀ J₀).det := by
    rw [hU_det_val]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hrank_ge : 2 ≤ witnessMatrix.rank := by
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (witnessMatrix.submatrix I₀ J₀).rank :=
          (Matrix.rank_of_det_ne_zero hU_det.ne_zero).symm
      _ ≤ witnessMatrix.rank := Matrix.rank_submatrix_le _ _ _
  have hrow_dep : witnessMatrix.row 2 = witnessMatrix.row 0 + witnessMatrix.row 1 := by
    ext j
    fin_cases j <;> norm_num [witnessMatrix]
  have hspan_le : rowSpace witnessMatrix ≤
      Submodule.span ℝ {witnessMatrix.row 0, witnessMatrix.row 1} := by
    rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · change witnessMatrix.row 2 ∈ _
      rw [hrow_dep]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp))
  have hrank_le : witnessMatrix.rank ≤ 2 := by
    rw [← colRank_eq_rank, ← rowRank_eq_colRank_elementary, rowRank_def]
    calc Module.finrank ℝ (rowSpace witnessMatrix)
        ≤ Module.finrank ℝ (Submodule.span ℝ {witnessMatrix.row 0, witnessMatrix.row 1}) :=
          Submodule.finrank_mono hspan_le
      _ ≤ Fintype.card (Fin 2) := by
          have hpair : ({witnessMatrix.row 0, witnessMatrix.row 1} : Set (Fin 4 → ℝ)) =
              Set.range ![witnessMatrix.row 0, witnessMatrix.row 1] := by
            ext v
            simp [or_comm]
          rw [hpair]
          exact (finrank_range_le_card _).trans (by simp)
      _ = 2 := Fintype.card_fin 2
  have hrank : witnessMatrix.rank = 2 := le_antisymm hrank_le hrank_ge
  refine ⟨hrank, ?_⟩
  rw [isFullRank_iff, hrank]
  decide

/-- Explicit non-trivial Skeleton / CUR factorization $\mathbf{A}_0 = \mathbf{C} \mathbf{U}^{-1}
\mathbf{R}$ of `witnessMatrix` using non-leading row indices $I_0 = [0, 2]$ and column indices
$J_0 = [1, 2]$. -/
theorem witnessMatrix_skeleton_decomposition :
    let I₀ : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
    let J₀ : Fin 2 ↪ Fin 4 := ⟨![1, 2], by decide⟩
    LinearIndependent ℝ (witnessMatrix.submatrix id J₀).col ∧
      LinearIndependent ℝ (witnessMatrix.submatrix I₀ id).row ∧
      IsUnit (witnessMatrix.submatrix I₀ J₀) ∧
      witnessMatrix =
        (witnessMatrix.submatrix id J₀) * (witnessMatrix.submatrix I₀ J₀)⁻¹ *
          (witnessMatrix.submatrix I₀ id) := by
  intro I₀ J₀
  have hU_det_val : (witnessMatrix.submatrix I₀ J₀).det = -2 := by
    rw [Matrix.det_fin_two]
    norm_num [witnessMatrix, I₀, J₀]
  have hU_det : IsUnit (witnessMatrix.submatrix I₀ J₀).det := by
    rw [hU_det_val]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hU_unit : IsUnit (witnessMatrix.submatrix I₀ J₀) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hU_det
  have hr : Fintype.card (Fin 2) = witnessMatrix.rank :=
    (Fintype.card_fin 2).trans witnessMatrix_rank_eq_two.1.symm
  have hC_rank : (witnessMatrix.submatrix id J₀).rank = Fintype.card (Fin 2) :=
    (Matrix.rank_submatrix_col_eq_of_isUnit_det hr hU_det).trans hr.symm
  have hR_rank : (witnessMatrix.submatrix I₀ id).rank = Fintype.card (Fin 2) :=
    (Matrix.rank_submatrix_row_eq_of_isUnit_det hr hU_det).trans hr.symm
  have hC_li : LinearIndependent ℝ (witnessMatrix.submatrix id J₀).col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols, hC_rank]
  have hR_li : LinearIndependent ℝ (witnessMatrix.submatrix I₀ id).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, hR_rank]
  have hfac : (witnessMatrix.submatrix id J₀) * (witnessMatrix.submatrix I₀ J₀)⁻¹ *
      (witnessMatrix.submatrix I₀ id) = witnessMatrix := by
    simpa only [Matrix.mul_assoc] using Matrix.submatrix_col_mul_inv_mul_submatrix_eq hr hU_det
  exact ⟨hC_li, hR_li, hU_unit, hfac.symm⟩

/-- Joint intended-domain instantiation verifying that all main theorems of the paper are
simultaneously inhabited and non-vacuous on the rank-2 rectangular matrix `witnessMatrix`. -/
theorem witnessMatrix_joint_decompositions :
    rowRank witnessMatrix = 2 ∧
      colRank witnessMatrix = 2 ∧
      Module.finrank ℝ (nullSpace witnessMatrix) = 2 ∧
      Module.finrank ℝ (leftNullSpace witnessMatrix) = 1 ∧
      (∃ (U : Matrix (Fin 3) (Fin 3) ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ)
        (V : Matrix (Fin 4) (Fin 4) ℝ),
        U ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
        L.IsLowerTriangular ∧ IsUnit L ∧
        witnessMatrix = U * blockDiagZero (m := 3) (n := 4) (r := 2) (by omega) (by omega) L * V) ∧
      (∃ (C : Matrix (Fin 3) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 4) ℝ),
        C.rank = 2 ∧ R.rank = 2 ∧ witnessMatrix = C * R) ∧
      (∃ (E₁ : Matrix (Fin 3) (Fin 3) ℝ) (E₂ : Matrix (Fin 4) (Fin 4) ℝ),
        IsUnit E₁ ∧ IsUnit E₂ ∧
        witnessMatrix =
          E₁ * blockDiagZero (m := 3) (n := 4) (r := 2) (by omega) (by omega) 1 * E₂) := by
  have hrk : witnessMatrix.rank = 2 := witnessMatrix_rank_eq_two.1
  have hft := fundamental_theorem_of_linear_algebra witnessMatrix
  obtain ⟨_, hdimN, _, hdimLN, hrow, hcol, hN, hLN⟩ := hft
  obtain ⟨U, L, V, hU, hV, hL_tri, hL_unit, hULV⟩ := exists_full_ulv_decomposition witnessMatrix
  obtain ⟨D, F, hD_rk, hF_rk, hDF⟩ := exists_rank_decomposition_via_ulv witnessMatrix
  obtain ⟨E₁, E₂, hE₁, hE₂, hEq⟩ := exists_invertible_equivalence_normal_form witnessMatrix
  have hcol2 : colRank witnessMatrix = 2 := hcol.trans hrk
  refine ⟨hrow.trans hrk, hcol2, by omega, by omega, ?_, ?_, ?_⟩
  · refine ⟨U, L.submatrix (finCongr hcol2.symm) (finCongr hcol2.symm), V, hU, hV, ?_, ?_, ?_⟩
    · intro i j hij
      exact hL_tri (by simpa using hij)
    · rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.det_reindex_self] using (Matrix.isUnit_iff_isUnit_det L).mp hL_unit
    · calc witnessMatrix = U * blockDiagZero _ _ L * V := hULV
        _ = U * blockDiagZero (m := 3) (n := 4) (r := 2) (by omega) (by omega)
              (L.submatrix (finCongr hcol2.symm) (finCongr hcol2.symm)) * V := by
            congr 1
            congr 1
            ext i j
            by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2
            · have hi' : (i : ℕ) < colRank witnessMatrix := hcol2 ▸ hi
              have hj' : (j : ℕ) < colRank witnessMatrix := hcol2 ▸ hj
              rw [blockDiagZero_apply_lt _ _ _ hi' hj', blockDiagZero_apply_lt _ _ _ hi hj]
              rfl
            · have hjge : 2 ≤ (j : ℕ) := Nat.not_lt.mp hj
              have hjge' : colRank witnessMatrix ≤ (j : ℕ) := hcol2 ▸ hjge
              rw [blockDiagZero_apply_of_ge_right _ _ _ i hjge',
                blockDiagZero_apply_of_ge_right _ _ _ i hjge]
            · have hige : 2 ≤ (i : ℕ) := Nat.not_lt.mp hi
              have hige' : colRank witnessMatrix ≤ (i : ℕ) := hcol2 ▸ hige
              rw [blockDiagZero_apply_of_ge_left _ _ _ hige' j,
                blockDiagZero_apply_of_ge_left _ _ _ hige j]
            · have hige : 2 ≤ (i : ℕ) := Nat.not_lt.mp hi
              have hige' : colRank witnessMatrix ≤ (i : ℕ) := hcol2 ▸ hige
              rw [blockDiagZero_apply_of_ge_left _ _ _ hige' j,
                blockDiagZero_apply_of_ge_left _ _ _ hige j]
  · refine ⟨D.submatrix (Equiv.refl _) (finCongr hrk.symm),
      F.submatrix (finCongr hrk.symm) (Equiv.refl _), ?_, ?_, ?_⟩
    · exact (Matrix.rank_submatrix D (Equiv.refl _) (finCongr hrk.symm)).trans (hD_rk.trans hrk)
    · exact (Matrix.rank_submatrix F (finCongr hrk.symm) (Equiv.refl _)).trans (hF_rk.trans hrk)
    · calc witnessMatrix = D * F := hDF
        _ = D.submatrix (Equiv.refl _) (finCongr hrk.symm) *
              F.submatrix (finCongr hrk.symm) (Equiv.refl _) := by
            ext i j
            rw [Matrix.mul_apply, Matrix.mul_apply]
            exact (Equiv.sum_comp (finCongr hrk.symm) fun k ↦ D i k * F k j).symm
  · refine ⟨E₁, E₂, hE₁, hE₂, ?_⟩
    calc witnessMatrix = E₁ * blockDiagZero _ _ 1 * E₂ := hEq
      _ = E₁ * blockDiagZero (m := 3) (n := 4) (r := 2) (by omega) (by omega) 1 * E₂ := by
          congr 1
          congr 1
          ext i j
          by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2
          · have hi' : (i : ℕ) < witnessMatrix.rank := hrk ▸ hi
            have hj' : (j : ℕ) < witnessMatrix.rank := hrk ▸ hj
            rw [blockDiagZero_apply_lt _ _ _ hi' hj', blockDiagZero_apply_lt _ _ _ hi hj]
            simp [Matrix.one_apply]
          · have hjge : 2 ≤ (j : ℕ) := Nat.not_lt.mp hj
            have hjge' : witnessMatrix.rank ≤ (j : ℕ) := hrk ▸ hjge
            rw [blockDiagZero_apply_of_ge_right _ _ _ i hjge',
              blockDiagZero_apply_of_ge_right _ _ _ i hjge]
          · have hige : 2 ≤ (i : ℕ) := Nat.not_lt.mp hi
            have hige' : witnessMatrix.rank ≤ (i : ℕ) := hrk ▸ hige
            rw [blockDiagZero_apply_of_ge_left _ _ _ hige' j,
              blockDiagZero_apply_of_ge_left _ _ _ hige j]
          · have hige : 2 ≤ (i : ℕ) := Nat.not_lt.mp hi
            have hige' : witnessMatrix.rank ≤ (i : ℕ) := hrk ▸ hige
            rw [blockDiagZero_apply_of_ge_left _ _ _ hige' j,
              blockDiagZero_apply_of_ge_left _ _ _ hige j]

/-- Sharpness counterexample for Corollary : if
$\mathbf{A} \in \mathbb{R}^{3 \times 3}$ has rank $2$ and $\mathbf{R} = \mathbf{A}[I, :]$ has
$2$ linearly independent rows, but $\mathbf{C} = \mathbf{A}[:, J]$ selects $2$ linearly
*dependent* columns, then the $2 \times 2$ intersection $\mathbf{U} = \mathbf{A}[I, J]$ fails
to be invertible. -/
theorem exists_singular_intersection_of_dependent_cols :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (I : Fin 2 ↪ Fin 3) (J : Fin 2 ↪ Fin 3),
      A.rank = 2 ∧
      LinearIndependent ℝ (A.submatrix I id).row ∧
      ¬ LinearIndependent ℝ (A.submatrix id J).col ∧
      ¬ IsUnit (A.submatrix I J) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 2, 0], ![2, 4, 0], ![0, 0, 1]]
  let I : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  let J : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
  have hU_sing : ¬ IsUnit (A.submatrix I J) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (A.submatrix I J).det = 0 := by
      rw [Matrix.det_fin_two]
      norm_num [A, I, J]
    rw [hdet]
    exact not_isUnit_zero
  have hC_dep : ¬ LinearIndependent ℝ (A.submatrix id J).col := by
    intro hli
    have h0 := Fintype.linearIndependent_iff.mp hli ![2, -1] (by
      ext i
      fin_cases i <;> norm_num [A, J]) 0
    norm_num at h0
  have hR_li : LinearIndependent ℝ (A.submatrix I id).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have h0 := congrFun hg 0
      simp [Fin.sum_univ_two, Matrix.row, A, I] at h0
      linarith
    have hg1 : g 1 = 0 := by
      have h2 := congrFun hg 2
      simp [Fin.sum_univ_two, Matrix.row, A, I] at h2
      linarith
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hrank : A.rank = 2 := by
    let J₀ : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
    have hdet₀ : IsUnit (A.submatrix I J₀).det := by
      have hd : (A.submatrix I J₀).det = 1 := by
        rw [Matrix.det_fin_two]
        norm_num [A, I, J₀]
      rw [hd]
      exact isUnit_one
    have hge : 2 ≤ A.rank := by
      calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = (A.submatrix I J₀).rank := (Matrix.rank_of_det_ne_zero hdet₀.ne_zero).symm
        _ ≤ A.rank := Matrix.rank_submatrix_le _ _ _
    have hrow1 : A.row 1 = (2 : ℝ) • A.row 0 := by
      ext j
      fin_cases j <;> norm_num [A]
    have hspan_le : rowSpace A ≤ Submodule.span ℝ {A.row 0, A.row 2} := by
      rw [rowSpace_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (by simp)
      · change A.row 1 ∈ _
        rw [hrow1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.subset_span (by simp)
    have hle : A.rank ≤ 2 := by
      rw [← colRank_eq_rank, ← rowRank_eq_colRank_elementary, rowRank_def]
      calc Module.finrank ℝ (rowSpace A)
          ≤ Module.finrank ℝ (Submodule.span ℝ {A.row 0, A.row 2}) :=
            Submodule.finrank_mono hspan_le
        _ ≤ Fintype.card (Fin 2) := by
            have hpair : ({A.row 0, A.row 2} : Set (Fin 3 → ℝ)) =
                Set.range ![A.row 0, A.row 2] := by
              ext v
              simp [or_comm]
            rw [hpair]
            exact (finrank_range_le_card _).trans (by simp)
        _ = 2 := Fintype.card_fin 2
    exact le_antisymm hle hge
  exact ⟨A, I, J, hrank, hR_li, hC_dep, hU_sing⟩

end Witnesses

end Papers.arxiv_2112_06638
