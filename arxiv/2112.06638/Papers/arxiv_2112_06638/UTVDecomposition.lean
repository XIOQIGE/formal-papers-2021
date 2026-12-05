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

public import Papers.arxiv_2112_06638.GramSchmidtQR

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# UTV Decomposition (ULV and URV) and the Gram-Schmidt Proof of Rank Equality

This module formalizes Section 3 and Subsection 3.1.5 of Jun Lu, *On the Column and Row Ranks of a
Matrix* (`arXiv:2112.06638v1`):
1. Full and reduced ULV decompositions (`exists_full_ulv_decomposition`,
   `exists_reduced_ulv_decomposition`), proved constructively by permuting $r$ linearly independent
   columns to the front, applying full QR to the $m \times r$ basis block, and applying full LQ
   to the resulting $r \times n$ full-row-rank factor.
2. Orthogonal invariance of column and row ranks (`colRank_orthogonal_mul`,
   `rowRank_orthogonal_mul`, `colRank_mul_orthogonal`, `rowRank_mul_orthogonal`) and the second
   proof that row rank equals column rank (`rowRank_eq_colRank_via_ulv`) via ULV decomposition.
3. Full and reduced URV decompositions (`exists_full_urv_decomposition`,
   `exists_reduced_urv_decomposition`).

## Main declarations

- `Papers.arxiv_2112_06638.exists_full_ulv_decomposition`,
  `Papers.arxiv_2112_06638.exists_reduced_ulv_decomposition`: full and reduced ULV
  decompositions $\mathbf{A} = \mathbf{U} \begin{bmatrix} \mathbf{L} & \mathbf{0} \\
  \mathbf{0} & \mathbf{0} \end{bmatrix} \mathbf{V}$ and
  $\mathbf{A} = \mathbf{U}_0 \mathbf{L} \mathbf{V}_0$.
- `Papers.arxiv_2112_06638.colRank_orthogonal_mul`,
  `Papers.arxiv_2112_06638.rowRank_orthogonal_mul`,
  `Papers.arxiv_2112_06638.colRank_mul_orthogonal`,
  `Papers.arxiv_2112_06638.rowRank_mul_orthogonal`,
  `Papers.arxiv_2112_06638.rowRank_eq_colRank_of_blockDiagZero`,
  `Papers.arxiv_2112_06638.rowRank_eq_colRank_via_ulv`: orthogonal rank invariance and the
  second proof of Theorem .
- `Papers.arxiv_2112_06638.exists_full_urv_decomposition`,
  `Papers.arxiv_2112_06638.exists_reduced_urv_decomposition`: full and reduced URV
  decompositions.

## Source correspondence

Corresponds to `matrixRank.tex` (`arXiv:2112.06638v1`):
- Section 3 (lines 410–475):
  `exists_full_ulv_decomposition` (Theorem ),
  `colRank_orthogonal_mul`, `rowRank_orthogonal_mul`, `colRank_mul_orthogonal`,
  `rowRank_mul_orthogonal`, `rowRank_eq_colRank_of_blockDiagZero`, and
  `rowRank_eq_colRank_via_ulv` (Proof 2 of Theorem ).
- Section 3.1.5 (lines 682–866):
  proof of `exists_full_ulv_decomposition`, `exists_reduced_ulv_decomposition`,
  `exists_full_urv_decomposition` (Theorem ), and
  `exists_reduced_urv_decomposition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_06638

open Matrix Submodule

section BlockConcatHelpers

private def joinCols {m n r : ℕ} (_hrn : r ≤ n) (M₁ : Matrix (Fin m) (Fin r) ℝ)
    (M₂ : Matrix (Fin m) (Fin (n - r)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hj : (j : ℕ) < r then M₁ i ⟨j.1, hj⟩ else M₂ i ⟨j.1 - r, by omega⟩

private lemma joinCols_apply_lt {m n r : ℕ} (hrn : r ≤ n) (M₁ : Matrix (Fin m) (Fin r) ℝ)
    (M₂ : Matrix (Fin m) (Fin (n - r)) ℝ) (i : Fin m) {j : Fin n} (hj : (j : ℕ) < r) :
    joinCols hrn M₁ M₂ i j = M₁ i ⟨j.1, hj⟩ := by
  simp [joinCols, hj]

private lemma joinCols_apply_castLE {m n r : ℕ} (hrn : r ≤ n) (M₁ : Matrix (Fin m) (Fin r) ℝ)
    (M₂ : Matrix (Fin m) (Fin (n - r)) ℝ) (i : Fin m) (k : Fin r) :
    joinCols hrn M₁ M₂ i (Fin.castLE hrn k) = M₁ i k := by
  simp [joinCols]

private lemma joinCols_apply_ge {m n r : ℕ} (hrn : r ≤ n) (M₁ : Matrix (Fin m) (Fin r) ℝ)
    (M₂ : Matrix (Fin m) (Fin (n - r)) ℝ) (i : Fin m) {j : Fin n} (hj : r ≤ (j : ℕ)) :
    joinCols hrn M₁ M₂ i j = M₂ i ⟨j.1 - r, by omega⟩ := by
  simp [joinCols, Nat.not_lt.mpr hj]

private lemma mul_joinCols {l m n r : ℕ} (hrn : r ≤ n) (Z : Matrix (Fin l) (Fin m) ℝ)
    (M₁ : Matrix (Fin m) (Fin r) ℝ) (M₂ : Matrix (Fin m) (Fin (n - r)) ℝ) :
    Z * joinCols hrn M₁ M₂ = joinCols hrn (Z * M₁) (Z * M₂) := by
  ext i j
  by_cases hj : (j : ℕ) < r
  · rw [joinCols_apply_lt hrn _ _ i hj, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [joinCols_apply_lt hrn M₁ M₂ k hj]
  · have hge : r ≤ (j : ℕ) := Nat.not_lt.mp hj
    rw [joinCols_apply_ge hrn _ _ i hge, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [joinCols_apply_ge hrn M₁ M₂ k hge]

private lemma blockPadRows_mul_joinCols {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (R₀ : Matrix (Fin r) (Fin r) ℝ) (M₁ : Matrix (Fin r) (Fin r) ℝ)
    (M₂ : Matrix (Fin r) (Fin (n - r)) ℝ) :
    blockPadRows hrm R₀ * joinCols hrn M₁ M₂ =
      blockPadRows hrm (joinCols hrn (R₀ * M₁) (R₀ * M₂)) := by
  rw [mul_joinCols]
  ext i j
  by_cases hi : (i : ℕ) < r
  · rw [blockPadRows_apply_lt hrm _ hi j]
    by_cases hj : (j : ℕ) < r
    · rw [joinCols_apply_lt hrn _ _ i hj, joinCols_apply_lt hrn _ _ ⟨i.1, hi⟩ hj,
        Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [blockPadRows_apply_lt hrm R₀ hi k]
    · have hge : r ≤ (j : ℕ) := Nat.not_lt.mp hj
      rw [joinCols_apply_ge hrn _ _ i hge, joinCols_apply_ge hrn _ _ ⟨i.1, hi⟩ hge,
        Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [blockPadRows_apply_lt hrm R₀ hi k]
  · have hge : r ≤ (i : ℕ) := Nat.not_lt.mp hi
    rw [blockPadRows_apply_of_ge hrm _ hge j]
    by_cases hj : (j : ℕ) < r
    · rw [joinCols_apply_lt hrn _ _ i hj, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [blockPadRows_apply_of_ge hrm R₀ hge k, zero_mul]
    · have hjge : r ≤ (j : ℕ) := Nat.not_lt.mp hj
      rw [joinCols_apply_ge hrn _ _ i hjge, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [blockPadRows_apply_of_ge hrm R₀ hge k, zero_mul]

private lemma blockPadRows_blockPadCols_eq_blockDiagZero {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (L : Matrix (Fin r) (Fin r) ℝ) :
    blockPadRows hrm (blockPadCols hrn L) = blockDiagZero hrm hrn L := by
  ext i j
  by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
  · simp [blockPadRows_apply_lt hrm _ hi j, blockPadCols_apply_lt hrn L ⟨i.1, hi⟩ hj,
      blockDiagZero_apply_lt hrm hrn L hi hj]
  · have hjge : r ≤ (j : ℕ) := Nat.not_lt.mp hj
    simp [blockPadRows_apply_lt hrm _ hi j, blockPadCols_apply_of_ge hrn L ⟨i.1, hi⟩ hjge,
      blockDiagZero_apply_of_ge_right hrm hrn L i hjge]
  · have hige : r ≤ (i : ℕ) := Nat.not_lt.mp hi
    simp [blockPadRows_apply_of_ge hrm _ hige j, blockDiagZero_apply_of_ge_left hrm hrn L hige j]
  · have hige : r ≤ (i : ℕ) := Nat.not_lt.mp hi
    have hjge : r ≤ (j : ℕ) := Nat.not_lt.mp hj
    simp [blockPadRows_apply_of_ge hrm _ hige j,
      blockDiagZero_apply_of_ge_left hrm hrn L hige j]

private lemma blockPadRows_mul {m n k r : ℕ} (hrm : r ≤ m)
    (L : Matrix (Fin r) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℝ) :
    blockPadRows hrm (L * V) = blockPadRows hrm L * V := by
  ext i j
  by_cases hi : (i : ℕ) < r
  · rw [blockPadRows_apply_lt hrm (L * V) hi j, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [blockPadRows_apply_lt hrm L hi l]
  · have hge : r ≤ (i : ℕ) := Nat.not_lt.mp hi
    rw [blockPadRows_apply_of_ge hrm (L * V) hge j, Matrix.mul_apply]
    symm
    exact Finset.sum_eq_zero fun l _ ↦ by rw [blockPadRows_apply_of_ge hrm L hge l, zero_mul]

private lemma permMatrix_mem_orthogonalGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp [Equiv.Perm.permMatrix]
  · intro k _ hk
    have hne : σ k ≠ i := fun h ↦ hk (by simpa [h] using (Equiv.symm_apply_apply σ k).symm)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, hne]
  · intro hnot
    exact absurd (Finset.mem_univ (σ⁻¹ i)) hnot

private lemma exists_colBasis_embedding {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ J : Fin (colRank A) ↪ Fin n,
      LinearIndependent ℝ (A.submatrix id J).col ∧
      Submodule.span ℝ (Set.range (A.submatrix id J).col) = colSpace A := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = colRank A := by
    rw [colRank_def, colSpace_def, ← hspan, linearIndependent_iff_card_eq_finrank_span.mp hli,
      Set.finrank]
  let e : Fin (colRank A) ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let J : Fin (colRank A) ↪ Fin n := e.toEmbedding.trans ⟨a, ha⟩
  have hcol_eq : (A.submatrix id J).col = (A.col ∘ a) ∘ e := by
    ext k i
    rfl
  refine ⟨J, ?_, ?_⟩
  · rw [hcol_eq]
    exact hli.comp e e.injective
  · rw [hcol_eq, Set.range_comp, e.range_eq_univ, Set.image_univ, hspan, colSpace_def]

end BlockConcatHelpers

section ULVAndURV

variable {m n : ℕ}

/-- **Full ULV Decomposition**: every $m \times n$ real
matrix $\mathbf{A}$ of column rank $r := \mathrm{colRank}(\mathbf{A})$ can be factored as
$$\mathbf{A} = \mathbf{U} \begin{bmatrix} \mathbf{L} & \mathbf{0} \\ \mathbf{0} & \mathbf{0}
\end{bmatrix} \mathbf{V},$$
where $\mathbf{U} \in O(m)$ and $\mathbf{V} \in O(n)$ are orthogonal matrices and
$\mathbf{L} \in \mathbb{R}^{r \times r}$ is an invertible lower-triangular matrix. -/
theorem exists_full_ulv_decomposition (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin (colRank A)) (Fin (colRank A)) ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      L.IsLowerTriangular ∧ IsUnit L ∧
      A = U * blockDiagZero (colRank_le_height A) (colRank_le_width A) L * V := by
  let r := colRank A
  have hrm : r ≤ m := colRank_le_height A
  have hrn : r ≤ n := colRank_le_width A
  obtain ⟨J, hZ_col, hZ_span⟩ := exists_colBasis_embedding A
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLE hrn) J (Fin.castLE_injective hrn) J.injective
  let P : Matrix (Fin n) (Fin n) ℝ := π⁻¹.permMatrix ℝ
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    permMatrix_mem_orthogonalGroup π⁻¹
  have hAP_apply : ∀ (i : Fin m) (j : Fin n), (A * P) i j = A i (π j) := by
    intro i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (π j)]
    · simp [P, Equiv.Perm.permMatrix]
    · intro k _ hk
      have hne : (Equiv.symm π) k ≠ j :=
        fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
      simp [P, PEquiv.toMatrix, hne]
    · intro hnot
      exact absurd (Finset.mem_univ (π j)) hnot
  let Z : Matrix (Fin m) (Fin r) ℝ := A.submatrix id J
  have hcol_mem : ∀ t : Fin (n - r),
      A.col (π ⟨r + t.1, by omega⟩) ∈ Submodule.span ℝ (Set.range Z.col) := by
    intro t
    rw [hZ_span, colSpace_def]
    exact Submodule.subset_span ⟨π ⟨r + t.1, by omega⟩, rfl⟩
  let E : Matrix (Fin r) (Fin (n - r)) ℝ := Matrix.of fun k t ↦
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hcol_mem t) |>.choose k
  have hZE : ∀ (i : Fin m) (t : Fin (n - r)), (Z * E) i t = (A * P) i ⟨r + t.1, by omega⟩ := by
    intro i t
    have hspec := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hcol_mem t) |>.choose_spec
    have hi := congrFun hspec i
    rw [hAP_apply]
    simpa [E, Matrix.mul_apply, mul_comm] using hi
  have hAP_fac : A * P = Z * joinCols hrn 1 E := by
    rw [mul_joinCols, Matrix.mul_one]
    ext i j
    by_cases hj : (j : ℕ) < r
    · rw [joinCols_apply_lt hrn Z (Z * E) i hj, hAP_apply]
      have hj_eq : j = Fin.castLE hrn ⟨j.1, hj⟩ := Fin.ext rfl
      conv_lhs => rw [hj_eq]
      rw [hπ]
      rfl
    · have hge : r ≤ (j : ℕ) := Nat.not_lt.mp hj
      rw [joinCols_apply_ge hrn Z (Z * E) i hge]
      have hj_eq : j = (⟨r + (j.1 - r), by omega⟩ : Fin n) :=
        Fin.ext (Nat.add_sub_of_le hge).symm
      exact ((hZE i ⟨j.1 - r, by omega⟩).trans (congrArg ((A * P) i) hj_eq.symm)).symm
  obtain ⟨U, _, R₀, hU_orth, _, hR₀_tri, hR_block, hZ_qr, hZ_full⟩ := exists_full_qr hrm Z
  obtain ⟨_, hR₀_unit, _⟩ := hZ_full hZ_col
  let M : Matrix (Fin r) (Fin n) ℝ := joinCols hrn R₀ (R₀ * E)
  have hM_row : LinearIndependent ℝ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hR₀_row : LinearIndependent ℝ R₀.row :=
      Matrix.linearIndependent_row_iff_isUnit.mpr hR₀_unit
    apply Fintype.linearIndependent_iff.mp hR₀_row g
    ext k
    have hk := congrFun hg (Fin.castLE hrn k)
    simpa [M, joinCols_apply_castLE] using hk
  obtain ⟨L_pad, L, V₀, _, hL_tri, hL_block, hV₀_orth, hM_lq, hM_full⟩ := exists_full_lq hrn M
  obtain ⟨_, hL_unit, _⟩ := hM_full hM_row
  have hP_mul_PT : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hP_orth
  have hPT_orth : Pᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hP_orth
  let V : Matrix (Fin n) (Fin n) ℝ := V₀ * Pᵀ
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ hV₀_orth hPT_orth
  refine ⟨U, L, V, hU_orth, hV_orth, hL_tri, hL_unit, ?_⟩
  calc A = A * (P * Pᵀ) := by rw [hP_mul_PT, Matrix.mul_one]
    _ = (A * P) * Pᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (Z * joinCols hrn 1 E) * Pᵀ := by rw [hAP_fac]
    _ = ((U * blockPadRows hrm R₀) * joinCols hrn 1 E) * Pᵀ := by rw [hZ_qr, hR_block]
    _ = (U * (blockPadRows hrm R₀ * joinCols hrn 1 E)) * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = (U * blockPadRows hrm M) * Pᵀ := by
        rw [blockPadRows_mul_joinCols hrm hrn R₀ 1 E, Matrix.mul_one]
    _ = (U * blockPadRows hrm (blockPadCols hrn L * V₀)) * Pᵀ := by rw [hM_lq, hL_block]
    _ = (U * (blockPadRows hrm (blockPadCols hrn L) * V₀)) * Pᵀ := by rw [blockPadRows_mul]
    _ = (U * (blockDiagZero hrm hrn L * V₀)) * Pᵀ := by
        rw [blockPadRows_blockPadCols_eq_blockDiagZero]
    _ = U * blockDiagZero hrm hrn L * V := by
        simp only [V, Matrix.mul_assoc]

/-- **Reduced ULV Decomposition** (Section 3.1.5, line 748): every $m \times n$ real matrix
$\mathbf{A}$ of column rank $r := \mathrm{colRank}(\mathbf{A})$ can be factored as
$\mathbf{A} = \mathbf{U}_0 \mathbf{L} \mathbf{V}_0$, where
$\mathbf{U}_0 \in \mathbb{R}^{m \times r}$ has orthonormal columns,
$\mathbf{V}_0 \in \mathbb{R}^{r \times n}$ has orthonormal rows, and
$\mathbf{L} \in \mathbb{R}^{r \times r}$ is lower triangular and nonsingular. -/
theorem exists_reduced_ulv_decomposition (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U₀ : Matrix (Fin m) (Fin (colRank A)) ℝ)
      (L : Matrix (Fin (colRank A)) (Fin (colRank A)) ℝ)
      (V₀ : Matrix (Fin (colRank A)) (Fin n) ℝ),
      U₀.IsUnitaryCols ∧ U₀ᵀ * U₀ = 1 ∧
      V₀ᵀ.IsUnitaryCols ∧ V₀ * V₀ᵀ = 1 ∧
      L.IsLowerTriangular ∧ IsUnit L ∧ A = U₀ * L * V₀ := by
  let r := colRank A
  have hrm : r ≤ m := colRank_le_height A
  have hrn : r ≤ n := colRank_le_width A
  obtain ⟨U, L, V, hU_orth, hV_orth, hL_tri, hL_unit, hA⟩ := exists_full_ulv_decomposition A
  let U₀ : Matrix (Fin m) (Fin r) ℝ := U.submatrix id (Fin.castLE hrm)
  let V₀ : Matrix (Fin r) (Fin n) ℝ := V.submatrix (Fin.castLE hrn) id
  have hU₀_unitary : U₀.IsUnitaryCols :=
    Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup
      ((Matrix.mem_unitaryGroup_iff.mpr
        (by simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU_orth))) hrm
  have hU₀_ortho : U₀ᵀ * U₀ = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hU₀_unitary
  have hVT_orth : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV_orth
  have hV₀T_unitary : V₀ᵀ.IsUnitaryCols := by
    change (Vᵀ.submatrix id (Fin.castLE hrn)).IsUnitaryCols
    exact Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup
      ((Matrix.mem_unitaryGroup_iff.mpr
        (by simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVT_orth))) hrn
  have hV₀_ortho : V₀ * V₀ᵀ = 1 := by
    have h := hV₀T_unitary
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_transpose] at h
    exact h
  refine ⟨U₀, L, V₀, hU₀_unitary, hU₀_ortho, hV₀T_unitary, hV₀_ortho, hL_tri, hL_unit, ?_⟩
  calc A = U * blockDiagZero hrm hrn L * V := hA
    _ = U₀ * L * V₀ := mul_blockDiagZero_mul_eq_submatrix hrm hrn U L V

end ULVAndURV

section SecondProofRankEquality

variable {m n : ℕ}

/-- Left multiplication by an orthogonal matrix preserves column rank (Section 3, Proof 2). -/
theorem colRank_orthogonal_mul {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    colRank (U * A) = colRank A := by
  have hUT : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hcol_le : ∀ (Q : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n) ℝ),
      colRank (Q * X) ≤ colRank X := by
    intro Q X
    have hmap : colSpace (Q * X) = (colSpace X).map Q.mulVecLin := by
      rw [colSpace_eq_range_mulVecLin, colSpace_eq_range_mulVecLin, ← LinearMap.range_comp]
      congr 1
      ext x i
      simp
    rw [colRank_def, colRank_def, hmap]
    exact Submodule.finrank_map_le Q.mulVecLin (colSpace X)
  refine le_antisymm (hcol_le U A) ?_
  have hA : A = Uᵀ * (U * A) := by
    rw [← Matrix.mul_assoc, hUT, Matrix.one_mul]
  conv_lhs => rw [hA]
  exact hcol_le Uᵀ (U * A)

/-- Left multiplication by an orthogonal matrix preserves row rank. -/
theorem rowRank_orthogonal_mul {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank (U * A) = rowRank A := by
  have hUT : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hrow_eq : rowSpace (U * A) = rowSpace A := by
    refine le_antisymm ?_ ?_
    · rw [rowSpace_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [rowSpace_eq_range_mulVecLin_transpose, SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨U.row i, ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
    · rw [rowSpace_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [rowSpace_eq_range_mulVecLin_transpose, SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨Uᵀ.row i, ?_⟩
      ext j
      simp only [Matrix.row_apply]
      have hA : A i j = (Uᵀ * (U * A)) i j := by
        rw [← Matrix.mul_assoc, hUT, Matrix.one_mul]
      rw [hA]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
        Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
      rfl
  rw [rowRank_def, rowRank_def, hrow_eq]

/-- Right multiplication by an orthogonal matrix preserves column rank. -/
theorem colRank_mul_orthogonal {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    colRank (A * V) = colRank A := by
  have hVT : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  rw [← transpose_transpose (A * V), ← rowRank_eq_colRank_transpose, transpose_mul,
    rowRank_orthogonal_mul hVT, rowRank_eq_colRank_transpose, transpose_transpose]

/-- Right multiplication by an orthogonal matrix preserves row rank. -/
theorem rowRank_mul_orthogonal {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank (A * V) = rowRank A := by
  have hVT : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  rw [rowRank_eq_colRank_transpose, transpose_mul, colRank_orthogonal_mul hVT,
    ← rowRank_eq_colRank_transpose]

/-- For a block-padded matrix $\mathbf{D} = \begin{bmatrix} \mathbf{L} & \mathbf{0} \\
\mathbf{0} & \mathbf{0} \end{bmatrix}$ with $\mathbf{L} \in \mathbb{R}^{r \times r}$ invertible,
both the row rank and column rank of $\mathbf{D}$ equal $r$. -/
theorem rowRank_eq_colRank_of_blockDiagZero {r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    {L : Matrix (Fin r) (Fin r) ℝ} (hL : IsUnit L) :
    rowRank (blockDiagZero hrm hrn L) = r ∧ colRank (blockDiagZero hrm hrn L) = r := by
  have hLT : IsUnit Lᵀ := (Matrix.isUnit_iff_isUnit_det Lᵀ).mpr
    (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det L).mp hL)
  have hcol : colRank (blockDiagZero hrm hrn L) = r := by
    rw [colRank_eq_rank, rank_blockDiagZero hrm hrn L, Matrix.rank_of_isUnit L hL, Fintype.card_fin]
  have hrow : rowRank (blockDiagZero hrm hrn L) = r := by
    rw [rowRank_eq_colRank_transpose, blockDiagZero_transpose, colRank_eq_rank,
      rank_blockDiagZero hrn hrm Lᵀ, Matrix.rank_of_isUnit Lᵀ hLT, Fintype.card_fin]
  exact ⟨hrow, hcol⟩

/-- **Row Rank Equals Column Rank (ULV / Gram-Schmidt Proof)**
(Second Way): using the ULV decomposition
$\mathbf{A} = \mathbf{U}_0 \mathbf{D} \mathbf{V}_0$ and orthogonal invariance of row and column
ranks, $\mathrm{rowRank}(\mathbf{A}) = \mathrm{colRank}(\mathbf{A})$. -/
theorem rowRank_eq_colRank_via_ulv (A : Matrix (Fin m) (Fin n) ℝ) :
    rowRank A = colRank A := by
  obtain ⟨U, L, V, hU, hV, _, hL, hA⟩ := exists_full_ulv_decomposition A
  let D := blockDiagZero (colRank_le_height A) (colRank_le_width A) L
  obtain ⟨hD_row, hD_col⟩ :=
    rowRank_eq_colRank_of_blockDiagZero (colRank_le_height A) (colRank_le_width A) hL
  rw [hA, rowRank_mul_orthogonal hV, rowRank_orthogonal_mul hU, hD_row,
    colRank_mul_orthogonal hV, colRank_orthogonal_mul hU, hD_col]

/-- **Full URV Decomposition**: every $m \times n$ real
matrix $\mathbf{A}$ of rank $r := \mathrm{rank}(\mathbf{A})$ can be factored as
$$\mathbf{A} = \mathbf{U} \begin{bmatrix} \mathbf{R} & \mathbf{0} \\ \mathbf{0} & \mathbf{0}
\end{bmatrix} \mathbf{V},$$
where $\mathbf{U} \in O(m)$ and $\mathbf{V} \in O(n)$ are orthogonal matrices and
$\mathbf{R} \in \mathbb{R}^{r \times r}$ is an invertible upper-triangular matrix. -/
theorem exists_full_urv_decomposition (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin A.rank) (Fin A.rank) ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      R.IsUpperTriangular ∧ IsUnit R ∧
      A = U * blockDiagZero A.rank_le_height A.rank_le_width R * V := by
  obtain ⟨U', L, V', hU'_orth, hV'_orth, hL_tri, hL_unit, hAT⟩ := exists_full_ulv_decomposition Aᵀ
  have hrk : colRank Aᵀ = A.rank := by
    rw [← rowRank_eq_colRank_transpose, rowRank_eq_colRank_via_ulv, colRank_eq_rank]
  let R : Matrix (Fin A.rank) (Fin A.rank) ℝ :=
    Lᵀ.submatrix (finCongr hrk.symm) (finCongr hrk.symm)
  let U : Matrix (Fin m) (Fin m) ℝ := V'ᵀ
  let V : Matrix (Fin n) (Fin n) ℝ := U'ᵀ
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hV'_orth
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU'_orth
  have hR_tri : R.IsUpperTriangular := by
    intro i j hij
    exact hL_tri.transpose (by simpa using hij)
  have hLT_unit : IsUnit Lᵀ := (Matrix.isUnit_iff_isUnit_det Lᵀ).mpr
    (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det L).mp hL_unit)
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [R, Matrix.det_reindex_self] using (Matrix.isUnit_iff_isUnit_det Lᵀ).mp hLT_unit
  have hblock :
      (blockDiagZero (colRank_le_height Aᵀ) (colRank_le_width Aᵀ) L)ᵀ =
        blockDiagZero A.rank_le_height A.rank_le_width R := by
    rw [blockDiagZero_transpose]
    ext i j
    by_cases hi : (i : ℕ) < A.rank <;> by_cases hj : (j : ℕ) < A.rank
    · have hi' : (i : ℕ) < colRank Aᵀ := hrk ▸ hi
      have hj' : (j : ℕ) < colRank Aᵀ := hrk ▸ hj
      rw [blockDiagZero_apply_lt _ _ _ hi' hj',
        blockDiagZero_apply_lt A.rank_le_height A.rank_le_width R hi hj]
      simp [R]
    · have hjge : A.rank ≤ (j : ℕ) := Nat.not_lt.mp hj
      have hjge' : colRank Aᵀ ≤ (j : ℕ) := hrk ▸ hjge
      rw [blockDiagZero_apply_of_ge_right _ _ _ i hjge',
        blockDiagZero_apply_of_ge_right A.rank_le_height A.rank_le_width R i hjge]
    · have hige : A.rank ≤ (i : ℕ) := Nat.not_lt.mp hi
      have hige' : colRank Aᵀ ≤ (i : ℕ) := hrk ▸ hige
      rw [blockDiagZero_apply_of_ge_left _ _ _ hige' j,
        blockDiagZero_apply_of_ge_left A.rank_le_height A.rank_le_width R hige j]
    · have hige : A.rank ≤ (i : ℕ) := Nat.not_lt.mp hi
      have hige' : colRank Aᵀ ≤ (i : ℕ) := hrk ▸ hige
      rw [blockDiagZero_apply_of_ge_left _ _ _ hige' j,
        blockDiagZero_apply_of_ge_left A.rank_le_height A.rank_le_width R hige j]
  refine ⟨U, R, V, hU_orth, hV_orth, hR_tri, hR_unit, ?_⟩
  have hAT' : A = (U' * blockDiagZero (colRank_le_height Aᵀ) (colRank_le_width Aᵀ) L * V')ᵀ := by
    calc A = Aᵀᵀ := (transpose_transpose A).symm
      _ = (U' * blockDiagZero (colRank_le_height Aᵀ) (colRank_le_width Aᵀ) L * V')ᵀ :=
          congrArg Matrix.transpose hAT
  calc A = (U' * blockDiagZero (colRank_le_height Aᵀ) (colRank_le_width Aᵀ) L * V')ᵀ := hAT'
    _ = V'ᵀ * (blockDiagZero (colRank_le_height Aᵀ) (colRank_le_width Aᵀ) L)ᵀ * U'ᵀ := by
        rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
    _ = U * blockDiagZero A.rank_le_height A.rank_le_width R * V := by rw [hblock]

/-- **Reduced URV Decomposition** (Section 3.1.5, line 865): every $m \times n$ real matrix
$\mathbf{A}$ of rank $r := \mathrm{rank}(\mathbf{A})$ can be factored as
$\mathbf{A} = \mathbf{U}_0 \mathbf{R} \mathbf{V}_0$, where
$\mathbf{U}_0 \in \mathbb{R}^{m \times r}$ has orthonormal columns,
$\mathbf{V}_0 \in \mathbb{R}^{r \times n}$ has orthonormal rows, and
$\mathbf{R} \in \mathbb{R}^{r \times r}$ is upper triangular and nonsingular. -/
theorem exists_reduced_urv_decomposition (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U₀ : Matrix (Fin m) (Fin A.rank) ℝ) (R : Matrix (Fin A.rank) (Fin A.rank) ℝ)
      (V₀ : Matrix (Fin A.rank) (Fin n) ℝ),
      U₀.IsUnitaryCols ∧ U₀ᵀ * U₀ = 1 ∧
      V₀ᵀ.IsUnitaryCols ∧ V₀ * V₀ᵀ = 1 ∧
      R.IsUpperTriangular ∧ IsUnit R ∧ A = U₀ * R * V₀ := by
  obtain ⟨U, R, V, hU_orth, hV_orth, hR_tri, hR_unit, hA⟩ := exists_full_urv_decomposition A
  let U₀ : Matrix (Fin m) (Fin A.rank) ℝ := U.submatrix id (Fin.castLE A.rank_le_height)
  let V₀ : Matrix (Fin A.rank) (Fin n) ℝ := V.submatrix (Fin.castLE A.rank_le_width) id
  have hU₀_unitary : U₀.IsUnitaryCols :=
    Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup
      ((Matrix.mem_unitaryGroup_iff.mpr
        (by simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU_orth))) A.rank_le_height
  have hU₀_ortho : U₀ᵀ * U₀ = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hU₀_unitary
  have hVT_orth : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV_orth
  have hV₀T_unitary : V₀ᵀ.IsUnitaryCols := by
    change (Vᵀ.submatrix id (Fin.castLE A.rank_le_width)).IsUnitaryCols
    exact Matrix.isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup
      ((Matrix.mem_unitaryGroup_iff.mpr
        (by simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVT_orth))) A.rank_le_width
  have hV₀_ortho : V₀ * V₀ᵀ = 1 := by
    have h := hV₀T_unitary
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_transpose] at h
    exact h
  refine ⟨U₀, R, V₀, hU₀_unitary, hU₀_ortho, hV₀T_unitary, hV₀_ortho, hR_tri, hR_unit, ?_⟩
  calc A = U * blockDiagZero A.rank_le_height A.rank_le_width R * V := hA
    _ = U₀ * R * V₀ := mul_blockDiagZero_mul_eq_submatrix A.rank_le_height A.rank_le_width U R V

end SecondProofRankEquality

end Papers.arxiv_2112_06638
