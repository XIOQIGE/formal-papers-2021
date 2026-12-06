module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed

/-!
# Non-negative Matrix Factorization: Diagonal Rescaling and Metric Equivalence

Formalization of Section 2 (``, `\eqref{eq:metric}`,
`\eqref{eq:scaledmetric}`) of Sean Deyo and Veit Elser, *Avoiding Traps in Nonconvex Problems*
(`arXiv:2106.05206v2`), covering non-negative matrix factorization (NMF), positive diagonal
rescaling ambiguity and its removal via row normalization, Frobenius and row Euclidean norms,
standard and `\eta`-weighted product metrics, exact variable-rescaling isometry, implementation
equivalence of metric projections, compliance scaling for small and large `\eta`, and a rank-2
`2 × 2` positive factorization witness.

## Main declarations

- **NMF, norms & transpose duality**: `Papers.arxiv_2106_05206.IsNonnegMatrix`,
  `Papers.arxiv_2106_05206.IsNMF`, `Papers.arxiv_2106_05206.isNMF_rescale_diagonal_iff`,
  `Papers.arxiv_2106_05206.isNMF_transpose_iff`, `Papers.arxiv_2106_05206.rowNorm`,
  `Papers.arxiv_2106_05206.colNorm`, `Papers.arxiv_2106_05206.frobNorm`,
  `Papers.arxiv_2106_05206.eq_one_of_rowNorm_diagonal_inv_mul_eq`,
  `Papers.arxiv_2106_05206.exists_isNMF_rowNorm_eq`,
  `Papers.arxiv_2106_05206.eq_one_of_colNorm_mul_diagonal_eq`,
  `Papers.arxiv_2106_05206.exists_isNMF_colNorm_eq`.
- **Metrics, rescaling & compactness**: `Papers.arxiv_2106_05206.nmfDist`,
  `Papers.arxiv_2106_05206.nmfScaledDist`, `Papers.arxiv_2106_05206.nmfRescaleEquiv`,
  `Papers.arxiv_2106_05206.nmfFeatureConstraint`,
  `Papers.arxiv_2106_05206.nmfMixtureConstraint`,
  `Papers.arxiv_2106_05206.nmfBilinearConstraint`,
  `Papers.arxiv_2106_05206.isMetricProj_nmfFeatureConstraint_iff`,
  `Papers.arxiv_2106_05206.isMetricProj_nmfBilinearConstraint_iff`,
  `Papers.arxiv_2106_05206.isCompact_nmfFeatureConstraint_inter_nmfBilinearConstraint`,
  `Papers.arxiv_2106_05206.isCompact_nmfMixtureConstraint_inter_nmfBilinearConstraint`,
  `Papers.arxiv_2106_05206.not_isBounded_nmfBilinearConstraint_of_exists`,
  `Papers.arxiv_2106_05206.not_isCompact_nmfBilinearConstraint_of_exists`,
  `Papers.arxiv_2106_05206.not_isCompact_isNMF_of_exists`.
- **Compliance & witness**: `Papers.arxiv_2106_05206.tendsto_nmfScaledDist_fst_nhdsWithin_zero`,
  `Papers.arxiv_2106_05206.not_isMinOn_nmfBilinearConstraint_of_small_eta`,
  `Papers.arxiv_2106_05206.not_isMinOn_nmfBilinearConstraint_of_large_eta`,
  `Papers.arxiv_2106_05206.witnessZ`, `Papers.arxiv_2106_05206.nmf_rankTwo_witness`,
  `Papers.arxiv_2106_05206.isCompact_nmfFeatureConstraint_inter_nmfBilinearConstraint_witnessZ`,
  `Papers.arxiv_2106_05206.not_isCompact_nmfBilinearConstraint_witnessZ`,
  `Papers.arxiv_2106_05206.nmf_compliance_witness`.

## Source correspondence

From `main.tex`, Section 2 (``,
lines 86–98):
- Rescaling ambiguity, compactness & transpose duality: `IsNMF`, `isNMF_rescale_diagonal_iff`,
  `isNMF_transpose_iff`, `exists_isNMF_rowNorm_eq`, `exists_isNMF_colNorm_eq`,
  `isCompact_nmfFeatureConstraint_inter_nmfBilinearConstraint`,
  `isCompact_nmfMixtureConstraint_inter_nmfBilinearConstraint`,
  `not_isCompact_nmfBilinearConstraint_of_exists`.
- Product metrics (`\eqref{eq:metric}`, `\eqref{eq:scaledmetric}`), projection equivalence &
  compliance: `nmfDist`, `nmfScaledDist`, `nmfRescaleEquiv`,
  `isMetricProj_nmfFeatureConstraint_iff`, `isMetricProj_nmfBilinearConstraint_iff`,
  `not_isMinOn_nmfBilinearConstraint_of_small_eta`,
  `not_isMinOn_nmfBilinearConstraint_of_large_eta`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_05206

open scoped Topology Matrix

/-! ### Section 1: Entrywise non-negativity, NMF, and positive diagonal rescaling -/

section Nonnegativity

variable {m r n : Type*}

/-- Entrywise non-negativity of a real matrix `A : Matrix m n ℝ`. -/
@[expose]
def IsNonnegMatrix (A : Matrix m n ℝ) : Prop := ∀ i j, 0 ≤ A i j

/-- Definitional unfolding of `IsNonnegMatrix`. -/
theorem isNonnegMatrix_def (A : Matrix m n ℝ) :
    IsNonnegMatrix A = ∀ i j, 0 ≤ A i j := rfl

@[simp, grind =]
theorem isNonnegMatrix_iff {A : Matrix m n ℝ} :
    IsNonnegMatrix A ↔ ∀ i j, 0 ≤ A i j := Iff.rfl

/-- The zero matrix is entrywise non-negative. -/
theorem isNonnegMatrix_zero : IsNonnegMatrix (0 : Matrix m n ℝ) := fun _ _ ↦ le_rfl

/-- Sum of two entrywise non-negative matrices is entrywise non-negative. -/
theorem IsNonnegMatrix.add {A B : Matrix m n ℝ} (hA : IsNonnegMatrix A)
    (hB : IsNonnegMatrix B) : IsNonnegMatrix (A + B) :=
  fun i j ↦ add_nonneg (hA i j) (hB i j)

/-- Non-negative scalar multiple of an entrywise non-negative matrix is non-negative. -/
theorem IsNonnegMatrix.smul {c : ℝ} (hc : 0 ≤ c) {A : Matrix m n ℝ}
    (hA : IsNonnegMatrix A) : IsNonnegMatrix (c • A) :=
  fun i j ↦ mul_nonneg hc (hA i j)

/-- Scaling by a strictly positive real preserves and reflects entrywise non-negativity. -/
theorem isNonnegMatrix_smul_iff {c : ℝ} (hc : 0 < c) {A : Matrix m n ℝ} :
    IsNonnegMatrix (c • A) ↔ IsNonnegMatrix A :=
  ⟨fun h i j ↦ nonneg_of_mul_nonneg_right (h i j) hc, fun h ↦ h.smul hc.le⟩

/-- A diagonal matrix is entrywise non-negative iff every diagonal entry is non-negative. -/
theorem isNonnegMatrix_diagonal_iff [DecidableEq r] {d : r → ℝ} :
    IsNonnegMatrix (Matrix.diagonal d) ↔ ∀ k, 0 ≤ d k := by
  refine ⟨fun h k ↦ ?_, fun h i j ↦ ?_⟩
  · simpa using h k k
  · by_cases hij : i = j
    · subst hij; simpa using h i
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Product of two entrywise non-negative matrices is entrywise non-negative. -/
theorem IsNonnegMatrix.mul [Fintype r] {A : Matrix m r ℝ} {B : Matrix r n ℝ}
    (hA : IsNonnegMatrix A) (hB : IsNonnegMatrix B) : IsNonnegMatrix (A * B) :=
  fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

/-- Non-negative matrix factorization: `Z = X * Y` with `X` and `Y` entrywise non-negative. -/
@[expose]
def IsNMF [Fintype r] (Z : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix r n ℝ) : Prop :=
  IsNonnegMatrix X ∧ IsNonnegMatrix Y ∧ X * Y = Z

/-- Definitional unfolding of `IsNMF`. -/
theorem isNMF_def [Fintype r] (Z : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix r n ℝ) :
    IsNMF Z X Y = (IsNonnegMatrix X ∧ IsNonnegMatrix Y ∧ X * Y = Z) := rfl

@[simp, grind =]
theorem isNMF_iff [Fintype r] {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ} :
    IsNMF Z X Y ↔ IsNonnegMatrix X ∧ IsNonnegMatrix Y ∧ X * Y = Z := Iff.rfl

/-- Any matrix admitting an NMF is entrywise non-negative. -/
theorem IsNMF.isNonnegMatrix [Fintype r] {Z : Matrix m n ℝ} {X : Matrix m r ℝ}
    {Y : Matrix r n ℝ} (h : IsNMF Z X Y) : IsNonnegMatrix Z :=
  h.2.2 ▸ h.1.mul h.2.1

/-- Positive scalar rescaling of the second factor scales the factorized matrix equivalently. -/
theorem isNMF_smul_iff [Fintype r] {c : ℝ} (hc : 0 < c) {Z : Matrix m n ℝ}
    {X : Matrix m r ℝ} {Y : Matrix r n ℝ} :
    IsNMF (c • Z) X (c • Y) ↔ IsNMF Z X Y := by
  simp only [isNMF_iff, isNonnegMatrix_smul_iff hc, Matrix.mul_smul, smul_right_inj hc.ne']

/-- Diagonal rescaling `(X * D) * (D⁻¹ * Y) = X * Y` for any invertible diagonal entries `d`. -/
theorem mul_diagonal_mul_diagonal_inv [Fintype r] [DecidableEq r]
    {X : Matrix m r ℝ} {Y : Matrix r n ℝ} {d : r → ℝ} (hd : ∀ k, d k ≠ 0) :
    (X * Matrix.diagonal d) * (Matrix.diagonal d⁻¹ * Y) = X * Y := by
  have hdiag : Matrix.diagonal d * Matrix.diagonal d⁻¹ = (1 : Matrix r r ℝ) := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun k ↦ d k * d⁻¹ k) = fun _ ↦ 1 from funext fun k ↦ mul_inv_cancel₀ (hd k),
      Matrix.diagonal_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d), hdiag, Matrix.one_mul]

/-- Right-multiplication by a strictly positive diagonal matrix preserves non-negativity. -/
theorem isNonnegMatrix_mul_diagonal_iff [Fintype r] [DecidableEq r]
    {X : Matrix m r ℝ} {d : r → ℝ} (hd : ∀ k, 0 < d k) :
    IsNonnegMatrix (X * Matrix.diagonal d) ↔ IsNonnegMatrix X :=
  ⟨fun h i k ↦ nonneg_of_mul_nonneg_left (by simpa [Matrix.mul_diagonal] using h i k) (hd k),
    fun h i k ↦ by rw [Matrix.mul_diagonal]; exact mul_nonneg (h i k) (hd k).le⟩

/-- Left-multiplication by a strictly positive diagonal matrix preserves non-negativity. -/
theorem isNonnegMatrix_diagonal_mul_iff [Fintype r] [DecidableEq r]
    {Y : Matrix r n ℝ} {d : r → ℝ} (hd : ∀ k, 0 < d k) :
    IsNonnegMatrix (Matrix.diagonal d * Y) ↔ IsNonnegMatrix Y :=
  ⟨fun h k j ↦ nonneg_of_mul_nonneg_right (by simpa [Matrix.diagonal_mul] using h k j) (hd k),
    fun h k j ↦ by rw [Matrix.diagonal_mul]; exact mul_nonneg (hd k).le (h k j)⟩

/-- Left-multiplication by the inverse of a strictly positive diagonal matrix preserves
non-negativity. -/
theorem isNonnegMatrix_diagonal_inv_mul_iff [Fintype r] [DecidableEq r]
    {Y : Matrix r n ℝ} {d : r → ℝ} (hd : ∀ k, 0 < d k) :
    IsNonnegMatrix (Matrix.diagonal d⁻¹ * Y) ↔ IsNonnegMatrix Y :=
  isNonnegMatrix_diagonal_mul_iff (fun k ↦ inv_pos.mpr (hd k))

/-- Positive diagonal rescaling invariance of non-negative matrix factorization:
`(X * D, D⁻¹ * Y)` is an NMF of `Z` if and only if `(X, Y)` is an NMF of `Z`. -/
theorem isNMF_rescale_diagonal_iff [Fintype r] [DecidableEq r]
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    {d : r → ℝ} (hd : ∀ k, 0 < d k) :
    IsNMF Z (X * Matrix.diagonal d) (Matrix.diagonal d⁻¹ * Y) ↔ IsNMF Z X Y := by
  simp only [isNMF_iff, isNonnegMatrix_mul_diagonal_iff hd,
    isNonnegMatrix_diagonal_inv_mul_iff hd, mul_diagonal_mul_diagonal_inv (fun k ↦ (hd k).ne')]

/-- Transposition preserves and reflects entrywise non-negativity. -/
theorem isNonnegMatrix_transpose_iff {A : Matrix m n ℝ} :
    IsNonnegMatrix Aᵀ ↔ IsNonnegMatrix A :=
  ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

/-- Transposition of an entrywise non-negative matrix is entrywise non-negative. -/
theorem IsNonnegMatrix.transpose {A : Matrix m n ℝ} (h : IsNonnegMatrix A) :
    IsNonnegMatrix Aᵀ :=
  isNonnegMatrix_transpose_iff.mpr h

/-- Transpose duality for NMF: `(Yᵀ, Xᵀ)` is an NMF of `Zᵀ` iff `(X, Y)` is an NMF of `Z`. -/
theorem isNMF_transpose_iff [Fintype r] {Z : Matrix m n ℝ} {X : Matrix m r ℝ}
    {Y : Matrix r n ℝ} :
    IsNMF Zᵀ Yᵀ Xᵀ ↔ IsNMF Z X Y := by
  rw [isNMF_iff, isNMF_iff, isNonnegMatrix_transpose_iff, isNonnegMatrix_transpose_iff,
    ← Matrix.transpose_mul, Matrix.transpose_inj]
  tauto

/-- If `(X, Y)` is an NMF of `Z`, then `(Yᵀ, Xᵀ)` is an NMF of `Zᵀ`. -/
theorem IsNMF.transpose [Fintype r] {Z : Matrix m n ℝ} {X : Matrix m r ℝ}
    {Y : Matrix r n ℝ} (h : IsNMF Z X Y) :
    IsNMF Zᵀ Yᵀ Xᵀ :=
  isNMF_transpose_iff.mpr h

end Nonnegativity

/-! ### Section 2: Row Euclidean norms and matrix Frobenius norm -/

section Norms

variable {m r n : Type*}

/-- Squared Euclidean norm `∑ j, (A i j)^2` of row `i` of a matrix `A : Matrix m n ℝ`. -/
@[expose]
def rowNormSq [Fintype n] (A : Matrix m n ℝ) (i : m) : ℝ := ∑ j, (A i j) ^ 2

/-- Definitional unfolding of `rowNormSq`. -/
theorem rowNormSq_def [Fintype n] (A : Matrix m n ℝ) (i : m) :
    rowNormSq A i = ∑ j, (A i j) ^ 2 := rfl

@[simp]
theorem rowNormSq_nonneg [Fintype n] (A : Matrix m n ℝ) (i : m) : 0 ≤ rowNormSq A i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem rowNormSq_zero [Fintype n] (i : m) : rowNormSq (0 : Matrix m n ℝ) i = 0 := by
  simp [rowNormSq_def]

@[simp, grind =]
theorem rowNormSq_smul [Fintype n] (c : ℝ) (A : Matrix m n ℝ) (i : m) :
    rowNormSq (c • A) i = c ^ 2 * rowNormSq A i := by
  simp [rowNormSq_def, mul_pow, Finset.mul_sum]

@[simp]
theorem rowNormSq_eq_zero_iff [Fintype n] {A : Matrix m n ℝ} {i : m} :
    rowNormSq A i = 0 ↔ A i = 0 := by
  rw [rowNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (A i j))]
  simp [funext_iff]

/-- Left-multiplication by `Matrix.diagonal d` scales the squared norm of row `k` by `(d k)^2`. -/
theorem rowNormSq_diagonal_mul [Fintype r] [Fintype n] [DecidableEq r]
    (d : r → ℝ) (Y : Matrix r n ℝ) (k : r) :
    rowNormSq (Matrix.diagonal d * Y) k = (d k) ^ 2 * rowNormSq Y k := by
  simp [rowNormSq_def, Matrix.diagonal_mul, mul_pow, Finset.mul_sum]

/-- Euclidean norm `√(∑ j, (A i j)^2)` of row `i` of a matrix `A : Matrix m n ℝ`. -/
@[expose]
def rowNorm [Fintype n] (A : Matrix m n ℝ) (i : m) : ℝ := √(rowNormSq A i)

/-- Definitional unfolding of `rowNorm`. -/
theorem rowNorm_def [Fintype n] (A : Matrix m n ℝ) (i : m) :
    rowNorm A i = √(rowNormSq A i) := rfl

/-- Explicit sum-of-squares formula for `rowNorm`. -/
theorem rowNorm_eq_sqrt_sum [Fintype n] (A : Matrix m n ℝ) (i : m) :
    rowNorm A i = √(∑ j, (A i j) ^ 2) := rfl

@[simp]
theorem rowNorm_nonneg [Fintype n] (A : Matrix m n ℝ) (i : m) : 0 ≤ rowNorm A i :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_rowNorm [Fintype n] (A : Matrix m n ℝ) (i : m) :
    (rowNorm A i) ^ 2 = rowNormSq A i :=
  Real.sq_sqrt (rowNormSq_nonneg A i)

@[simp, grind =]
theorem rowNorm_zero [Fintype n] (i : m) : rowNorm (0 : Matrix m n ℝ) i = 0 := by
  simp [rowNorm_def]

@[simp, grind =]
theorem rowNorm_smul [Fintype n] (c : ℝ) (A : Matrix m n ℝ) (i : m) :
    rowNorm (c • A) i = |c| * rowNorm A i := by
  rw [rowNorm_def, rowNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← rowNorm_def]

@[simp]
theorem rowNorm_eq_zero_iff [Fintype n] {A : Matrix m n ℝ} {i : m} :
    rowNorm A i = 0 ↔ A i = 0 := by
  rw [rowNorm_def, Real.sqrt_eq_zero (rowNormSq_nonneg A i), rowNormSq_eq_zero_iff]

/-- Left-multiplication by `Matrix.diagonal d` scales the norm of row `k` by `|d k|`. -/
theorem rowNorm_diagonal_mul [Fintype r] [Fintype n] [DecidableEq r]
    (d : r → ℝ) (Y : Matrix r n ℝ) (k : r) :
    rowNorm (Matrix.diagonal d * Y) k = |d k| * rowNorm Y k := by
  rw [rowNorm_def, rowNormSq_diagonal_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    ← rowNorm_def]

/-- Imposing a positive row-norm constraint `∀ k, rowNorm Y k = η` removes the positive diagonal
rescaling ambiguity: any positive diagonal rescaling preserving the row norms must be the
identity (`∀ k, d k = 1`). -/
theorem eq_one_of_rowNorm_diagonal_inv_mul_eq [Fintype r] [Fintype n] [DecidableEq r]
    {Y : Matrix r n ℝ} {d : r → ℝ} {η : ℝ} (hd : ∀ k, 0 < d k) (hη : 0 < η)
    (hY : ∀ k, rowNorm Y k = η) (hYd : ∀ k, rowNorm (Matrix.diagonal d⁻¹ * Y) k = η) :
    ∀ k, d k = 1 := by
  intro k
  have hk := hYd k
  rw [rowNorm_diagonal_mul, Pi.inv_apply, abs_of_pos (inv_pos.mpr (hd k)), hY k] at hk
  have hinv : (d k)⁻¹ = 1 := mul_right_cancel₀ hη.ne' (hk.trans (one_mul η).symm)
  exact inv_eq_one.mp hinv

/-- Every NMF `(X, Y)` whose feature matrix `Y` has no zero rows can be positively diagonally
rescaled to satisfy `∀ k, rowNorm Y' k = η` for any `0 < η`. -/
theorem exists_isNMF_rowNorm_eq [Fintype r] [Fintype n] [DecidableEq r]
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ} {η : ℝ}
    (hnmf : IsNMF Z X Y) (hrow : ∀ k, Y k ≠ 0) (hη : 0 < η) :
    ∃ d : r → ℝ, (∀ k, 0 < d k) ∧
      IsNMF Z (X * Matrix.diagonal d) (Matrix.diagonal d⁻¹ * Y) ∧
      ∀ k, rowNorm (Matrix.diagonal d⁻¹ * Y) k = η := by
  have hpos : ∀ k, 0 < rowNorm Y k := fun k ↦
    lt_of_le_of_ne (rowNorm_nonneg Y k) (Ne.symm (mt rowNorm_eq_zero_iff.mp (hrow k)))
  refine ⟨fun k ↦ rowNorm Y k / η, fun k ↦ div_pos (hpos k) hη, ?_, fun k ↦ ?_⟩
  · exact (isNMF_rescale_diagonal_iff (fun k ↦ div_pos (hpos k) hη)).mpr hnmf
  · rw [rowNorm_diagonal_mul, Pi.inv_apply, inv_div, abs_of_pos (div_pos hη (hpos k))]
    exact div_mul_cancel₀ η (hpos k).ne'

/-- Squared Euclidean norm `∑ i, (A i j)^2` of column `j` of a matrix `A : Matrix m n ℝ`. -/
@[expose]
def colNormSq [Fintype m] (A : Matrix m n ℝ) (j : n) : ℝ := ∑ i, (A i j) ^ 2

/-- Definitional unfolding of `colNormSq`. -/
theorem colNormSq_def [Fintype m] (A : Matrix m n ℝ) (j : n) :
    colNormSq A j = ∑ i, (A i j) ^ 2 := rfl

/-- Euclidean norm `√(∑ i, (A i j)^2)` of column `j` of a matrix `A : Matrix m n ℝ`. -/
@[expose]
def colNorm [Fintype m] (A : Matrix m n ℝ) (j : n) : ℝ := √(colNormSq A j)

/-- Definitional unfolding of `colNorm`. -/
theorem colNorm_def [Fintype m] (A : Matrix m n ℝ) (j : n) :
    colNorm A j = √(colNormSq A j) := rfl

/-- Column norm of `A` equals row norm of `Aᵀ`. -/
theorem colNorm_eq_rowNorm_transpose [Fintype m] (A : Matrix m n ℝ) (j : n) :
    colNorm A j = rowNorm Aᵀ j := rfl

@[simp]
theorem colNorm_nonneg [Fintype m] (A : Matrix m n ℝ) (j : n) : 0 ≤ colNorm A j :=
  rowNorm_nonneg Aᵀ j

/-- Right-multiplication by `Matrix.diagonal d` scales the norm of column `k` by `|d k|`. -/
theorem colNorm_mul_diagonal [Fintype m] [Fintype r] [DecidableEq r]
    (X : Matrix m r ℝ) (d : r → ℝ) (k : r) :
    colNorm (X * Matrix.diagonal d) k = |d k| * colNorm X k := by
  rw [colNorm_eq_rowNorm_transpose, Matrix.transpose_mul, Matrix.diagonal_transpose,
    rowNorm_diagonal_mul, ← colNorm_eq_rowNorm_transpose]

/-- Imposing a positive column-norm constraint `∀ k, colNorm X k = η` removes the positive
diagonal rescaling ambiguity: any positive diagonal rescaling preserving the column norms must be
the identity (`∀ k, d k = 1`). -/
theorem eq_one_of_colNorm_mul_diagonal_eq [Fintype m] [Fintype r] [DecidableEq r]
    {X : Matrix m r ℝ} {d : r → ℝ} {η : ℝ} (hd : ∀ k, 0 < d k) (hη : 0 < η)
    (hX : ∀ k, colNorm X k = η) (hXd : ∀ k, colNorm (X * Matrix.diagonal d) k = η) :
    ∀ k, d k = 1 := by
  have h1 : ∀ k, d⁻¹ k = 1 :=
    eq_one_of_rowNorm_diagonal_inv_mul_eq (fun k ↦ inv_pos.mpr (hd k)) hη hX fun k ↦ by
      have hk := hXd k
      rw [colNorm_eq_rowNorm_transpose, Matrix.transpose_mul, Matrix.diagonal_transpose] at hk
      rw [inv_inv]
      exact hk
  exact fun k ↦ inv_eq_one.mp (h1 k)

/-- Every NMF `(X, Y)` whose mixture matrix `X` has no zero columns can be positively diagonally
rescaled to satisfy `∀ k, colNorm X' k = η` for any `0 < η`, obtained by transpose duality from
`exists_isNMF_rowNorm_eq`. -/
theorem exists_isNMF_colNorm_eq [Fintype m] [Fintype r] [DecidableEq r]
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ} {η : ℝ}
    (hnmf : IsNMF Z X Y) (hcol : ∀ k, (fun i ↦ X i k) ≠ 0) (hη : 0 < η) :
    ∃ d : r → ℝ, (∀ k, 0 < d k) ∧
      IsNMF Z (X * Matrix.diagonal d) (Matrix.diagonal d⁻¹ * Y) ∧
      ∀ k, colNorm (X * Matrix.diagonal d) k = η := by
  obtain ⟨c, hcpos, hcnmf, hcrow⟩ := exists_isNMF_rowNorm_eq hnmf.transpose hcol hη
  refine ⟨c⁻¹, fun k ↦ inv_pos.mpr (hcpos k), ?_, fun k ↦ ?_⟩
  · rw [← isNMF_transpose_iff, Matrix.transpose_mul, Matrix.diagonal_transpose, inv_inv,
      Matrix.transpose_mul, Matrix.diagonal_transpose]
    exact hcnmf
  · rw [colNorm_eq_rowNorm_transpose, Matrix.transpose_mul, Matrix.diagonal_transpose]
    exact hcrow k

/-- Squared Frobenius norm `∑ i, ∑ j, (A i j)^2` of `A : Matrix m n ℝ`. -/
@[expose]
def frobNormSq [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

/-- Definitional unfolding of `frobNormSq`. -/
theorem frobNormSq_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = ∑ i, ∑ j, (A i j) ^ 2 := rfl

/-- The squared Frobenius norm equals the sum of the squared row Euclidean norms. -/
theorem frobNormSq_eq_sum_rowNormSq [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq A = ∑ i, rowNormSq A i := rfl

@[simp]
theorem frobNormSq_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem frobNormSq_zero [Fintype m] [Fintype n] :
    frobNormSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobNormSq_def]

@[simp, grind =]
theorem frobNormSq_neg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNormSq (-A) = frobNormSq A := by
  simp [frobNormSq_def]

/-- Squared Frobenius norm of `A - B` is symmetric in `A` and `B`. -/
theorem frobNormSq_sub_comm [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNormSq (A - B) = frobNormSq (B - A) := by
  rw [← frobNormSq_neg (A - B), neg_sub]

@[simp, grind =]
theorem frobNormSq_smul [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  simp [frobNormSq_def, mul_pow, Finset.mul_sum]

@[simp]
theorem frobNormSq_eq_zero_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum_rowNormSq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ rowNormSq_nonneg A i)]
  simp only [Finset.mem_univ, rowNormSq_eq_zero_iff, forall_const]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun (h i) j, fun h i ↦ by rw [h]; rfl⟩

/-- The squared Frobenius norm is strictly positive iff the matrix is nonzero. -/
theorem frobNormSq_pos_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} :
    0 < frobNormSq A ↔ A ≠ 0 :=
  ⟨fun h h0 ↦ h.ne' (frobNormSq_eq_zero_iff.mpr h0),
    fun h ↦ lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm (mt frobNormSq_eq_zero_iff.mp h))⟩

/-- Matrix Frobenius norm `√(∑ i, ∑ j, (A i j)^2)`. -/
@[expose]
def frobNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := √(frobNormSq A)

/-- Definitional unfolding of `frobNorm`. -/
theorem frobNorm_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = √(frobNormSq A) := rfl

@[simp]
theorem frobNorm_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_frobNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

@[simp, grind =]
theorem frobNorm_zero [Fintype m] [Fintype n] : frobNorm (0 : Matrix m n ℝ) = 0 := by
  simp [frobNorm_def]

@[simp, grind =]
theorem frobNorm_neg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by
  simp [frobNorm_def]

/-- Symmetry of Frobenius distance `frobNorm (A - B) = frobNorm (B - A)`. -/
theorem frobNorm_sub_comm [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  rw [frobNorm_def, frobNormSq_sub_comm, ← frobNorm_def]

@[simp, grind =]
theorem frobNorm_smul [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← frobNorm_def]

@[simp]
theorem frobNorm_eq_zero_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} :
    frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero (frobNormSq_nonneg A), frobNormSq_eq_zero_iff]

/-- The Frobenius norm is strictly positive iff the matrix is nonzero. -/
theorem frobNorm_pos_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} :
    0 < frobNorm A ↔ A ≠ 0 :=
  ⟨fun h h0 ↦ h.ne' (frobNorm_eq_zero_iff.mpr h0),
    fun h ↦ lt_of_le_of_ne (frobNorm_nonneg A) (Ne.symm (mt frobNorm_eq_zero_iff.mp h))⟩

open scoped Matrix.Norms.Frobenius in
/-- `frobNorm A` agrees with Mathlib's Frobenius matrix norm `‖A‖`. -/
theorem frobNorm_eq_norm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = ‖A‖ := by
  rw [frobNorm_def, frobNormSq_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  simpa only [frobNorm_eq_norm] using norm_add_le A B

end Norms

/-! ### Section 3: Standard and `η`-weighted NMF product metrics -/

section Metrics

variable {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]

/-- Standard NMF product distance `\sqrt{\|X - X'\|_2^2 + \|Y - Y'\|_2^2}`. -/
@[expose]
def nmfDist (P Q : Matrix m r ℝ × Matrix r n ℝ) : ℝ :=
  √(frobNormSq (P.1 - Q.1) + frobNormSq (P.2 - Q.2))

/-- Definitional unfolding of `nmfDist`. -/
theorem nmfDist_def (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfDist P Q = √(frobNormSq (P.1 - Q.1) + frobNormSq (P.2 - Q.2)) := rfl

/-- Parameterized `\eta`-weighted NMF product distance
`\sqrt{\|X - X'\|_2^2 + \eta^2 \|Y - Y'\|_2^2}`. -/
@[expose]
def nmfScaledDist (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) : ℝ :=
  √(frobNormSq (P.1 - Q.1) + η ^ 2 * frobNormSq (P.2 - Q.2))

/-- Definitional unfolding of `nmfScaledDist`. -/
theorem nmfScaledDist_def (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist η P Q = √(frobNormSq (P.1 - Q.1) + η ^ 2 * frobNormSq (P.2 - Q.2)) := rfl

@[simp, grind =]
theorem nmfScaledDist_one_eq_nmfDist (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist 1 P Q = nmfDist P Q := by
  simp [nmfScaledDist_def, nmfDist_def]

@[simp]
theorem nmfDist_nonneg (P Q : Matrix m r ℝ × Matrix r n ℝ) : 0 ≤ nmfDist P Q :=
  Real.sqrt_nonneg _

@[simp]
theorem nmfScaledDist_nonneg (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    0 ≤ nmfScaledDist η P Q :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_nmfDist (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    (nmfDist P Q) ^ 2 = frobNormSq (P.1 - Q.1) + frobNormSq (P.2 - Q.2) :=
  Real.sq_sqrt (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))

@[simp, grind =]
theorem sq_nmfScaledDist (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    (nmfScaledDist η P Q) ^ 2 = frobNormSq (P.1 - Q.1) + η ^ 2 * frobNormSq (P.2 - Q.2) :=
  Real.sq_sqrt (add_nonneg (frobNormSq_nonneg _) (mul_nonneg (sq_nonneg η) (frobNormSq_nonneg _)))

/-- Symmetry of the standard NMF distance. -/
theorem nmfDist_comm (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfDist P Q = nmfDist Q P := by
  rw [nmfDist_def, frobNormSq_sub_comm P.1 Q.1, frobNormSq_sub_comm P.2 Q.2, ← nmfDist_def]

/-- Symmetry of the `\eta`-weighted NMF distance. -/
theorem nmfScaledDist_comm (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist η P Q = nmfScaledDist η Q P := by
  rw [nmfScaledDist_def, frobNormSq_sub_comm P.1 Q.1, frobNormSq_sub_comm P.2 Q.2,
    ← nmfScaledDist_def]

@[simp, grind =]
theorem nmfDist_self (P : Matrix m r ℝ × Matrix r n ℝ) : nmfDist P P = 0 := by
  simp [nmfDist_def]

@[simp, grind =]
theorem nmfScaledDist_self (η : ℝ) (P : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist η P P = 0 := by
  simp [nmfScaledDist_def]

@[simp, grind =]
theorem nmfScaledDist_neg (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist (-η) P Q = nmfScaledDist η P Q := by
  simp [nmfScaledDist_def]

@[simp]
theorem nmfDist_eq_zero_iff {P Q : Matrix m r ℝ × Matrix r n ℝ} :
    nmfDist P Q = 0 ↔ P = Q := by
  rw [nmfDist_def, Real.sqrt_eq_zero (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)),
    add_eq_zero_iff_of_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _),
    frobNormSq_eq_zero_iff, frobNormSq_eq_zero_iff, sub_eq_zero, sub_eq_zero, Prod.ext_iff]

/-- Identity of indiscernibles for `nmfScaledDist η` when `η ≠ 0`. -/
theorem nmfScaledDist_eq_zero_iff {η : ℝ} (hη : η ≠ 0) {P Q : Matrix m r ℝ × Matrix r n ℝ} :
    nmfScaledDist η P Q = 0 ↔ P = Q := by
  have hnn2 : 0 ≤ η ^ 2 * frobNormSq (P.2 - Q.2) := mul_nonneg (sq_nonneg η) (frobNormSq_nonneg _)
  rw [nmfScaledDist_def, Real.sqrt_eq_zero (add_nonneg (frobNormSq_nonneg _) hnn2),
    add_eq_zero_iff_of_nonneg (frobNormSq_nonneg _) hnn2, mul_eq_zero,
    pow_eq_zero_iff two_ne_zero, or_iff_right hη, frobNormSq_eq_zero_iff, frobNormSq_eq_zero_iff,
    sub_eq_zero, sub_eq_zero, Prod.ext_iff]

/-- Express the `\eta`-weighted distance as the standard distance on `(P.1, \eta • P.2)`. -/
theorem nmfScaledDist_eq_nmfDist_smul (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist η P Q = nmfDist (P.1, η • P.2) (Q.1, η • Q.2) := by
  rw [nmfScaledDist_def, nmfDist_def, ← smul_sub, frobNormSq_smul]

/-- The first-factor Frobenius distance is bounded above by `nmfDist`. -/
theorem frobNorm_fst_sub_le_nmfDist (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    frobNorm (P.1 - Q.1) ≤ nmfDist P Q :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (frobNormSq_nonneg _))

/-- The second-factor Frobenius distance is bounded above by `nmfDist`. -/
theorem frobNorm_snd_sub_le_nmfDist (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    frobNorm (P.2 - Q.2) ≤ nmfDist P Q :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (frobNormSq_nonneg _))

/-- The first-factor Frobenius distance is bounded above by `nmfScaledDist η`. -/
theorem frobNorm_fst_sub_le_nmfScaledDist (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    frobNorm (P.1 - Q.1) ≤ nmfScaledDist η P Q :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg η) (frobNormSq_nonneg _)))

/-- The `\eta`-scaled second-factor Frobenius distance is bounded above by `nmfScaledDist η`. -/
theorem abs_mul_frobNorm_snd_sub_le_nmfScaledDist (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    |η| * frobNorm (P.2 - Q.2) ≤ nmfScaledDist η P Q := by
  rw [← frobNorm_smul, frobNorm_def, frobNormSq_smul, nmfScaledDist_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (frobNormSq_nonneg _))

open scoped Matrix.Norms.Frobenius in
/-- Triangle inequality for the standard NMF distance, derived from the `L^2` product metric
on `WithLp 2 (Matrix m r ℝ × Matrix r n ℝ)` equipped with the Frobenius norm. -/
theorem nmfDist_triangle (P Q R : Matrix m r ℝ × Matrix r n ℝ) :
    nmfDist P R ≤ nmfDist P Q + nmfDist Q R := by
  have hdist (A B : Matrix m r ℝ × Matrix r n ℝ) :
      dist (WithLp.toLp 2 A) (WithLp.toLp 2 B) = nmfDist A B := by
    rw [WithLp.prod_dist_eq_of_L2, dist_eq_norm, dist_eq_norm,
      ← frobNorm_eq_norm, ← frobNorm_eq_norm, sq_frobNorm, sq_frobNorm, nmfDist_def]
    rfl
  rw [← hdist P R, ← hdist P Q, ← hdist Q R]
  exact dist_triangle (WithLp.toLp 2 P) (WithLp.toLp 2 Q) (WithLp.toLp 2 R)

/-- Triangle inequality for the `\eta`-weighted NMF distance, valid for all `η : ℝ`. -/
theorem nmfScaledDist_triangle (η : ℝ) (P Q R : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist η P R ≤ nmfScaledDist η P Q + nmfScaledDist η Q R := by
  rw [nmfScaledDist_eq_nmfDist_smul η P R, nmfScaledDist_eq_nmfDist_smul η P Q,
    nmfScaledDist_eq_nmfDist_smul η Q R]
  exact nmfDist_triangle (P.1, η • P.2) (Q.1, η • Q.2) (R.1, η • R.2)

end Metrics

/-! ### Section 4: Variable rescaling, metric isometry, and projection equivalence -/

section Rescaling

variable {m r n : Type*}

/-- Feature-rescaling map `(X, Y) ↦ (X, η⁻¹ • Y)` sending `Y` to `Ỹ = Y / η`. -/
@[expose]
def nmfRescaleVar (η : ℝ) (P : Matrix m r ℝ × Matrix r n ℝ) : Matrix m r ℝ × Matrix r n ℝ :=
  (P.1, η⁻¹ • P.2)

/-- Definitional unfolding of `nmfRescaleVar`. -/
theorem nmfRescaleVar_def (η : ℝ) :
    (nmfRescaleVar η : Matrix m r ℝ × Matrix r n ℝ → Matrix m r ℝ × Matrix r n ℝ) =
      fun P ↦ (P.1, η⁻¹ • P.2) := rfl

@[simp, grind =]
theorem nmfRescaleVar_apply (η : ℝ) (P : Matrix m r ℝ × Matrix r n ℝ) :
    nmfRescaleVar η P = (P.1, η⁻¹ • P.2) := rfl

/-- Inverse feature-rescaling map `(X, Ỹ) ↦ (X, η • Ỹ)`. -/
@[expose]
def nmfUnscaleVar (η : ℝ) (P : Matrix m r ℝ × Matrix r n ℝ) : Matrix m r ℝ × Matrix r n ℝ :=
  (P.1, η • P.2)

/-- Definitional unfolding of `nmfUnscaleVar`. -/
theorem nmfUnscaleVar_def (η : ℝ) :
    (nmfUnscaleVar η : Matrix m r ℝ × Matrix r n ℝ → Matrix m r ℝ × Matrix r n ℝ) =
      fun P ↦ (P.1, η • P.2) := rfl

@[simp, grind =]
theorem nmfUnscaleVar_apply (η : ℝ) (P : Matrix m r ℝ × Matrix r n ℝ) :
    nmfUnscaleVar η P = (P.1, η • P.2) := rfl

/-- `nmfUnscaleVar η` is left inverse to `nmfRescaleVar η` when `η ≠ 0`. -/
theorem nmfUnscaleVar_nmfRescaleVar {η : ℝ} (hη : η ≠ 0) (P : Matrix m r ℝ × Matrix r n ℝ) :
    nmfUnscaleVar η (nmfRescaleVar η P) = P := by
  ext <;> simp [hη]

/-- `nmfRescaleVar η` is left inverse to `nmfUnscaleVar η` when `η ≠ 0`. -/
theorem nmfRescaleVar_nmfUnscaleVar {η : ℝ} (hη : η ≠ 0) (P : Matrix m r ℝ × Matrix r n ℝ) :
    nmfRescaleVar η (nmfUnscaleVar η P) = P := by
  ext <;> simp [hη]

/-- Bundled equivalence `(X, Y) ≃ (X, η⁻¹ • Y)` for `η ≠ 0`. -/
@[expose]
def nmfRescaleEquiv (η : ℝ) (hη : η ≠ 0) :
    (Matrix m r ℝ × Matrix r n ℝ) ≃ (Matrix m r ℝ × Matrix r n ℝ) where
  toFun := nmfRescaleVar η
  invFun := nmfUnscaleVar η
  left_inv := nmfUnscaleVar_nmfRescaleVar hη
  right_inv := nmfRescaleVar_nmfUnscaleVar hη

@[simp, grind =]
theorem nmfRescaleEquiv_apply {η : ℝ} (hη : η ≠ 0) (P : Matrix m r ℝ × Matrix r n ℝ) :
    nmfRescaleEquiv η hη P = (P.1, η⁻¹ • P.2) := rfl

@[simp, grind =]
theorem nmfRescaleEquiv_symm_apply {η : ℝ} (hη : η ≠ 0) (P : Matrix m r ℝ × Matrix r n ℝ) :
    (nmfRescaleEquiv η hη).symm P = (P.1, η • P.2) := rfl

/-- Underlying function of `nmfRescaleEquiv η hη` is `nmfRescaleVar η`. -/
theorem nmfRescaleEquiv_eq_nmfRescaleVar {η : ℝ} (hη : η ≠ 0) :
    (nmfRescaleEquiv η hη : Matrix m r ℝ × Matrix r n ℝ → _) = nmfRescaleVar η := rfl

/-- Underlying function of `(nmfRescaleEquiv η hη).symm` is `nmfUnscaleVar η`. -/
theorem nmfRescaleEquiv_symm_eq_nmfUnscaleVar {η : ℝ} (hη : η ≠ 0) :
    ((nmfRescaleEquiv η hη).symm : Matrix m r ℝ × Matrix r n ℝ → _) = nmfUnscaleVar η := rfl

/-- For `0 < η`, row `k` of `η⁻¹ • Y` has unit Euclidean norm iff row `k` of `Y` has norm `η`. -/
theorem rowNorm_inv_smul_eq_one_iff [Fintype n] {Y : Matrix r n ℝ} {η : ℝ} (hη : 0 < η) (k : r) :
    rowNorm (η⁻¹ • Y) k = 1 ↔ rowNorm Y k = η := by
  rw [rowNorm_smul, abs_of_pos (inv_pos.mpr hη), inv_mul_eq_iff_eq_mul₀ hη.ne', mul_one]

/-- Row-norm normalization equivalence: for `0 < η`, every row of `Y` has norm `η` if and only
if every row of `Ỹ = η⁻¹ • Y` has unit norm. -/
theorem forall_rowNorm_eq_iff_smul_inv [Fintype n] {Y : Matrix r n ℝ} {η : ℝ} (hη : 0 < η) :
    (∀ k, rowNorm Y k = η) ↔ ∀ k, rowNorm (η⁻¹ • Y) k = 1 :=
  forall_congr' fun k ↦ (rowNorm_inv_smul_eq_one_iff hη k).symm

private lemma mul_eq_iff_mul_inv_smul_eq [Fintype r] {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    {Z : Matrix m n ℝ} {η : ℝ} (hη : η ≠ 0) :
    X * Y = Z ↔ X * (η⁻¹ • Y) = η⁻¹ • Z := by
  rw [Matrix.mul_smul, smul_right_inj (inv_ne_zero hη)]

/-- For `0 < η`, `(X, Y)` is an NMF of `Z` iff `(X, η⁻¹ • Y)` is an NMF of `η⁻¹ • Z`. -/
theorem isNMF_iff_isNMF_inv_smul [Fintype r] {Z : Matrix m n ℝ} {X : Matrix m r ℝ}
    {Y : Matrix r n ℝ} {η : ℝ} (hη : 0 < η) :
    IsNMF Z X Y ↔ IsNMF (η⁻¹ • Z) X (η⁻¹ • Y) :=
  (isNMF_smul_iff (inv_pos.mpr hη)).symm

/-- Exact metric isometry: for `η ≠ 0`, `nmfRescaleVar η` is an isometry from the standard metric
`nmfDist` to the `\eta`-weighted metric `nmfScaledDist η`. -/
theorem nmfScaledDist_nmfRescaleVar [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : η ≠ 0) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist η (nmfRescaleVar η P) (nmfRescaleVar η Q) = nmfDist P Q := by
  rw [nmfScaledDist_eq_nmfDist_smul, nmfRescaleVar_apply, nmfRescaleVar_apply]
  have h1 : (P.1, η • (η⁻¹ • P.2)) = P := by ext <;> simp [hη]
  have h2 : (Q.1, η • (η⁻¹ • Q.2)) = Q := by ext <;> simp [hη]
  rw [h1, h2]

/-- Exact inverse metric isometry: `nmfUnscaleVar η` maps `nmfScaledDist η` to `nmfDist`. -/
theorem nmfDist_nmfUnscaleVar [Fintype m] [Fintype r] [Fintype n]
    (η : ℝ) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfDist (nmfUnscaleVar η P) (nmfUnscaleVar η Q) = nmfScaledDist η P Q :=
  (nmfScaledDist_eq_nmfDist_smul η P Q).symm

/-- Isometry stated on `nmfRescaleEquiv`. -/
theorem nmfScaledDist_nmfRescaleEquiv [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : η ≠ 0) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfScaledDist η (nmfRescaleEquiv η hη P) (nmfRescaleEquiv η hη Q) = nmfDist P Q :=
  nmfScaledDist_nmfRescaleVar hη P Q

/-- Inverse isometry stated on `(nmfRescaleEquiv η hη).symm`. -/
theorem nmfDist_nmfRescaleEquiv_symm [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : η ≠ 0) (P Q : Matrix m r ℝ × Matrix r n ℝ) :
    nmfDist ((nmfRescaleEquiv η hη).symm P) ((nmfRescaleEquiv η hη).symm Q) =
      nmfScaledDist η P Q :=
  nmfDist_nmfUnscaleVar η P Q

/-- Constraint set of non-negative factor pairs `(X, Y)` whose feature rows satisfy
`rowNorm Y k = η`. -/
@[expose]
def nmfFeatureConstraint [Fintype n] (η : ℝ) : Set (Matrix m r ℝ × Matrix r n ℝ) :=
  {P | IsNonnegMatrix P.1 ∧ IsNonnegMatrix P.2 ∧ ∀ k, rowNorm P.2 k = η}

/-- Definitional unfolding of `nmfFeatureConstraint`. -/
theorem nmfFeatureConstraint_def [Fintype n] (η : ℝ) :
    (nmfFeatureConstraint η : Set (Matrix m r ℝ × Matrix r n ℝ)) =
      {P | IsNonnegMatrix P.1 ∧ IsNonnegMatrix P.2 ∧ ∀ k, rowNorm P.2 k = η} := rfl

@[simp, grind =]
theorem mem_nmfFeatureConstraint_iff [Fintype n] {η : ℝ} {P : Matrix m r ℝ × Matrix r n ℝ} :
    P ∈ nmfFeatureConstraint η ↔
      IsNonnegMatrix P.1 ∧ IsNonnegMatrix P.2 ∧ ∀ k, rowNorm P.2 k = η := Iff.rfl

/-- Bilinear product constraint set `{(X, Y) | X * Y = Z}`. -/
@[expose]
def nmfBilinearConstraint [Fintype r] (Z : Matrix m n ℝ) :
    Set (Matrix m r ℝ × Matrix r n ℝ) :=
  {P | P.1 * P.2 = Z}

/-- Definitional unfolding of `nmfBilinearConstraint`. -/
theorem nmfBilinearConstraint_def [Fintype r] (Z : Matrix m n ℝ) :
    (nmfBilinearConstraint Z : Set (Matrix m r ℝ × Matrix r n ℝ)) = {P | P.1 * P.2 = Z} := rfl

@[simp, grind =]
theorem mem_nmfBilinearConstraint_iff [Fintype r] {Z : Matrix m n ℝ}
    {P : Matrix m r ℝ × Matrix r n ℝ} :
    P ∈ nmfBilinearConstraint Z ↔ P.1 * P.2 = Z := Iff.rfl

/-- Membership equivalence for `nmfFeatureConstraint` under `nmfRescaleVar η` (`0 < η`). -/
theorem mem_nmfFeatureConstraint_one_nmfRescaleVar_iff [Fintype n] {η : ℝ} (hη : 0 < η)
    (P : Matrix m r ℝ × Matrix r n ℝ) :
    nmfRescaleVar η P ∈ nmfFeatureConstraint 1 ↔ P ∈ nmfFeatureConstraint η := by
  simp only [mem_nmfFeatureConstraint_iff, nmfRescaleVar_apply,
    isNonnegMatrix_smul_iff (inv_pos.mpr hη), forall_rowNorm_eq_iff_smul_inv hη]

/-- Membership equivalence for `nmfBilinearConstraint` under `nmfRescaleVar η` (`η ≠ 0`). -/
theorem mem_nmfBilinearConstraint_nmfRescaleVar_iff [Fintype r] {η : ℝ} (hη : η ≠ 0)
    (Z : Matrix m n ℝ) (P : Matrix m r ℝ × Matrix r n ℝ) :
    nmfRescaleVar η P ∈ nmfBilinearConstraint (η⁻¹ • Z) ↔ P ∈ nmfBilinearConstraint Z := by
  simp only [mem_nmfBilinearConstraint_iff, nmfRescaleVar_apply]
  exact (mul_eq_iff_mul_inv_smul_eq hη).symm

/-- General `IsMinOn` equivalence transferring constrained minimizers from `nmfDist` over `S` to
`nmfScaledDist η` over `T` when `nmfRescaleVar η` bijectively identifies `S` with `T`. -/
theorem isMinOn_nmfDist_iff_nmfScaledDist [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : η ≠ 0) {S T : Set (Matrix m r ℝ × Matrix r n ℝ)}
    (hST : ∀ Q, Q ∈ S ↔ nmfRescaleVar η Q ∈ T) (P₀ P_opt : Matrix m r ℝ × Matrix r n ℝ) :
    IsMinOn (nmfDist P₀) S P_opt ↔
      IsMinOn (nmfScaledDist η (nmfRescaleVar η P₀)) T (nmfRescaleVar η P_opt) := by
  constructor
  · intro hmin Q' hQ'
    have hQ : nmfUnscaleVar η Q' ∈ S := (hST _).mpr (by rwa [nmfRescaleVar_nmfUnscaleVar hη])
    have hineq : nmfDist P₀ P_opt ≤ nmfDist P₀ (nmfUnscaleVar η Q') := hmin hQ
    rw [← nmfScaledDist_nmfRescaleVar hη P₀ P_opt,
      ← nmfScaledDist_nmfRescaleVar hη P₀ (nmfUnscaleVar η Q'),
      nmfRescaleVar_nmfUnscaleVar hη] at hineq
    exact hineq
  · intro hmin Q hQ
    have hineq : nmfScaledDist η (nmfRescaleVar η P₀) (nmfRescaleVar η P_opt) ≤
        nmfScaledDist η (nmfRescaleVar η P₀) (nmfRescaleVar η Q) := hmin ((hST Q).mp hQ)
    rwa [nmfScaledDist_nmfRescaleVar hη, nmfScaledDist_nmfRescaleVar hη] at hineq

/-- Implementation equivalence of metric projections onto the feature-normalization constraint:
for `0 < η`, `P_opt` minimizes `nmfDist P₀ ·` over `nmfFeatureConstraint η` iff
`nmfRescaleVar η P_opt` minimizes `nmfScaledDist η (nmfRescaleVar η P₀) ·` over
`nmfFeatureConstraint 1`. -/
theorem isMinOn_nmfDist_nmfFeatureConstraint_iff [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : 0 < η) (P₀ P_opt : Matrix m r ℝ × Matrix r n ℝ) :
    IsMinOn (nmfDist P₀) (nmfFeatureConstraint η) P_opt ↔
      IsMinOn (nmfScaledDist η (nmfRescaleVar η P₀)) (nmfFeatureConstraint 1)
        (nmfRescaleVar η P_opt) :=
  isMinOn_nmfDist_iff_nmfScaledDist hη.ne'
    (fun Q ↦ (mem_nmfFeatureConstraint_one_nmfRescaleVar_iff hη Q).symm) P₀ P_opt

/-- Feasible metric-projection equivalence onto the feature-normalization constraint for `0 < η`. -/
theorem isMetricProj_nmfFeatureConstraint_iff [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : 0 < η) (P₀ P_opt : Matrix m r ℝ × Matrix r n ℝ) :
    (P_opt ∈ nmfFeatureConstraint η ∧ IsMinOn (nmfDist P₀) (nmfFeatureConstraint η) P_opt) ↔
      (nmfRescaleVar η P_opt ∈ nmfFeatureConstraint 1 ∧
        IsMinOn (nmfScaledDist η (nmfRescaleVar η P₀)) (nmfFeatureConstraint 1)
          (nmfRescaleVar η P_opt)) :=
  and_congr (mem_nmfFeatureConstraint_one_nmfRescaleVar_iff hη P_opt).symm
    (isMinOn_nmfDist_nmfFeatureConstraint_iff hη P₀ P_opt)

/-- Implementation equivalence of metric projections onto the bilinear product constraint:
for `η ≠ 0`, `P_opt` minimizes `nmfDist P₀ ·` over `nmfBilinearConstraint Z` iff
`nmfRescaleVar η P_opt` minimizes `nmfScaledDist η (nmfRescaleVar η P₀) ·` over
`nmfBilinearConstraint (η⁻¹ • Z)`. -/
theorem isMinOn_nmfDist_nmfBilinearConstraint_iff [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : η ≠ 0) (Z : Matrix m n ℝ) (P₀ P_opt : Matrix m r ℝ × Matrix r n ℝ) :
    IsMinOn (nmfDist P₀) (nmfBilinearConstraint Z) P_opt ↔
      IsMinOn (nmfScaledDist η (nmfRescaleVar η P₀)) (nmfBilinearConstraint (η⁻¹ • Z))
        (nmfRescaleVar η P_opt) :=
  isMinOn_nmfDist_iff_nmfScaledDist hη
    (fun Q ↦ (mem_nmfBilinearConstraint_nmfRescaleVar_iff hη Z Q).symm) P₀ P_opt

/-- Feasible metric-projection equivalence onto the bilinear product constraint for `η ≠ 0`. -/
theorem isMetricProj_nmfBilinearConstraint_iff [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : η ≠ 0) (Z : Matrix m n ℝ) (P₀ P_opt : Matrix m r ℝ × Matrix r n ℝ) :
    (P_opt ∈ nmfBilinearConstraint Z ∧
        IsMinOn (nmfDist P₀) (nmfBilinearConstraint Z) P_opt) ↔
      (nmfRescaleVar η P_opt ∈ nmfBilinearConstraint (η⁻¹ • Z) ∧
        IsMinOn (nmfScaledDist η (nmfRescaleVar η P₀)) (nmfBilinearConstraint (η⁻¹ • Z))
          (nmfRescaleVar η P_opt)) :=
  and_congr (mem_nmfBilinearConstraint_nmfRescaleVar_iff hη Z P_opt).symm
    (isMinOn_nmfDist_nmfBilinearConstraint_iff hη Z P₀ P_opt)

/-- Implementation equivalence on the joint feature-normalization and bilinear NMF constraint for
`0 < η`. -/
theorem isMinOn_nmfDist_nmfJointConstraint_iff [Fintype m] [Fintype r] [Fintype n]
    {η : ℝ} (hη : 0 < η) (Z : Matrix m n ℝ) (P₀ P_opt : Matrix m r ℝ × Matrix r n ℝ) :
    IsMinOn (nmfDist P₀) (nmfFeatureConstraint η ∩ nmfBilinearConstraint Z) P_opt ↔
      IsMinOn (nmfScaledDist η (nmfRescaleVar η P₀))
        (nmfFeatureConstraint 1 ∩ nmfBilinearConstraint (η⁻¹ • Z)) (nmfRescaleVar η P_opt) :=
  isMinOn_nmfDist_iff_nmfScaledDist hη.ne' (fun Q ↦ by
    simp only [Set.mem_inter_iff, mem_nmfFeatureConstraint_one_nmfRescaleVar_iff hη,
      mem_nmfBilinearConstraint_nmfRescaleVar_iff hη.ne']) P₀ P_opt

end Rescaling

/-! ### Section 4b: Compactness under norm normalization vs. unboundedness without normalization -/

section Compactness

variable {m r n : Type*}

/-- Constraint set of non-negative factor pairs `(X, Y)` whose mixture columns satisfy
`colNorm X k = η`. -/
@[expose]
def nmfMixtureConstraint [Fintype m] (η : ℝ) : Set (Matrix m r ℝ × Matrix r n ℝ) :=
  {P | IsNonnegMatrix P.1 ∧ IsNonnegMatrix P.2 ∧ ∀ k, colNorm P.1 k = η}

/-- Definitional unfolding of `nmfMixtureConstraint`. -/
theorem nmfMixtureConstraint_def [Fintype m] (η : ℝ) :
    (nmfMixtureConstraint η : Set (Matrix m r ℝ × Matrix r n ℝ)) =
      {P | IsNonnegMatrix P.1 ∧ IsNonnegMatrix P.2 ∧ ∀ k, colNorm P.1 k = η} := rfl

@[simp, grind =]
theorem mem_nmfMixtureConstraint_iff [Fintype m] {η : ℝ} {P : Matrix m r ℝ × Matrix r n ℝ} :
    P ∈ nmfMixtureConstraint η ↔
      IsNonnegMatrix P.1 ∧ IsNonnegMatrix P.2 ∧ ∀ k, colNorm P.1 k = η := Iff.rfl

private lemma isClosed_isNonnegMatrix {α β : Type*} :
    IsClosed {A : Matrix α β ℝ | IsNonnegMatrix A} := by
  simp_rw [isNonnegMatrix_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))

/-- The row-normalized non-negativity constraint set `nmfFeatureConstraint η` is closed. -/
theorem isClosed_nmfFeatureConstraint [Fintype n] (η : ℝ) :
    IsClosed (nmfFeatureConstraint (m := m) (r := r) (n := n) η) := by
  rw [nmfFeatureConstraint_def, Set.ofPred_and, Set.ofPred_and]
  refine (isClosed_isNonnegMatrix.preimage continuous_fst).inter
    ((isClosed_isNonnegMatrix.preimage continuous_snd).inter ?_)
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun k ↦ isClosed_eq ?_ continuous_const
  simp_rw [rowNorm_eq_sqrt_sum]; fun_prop

/-- The bilinear product constraint set `nmfBilinearConstraint Z` is closed. -/
theorem isClosed_nmfBilinearConstraint [Fintype r] (Z : Matrix m n ℝ) :
    IsClosed (nmfBilinearConstraint (m := m) (r := r) (n := n) Z) :=
  isClosed_eq (continuous_fst.matrix_mul continuous_snd) continuous_const

/-- Each entry of a matrix is bounded above by its row Euclidean norm. -/
theorem entry_le_rowNorm [Fintype n] (A : Matrix m n ℝ) (i : m) (j : n) :
    A i j ≤ rowNorm A i :=
  Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j))

/-- For an entrywise non-negative row, the row Euclidean norm is at most the row sum. -/
theorem rowNorm_le_sum_of_nonneg [Fintype n] {A : Matrix m n ℝ} {i : m}
    (hA : ∀ j, 0 ≤ A i j) :
    rowNorm A i ≤ ∑ j, A i j := by
  refine (Real.sqrt_le_left (Finset.sum_nonneg fun j _ ↦ hA j)).mpr ?_
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j' _ ↦ hA j') (Finset.mem_univ j)) (hA j)

/-- Explicit entrywise bounds on any pair `(X, Y)` in
`nmfFeatureConstraint η ∩ nmfBilinearConstraint Z` for `0 < η`:
`0 ≤ X i k ≤ (∑ j, Z i j) / η` and `0 ≤ Y k j ≤ η`. -/
theorem entry_bounds_of_mem_nmfFeatureConstraint_inter_nmfBilinearConstraint
    [Fintype r] [Fintype n] {η : ℝ} (hη : 0 < η) {Z : Matrix m n ℝ}
    {P : Matrix m r ℝ × Matrix r n ℝ}
    (hP : P ∈ nmfFeatureConstraint η ∩ nmfBilinearConstraint Z) :
    (∀ i k, 0 ≤ P.1 i k ∧ P.1 i k ≤ (∑ j, Z i j) / η) ∧
      (∀ k j, 0 ≤ P.2 k j ∧ P.2 k j ≤ η) := by
  rcases P with ⟨X, Y⟩
  rcases hP with ⟨⟨hXnn, hYnn, hYrow⟩, hXY⟩
  rw [mem_nmfBilinearConstraint_iff] at hXY
  refine ⟨fun i k ↦ ⟨hXnn i k, (le_div_iff₀ hη).mpr ?_⟩, fun k j ↦ ⟨hYnn k j, ?_⟩⟩
  · have hprod_le : X i k * η ≤ X i k * ∑ j, Y k j :=
      mul_le_mul_of_nonneg_left ((hYrow k).symm.trans_le (rowNorm_le_sum_of_nonneg (hYnn k)))
        (hXnn i k)
    have hsingle : X i k * ∑ j, Y k j ≤ ∑ k', X i k' * ∑ j, Y k' j :=
      Finset.single_le_sum
        (fun k' _ ↦ mul_nonneg (hXnn i k') (Finset.sum_nonneg fun j _ ↦ hYnn k' j))
        (Finset.mem_univ k)
    have hsum_eq : (∑ k', X i k' * ∑ j, Y k' j) = ∑ j, Z i j := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Matrix.mul_apply, hXY]
    exact hprod_le.trans (hsingle.trans_eq hsum_eq)
  · exact (entry_le_rowNorm Y k j).trans_eq (hYrow k)

/-- Imposing a positive row-norm constraint `∀ k, rowNorm Y k = η` (`0 < η`) makes the NMF
feasible set `nmfFeatureConstraint η ∩ nmfBilinearConstraint Z` compact. -/
theorem isCompact_nmfFeatureConstraint_inter_nmfBilinearConstraint
    [Fintype r] [Fintype n] {η : ℝ} (hη : 0 < η) (Z : Matrix m n ℝ) :
    IsCompact (nmfFeatureConstraint (m := m) (r := r) (n := n) η ∩ nmfBilinearConstraint Z) := by
  let K₁ : Set (Matrix m r ℝ) :=
    Set.univ.pi fun i ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) ((∑ j, Z i j) / η)
  let K₂ : Set (Matrix r n ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) η
  refine IsCompact.of_isClosed_subset
    ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc) :
        IsCompact (K₁ ×ˢ K₂))
    ((isClosed_nmfFeatureConstraint η).inter (isClosed_nmfBilinearConstraint Z)) ?_
  intro P hP
  obtain ⟨hX, hY⟩ := entry_bounds_of_mem_nmfFeatureConstraint_inter_nmfBilinearConstraint hη hP
  exact ⟨fun i _ k _ ↦ hX i k, fun k _ j _ ↦ hY k j⟩

/-- Transpose duality for joint NMF constraint sets: `(Yᵀ, Xᵀ)` satisfies row-norm `η` on `Xᵀ`
for `Zᵀ` iff `(X, Y)` satisfies column-norm `η` on `X` for `Z`. -/
theorem transpose_mem_nmfFeatureConstraint_inter_iff [Fintype m] [Fintype r]
    {η : ℝ} {Z : Matrix m n ℝ} {P : Matrix m r ℝ × Matrix r n ℝ} :
    (P.2ᵀ, P.1ᵀ) ∈ nmfFeatureConstraint η ∩ nmfBilinearConstraint Zᵀ ↔
      P ∈ nmfMixtureConstraint η ∩ nmfBilinearConstraint Z := by
  simp only [Set.mem_inter_iff, mem_nmfFeatureConstraint_iff, mem_nmfMixtureConstraint_iff,
    mem_nmfBilinearConstraint_iff, isNonnegMatrix_transpose_iff, ← colNorm_eq_rowNorm_transpose,
    ← Matrix.transpose_mul, Matrix.transpose_inj]
  tauto

/-- By transpose duality, imposing a positive column-norm constraint `∀ k, colNorm X k = η`
(`0 < η`) also makes the NMF feasible set `nmfMixtureConstraint η ∩ nmfBilinearConstraint Z`
compact. -/
theorem isCompact_nmfMixtureConstraint_inter_nmfBilinearConstraint
    [Fintype m] [Fintype r] {η : ℝ} (hη : 0 < η) (Z : Matrix m n ℝ) :
    IsCompact (nmfMixtureConstraint (m := m) (r := r) (n := n) η ∩ nmfBilinearConstraint Z) := by
  let f : Matrix n r ℝ × Matrix r m ℝ → Matrix m r ℝ × Matrix r n ℝ := fun Q ↦ (Q.2ᵀ, Q.1ᵀ)
  have himg : f '' (nmfFeatureConstraint η ∩ nmfBilinearConstraint Zᵀ) =
      nmfMixtureConstraint η ∩ nmfBilinearConstraint Z := by
    ext ⟨X, Y⟩
    refine ⟨?_, fun h ↦ ⟨(Yᵀ, Xᵀ), transpose_mem_nmfFeatureConstraint_inter_iff.mpr h, rfl⟩⟩
    rintro ⟨⟨Y', X'⟩, hmem, hEq⟩
    change (X'ᵀ, Y'ᵀ) = (X, Y) at hEq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
    exact transpose_mem_nmfFeatureConstraint_inter_iff.mp (by simpa using hmem)
  rw [← himg]
  exact (isCompact_nmfFeatureConstraint_inter_nmfBilinearConstraint hη Zᵀ).image (by fun_prop)

/-- Positive scalar rescaling `(t • X, t⁻¹ • Y)` preserves `nmfBilinearConstraint Z` for `t ≠ 0`.
-/
theorem smul_inv_smul_mem_nmfBilinearConstraint [Fintype r] {t : ℝ} (ht : t ≠ 0)
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    (hmem : (X, Y) ∈ nmfBilinearConstraint Z) :
    (t • X, t⁻¹ • Y) ∈ nmfBilinearConstraint Z := by
  simp only [mem_nmfBilinearConstraint_iff] at hmem ⊢
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht, one_smul, hmem]

/-- Positive scalar rescaling `(t • X, t⁻¹ • Y)` preserves `IsNMF Z` for `0 < t`. -/
theorem IsNMF.smul_inv_smul [Fintype r] {t : ℝ} (ht : 0 < t)
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    (hnmf : IsNMF Z X Y) :
    IsNMF Z (t • X) (t⁻¹ • Y) :=
  ⟨hnmf.1.smul ht.le, hnmf.2.1.smul (inv_pos.mpr ht).le,
    smul_inv_smul_mem_nmfBilinearConstraint ht.ne' hnmf.2.2⟩

private lemma exists_pos_smul_frobNorm_gt_of_ne [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ B < frobNorm (t • A) := by
  set t := max 1 ((|B| + 1) / frobNorm A)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB : |B| + 1 ≤ t * frobNorm A :=
    (div_le_iff₀ (frobNorm_pos_iff.mpr hA)).mp (le_max_right _ _)
  exact ⟨t, ht, (lt_of_le_of_lt (le_abs_self B) (lt_add_one _)).trans_le
    (by rwa [frobNorm_smul, abs_of_pos ht])⟩

private lemma exists_pos_smul_frobNorm_gt [Fintype m] [Fintype r] [Fintype n]
    {X : Matrix m r ℝ} {Y : Matrix r n ℝ} (hne : X ≠ 0 ∨ Y ≠ 0) (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ B < frobNorm (t • X) + frobNorm (t⁻¹ • Y) := by
  rcases hne with hX | hY
  · obtain ⟨t, ht, hgt⟩ := exists_pos_smul_frobNorm_gt_of_ne hX B
    exact ⟨t, ht, lt_of_lt_of_le hgt (le_add_of_nonneg_right (frobNorm_nonneg _))⟩
  · obtain ⟨s, hs, hgt⟩ := exists_pos_smul_frobNorm_gt_of_ne hY B
    refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
    rw [inv_inv]
    exact lt_of_lt_of_le hgt (le_add_of_nonneg_left (frobNorm_nonneg _))

/-- For any `(X, Y) ∈ nmfBilinearConstraint Z` with `X ≠ 0` or `Y ≠ 0`, positive scalar
rescalings `(t • X, t⁻¹ • Y)` achieve arbitrarily large total Frobenius norm. -/
theorem exists_frobNorm_gt_of_mem_nmfBilinearConstraint [Fintype m] [Fintype r] [Fintype n]
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    (hmem : (X, Y) ∈ nmfBilinearConstraint Z) (hne : X ≠ 0 ∨ Y ≠ 0) (B : ℝ) :
    ∃ P : Matrix m r ℝ × Matrix r n ℝ,
      P ∈ nmfBilinearConstraint Z ∧ B < frobNorm P.1 + frobNorm P.2 := by
  obtain ⟨t, ht, hgt⟩ := exists_pos_smul_frobNorm_gt hne B
  exact ⟨(t • X, t⁻¹ • Y), smul_inv_smul_mem_nmfBilinearConstraint ht.ne' hmem, hgt⟩

open scoped Matrix.Norms.Frobenius in
private lemma not_isBounded_of_forall_frobNorm_gt [Fintype m] [Fintype r] [Fintype n]
    {S : Set (Matrix m r ℝ × Matrix r n ℝ)}
    (hS : ∀ B : ℝ, ∃ P ∈ S, B < frobNorm P.1 + frobNorm P.2) :
    ¬ Bornology.IsBounded S := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨C, hC⟩
  obtain ⟨P, hPmem, hgt⟩ := hS (2 * C)
  have hP := hC P hPmem
  rw [Prod.norm_def, ← frobNorm_eq_norm, ← frobNorm_eq_norm, max_le_iff] at hP
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Without norm normalization, `nmfBilinearConstraint Z` is unbounded whenever it contains a
pair `(X, Y)` with `X ≠ 0` or `Y ≠ 0`. -/
theorem not_isBounded_nmfBilinearConstraint_of_exists [Fintype m] [Fintype r] [Fintype n]
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    (hmem : (X, Y) ∈ nmfBilinearConstraint Z) (hne : X ≠ 0 ∨ Y ≠ 0) :
    ¬ Bornology.IsBounded (nmfBilinearConstraint (m := m) (r := r) (n := n) Z) :=
  not_isBounded_of_forall_frobNorm_gt
    (exists_frobNorm_gt_of_mem_nmfBilinearConstraint hmem hne)

/-- Without norm normalization, `nmfBilinearConstraint Z` is not compact whenever it contains a
pair `(X, Y)` with `X ≠ 0` or `Y ≠ 0`. -/
theorem not_isCompact_nmfBilinearConstraint_of_exists [Finite m] [Fintype r] [Finite n]
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    (hmem : (X, Y) ∈ nmfBilinearConstraint Z) (hne : X ≠ 0 ∨ Y ≠ 0) :
    ¬ IsCompact (nmfBilinearConstraint (m := m) (r := r) (n := n) Z) := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  open scoped Matrix.Norms.Frobenius in
  exact fun hc ↦ not_isBounded_nmfBilinearConstraint_of_exists hmem hne hc.isBounded

open scoped Matrix.Norms.Frobenius in
/-- Without norm normalization, `{P | IsNMF Z P.1 P.2}` is unbounded whenever `Z` admits an NMF
`(X, Y)` with `X ≠ 0` or `Y ≠ 0`. -/
theorem not_isBounded_isNMF_of_exists [Fintype m] [Fintype r] [Fintype n]
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    (hnmf : IsNMF Z X Y) (hne : X ≠ 0 ∨ Y ≠ 0) :
    ¬ Bornology.IsBounded {P : Matrix m r ℝ × Matrix r n ℝ | IsNMF Z P.1 P.2} :=
  not_isBounded_of_forall_frobNorm_gt fun B ↦ by
    obtain ⟨t, ht, hgt⟩ := exists_pos_smul_frobNorm_gt hne B
    exact ⟨(t • X, t⁻¹ • Y), hnmf.smul_inv_smul ht, hgt⟩

/-- Without norm normalization, `{P | IsNMF Z P.1 P.2}` is not compact whenever `Z` admits an NMF
`(X, Y)` with `X ≠ 0` or `Y ≠ 0`. -/
theorem not_isCompact_isNMF_of_exists [Finite m] [Fintype r] [Finite n]
    {Z : Matrix m n ℝ} {X : Matrix m r ℝ} {Y : Matrix r n ℝ}
    (hnmf : IsNMF Z X Y) (hne : X ≠ 0 ∨ Y ≠ 0) :
    ¬ IsCompact {P : Matrix m r ℝ × Matrix r n ℝ | IsNMF Z P.1 P.2} := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  open scoped Matrix.Norms.Frobenius in
  exact fun hc ↦ not_isBounded_isNMF_of_exists hnmf hne hc.isBounded

end Compactness

/-! ### Section 5: Feature-vs-mixture compliance scaling -/

section Compliance

variable {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]

/-- Weighted distance when only the features `Y` vary (`X` fixed at `X₀`). -/
theorem nmfScaledDist_fst_eq_abs (η : ℝ) (X₀ : Matrix m r ℝ) (Y₀ Y₁ : Matrix r n ℝ) :
    nmfScaledDist η (X₀, Y₀) (X₀, Y₁) = |η| * frobNorm (Y₀ - Y₁) := by
  rw [nmfScaledDist_def, sub_self, frobNormSq_zero, zero_add,
    Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq_eq_abs, ← frobNorm_def]

/-- For `0 ≤ η`, fixing `X = X₀` gives `nmfScaledDist η (X₀, Y₀) (X₀, Y₁) = η * frobNorm (Y₀ - Y₁)`.
-/
theorem nmfScaledDist_fst_eq {η : ℝ} (hη : 0 ≤ η) (X₀ : Matrix m r ℝ) (Y₀ Y₁ : Matrix r n ℝ) :
    nmfScaledDist η (X₀, Y₀) (X₀, Y₁) = η * frobNorm (Y₀ - Y₁) := by
  rw [nmfScaledDist_fst_eq_abs, abs_of_nonneg hη]

/-- For fixed `X₀, Y₀, Y₁`, the weighted distance between `(X₀, Y₀)` and `(X₀, Y₁)` converges to
`0` as `η → 0⁺`. -/
theorem tendsto_nmfScaledDist_fst_nhdsWithin_zero (X₀ : Matrix m r ℝ) (Y₀ Y₁ : Matrix r n ℝ) :
    Filter.Tendsto (fun η ↦ nmfScaledDist η (X₀, Y₀) (X₀, Y₁)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Filter.Tendsto (fun η : ℝ ↦ |η| * frobNorm (Y₀ - Y₁)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mul
      (tendsto_const_nhds (x := frobNorm (Y₀ - Y₁)))
  have heq : (fun η ↦ nmfScaledDist η (X₀, Y₀) (X₀, Y₁)) =
      fun η ↦ |η| * frobNorm (Y₀ - Y₁) := funext fun η ↦ nmfScaledDist_fst_eq_abs η X₀ Y₀ Y₁
  rw [heq]
  exact hcont.mono_left nhdsWithin_le_nhds

/-- When `Y₀ = Y₁`, keeping `X = X₀` gives distance `0`, strictly less than any `(X, Y)` with
`X ≠ X₀` for every `η : ℝ`. -/
theorem nmfScaledDist_fst_lt_of_eq (η : ℝ) {X₀ X : Matrix m r ℝ} (hX : X ≠ X₀)
    (Y₀ Y : Matrix r n ℝ) :
    nmfScaledDist η (X₀, Y₀) (X₀, Y₀) < nmfScaledDist η (X₀, Y₀) (X, Y) := by
  rw [nmfScaledDist_self]
  have hpos : 0 < frobNorm (X₀ - X) := frobNorm_pos_iff.mpr (sub_ne_zero.mpr hX.symm)
  exact lt_of_lt_of_le hpos (frobNorm_fst_sub_le_nmfScaledDist η (X₀, Y₀) (X, Y))

/-- Small-`η` feature compliance: for `0 ≤ η` and any `(X, Y)` with `X ≠ X₀`, whenever
`η * frobNorm (Y₀ - Y₁) < frobNorm (X₀ - X)`, changing only `Y` to `Y₁` yields strictly smaller
`nmfScaledDist η` than moving to `(X, Y)`. -/
theorem nmfScaledDist_fst_lt_of_mul_lt {η : ℝ} (hη : 0 ≤ η) {X₀ X : Matrix m r ℝ}
    (Y₀ Y₁ Y : Matrix r n ℝ) (hlt : η * frobNorm (Y₀ - Y₁) < frobNorm (X₀ - X)) :
    nmfScaledDist η (X₀, Y₀) (X₀, Y₁) < nmfScaledDist η (X₀, Y₀) (X, Y) := by
  rw [nmfScaledDist_fst_eq hη]
  exact lt_of_lt_of_le hlt (frobNorm_fst_sub_le_nmfScaledDist η (X₀, Y₀) (X, Y))

/-- Small-`η` feature compliance threshold in quotient form: for `0 ≤ η < ‖X₀ - X‖ / ‖Y₀ - Y₁‖`
with `X ≠ X₀` and `Y₀ ≠ Y₁`, changing only `Y` to `Y₁` achieves strictly smaller `nmfScaledDist η`
than moving to `(X, Y)`. -/
theorem nmfScaledDist_fst_lt_of_lt_div {η : ℝ} (hη : 0 ≤ η) {X₀ X : Matrix m r ℝ}
    {Y₀ Y₁ : Matrix r n ℝ} (Y : Matrix r n ℝ) (hY : Y₀ ≠ Y₁)
    (hlt : η < frobNorm (X₀ - X) / frobNorm (Y₀ - Y₁)) :
    nmfScaledDist η (X₀, Y₀) (X₀, Y₁) < nmfScaledDist η (X₀, Y₀) (X, Y) := by
  have hpos : 0 < frobNorm (Y₀ - Y₁) := frobNorm_pos_iff.mpr (sub_ne_zero.mpr hY)
  exact nmfScaledDist_fst_lt_of_mul_lt hη Y₀ Y₁ Y ((lt_div_iff₀ hpos).mp hlt)

/-- No point `(X, Y)` with `X ≠ X₀` can minimize `nmfScaledDist η (X₀, Y₀) ·` on the bilinear
constraint `nmfBilinearConstraint Z_scaled` once there exists `Y₁` satisfying `X₀ * Y₁ = Z_scaled`
and either `Y₀ = Y₁` or `0 ≤ η < frobNorm (X₀ - X) / frobNorm (Y₀ - Y₁)`. -/
theorem not_isMinOn_nmfBilinearConstraint_of_small_eta {η : ℝ} (hη : 0 ≤ η)
    {Z_scaled : Matrix m n ℝ} {X₀ X : Matrix m r ℝ} {Y₀ Y₁ Y : Matrix r n ℝ}
    (hfeas : X₀ * Y₁ = Z_scaled) (hX : X ≠ X₀)
    (hsmall : Y₀ = Y₁ ∨ (Y₀ ≠ Y₁ ∧ η < frobNorm (X₀ - X) / frobNorm (Y₀ - Y₁))) :
    ¬ IsMinOn (nmfScaledDist η (X₀, Y₀)) (nmfBilinearConstraint Z_scaled) (X, Y) := by
  intro hmin
  have hle := hmin (mem_nmfBilinearConstraint_iff (P := (X₀, Y₁)).mpr hfeas)
  rcases hsmall with rfl | ⟨hYne, hlt⟩
  · exact (nmfScaledDist_fst_lt_of_eq η hX Y₀ Y).not_ge hle
  · exact (nmfScaledDist_fst_lt_of_lt_div hη Y hYne hlt).not_ge hle

/-- Quantitative small-`η` stability bound: if `X₀ * Y₁ = Z_scaled` and `P_opt` minimizes
`nmfScaledDist η (X₀, Y₀) ·` over `nmfBilinearConstraint Z_scaled` (`0 ≤ η`), then the mixture
perturbation satisfies `frobNorm (X₀ - P_opt.1) ≤ η * frobNorm (Y₀ - Y₁)`. -/
theorem frobNorm_fst_sub_le_of_isMinOn_nmfBilinearConstraint {η : ℝ} (hη : 0 ≤ η)
    {Z_scaled : Matrix m n ℝ} {X₀ : Matrix m r ℝ} {Y₀ Y₁ : Matrix r n ℝ}
    (hfeas : X₀ * Y₁ = Z_scaled) {P_opt : Matrix m r ℝ × Matrix r n ℝ}
    (hmin : IsMinOn (nmfScaledDist η (X₀, Y₀)) (nmfBilinearConstraint Z_scaled) P_opt) :
    frobNorm (X₀ - P_opt.1) ≤ η * frobNorm (Y₀ - Y₁) := by
  calc frobNorm (X₀ - P_opt.1)
      ≤ nmfScaledDist η (X₀, Y₀) P_opt := frobNorm_fst_sub_le_nmfScaledDist η (X₀, Y₀) P_opt
    _ ≤ nmfScaledDist η (X₀, Y₀) (X₀, Y₁) :=
      hmin (mem_nmfBilinearConstraint_iff (P := (X₀, Y₁)).mpr hfeas)
    _ = η * frobNorm (Y₀ - Y₁) := nmfScaledDist_fst_eq hη X₀ Y₀ Y₁

/-- Weighted distance when only the mixtures `X` vary (`Y` fixed at `Y₀`) is independent of `η`. -/
theorem nmfScaledDist_snd_eq (η : ℝ) (X₀ X₁ : Matrix m r ℝ) (Y₀ : Matrix r n ℝ) :
    nmfScaledDist η (X₀, Y₀) (X₁, Y₀) = frobNorm (X₀ - X₁) := by
  simp [nmfScaledDist_def, frobNorm_def]

/-- Large-`η` mixture compliance: for any `(X, Y)` with `Y ≠ Y₀` and any
`η > frobNorm (X₀ - X₁) / frobNorm (Y₀ - Y)`, keeping `Y = Y₀` and changing only `X` to `X₁`
yields strictly smaller `nmfScaledDist η` than moving to `(X, Y)`. -/
theorem nmfScaledDist_snd_lt_of_div_lt {η : ℝ} {X₀ X₁ : Matrix m r ℝ} (X : Matrix m r ℝ)
    {Y₀ Y : Matrix r n ℝ} (hY : Y ≠ Y₀)
    (hgt : frobNorm (X₀ - X₁) / frobNorm (Y₀ - Y) < η) :
    nmfScaledDist η (X₀, Y₀) (X₁, Y₀) < nmfScaledDist η (X₀, Y₀) (X, Y) := by
  have hpos : 0 < frobNorm (Y₀ - Y) := frobNorm_pos_iff.mpr (sub_ne_zero.mpr hY.symm)
  have hηpos : 0 < η := lt_of_le_of_lt (div_nonneg (frobNorm_nonneg _) hpos.le) hgt
  rw [nmfScaledDist_snd_eq]
  refine lt_of_lt_of_le ((div_lt_iff₀ hpos).mp hgt) ?_
  simpa only [abs_of_pos hηpos] using abs_mul_frobNorm_snd_sub_le_nmfScaledDist η (X₀, Y₀) (X, Y)

/-- No point `(X, Y)` with `Y ≠ Y₀` can minimize `nmfScaledDist η (X₀, Y₀) ·` on
`nmfBilinearConstraint Z_scaled` once there exists `X₁` satisfying `X₁ * Y₀ = Z_scaled` and
`η > frobNorm (X₀ - X₁) / frobNorm (Y₀ - Y)`. -/
theorem not_isMinOn_nmfBilinearConstraint_of_large_eta {η : ℝ}
    {Z_scaled : Matrix m n ℝ} {X₀ X₁ X : Matrix m r ℝ} {Y₀ Y : Matrix r n ℝ}
    (hfeas : X₁ * Y₀ = Z_scaled) (hY : Y ≠ Y₀)
    (hgt : frobNorm (X₀ - X₁) / frobNorm (Y₀ - Y) < η) :
    ¬ IsMinOn (nmfScaledDist η (X₀, Y₀)) (nmfBilinearConstraint Z_scaled) (X, Y) :=
  fun hmin ↦ (nmfScaledDist_snd_lt_of_div_lt X hY hgt).not_ge
    (hmin (mem_nmfBilinearConstraint_iff (P := (X₁, Y₀)).mpr hfeas))

/-- Quantitative large-`η` stability bound: if `X₁ * Y₀ = Z_scaled` and `P_opt` minimizes
`nmfScaledDist η (X₀, Y₀) ·` over `nmfBilinearConstraint Z_scaled` (`0 < η`), then the feature
perturbation satisfies `frobNorm (Y₀ - P_opt.2) ≤ frobNorm (X₀ - X₁) / η`. -/
theorem frobNorm_snd_sub_le_div_of_isMinOn_nmfBilinearConstraint {η : ℝ} (hη : 0 < η)
    {Z_scaled : Matrix m n ℝ} {X₀ X₁ : Matrix m r ℝ} {Y₀ : Matrix r n ℝ}
    (hfeas : X₁ * Y₀ = Z_scaled) {P_opt : Matrix m r ℝ × Matrix r n ℝ}
    (hmin : IsMinOn (nmfScaledDist η (X₀, Y₀)) (nmfBilinearConstraint Z_scaled) P_opt) :
    frobNorm (Y₀ - P_opt.2) ≤ frobNorm (X₀ - X₁) / η := by
  refine (le_div_iff₀' hη).mpr ?_
  calc η * frobNorm (Y₀ - P_opt.2)
      = |η| * frobNorm (Y₀ - P_opt.2) := by rw [abs_of_pos hη]
    _ ≤ nmfScaledDist η (X₀, Y₀) P_opt := abs_mul_frobNorm_snd_sub_le_nmfScaledDist η (X₀, Y₀) P_opt
    _ ≤ nmfScaledDist η (X₀, Y₀) (X₁, Y₀) :=
      hmin (mem_nmfBilinearConstraint_iff (P := (X₁, Y₀)).mpr hfeas)
    _ = frobNorm (X₀ - X₁) := nmfScaledDist_snd_eq η X₀ X₁ Y₀

end Compliance

/-! ### Section 6: Nontrivial rank-2 `2 × 2` intended-domain witness -/

section Witness

/-- Concrete rank-2 `2 × 2` mixture matrix `[[1, 2], [3, 1]]` with strictly positive entries. -/
@[expose]
def witnessX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 1]]

/-- Concrete rank-2 `2 × 2` unit-row feature matrix `[[3/5, 4/5], [4/5, 3/5]]`. -/
@[expose]
def witnessUnitY : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, 4 / 5], ![4 / 5, 3 / 5]]

/-- Concrete rank-2 `2 × 2` feature matrix `η • witnessUnitY` whose rows have norm `η`. -/
@[expose]
def witnessY (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := η • witnessUnitY

/-- Concrete rank-2 `2 × 2` positive data matrix `witnessX * witnessY η`. -/
@[expose]
def witnessZ (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := witnessX * witnessY η

/-- Concrete positive diagonal scaling vector `![2, 3]` with distinct entries. -/
@[expose]
def witnessDiag : Fin 2 → ℝ := ![2, 3]

/-- Definitional unfolding of `witnessX`. -/
theorem witnessX_def : witnessX = Matrix.of ![![1, 2], ![3, 1]] := rfl

/-- Definitional unfolding of `witnessUnitY`. -/
theorem witnessUnitY_def :
    witnessUnitY = Matrix.of ![![3 / 5, 4 / 5], ![4 / 5, 3 / 5]] := rfl

/-- Definitional unfolding of `witnessY`. -/
theorem witnessY_def (η : ℝ) : witnessY η = η • witnessUnitY := rfl

/-- Definitional unfolding of `witnessZ`. -/
theorem witnessZ_def (η : ℝ) : witnessZ η = witnessX * witnessY η := rfl

/-- Definitional unfolding of `witnessDiag`. -/
theorem witnessDiag_def : witnessDiag = ![2, 3] := rfl

private lemma witnessX_nonneg : IsNonnegMatrix witnessX := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [witnessX_def]

private lemma witnessUnitY_nonneg : IsNonnegMatrix witnessUnitY := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessUnitY_def]

private lemma witnessUnitY_rowNorm (k : Fin 2) : rowNorm witnessUnitY k = 1 := by
  rw [rowNorm_def, rowNormSq_def, Fin.sum_univ_two]
  fin_cases k <;> norm_num [witnessUnitY_def]

private lemma witnessZ_pos {η : ℝ} (hη : 0 < η) : ∀ i j, 0 < witnessZ η i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [witnessZ_def, witnessY_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, witnessX_def, witnessUnitY_def, Matrix.of_apply] <;> norm_num <;> positivity

private lemma witnessZ_det (η : ℝ) : (witnessZ η).det = (7 / 5 : ℝ) * η ^ 2 := by
  rw [witnessZ_def, Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two, witnessY_def]
  simp [witnessX_def, witnessUnitY_def]; ring

/-- Joint intended-domain witness establishing non-vacuity of rank-2 NMF, strict entrywise
positivity of `Z`, row-norm constraints for arbitrary `0 < η`, exact rescaling equivalence to unit
row norm, and non-uniqueness under distinct positive diagonal scalings `d = ![2, 3]`. -/
theorem nmf_rankTwo_witness {η : ℝ} (hη : 0 < η) :
    (∀ i j, 0 < witnessZ η i j) ∧
      witnessX.det ≠ 0 ∧ (witnessY η).det ≠ 0 ∧ (witnessZ η).det ≠ 0 ∧
      IsNMF (witnessZ η) witnessX (witnessY η) ∧
      (witnessX, witnessY η) ∈ nmfFeatureConstraint η ∩ nmfBilinearConstraint (witnessZ η) ∧
      nmfRescaleVar η (witnessX, witnessY η) ∈
        nmfFeatureConstraint 1 ∩ nmfBilinearConstraint (η⁻¹ • witnessZ η) ∧
      (∀ k, 0 < witnessDiag k) ∧ witnessDiag 0 ≠ witnessDiag 1 ∧
      IsNMF (witnessZ η) (witnessX * Matrix.diagonal witnessDiag)
        (Matrix.diagonal witnessDiag⁻¹ * witnessY η) ∧
      Matrix.diagonal witnessDiag⁻¹ * witnessY η ≠ witnessY η ∧
      rowNorm (Matrix.diagonal witnessDiag⁻¹ * witnessY η) 0 = η / 2 ∧
      rowNorm (Matrix.diagonal witnessDiag⁻¹ * witnessY η) 1 = η / 3 := by
  have hYnn : IsNonnegMatrix (witnessY η) := by
    rw [witnessY_def]; exact witnessUnitY_nonneg.smul hη.le
  have hnmf : IsNMF (witnessZ η) witnessX (witnessY η) :=
    ⟨witnessX_nonneg, hYnn, (witnessZ_def η).symm⟩
  have hrowY : ∀ k, rowNorm (witnessY η) k = η := fun k ↦ by
    rw [witnessY_def, rowNorm_smul, abs_of_pos hη, witnessUnitY_rowNorm, mul_one]
  have hfeat : (witnessX, witnessY η) ∈ nmfFeatureConstraint η := ⟨witnessX_nonneg, hYnn, hrowY⟩
  have hbilin : (witnessX, witnessY η) ∈ nmfBilinearConstraint (witnessZ η) := (witnessZ_def η).symm
  have hdiagpos : ∀ k, 0 < witnessDiag k := fun k ↦ by fin_cases k <;> simp [witnessDiag_def]
  have hrow0 : rowNorm (Matrix.diagonal witnessDiag⁻¹ * witnessY η) 0 = η / 2 := by
    rw [rowNorm_diagonal_mul, Pi.inv_apply, witnessDiag_def]; simp [hrowY 0, div_eq_inv_mul]
  have hrow1 : rowNorm (Matrix.diagonal witnessDiag⁻¹ * witnessY η) 1 = η / 3 := by
    rw [rowNorm_diagonal_mul, Pi.inv_apply, witnessDiag_def]; simp [hrowY 1, div_eq_inv_mul]
  have hYne : Matrix.diagonal witnessDiag⁻¹ * witnessY η ≠ witnessY η := fun heq ↦ by
    have h0 := congrArg (fun M ↦ rowNorm M 0) heq
    rw [hrow0, hrowY 0] at h0; linarith
  refine ⟨witnessZ_pos hη, ?_, ?_, ?_, hnmf, ⟨hfeat, hbilin⟩, ?_, hdiagpos,
    by simp [witnessDiag_def], (isNMF_rescale_diagonal_iff hdiagpos).mpr hnmf, hYne, hrow0, hrow1⟩
  · rw [Matrix.det_fin_two]; simp [witnessX_def]; norm_num
  · rw [Matrix.det_fin_two, witnessY_def]; simp [witnessUnitY_def]; ring_nf; positivity
  · rw [witnessZ_det]; positivity
  · exact ⟨(mem_nmfFeatureConstraint_one_nmfRescaleVar_iff hη _).mpr hfeat,
      (mem_nmfBilinearConstraint_nmfRescaleVar_iff hη.ne' _ _).mpr hbilin⟩

private lemma witnessX_ne_zero : witnessX ≠ 0 := fun h ↦ by
  have h00 : witnessX 0 0 = 0 := congrFun (congrFun h 0) 0
  simp [witnessX_def] at h00

/-- The row-normalized NMF feasible set for `witnessZ η` (`0 < η`) is compact. -/
theorem isCompact_nmfFeatureConstraint_inter_nmfBilinearConstraint_witnessZ
    {η : ℝ} (hη : 0 < η) :
    IsCompact (nmfFeatureConstraint (m := Fin 2) (r := Fin 2) (n := Fin 2) η ∩
      nmfBilinearConstraint (witnessZ η)) :=
  isCompact_nmfFeatureConstraint_inter_nmfBilinearConstraint hη (witnessZ η)

open scoped Matrix.Norms.Frobenius in
/-- Without norm normalization, `nmfBilinearConstraint (witnessZ η)` is unbounded for every
`η : ℝ`. -/
theorem not_isBounded_nmfBilinearConstraint_witnessZ (η : ℝ) :
    ¬ Bornology.IsBounded
      (nmfBilinearConstraint (m := Fin 2) (r := Fin 2) (n := Fin 2) (witnessZ η)) :=
  not_isBounded_nmfBilinearConstraint_of_exists (witnessZ_def η).symm (Or.inl witnessX_ne_zero)

/-- Without norm normalization, `nmfBilinearConstraint (witnessZ η)` is not compact for every
`η : ℝ`. -/
theorem not_isCompact_nmfBilinearConstraint_witnessZ (η : ℝ) :
    ¬ IsCompact
      (nmfBilinearConstraint (m := Fin 2) (r := Fin 2) (n := Fin 2) (witnessZ η)) :=
  not_isCompact_nmfBilinearConstraint_of_exists (witnessZ_def η).symm (Or.inl witnessX_ne_zero)

/-- Without norm normalization, `{P | IsNMF (witnessZ η) P.1 P.2}` is not compact for `0 < η`. -/
theorem not_isCompact_isNMF_witnessZ {η : ℝ} (hη : 0 < η) :
    ¬ IsCompact {P : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ |
      IsNMF (witnessZ η) P.1 P.2} :=
  not_isCompact_isNMF_of_exists (nmf_rankTwo_witness hη).2.2.2.2.1 (Or.inl witnessX_ne_zero)

/-- Concrete non-vacuous compliance witness instantiating the small-`η` and large-`η`
non-minimality and quantitative stability bounds on `witnessX` and `witnessUnitY`. -/
theorem nmf_compliance_witness :
    (witnessX, witnessUnitY) ∈ nmfBilinearConstraint (witnessX * witnessUnitY) ∧
      (∀ η : ℝ, IsMinOn (nmfScaledDist η (witnessX, witnessUnitY))
        (nmfBilinearConstraint (witnessX * witnessUnitY)) (witnessX, witnessUnitY)) ∧
      (∀ {η : ℝ}, 0 ≤ η → ∀ {X : Matrix (Fin 2) (Fin 2) ℝ} (Y : Matrix (Fin 2) (Fin 2) ℝ),
        X ≠ witnessX →
        ¬ IsMinOn (nmfScaledDist η (witnessX, witnessUnitY))
          (nmfBilinearConstraint (witnessX * witnessUnitY)) (X, Y)) ∧
      (∀ {η : ℝ}, 0 ≤ η →
        ∀ {P_opt : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ},
          IsMinOn (nmfScaledDist η (witnessX, witnessUnitY))
            (nmfBilinearConstraint (witnessX * witnessUnitY)) P_opt →
          frobNorm (witnessX - P_opt.1) ≤ η * frobNorm (witnessUnitY - witnessUnitY)) ∧
      (∀ {η : ℝ}, 0 < η → ∀ (X : Matrix (Fin 2) (Fin 2) ℝ) {Y : Matrix (Fin 2) (Fin 2) ℝ},
        Y ≠ witnessUnitY →
        ¬ IsMinOn (nmfScaledDist η (witnessX, witnessUnitY))
          (nmfBilinearConstraint (witnessX * witnessUnitY)) (X, Y)) ∧
      (∀ {η : ℝ}, 0 < η →
        ∀ {P_opt : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ},
          IsMinOn (nmfScaledDist η (witnessX, witnessUnitY))
            (nmfBilinearConstraint (witnessX * witnessUnitY)) P_opt →
          frobNorm (witnessUnitY - P_opt.2) ≤ frobNorm (witnessX - witnessX) / η) := by
  refine ⟨rfl, fun η Q _ ↦ ?_, fun hη _ Y hX ↦ ?_, fun hη _ hmin ↦ ?_,
    fun hη X _ hY ↦ ?_, fun hη _ hmin ↦ ?_⟩
  · rw [nmfScaledDist_self]
    exact nmfScaledDist_nonneg η _ Q
  · exact not_isMinOn_nmfBilinearConstraint_of_small_eta hη rfl hX (Or.inl rfl)
  · exact frobNorm_fst_sub_le_of_isMinOn_nmfBilinearConstraint hη rfl hmin
  · exact not_isMinOn_nmfBilinearConstraint_of_large_eta rfl hY (by simpa using hη)
  · exact frobNorm_snd_sub_le_div_of_isMinOn_nmfBilinearConstraint hη rfl hmin

end Witness

end Papers.arxiv_2106_05206
