module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04307.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Causal (Upper-Triangular) piDMD, Pseudoinverse Updates, and RQ Reduction (`arXiv:2112.04307v1`)

This module formalizes causal (upper-triangular) physics-informed dynamic mode decomposition
from Section 4.5 (`causal.tex`) and Appendices D.1–D.2 (`appendices.tex:856-1023`) under
standard Lean axioms:

1. **Upper-triangular (causal) piDMD** (`Eq:triangularMin`–`Eq:triangularSol`): row-wise
   minimum-norm least-squares construction on `Matrix.BlockTriangular A id`, optimality,
   uniqueness of the minimum-norm minimizer, and the triangular determinant
   (`det_of_blockTriangular`) and characteristic polynomial formulas.
2. **Greville / Meyer rank-1 row-prepending pseudoinverse update** (`Ap:triangularUpdate`,
   `Eq:update1`–`Eq:update2`): both the nonzero-projection case (noting the minor prose omission
   of "not" at `appendices.tex:878`) and the zero-projection case (in both block and
   projection-operator forms).
3. **RQ-decomposition reduction** (`Ap:triangularStable`, `Eq:ut3`–`Eq:ut2`): Pythagorean
   reduction for any `Q` with orthonormal rows (`Q * Qᴴ = 1`), equivalence of constrained
   minimizers, upper-triangular truncation (`triu`), and trailing-block row reduction.
4. **Erratum counterexamples and sharp repairs** (`Eq:utCase1`, `Eq:utCase2`, and the diagonal
   eigenvalue formula at `appendices.tex:1020-1021`): explicit counterexamples for the sign typo,
   conjugate typo, singular-subblock breakdown, and outside-row-space breakdown, together with
   necessary-and-sufficient sharp repairs and the full-rank diagonal eigenvalue theorem.
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

public section

/-! ### Part 1: Upper-Triangular (Causal) piDMD -/

/-- Upper-triangular (causal) minimum-norm piDMD matrix: row `i` has entries `j ≥ i` given by
the row-wise minimum-norm least-squares solution against the trailing rows `X_{i:n,:}`, and `0`
for `j < i`. -/
noncomputable def upperTriangularPiDMD {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    (X Y : Matrix (Fin n) m 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if h : i ≤ j then
      rowMinNormSol (Y i) (X.submatrix (fun k : {k : Fin n // i ≤ k} ↦ k.1) id) ⟨j, h⟩
    else 0

/-- Definitional unfolding of `upperTriangularPiDMD`. -/
theorem upperTriangularPiDMD_def {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    (X Y : Matrix (Fin n) m 𝕜) :
    upperTriangularPiDMD X Y =
      Matrix.of fun i j ↦
        if h : i ≤ j then
          rowMinNormSol (Y i) (X.submatrix (fun k : {k : Fin n // i ≤ k} ↦ k.1) id) ⟨j, h⟩
        else 0 := by
  rfl

/-- Upper-triangular entries of `upperTriangularPiDMD`. -/
@[simp]
theorem upperTriangularPiDMD_apply_of_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    (X Y : Matrix (Fin n) m 𝕜) {i j : Fin n} (hij : i ≤ j) :
    upperTriangularPiDMD X Y i j =
      rowMinNormSol (Y i) (X.submatrix (fun k : {k : Fin n // i ≤ k} ↦ k.1) id) ⟨j, hij⟩ := by
  simp [upperTriangularPiDMD, hij]

/-- Strictly lower-triangular entries of `upperTriangularPiDMD` vanish. -/
@[simp]
theorem upperTriangularPiDMD_apply_of_lt {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    (X Y : Matrix (Fin n) m 𝕜) {i j : Fin n} (hji : j < i) :
    upperTriangularPiDMD X Y i j = 0 := by
  simp [upperTriangularPiDMD, not_le.mpr hji]

/-- `upperTriangularPiDMD X Y` is upper triangular (`BlockTriangular id`). -/
theorem upperTriangularPiDMD_blockTriangular {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    (X Y : Matrix (Fin n) m 𝕜) :
    (upperTriangularPiDMD X Y).BlockTriangular id := by
  intro i j hji
  exact upperTriangularPiDMD_apply_of_lt X Y hji

private lemma row_mul_eq_submatrix_vecMul {𝕜 m : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.BlockTriangular id)
    (X : Matrix (Fin n) m 𝕜) (i : Fin n) :
    (A * X) i =
      (fun k : {j : Fin n // i ≤ j} ↦ A i k.1) ᵥ*
        (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id) := by
  ext l
  simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
  have hsub := Finset.sum_subtype (Finset.univ.filter fun j : Fin n ↦ i ≤ j)
    (F := inferInstance) (p := fun j : Fin n ↦ i ≤ j) (fun _ ↦ by simp) (fun j ↦ A i j * X j l)
  rw [← hsub]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hji : j < i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
    exact hj
  rw [hA hji, zero_mul]

private lemma row_norm_sq_eq_submatrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.BlockTriangular id) (i : Fin n) :
    ‖WithLp.toLp 2 (A i)‖ ^ 2 =
      ‖WithLp.toLp 2 (fun k : {j : Fin n // i ≤ j} ↦ A i k.1)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h1 : 0 ≤ ∑ j : Fin n, ‖A i j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ k : {j : Fin n // i ≤ j}, ‖A i k.1‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hsub := Finset.sum_subtype (Finset.univ.filter fun j : Fin n ↦ i ≤ j)
    (F := inferInstance) (p := fun j : Fin n ↦ i ≤ j) (fun _ ↦ by simp) (fun j ↦ ‖A i j‖ ^ 2)
  rw [← hsub]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hji : j < i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
    exact hj
  simp [hA hji]

private lemma upperTriangularPiDMD_row_residual_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    (X Y : Matrix (Fin n) m 𝕜) {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : B.BlockTriangular id) (i : Fin n) :
    ‖WithLp.toLp 2 ((Y - upperTriangularPiDMD X Y * X) i)‖ ≤
      ‖WithLp.toLp 2 ((Y - B * X) i)‖ := by
  have hU := upperTriangularPiDMD_blockTriangular X Y
  have hUrow : (Y - upperTriangularPiDMD X Y * X) i =
      Y i - rowMinNormSol (Y i) (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id) ᵥ*
        (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id) := by
    change Y i - (upperTriangularPiDMD X Y * X) i = _
    rw [row_mul_eq_submatrix_vecMul hU X i]
    congr 1
    congr 1
    ext k
    exact upperTriangularPiDMD_apply_of_le X Y k.2
  have hBrow : (Y - B * X) i =
      Y i - (fun k : {j : Fin n // i ≤ j} ↦ B i k.1) ᵥ*
        (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id) := by
    change Y i - (B * X) i = _
    rw [row_mul_eq_submatrix_vecMul hB X i]
  rw [hUrow, hBrow]
  exact row_norm_sub_vecMul_le (Y i) _ _

/-- `upperTriangularPiDMD X Y` minimizes `‖Y - A * X‖` over all upper-triangular matrices. -/
theorem isPiDMDMin_upperTriangularPiDMD {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    (X Y : Matrix (Fin n) m 𝕜) :
    IsPiDMDMin {A : Matrix (Fin n) (Fin n) 𝕜 | A.BlockTriangular id} X Y
      (upperTriangularPiDMD X Y) := by
  rw [isPiDMDMin_iff]
  refine ⟨upperTriangularPiDMD_blockTriangular X Y, fun B hB ↦ ?_⟩
  have hsq : ‖Y - upperTriangularPiDMD X Y * X‖ ^ 2 ≤ ‖Y - B * X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_rows, frobenius_norm_sq_eq_sum_rows]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := upperTriangularPiDMD_row_residual_le X Y hB i
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [norm_nonneg (Y - upperTriangularPiDMD X Y * X), norm_nonneg (Y - B * X)]

private lemma row_residual_eq_of_isPiDMDMin_blockTriangular {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {n : ℕ} {X Y : Matrix (Fin n) m 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : IsPiDMDMin {A : Matrix (Fin n) (Fin n) 𝕜 | A.BlockTriangular id} X Y B) (i : Fin n) :
    ‖WithLp.toLp 2 ((Y - B * X) i)‖ =
      ‖WithLp.toLp 2 ((Y - upperTriangularPiDMD X Y * X) i)‖ := by
  have hB' := isPiDMDMin_iff.mp hB
  have hUmin := isPiDMDMin_iff.mp (isPiDMDMin_upperTriangularPiDMD X Y)
  have hEq : ‖Y - B * X‖ = ‖Y - upperTriangularPiDMD X Y * X‖ :=
    le_antisymm (hB'.2 _ hUmin.1) (hUmin.2 _ hB'.1)
  have hsum :
      ∑ j : Fin n, ‖WithLp.toLp 2 ((Y - upperTriangularPiDMD X Y * X) j)‖ ^ 2 =
        ∑ j : Fin n, ‖WithLp.toLp 2 ((Y - B * X) j)‖ ^ 2 := by
    rw [← frobenius_norm_sq_eq_sum_rows, ← frobenius_norm_sq_eq_sum_rows, hEq]
  have hterm :
      ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ‖WithLp.toLp 2 ((Y - upperTriangularPiDMD X Y * X) j)‖ ^ 2 ≤
          ‖WithLp.toLp 2 ((Y - B * X) j)‖ ^ 2 := fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (upperTriangularPiDMD_row_residual_le X Y hB'.1 j) 2
  have hsq := (Finset.sum_eq_sum_iff_of_le hterm).mp hsum i (Finset.mem_univ i)
  nlinarith [norm_nonneg (WithLp.toLp 2 ((Y - B * X) i)),
    norm_nonneg (WithLp.toLp 2 ((Y - upperTriangularPiDMD X Y * X) i))]

private lemma upperTriangularPiDMD_row_norm_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    {X Y : Matrix (Fin n) m 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : IsPiDMDMin {A : Matrix (Fin n) (Fin n) 𝕜 | A.BlockTriangular id} X Y B) (i : Fin n) :
    ‖WithLp.toLp 2 (upperTriangularPiDMD X Y i)‖ ≤ ‖WithLp.toLp 2 (B i)‖ := by
  have hB' := isPiDMDMin_iff.mp hB
  have hU := upperTriangularPiDMD_blockTriangular X Y
  have hrowEq := row_residual_eq_of_isPiDMDMin_blockTriangular hB i
  have hmin : ∀ b : {j : Fin n // i ≤ j} → 𝕜,
      ‖WithLp.toLp 2 (Y i - (fun k : {j : Fin n // i ≤ j} ↦ B i k.1) ᵥ*
        (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id))‖ ≤
      ‖WithLp.toLp 2 (Y i - b ᵥ* (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id))‖ := by
    intro b
    have hBrow : (Y - B * X) i =
        Y i - (fun k : {j : Fin n // i ≤ j} ↦ B i k.1) ᵥ*
          (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id) := by
      change Y i - (B * X) i = _
      rw [row_mul_eq_submatrix_vecMul hB'.1 X i]
    have hUrow : (Y - upperTriangularPiDMD X Y * X) i =
        Y i - rowMinNormSol (Y i) (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id) ᵥ*
          (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id) := by
      change Y i - (upperTriangularPiDMD X Y * X) i = _
      rw [row_mul_eq_submatrix_vecMul hU X i]
      congr 1; congr 1; ext k; exact upperTriangularPiDMD_apply_of_le X Y k.2
    rw [← hBrow, hrowEq, hUrow]
    exact row_norm_sub_vecMul_le (Y i) _ b
  have hle := row_norm_minNormSol_le_of_le hmin
  have hUsq := row_norm_sq_eq_submatrix hU i
  have hBsq := row_norm_sq_eq_submatrix hB'.1 i
  have hUfun : (fun k : {j : Fin n // i ≤ j} ↦ upperTriangularPiDMD X Y i k.1) =
      rowMinNormSol (Y i) (X.submatrix (fun k : {j : Fin n // i ≤ j} ↦ k.1) id) := by
    ext k
    exact upperTriangularPiDMD_apply_of_le X Y k.2
  rw [hUfun] at hUsq
  have hsq : ‖WithLp.toLp 2 (upperTriangularPiDMD X Y i)‖ ^ 2 ≤ ‖WithLp.toLp 2 (B i)‖ ^ 2 := by
    rw [hUsq, hBsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  nlinarith [norm_nonneg (WithLp.toLp 2 (upperTriangularPiDMD X Y i)),
    norm_nonneg (WithLp.toLp 2 (B i))]

/-- `upperTriangularPiDMD X Y` is a minimum-Frobenius-norm minimizer for the upper-triangular
(causal) piDMD problem. -/
theorem isMinNormPiDMDMin_upperTriangularPiDMD {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {n : ℕ}
    (X Y : Matrix (Fin n) m 𝕜) :
    IsMinNormPiDMDMin {A : Matrix (Fin n) (Fin n) 𝕜 | A.BlockTriangular id} X Y
      (upperTriangularPiDMD X Y) := by
  rw [isMinNormPiDMDMin_iff]
  refine ⟨isPiDMDMin_upperTriangularPiDMD X Y, fun B hB ↦ ?_⟩
  have hsq : ‖upperTriangularPiDMD X Y‖ ^ 2 ≤ ‖B‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_rows, frobenius_norm_sq_eq_sum_rows]
    exact Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (upperTriangularPiDMD_row_norm_le hB i) 2
  nlinarith [norm_nonneg (upperTriangularPiDMD X Y), norm_nonneg B]

/-- `upperTriangularPiDMD X Y` is the **unique** minimum-Frobenius-norm minimizer for the
upper-triangular (causal) piDMD problem. -/
theorem existsUnique_isMinNormPiDMDMin_blockTriangular {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {n : ℕ} (X Y : Matrix (Fin n) m 𝕜) :
    ∃! A : Matrix (Fin n) (Fin n) 𝕜,
      IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.BlockTriangular id} X Y A := by
  refine ⟨upperTriangularPiDMD X Y, isMinNormPiDMDMin_upperTriangularPiDMD X Y, fun A hA ↦ ?_⟩
  have hA' := isMinNormPiDMDMin_iff.mp hA
  have hA1 := isPiDMDMin_iff.mp hA'.1
  have hUmin := isMinNormPiDMDMin_iff.mp (isMinNormPiDMDMin_upperTriangularPiDMD X Y)
  have hnormEq : ‖A‖ = ‖upperTriangularPiDMD X Y‖ :=
    le_antisymm (hA'.2 _ hUmin.1) (hUmin.2 _ hA'.1)
  have hsum :
      ∑ i : Fin n, ‖WithLp.toLp 2 (upperTriangularPiDMD X Y i)‖ ^ 2 =
        ∑ i : Fin n, ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
    rw [← frobenius_norm_sq_eq_sum_rows, ← frobenius_norm_sq_eq_sum_rows, hnormEq]
  have hterm :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ‖WithLp.toLp 2 (upperTriangularPiDMD X Y i)‖ ^ 2 ≤
          ‖WithLp.toLp 2 (A i)‖ ^ 2 := fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (upperTriangularPiDMD_row_norm_le hA'.1 i) 2
  ext i j
  by_cases hij : i ≤ j
  · let Xi := X.submatrix (fun k : {l : Fin n // i ≤ l} ↦ k.1) id
    let aSub : {l : Fin n // i ≤ l} → 𝕜 := fun k ↦ A i k.1
    have hrowEq := row_residual_eq_of_isPiDMDMin_blockTriangular hA'.1 i
    have hArow : (Y - A * X) i = Y i - aSub ᵥ* Xi := by
      change Y i - (A * X) i = _
      rw [row_mul_eq_submatrix_vecMul hA1.1 X i]
    have hUrow : (Y - upperTriangularPiDMD X Y * X) i = Y i - rowMinNormSol (Y i) Xi ᵥ* Xi := by
      change Y i - (upperTriangularPiDMD X Y * X) i = _
      rw [row_mul_eq_submatrix_vecMul (upperTriangularPiDMD_blockTriangular X Y) X i]
      congr 1; congr 1; ext k; exact upperTriangularPiDMD_apply_of_le X Y k.2
    rw [hArow, hUrow] at hrowEq
    have hpyth := row_norm_sq_sub_vecMul_eq_pinv (Y i) Xi aSub
    rw [hrowEq] at hpyth
    have hz : ‖WithLp.toLp 2 ((rowMinNormSol (Y i) Xi - aSub) ᵥ* Xi)‖ = 0 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ((rowMinNormSol (Y i) Xi - aSub) ᵥ* Xi))]
    have hsub : (rowMinNormSol (Y i) Xi - aSub) ᵥ* Xi = 0 := by
      have h0 := norm_eq_zero.mp hz
      ext l
      exact congrArg (fun v : EuclideanSpace 𝕜 m ↦ v.ofLp l) h0
    have hAX : Matrix.replicateRow (Fin 1) aSub * Xi =
        (Matrix.replicateRow (Fin 1) (Y i) * Xi.pinv) * Xi := by
      ext r l
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      have hl := congrFun hsub l
      simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero] at hl
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, rowMinNormSol_def] at hl ⊢
      exact hl.symm
    have hrowNormSq := (Finset.sum_eq_sum_iff_of_le hterm).mp hsum i (Finset.mem_univ i)
    have hUsq := row_norm_sq_eq_submatrix (upperTriangularPiDMD_blockTriangular X Y) i
    have hAsq := row_norm_sq_eq_submatrix hA1.1 i
    have hUfun : (fun k : {l : Fin n // i ≤ l} ↦ upperTriangularPiDMD X Y i k.1) =
        rowMinNormSol (Y i) Xi := by
      ext k
      exact upperTriangularPiDMD_apply_of_le X Y k.2
    rw [hUfun] at hUsq
    have hsubNorm : ‖WithLp.toLp 2 aSub‖ = ‖WithLp.toLp 2 (rowMinNormSol (Y i) Xi)‖ := by
      nlinarith [hrowNormSq, hUsq, hAsq, norm_nonneg (WithLp.toLp 2 aSub),
        norm_nonneg (WithLp.toLp 2 (rowMinNormSol (Y i) Xi))]
    have hmatNorm : ‖Matrix.replicateRow (Fin 1) aSub‖ =
        ‖Matrix.replicateRow (Fin 1) (Y i) * Xi.pinv‖ := by
      have hrowS : Matrix.replicateRow (Fin 1) (Y i) * Xi.pinv =
          Matrix.replicateRow (Fin 1) (rowMinNormSol (Y i) Xi) := by
        ext r l
        have hr : r = 0 := Subsingleton.elim r 0
        subst hr
        simp only [Matrix.replicateRow_apply, rowMinNormSol_def]
      rw [hrowS, frobenius_norm_replicateRow, frobenius_norm_replicateRow, hsubNorm]
    have hmatEq := eq_mul_pinv_of_mul_eq_of_norm_eq hAX hmatNorm
    have hentry := congrArg (fun M : Matrix (Fin 1) {l : Fin n // i ≤ l} 𝕜 ↦ M 0 ⟨j, hij⟩) hmatEq
    simpa [aSub, Xi, rowMinNormSol_def, upperTriangularPiDMD_apply_of_le X Y hij] using hentry
  · have hji : j < i := not_le.mp hij
    rw [hA1.1 hji, upperTriangularPiDMD_apply_of_lt X Y hji]

/-- Determinant of an upper-triangular matrix equals the product of its diagonal entries. -/
theorem det_of_blockTriangular {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.BlockTriangular id) :
    A.det = ∏ i : Fin n, A i i :=
  Matrix.det_of_isUpperTriangular hA

/-- Characteristic polynomial of an upper-triangular matrix factors over its diagonal entries. -/
theorem charpoly_of_blockTriangular {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.BlockTriangular id) :
    A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (A i i)) := by
  rw [Matrix.charpoly]
  have htri : (Matrix.charmatrix A).BlockTriangular id := by
    intro i j hji
    have hij : i ≠ j := ne_of_gt hji
    simp [Matrix.charmatrix, Matrix.scalar_apply, hij, hA hji]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Matrix.charmatrix, Matrix.scalar_apply]

/-- Over a field, the roots of the characteristic polynomial of an upper-triangular matrix are
precisely its diagonal entries. -/
theorem isRoot_charpoly_iff_exists_diag_eq {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.BlockTriangular id) (μ : K) :
    A.charpoly.IsRoot μ ↔ ∃ i : Fin n, A i i = μ := by
  rw [charpoly_of_blockTriangular hA, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-! ### Part 2: Greville / Meyer Rank-1 Row-Prepending Pseudoinverse Update -/

private lemma row_mul_conjTranspose_eq_norm_sq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (v : Matrix (Fin 1) m 𝕜) :
    (v * vᴴ) 0 0 = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
  rw [frobenius_norm_sq_eq_sum]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, RCLike.star_def, RCLike.mul_conj, map_sum, map_pow, RCLike.ofReal_alg]

private lemma row_mul_conjTranspose_eq_smul_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (v : Matrix (Fin 1) m 𝕜) :
    v * vᴴ = ((‖v‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  simpa using row_mul_conjTranspose_eq_norm_sq v

/-- Exact formula for the Moore–Penrose pseudoinverse of a `1 × m` row matrix:
`v.pinv = (‖v‖ ^ 2)⁻¹ • vᴴ` (valid for all `v`, including `v = 0`). -/
theorem pinv_row_eq_inv_norm_sq_smul_conjTranspose {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (v : Matrix (Fin 1) m 𝕜) :
    v.pinv = (((‖v‖ ^ 2 : ℝ) : 𝕜)⁻¹) • vᴴ := by
  by_cases hv : v = 0
  · subst hv
    simp [Matrix.pinv_zero]
  · have hnorm : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv
    have hs : ((‖v‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 hnorm
    have hvv : v * vᴴ = ((‖v‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) :=
      row_mul_conjTranspose_eq_smul_one v
    have hvG : v * ((((‖v‖ ^ 2 : ℝ) : 𝕜)⁻¹) • vᴴ) = 1 := by
      rw [Matrix.mul_smul, hvv, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hvG, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hvG, Matrix.mul_one]
    · rw [hvG]
      exact Matrix.isHermitian_one
    · rw [Matrix.IsHermitian, Matrix.smul_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      congr 1
      simp [RCLike.star_def]

/-- Greville / Meyer rank-1 row-prepending pseudoinverse update, nonzero-projection case:
if `cRow := xRow * (1 - M.pinv * M) ≠ 0`, then prepending `xRow` above `M` yields
`(fromRows xRow M).pinv = fromCols cRow.pinv (M.pinv - cRow.pinv * (xRow * M.pinv))`.
Note: the source paper contains a minor prose typo omitting "not" while writing the condition
`‖cRow‖ ≠ 0`. -/
theorem pinv_fromRows_of_proj_ne_zero {𝕜 k m : Type*} [RCLike 𝕜]
    [Fintype k] [Fintype m] [DecidableEq m]
    (xRow : Matrix (Fin 1) m 𝕜) (M : Matrix k m 𝕜)
    (hc : xRow * (1 - M.pinv * M) ≠ 0) :
    (Matrix.fromRows xRow M).pinv =
      Matrix.fromCols (xRow * (1 - M.pinv * M)).pinv
        (M.pinv - (xRow * (1 - M.pinv * M)).pinv * (xRow * M.pinv)) := by
  set cRow : Matrix (Fin 1) m 𝕜 := xRow * (1 - M.pinv * M)
  set bCol : Matrix m (Fin 1) 𝕜 := cRow.pinv
  set G : Matrix m (Fin 1 ⊕ k) 𝕜 := Matrix.fromCols bCol (M.pinv - bCol * (xRow * M.pinv))
  have hb_formula : bCol = (((‖cRow‖ ^ 2 : ℝ) : 𝕜)⁻¹) • cRowᴴ :=
    pinv_row_eq_inv_norm_sq_smul_conjTranspose cRow
  have hnorm : ((‖cRow‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hc_mul_b : cRow * bCol = 1 := by
    rw [hb_formula, Matrix.mul_smul, row_mul_conjTranspose_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hnorm, one_smul]
  have hMb : M * bCol = 0 := by
    rw [hb_formula, Matrix.mul_smul]
    have hMc : M * cRowᴴ = 0 := by
      have hHerm : (1 - M.pinv * M)ᴴ = 1 - M.pinv * M := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, M.isHermitian_pinv_mul.eq]
      calc
        M * cRowᴴ = M * ((1 - M.pinv * M)ᴴ * xRowᴴ) := by
          simp only [cRow, Matrix.conjTranspose_mul]
        _ = (M * (1 - M.pinv * M)) * xRowᴴ := by rw [hHerm, Matrix.mul_assoc]
        _ = (M - M * M.pinv * M) * xRowᴴ := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
    rw [hMc, smul_zero]
  have hxb : xRow * bCol = 1 := by
    have hsub : xRow * bCol - xRow * M.pinv * (M * bCol) = cRow * bCol := by
      simp only [cRow, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hMb, Matrix.mul_zero, sub_zero] at hsub
    rw [hsub, hc_mul_b]
  have hAG : Matrix.fromRows xRow M * G = Matrix.fromBlocks 1 0 0 (M * M.pinv) := by
    rw [Matrix.fromRows_mul_fromCols]
    congr 1
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc xRow bCol, hxb, Matrix.one_mul, sub_self]
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc M bCol, hMb, Matrix.zero_mul, sub_zero]
  have hGA : G * Matrix.fromRows xRow M = bCol * cRow + M.pinv * M := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.sub_mul]
    simp only [cRow, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, Matrix.fromBlocks_mul_fromRows]
    simp [Matrix.mul_pinv_mul_self]
  · rw [Matrix.mul_assoc, hAG, Matrix.fromCols_mul_fromBlocks]
    have hM3 : M.pinv * (M * M.pinv) = M.pinv := by
      rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.sub_mul,
      Matrix.mul_assoc, hM3]
    rfl
  · simp only [hAG, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, M.isHermitian_mul_pinv.eq]
  · rw [hGA]
    exact cRow.isHermitian_pinv_mul.add M.isHermitian_pinv_mul

/-- Greville / Meyer rank-1 row-prepending pseudoinverse update, zero-projection case (block form):
if `xRow * (1 - M.pinv * M) = 0`, then setting `hRow = xRow * M.pinv`,
`α = 1 + (hRow * hRowᴴ) 0 0`, and `bCol = α⁻¹ • (M.pinv * hRowᴴ)`, we have
`(fromRows xRow M).pinv = fromCols bCol (M.pinv - bCol * hRow)`. -/
theorem pinv_fromRows_of_proj_eq_zero {𝕜 k m : Type*} [RCLike 𝕜]
    [Fintype k] [Fintype m] [DecidableEq m]
    (xRow : Matrix (Fin 1) m 𝕜) (M : Matrix k m 𝕜)
    (hc : xRow * (1 - M.pinv * M) = 0) :
    let hRow : Matrix (Fin 1) k 𝕜 := xRow * M.pinv
    let α : 𝕜 := 1 + (hRow * hRowᴴ) 0 0
    let bCol : Matrix m (Fin 1) 𝕜 := α⁻¹ • (M.pinv * hRowᴴ)
    (Matrix.fromRows xRow M).pinv = Matrix.fromCols bCol (M.pinv - bCol * hRow) := by
  intro hRow α bCol
  set G : Matrix m (Fin 1 ⊕ k) 𝕜 := Matrix.fromCols bCol (M.pinv - bCol * hRow)
  have hx : xRow = hRow * M := by
    have h0 : xRow - xRow * (M.pinv * M) = 0 := by
      simpa [Matrix.mul_sub, Matrix.mul_one] using hc
    simpa [hRow, Matrix.mul_assoc] using (sub_eq_zero.mp h0)
  have hα_eq : α = ((1 + ‖hRow‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [α, row_mul_conjTranspose_eq_norm_sq, map_add, map_one]
  have hα_pos : (0 : ℝ) < 1 + ‖hRow‖ ^ 2 := by positivity
  have hα_ne : α ≠ 0 := by
    rw [hα_eq]
    exact_mod_cast hα_pos.ne'
  have hα_star : star α = α := by
    rw [hα_eq, RCLike.star_def, RCLike.conj_ofReal]
  have hhh : hRow * hRowᴴ = (α - 1) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
    rw [row_mul_conjTranspose_eq_smul_one, hα_eq]
    congr 1
    simp
  have hMpinv_hRowH : M * (M.pinv * hRowᴴ) = hRowᴴ := by
    calc
      M * (M.pinv * hRowᴴ) = (M * M.pinv) * (M.pinvᴴ * xRowᴴ) := by
        simp only [hRow, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((M * M.pinv)ᴴ * M.pinvᴴ) * xRowᴴ := by
        simp only [M.isHermitian_mul_pinv.eq, Matrix.mul_assoc]
      _ = (M.pinv * (M * M.pinv))ᴴ * xRowᴴ := by rw [← Matrix.conjTranspose_mul]
      _ = M.pinvᴴ * xRowᴴ := by rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
      _ = hRowᴴ := by simp only [hRow, Matrix.conjTranspose_mul]
  have hMb : M * bCol = α⁻¹ • hRowᴴ := by
    rw [Matrix.mul_smul, hMpinv_hRowH]
  have hxb : xRow * bCol = (1 - α⁻¹) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
    calc
      xRow * bCol = hRow * (M * bCol) := by rw [hx, Matrix.mul_assoc]
      _ = α⁻¹ • (hRow * hRowᴴ) := by rw [hMb, Matrix.mul_smul]
      _ = (α⁻¹ * (α - 1)) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by rw [hhh, smul_smul]
      _ = (1 - α⁻¹) • (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
        congr 1
        field_simp [hα_ne]
  have hGA : G * Matrix.fromRows xRow M = M.pinv * M := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.sub_mul, hx, Matrix.mul_assoc bCol hRow M]
    abel
  have hAG : Matrix.fromRows xRow M * G =
      Matrix.fromBlocks ((1 - α⁻¹) • 1) (α⁻¹ • hRow) (α⁻¹ • hRowᴴ)
        (M * M.pinv - α⁻¹ • (hRowᴴ * hRow)) := by
    rw [Matrix.fromRows_mul_fromCols]
    congr 1
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc xRow bCol, hxb, Matrix.smul_mul, Matrix.one_mul,
        sub_smul, one_smul]
      change hRow - (hRow - α⁻¹ • hRow) = α⁻¹ • hRow
      abel
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc M bCol, hMb, Matrix.smul_mul]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hGA, Matrix.fromRows_mul, ← Matrix.mul_assoc M,
      Matrix.mul_pinv_mul_self]
    congr 1
    rw [hx, Matrix.mul_assoc, ← Matrix.mul_assoc M, Matrix.mul_pinv_mul_self]
  · rw [hGA, Matrix.mul_fromCols]
    have hMpinvMb : M.pinv * M * bCol = bCol := by
      calc
        M.pinv * M * bCol = M.pinv * (M * bCol) := by rw [Matrix.mul_assoc]
        _ = M.pinv * (α⁻¹ • hRowᴴ) := by rw [hMb]
        _ = bCol := by rw [Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_sub, Matrix.pinv_mul_self_mul_pinv, ← Matrix.mul_assoc (M.pinv * M) bCol,
      hMpinvMb]
  · rw [hAG, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub, M.isHermitian_mul_pinv.eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul hRowᴴ hRow,
      Matrix.conjTranspose_conjTranspose]
    have hα_inv_star : star α⁻¹ = α⁻¹ := by rw [star_inv₀, hα_star]
    have h1_star : star (1 - α⁻¹) = 1 - α⁻¹ := by rw [star_sub, star_one, hα_inv_star]
    rw [h1_star, hα_inv_star]
  · rw [hGA]
    exact M.isHermitian_pinv_mul

/-- Equivalence of the zero-projection rank-1 update with the projection-operator form
`fromCols 0 M.pinv * (1 - v.pinv * v)` where `v = fromCols 1 (-(xRow * M.pinv))`. -/
theorem pinv_fromRows_of_proj_eq_zero_proj_form {𝕜 k m : Type*} [RCLike 𝕜]
    [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    (xRow : Matrix (Fin 1) m 𝕜) (M : Matrix k m 𝕜)
    (hc : xRow * (1 - M.pinv * M) = 0) :
    let v : Matrix (Fin 1) (Fin 1 ⊕ k) 𝕜 := Matrix.fromCols 1 (-(xRow * M.pinv))
    (Matrix.fromRows xRow M).pinv =
      Matrix.fromCols (0 : Matrix m (Fin 1) 𝕜) M.pinv * (1 - v.pinv * v) := by
  intro v
  set hRow : Matrix (Fin 1) k 𝕜 := xRow * M.pinv
  set α : 𝕜 := 1 + (hRow * hRowᴴ) 0 0
  set bCol : Matrix m (Fin 1) 𝕜 := α⁻¹ • (M.pinv * hRowᴴ)
  rw [pinv_fromRows_of_proj_eq_zero xRow M hc]
  change Matrix.fromCols bCol (M.pinv - bCol * hRow) = _
  have hv_norm : ((‖v‖ ^ 2 : ℝ) : 𝕜) = α := by
    rw [← row_mul_conjTranspose_eq_norm_sq]
    have hvv : v * vᴴ = 1 + hRow * hRowᴴ := by
      simp only [v, hRow, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
        Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_one, Matrix.mul_one,
        Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hvv]
    simp [α]
  have hv_pinv : v.pinv = α⁻¹ • Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) 𝕜) (-hRowᴴ) := by
    rw [pinv_row_eq_inv_norm_sq_smul_conjTranspose, hv_norm]
    simp only [v, hRow, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_neg]
  have hMv : Matrix.fromCols (0 : Matrix m (Fin 1) 𝕜) M.pinv * v.pinv = -bCol := by
    rw [hv_pinv, Matrix.mul_smul, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add,
      Matrix.mul_neg, smul_neg]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc _ v.pinv v, hMv, Matrix.neg_mul,
    sub_neg_eq_add]
  have hbv : bCol * v = Matrix.fromCols bCol (-(bCol * hRow)) := by
    simp only [v, hRow, Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_neg]
  rw [hbv]
  ext i (j | j)
  · simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]

/-! ### Part 3: RQ-Decomposition Reduction -/

/-- Right multiplication by a matrix `Q` with orthonormal rows (`Q * Qᴴ = 1`) preserves the
squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_orthonormal_rows {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [DecidableEq n] [Fintype m]
    (B : Matrix l n 𝕜) {Q : Matrix n m 𝕜} (hQ : Q * Qᴴ = 1) :
    ‖B * Q‖ ^ 2 = ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace,
    Matrix.trace_mul_comm (B * Q)ᴴ, Matrix.trace_mul_comm Bᴴ, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᴴ Bᴴ, hQ, Matrix.one_mul]

/-- Exact Pythagorean RQ reduction: if `Q * Qᴴ = 1`, then for any `A` and `R`,
`‖Y - A * (R * Q)‖ ^ 2 = ‖Y * Qᴴ - A * R‖ ^ 2 + ‖Y * (1 - Qᴴ * Q)‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_mul_rq {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Y : Matrix l m 𝕜) (A : Matrix l n 𝕜) (R : Matrix n n 𝕜)
    {Q : Matrix n m 𝕜} (hQ : Q * Qᴴ = 1) :
    ‖Y - A * (R * Q)‖ ^ 2 = ‖Y * Qᴴ - A * R‖ ^ 2 + ‖Y * (1 - Qᴴ * Q)‖ ^ 2 := by
  have hsplit : Y - A * (R * Q) = (Y * Qᴴ - A * R) * Q + Y * (1 - Qᴴ * Q) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  rw [hsplit, frobenius_norm_sq_add, frobenius_norm_sq_mul_orthonormal_rows _ hQ]
  suffices horth : (((Y * Qᴴ - A * R) * Q)ᴴ * (Y * (1 - Qᴴ * Q))).trace = 0 by
    rw [horth]
    simp
  rw [Matrix.trace_mul_comm]
  have hzero : (1 - Qᴴ * Q) * Qᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, sub_self]
  have hprod : (Y * (1 - Qᴴ * Q)) * ((Y * Qᴴ - A * R) * Q)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Qᴴ * Q) Qᴴ,
      hzero, Matrix.zero_mul, Matrix.mul_zero]
  rw [hprod, Matrix.trace_zero]

/-- Equivalent difference form of the Pythagorean RQ reduction:
`‖Y - A * (R * Q)‖ ^ 2 = ‖Y‖ ^ 2 - ‖Y * Qᴴ‖ ^ 2 + ‖Y * Qᴴ - A * R‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_mul_rq_eq_sub {𝕜 l n m : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [DecidableEq n] [Fintype m]
    (Y : Matrix l m 𝕜) (A : Matrix l n 𝕜) (R : Matrix n n 𝕜)
    {Q : Matrix n m 𝕜} (hQ : Q * Qᴴ = 1) :
    ‖Y - A * (R * Q)‖ ^ 2 = ‖Y‖ ^ 2 - ‖Y * Qᴴ‖ ^ 2 + ‖Y * Qᴴ - A * R‖ ^ 2 := by
  classical
  have h0 := frobenius_norm_sq_sub_mul_rq Y 0 R hQ
  simp only [Matrix.zero_mul, sub_zero] at h0
  have hA := frobenius_norm_sq_sub_mul_rq Y A R hQ
  linarith

/-- Equivalence of piDMD minimizers under an RQ factorization `X = R * Q` with `Q * Qᴴ = 1`. -/
theorem isPiDMDMin_rq_iff {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {M : Set (Matrix n n 𝕜)} {R : Matrix n n 𝕜} {Q Y : Matrix n m 𝕜}
    (hQ : Q * Qᴴ = 1) {A : Matrix n n 𝕜} :
    IsPiDMDMin M (R * Q) Y A ↔ IsPiDMDMin M R (Y * Qᴴ) A := by
  classical
  simp only [isPiDMDMin_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun B _ ↦ ?_
  have hA := frobenius_norm_sq_sub_mul_rq Y A R hQ
  have hB := frobenius_norm_sq_sub_mul_rq Y B R hQ
  constructor
  · intro hle
    have hsq : ‖Y - A * (R * Q)‖ ^ 2 ≤ ‖Y - B * (R * Q)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [norm_nonneg (Y * Qᴴ - A * R), norm_nonneg (Y * Qᴴ - B * R)]
  · intro hle
    have hsq : ‖Y * Qᴴ - A * R‖ ^ 2 ≤ ‖Y * Qᴴ - B * R‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [norm_nonneg (Y - A * (R * Q)), norm_nonneg (Y - B * (R * Q))]

/-- Equivalence of minimum-norm piDMD minimizers under an RQ factorization `X = R * Q` with
`Q * Qᴴ = 1`. -/
theorem isMinNormPiDMDMin_rq_iff {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {M : Set (Matrix n n 𝕜)} {R : Matrix n n 𝕜} {Q Y : Matrix n m 𝕜}
    (hQ : Q * Qᴴ = 1) {A : Matrix n n 𝕜} :
    IsMinNormPiDMDMin M (R * Q) Y A ↔ IsMinNormPiDMDMin M R (Y * Qᴴ) A := by
  simp only [isMinNormPiDMDMin_iff, isPiDMDMin_rq_iff hQ]

/-- Under `X = R * Q` with `Q * Qᴴ = 1`, the causal piDMD solution reduces directly to
`upperTriangularPiDMD R (Y * Qᴴ)`. -/
theorem upperTriangularPiDMD_rq_eq {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] {n : ℕ}
    (R : Matrix (Fin n) (Fin n) 𝕜) {Q Y : Matrix (Fin n) m 𝕜} (hQ : Q * Qᴴ = 1) :
    upperTriangularPiDMD (R * Q) Y = upperTriangularPiDMD R (Y * Qᴴ) := by
  have h1 : IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.BlockTriangular id} R (Y * Qᴴ)
      (upperTriangularPiDMD (R * Q) Y) :=
    (isMinNormPiDMDMin_rq_iff hQ).mp (isMinNormPiDMDMin_upperTriangularPiDMD (R * Q) Y)
  have h2 := isMinNormPiDMDMin_upperTriangularPiDMD R (Y * Qᴴ)
  exact (existsUnique_isMinNormPiDMDMin_blockTriangular R (Y * Qᴴ)).unique h1 h2

/-- Upper-triangular part of a square matrix (`triu` in matrix notation). -/
def triu {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≤ j then M i j else 0

/-- Definitional unfolding of `triu`. -/
theorem triu_def {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    triu M = Matrix.of fun i j ↦ if i ≤ j then M i j else 0 := by
  rfl

/-- Upper-triangular entries of `triu M`. -/
@[simp]
theorem triu_apply_of_le {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    {i j : Fin n} (hij : i ≤ j) : triu M i j = M i j := by
  simp [triu, hij]

/-- Strictly lower-triangular entries of `triu M` vanish. -/
@[simp]
theorem triu_apply_of_lt {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    {i j : Fin n} (hji : j < i) : triu M i j = 0 := by
  simp [triu, not_le.mpr hji]

/-- `triu M` is upper triangular. -/
theorem triu_blockTriangular {R : Type*} [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (triu M).BlockTriangular id := by
  intro i j hji
  exact triu_apply_of_lt M hji

/-- Orthogonal splitting of `‖Z - C‖ ^ 2` when `C` is upper triangular: the strictly lower
part of `Z` decouples from `triu Z - C`. -/
theorem frobenius_norm_sq_sub_eq_triu {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) 𝕜) {C : Matrix (Fin n) (Fin n) 𝕜} (hC : C.BlockTriangular id) :
    ‖Z - C‖ ^ 2 = ‖triu Z - C‖ ^ 2 + ‖Z - triu Z‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i ≤ j
  · simp [triu_apply_of_le Z hij]
  · have hji : j < i := not_le.mp hij
    simp [triu_apply_of_lt Z hji, hC hji]

/-- When `R` is upper triangular, replacing `Y * Qᴴ` by its upper-triangular part `triu (Y * Qᴴ)`
preserves the set of upper-triangular piDMD minimizers. -/
theorem isPiDMDMin_triu_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {R Z : Matrix (Fin n) (Fin n) 𝕜} (hR : R.BlockTriangular id) {A : Matrix (Fin n) (Fin n) 𝕜} :
    IsPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.BlockTriangular id} R Z A ↔
      IsPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.BlockTriangular id} R (triu Z) A := by
  simp only [isPiDMDMin_iff]
  refine and_congr_right fun hA ↦ forall₂_congr fun B hB ↦ ?_
  have h1 := frobenius_norm_sq_sub_eq_triu Z (hA.mul hR)
  have h2 := frobenius_norm_sq_sub_eq_triu Z (hB.mul hR)
  constructor
  · intro hle
    have hsq : ‖Z - A * R‖ ^ 2 ≤ ‖Z - B * R‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [norm_nonneg (triu Z - A * R), norm_nonneg (triu Z - B * R)]
  · intro hle
    have hsq : ‖triu Z - A * R‖ ^ 2 ≤ ‖triu Z - B * R‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [norm_nonneg (Z - A * R), norm_nonneg (Z - B * R)]

/-- Trailing-block reduction for upper-triangular `R` and orthonormal-row `Q` (`Q * Qᴴ = 1`):
row `i` of `upperTriangularPiDMD (R * Q) Y` depends only on the trailing `(n - i) × (n - i)`
block `R_i` of `R` and the trailing slice `(Y * Qᴴ)_{i, i:n}`. -/
theorem upperTriangularPiDMD_rq_apply_of_le {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) 𝕜} (hR : R.BlockTriangular id)
    {Q Y : Matrix (Fin n) m 𝕜} (hQ : Q * Qᴴ = 1) {i j : Fin n} (hij : i ≤ j) :
    upperTriangularPiDMD (R * Q) Y i j =
      rowMinNormSol (fun k : {l : Fin n // i ≤ l} ↦ (Y * Qᴴ) i k.1)
        (R.submatrix (fun k : {l : Fin n // i ≤ l} ↦ k.1) (fun k : {l : Fin n // i ≤ l} ↦ k.1))
        ⟨j, hij⟩ := by
  rw [upperTriangularPiDMD_rq_eq R hQ, upperTriangularPiDMD_apply_of_le R (Y * Qᴴ) hij]
  let Bfull : Matrix {l : Fin n // i ≤ l} (Fin n) 𝕜 :=
    R.submatrix (fun k : {l : Fin n // i ≤ l} ↦ k.1) id
  let Rsub : Matrix {l : Fin n // i ≤ l} {l : Fin n // i ≤ l} 𝕜 :=
    R.submatrix (fun k : {l : Fin n // i ≤ l} ↦ k.1) (fun k : {l : Fin n // i ≤ l} ↦ k.1)
  let yFull : Fin n → 𝕜 := (Y * Qᴴ) i
  let ySub : {l : Fin n // i ≤ l} → 𝕜 := fun k ↦ (Y * Qᴴ) i k.1
  have hsplit : ∀ a : {l : Fin n // i ≤ l} → 𝕜,
      ‖WithLp.toLp 2 (yFull - a ᵥ* Bfull)‖ ^ 2 =
        ‖WithLp.toLp 2 (ySub - a ᵥ* Rsub)‖ ^ 2 +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < i), ‖yFull l‖ ^ 2 := by
    intro a
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hnn1 : 0 ≤ ∑ l : Fin n, ‖(yFull - a ᵥ* Bfull) l‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ k : {l : Fin n // i ≤ l}, ‖(ySub - a ᵥ* Rsub) k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ i ≤ l)]
    congr 1
    · have hsub := Finset.sum_subtype (F := inferInstance)
        (Finset.univ.filter fun l : Fin n ↦ i ≤ l)
        (p := fun l : Fin n ↦ i ≤ l) (fun _ ↦ by simp) (fun l ↦ ‖(yFull - a ᵥ* Bfull) l‖ ^ 2)
      rw [hsub]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rfl
    · have hfilt : (Finset.univ.filter fun l : Fin n ↦ ¬i ≤ l) =
          Finset.univ.filter fun l : Fin n ↦ l < i := by
        ext l
        simp [not_le]
      rw [hfilt]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hli : l < i := (Finset.mem_filter.mp hl).2
      have hzero : (a ᵥ* Bfull) l = 0 := by
        simp only [Matrix.vecMul, dotProduct, Bfull, Matrix.submatrix_apply, id_eq]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hR (lt_of_lt_of_le hli k.2), mul_zero]
      simp [hzero]
  have hminSub : ∀ b : {l : Fin n // i ≤ l} → 𝕜,
      ‖WithLp.toLp 2 (ySub - rowMinNormSol yFull Bfull ᵥ* Rsub)‖ ≤
        ‖WithLp.toLp 2 (ySub - b ᵥ* Rsub)‖ := by
    intro b
    have hle := row_norm_sub_vecMul_le yFull Bfull b
    have hsq : ‖WithLp.toLp 2 (yFull - rowMinNormSol yFull Bfull ᵥ* Bfull)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (yFull - b ᵥ* Bfull)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hsplit, hsplit] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (ySub - rowMinNormSol yFull Bfull ᵥ* Rsub)),
      norm_nonneg (WithLp.toLp 2 (ySub - b ᵥ* Rsub))]
  have hminFull : ∀ b : {l : Fin n // i ≤ l} → 𝕜,
      ‖WithLp.toLp 2 (yFull - rowMinNormSol ySub Rsub ᵥ* Bfull)‖ ≤
        ‖WithLp.toLp 2 (yFull - b ᵥ* Bfull)‖ := by
    intro b
    have hle := row_norm_sub_vecMul_le ySub Rsub b
    have hsq : ‖WithLp.toLp 2 (ySub - rowMinNormSol ySub Rsub ᵥ* Rsub)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (ySub - b ᵥ* Rsub)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h1 := hsplit (rowMinNormSol ySub Rsub)
    have h2 := hsplit b
    nlinarith [norm_nonneg (WithLp.toLp 2 (yFull - rowMinNormSol ySub Rsub ᵥ* Bfull)),
      norm_nonneg (WithLp.toLp 2 (yFull - b ᵥ* Bfull))]
  have hnormEq : ‖WithLp.toLp 2 (rowMinNormSol yFull Bfull)‖ =
      ‖WithLp.toLp 2 (rowMinNormSol ySub Rsub)‖ :=
    le_antisymm (row_norm_minNormSol_le_of_le hminFull) (row_norm_minNormSol_le_of_le hminSub)
  have hresEq : ‖WithLp.toLp 2 (ySub - rowMinNormSol yFull Bfull ᵥ* Rsub)‖ =
      ‖WithLp.toLp 2 (ySub - rowMinNormSol ySub Rsub ᵥ* Rsub)‖ :=
    le_antisymm (hminSub (rowMinNormSol ySub Rsub)) (row_norm_sub_vecMul_le ySub Rsub _)
  have hpyth := row_norm_sq_sub_vecMul_eq_pinv ySub Rsub (rowMinNormSol yFull Bfull)
  rw [hresEq] at hpyth
  have hz :
      ‖WithLp.toLp 2 ((rowMinNormSol ySub Rsub - rowMinNormSol yFull Bfull) ᵥ* Rsub)‖ = 0 := by
    nlinarith [norm_nonneg (WithLp.toLp 2
      ((rowMinNormSol ySub Rsub - rowMinNormSol yFull Bfull) ᵥ* Rsub))]
  have hsub : (rowMinNormSol ySub Rsub - rowMinNormSol yFull Bfull) ᵥ* Rsub = 0 := by
    have h0 := norm_eq_zero.mp hz
    ext l
    exact congrArg (fun v : EuclideanSpace 𝕜 {l : Fin n // i ≤ l} ↦ v.ofLp l) h0
  have hAX : Matrix.replicateRow (Fin 1) (rowMinNormSol yFull Bfull) * Rsub =
      (Matrix.replicateRow (Fin 1) ySub * Rsub.pinv) * Rsub := by
    ext r l
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have hl := congrFun hsub l
    simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero] at hl
    simp only [Matrix.mul_apply, Matrix.replicateRow_apply, rowMinNormSol_def] at hl ⊢
    exact hl.symm
  have hmatNorm : ‖Matrix.replicateRow (Fin 1) (rowMinNormSol yFull Bfull)‖ =
      ‖Matrix.replicateRow (Fin 1) ySub * Rsub.pinv‖ := by
    have hrowS : Matrix.replicateRow (Fin 1) ySub * Rsub.pinv =
        Matrix.replicateRow (Fin 1) (rowMinNormSol ySub Rsub) := by
      ext r l
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      simp only [Matrix.replicateRow_apply, rowMinNormSol_def]
    rw [hrowS, frobenius_norm_replicateRow, frobenius_norm_replicateRow, hnormEq]
  have hmatEq := eq_mul_pinv_of_mul_eq_of_norm_eq hAX hmatNorm
  have hentry := congrArg (fun M : Matrix (Fin 1) {l : Fin n // i ≤ l} 𝕜 ↦ M 0 ⟨j, hij⟩) hmatEq
  simpa [rowMinNormSol_def, yFull, ySub, Bfull, Rsub] using hentry

/-! ### Part 4: Erratum Counterexamples and Sharp Repairs for Block Triangular Updates -/

/-- Counterexample (sign typo in the upper-triangular block update): on the invertible `2 × 2`
real upper-triangular matrix `!![1, 1; 0, 1]`, the literal positive-sign formula gives
`!![1, 1; 0, 1]`, which is not `R_ext.pinv = !![1, -1; 0, 1]` and satisfies `R_ext * G_lit ≠ 1`. -/
theorem counterexample_utCase1_sign_typo :
    let r : ℝ := 1
    let r_row : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let R_sub : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R_ext : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ r) r_row 0 R_sub
    let G_lit : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ r⁻¹) (r⁻¹ • (r_rowᴴ * R_sub.pinv)) 0 R_sub.pinv
    r ≠ 0 ∧ IsUnit R_sub ∧ G_lit ≠ R_ext.pinv ∧ R_ext * G_lit ≠ 1 := by
  intro r r_row R_sub R_ext G_lit
  have hpinv : R_ext.pinv =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun _ _ ↦ (-1 : ℝ)) 0 1 := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have hmul1 : R_ext *
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun _ _ ↦ (-1 : ℝ)) 0 1 = 1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [R_ext, r, r_row, R_sub, Matrix.mul_apply, Matrix.one_apply]
    have hmul2 :
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun _ _ ↦ (-1 : ℝ)) 0 1 *
          R_ext = 1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [R_ext, r, r_row, R_sub, Matrix.mul_apply, Matrix.one_apply]
    refine ⟨by rw [hmul1, Matrix.one_mul], by rw [hmul2, Matrix.one_mul],
      by rw [hmul1]; exact Matrix.isHermitian_one, by rw [hmul2]; exact Matrix.isHermitian_one⟩
  refine ⟨one_ne_zero, isUnit_one, ?_, ?_⟩
  · intro hEq
    rw [hpinv] at hEq
    have h01 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
      M (Sum.inl 0) (Sum.inr 0)) hEq
    simp [G_lit, r, r_row, R_sub, Matrix.pinv_one, Function.swap] at h01
    norm_num at h01
  · intro hEq
    have h01 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
      M (Sum.inl 0) (Sum.inr 0)) hEq
    simp [R_ext, G_lit, r, r_row, R_sub, Matrix.pinv_one, Matrix.mul_apply] at h01

/-- Counterexample (conjugate typo in the upper-triangular block update): on the invertible `2 × 2`
complex upper-triangular matrix `!![1, I; 0, 1]`, even after fixing the minus sign, placing a
conjugate transpose on `r_row` fails to produce `R_ext.pinv = !![1, -I; 0, 1]`. -/
theorem counterexample_utCase1_conj_typo :
    let r : ℂ := 1
    let r_row : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
    let R_sub : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R_ext : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ r) r_row 0 R_sub
    let G_conj : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ r⁻¹) (-(r⁻¹ • (r_rowᴴ * R_sub.pinv))) 0 R_sub.pinv
    r ≠ 0 ∧ IsUnit R_sub ∧ G_conj ≠ R_ext.pinv := by
  intro r r_row R_sub R_ext G_conj
  have hpinv : R_ext.pinv =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℂ)) (Matrix.of fun _ _ ↦ -Complex.I) 0 1 := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have hmul1 : R_ext *
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℂ)) (Matrix.of fun _ _ ↦ -Complex.I) 0 1 =
          1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [R_ext, r, r_row, R_sub, Matrix.mul_apply, Matrix.one_apply]
    have hmul2 :
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℂ)) (Matrix.of fun _ _ ↦ -Complex.I) 0 1 *
          R_ext = 1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [R_ext, r, r_row, R_sub, Matrix.mul_apply, Matrix.one_apply]
    refine ⟨by rw [hmul1, Matrix.one_mul], by rw [hmul2, Matrix.one_mul],
      by rw [hmul1]; exact Matrix.isHermitian_one, by rw [hmul2]; exact Matrix.isHermitian_one⟩
  refine ⟨one_ne_zero, isUnit_one, ?_⟩
  intro hEq
  rw [hpinv] at hEq
  have h01 : Complex.I = -Complex.I := by
    have h := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ ↦
      M (Sum.inl 0) (Sum.inr 0)) hEq
    simpa [G_conj, r, r_row, R_sub, Matrix.pinv_one] using h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Counterexample (singular subblock in the upper-triangular block update): on `!![1, 1; 0, 0]`,
`r = 1 ≠ 0` and `R_sub = 0`, yet `R_ext.pinv = !![1/2, 0; 1/2, 0]`, so even the sign- and
conjugate-corrected formula `fromBlocks r⁻¹ (-(r⁻¹ • (r_row * R_sub.pinv))) 0 R_sub.pinv` fails.
-/
theorem counterexample_utCase1_singular_subblock :
    let r : ℝ := 1
    let r_row : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let R_sub : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R_ext : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ r) r_row 0 R_sub
    let G_simp : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ r⁻¹) (-(r⁻¹ • (r_row * R_sub.pinv))) 0 R_sub.pinv
    r ≠ 0 ∧
      R_ext.pinv = Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) 0
        (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) 0 ∧
      G_simp ≠ R_ext.pinv := by
  intro r r_row R_sub R_ext G_simp
  set G : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) 0 (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) 0
  have hpinv : R_ext.pinv = G := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext (i | i) (j | j) <;>
        simp [R_ext, G, r, r_row, R_sub, Matrix.fromBlocks_multiply, Matrix.mul_apply] <;>
        norm_num
    · ext (i | i) (j | j) <;>
        simp [R_ext, G, r, r_row, R_sub, Matrix.fromBlocks_multiply, Matrix.mul_apply] <;>
        norm_num
    · rw [Matrix.IsHermitian]
      ext (i | i) (j | j) <;>
        simp [R_ext, G, r, r_row, R_sub, Matrix.fromBlocks_multiply, Matrix.mul_apply]
    · rw [Matrix.IsHermitian]
      ext (i | i) (j | j) <;>
        simp [R_ext, G, r, r_row, R_sub, Matrix.fromBlocks_multiply, Matrix.mul_apply]
  refine ⟨one_ne_zero, hpinv, ?_⟩
  intro hEq
  rw [hpinv] at hEq
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
    M (Sum.inl 0) (Sum.inl 0)) hEq
  simp [G_simp, G, r] at h00

/-- Counterexample (diagonal formula fails for rank-deficient `R` even when `R 0 0 ≠ 0`):
for upper-triangular `R = !![1, 1; 0, 0]`, `Q = 1`, and `Y = !![1, 0; 0, 0]`, we have
`R 0 0 = 1 ≠ 0`, but `upperTriangularPiDMD (R * Q) Y 0 0 = 1 / 2 ≠ 1 = (Y * Qᴴ) 0 0 / R 0 0`. -/
theorem counterexample_ut_diag_formula_singular :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    R.BlockTriangular id ∧ Q * Qᴴ = 1 ∧ R 0 0 ≠ 0 ∧
      upperTriangularPiDMD (R * Q) Y 0 0 = 1 / 2 ∧
      upperTriangularPiDMD (R * Q) Y 0 0 ≠ (Y * Qᴴ) 0 0 / R 0 0 := by
  intro R Q Y
  have hRtri : R.BlockTriangular id := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hQ : Q * Qᴴ = 1 := by simp [Q]
  have hR00 : R 0 0 ≠ 0 := by simp [R]
  let R0 : Matrix {l : Fin 2 // (0 : Fin 2) ≤ l} (Fin 2) ℝ :=
    R.submatrix (fun k : {l : Fin 2 // (0 : Fin 2) ≤ l} ↦ k.1) id
  let G0 : Matrix (Fin 2) {l : Fin 2 // (0 : Fin 2) ≤ l} ℝ :=
    Matrix.of fun r c ↦ if c.1 = 0 then (1 / 2 : ℝ) else 0
  have hsum_sub : ∀ f : {l : Fin 2 // (0 : Fin 2) ≤ l} → ℝ,
      (∑ x, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
    intro f
    rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x : Fin 2 ↦ Fin.zero_le x)
      f (fun x ↦ f ⟨x, Fin.zero_le x⟩) (fun _ ↦ rfl), Fin.sum_univ_two]
  have hR0_pinv : R0.pinv = G0 := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨i, hi⟩ j
      fin_cases i <;> fin_cases j <;>
        simp [R0, G0, R, Matrix.mul_apply, hsum_sub, Fin.sum_univ_two] <;> norm_num
    · ext i ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;>
        simp [R0, G0, R, Matrix.mul_apply, hsum_sub, Fin.sum_univ_two] <;> norm_num
    · rw [Matrix.IsHermitian]
      ext ⟨i, hi⟩ ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;>
        simp [R0, G0, R, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R0, G0, R, Matrix.mul_apply, hsum_sub]
  have hA00 : upperTriangularPiDMD (R * Q) Y 0 0 = 1 / 2 := by
    simp only [Q, Matrix.mul_one, upperTriangularPiDMD_apply_of_le R Y (le_refl 0),
      rowMinNormSol_def]
    change (Matrix.replicateRow (Fin 1) (Y 0) * R0.pinv) 0 ⟨0, le_refl 0⟩ = 1 / 2
    rw [hR0_pinv]
    simp [Y, G0, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hRtri, hQ, hR00, hA00, ?_⟩
  rw [hA00]
  simp [Y, Q, R]

/-- Counterexample (outside-row-space failure for zero-pivot block update): on `!![0, 1; 0, 0]`,
`r = 0` and `R_sub = 0`, so `R_ext.pinv = !![0, 0; 1, 0]`, whereas the zero-pivot formula
multiplying `fromBlocks 0 0 0 R_sub.pinv` on the right produces `0 ≠ R_ext.pinv`. -/
theorem counterexample_utCase2_outside_rowspace :
    let r_row : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let R_sub : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R_ext : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 0 r_row 0 R_sub
    let G_zero : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 0 0 0 R_sub.pinv
    R_ext.pinv = Matrix.fromBlocks 0 0 (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 ∧
      ∀ P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, G_zero * P ≠ R_ext.pinv := by
  intro r_row R_sub R_ext G_zero
  set G : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 0 0 (Matrix.of fun _ _ ↦ (1 : ℝ)) 0
  have hpinv : R_ext.pinv = G := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext (i | i) (j | j) <;>
        simp [R_ext, G, r_row, R_sub, Matrix.fromBlocks_multiply, Matrix.mul_apply]
    · ext (i | i) (j | j) <;>
        simp [R_ext, G, r_row, R_sub, Matrix.fromBlocks_multiply, Matrix.mul_apply]
    · rw [Matrix.IsHermitian]
      ext (i | i) (j | j) <;>
        simp [R_ext, G, r_row, R_sub, Matrix.fromBlocks_multiply, Matrix.mul_apply]
    · rw [Matrix.IsHermitian]
      ext (i | i) (j | j) <;>
        simp [R_ext, G, r_row, R_sub, Matrix.fromBlocks_multiply, Matrix.mul_apply]
  refine ⟨hpinv, fun P hEq ↦ ?_⟩
  rw [hpinv] at hEq
  have h10 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
    M (Sum.inr 0) (Sum.inl 0)) hEq
  have hG0 : G_zero = 0 := by
    ext (i | i) (j | j) <;> simp [G_zero, R_sub, Matrix.pinv_zero]
  rw [hG0, Matrix.zero_mul] at h10
  simp [G] at h10

/-- Sharp necessary-and-sufficient repair of the nonzero-pivot block upper-triangular pseudoinverse
update: when `r ≠ 0`, the simplified upper-triangular update holds if and only if `r_row` lies in
the row space of `R_sub` (i.e. `r_row * (1 - R_sub.pinv * R_sub) = 0`). -/
theorem pinv_fromBlocks_upperTriangular_eq_iff {𝕜 k : Type*} [RCLike 𝕜]
    [Fintype k] [DecidableEq k]
    {r : 𝕜} (hr : r ≠ 0) (r_row : Matrix (Fin 1) k 𝕜) (R_sub : Matrix k k 𝕜) :
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ r) r_row 0 R_sub).pinv =
        Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ r⁻¹)
          (-(r⁻¹ • (r_row * R_sub.pinv))) 0 R_sub.pinv ↔
      r_row * (1 - R_sub.pinv * R_sub) = 0 := by
  set rMat : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ r
  set rInvMat : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ r⁻¹
  set R_ext := Matrix.fromBlocks rMat r_row 0 R_sub
  set G := Matrix.fromBlocks rInvMat (-(r⁻¹ • (r_row * R_sub.pinv))) 0 R_sub.pinv
  have hr_mul : rMat * rInvMat = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp [rMat, rInvMat, Matrix.mul_apply, mul_inv_cancel₀ hr]
  have hr_mul' : rInvMat * rMat = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp [rMat, rInvMat, Matrix.mul_apply, inv_mul_cancel₀ hr]
  have hr_smul : ∀ (B : Matrix (Fin 1) k 𝕜), rMat * B = r • B := by
    intro B
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [rMat, Matrix.mul_apply]
  have hrinv_smul : ∀ (B : Matrix (Fin 1) k 𝕜), rInvMat * B = r⁻¹ • B := by
    intro B
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [rInvMat, Matrix.mul_apply]
  have hGR : G * R_ext =
      Matrix.fromBlocks 1 (r⁻¹ • (r_row * (1 - R_sub.pinv * R_sub))) 0 (R_sub.pinv * R_sub) := by
    simp only [G, R_ext, Matrix.fromBlocks_multiply, hr_mul', Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hrinv_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.mul_one, smul_sub, sub_eq_add_neg]
  have hRG : R_ext * G = Matrix.fromBlocks 1 0 0 (R_sub * R_sub.pinv) := by
    simp only [G, R_ext, Matrix.fromBlocks_multiply, hr_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hr_smul, smul_neg, smul_smul, mul_inv_cancel₀ hr, one_smul,
      neg_add_cancel]
  constructor
  · intro hpinv
    have hHerm : (G * R_ext).IsHermitian := by
      rw [← hpinv]
      exact R_ext.isHermitian_pinv_mul
    rw [hGR, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero] at hHerm
    have h12 : r⁻¹ • (r_row * (1 - R_sub.pinv * R_sub)) = 0 := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin 1 ⊕ k) (Fin 1 ⊕ k) 𝕜 ↦
        M (Sum.inl i) (Sum.inr j)) hHerm
      simpa using h.symm
    exact (smul_eq_zero.mp h12).resolve_left (inv_ne_zero hr)
  · intro hrow
    rw [hrow, smul_zero] at hGR
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hRG, Matrix.fromBlocks_multiply]
      simp [R_ext, Matrix.mul_pinv_mul_self]
    · rw [hGR, Matrix.fromBlocks_multiply]
      simp [G, Matrix.pinv_mul_self_mul_pinv]
    · rw [hRG, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        R_sub.isHermitian_mul_pinv.eq]
      simp only [Matrix.conjTranspose_zero]
    · rw [hGR, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        R_sub.isHermitian_pinv_mul.eq]
      simp only [Matrix.conjTranspose_zero]

/-- Repaired nonzero-pivot block upper-triangular pseudoinverse update when `R_sub` is invertible.
-/
theorem pinv_fromBlocks_upperTriangular_of_isUnit {𝕜 k : Type*} [RCLike 𝕜]
    [Fintype k] [DecidableEq k]
    {r : 𝕜} (hr : r ≠ 0) (r_row : Matrix (Fin 1) k 𝕜) {R_sub : Matrix k k 𝕜}
    (hsub : IsUnit R_sub) :
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ r) r_row 0 R_sub).pinv =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ r⁻¹)
        (-(r⁻¹ • (r_row * R_sub.pinv))) 0 R_sub.pinv := by
  rw [pinv_fromBlocks_upperTriangular_eq_iff hr]
  rw [hsub.pinv_eq_inv, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hsub),
    sub_self, Matrix.mul_zero]

private lemma pinv_fromCols_zero_left {𝕜 j k l : Type*} [RCLike 𝕜]
    [Fintype j] [Fintype k] [Fintype l] (M : Matrix k l 𝕜) :
    (Matrix.fromCols (0 : Matrix k j 𝕜) M).pinv = Matrix.fromRows 0 M.pinv := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have h1 : Matrix.fromCols (0 : Matrix k j 𝕜) M * Matrix.fromRows 0 M.pinv = M * M.pinv := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add]
  have h2 : Matrix.fromRows (0 : Matrix j k 𝕜) M.pinv * Matrix.fromCols (0 : Matrix k j 𝕜) M =
      Matrix.fromBlocks 0 0 0 (M.pinv * M) := by
    rw [Matrix.fromRows_mul_fromCols]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_pinv_mul_self]
  · rw [Matrix.mul_assoc, h1, Matrix.fromRows_mul, Matrix.zero_mul, ← Matrix.mul_assoc,
      Matrix.pinv_mul_self_mul_pinv]
  · rw [h1]
    exact M.isHermitian_mul_pinv
  · rw [h2, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, M.isHermitian_pinv_mul.eq]
    simp only [Matrix.conjTranspose_zero]

/-- Sharp repair of the zero-pivot block upper-triangular pseudoinverse update: when `r = 0` and
`r_row * (1 - R_sub.pinv * R_sub) = 0`, the Greville zero-projection formula specializes to
`fromBlocks 0 0 dCol (R_sub.pinv - dCol * hRow)` where `hRow = r_row * R_sub.pinv`,
`α = 1 + (hRow * hRowᴴ) 0 0`, and `dCol = α⁻¹ • (R_sub.pinv * hRowᴴ)`. -/
theorem pinv_fromBlocks_upperTriangular_of_zero {𝕜 k : Type*} [RCLike 𝕜]
    [Fintype k] [DecidableEq k]
    (r_row : Matrix (Fin 1) k 𝕜) (R_sub : Matrix k k 𝕜)
    (hrow : r_row * (1 - R_sub.pinv * R_sub) = 0) :
    let hRow : Matrix (Fin 1) k 𝕜 := r_row * R_sub.pinv
    let α : 𝕜 := 1 + (hRow * hRowᴴ) 0 0
    let dCol : Matrix k (Fin 1) 𝕜 := α⁻¹ • (R_sub.pinv * hRowᴴ)
    (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) 𝕜) r_row 0 R_sub).pinv =
      Matrix.fromBlocks 0 0 dCol (R_sub.pinv - dCol * hRow) := by
  intro hRow α dCol
  set xRow : Matrix (Fin 1) (Fin 1 ⊕ k) 𝕜 := Matrix.fromCols 0 r_row
  set M : Matrix k (Fin 1 ⊕ k) 𝕜 := Matrix.fromCols 0 R_sub
  have hExt : Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) 𝕜) r_row 0 R_sub =
      Matrix.fromRows xRow M := by
    rw [Matrix.fromRows_fromCols_eq_fromBlocks]
  have hMpinv : M.pinv = Matrix.fromRows 0 R_sub.pinv := pinv_fromCols_zero_left R_sub
  have hc : xRow * (1 - M.pinv * M) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hMpinv, Matrix.fromRows_mul_fromCols]
    simp only [Matrix.zero_mul, Matrix.mul_zero]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [xRow, Matrix.mul_zero, add_zero, zero_add]
    have hEq : r_row * (R_sub.pinv * R_sub) = r_row := by
      have h0 : r_row - r_row * (R_sub.pinv * R_sub) = 0 := by
        simpa [Matrix.mul_sub, Matrix.mul_one] using hrow
      exact (sub_eq_zero.mp h0).symm
    rw [hEq, sub_self]
  have hhRow : xRow * M.pinv = hRow := by
    rw [hMpinv, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add]
  have hupd : (Matrix.fromRows xRow M).pinv =
      Matrix.fromCols (α⁻¹ • (M.pinv * hRowᴴ)) (M.pinv - (α⁻¹ • (M.pinv * hRowᴴ)) * hRow) := by
    simpa only [hhRow] using pinv_fromRows_of_proj_eq_zero xRow M hc
  rw [hExt, hupd, hMpinv]
  have hdCol : α⁻¹ • (Matrix.fromRows (0 : Matrix (Fin 1) k 𝕜) R_sub.pinv * hRowᴴ) =
      Matrix.fromRows 0 dCol := by
    rw [Matrix.fromRows_mul, Matrix.zero_mul]
    ext (i | i) j <;> simp [dCol]
  rw [hdCol]
  have hsub : Matrix.fromRows (0 : Matrix (Fin 1) k 𝕜) R_sub.pinv -
      Matrix.fromRows 0 dCol * hRow =
      Matrix.fromRows 0 (R_sub.pinv - dCol * hRow) := by
    rw [Matrix.fromRows_mul, Matrix.zero_mul]
    ext (i | i) j <;> simp
  rw [hsub, Matrix.fromCols_fromRows_eq_fromBlocks]

/-- An upper-triangular matrix over a field is invertible if and only if all of its diagonal
entries are nonzero. -/
theorem isUnit_iff_diag_ne_zero_of_blockTriangular {K : Type*} [Field K] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) K} (hR : R.BlockTriangular id) :
    IsUnit R ↔ ∀ i : Fin n, R i i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.IsUpperTriangular.det_ne_zero_iff hR]
  rfl

/-- Repaired full-rank causal piDMD formula: if `R` is upper triangular and invertible
(equivalently, all diagonal entries of `R` are nonzero) and `Q * Qᴴ = 1`, then the unique
upper-triangular piDMD minimizer is `triu (Y * Qᴴ) * R⁻¹`. -/
theorem upperTriangularPiDMD_rq_of_isUnit {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) 𝕜} (hR : R.BlockTriangular id) (hunit : IsUnit R)
    {Q Y : Matrix (Fin n) m 𝕜} (hQ : Q * Qᴴ = 1) :
    upperTriangularPiDMD (R * Q) Y = triu (Y * Qᴴ) * R⁻¹ := by
  have : Invertible R := hunit.invertible
  have hRinv_tri : R⁻¹.BlockTriangular id :=
    Matrix.blockTriangular_inv_of_blockTriangular hR
  have hA0_tri : (triu (Y * Qᴴ) * R⁻¹).BlockTriangular id :=
    (triu_blockTriangular (Y * Qᴴ)).mul hRinv_tri
  have hRinvR : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hRRinv : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hmin : IsMinNormPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.BlockTriangular id}
      R (Y * Qᴴ) (triu (Y * Qᴴ) * R⁻¹) := by
    have hpi : IsPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.BlockTriangular id}
        R (triu (Y * Qᴴ)) (triu (Y * Qᴴ) * R⁻¹) := by
      rw [isPiDMDMin_iff]
      refine ⟨hA0_tri, fun B _ ↦ ?_⟩
      rw [Matrix.mul_assoc, hRinvR, Matrix.mul_one, sub_self, norm_zero]
      exact norm_nonneg _
    have hpi' : IsPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | B.BlockTriangular id}
        R (Y * Qᴴ) (triu (Y * Qᴴ) * R⁻¹) :=
      (isPiDMDMin_triu_iff hR).mpr hpi
    rw [isMinNormPiDMDMin_iff]
    refine ⟨hpi', fun B hB ↦ ?_⟩
    have hBtriu := isPiDMDMin_iff.mp ((isPiDMDMin_triu_iff hR).mp hB)
    have hle := hBtriu.2 (triu (Y * Qᴴ) * R⁻¹) hA0_tri
    rw [Matrix.mul_assoc, hRinvR, Matrix.mul_one, sub_self, norm_zero] at hle
    have hzero : triu (Y * Qᴴ) - B * R = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hBR : B * R = triu (Y * Qᴴ) := (sub_eq_zero.mp hzero).symm
    have hBeq : B = triu (Y * Qᴴ) * R⁻¹ := by
      calc
        B = B * (R * R⁻¹) := by rw [hRRinv, Matrix.mul_one]
        _ = (B * R) * R⁻¹ := by rw [Matrix.mul_assoc]
        _ = triu (Y * Qᴴ) * R⁻¹ := by rw [hBR]
    rw [hBeq]
  rw [upperTriangularPiDMD_rq_eq R hQ]
  exact (existsUnique_isMinNormPiDMDMin_blockTriangular R (Y * Qᴴ)).unique
    (isMinNormPiDMDMin_upperTriangularPiDMD R (Y * Qᴴ)) hmin

private lemma mul_diag_of_blockTriangular {R : Type*} [Semiring R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [hA hlt, zero_mul]
    · rw [hB hgt, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Repaired diagonal eigenvalue formula: when `R` is upper triangular with all diagonal entries
nonzero (equivalently `IsUnit R`) and `Q * Qᴴ = 1`, the diagonal entries (eigenvalues) of
`upperTriangularPiDMD (R * Q) Y` satisfy `A i i = (Y * Qᴴ) i i / R i i` for every `i`. -/
theorem upperTriangularPiDMD_rq_diag_of_isUnit {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) 𝕜} (hR : R.BlockTriangular id) (hunit : IsUnit R)
    {Q Y : Matrix (Fin n) m 𝕜} (hQ : Q * Qᴴ = 1) (i : Fin n) :
    upperTriangularPiDMD (R * Q) Y i i = (Y * Qᴴ) i i / R i i := by
  have : Invertible R := hunit.invertible
  have hRinv_tri : R⁻¹.BlockTriangular id :=
    Matrix.blockTriangular_inv_of_blockTriangular hR
  have hRinvR : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv_diag : R⁻¹ i i = (R i i)⁻¹ := by
    have h1 : (R⁻¹ * R) i i = 1 := by rw [hRinvR, Matrix.one_apply_eq]
    rw [mul_diag_of_blockTriangular hRinv_tri hR i] at h1
    exact eq_inv_of_mul_eq_one_left h1
  rw [upperTriangularPiDMD_rq_of_isUnit hR hunit hQ,
    mul_diag_of_blockTriangular (triu_blockTriangular (Y * Qᴴ)) hRinv_tri i,
    triu_apply_of_le (Y * Qᴴ) (le_refl i), hinv_diag, div_eq_mul_inv]

/-- Characteristic polynomial of the full-rank causal piDMD solution: when `R` is upper triangular
with all diagonal entries nonzero and `Q * Qᴴ = 1`, the eigenvalues are `(Y * Qᴴ) i i / R i i`. -/
theorem charpoly_upperTriangularPiDMD_rq_of_isUnit {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) 𝕜} (hR : R.BlockTriangular id) (hunit : IsUnit R)
    {Q Y : Matrix (Fin n) m 𝕜} (hQ : Q * Qᴴ = 1) :
    (upperTriangularPiDMD (R * Q) Y).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C ((Y * Qᴴ) i i / R i i)) := by
  rw [charpoly_of_blockTriangular (upperTriangularPiDMD_blockTriangular (R * Q) Y)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [upperTriangularPiDMD_rq_diag_of_isUnit hR hunit hQ i]

/-- Non-vacuity witness for `upperTriangularPiDMD_rq_diag_of_isUnit`: on the non-diagonal
invertible upper-triangular matrix `R = !![2, 1; 0, 3]`, orthonormal-row matrix
`Q = !![1, 0, 0; 0, 1, 0]`, and nontrivial matrix `Y = !![4, 2, 5; 1, 9, 7]`, all hypotheses hold
jointly and the diagonal eigenvalue formula holds for every index `i`. -/
theorem exists_upperTriangularPiDMD_rq_diag_witness :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (Q Y : Matrix (Fin 2) (Fin 3) ℝ),
      R.BlockTriangular id ∧ R 0 1 ≠ 0 ∧ IsUnit R ∧ Q * Qᴴ = 1 ∧ Y ≠ 0 ∧
        ∀ i : Fin 2, upperTriangularPiDMD (R * Q) Y i i = (Y * Qᴴ) i i / R i i := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
  let Q : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
  let Y : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![4, 2, 5], ![1, 9, 7]]
  have hR : R.BlockTriangular id := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hR01 : R 0 1 ≠ 0 := by norm_num [R]
  have hunit : IsUnit R :=
    (isUnit_iff_diag_ne_zero_of_blockTriangular hR).mpr fun i ↦ by fin_cases i <;> norm_num [R]
  have hQ : Q * Qᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hY : Y ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [Y] at h00
  exact ⟨R, Q, Y, hR, hR01, hunit, hQ, hY,
    fun i ↦ upperTriangularPiDMD_rq_diag_of_isUnit hR hunit hQ i⟩

end

end Papers.arxiv_2112_04307
