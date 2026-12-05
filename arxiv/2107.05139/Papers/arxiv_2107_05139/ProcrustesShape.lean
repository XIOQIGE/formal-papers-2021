module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koshiro Yamaguchi, Hiromi Yasuda, Kosei
   Tsujikawa, Takahiro Kunimine, and Jinkyu Yang, "Graph-theoretic estimation of reconfigurability
   in origami-based metamaterials", arXiv:2107.05139 (v1), https://arxiv.org/abs/2107.05139.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes

/-!
# Procrustes Shape-Resemblance Analysis for Origami Metamaterial Cross Sections

Formalizes the Procrustes shape-resemblance analysis used to compare 2D cross sections of
reconfigurable Tachi–Miura polyhedron (TMP) origami tessellations against target shapes in
Koshiro Yamaguchi, Hiromi Yasuda, Kosei Tsujikawa, Takahiro Kunimine, and Jinkyu Yang,
*Graph-theoretic estimation of reconfigurability in origami-based metamaterials*
(`arXiv:2107.05139v1`, `main.tex` Section 3.2 and
`si.tex` Section 1.4, Equations S1–S6), built on top of
`PaperLib.Analysis.Matrix.OrthogonalProcrustes`.

## Main declarations

- **Landmark centering and Frobenius normalization (`si.tex` Equations S1–S2)**:
  `Papers.arxiv_2107_05139.landmarkCentroid`, `Papers.arxiv_2107_05139.landmarkMeanMatrix`,
  `Papers.arxiv_2107_05139.centerLandmarks`, `Papers.arxiv_2107_05139.sum_row_centerLandmarks`,
  `Papers.arxiv_2107_05139.centerLandmarks_eq_self_iff`,
  `Papers.arxiv_2107_05139.centerLandmarks_add_constCols`,
  `Papers.arxiv_2107_05139.centerLandmarks_idem`,
  `Papers.arxiv_2107_05139.centerLandmarks_smul`, `Papers.arxiv_2107_05139.centerLandmarks_mul`,
  `Papers.arxiv_2107_05139.normalizeLandmarks`,
  `Papers.arxiv_2107_05139.norm_normalizeLandmarks_eq_one`,
  `Papers.arxiv_2107_05139.sum_row_normalizeLandmarks`,
  `Papers.arxiv_2107_05139.centerLandmarks_normalizeLandmarks`,
  `Papers.arxiv_2107_05139.normalizeLandmarks_smul_add_constCols`.
- **Left-action orthogonal Procrustes analysis (`si.tex` Equations S3–S6)**:
  `Papers.arxiv_2107_05139.frobeniusInner`, `Papers.arxiv_2107_05139.frobeniusInner_eq_sum`,
  `Papers.arxiv_2107_05139.frobeniusInner_comm`, `Papers.arxiv_2107_05139.frobeniusInner_self`,
  `Papers.arxiv_2107_05139.frobenius_norm_orthogonal_mul`,
  `Papers.arxiv_2107_05139.frobenius_mul_sub_eq_sub_mul_transpose`,
  `Papers.arxiv_2107_05139.frobenius_mul_sub_sq_eq`,
  `Papers.arxiv_2107_05139.frobeniusInner_mul_eq_trace₁`,
  `Papers.arxiv_2107_05139.frobeniusInner_mul_eq_trace₂`,
  `Papers.arxiv_2107_05139.frobeniusInner_mul_eq_trace₃`,
  `Papers.arxiv_2107_05139.orthogonal_vt_mul_mul_u`,
  `Papers.arxiv_2107_05139.frobeniusInner_mul_eq_trace_svd`,
  `Papers.arxiv_2107_05139.trace_diagonal_mul_vt_mul_mul_u`,
  `Papers.arxiv_2107_05139.diag_le_one_of_transpose_mul_self`,
  `Papers.arxiv_2107_05139.sum_mul_vt_mul_mul_u_le`,
  `Papers.arxiv_2107_05139.vt_mul_mul_u_eq_one_iff`,
  `Papers.arxiv_2107_05139.sum_mul_vt_mul_mul_u_eq_of_eq`,
  `Papers.arxiv_2107_05139.left_procrustes_sq_ge`,
  `Papers.arxiv_2107_05139.left_procrustes_sq_eq_iff_mem_traceMaximizerSet`,
  `Papers.arxiv_2107_05139.left_procrustes_eq_iff_mem_traceMaximizerSet`,
  `Papers.arxiv_2107_05139.isLeast_left_procrustes_sq_orthogonal`,
  `Papers.arxiv_2107_05139.isLeast_left_procrustes_orthogonal`,
  `Papers.arxiv_2107_05139.isLeast_planar_procrustes_orthogonal`,
  `Papers.arxiv_2107_05139.svd_minimizes_left_procrustes`,
  `Papers.arxiv_2107_05139.svd_minimizes_left_procrustes_of_norm_eq_one`,
  `Papers.arxiv_2107_05139.left_procrustes_sq_eq_min_iff_eq_of_svd_of_det_ne_zero`,
  `Papers.arxiv_2107_05139.left_procrustes_eq_min_iff_eq_of_svd_of_det_ne_zero`,
  `Papers.arxiv_2107_05139.existsUnique_left_procrustes_orthogonal_of_svd_of_det_ne_zero`.
- **Orthogonal `O(d)` / `O(2)` vs. proper rotation `SO(d)` / `SO(2)` analysis and counterexample**:
  `Papers.arxiv_2107_05139.IsProperRotation`,
  `Papers.arxiv_2107_05139.isProperRotation_mul_transpose_of_svd_of_det_pos`,
  `Papers.arxiv_2107_05139.isLeast_left_procrustes_sq_properRotation_of_det_pos`,
  `Papers.arxiv_2107_05139.isLeast_left_procrustes_properRotation_of_det_pos`,
  `Papers.arxiv_2107_05139.left_procrustes_properRotation_eq_min_iff_eq_of_svd_of_det_pos`,
  `Papers.arxiv_2107_05139.existsUnique_left_procrustes_properRotation_of_svd_of_det_pos`,
  `Papers.arxiv_2107_05139.planar_properRotation_procrustes_of_svd_of_det_pos`,
  `Papers.arxiv_2107_05139.reflectionDiag`, `Papers.arxiv_2107_05139.reflectionLandmarkA`,
  `Papers.arxiv_2107_05139.reflectionLandmarkB`,
  `Papers.arxiv_2107_05139.centerLandmarks_reflectionLandmarkA`,
  `Papers.arxiv_2107_05139.centerLandmarks_reflectionLandmarkB`,
  `Papers.arxiv_2107_05139.norm_reflectionLandmarkA`,
  `Papers.arxiv_2107_05139.norm_reflectionLandmarkB`,
  `Papers.arxiv_2107_05139.det_reflectionLandmarkA_mul_transpose_lt_zero`,
  `Papers.arxiv_2107_05139.not_isProperRotation_reflectionDiag`,
  `Papers.arxiv_2107_05139.orthogonal_minimizer_iff_eq_reflectionDiag`,
  `Papers.arxiv_2107_05139.existsUnique_orthogonal_minimizer_reflectionLandmark`,
  `Papers.arxiv_2107_05139.traceMaximizerSet_reflectionLandmark`,
  `Papers.arxiv_2107_05139.norm_mul_reflectionLandmark_sub_pos_of_isProperRotation`.

## Source correspondence

- `main.tex` Section 3.2 (cross-sectional shape resemblance of TMP
  tessellations, citing Supplementary Note C) and companion Supplementary Materials
  `si.tex` Section 1.4 (`Measuring shape resemblance`, lines 80–125):
  - Equation S1 (column-mean centering $A_o = A - \bar{A}$): `landmarkCentroid`,
    `landmarkMeanMatrix`, `centerLandmarks`, `sum_row_centerLandmarks`,
    `centerLandmarks_add_constCols`, `centerLandmarks_idem`, `centerLandmarks_smul`.
  - Equation S2 (Frobenius scale normalization $A_{\mathrm{norm}} = A_o / \|A_o\|_F$):
    `normalizeLandmarks`, `norm_normalizeLandmarks_eq_one`, `sum_row_normalizeLandmarks`,
    `normalizeLandmarks_smul_add_constCols`.
  - Equation S3 (orthogonal Procrustes minimization $\min_{\Omega^T\Omega = I} \|\Omega A - B\|_F$):
    `isLeast_left_procrustes_sq_orthogonal`, `isLeast_left_procrustes_orthogonal`,
    `isLeast_planar_procrustes_orthogonal`.
  - Equation S4 ($\|\Omega A - B\|_F^2 = \|A\|_F^2 + \|B\|_F^2 - 2\langle \Omega A, B\rangle$):
    `frobeniusInner`, `frobenius_mul_sub_sq_eq`.
  - Equations S5–S6 (cyclic trace identities and SVD reduction via $AB^T = U\Sigma V^T$ and
    $X = V^T \Omega U$): `frobeniusInner_mul_eq_trace₁`, `frobeniusInner_mul_eq_trace₂`,
    `frobeniusInner_mul_eq_trace₃`, `orthogonal_vt_mul_mul_u`, `frobeniusInner_mul_eq_trace_svd`,
    `trace_diagonal_mul_vt_mul_mul_u`, `sum_mul_vt_mul_mul_u_le`, `svd_minimizes_left_procrustes`.

## Formalization Notes

In the companion Supplementary Materials `si.tex` Section 1.4
(lines 99–121), Equation S3 optimizes over the full orthogonal group
$\{\Omega \mid \Omega^T \Omega = I\} = O(2)$ while the surrounding prose identifies the SVD
minimizer $\Omega = V U^T$ as a proper 2D rotation matrix $R \in SO(2)$. When $\det(A B^T) > 0$,
$\Omega = V U^T$ indeed satisfies $\det \Omega = 1$ and uniquely solves the proper-rotation
Procrustes problem over $SO(2)$ (`isProperRotation_mul_transpose_of_svd_of_det_pos`,
`existsUnique_left_procrustes_properRotation_of_svd_of_det_pos`). When $\det(A B^T) < 0$, however,
$\det(V U^T) = -1$ is an orientation-reversing reflection rather than a proper rotation, as
witnessed on centered unit-Frobenius-norm 2D landmarks by `reflectionLandmarkA` and
`reflectionLandmarkB` (`orthogonal_minimizer_iff_eq_reflectionDiag`,
`not_isProperRotation_reflectionDiag`, `norm_mul_reflectionLandmark_sub_pos_of_isProperRotation`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_05139

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Landmark Centering and Frobenius Normalization -/

section Centering

variable {d n : Type*} [Fintype n]

/-- Empirical centroid (row-wise arithmetic mean across columns) of a landmark matrix
`A : Matrix d n ℝ`. -/
def landmarkCentroid (A : Matrix d n ℝ) : d → ℝ :=
  fun i ↦ (Fintype.card n : ℝ)⁻¹ * ∑ j : n, A i j

/-- Definitional expansion of `Papers.arxiv_2107_05139.landmarkCentroid`. -/
theorem landmarkCentroid_def (A : Matrix d n ℝ) :
    landmarkCentroid A = fun i ↦ (Fintype.card n : ℝ)⁻¹ * ∑ j : n, A i j := rfl

@[simp, grind =]
theorem landmarkCentroid_apply (A : Matrix d n ℝ) (i : d) :
    landmarkCentroid A i = (Fintype.card n : ℝ)⁻¹ * ∑ j : n, A i j := rfl

/-- Matrix of repeated column centroids associated with a landmark matrix `A : Matrix d n ℝ`. -/
def landmarkMeanMatrix (A : Matrix d n ℝ) : Matrix d n ℝ :=
  Matrix.of fun i _ ↦ landmarkCentroid A i

/-- Definitional expansion of `Papers.arxiv_2107_05139.landmarkMeanMatrix`. -/
theorem landmarkMeanMatrix_def (A : Matrix d n ℝ) :
    landmarkMeanMatrix A = Matrix.of fun i _ ↦ landmarkCentroid A i := rfl

@[simp, grind =]
theorem landmarkMeanMatrix_apply (A : Matrix d n ℝ) (i : d) (j : n) :
    landmarkMeanMatrix A i j = landmarkCentroid A i := rfl

/-- Column-centered landmark matrix obtained by subtracting the empirical centroid from every
column of `A : Matrix d n ℝ`. -/
def centerLandmarks (A : Matrix d n ℝ) : Matrix d n ℝ :=
  A - landmarkMeanMatrix A

/-- Definitional expansion of `Papers.arxiv_2107_05139.centerLandmarks`. -/
theorem centerLandmarks_def (A : Matrix d n ℝ) :
    centerLandmarks A = A - landmarkMeanMatrix A := rfl

@[simp, grind =]
theorem centerLandmarks_apply (A : Matrix d n ℝ) (i : d) (j : n) :
    centerLandmarks A i j = A i j - landmarkCentroid A i := rfl

@[simp]
theorem centerLandmarks_zero : centerLandmarks (0 : Matrix d n ℝ) = 0 := by
  ext i j
  simp

/-- Scalar multiplication commutes with landmark centering. -/
theorem centerLandmarks_smul (c : ℝ) (A : Matrix d n ℝ) :
    centerLandmarks (c • A) = c • centerLandmarks A := by
  ext i j
  simp only [centerLandmarks_apply, Matrix.smul_apply, landmarkCentroid_apply, smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Left multiplication by a linear transformation commutes with landmark centering. -/
theorem centerLandmarks_mul {m : Type*} [Fintype d] (M : Matrix m d ℝ) (A : Matrix d n ℝ) :
    centerLandmarks (M * A) = M * centerLandmarks A := by
  ext i j
  simp only [centerLandmarks_apply, landmarkCentroid_apply, Matrix.mul_apply, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]

end Centering

section CenteringNonempty

variable {d n : Type*} [Fintype n] [Nonempty n]

/-- Every row of a centered landmark matrix sums to zero across landmarks. -/
theorem sum_row_centerLandmarks (A : Matrix d n ℝ) (i : d) :
    ∑ j : n, centerLandmarks A i j = 0 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centerLandmarks_apply, landmarkCentroid_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

/-- A landmark matrix is already centered if and only if each of its rows sums to zero. -/
theorem centerLandmarks_eq_self_iff {A : Matrix d n ℝ} :
    centerLandmarks A = A ↔ ∀ i : d, ∑ j : n, A i j = 0 := by
  constructor
  · intro h i
    rw [← h]
    exact sum_row_centerLandmarks A i
  · intro h
    ext i j
    simp [h i]

/-- Adding a common translation vector `t` to every column leaves `centerLandmarks` invariant. -/
theorem centerLandmarks_add_constCols (A : Matrix d n ℝ) (t : d → ℝ) :
    centerLandmarks (A + Matrix.of fun i _ ↦ t i) = centerLandmarks A := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [centerLandmarks_apply, Matrix.add_apply, Matrix.of_apply, landmarkCentroid_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  ring

/-- Landmark centering is idempotent. -/
theorem centerLandmarks_idem (A : Matrix d n ℝ) :
    centerLandmarks (centerLandmarks A) = centerLandmarks A :=
  centerLandmarks_eq_self_iff.mpr (sum_row_centerLandmarks A)

end CenteringNonempty

section Normalization

variable {d n : Type*} [Fintype d] [Fintype n]

/-- Centered and Frobenius-normalized landmark matrix
`(‖centerLandmarks A‖⁻¹ : ℝ) • centerLandmarks A`. -/
def normalizeLandmarks (A : Matrix d n ℝ) : Matrix d n ℝ :=
  (‖centerLandmarks A‖⁻¹ : ℝ) • centerLandmarks A

/-- Definitional expansion of `Papers.arxiv_2107_05139.normalizeLandmarks`. -/
theorem normalizeLandmarks_def (A : Matrix d n ℝ) :
    normalizeLandmarks A = (‖centerLandmarks A‖⁻¹ : ℝ) • centerLandmarks A := rfl

@[simp, grind =]
theorem normalizeLandmarks_apply (A : Matrix d n ℝ) (i : d) (j : n) :
    normalizeLandmarks A i j = ‖centerLandmarks A‖⁻¹ * centerLandmarks A i j := rfl

/-- When the centered landmark configuration is non-degenerate (`centerLandmarks A ≠ 0`), its
Frobenius-normalized matrix has unit Frobenius norm. -/
theorem norm_normalizeLandmarks_eq_one {A : Matrix d n ℝ} (hA : centerLandmarks A ≠ 0) :
    ‖normalizeLandmarks A‖ = 1 := by
  rw [normalizeLandmarks_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]

end Normalization

section NormalizationNonempty

variable {d n : Type*} [Fintype d] [Fintype n] [Nonempty n]

/-- Every row of `normalizeLandmarks A` sums to zero across landmarks. -/
theorem sum_row_normalizeLandmarks (A : Matrix d n ℝ) (i : d) :
    ∑ j : n, normalizeLandmarks A i j = 0 := by
  simp_rw [normalizeLandmarks_apply, ← Finset.mul_sum, sum_row_centerLandmarks, mul_zero]

/-- `normalizeLandmarks A` is invariant under a second application of `centerLandmarks`. -/
theorem centerLandmarks_normalizeLandmarks (A : Matrix d n ℝ) :
    centerLandmarks (normalizeLandmarks A) = normalizeLandmarks A :=
  centerLandmarks_eq_self_iff.mpr (sum_row_normalizeLandmarks A)

/-- `normalizeLandmarks` is invariant under positive uniform scaling and columnwise translation. -/
theorem normalizeLandmarks_smul_add_constCols {c : ℝ} (hc : 0 < c) (A : Matrix d n ℝ)
    (t : d → ℝ) :
    normalizeLandmarks (c • A + Matrix.of fun i _ ↦ t i) = normalizeLandmarks A := by
  rw [normalizeLandmarks_def, centerLandmarks_add_constCols, centerLandmarks_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one, ← normalizeLandmarks_def]

end NormalizationNonempty

/-! ### 2. Left-Action Orthogonal Procrustes Analysis -/

section FrobeniusInner

variable {d n : Type*} [Fintype d] [Fintype n]

/-- Frobenius trace inner product `(Xᵀ * Y).trace` on real matrices `Matrix d n ℝ`. -/
def frobeniusInner (X Y : Matrix d n ℝ) : ℝ :=
  (Xᵀ * Y).trace

/-- Definitional expansion of `Papers.arxiv_2107_05139.frobeniusInner`. -/
theorem frobeniusInner_def (X Y : Matrix d n ℝ) :
    frobeniusInner X Y = (Xᵀ * Y).trace := rfl

/-- Entrywise double-sum representation of `Papers.arxiv_2107_05139.frobeniusInner`. -/
theorem frobeniusInner_eq_sum (X Y : Matrix d n ℝ) :
    frobeniusInner X Y = ∑ i : d, ∑ j : n, X i j * Y i j := by
  simp only [frobeniusInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Symmetry of `Papers.arxiv_2107_05139.frobeniusInner`. -/
theorem frobeniusInner_comm (X Y : Matrix d n ℝ) :
    frobeniusInner X Y = frobeniusInner Y X := by
  simp only [frobeniusInner_eq_sum, mul_comm]

/-- Self-pairing under `frobeniusInner` equals the squared Frobenius norm. -/
@[simp]
theorem frobeniusInner_self (X : Matrix d n ℝ) :
    frobeniusInner X X = ‖X‖ ^ 2 :=
  (Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self X).symm

private lemma frobenius_norm_transpose (M : Matrix d n ℝ) : ‖Mᵀ‖ = ‖M‖ :=
  Matrix.frobenius_norm_transpose M

/-- Left-action Procrustes residual `‖Ω * A - B‖` equals the transposed right-action residual
`‖Bᵀ - Aᵀ * Ωᵀ‖`. -/
theorem frobenius_mul_sub_eq_sub_mul_transpose (Ω : Matrix d d ℝ) (A B : Matrix d n ℝ) :
    ‖Ω * A - B‖ = ‖Bᵀ - Aᵀ * Ωᵀ‖ := by
  rw [norm_sub_rev, ← frobenius_norm_transpose (B - Ω * A), Matrix.transpose_sub,
    Matrix.transpose_mul]

/-- First cyclic trace representation of `frobeniusInner (Ω * A) B`: `(Aᵀ * Ωᵀ * B).trace`. -/
theorem frobeniusInner_mul_eq_trace₁ (Ω : Matrix d d ℝ) (A B : Matrix d n ℝ) :
    frobeniusInner (Ω * A) B = (Aᵀ * Ωᵀ * B).trace := by
  rw [frobeniusInner_def, Matrix.transpose_mul]

/-- Second cyclic trace representation of `frobeniusInner (Ω * A) B`: `(Bᵀ * Ω * A).trace`. -/
theorem frobeniusInner_mul_eq_trace₂ (Ω : Matrix d d ℝ) (A B : Matrix d n ℝ) :
    frobeniusInner (Ω * A) B = (Bᵀ * Ω * A).trace := by
  rw [frobeniusInner_def, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Third cyclic trace representation of `frobeniusInner (Ω * A) B`: `(Ω * (A * Bᵀ)).trace`. -/
theorem frobeniusInner_mul_eq_trace₃ (Ω : Matrix d d ℝ) (A B : Matrix d n ℝ) :
    frobeniusInner (Ω * A) B = (Ω * (A * Bᵀ)).trace := by
  calc frobeniusInner (Ω * A) B
      = (Bᵀ * (Ω * A)).trace := by rw [frobeniusInner_mul_eq_trace₂, Matrix.mul_assoc]
    _ = (Ω * A * Bᵀ).trace := Matrix.trace_mul_comm Bᵀ (Ω * A)
    _ = (Ω * (A * Bᵀ)).trace := by rw [Matrix.mul_assoc]

end FrobeniusInner

section OrthogonalHelpers

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma transpose_orthogonal_iff {Ω : Matrix d d ℝ} :
    (Ωᵀ)ᵀ * Ωᵀ = 1 ↔ Ωᵀ * Ω = 1 := by
  rw [Matrix.transpose_transpose, mul_eq_one_comm]

private lemma orthogonal_mul_transpose {U V : Matrix d d ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (V * Uᵀ)ᵀ * (V * Uᵀ) = 1 := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, mul_eq_one_comm.mp hU]

private lemma det_eq_one_or_neg_one_of_orthogonal {Q : Matrix d d ℝ} (hQ : Qᵀ * Q = 1) :
    Q.det = 1 ∨ Q.det = -1 := by
  have hsq : Q.det ^ 2 = 1 := by
    have hdet := congrArg Matrix.det hQ
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
  exact sq_eq_one_iff.mp hsq

/-- If `U`, `V`, and `Ω` are orthogonal matrices, then `Vᵀ * Ω * U` is orthogonal. -/
theorem orthogonal_vt_mul_mul_u {U V Ω : Matrix d d ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hΩ : Ωᵀ * Ω = 1) :
    (Vᵀ * Ω * U)ᵀ * (Vᵀ * Ω * U) = 1 := by
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  calc (Vᵀ * Ω * U)ᵀ * (Vᵀ * Ω * U)
      = Uᵀ * (Ωᵀ * (V * Vᵀ) * Ω) * U := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Uᵀ * (Ωᵀ * Ω) * U := by rw [hVVt, Matrix.mul_one]
    _ = Uᵀ * U := by rw [hΩ, Matrix.mul_one]
    _ = 1 := hU

/-- Trace of `diagonal σ * (Vᵀ * Ω * U)` as the weighted diagonal sum
`∑ i, σ i * (Vᵀ * Ω * U) i i`. -/
theorem trace_diagonal_mul_vt_mul_mul_u (σ : d → ℝ) (U V Ω : Matrix d d ℝ) :
    (Matrix.diagonal σ * (Vᵀ * Ω * U)).trace = ∑ i : d, σ i * (Vᵀ * Ω * U) i i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

/-- Every diagonal entry of a real orthogonal matrix `X` (`Xᵀ * X = 1`) is at most `1`. -/
theorem diag_le_one_of_transpose_mul_self {X : Matrix d d ℝ} (hX : Xᵀ * X = 1) (i : d) :
    X i i ≤ 1 := by
  have hcol : ∑ k : d, X k i ^ 2 = 1 := by
    have hii := congrFun (congrFun hX i) i
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hii
  have hsq : X i i ^ 2 ≤ 1 := by
    rw [← hcol]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (X k i)) (Finset.mem_univ i)
  nlinarith [sq_nonneg (X i i - 1)]

/-- Nonnegative singular-value weights times the diagonal entries of the orthogonal matrix
`Vᵀ * Ω * U` never exceed `∑ i, σ i`. -/
theorem sum_mul_vt_mul_mul_u_le {U V Ω : Matrix d d ℝ} {σ : d → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hΩ : Ωᵀ * Ω = 1) (hσ : ∀ i, 0 ≤ σ i) :
    ∑ i : d, σ i * (Vᵀ * Ω * U) i i ≤ ∑ i : d, σ i := by
  have hX := orthogonal_vt_mul_mul_u hU hV hΩ
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (diag_le_one_of_transpose_mul_self hX i) (hσ i)

/-- For orthogonal factors `U` and `V`, the rotated matrix `Vᵀ * Ω * U` equals the identity if and
only if `Ω = V * Uᵀ`. -/
theorem vt_mul_mul_u_eq_one_iff {U V Ω : Matrix d d ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    Vᵀ * Ω * U = 1 ↔ Ω = V * Uᵀ := by
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  constructor
  · intro h
    calc Ω = (V * Vᵀ) * Ω * (U * Uᵀ) := by rw [hVVt, hUUt, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᵀ * Ω * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = V * Uᵀ := by rw [h, Matrix.mul_one]
  · rintro rfl
    calc Vᵀ * (V * Uᵀ) * U = (Vᵀ * V) * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, hU, Matrix.one_mul]

/-- When `Ω = V * Uᵀ` (equivalently `Vᵀ * Ω * U = 1`), the SVD trace sum attains `∑ i, σ i`. -/
theorem sum_mul_vt_mul_mul_u_eq_of_eq {U V Ω : Matrix d d ℝ} (σ : d → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hΩ : Ω = V * Uᵀ) :
    ∑ i : d, σ i * (Vᵀ * Ω * U) i i = ∑ i : d, σ i := by
  rw [(vt_mul_mul_u_eq_one_iff hU hV).mpr hΩ]
  simp

end OrthogonalHelpers

section OrthogonalProcrustes

variable {d n : Type*} [Fintype d] [DecidableEq d] [Fintype n]

/-- Left multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_orthogonal_mul {Ω : Matrix d d ℝ} (hΩ : Ωᵀ * Ω = 1) (A : Matrix d n ℝ) :
    ‖Ω * A‖ = ‖A‖ := by
  have hsq : ‖Ω * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Ωᵀ Ω A, hΩ, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Quadratic Frobenius expansion for left-action orthogonal Procrustes: for orthogonal `Ω`,
`‖Ω * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * frobeniusInner (Ω * A) B`. -/
theorem frobenius_mul_sub_sq_eq (A B : Matrix d n ℝ) {Ω : Matrix d d ℝ} (hΩ : Ωᵀ * Ω = 1) :
    ‖Ω * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * frobeniusInner (Ω * A) B := by
  rw [frobenius_mul_sub_eq_sub_mul_transpose,
    Matrix.frobenius_sub_mul_sq_eq Bᵀ Aᵀ (transpose_orthogonal_iff.mpr hΩ),
    frobenius_norm_transpose, frobenius_norm_transpose, Matrix.transpose_transpose,
    frobeniusInner_mul_eq_trace₃]
  have htr : (B * Aᵀ * Ωᵀ).trace = (Ω * (A * Bᵀ)).trace := by
    rw [← Matrix.trace_transpose (B * Aᵀ * Ωᵀ)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr]
  ring

/-- SVD trace reduction: when `A * Bᵀ = U * diagonal σ * Vᵀ`, the inner product
`frobeniusInner (Ω * A) B` equals `(diagonal σ * (Vᵀ * Ω * U)).trace`. -/
theorem frobeniusInner_mul_eq_trace_svd {A B : Matrix d n ℝ} {U V : Matrix d d ℝ} {σ : d → ℝ}
    (Ω : Matrix d d ℝ) (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) :
    frobeniusInner (Ω * A) B = (Matrix.diagonal σ * (Vᵀ * Ω * U)).trace := by
  rw [frobeniusInner_mul_eq_trace₃, hAB]
  calc (Ω * (U * Matrix.diagonal σ * Vᵀ)).trace
      = ((Ω * U * Matrix.diagonal σ) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Vᵀ * (Ω * U * Matrix.diagonal σ)).trace := Matrix.trace_mul_comm _ _
    _ = ((Vᵀ * Ω * U) * Matrix.diagonal σ).trace := by simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal σ * (Vᵀ * Ω * U)).trace := Matrix.trace_mul_comm _ _

/-- Left-action orthogonal Procrustes lower bound: for every orthogonal `Ω`,
`‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ) ≤ ‖Ω * A - B‖ ^ 2`. -/
theorem left_procrustes_sq_ge (A B : Matrix d n ℝ) {Ω : Matrix d d ℝ} (hΩ : Ωᵀ * Ω = 1) :
    ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ) ≤ ‖Ω * A - B‖ ^ 2 := by
  have hge := Matrix.frobenius_sub_mul_sq_ge Bᵀ Aᵀ (transpose_orthogonal_iff.mpr hΩ)
  rw [← frobenius_mul_sub_eq_sub_mul_transpose, frobenius_norm_transpose,
    frobenius_norm_transpose, Matrix.transpose_transpose,
    show B * Aᵀ = (A * Bᵀ)ᵀ by simp only [Matrix.transpose_mul, Matrix.transpose_transpose],
    Matrix.nuclearNorm_transpose] at hge
  linarith

/-- Characterization of left-action orthogonal Procrustes minimizers (squared form): an orthogonal
matrix `Ω` attains `‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)` if and only if
`Ω ∈ Matrix.traceMaximizerSet (A * Bᵀ)`. -/
theorem left_procrustes_sq_eq_iff_mem_traceMaximizerSet (A B : Matrix d n ℝ) {Ω : Matrix d d ℝ}
    (hΩ : Ωᵀ * Ω = 1) :
    ‖Ω * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ) ↔
      Ω ∈ Matrix.traceMaximizerSet (A * Bᵀ) := by
  have hiff := Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet Bᵀ Aᵀ
    (transpose_orthogonal_iff.mpr hΩ)
  rw [← frobenius_mul_sub_eq_sub_mul_transpose, frobenius_norm_transpose,
    frobenius_norm_transpose, Matrix.transpose_transpose,
    show B * Aᵀ = (A * Bᵀ)ᵀ by simp only [Matrix.transpose_mul, Matrix.transpose_transpose],
    Matrix.nuclearNorm_transpose, ← Matrix.mem_traceMaximizerSet_transpose_iff,
    add_comm (‖B‖ ^ 2) (‖A‖ ^ 2)] at hiff
  exact hiff

/-- Characterization of left-action orthogonal Procrustes minimizers (distance form): an
orthogonal matrix `Ω` attains `√(‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ))` if and only
if `Ω ∈ Matrix.traceMaximizerSet (A * Bᵀ)`. -/
theorem left_procrustes_eq_iff_mem_traceMaximizerSet (A B : Matrix d n ℝ) {Ω : Matrix d d ℝ}
    (hΩ : Ωᵀ * Ω = 1) :
    ‖Ω * A - B‖ = Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)) ↔
      Ω ∈ Matrix.traceMaximizerSet (A * Bᵀ) := by
  have hnonneg : 0 ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ) := by
    have hamgm := Matrix.two_mul_nuclearNorm_transpose_mul_le_sq_add_sq Bᵀ Aᵀ
    rw [frobenius_norm_transpose, frobenius_norm_transpose, Matrix.transpose_transpose,
      show B * Aᵀ = (A * Bᵀ)ᵀ by simp only [Matrix.transpose_mul, Matrix.transpose_transpose],
      Matrix.nuclearNorm_transpose] at hamgm
    linarith
  rw [← left_procrustes_sq_eq_iff_mem_traceMaximizerSet A B hΩ]
  constructor
  · intro h
    rw [h, Real.sq_sqrt hnonneg]
  · intro h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]

private lemma image_left_procrustes_eq {α : Type*} (f : ℝ → α) (A B : Matrix d n ℝ) :
    ((fun Ω ↦ f ‖Ω * A - B‖) '' {Ω : Matrix d d ℝ | Ωᵀ * Ω = 1}) =
      ((fun Q ↦ f ‖Bᵀ - Aᵀ * Q‖) '' {Q : Matrix d d ℝ | Qᵀ * Q = 1}) := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Ω, hΩ, rfl⟩
    exact ⟨Ωᵀ, transpose_orthogonal_iff.mpr hΩ,
      (congrArg f (frobenius_mul_sub_eq_sub_mul_transpose Ω A B)).symm⟩
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Qᵀ, transpose_orthogonal_iff.mpr hQ, ?_⟩
    rw [frobenius_mul_sub_eq_sub_mul_transpose, Matrix.transpose_transpose]

/-- Global left-action orthogonal Procrustes minimization (squared form): over the orthogonal
group `{Ω : Matrix d d ℝ | Ωᵀ * Ω = 1}`, the minimum of `‖Ω * A - B‖ ^ 2` is
`‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)`. -/
theorem isLeast_left_procrustes_sq_orthogonal (A B : Matrix d n ℝ) :
    IsLeast ((fun Ω ↦ ‖Ω * A - B‖ ^ 2) '' {Ω : Matrix d d ℝ | Ωᵀ * Ω = 1})
      (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)) := by
  rw [image_left_procrustes_eq (fun x ↦ x ^ 2) A B]
  have h := Matrix.isLeast_frobenius_sub_sq_orthogonal Bᵀ Aᵀ
  rwa [frobenius_norm_transpose, frobenius_norm_transpose, Matrix.transpose_transpose,
    show B * Aᵀ = (A * Bᵀ)ᵀ by simp only [Matrix.transpose_mul, Matrix.transpose_transpose],
    Matrix.nuclearNorm_transpose, add_comm (‖B‖ ^ 2) (‖A‖ ^ 2)] at h

/-- Global left-action orthogonal Procrustes minimization (distance form): over the orthogonal
group `{Ω : Matrix d d ℝ | Ωᵀ * Ω = 1}`, the minimum of `‖Ω * A - B‖` is
`√(‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ))`. -/
theorem isLeast_left_procrustes_orthogonal (A B : Matrix d n ℝ) :
    IsLeast ((fun Ω ↦ ‖Ω * A - B‖) '' {Ω : Matrix d d ℝ | Ωᵀ * Ω = 1})
      (Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ))) := by
  rw [image_left_procrustes_eq (fun x ↦ x) A B]
  have h := Matrix.isLeast_frobenius_sub_orthogonal Bᵀ Aᵀ
  rwa [frobenius_norm_transpose, frobenius_norm_transpose, Matrix.transpose_transpose,
    show B * Aᵀ = (A * Bᵀ)ᵀ by simp only [Matrix.transpose_mul, Matrix.transpose_transpose],
    Matrix.nuclearNorm_transpose, add_comm (‖B‖ ^ 2) (‖A‖ ^ 2)] at h

/-- Planar (`Fin 2`) specialization of global left-action orthogonal Procrustes minimization. -/
theorem isLeast_planar_procrustes_orthogonal (A B : Matrix (Fin 2) n ℝ) :
    IsLeast ((fun Ω ↦ ‖Ω * A - B‖) '' {Ω : Matrix (Fin 2) (Fin 2) ℝ | Ωᵀ * Ω = 1})
      (Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ))) :=
  isLeast_left_procrustes_orthogonal A B

/-- Given an SVD `A * Bᵀ = U * diagonal σ * Vᵀ` with nonnegative singular values, the matrix
`Ω = V * Uᵀ` is orthogonal and attains the global orthogonal Procrustes minimum. -/
theorem svd_minimizes_left_procrustes {A B : Matrix d n ℝ} {U V : Matrix d d ℝ} {σ : d → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) :
    (V * Uᵀ)ᵀ * (V * Uᵀ) = 1 ∧
      ‖(V * Uᵀ) * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ) := by
  have horth : (V * Uᵀ)ᵀ * (V * Uᵀ) = 1 := orthogonal_mul_transpose hU hV
  refine ⟨horth, (left_procrustes_sq_eq_iff_mem_traceMaximizerSet A B horth).mpr ?_⟩
  exact Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hU hV hσ hAB

/-- For Frobenius-normalized landmark matrices (`‖A‖ = 1` and `‖B‖ = 1`) with SVD
`A * Bᵀ = U * diagonal σ * Vᵀ`, the SVD minimizer `V * Uᵀ` achieves squared Procrustes distance
`2 - 2 * Matrix.nuclearNorm (A * Bᵀ)`. -/
theorem svd_minimizes_left_procrustes_of_norm_eq_one {A B : Matrix d n ℝ} {U V : Matrix d d ℝ}
    {σ : d → ℝ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) :
    ‖(V * Uᵀ) * A - B‖ ^ 2 = 2 - 2 * Matrix.nuclearNorm (A * Bᵀ) := by
  rw [(svd_minimizes_left_procrustes hU hV hσ hAB).2, hA, hB]
  ring

/-- When `(A * Bᵀ).det ≠ 0` and `A * Bᵀ = U * diagonal σ * Vᵀ`, `Ω = V * Uᵀ` is the unique
orthogonal matrix attaining the minimum squared Procrustes residual. -/
theorem left_procrustes_sq_eq_min_iff_eq_of_svd_of_det_ne_zero {A B : Matrix d n ℝ}
    {U V Ω : Matrix d d ℝ} {σ : d → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) (hdet : (A * Bᵀ).det ≠ 0)
    (hΩ : Ωᵀ * Ω = 1) :
    ‖Ω * A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ) ↔ Ω = V * Uᵀ := by
  rw [left_procrustes_sq_eq_iff_mem_traceMaximizerSet A B hΩ,
    Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hU hV hσ hAB hdet,
    Set.mem_singleton_iff]

/-- When `(A * Bᵀ).det ≠ 0` and `A * Bᵀ = U * diagonal σ * Vᵀ`, `Ω = V * Uᵀ` is the unique
orthogonal matrix attaining the minimum Procrustes distance. -/
theorem left_procrustes_eq_min_iff_eq_of_svd_of_det_ne_zero {A B : Matrix d n ℝ}
    {U V Ω : Matrix d d ℝ} {σ : d → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) (hdet : (A * Bᵀ).det ≠ 0)
    (hΩ : Ωᵀ * Ω = 1) :
    ‖Ω * A - B‖ = Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)) ↔
      Ω = V * Uᵀ := by
  rw [left_procrustes_eq_iff_mem_traceMaximizerSet A B hΩ,
    Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hU hV hσ hAB hdet,
    Set.mem_singleton_iff]

/-- Unique solvability of left-action orthogonal Procrustes when `(A * Bᵀ).det ≠ 0`: `V * Uᵀ` is
the unique orthogonal matrix minimizing `Ω ↦ ‖Ω * A - B‖` over `{Ω | Ωᵀ * Ω = 1}`. -/
theorem existsUnique_left_procrustes_orthogonal_of_svd_of_det_ne_zero {A B : Matrix d n ℝ}
    {U V : Matrix d d ℝ} {σ : d → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) (hdet : (A * Bᵀ).det ≠ 0) :
    ∃! Ω : Matrix d d ℝ, Ωᵀ * Ω = 1 ∧
      ∀ Ω' : Matrix d d ℝ, Ω'ᵀ * Ω' = 1 → ‖Ω * A - B‖ ≤ ‖Ω' * A - B‖ := by
  have hleast := isLeast_left_procrustes_orthogonal A B
  have hVU_orth : (V * Uᵀ)ᵀ * (V * Uᵀ) = 1 := orthogonal_mul_transpose hU hV
  have hVU_val : ‖(V * Uᵀ) * A - B‖ =
      Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)) :=
    (left_procrustes_eq_min_iff_eq_of_svd_of_det_ne_zero hU hV hσ hAB hdet hVU_orth).mpr rfl
  refine ⟨V * Uᵀ, ⟨hVU_orth, fun Ω' hΩ' ↦ ?_⟩, fun Ω ⟨hΩ, hmin⟩ ↦ ?_⟩
  · rw [hVU_val]
    exact hleast.2 ⟨Ω', hΩ', rfl⟩
  · refine (left_procrustes_eq_min_iff_eq_of_svd_of_det_ne_zero hU hV hσ hAB hdet hΩ).mp ?_
    exact le_antisymm (hVU_val ▸ hmin (V * Uᵀ) hVU_orth) (hleast.2 ⟨Ω, hΩ, rfl⟩)

end OrthogonalProcrustes

/-! ### 3. Proper Rotations (`SO(d)` / `SO(2)`) vs. Orthogonal Reflections -/

section ProperRotationDefs

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A square real matrix `R` is a proper rotation (`R ∈ SO(d)`) if it is orthogonal
(`Rᵀ * R = 1`) and orientation-preserving (`R.det = 1`). -/
def IsProperRotation (R : Matrix d d ℝ) : Prop :=
  Rᵀ * R = 1 ∧ R.det = 1

/-- Definitional expansion of `Papers.arxiv_2107_05139.IsProperRotation`. -/
theorem isProperRotation_def (R : Matrix d d ℝ) :
    IsProperRotation R = (Rᵀ * R = 1 ∧ R.det = 1) := rfl

@[simp, grind =]
theorem isProperRotation_iff {R : Matrix d d ℝ} :
    IsProperRotation R ↔ Rᵀ * R = 1 ∧ R.det = 1 := Iff.rfl

/-- The identity matrix is a proper rotation. -/
theorem isProperRotation_one : IsProperRotation (1 : Matrix d d ℝ) := by
  simp [isProperRotation_iff]

/-- If `C = U * diagonal σ * Vᵀ` is a real SVD with nonnegative singular values and strictly
positive determinant `0 < C.det`, then `V * Uᵀ` is a proper rotation (`det = 1`). -/
theorem isProperRotation_mul_transpose_of_svd_of_det_pos {C U V : Matrix d d ℝ} {σ : d → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hC : C = U * Matrix.diagonal σ * Vᵀ) (hdet : 0 < C.det) :
    IsProperRotation (V * Uᵀ) := by
  have horth : (V * Uᵀ)ᵀ * (V * Uᵀ) = 1 := orthogonal_mul_transpose hU hV
  refine ⟨horth, ?_⟩
  have hσ_pos : ∀ i : d, 0 < σ i := fun i ↦ lt_of_le_of_ne (hσ i) fun h0 ↦ hdet.ne' <| by
    rw [hC, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i) h0.symm, mul_zero, zero_mul]
  have hprod_pos : 0 < ∏ i : d, σ i := Finset.prod_pos fun i _ ↦ hσ_pos i
  have hdet_eq : C.det = (V * Uᵀ).det * ∏ i : d, σ i := by
    rw [hC, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
      Matrix.det_mul, Matrix.det_transpose]
    ring
  have hVU_pos : 0 < (V * Uᵀ).det := by
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hprod_pos.le]
  rcases det_eq_one_or_neg_one_of_orthogonal horth with h1 | hneg1
  · exact h1
  · linarith

end ProperRotationDefs

section ProperRotationProcrustes

variable {d n : Type*} [Fintype d] [DecidableEq d] [Fintype n]

/-- Repaired proper-rotation Procrustes minimization (squared form): whenever
`0 < (A * Bᵀ).det`, minimizing `‖R * A - B‖ ^ 2` over `SO(d)` achieves the unconstrained `O(d)`
minimum `‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)`. -/
theorem isLeast_left_procrustes_sq_properRotation_of_det_pos {A B : Matrix d n ℝ}
    (hdet : 0 < (A * Bᵀ).det) :
    IsLeast ((fun R ↦ ‖R * A - B‖ ^ 2) '' {R : Matrix d d ℝ | IsProperRotation R})
      (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hAB⟩ := Matrix.exists_real_svd (A * Bᵀ)
  refine ⟨⟨V * Uᵀ, isProperRotation_mul_transpose_of_svd_of_det_pos hU hV hσ hAB hdet,
    (svd_minimizes_left_procrustes hU hV hσ hAB).2⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact left_procrustes_sq_ge A B hR.1

/-- Repaired proper-rotation Procrustes minimization (distance form): whenever
`0 < (A * Bᵀ).det`, minimizing `‖R * A - B‖` over `SO(d)` achieves the unconstrained `O(d)`
minimum `√(‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ))`. -/
theorem isLeast_left_procrustes_properRotation_of_det_pos {A B : Matrix d n ℝ}
    (hdet : 0 < (A * Bᵀ).det) :
    IsLeast ((fun R ↦ ‖R * A - B‖) '' {R : Matrix d d ℝ | IsProperRotation R})
      (Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ))) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hAB⟩ := Matrix.exists_real_svd (A * Bᵀ)
  have hrot := isProperRotation_mul_transpose_of_svd_of_det_pos hU hV hσ hAB hdet
  have hval := (left_procrustes_eq_min_iff_eq_of_svd_of_det_ne_zero hU hV hσ hAB hdet.ne'
    hrot.1).mpr rfl
  refine ⟨⟨V * Uᵀ, hrot, hval⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact (isLeast_left_procrustes_orthogonal A B).2 ⟨R, hR.1, rfl⟩

/-- Repaired proper-rotation uniqueness criterion: when `A * Bᵀ = U * diagonal σ * Vᵀ` has
`0 < (A * Bᵀ).det`, a proper rotation `R` attains the minimum Procrustes distance if and only if
`R = V * Uᵀ`. -/
theorem left_procrustes_properRotation_eq_min_iff_eq_of_svd_of_det_pos {A B : Matrix d n ℝ}
    {U V R : Matrix d d ℝ} {σ : d → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) (hdet : 0 < (A * Bᵀ).det)
    (hR : IsProperRotation R) :
    ‖R * A - B‖ = Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)) ↔
      R = V * Uᵀ :=
  left_procrustes_eq_min_iff_eq_of_svd_of_det_ne_zero hU hV hσ hAB hdet.ne' hR.1

/-- Repaired unique solvability over `SO(d)`: when `A * Bᵀ = U * diagonal σ * Vᵀ` with
`0 < (A * Bᵀ).det`, `V * Uᵀ` is a proper rotation and uniquely minimizes `‖R * A - B‖` over
`{R | IsProperRotation R}`. -/
theorem existsUnique_left_procrustes_properRotation_of_svd_of_det_pos {A B : Matrix d n ℝ}
    {U V : Matrix d d ℝ} {σ : d → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) (hdet : 0 < (A * Bᵀ).det) :
    IsProperRotation (V * Uᵀ) ∧
      (∀ R : Matrix d d ℝ, IsProperRotation R → ‖(V * Uᵀ) * A - B‖ ≤ ‖R * A - B‖) ∧
      ∀ R : Matrix d d ℝ, IsProperRotation R →
        (∀ R' : Matrix d d ℝ, IsProperRotation R' → ‖R * A - B‖ ≤ ‖R' * A - B‖) →
        R = V * Uᵀ := by
  have hrot := isProperRotation_mul_transpose_of_svd_of_det_pos hU hV hσ hAB hdet
  have hleast := isLeast_left_procrustes_properRotation_of_det_pos hdet
  have hval : ‖(V * Uᵀ) * A - B‖ =
      Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * Matrix.nuclearNorm (A * Bᵀ)) :=
    (left_procrustes_properRotation_eq_min_iff_eq_of_svd_of_det_pos hU hV hσ hAB hdet hrot).mpr rfl
  refine ⟨hrot, fun R hR ↦ hval ▸ hleast.2 ⟨R, hR, rfl⟩, fun R hR hmin ↦ ?_⟩
  refine (left_procrustes_properRotation_eq_min_iff_eq_of_svd_of_det_pos
    hU hV hσ hAB hdet hR).mp ?_
  exact le_antisymm (hval ▸ hmin (V * Uᵀ) hrot) (hleast.2 ⟨R, hR, rfl⟩)

/-- Planar (`Fin 2` / `SO(2)`) specialization of the repaired proper-rotation Procrustes theorem. -/
theorem planar_properRotation_procrustes_of_svd_of_det_pos {A B : Matrix (Fin 2) n ℝ}
    {U V : Matrix (Fin 2) (Fin 2) ℝ} {σ : Fin 2 → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hAB : A * Bᵀ = U * Matrix.diagonal σ * Vᵀ) (hdet : 0 < (A * Bᵀ).det) :
    IsProperRotation (V * Uᵀ) ∧
      (∀ R : Matrix (Fin 2) (Fin 2) ℝ, IsProperRotation R →
        ‖(V * Uᵀ) * A - B‖ ≤ ‖R * A - B‖) ∧
      ∀ R : Matrix (Fin 2) (Fin 2) ℝ, IsProperRotation R →
        (∀ R' : Matrix (Fin 2) (Fin 2) ℝ, IsProperRotation R' → ‖R * A - B‖ ≤ ‖R' * A - B‖) →
        R = V * Uᵀ :=
  existsUnique_left_procrustes_properRotation_of_svd_of_det_pos hU hV hσ hAB hdet

end ProperRotationProcrustes

/-! ### 4. Concrete Centered Unit-Norm 2D Reflection Counterexample (`O(2)` vs. `SO(2)`) -/

section ReflectionCounterexample

/-- Planar mirror reflection matrix `diagonal ![1, -1]` across the horizontal axis. -/
def reflectionDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- Definitional expansion of `Papers.arxiv_2107_05139.reflectionDiag`. -/
theorem reflectionDiag_def : reflectionDiag = Matrix.diagonal ![1, -1] := rfl

/-- Centered, unit-Frobenius-norm 3-landmark configuration in `ℝ²` with rows `(1/2, -1/2, 0)` and
`(0, 1/2, -1/2)`. -/
def reflectionLandmarkA : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => -(1 / 2)
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 1 / 2
    | 1, 2 => -(1 / 2)

/-- Definitional expansion of `Papers.arxiv_2107_05139.reflectionLandmarkA`. -/
theorem reflectionLandmarkA_def :
    reflectionLandmarkA = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / 2
      | 0, 1 => -(1 / 2)
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => 1 / 2
      | 1, 2 => -(1 / 2) := rfl

/-- Mirror-reflected 3-landmark configuration `reflectionDiag * reflectionLandmarkA` in `ℝ²`. -/
def reflectionLandmarkB : Matrix (Fin 2) (Fin 3) ℝ :=
  reflectionDiag * reflectionLandmarkA

/-- Definitional expansion of `Papers.arxiv_2107_05139.reflectionLandmarkB`. -/
theorem reflectionLandmarkB_def :
    reflectionLandmarkB = reflectionDiag * reflectionLandmarkA := rfl

/-- `reflectionDiag` is orthogonal (`reflectionDiagᵀ * reflectionDiag = 1`). -/
theorem reflectionDiag_orthogonal : reflectionDiagᵀ * reflectionDiag = 1 := by
  rw [reflectionDiag_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- `reflectionDiag` has determinant `-1`. -/
@[simp]
theorem det_reflectionDiag : reflectionDiag.det = -1 := by
  rw [reflectionDiag_def, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

/-- `reflectionDiag` is an improper reflection, not a proper rotation in `SO(2)`. -/
theorem not_isProperRotation_reflectionDiag : ¬ IsProperRotation reflectionDiag := by
  rw [isProperRotation_iff, det_reflectionDiag]
  norm_num

/-- `reflectionLandmarkA` is centered at the origin. -/
@[simp]
theorem centerLandmarks_reflectionLandmarkA :
    centerLandmarks reflectionLandmarkA = reflectionLandmarkA := by
  rw [centerLandmarks_eq_self_iff]
  intro i
  fin_cases i <;>
    · rw [Fin.sum_univ_three]
      norm_num [reflectionLandmarkA_def]

/-- `reflectionLandmarkB` is centered at the origin. -/
@[simp]
theorem centerLandmarks_reflectionLandmarkB :
    centerLandmarks reflectionLandmarkB = reflectionLandmarkB := by
  rw [reflectionLandmarkB_def, centerLandmarks_mul, centerLandmarks_reflectionLandmarkA]

/-- `reflectionLandmarkA` has unit Frobenius norm (`‖reflectionLandmarkA‖ = 1`). -/
@[simp]
theorem norm_reflectionLandmarkA : ‖reflectionLandmarkA‖ = 1 := by
  have hsq : ‖reflectionLandmarkA‖ ^ 2 = 1 := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three]
    norm_num [reflectionLandmarkA_def]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

/-- `reflectionLandmarkB` has unit Frobenius norm (`‖reflectionLandmarkB‖ = 1`). -/
@[simp]
theorem norm_reflectionLandmarkB : ‖reflectionLandmarkB‖ = 1 := by
  rw [reflectionLandmarkB_def, frobenius_norm_orthogonal_mul reflectionDiag_orthogonal,
    norm_reflectionLandmarkA]

/-- The cross-covariance matrix `reflectionLandmarkA * reflectionLandmarkBᵀ` has strictly negative
determinant (`-3 / 16 < 0`). -/
theorem det_reflectionLandmarkA_mul_transpose_lt_zero :
    (reflectionLandmarkA * reflectionLandmarkBᵀ).det < 0 := by
  have hdet : (reflectionLandmarkA * reflectionLandmarkBᵀ).det = -(3 / 16 : ℝ) := by
    rw [reflectionLandmarkB_def, Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      reflectionDiag_def, reflectionLandmarkA_def, Matrix.diagonal, Matrix.of_apply]
    norm_num
  linarith

/-- Applying `reflectionDiag` aligns `reflectionLandmarkA` with `reflectionLandmarkB` with zero
Frobenius error. -/
@[simp]
theorem norm_reflectionDiag_mul_reflectionLandmarkA_sub :
    ‖reflectionDiag * reflectionLandmarkA - reflectionLandmarkB‖ = 0 := by
  rw [reflectionLandmarkB_def, sub_self, norm_zero]

private lemma eq_reflectionDiag_of_mul_reflectionLandmarkA_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : M * reflectionLandmarkA = reflectionLandmarkB) :
    M = reflectionDiag := by
  ext i j
  have h0 := congrFun (congrFun h i) 0
  have h2 := congrFun (congrFun h i) 2
  simp only [reflectionLandmarkB_def, Matrix.mul_apply, Fin.sum_univ_two, reflectionLandmarkA_def,
    Matrix.of_apply, mul_zero, add_zero, zero_add] at h0 h2
  fin_cases j
  · dsimp only
    rw [Fin.zero_eta]
    linarith
  · dsimp only
    rw [Fin.mk_one]
    linarith

/-- An orthogonal matrix `Ω ∈ O(2)` minimizes `‖Ω * reflectionLandmarkA - reflectionLandmarkB‖`
over `O(2)` if and only if `Ω = reflectionDiag` (which has `det = -1` and error `0`). -/
theorem orthogonal_minimizer_iff_eq_reflectionDiag {Ω : Matrix (Fin 2) (Fin 2) ℝ}
    (hΩ : Ωᵀ * Ω = 1) :
    (∀ Ω' : Matrix (Fin 2) (Fin 2) ℝ, Ω'ᵀ * Ω' = 1 →
      ‖Ω * reflectionLandmarkA - reflectionLandmarkB‖ ≤
        ‖Ω' * reflectionLandmarkA - reflectionLandmarkB‖) ↔
      Ω = reflectionDiag := by
  constructor
  · intro hmin
    have hle : ‖Ω * reflectionLandmarkA - reflectionLandmarkB‖ ≤ 0 := by
      simpa only [norm_reflectionDiag_mul_reflectionLandmarkA_sub] using
        hmin reflectionDiag reflectionDiag_orthogonal
    have hzero : ‖Ω * reflectionLandmarkA - reflectionLandmarkB‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    exact eq_reflectionDiag_of_mul_reflectionLandmarkA_eq
      (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  · rintro rfl Ω' _
    rw [norm_reflectionDiag_mul_reflectionLandmarkA_sub]
    exact norm_nonneg _

/-- `reflectionDiag` is the unique `O(2)` Procrustes minimizer aligning `reflectionLandmarkA` with
`reflectionLandmarkB`. -/
theorem existsUnique_orthogonal_minimizer_reflectionLandmark :
    ∃! Ω : Matrix (Fin 2) (Fin 2) ℝ, Ωᵀ * Ω = 1 ∧
      ∀ Ω' : Matrix (Fin 2) (Fin 2) ℝ, Ω'ᵀ * Ω' = 1 →
        ‖Ω * reflectionLandmarkA - reflectionLandmarkB‖ ≤
          ‖Ω' * reflectionLandmarkA - reflectionLandmarkB‖ := by
  refine ⟨reflectionDiag, ⟨reflectionDiag_orthogonal,
    (orthogonal_minimizer_iff_eq_reflectionDiag reflectionDiag_orthogonal).mpr rfl⟩, ?_⟩
  rintro Ω ⟨hΩ, hmin⟩
  exact (orthogonal_minimizer_iff_eq_reflectionDiag hΩ).mp hmin

/-- The contraction trace-maximizer set of `reflectionLandmarkA * reflectionLandmarkBᵀ` is the
singleton `{reflectionDiag}`. -/
theorem traceMaximizerSet_reflectionLandmark :
    Matrix.traceMaximizerSet (reflectionLandmarkA * reflectionLandmarkBᵀ) = {reflectionDiag} := by
  have hmem : reflectionDiag ∈
      Matrix.traceMaximizerSet (reflectionLandmarkA * reflectionLandmarkBᵀ) := by
    rw [← left_procrustes_sq_eq_iff_mem_traceMaximizerSet reflectionLandmarkA reflectionLandmarkB
      reflectionDiag_orthogonal]
    have hge := left_procrustes_sq_ge reflectionLandmarkA reflectionLandmarkB
      reflectionDiag_orthogonal
    have hnonneg : 0 ≤ ‖reflectionLandmarkA‖ ^ 2 + ‖reflectionLandmarkB‖ ^ 2 -
        2 * Matrix.nuclearNorm (reflectionLandmarkA * reflectionLandmarkBᵀ) := by
      have hamgm := Matrix.two_mul_nuclearNorm_transpose_mul_le_sq_add_sq
        reflectionLandmarkBᵀ reflectionLandmarkAᵀ
      rw [frobenius_norm_transpose, frobenius_norm_transpose, Matrix.transpose_transpose,
        show reflectionLandmarkB * reflectionLandmarkAᵀ =
          (reflectionLandmarkA * reflectionLandmarkBᵀ)ᵀ by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose],
        Matrix.nuclearNorm_transpose] at hamgm
      linarith
    rw [norm_reflectionDiag_mul_reflectionLandmarkA_sub] at hge ⊢
    linarith
  have hsub :=
    (Matrix.subsingleton_traceMaximizerSet_iff_det_ne_zero
      (reflectionLandmarkA * reflectionLandmarkBᵀ)).mpr
      det_reflectionLandmarkA_mul_transpose_lt_zero.ne
  ext P
  exact ⟨fun hP ↦ Set.mem_singleton_iff.mpr (hsub hP hmem),
    fun hP ↦ Set.mem_singleton_iff.mp hP ▸ hmem⟩

/-- Every proper rotation `R ∈ SO(2)` (`IsProperRotation R`) incurs strictly positive Procrustes
alignment error `0 < ‖R * reflectionLandmarkA - reflectionLandmarkB‖`, whereas the improper
reflection `reflectionDiag ∈ O(2)` achieves error `0`. -/
theorem norm_mul_reflectionLandmark_sub_pos_of_isProperRotation {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : IsProperRotation R) :
    0 < ‖R * reflectionLandmarkA - reflectionLandmarkB‖ := by
  refine norm_pos_iff.mpr fun hsub ↦ not_isProperRotation_reflectionDiag ?_
  rwa [← eq_reflectionDiag_of_mul_reflectionLandmarkA_eq (sub_eq_zero.mp hsub)]

end ReflectionCounterexample

end Papers.arxiv_2107_05139

end
