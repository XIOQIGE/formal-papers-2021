module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yandong Shi, Hayoung Choi, Yuanming Shi,
   Yong Zhou, "Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical
   Guarantee", arXiv:2106.10426 (v1), https://arxiv.org/abs/2106.10426. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Realification, Mixed Row Norms, and Multidimensional Shrinkage-Thresholding

Foundational definitions for the formalization of Shi, Choi, Shi, and Zhou (`arXiv:2106.10426v1`):
complex-to-real block transformation preserving matrix products and Frobenius norms via
`TauCeti`'s `Matrix.realify` and vertical stacking `realifyMat`, canonical isometric identification
of `Matrix m n ℝ` with `PiLp 2`, bridges to `PaperLib.Analysis.Matrix.SparsityNorm` and
`PaperLib.LinearAlgebra.TensorUnfolding.MatrixSpectral` (`Matrix.rowVec`, `Matrix.rowL2Norm`,
`Matrix.nonzeroRowFinset`, `Matrix.rowL2L1Norm`), complex mixed $\ell_{2,1}$ norm, and the
multidimensional shrinkage-thresholding operator (MSTO) defined via
`Optimization.blockSoftThreshold`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10426.realifyMat`, `Papers.arxiv_2106_10426.realify_mul_realifyMat`,
  `Papers.arxiv_2106_10426.realify_mmv_iff`, `Papers.arxiv_2106_10426.frobenius_realifyMat`.
- `Papers.arxiv_2106_10426.matRowPiLpEquiv`,
  `Papers.arxiv_2106_10426.weightedGroupL21_matRowPiLpEquiv`,
  `Papers.arxiv_2106_10426.frobenius_norm_sq_eq_sum_rowL2Norm_sq`,
  `Papers.arxiv_2106_10426.frobenius_norm_le_rowL2L1Norm`,
  `Papers.arxiv_2106_10426.colL2Norm_le_rowL2L1Norm`,
  `Papers.arxiv_2106_10426.complexMixedL21Norm`.
- `Papers.arxiv_2106_10426.msto`, `Papers.arxiv_2106_10426.msto_row_eq`,
  `Papers.arxiv_2106_10426.msto_row_subdifferential_spec`.

## Source correspondence

Corresponds to `LISTA.tex` (`arXiv:2106.10426v1`):
- Section I-B (Notations) and Eq. `\eqref{realmmv}`: `realifyMat`, `Matrix.realify`,
  `Matrix.rowL2Norm`, `Matrix.nonzeroRowFinset`, `Matrix.rowL2L1Norm`, `complexMixedL21Norm`.
- Section II-C, Eq. (6) (MSTO): `msto`, `msto_row_eq`, `msto_row_subdifferential_spec`.

## Formalization Notes

None in this module.
-/

public section

namespace Matrix

abbrev rowVec {m n : Type*} (A : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n :=
  PaperLib.Matrix.rowVec A i

end Matrix

namespace Papers.arxiv_2106_10426

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

section Realification

variable {l m n : Type*}

/-- Complex-to-real vertical block stacking `[Re X; Im X]` of a complex matrix. -/
noncomputable def realifyMat (X : Matrix m n ℂ) : Matrix (m ⊕ m) n ℝ :=
  Matrix.fromRows (X.map Complex.re) (X.map Complex.im)

/-- Definitional formula for `realifyMat`. -/
lemma realifyMat_def (X : Matrix m n ℂ) :
    realifyMat X = Matrix.fromRows (X.map Complex.re) (X.map Complex.im) := by rfl

@[simp]
lemma realifyMat_apply_inl (X : Matrix m n ℂ) (i : m) (j : n) :
    realifyMat X (Sum.inl i) j = (X i j).re := by rfl

@[simp]
lemma realifyMat_apply_inr (X : Matrix m n ℂ) (i : m) (j : n) :
    realifyMat X (Sum.inr i) j = (X i j).im := by rfl

@[simp]
lemma realifyMat_zero : realifyMat (0 : Matrix m n ℂ) = 0 := by
  ext (i | i) j <;> simp

@[simp]
lemma realifyMat_add (X Y : Matrix m n ℂ) :
    realifyMat (X + Y) = realifyMat X + realifyMat Y := by
  ext (i | i) j <;> simp

@[simp]
lemma realifyMat_neg (X : Matrix m n ℂ) : realifyMat (-X) = -realifyMat X := by
  ext (i | i) j <;> simp

@[simp]
lemma realifyMat_sub (X Y : Matrix m n ℂ) :
    realifyMat (X - Y) = realifyMat X - realifyMat Y := by
  ext (i | i) j <;> simp

/-- `realifyMat` is injective. -/
theorem realifyMat_injective : Function.Injective (@realifyMat m n) := by
  intro X Y h
  ext i j
  refine Complex.ext ?_ ?_
  · simpa using congrFun (congrFun h (Sum.inl i)) j
  · simpa using congrFun (congrFun h (Sum.inr i)) j

/-- Matrix multiplication commutes with complex-to-real counterpart formation (`Matrix.realify`). -/
theorem realify_mul_realifyMat [Fintype m] (S : Matrix l m ℂ) (X : Matrix m n ℂ) :
    S.realify * realifyMat X = realifyMat (S * X) := by
  ext (i | i) j
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
      Matrix.realify_apply_inl_inr, realifyMat_apply_inl, realifyMat_apply_inr, Complex.mul_re,
      Complex.re_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by simp; ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.realify_apply_inr_inl,
      Matrix.realify_apply_inr_inr, realifyMat_apply_inl, realifyMat_apply_inr, Complex.mul_im,
      Complex.im_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by simp; ring

/-- The complex linear observation equation `Y = S * X + Z` is equivalent to its realified
counterpart `realifyMat Y = S.realify * realifyMat X + realifyMat Z`. -/
theorem realify_mmv_iff [Fintype m] (S : Matrix l m ℂ) (X : Matrix m n ℂ)
    (Y Z : Matrix l n ℂ) :
    Y = S * X + Z ↔ realifyMat Y = S.realify * realifyMat X + realifyMat Z := by
  rw [realify_mul_realifyMat, ← realifyMat_add]
  exact realifyMat_injective.eq_iff.symm

/-- Realification preserves Frobenius norms identically. -/
theorem frobenius_realifyMat [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    ‖realifyMat X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Matrix.frobenius_norm_sq_eq_sum_normSq]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Fintype.sum_sum_type, realifyMat_apply_inl, realifyMat_apply_inr, Real.norm_eq_abs,
    Real.rpow_two, sq_abs, Complex.normSq_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The `Sum.inl j` column of `S.realify` has the same squared Euclidean norm as column `j`
of `S`. -/
theorem col_sq_sum_realify_inl [Fintype l] (S : Matrix l m ℂ) (j : m) :
    ∑ i : l ⊕ l, (S.realify i (Sum.inl j)) ^ 2 = ∑ i : l, ‖S i j‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inl,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by simp; ring

/-- The `Sum.inr j` column of `S.realify` has the same squared Euclidean norm as column `j`
of `S`. -/
theorem col_sq_sum_realify_inr [Fintype l] (S : Matrix l m ℂ) (j : m) :
    ∑ i : l ⊕ l, (S.realify i (Sum.inr j)) ^ 2 = ∑ i : l, ‖S i j‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inr,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by simp; ring

end Realification

section CanonicalRowBridges

variable {m n p : Type*}

/-- Row addition identity for `Matrix.rowVec`. -/
lemma rowVec_add (X Y : Matrix m n ℝ) (i : m) :
    (X + Y).rowVec i = X.rowVec i + Y.rowVec i := rfl

/-- Row subtraction identity for `Matrix.rowVec`. -/
lemma rowVec_sub (X Y : Matrix m n ℝ) (i : m) :
    (X - Y).rowVec i = X.rowVec i - Y.rowVec i := rfl

/-- Row scalar-multiplication identity for `Matrix.rowVec`. -/
lemma rowVec_smul (c : ℝ) (X : Matrix m n ℝ) (i : m) :
    (c • X).rowVec i = c • X.rowVec i := rfl

/-- `X.rowVec i = 0` if and only if row `X i = 0`. -/
lemma rowVec_eq_zero_iff (X : Matrix m n ℝ) (i : m) : X.rowVec i = 0 ↔ X i = 0 := by
  constructor
  · intro h
    ext j
    exact congrArg (fun v : EuclideanSpace ℝ n ↦ v j) h
  · intro h
    ext j
    simp [h]

/-- Identification of `Matrix.rowL2Norm` with `‖X.rowVec i‖`. -/
lemma rowL2Norm_eq_norm_rowVec [Fintype n] (X : Matrix m n ℝ) (i : m) :
    X.rowL2Norm i = ‖X.rowVec i‖ :=
  Matrix.rowL2Norm_eq_norm_toLp X i

/-- Canonical linear isometry equivalence between `Matrix m n ℝ` (with Frobenius norm) and the
block Hilbert product `PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n)`. -/
noncomputable def matRowPiLpEquiv (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ ≃ₗᵢ[ℝ] PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n) where
  toFun X := WithLp.toLp 2 (fun i ↦ X.rowVec i)
  invFun x := Matrix.of fun i j ↦ x i j
  left_inv X := by ext i j; rfl
  right_inv x := by ext i j; rfl
  map_add' X Y := by ext i j; rfl
  map_smul' c X := by ext i j; rfl
  norm_map' X := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    rw [← PaperLib.Matrix.frobNorm_eq_frobenius_norm,
      PaperLib.Matrix.frobNorm_sq_eq_sum_row_norm_sq]
    rfl

@[simp]
lemma matRowPiLpEquiv_apply [Fintype m] [Fintype n] (X : Matrix m n ℝ) (i : m) :
    matRowPiLpEquiv m n X i = X.rowVec i := by rfl

@[simp]
lemma matRowPiLpEquiv_symm_apply [Fintype m] [Fintype n]
    (x : PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ n)) (i : m) (j : n) :
    (matRowPiLpEquiv m n).symm x i j = x i j := by rfl

/-- Bridges `Optimization.weightedGroupL21 1 (matRowPiLpEquiv m n X)` directly to canonical
`Matrix.rowL2L1Norm`. -/
theorem weightedGroupL21_matRowPiLpEquiv [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    Optimization.weightedGroupL21 1 (matRowPiLpEquiv m n X) = X.rowL2L1Norm := by
  simp only [Optimization.weightedGroupL21_def, one_mul, Matrix.rowL2L1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matRowPiLpEquiv_apply, ← rowL2Norm_eq_norm_rowVec]

/-- Squared Frobenius norm as the sum of squared `Matrix.rowL2Norm` values. -/
theorem frobenius_norm_sq_eq_sum_rowL2Norm_sq [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = ∑ i : m, X.rowL2Norm i ^ 2 := by
  rw [← PaperLib.Matrix.frobNorm_eq_frobenius_norm,
    PaperLib.Matrix.frobNorm_sq_eq_sum_row_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowL2Norm_eq_norm_rowVec]

/-- Each row Euclidean norm is bounded by the Frobenius norm. -/
theorem rowL2Norm_le_frobenius [Fintype m] [Fintype n] (X : Matrix m n ℝ) (i : m) :
    X.rowL2Norm i ≤ ‖X‖ := by
  have hsq : X.rowL2Norm i ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_rowL2Norm_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (X.rowL2Norm j)) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Scalar multiplication shrinks or preserves `Matrix.nonzeroRowFinset`. -/
lemma nonzeroRowFinset_smul_subset [Fintype m] (c : ℝ) (X : Matrix m n ℝ) :
    (c • X).nonzeroRowFinset ⊆ X.nonzeroRowFinset := by
  intro i hi
  rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hi ⊢
  intro hX
  apply hi
  ext j
  have hXj : X i j = 0 := congrFun hX j
  simp [hXj]

/-- Nonzero scalar multiplication preserves `Matrix.nonzeroRowFinset` identically. -/
lemma nonzeroRowFinset_smul_eq [Fintype m] {c : ℝ} (hc : c ≠ 0) (X : Matrix m n ℝ) :
    (c • X).nonzeroRowFinset = X.nonzeroRowFinset := by
  ext i
  simp only [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, ne_eq]
  constructor <;> intro h h0
  · apply h
    ext j
    have h0j : X i j = 0 := congrFun h0 j
    simp [h0j]
  · apply h
    ext j
    have hsm := congrFun h0 j
    simp only [Matrix.row_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_eq_zero] at hsm
    exact hsm.resolve_left hc

/-- Scalar multiplication does not increase the nonzero row count. -/
lemma card_nonzeroRowFinset_smul_le [Fintype m] (c : ℝ) (X : Matrix m n ℝ) :
    (c • X).nonzeroRowFinset.card ≤ X.nonzeroRowFinset.card :=
  Finset.card_le_card (nonzeroRowFinset_smul_subset c X)

/-- Sum over a superset of `X.nonzeroRowFinset` equals `X.rowL2L1Norm`. -/
theorem rowL2L1Norm_eq_sum_support [Fintype m] [Fintype n] {X : Matrix m n ℝ} {s : Finset m}
    (hs : X.nonzeroRowFinset ⊆ s) :
    X.rowL2L1Norm = ∑ i ∈ s, X.rowL2Norm i := by
  rw [Matrix.rowL2L1Norm_def]
  exact (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by
    have h0 : i ∉ X.nonzeroRowFinset := fun hmem ↦ his (hs hmem)
    rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, not_not] at h0
    exact (Matrix.rowL2Norm_eq_zero_iff X i).mpr h0).symm

/-- Frobenius norm is bounded by `Matrix.rowL2L1Norm`: `‖X‖_F ≤ X.rowL2L1Norm`. -/
theorem frobenius_norm_le_rowL2L1Norm [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ‖X‖ ≤ X.rowL2L1Norm := by
  refine le_of_sq_le_sq ?_ (Matrix.rowL2L1Norm_nonneg X)
  rw [frobenius_norm_sq_eq_sum_rowL2Norm_sq, Matrix.rowL2L1Norm_def]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Matrix.rowL2Norm_nonneg X i

/-- Each column Euclidean norm `W.colL2Norm j` is bounded by `W.rowL2L1Norm`. -/
theorem colL2Norm_le_rowL2L1Norm [Fintype m] [Fintype n] (W : Matrix m n ℝ) (j : n) :
    W.colL2Norm j ≤ W.rowL2L1Norm := by
  have h1 : W.colL2Norm j ≤ ∑ i : m, |W i j| := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ ↦ abs_nonneg (W i j))
    rw [Matrix.colL2Norm_sq]
    simpa [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset m))
        (f := fun i ↦ |W i j|) (fun _ _ ↦ abs_nonneg _))
  refine h1.trans ?_
  rw [Matrix.rowL2L1Norm_def]
  exact Finset.sum_le_sum fun i _ ↦ Matrix.abs_entry_le_rowL2Norm W i j

/-- Cauchy–Schwarz bound `‖uᵀ Z‖₂ ≤ ‖u‖₂ ‖Z‖_F` for a vector `u` and matrix `Z`. -/
theorem norm_transpose_mulVec_le [Fintype m] [Fintype p] (u : m → ℝ) (Z : Matrix m p ℝ) :
    ‖WithLp.toLp 2 (Zᵀ *ᵥ u)‖ ≤ ‖WithLp.toLp 2 u‖ * ‖Z‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hrow (j : p) : (WithLp.toLp 2 (Zᵀ *ᵥ u)) j = ∑ i : m, Z i j * u i := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hcol (j : p) :
      (∑ i : m, Z i j * u i) ^ 2 ≤ (∑ i : m, u i ^ 2) * (∑ i : m, Z i j ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset m) u (fun i ↦ Z i j)
    refine le_of_eq_of_le ?_ hcs
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  calc
    ∑ j : p, (WithLp.toLp 2 (Zᵀ *ᵥ u) j) ^ 2
        = ∑ j : p, (∑ i : m, Z i j * u i) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
    _ ≤ ∑ j : p, (∑ i : m, u i ^ 2) * (∑ i : m, Z i j ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (∑ i : m, u i ^ 2) * ∑ j : p, ∑ i : m, Z i j ^ 2 := by rw [Finset.mul_sum]
    _ = (∑ i : m, (WithLp.toLp 2 u i) ^ 2) * ∑ i : m, ∑ j : p, ‖Z i j‖ ^ (2 : ℝ) := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [Real.norm_eq_abs, sq_abs]

end CanonicalRowBridges

section ComplexMixedNorms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Complex row-wise mixed $\ell_1/\ell_2$-norm $\mathcal{R}(\bm{X}) = \sum_n \|\bm{X}[n,:]\|_2$. -/
noncomputable def complexMixedL21Norm (X : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ‖WithLp.toLp 2 (X i)‖

lemma complexMixedL21Norm_def (X : Matrix m n ℂ) :
    complexMixedL21Norm X = ∑ i : m, ‖WithLp.toLp 2 (X i)‖ := by rfl

lemma complexMixedL21Norm_nonneg (X : Matrix m n ℂ) : 0 ≤ complexMixedL21Norm X :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

end ComplexMixedNorms

section MSTO

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Multidimensional shrinkage-thresholding operator (MSTO) $\eta_\theta$ on real matrices,
defined directly via `Optimization.blockSoftThreshold` under `matRowPiLpEquiv`. -/
noncomputable def msto (θ : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  (matRowPiLpEquiv m n).symm (Optimization.blockSoftThreshold θ (matRowPiLpEquiv m n X))

lemma msto_def (θ : ℝ) (X : Matrix m n ℝ) :
    msto θ X = (matRowPiLpEquiv m n).symm
      (Optimization.blockSoftThreshold θ (matRowPiLpEquiv m n X)) := by rfl

@[simp]
lemma msto_apply (θ : ℝ) (X : Matrix m n ℝ) (i : m) (j : n) :
    msto θ X i j = max (1 - θ / X.rowL2Norm i) 0 * X i j := by
  simp [msto_def, rowL2Norm_eq_norm_rowVec, smul_eq_mul]

lemma msto_row_vec (θ : ℝ) (X : Matrix m n ℝ) (i : m) :
    (msto θ X).rowVec i = max (1 - θ / X.rowL2Norm i) 0 • X.rowVec i := by
  ext j
  simp [PaperLib.Matrix.rowVec_apply, msto_apply, smul_eq_mul]

/-- Exact paper formula for MSTO on each row:
`(msto θ X).rowVec i = max 0 ((X.rowL2Norm i - θ) / X.rowL2Norm i) • X.rowVec i`. -/
theorem msto_row_eq (θ : ℝ) (X : Matrix m n ℝ) (i : m) :
    (msto θ X).rowVec i =
      max 0 ((X.rowL2Norm i - θ) / X.rowL2Norm i) • X.rowVec i := by
  rw [msto_row_vec, max_comm]
  by_cases h0 : X.rowL2Norm i = 0
  · have hrow : X.rowVec i = 0 :=
      (rowVec_eq_zero_iff X i).mpr ((Matrix.rowL2Norm_eq_zero_iff X i).mp h0)
    simp [hrow]
  · rw [show (X.rowL2Norm i - θ) / X.rowL2Norm i = 1 - θ / X.rowL2Norm i by
      field_simp [h0]]

@[simp]
lemma msto_zero_thresh (X : Matrix m n ℝ) : msto 0 X = X := by
  simp [msto_def]

@[simp]
lemma msto_zero_mat {θ : ℝ} : msto θ (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

/-- Deadzone property of MSTO: rows with norm at most `θ` are sent to `0`. -/
theorem msto_row_eq_zero_of_le {θ : ℝ} (X : Matrix m n ℝ) {i : m} (hi : X.rowL2Norm i ≤ θ) :
    msto θ X i = 0 := by
  ext j
  have h := Optimization.blockSoftThreshold_apply_of_norm_le (θ := θ) (matRowPiLpEquiv m n X)
    (g := i) (by rw [matRowPiLpEquiv_apply, ← rowL2Norm_eq_norm_rowVec]; exact hi)
  change (matRowPiLpEquiv m n).symm
      (Optimization.blockSoftThreshold θ (matRowPiLpEquiv m n X)) i j = 0
  rw [matRowPiLpEquiv_symm_apply, h]
  rfl

/-- Active-row formula of MSTO: when `0 < X.rowL2Norm i` and `θ < X.rowL2Norm i`,
`msto θ X i` scales `X i` by `1 - θ / X.rowL2Norm i`. -/
theorem msto_row_eq_of_lt {θ : ℝ} (X : Matrix m n ℝ) {i : m}
    (hpos : 0 < X.rowL2Norm i) (hi : θ < X.rowL2Norm i) :
    (msto θ X).rowVec i = (1 - θ / X.rowL2Norm i) • X.rowVec i := by
  rw [msto_row_vec, max_eq_left]
  linarith [(div_lt_one hpos).mpr hi]

/-- Exact characterization of nonzero rows after MSTO for `0 ≤ θ`. -/
theorem msto_row_ne_zero_iff {θ : ℝ} (hθ : 0 ≤ θ) (X : Matrix m n ℝ) (i : m) :
    msto θ X i ≠ 0 ↔ θ < X.rowL2Norm i := by
  constructor
  · intro hne
    by_contra hle
    exact hne (msto_row_eq_zero_of_le X (not_lt.mp hle))
  · intro hlt h0
    have hpos : 0 < X.rowL2Norm i := hθ.trans_lt hlt
    have hvec : (msto θ X).rowVec i = 0 := (rowVec_eq_zero_iff _ _).mpr h0
    rw [msto_row_eq_of_lt X hpos hlt] at hvec
    have hscale : (1 - θ / X.rowL2Norm i) ≠ 0 := by
      have : θ / X.rowL2Norm i < 1 := (div_lt_one hpos).mpr hlt
      linarith
    have hX0 := (smul_eq_zero.mp hvec).resolve_left hscale
    exact hpos.ne' (by rw [rowL2Norm_eq_norm_rowVec, hX0, norm_zero])

/-- Uniform threshold perturbation bound `‖(msto θ X).rowVec i - X.rowVec i‖ ≤ |θ|` for
every `θ : ℝ`. -/
theorem norm_rowVec_msto_sub_le (θ : ℝ) (X : Matrix m n ℝ) (i : m) :
    ‖(msto θ X).rowVec i - X.rowVec i‖ ≤ |θ| := by
  by_cases hX0 : X.rowVec i = 0
  · simp [msto_row_vec, hX0, abs_nonneg]
  · have hpos : 0 < X.rowL2Norm i := by
      rw [rowL2Norm_eq_norm_rowVec, norm_pos_iff]
      exact hX0
    rcases le_or_gt (X.rowL2Norm i) θ with hle | hlt
    · have hm0 : (msto θ X).rowVec i = 0 :=
        (rowVec_eq_zero_iff _ _).mpr (msto_row_eq_zero_of_le X hle)
      rw [hm0, zero_sub, norm_neg, ← rowL2Norm_eq_norm_rowVec]
      exact hle.trans (le_abs_self θ)
    · rw [msto_row_eq_of_lt X hpos hlt]
      have hsub : (1 - θ / X.rowL2Norm i) • X.rowVec i - X.rowVec i =
          (-θ / X.rowL2Norm i) • X.rowVec i := by
        rw [sub_smul, one_smul, sub_sub_cancel_left, neg_div, neg_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos hpos, ← rowL2Norm_eq_norm_rowVec, div_mul_cancel₀ _ hpos.ne']

/-- Subdifferential inclusion for MSTO (using
`Optimization.sub_blockSoftThreshold_mem_subdifferential_weightedGroupL21`):
for `0 ≤ θ`, each row `(msto θ X).rowVec i` equals `X.rowVec i - θ • g` for some `g` with
`‖g‖ ≤ 1`, and `g = ((msto θ X).rowL2Norm i)⁻¹ • (msto θ X).rowVec i` when
`msto θ X i ≠ 0`. -/
theorem msto_row_subdifferential_spec {θ : ℝ} (hθ : 0 ≤ θ) (X : Matrix m n ℝ) (i : m) :
    ∃ g : EuclideanSpace ℝ n,
      ‖g‖ ≤ 1 ∧
      (msto θ X i ≠ 0 → g = ((msto θ X).rowL2Norm i)⁻¹ • (msto θ X).rowVec i) ∧
      (msto θ X).rowVec i = X.rowVec i - θ • g := by
  have hsub := Optimization.sub_blockSoftThreshold_mem_subdifferential_weightedGroupL21
    hθ (matRowPiLpEquiv m n X)
  rw [Optimization.mem_subdifferential_weightedGroupL21_iff hθ] at hsub
  obtain ⟨hnorm, hact⟩ := hsub
  have hbst_eq : Optimization.blockSoftThreshold θ (matRowPiLpEquiv m n X) i =
      (msto θ X).rowVec i := by
    ext j; rfl
  have hbound : ‖X.rowVec i - (msto θ X).rowVec i‖ ≤ θ := by
    have hi := hnorm i
    change ‖(matRowPiLpEquiv m n X) i -
      Optimization.blockSoftThreshold θ (matRowPiLpEquiv m n X) i‖ ≤ θ at hi
    rw [matRowPiLpEquiv_apply, hbst_eq] at hi
    exact hi
  by_cases hm0 : msto θ X i = 0
  · by_cases hθ0 : θ = 0
    · refine ⟨0, by simp, fun h ↦ absurd hm0 h, ?_⟩
      simp [hθ0]
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hθ0)
      refine ⟨θ⁻¹ • (X.rowVec i - (msto θ X).rowVec i), ?_, fun h ↦ absurd hm0 h, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ)]
        exact (inv_mul_le_iff₀ hθpos).mpr (by simpa [mul_one] using hbound)
      · rw [smul_smul, mul_inv_cancel₀ hθ0, one_smul]
        abel
  · have hmem : (msto θ X).rowVec i ≠ 0 := by
      intro h
      exact hm0 ((rowVec_eq_zero_iff _ _).mp h)
    have hact_i := hact i (by rw [hbst_eq]; exact hmem)
    change (matRowPiLpEquiv m n X) i -
        Optimization.blockSoftThreshold θ (matRowPiLpEquiv m n X) i =
      (θ / ‖Optimization.blockSoftThreshold θ (matRowPiLpEquiv m n X) i‖) •
        Optimization.blockSoftThreshold θ (matRowPiLpEquiv m n X) i at hact_i
    rw [matRowPiLpEquiv_apply, hbst_eq] at hact_i
    set g : EuclideanSpace ℝ n := ((msto θ X).rowL2Norm i)⁻¹ • (msto θ X).rowVec i
    have hpos : 0 < (msto θ X).rowL2Norm i := by
      rw [rowL2Norm_eq_norm_rowVec, norm_pos_iff]
      exact hmem
    refine ⟨g, ?_, fun _ ↦ rfl, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← rowL2Norm_eq_norm_rowVec,
        inv_mul_cancel₀ hpos.ne']
    · have hdiff : X.rowVec i - (msto θ X).rowVec i = θ • g := by
        rw [hact_i, div_eq_mul_inv, smul_smul, rowL2Norm_eq_norm_rowVec]
      rw [← hdiff]
      abel

end MSTO

end Papers.arxiv_2106_10426
