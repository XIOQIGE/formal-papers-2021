module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Dessole, Fabio Marcuzzi, "Deviation
   Maximization for Rank-Revealing QR Factorizations", arXiv:2106.03138 (v1),
   https://arxiv.org/abs/2106.03138, DOI: https://doi.org/10.1007/s11075-022-01291-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import Papers.arxiv_2106_03138.CompactWY
public import Papers.arxiv_2106_03138.SingularValueBounds

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rank-Revealing QR Factorizations, Column Pivoting, Block Updates, and Stopping Criteria

For rectangular real matrices `A : Matrix (Fin m) (Fin n) ℝ`, this module formalizes partial
column-pivoted QR factorizations, greedy column pivoting (`QRP`), block Householder / compact WY
partial QR extensions, the Chan–Ipsen singular-value bound, and norm-based termination criteria
under standard Lean axioms inside `namespace Papers.arxiv_2106_03138`.

## Main declarations

- `partialQRMatrix`, `PartialPivotedQR`, `PartialPivotedQR.init`,
  `PartialPivotedQR.transpose_Q_mul_eq`,
  `PartialPivotedQR.singularValues_partialQRMatrix_eq`,
  `PartialPivotedQR.minSingularValue_R₁₁_le_singularValues`,
  `PartialPivotedQR.singularValues_le_l2_opNorm_R₂₂`.
- `borderColMatrix`, `borderNormMatrix`, `transpose_borderColMatrix_mul_self`,
  `singularValues_toEuclideanLin_borderColMatrix`, `minSingularValue_borderColMatrix`,
  `minSingularValue_borderColMatrix_le_inf'_and_le_sqrt`,
  `norm_sq_eq_prefix_add_suffix_of_mem_orthogonalGroup`,
  `norm_colVec_of_orthogonal_transpose_mul_split`,
  `PartialPivotedQR.Q₁`, `PartialPivotedQR.Q₂`,
  `PartialPivotedQR.colVec_add_eq_Q₁_add_Q₂`,
  `PartialPivotedQR.range_Q₁_eq_range_leadingCols`,
  `PartialPivotedQR.starProjection_orthogonal_colVec_eq`.
- `PartialPivotedQR.extendBlock`, `PartialPivotedQR.qrpStep`, `qrpIter`,
  `abs_diag_qrpIter_antitone`, `abs_diag_qrpIter_min_antitone`,
  `PartialPivotedQR.minSingularValue_qrpStep_ge`, `minSingularValue_qrpIter_succ_ge`.
- `PartialPivotedQR.singularValues_le_of_l2_opNorm_R₂₂_le`,
  `PartialPivotedQR.numericalRank_le_of_l2_opNorm_R₂₂_le`,
  `l2_opNorm_le_of_practical_stopping_criterion`,
  `l2_opNorm_le_of_practical_stopping_criterion_mul_nat`,
  `l2_opNorm_le_of_practical_stopping_criterion_mul_sqrt`,
  `exists_unpivoted_R₂₂_gt_of_singularValues_le`,
  `exists_golub_stop_not_practical_stop`.

## Source correspondence

- Monica Dessole and Fabio Marcuzzi, *Deviation Maximization for Rank-Revealing QR Factorizations*
  (`arXiv:2106.03138v1`):
  - Section 3 (`\label{sec_RRQR_factorizations}`, lines 174–227):
    `partialQRMatrix`, `PartialPivotedQR`, `PartialPivotedQR.init`,
    `PartialPivotedQR.minSingularValue_R₁₁_le_singularValues`,
    `PartialPivotedQR.singularValues_le_l2_opNorm_R₂₂`.
  - Section 3.1 (`\label{eq:RRQR_step_s}`, Remark 1, lines 228–345):
    `borderColMatrix`, `borderNormMatrix`, `minSingularValue_borderColMatrix`,
    `minSingularValue_borderColMatrix_le_inf'_and_le_sqrt`,
    `norm_sq_eq_prefix_add_suffix_of_mem_orthogonalGroup`,
    `norm_colVec_of_orthogonal_transpose_mul_eq_fromRows`,
    `norm_colVec_of_orthogonal_transpose_mul_split`,
    `norm_colVec_of_orthogonal_transpose_mul_single`,
    `PartialPivotedQR.Q₁`, `PartialPivotedQR.Q₂`,
    `PartialPivotedQR.colVec_add_eq_Q₁_add_Q₂`,
    `PartialPivotedQR.range_Q₁_eq_range_leadingCols`,
    `PartialPivotedQR.range_Q₂_eq_orthogonal_range_leadingCols`,
    `PartialPivotedQR.starProjection_colVec_eq`,
    `PartialPivotedQR.starProjection_orthogonal_colVec_eq`,
    `PartialPivotedQR.qrpStep`, `qrpIter`.
  - Section 3.2–3.3 (`\label{eq:QR_of_C}`, block norm update, QRP diagonal monotonicity, and
    Theorem 1
    Chan–Ipsen bound, lines 365–468):
    `PartialPivotedQR.extendBlock`, `PartialPivotedQR.norm_colVec_extendBlock_R₂₂`,
    `abs_diag_qrpIter_antitone`, `abs_diag_qrpIter_min_antitone`,
    `PartialPivotedQR.minSingularValue_qrpStep_ge`,
    `minSingularValue_qrpIter_succ_ge`.
  - Section 3.4 (`\label{eq:stop_crit_golub}`, lines 626–653):
    `PartialPivotedQR.singularValues_le_of_l2_opNorm_R₂₂_le`,
    `PartialPivotedQR.numericalRank_le_of_l2_opNorm_R₂₂_le`,
    `l2_opNorm_le_of_practical_stopping_criterion`,
    `l2_opNorm_le_of_practical_stopping_criterion_mul_nat`,
    `l2_opNorm_le_of_practical_stopping_criterion_mul_sqrt`,
    `exists_unpivoted_R₂₂_gt_of_singularValues_le`,
    `exists_golub_stop_not_practical_stop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03138

open Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Partial Pivoted QR Factorizations and Singular-Value Interlacing -/

private def finSplitEquiv {s m : ℕ} (hsm : s ≤ m) : Fin s ⊕ Fin (m - s) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsm))
@[simp] private lemma finSplitEquiv_inl {s m : ℕ} (hsm : s ≤ m) (i : Fin s) :
    finSplitEquiv hsm (Sum.inl i) = Fin.castLE hsm i := by ext; simp [finSplitEquiv]
@[simp] private lemma finSplitEquiv_inr {s m : ℕ} (hsm : s ≤ m) (i : Fin (m - s)) :
    finSplitEquiv hsm (Sum.inr i) = ⟨s + i, by omega⟩ := by ext; simp [finSplitEquiv]

private lemma finSplitEquiv_symm_of_lt {s m : ℕ} (hsm : s ≤ m) {i : Fin m} (hi : (i : ℕ) < s) :
    (finSplitEquiv hsm).symm i = Sum.inl ⟨i, hi⟩ :=
  (finSplitEquiv hsm).injective (by rw [Equiv.apply_symm_apply, finSplitEquiv_inl]; rfl)

private lemma finSplitEquiv_symm_of_le {s m : ℕ} (hsm : s ≤ m) {i : Fin m} (hi : s ≤ (i : ℕ)) :
    (finSplitEquiv hsm).symm i = Sum.inr ⟨(i : ℕ) - s, by omega⟩ := by
  apply (finSplitEquiv hsm).injective
  rw [Equiv.apply_symm_apply, finSplitEquiv_inr]; ext; simp; omega

private def finTailEmb {s m : ℕ} (hsm : s ≤ m) : Fin (m - s) ↪ Fin m :=
  ⟨fun i ↦ ⟨s + i, by omega⟩, fun a b hab ↦ Fin.ext (by simp only [Fin.mk.injEq] at hab; omega)⟩
@[simp] private lemma finTailEmb_apply {s m : ℕ} (hsm : s ≤ m) (i : Fin (m - s)) :
    finTailEmb hsm i = ⟨s + i, by omega⟩ := rfl

private lemma transpose_mem_orthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) : Qᵀ ∈ Matrix.orthogonalGroup m ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_transpose]; exact (mem_orthogonalGroup_iff' m ℝ).mp hQ

@[scoped simp] theorem minSingularValue_submatrix_equiv {m m' n n' : Type*}
    [Fintype m] [Fintype m'] [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (M : Matrix m n ℝ) (σ : m' ≃ m) (τ : n' ≃ n) :
    (M.submatrix σ τ).minSingularValue = M.minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def,
    singularValues_toEuclideanLin_submatrix_equiv M σ τ, Fintype.card_congr τ]

section PartialQRMatrix
variable {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
  (R₁₁ : Matrix (Fin s) (Fin s) ℝ) (R₁₂ : Matrix (Fin s) (Fin (n - s)) ℝ)
  (R₂₂ : Matrix (Fin (m - s)) (Fin (n - s)) ℝ)

/-- Assembled `m × n` block-upper-triangular factor `[[R₁₁, R₁₂]; [0, R₂₂]]` at step `s`. -/
def partialQRMatrix : Matrix (Fin m) (Fin n) ℝ :=
  (fromBlocks R₁₁ R₁₂ (0 : Matrix (Fin (m - s)) (Fin s) ℝ) R₂₂).submatrix
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsm))).symm
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsn))).symm

/-- Definitional formula for `partialQRMatrix`. -/
theorem partialQRMatrix_def :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ =
      (fromBlocks R₁₁ R₁₂ (0 : Matrix (Fin (m - s)) (Fin s) ℝ) R₂₂).submatrix
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsm))).symm
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsn))).symm := by rfl

private lemma partialQRMatrix_eq_submatrix :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ =
      (fromBlocks R₁₁ R₁₂ (0 : Matrix (Fin (m - s)) (Fin s) ℝ) R₂₂).submatrix
        (finSplitEquiv hsm).symm (finSplitEquiv hsn).symm := rfl

@[simp, grind =] theorem partialQRMatrix_lt_lt {i : Fin m} {j : Fin n}
    (hi : (i : ℕ) < s) (hj : (j : ℕ) < s) :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ i j = R₁₁ ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [partialQRMatrix_eq_submatrix, submatrix_apply, finSplitEquiv_symm_of_lt hsm hi,
    finSplitEquiv_symm_of_lt hsn hj]; rfl
@[simp, grind =] theorem partialQRMatrix_lt_ge {i : Fin m} {j : Fin n}
    (hi : (i : ℕ) < s) (hj : s ≤ (j : ℕ)) :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ i j = R₁₂ ⟨i, hi⟩ ⟨(j : ℕ) - s, by omega⟩ := by
  rw [partialQRMatrix_eq_submatrix, submatrix_apply, finSplitEquiv_symm_of_lt hsm hi,
    finSplitEquiv_symm_of_le hsn hj]; rfl
@[simp, grind =] theorem partialQRMatrix_ge_lt {i : Fin m} {j : Fin n}
    (hi : s ≤ (i : ℕ)) (hj : (j : ℕ) < s) :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ i j = 0 := by
  rw [partialQRMatrix_eq_submatrix, submatrix_apply, finSplitEquiv_symm_of_le hsm hi,
    finSplitEquiv_symm_of_lt hsn hj]; rfl
@[simp, grind =] theorem partialQRMatrix_ge_ge {i : Fin m} {j : Fin n}
    (hi : s ≤ (i : ℕ)) (hj : s ≤ (j : ℕ)) :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ i j =
      R₂₂ ⟨(i : ℕ) - s, by omega⟩ ⟨(j : ℕ) - s, by omega⟩ := by
  rw [partialQRMatrix_eq_submatrix, submatrix_apply, finSplitEquiv_symm_of_le hsm hi,
    finSplitEquiv_symm_of_le hsn hj]; rfl

@[simp] theorem submatrix_partialQRMatrix_castLE_castLE :
    (partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂).submatrix (Fin.castLE hsm) (Fin.castLE hsn) = R₁₁ := by
  ext i j; simp
@[simp] theorem submatrix_partialQRMatrix_castLE_add :
    (partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂).submatrix
      (Fin.castLE hsm) (fun j : Fin (n - s) ↦ ⟨s + j, by omega⟩) = R₁₂ := by ext i j; simp
@[simp] theorem submatrix_partialQRMatrix_add_castLE :
    (partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂).submatrix
      (fun i : Fin (m - s) ↦ ⟨s + i, by omega⟩) (Fin.castLE hsn) = 0 := by ext i j; simp
@[simp] theorem submatrix_partialQRMatrix_add_add :
    (partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂).submatrix
      (fun i : Fin (m - s) ↦ ⟨s + i, by omega⟩)
      (fun j : Fin (n - s) ↦ ⟨s + j, by omega⟩) = R₂₂ := by ext i j; simp
end PartialQRMatrix

/-- Step-`s` partial column-pivoted QR factorization `A * colPermMatrix perm = Q * R`
(`s ≤ m`, `s ≤ n`), with upper-triangular `R₁₁` and `(m - s) × (n - s)` trailing block `R₂₂`. -/
@[ext]
structure PartialPivotedQR {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ)
    (hsm : s ≤ m) (hsn : s ≤ n) where
  /-- Column permutation moving the `s` selected pivot columns to leading positions. -/
  perm : Equiv.Perm (Fin n)
  /-- Orthogonal `m × m` factor `Q`. -/
  Q : Matrix.orthogonalGroup (Fin m) ℝ
  /-- Leading `s × s` upper-triangular block `R₁₁`. -/
  R₁₁ : Matrix (Fin s) (Fin s) ℝ
  /-- Top-right `s × (n - s)` block `R₁₂`. -/
  R₁₂ : Matrix (Fin s) (Fin (n - s)) ℝ
  /-- Trailing `(m - s) × (n - s)` matrix `R₂₂`. -/
  R₂₂ : Matrix (Fin (m - s)) (Fin (n - s)) ℝ
  /-- Upper triangularity of the leading block `R₁₁`. -/
  isUpperTriangular_R₁₁ : R₁₁.IsUpperTriangular
  /-- Factorization identity `A * colPermMatrix perm = Q * [[R₁₁, R₁₂]; [0, R₂₂]]`. -/
  eq_mul :
    A * colPermMatrix perm =
      (Q : Matrix (Fin m) (Fin m) ℝ) * partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂

namespace PartialPivotedQR
section Interlacing
variable {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : s ≤ m} {hsn : s ≤ n}

/-- Left-multiplying `A * colPermMatrix P.perm` by `P.Qᵀ` recovers `partialQRMatrix`. -/
theorem transpose_Q_mul_eq (P : PartialPivotedQR A s hsm hsn) :
    (P.Q : Matrix (Fin m) (Fin m) ℝ)ᵀ * (A * colPermMatrix P.perm) =
      partialQRMatrix hsm hsn P.R₁₁ P.R₁₂ P.R₂₂ := by
  rw [P.eq_mul, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp P.Q.2, Matrix.one_mul]

@[simp] theorem singularValues_partialQRMatrix_eq (P : PartialPivotedQR A s hsm hsn) :
    (partialQRMatrix hsm hsn P.R₁₁ P.R₁₂ P.R₂₂).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
  rw [← P.transpose_Q_mul_eq,
    singularValues_toEuclideanLin_orthogonal_mul (transpose_mem_orthogonalGroup P.Q.2),
    singularValues_toEuclideanLin_mul_orthogonal A (colPermMatrix_mem_orthogonalGroup P.perm)]

open scoped Matrix.Norms.L2Operator in
@[simp] theorem l2_opNorm_partialQRMatrix_eq (P : PartialPivotedQR A s hsm hsn) :
    ‖partialQRMatrix hsm hsn P.R₁₁ P.R₁₂ P.R₂₂‖ = ‖A‖ := by
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
    P.singularValues_partialQRMatrix_eq]

/-- Initial step-`0` partial pivoted QR factorization of `A` with `perm = 1` and `Q = 1`. -/
def init (A : Matrix (Fin m) (Fin n) ℝ) :
    PartialPivotedQR A 0 (Nat.zero_le m) (Nat.zero_le n) where
  perm := 1
  Q := 1
  R₁₁ := 0
  R₁₂ := 0
  R₂₂ := A.submatrix (finCongr (Nat.sub_zero m)) (finCongr (Nat.sub_zero n))
  isUpperTriangular_R₁₁ i := Fin.elim0 i
  eq_mul := by
    ext i j; simp only [colPermMatrix_one, Matrix.mul_one, Submonoid.coe_one, Matrix.one_mul]
    rw [partialQRMatrix_ge_ge (Nat.zero_le m) (Nat.zero_le n) 0 0 _ (Nat.zero_le _) (Nat.zero_le _)]
    rfl

@[simp] theorem init_perm (A : Matrix (Fin m) (Fin n) ℝ) : (init A).perm = 1 := by rfl
@[simp] theorem init_Q (A : Matrix (Fin m) (Fin n) ℝ) : (init A).Q = 1 := by rfl
@[simp] theorem init_R₁₁ (A : Matrix (Fin m) (Fin n) ℝ) : (init A).R₁₁ = 0 := by rfl
@[simp] theorem init_R₁₂ (A : Matrix (Fin m) (Fin n) ℝ) : (init A).R₁₂ = 0 := by rfl
@[simp] theorem init_R₂₂ (A : Matrix (Fin m) (Fin n) ℝ) :
    (init A).R₂₂ = A.submatrix (finCongr (Nat.sub_zero m)) (finCongr (Nat.sub_zero n)) := by rfl

/-- **Leading-block singular-value interlacing**: for `1 ≤ s`,
`P.R₁₁.minSingularValue ≤ A.toEuclideanLin.singularValues (s - 1)`. -/
theorem minSingularValue_R₁₁_le_singularValues (P : PartialPivotedQR A s hsm hsn) (hs : 1 ≤ s) :
    P.R₁₁.minSingularValue ≤ A.toEuclideanLin.singularValues (s - 1) := by
  let M := partialQRMatrix hsm hsn P.R₁₁ P.R₁₂ P.R₂₂
  have hcol_eq : M.submatrix (finSplitEquiv hsm) (Fin.castLE hsn) =
      fromRows P.R₁₁ (0 : Matrix (Fin (m - s)) (Fin s) ℝ) := by
    ext x j; rcases x with i | i <;> simp [M]
  have hsv : (M.submatrix id (Fin.castLEEmb hsn)).toEuclideanLin.singularValues =
      P.R₁₁.toEuclideanLin.singularValues := by
    rw [← singularValues_toEuclideanLin_submatrix_equiv (M.submatrix id (Fin.castLEEmb hsn))
      (finSplitEquiv hsm) (Equiv.refl (Fin s))]
    change (M.submatrix (finSplitEquiv hsm) (Fin.castLE hsn)).toEuclideanLin.singularValues = _
    rw [hcol_eq, singularValues_toEuclideanLin_fromRows_zero]
  calc P.R₁₁.minSingularValue
      ≤ (M.submatrix id (Fin.castLEEmb hsn)).toEuclideanLin.singularValues (s - 1) := by
          rw [hsv]; exact P.R₁₁.minSingularValue_le_singularValues (by rw [Fintype.card_fin]; omega)
    _ ≤ M.toEuclideanLin.singularValues (s - 1) :=
          singularValues_submatrix_le M (Function.Embedding.refl _) (Fin.castLEEmb hsn) (s - 1)
    _ = A.toEuclideanLin.singularValues (s - 1) :=
          DFunLike.congr_fun P.singularValues_partialQRMatrix_eq (s - 1)

open scoped Matrix.Norms.L2Operator in
private lemma minSingularValue_R₁₁_le_l2_opNorm (P : PartialPivotedQR A s hsm hsn) :
    P.R₁₁.minSingularValue ≤ ‖A‖ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : IsEmpty (Fin 0) := Fin.isEmpty
    rw [P.R₁₁.minSingularValue_of_isEmpty]; exact norm_nonneg A
  · exact (P.minSingularValue_R₁₁_le_singularValues hs).trans
      ((A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)).trans_eq
        A.l2_opNorm_eq_singularValues_zero.symm)

open scoped Matrix.Norms.L2Operator in
/-- **Trailing-block singular-value interlacing**: `A.toEuclideanLin.singularValues s ≤ ‖P.R₂₂‖`. -/
theorem singularValues_le_l2_opNorm_R₂₂ (P : PartialPivotedQR A s hsm hsn) :
    A.toEuclideanLin.singularValues s ≤ ‖P.R₂₂‖ := by
  let M := partialQRMatrix hsm hsn P.R₁₁ P.R₁₂ P.R₂₂
  have hrow_eq : M.submatrix (finTailEmb hsm) (finSplitEquiv hsn) =
      fromCols (0 : Matrix (Fin (m - s)) (Fin s) ℝ) P.R₂₂ := by
    ext i y; rcases y with j | j <;> simp [M]
  have hsv : (M.submatrix (finTailEmb hsm) id).toEuclideanLin.singularValues =
      P.R₂₂.toEuclideanLin.singularValues := by
    rw [← singularValues_toEuclideanLin_submatrix_equiv (M.submatrix (finTailEmb hsm) id)
      (Equiv.refl (Fin (m - s))) (finSplitEquiv hsn)]
    change (M.submatrix (finTailEmb hsm) (finSplitEquiv hsn)).toEuclideanLin.singularValues = _
    rw [hrow_eq, singularValues_toEuclideanLin_zero_fromCols]
  have hth := singularValues_le_singularValues_submatrix M (finTailEmb hsm)
    (Function.Embedding.refl (Fin n)) 0
  rw [show 0 + (Fintype.card (Fin m) - Fintype.card (Fin (m - s))) +
    (Fintype.card (Fin n) - Fintype.card (Fin n)) = s by simp only [Fintype.card_fin]; omega] at hth
  calc A.toEuclideanLin.singularValues s
      = M.toEuclideanLin.singularValues s :=
          (DFunLike.congr_fun P.singularValues_partialQRMatrix_eq s).symm
    _ ≤ (M.submatrix (finTailEmb hsm) id).toEuclideanLin.singularValues 0 := hth
    _ = ‖P.R₂₂‖ := by rw [hsv, P.R₂₂.l2_opNorm_eq_singularValues_zero]
end Interlacing
end PartialPivotedQR

/-! ### 2. Greedy Bordered Singular-Value Identity, Norm Updates, and Subspace Projections -/

section BorderedMatrices
variable {s m' : ℕ} (R₁₁ : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (c : Fin m' → ℝ) (γ : ℝ)

/-- The `(s + m') × (s + 1)` column-appended matrix `[[R₁₁, b]; [0, c]]`. -/
def borderColMatrix : Matrix (Fin s ⊕ Fin m') (Fin s ⊕ Fin 1) ℝ :=
  fromBlocks R₁₁ (Matrix.of fun i (_ : Fin 1) ↦ b i) 0 (Matrix.of fun i (_ : Fin 1) ↦ c i)
/-- Definitional formula for `borderColMatrix`. -/
theorem borderColMatrix_def :
    borderColMatrix R₁₁ b c = fromBlocks R₁₁ (Matrix.of fun i (_ : Fin 1) ↦ b i) 0
      (Matrix.of fun i (_ : Fin 1) ↦ c i) := by rfl
@[simp, grind =] theorem borderColMatrix_inl_inl (i j : Fin s) :
    borderColMatrix R₁₁ b c (Sum.inl i) (Sum.inl j) = R₁₁ i j := by rfl
@[simp, grind =] theorem borderColMatrix_inl_inr (i : Fin s) (j : Fin 1) :
    borderColMatrix R₁₁ b c (Sum.inl i) (Sum.inr j) = b i := by rfl
@[simp, grind =] theorem borderColMatrix_inr_inl (i : Fin m') (j : Fin s) :
    borderColMatrix R₁₁ b c (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem borderColMatrix_inr_inr (i : Fin m') (j : Fin 1) :
    borderColMatrix R₁₁ b c (Sum.inr i) (Sum.inr j) = c i := by rfl

/-- The `(s + 1) × (s + 1)` scalar-bordered matrix `[[R₁₁, b]; [0, γ]]`. -/
def borderNormMatrix : Matrix (Fin s ⊕ Fin 1) (Fin s ⊕ Fin 1) ℝ :=
  fromBlocks R₁₁ (Matrix.of fun i (_ : Fin 1) ↦ b i) 0 (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ γ)
/-- Definitional formula for `borderNormMatrix`. -/
theorem borderNormMatrix_def :
    borderNormMatrix R₁₁ b γ = fromBlocks R₁₁ (Matrix.of fun i (_ : Fin 1) ↦ b i) 0
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ γ) := by rfl
@[simp, grind =] theorem borderNormMatrix_inl_inl (i j : Fin s) :
    borderNormMatrix R₁₁ b γ (Sum.inl i) (Sum.inl j) = R₁₁ i j := by rfl
@[simp, grind =] theorem borderNormMatrix_inl_inr (i : Fin s) (j : Fin 1) :
    borderNormMatrix R₁₁ b γ (Sum.inl i) (Sum.inr j) = b i := by rfl
@[simp, grind =] theorem borderNormMatrix_inr_inl (i : Fin 1) (j : Fin s) :
    borderNormMatrix R₁₁ b γ (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem borderNormMatrix_inr_inr (i j : Fin 1) :
    borderNormMatrix R₁₁ b γ (Sum.inr i) (Sum.inr j) = γ := by rfl

/-- `borderColMatrix R₁₁ b c` and `borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖` have the same
`(s + 1) × (s + 1)` Gram matrix. -/
theorem transpose_borderColMatrix_mul_self :
    (borderColMatrix R₁₁ b c)ᵀ * borderColMatrix R₁₁ b c =
      (borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖)ᵀ * borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖ := by
  rw [borderColMatrix_def, borderNormMatrix_def, fromBlocks_transpose, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  refine congrArg (fromBlocks _ _ _) ?_; ext p q; fin_cases p; fin_cases q
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_one]
  congr 1; rw [← sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]; ring

private lemma norm_toEuclideanLin_sq_eq_inner_gram {r col : Type*} [Fintype r] [Fintype col]
    [DecidableEq col] (M : Matrix r col ℝ) (x : EuclideanSpace ℝ col) :
    ‖M.toEuclideanLin x‖ ^ 2 = inner ℝ x ((Mᵀ * M).toEuclideanLin x) := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial] using
    Matrix.inner_toEuclideanLin_toEuclideanLin M (1 : Matrix r r ℝ) x

@[simp] theorem singularValues_toEuclideanLin_borderColMatrix :
    (borderColMatrix R₁₁ b c).toEuclideanLin.singularValues =
      (borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖).toEuclideanLin.singularValues :=
  LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_toEuclideanLin_sq_eq_inner_gram, norm_toEuclideanLin_sq_eq_inner_gram,
        transpose_borderColMatrix_mul_self]

/-- Replacing `c` by `‖WithLp.toLp 2 c‖` preserves `minSingularValue`. -/
@[simp] theorem minSingularValue_borderColMatrix :
    (borderColMatrix R₁₁ b c).minSingularValue =
      (borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖).minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def, singularValues_toEuclideanLin_borderColMatrix]
end BorderedMatrices

/-- When `borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖` is nonsingular, the minimum singular value of
`borderColMatrix R₁₁ b c` is sandwiched within `√(s + 1)` by the minimum reciprocal row norm of
`(borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖)⁻¹`. -/
theorem minSingularValue_borderColMatrix_le_inf'_and_le_sqrt {s m' : ℕ}
    {R₁₁ : Matrix (Fin s) (Fin s) ℝ} {b : Fin s → ℝ} {c : Fin m' → ℝ}
    (hU : IsUnit (borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖)) :
    (borderColMatrix R₁₁ b c).minSingularValue ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun h ↦ ‖(rowVec ((borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖)⁻¹)) h‖⁻¹) ∧
      Finset.univ.inf' Finset.univ_nonempty
          (fun h ↦ ‖(rowVec ((borderNormMatrix R₁₁ b ‖WithLp.toLp 2 c‖)⁻¹)) h‖⁻¹) ≤
        Real.sqrt ((s + 1 : ℕ) : ℝ) * (borderColMatrix R₁₁ b c).minSingularValue := by
  have : Nonempty (Fin s ⊕ Fin 1) := ⟨Sum.inr 0⟩
  rw [minSingularValue_borderColMatrix]
  have hcard : (Fintype.card (Fin s ⊕ Fin 1) : ℝ) = ((s + 1 : ℕ) : ℝ) := by simp [Fintype.card_sum]
  simpa only [hcard] using minSingularValue_le_inf'_inv_norm_rowVec_inv_and_le_sqrt_card hU

section NormUpdate
private lemma norm_toEuclideanLin_of_isUnitaryCols {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n ℝ} (hU : U.IsUnitaryCols) (x : EuclideanSpace ℝ n) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hUtU : Uᵀ * U = 1 := by simpa using isUnitaryCols_iff.mp hU
  rw [norm_toEuclideanLin_sq_eq_inner_gram, hUtU, ← real_inner_self_eq_norm_sq]; simp

private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) (a : EuclideanSpace ℝ m) :
    ‖Q.toEuclideanLin a‖ = ‖a‖ :=
  norm_toEuclideanLin_of_isUnitaryCols (IsUnitaryCols.of_mem_unitaryGroup hQ) a

/-- **Orthogonal Pythagorean norm identity**: `‖a‖ ^ 2` equals the sum of squared norms of the top
`k` and bottom `m - k` slices of `Q *ᵥ a`. -/
theorem norm_sq_eq_prefix_add_suffix_of_mem_orthogonalGroup {m k : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hkm : k ≤ m) (a : EuclideanSpace ℝ (Fin m)) :
    ‖a‖ ^ 2 =
      ‖WithLp.toLp 2 (fun i : Fin k ↦ (Q *ᵥ a.ofLp) (Fin.castLE hkm i))‖ ^ 2 +
        ‖WithLp.toLp 2 (fun i : Fin (m - k) ↦ (Q *ᵥ a.ofLp) ⟨k + i, by omega⟩)‖ ^ 2 := by
  rw [← norm_toEuclideanLin_of_mem_orthogonalGroup hQ a, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← (finSplitEquiv hkm).sum_comp (fun idx ↦ ‖(Q.toEuclideanLin a) idx‖ ^ 2),
    Fintype.sum_sum_type]; rfl

/-- **Block trailing column norm update (`fromRows`)**: if `Q̃ ∈ orthogonalGroup (Fin k ⊕ Fin m') ℝ`
satisfies `Q̃ᵀ * Cbar = fromRows Tbar R₂₂'`, then
`‖(colVec R₂₂') j‖ = √(‖(colVec Cbar) j‖ ^ 2 - ∑ l : Fin k, (Tbar l j) ^ 2)`. -/
theorem norm_colVec_of_orthogonal_transpose_mul_eq_fromRows {k m' : ℕ} {col : Type*}
    {Qtilde : Matrix (Fin k ⊕ Fin m') (Fin k ⊕ Fin m') ℝ}
    (hQ : Qtilde ∈ Matrix.orthogonalGroup (Fin k ⊕ Fin m') ℝ)
    {Cbar : Matrix (Fin k ⊕ Fin m') col ℝ} {Tbar : Matrix (Fin k) col ℝ}
    {R₂₂' : Matrix (Fin m') col ℝ} (hupd : Qtildeᵀ * Cbar = fromRows Tbar R₂₂') (j : col) :
    ‖(colVec R₂₂') j‖ = Real.sqrt (‖(colVec Cbar) j‖ ^ 2 - ∑ l : Fin k, (Tbar l j) ^ 2) := by
  have hsq : ‖(colVec Cbar) j‖ ^ 2 = (∑ l : Fin k, (Tbar l j) ^ 2) + ‖(colVec R₂₂') j‖ ^ 2 := by
    rw [← norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ)
      ((colVec Cbar) j), EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, (norm_colVec_sq R₂₂') j]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · simpa [toLpLin_apply, colVec_def, Matrix.mul_apply, mulVec, dotProduct, Real.norm_eq_abs,
        sq_abs] using congrArg (· ^ 2) (congrFun (congrFun hupd (Sum.inl i)) j)
    · simpa [toLpLin_apply, colVec_def, Matrix.mul_apply, mulVec, dotProduct, Real.norm_eq_abs,
        sq_abs] using congrArg (· ^ 2) (congrFun (congrFun hupd (Sum.inr i)) j)
  rw [show ‖(colVec Cbar) j‖ ^ 2 - ∑ l : Fin k, (Tbar l j) ^ 2 = ‖(colVec R₂₂') j‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

/-- **Block trailing column norm update (`Fin m'`, `k ≤ m'`)**: if `Q̃ ∈ orthogonalGroup (Fin m') ℝ`
maps `Cbar` to top `k` rows `Tbar` and bottom `m' - k` rows `R₂₂'`, then
`‖(colVec R₂₂') j‖ = √(‖(colVec Cbar) j‖ ^ 2 - ∑ l : Fin k, (Tbar l j) ^ 2)`. -/
theorem norm_colVec_of_orthogonal_transpose_mul_split {m' k : ℕ} {col : Type*}
    {Qtilde : Matrix (Fin m') (Fin m') ℝ} (hQ : Qtilde ∈ Matrix.orthogonalGroup (Fin m') ℝ)
    (hkm' : k ≤ m') {Cbar : Matrix (Fin m') col ℝ} {Tbar : Matrix (Fin k) col ℝ}
    {R₂₂' : Matrix (Fin (m' - k)) col ℝ}
    (hT : Tbar = (Qtildeᵀ * Cbar).submatrix (Fin.castLE hkm') id)
    (hR : R₂₂' = (Qtildeᵀ * Cbar).submatrix (fun i : Fin (m' - k) ↦ ⟨k + i, by omega⟩) id)
    (j : col) :
    ‖(colVec R₂₂') j‖ = Real.sqrt (‖(colVec Cbar) j‖ ^ 2 - ∑ l : Fin k, (Tbar l j) ^ 2) := by
  let Qsum := Qtilde.submatrix (finSplitEquiv hkm') (finSplitEquiv hkm')
  have hQs : Qsum ∈ Matrix.orthogonalGroup (Fin k ⊕ Fin (m' - k)) ℝ := by
    rw [mem_orthogonalGroup_iff', transpose_submatrix, submatrix_mul_equiv,
      (mem_orthogonalGroup_iff' _ _).mp hQ, submatrix_one_equiv]
  have hupd : Qsumᵀ * Cbar.submatrix (finSplitEquiv hkm') id = fromRows Tbar R₂₂' := by
    ext x c; rcases x with l | i
    · rw [hT]; simp [Qsum, transpose_submatrix, submatrix_mul_equiv]
    · rw [hR]; simp [Qsum, transpose_submatrix, submatrix_mul_equiv]
  have hcol : ‖(colVec (Cbar.submatrix (finSplitEquiv hkm') id)) j‖ = ‖(colVec Cbar) j‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_colVec_sq, norm_colVec_sq]
    exact (finSplitEquiv hkm').sum_comp (fun r ↦ (Cbar r j) ^ 2)
  rw [← hcol]; exact norm_colVec_of_orthogonal_transpose_mul_eq_fromRows hQs hupd j

/-- **Single-step trailing column norm update**: special case `k = 1` (`1 ≤ m'`). -/
theorem norm_colVec_of_orthogonal_transpose_mul_single {m' : ℕ} {col : Type*}
    {Qtilde : Matrix (Fin m') (Fin m') ℝ} (hQ : Qtilde ∈ Matrix.orthogonalGroup (Fin m') ℝ)
    (hm' : 1 ≤ m') {Cbar : Matrix (Fin m') col ℝ} {r : col → ℝ}
    {R₂₂' : Matrix (Fin (m' - 1)) col ℝ} (hr : ∀ j, r j = (Qtildeᵀ * Cbar) ⟨0, hm'⟩ j)
    (hR : R₂₂' = (Qtildeᵀ * Cbar).submatrix (fun i : Fin (m' - 1) ↦ ⟨1 + i, by omega⟩) id)
    (j : col) :
    ‖(colVec R₂₂') j‖ = Real.sqrt (‖(colVec Cbar) j‖ ^ 2 - (r j) ^ 2) := by
  let Tbar : Matrix (Fin 1) col ℝ := (Qtildeᵀ * Cbar).submatrix (Fin.castLE hm') id
  have h := norm_colVec_of_orthogonal_transpose_mul_split hQ hm' (Tbar := Tbar) rfl hR j
  rw [Fin.sum_univ_one] at h; rwa [show Tbar 0 j = r j from (hr j).symm] at h
end NormUpdate

namespace PartialPivotedQR
section SubspaceGeometry
variable {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : s ≤ m} {hsn : s ≤ n}
  (P : PartialPivotedQR A s hsm hsn)

/-- Leading `m × s` orthonormal-column block `Q₁` of `P.Q`. -/
def Q₁ : Matrix (Fin m) (Fin s) ℝ :=
  (P.Q : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hsm)
/-- Definitional formula for `PartialPivotedQR.Q₁`. -/
theorem Q₁_def : P.Q₁ = (P.Q : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hsm) := by rfl
@[simp, grind =] theorem Q₁_apply (i : Fin m) (j : Fin s) :
    P.Q₁ i j = (P.Q : Matrix (Fin m) (Fin m) ℝ) i (Fin.castLE hsm j) := by rfl

/-- Trailing `m × (m - s)` orthonormal-column block `Q₂` of `P.Q`. -/
def Q₂ : Matrix (Fin m) (Fin (m - s)) ℝ :=
  (P.Q : Matrix (Fin m) (Fin m) ℝ).submatrix id (fun i : Fin (m - s) ↦ ⟨s + i, by omega⟩)
/-- Definitional formula for `PartialPivotedQR.Q₂`. -/
theorem Q₂_def : P.Q₂ = (P.Q : Matrix (Fin m) (Fin m) ℝ).submatrix id
    (fun i : Fin (m - s) ↦ ⟨s + i, by omega⟩) := by rfl
@[simp, grind =] theorem Q₂_apply (i : Fin m) (j : Fin (m - s)) :
    P.Q₂ i j = (P.Q : Matrix (Fin m) (Fin m) ℝ) i ⟨s + j, by omega⟩ := by rfl

private lemma fromCols_Q₁_Q₂_gram :
    P.Q₁ᵀ * P.Q₁ = 1 ∧ P.Q₁ᵀ * P.Q₂ = 0 ∧ P.Q₂ᵀ * P.Q₁ = 0 ∧ P.Q₂ᵀ * P.Q₂ = 1 := by
  have hcol : fromCols P.Q₁ P.Q₂ =
      (P.Q : Matrix (Fin m) (Fin m) ℝ).submatrix (Equiv.refl (Fin m)) (finSplitEquiv hsm) := by
    ext i y; rcases y with a | b <;> simp
  have hgram : (fromCols P.Q₁ P.Q₂)ᵀ * fromCols P.Q₁ P.Q₂ = fromBlocks 1 0 0 1 := by
    rw [hcol, transpose_submatrix, submatrix_mul_equiv, (mem_orthogonalGroup_iff' _ _).mp P.Q.2,
      submatrix_one_equiv, fromBlocks_one]
  rw [transpose_fromCols, fromRows_mul_fromCols] at hgram; exact fromBlocks_inj.mp hgram

/-- The leading block `P.Q₁` has orthonormal columns (`IsUnitaryCols`). -/
theorem isUnitaryCols_Q₁ : P.Q₁.IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]; exact P.fromCols_Q₁_Q₂_gram.1

/-- The trailing block `P.Q₂` has orthonormal columns (`IsUnitaryCols`). -/
theorem isUnitaryCols_Q₂ : P.Q₂.IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]; exact P.fromCols_Q₁_Q₂_gram.2.2.2

@[simp] theorem transpose_Q₁_mul_Q₂ : P.Q₁ᵀ * P.Q₂ = 0 := P.fromCols_Q₁_Q₂_gram.2.1
@[simp] theorem transpose_Q₂_mul_Q₁ : P.Q₂ᵀ * P.Q₁ = 0 := P.fromCols_Q₁_Q₂_gram.2.2.1

private lemma inner_Q₁_Q₂_eq_zero
    (u : EuclideanSpace ℝ (Fin s)) (v : EuclideanSpace ℝ (Fin (m - s))) :
    inner ℝ (P.Q₁.toEuclideanLin u) (P.Q₂.toEuclideanLin v) = 0 := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
  have hmul : P.Q₁ᴴ.toEuclideanLin (P.Q₂.toEuclideanLin v) = (P.Q₁ᵀ * P.Q₂).toEuclideanLin v :=
    WithLp.ofLp_injective 2 (by
      change P.Q₁ᴴ *ᵥ (P.Q₂ *ᵥ v.ofLp) = (P.Q₁ᵀ * P.Q₂) *ᵥ v.ofLp
      rw [conjTranspose_eq_transpose_of_trivial, mulVec_mulVec])
  rw [hmul, P.transpose_Q₁_mul_Q₂]; simp

/-- Every unprocessed column `⟨s + j, _⟩` of `A * colPermMatrix P.perm` decomposes as
`P.Q₁ ((colVec P.R₁₂) j) + P.Q₂ ((colVec P.R₂₂) j)`. -/
theorem colVec_add_eq_Q₁_add_Q₂ (j : Fin (n - s)) :
    (colVec (A * colPermMatrix P.perm)) ⟨s + j, by omega⟩ =
      P.Q₁.toEuclideanLin ((colVec P.R₁₂) j) + P.Q₂.toEuclideanLin ((colVec P.R₂₂) j) := by
  ext i; rw [colVec_apply, P.eq_mul, Matrix.mul_apply,
    ← (finSplitEquiv hsm).sum_comp (fun r ↦ (P.Q : Matrix (Fin m) (Fin m) ℝ) i r *
      partialQRMatrix hsm hsn P.R₁₁ P.R₁₂ P.R₂₂ r ⟨s + j, by omega⟩), Fintype.sum_sum_type]
  simp [toLpLin_apply, mulVec, dotProduct]

/-- Orthogonality of the `Q₁` and `Q₂` components of every unprocessed column. -/
theorem inner_Q₁_Q₂_colVec_eq_zero (j : Fin (n - s)) :
    inner ℝ (P.Q₁.toEuclideanLin ((colVec P.R₁₂) j)) (P.Q₂.toEuclideanLin ((colVec P.R₂₂) j)) = 0 :=
  P.inner_Q₁_Q₂_eq_zero _ _

@[simp] theorem norm_Q₂_colVec (j : Fin (n - s)) :
    ‖P.Q₂.toEuclideanLin ((colVec P.R₂₂) j)‖ = ‖(colVec P.R₂₂) j‖ :=
  norm_toEuclideanLin_of_isUnitaryCols P.isUnitaryCols_Q₂ _

/-- Thin leading-column factorization `(A * colPermMatrix P.perm)[:, 0..s-1] = P.Q₁ * P.R₁₁`. -/
theorem submatrix_leadingCols_eq_Q₁_mul_R₁₁ :
    (A * colPermMatrix P.perm).submatrix id (Fin.castLE hsn) = P.Q₁ * P.R₁₁ := by
  ext i j; rw [submatrix_apply, id_eq, P.eq_mul, Matrix.mul_apply,
    ← (finSplitEquiv hsm).sum_comp (fun r ↦ (P.Q : Matrix (Fin m) (Fin m) ℝ) i r *
      partialQRMatrix hsm hsn P.R₁₁ P.R₁₂ P.R₂₂ r (Fin.castLE hsn j)), Fintype.sum_sum_type]
  simp [Matrix.mul_apply]

/-- When `P.R₁₁` is nonsingular, `range P.Q₁` coincides with the column space of the leading `s`
pivoted columns of `A`. -/
theorem range_Q₁_eq_range_leadingCols (hR₁₁ : IsUnit P.R₁₁) :
    LinearMap.range P.Q₁.toEuclideanLin = LinearMap.range
      ((A * colPermMatrix P.perm).submatrix id (Fin.castLE hsn)).toEuclideanLin := by
  rw [P.submatrix_leadingCols_eq_Q₁_mul_R₁₁]; ext y; constructor
  · rintro ⟨x, rfl⟩; refine ⟨P.R₁₁⁻¹.toEuclideanLin x, WithLp.ofLp_injective 2 ?_⟩
    change (P.Q₁ * P.R₁₁) *ᵥ (P.R₁₁⁻¹ *ᵥ x.ofLp) = P.Q₁ *ᵥ x.ofLp
    rw [mulVec_mulVec, Matrix.mul_assoc,
      mul_nonsing_inv P.R₁₁ (P.R₁₁.isUnit_iff_isUnit_det.mp hR₁₁), Matrix.mul_one]
  · rintro ⟨x, rfl⟩; refine ⟨P.R₁₁.toEuclideanLin x, WithLp.ofLp_injective 2 ?_⟩
    change P.Q₁ *ᵥ (P.R₁₁ *ᵥ x.ofLp) = (P.Q₁ * P.R₁₁) *ᵥ x.ofLp; rw [mulVec_mulVec]

/-- When `P.R₁₁` is nonsingular, `range P.Q₂` is the orthogonal complement of the leading `s`
pivoted columns of `A`. -/
theorem range_Q₂_eq_orthogonal_range_leadingCols (hR₁₁ : IsUnit P.R₁₁) :
    LinearMap.range P.Q₂.toEuclideanLin =
      (LinearMap.range
        ((A * colPermMatrix P.perm).submatrix id (Fin.castLE hsn)).toEuclideanLin)ᗮ := by
  rw [← P.range_Q₁_eq_range_leadingCols hR₁₁]
  have hle : LinearMap.range P.Q₂.toEuclideanLin ≤ (LinearMap.range P.Q₁.toEuclideanLin)ᗮ := by
    rintro _ ⟨v, rfl⟩; rw [Submodule.mem_orthogonal']
    rintro _ ⟨u, rfl⟩; rw [real_inner_comm]; exact P.inner_Q₁_Q₂_eq_zero u v
  have hsum := (LinearMap.range P.Q₁.toEuclideanLin).finrank_add_finrank_orthogonal
  rw [← P.Q₁.rank_eq_finrank_range_toEuclideanLin, P.isUnitaryCols_Q₁.rank_eq_card,
    finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at hsum
  have hr₂ : Module.finrank ℝ (LinearMap.range P.Q₂.toEuclideanLin) = m - s := by
    rw [← P.Q₂.rank_eq_finrank_range_toEuclideanLin, P.isUnitaryCols_Q₂.rank_eq_card,
      Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- When `P.R₁₁` is nonsingular, `P.Q₁ ((colVec P.R₁₂) j)` is the orthogonal projection of
`(colVec (A * colPermMatrix P.perm)) ⟨s + j, _⟩` onto the leading `s` pivoted column space. -/
theorem starProjection_colVec_eq (hR₁₁ : IsUnit P.R₁₁) (j : Fin (n - s)) :
    Submodule.starProjection
        (LinearMap.range ((A * colPermMatrix P.perm).submatrix id (Fin.castLE hsn)).toEuclideanLin)
        ((colVec (A * colPermMatrix P.perm)) ⟨s + j, by omega⟩) =
      P.Q₁.toEuclideanLin ((colVec P.R₁₂) j) := by
  have hv : P.Q₁.toEuclideanLin ((colVec P.R₁₂) j) ∈ LinearMap.range
      ((A * colPermMatrix P.perm).submatrix id (Fin.castLE hsn)).toEuclideanLin := by
    rw [← P.range_Q₁_eq_range_leadingCols hR₁₁]; exact ⟨(colVec P.R₁₂) j, rfl⟩
  have hz : P.Q₂.toEuclideanLin ((colVec P.R₂₂) j) ∈ (LinearMap.range
      ((A * colPermMatrix P.perm).submatrix id (Fin.castLE hsn)).toEuclideanLin)ᗮ := by
    rw [← P.range_Q₂_eq_orthogonal_range_leadingCols hR₁₁]; exact ⟨(colVec P.R₂₂) j, rfl⟩
  exact Submodule.eq_starProjection_of_mem_orthogonal' hv hz (P.colVec_add_eq_Q₁_add_Q₂ j)

/-- When `P.R₁₁` is nonsingular, `P.Q₂ ((colVec P.R₂₂) j)` is the orthogonal projection of
`(colVec (A * colPermMatrix P.perm)) ⟨s + j, _⟩` onto the orthogonal complement of the leading `s`
pivoted columns of `A`. -/
theorem starProjection_orthogonal_colVec_eq (hR₁₁ : IsUnit P.R₁₁) (j : Fin (n - s)) :
    Submodule.starProjection
        (LinearMap.range
          ((A * colPermMatrix P.perm).submatrix id (Fin.castLE hsn)).toEuclideanLin)ᗮ
        ((colVec (A * colPermMatrix P.perm)) ⟨s + j, by omega⟩) =
      P.Q₂.toEuclideanLin ((colVec P.R₂₂) j) := by
  rw [Submodule.starProjection_orthogonal_val, P.starProjection_colVec_eq hR₁₁ j,
    P.colVec_add_eq_Q₁_add_Q₂ j, add_sub_cancel_left]
end SubspaceGeometry
end PartialPivotedQR

/-! ### 3. Block QR Extension, Column-Pivoted QR (`QRP`), and Chan–Ipsen Bound -/

section BlockExtensionAndQRP

private def liftTrailingPerm {s n : ℕ} (hsn : s ≤ n) (σ : Equiv.Perm (Fin (n - s))) :
    Equiv.Perm (Fin n) :=
  (finSplitEquiv hsn).symm.trans (((Equiv.refl (Fin s)).sumCongr σ).trans (finSplitEquiv hsn))

private def liftTrailingOrthogonal {s m : ℕ} (hsm : s ≤ m)
    (U : Matrix (Fin (m - s)) (Fin (m - s)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 U).submatrix
    (finSplitEquiv hsm).symm (finSplitEquiv hsm).symm

private lemma liftTrailingOrthogonal_mem {s m : ℕ} (hsm : s ≤ m)
    {U : Matrix (Fin (m - s)) (Fin (m - s)) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin (m - s)) ℝ) :
    liftTrailingOrthogonal hsm U ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff']
  have hfb : (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 U)ᵀ *
      fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 U = 1 := by
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [(mem_orthogonalGroup_iff' _ _).mp hU, fromBlocks_one]
  rw [liftTrailingOrthogonal, transpose_submatrix, submatrix_mul_equiv, hfb, submatrix_one_equiv]

private lemma partialQRMatrix_mul_liftTrailingPerm {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (R₁₁ : Matrix (Fin s) (Fin s) ℝ) (R₁₂ : Matrix (Fin s) (Fin (n - s)) ℝ)
    (R₂₂ : Matrix (Fin (m - s)) (Fin (n - s)) ℝ) (σ : Equiv.Perm (Fin (n - s))) :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ * colPermMatrix (liftTrailingPerm hsn σ) =
      partialQRMatrix hsm hsn R₁₁ (R₁₂ * colPermMatrix σ) (R₂₂ * colPermMatrix σ) := by
  have hperm : colPermMatrix (liftTrailingPerm hsn σ) =
      (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 (colPermMatrix σ)).submatrix
        (finSplitEquiv hsn).symm (finSplitEquiv hsn).symm := by
    ext i j; obtain ⟨x, rfl⟩ := (finSplitEquiv hsn).surjective i
    obtain ⟨y, rfl⟩ := (finSplitEquiv hsn).surjective j
    simp only [colPermMatrix_apply, submatrix_apply, Equiv.symm_apply_apply, liftTrailingPerm,
      Equiv.trans_apply, (finSplitEquiv hsn).injective.eq_iff]
    rcases x with a | a <;> rcases y with b | b <;> simp [Matrix.one_apply, colPermMatrix_apply]
  rw [partialQRMatrix_eq_submatrix, partialQRMatrix_eq_submatrix, hperm, submatrix_mul_equiv,
    fromBlocks_multiply]; simp

private lemma isUpperTriangular_fromBlocks_submatrix {s k : ℕ}
    {R₁₁ : Matrix (Fin s) (Fin s) ℝ} {B : Matrix (Fin s) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hR : R₁₁.IsUpperTriangular) (hT : T.IsUpperTriangular) :
    ((fromBlocks R₁₁ B 0 T).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).IsUpperTriangular := by
  intro i j hij; change j < i at hij
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · exact hR (by
      change b < a; simp only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] at hij ⊢
      exact hij)
  · exfalso; simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd] at hij; omega
  · rfl
  · exact hT (by
      change b < a; simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hij ⊢
      omega)

private lemma finSumFinEquiv_symm_lt (s k : ℕ) {i : Fin (s + k)} (hi : (i : ℕ) < s) :
    finSumFinEquiv.symm i = Sum.inl ⟨i, hi⟩ :=
  finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)

private lemma finSumFinEquiv_symm_ge (s k : ℕ) {i : Fin (s + k)} (hi : s ≤ (i : ℕ)) :
    finSumFinEquiv.symm i = Sum.inr ⟨(i : ℕ) - s, by omega⟩ :=
  finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply]; ext; simp; omega)

private lemma liftTrailingOrthogonal_mul_partialQRMatrix {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (U : Matrix (Fin (m - s)) (Fin (m - s)) ℝ) (X : Matrix (Fin s) (Fin s) ℝ)
    (Y : Matrix (Fin s) (Fin (n - s)) ℝ) (Z : Matrix (Fin (m - s)) (Fin (n - s)) ℝ) :
    liftTrailingOrthogonal hsm U * partialQRMatrix hsm hsn X Y Z =
      partialQRMatrix hsm hsn X Y (U * Z) := by
  rw [liftTrailingOrthogonal, partialQRMatrix_eq_submatrix, partialQRMatrix_eq_submatrix,
    submatrix_mul_equiv, fromBlocks_multiply]; simp

namespace PartialPivotedQR
section ExtendBlockLead
variable {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : s ≤ m} {hsn : s ≤ n}
  (P : PartialPivotedQR A s hsm hsn) {k : ℕ} (hsn' : s + k ≤ n) (σ : Equiv.Perm (Fin (n - s)))

/-- Leading `s × k` sub-block `B` of `P.R₁₂ * colPermMatrix σ`. -/
abbrev blockTopLead : Matrix (Fin s) (Fin k) ℝ :=
  (P.R₁₂ * colPermMatrix σ).submatrix id (Fin.castLE (by omega))

/-- Remaining `s × (n - (s + k))` sub-block `B̄` of `P.R₁₂ * colPermMatrix σ`. -/
abbrev blockTopTrail : Matrix (Fin s) (Fin (n - (s + k))) ℝ :=
  (P.R₁₂ * colPermMatrix σ).submatrix id (fun j : Fin (n - (s + k)) ↦ ⟨k + j, by omega⟩)

/-- Selected `(m - s) × k` trailing panel `C` of `P.R₂₂ * colPermMatrix σ`. -/
abbrev blockPanel : Matrix (Fin (m - s)) (Fin k) ℝ :=
  (P.R₂₂ * colPermMatrix σ).submatrix id (Fin.castLE (by omega))

/-- Remaining `(m - s) × (n - (s + k))` trailing submatrix `C̄` of `P.R₂₂ * colPermMatrix σ`. -/
abbrev blockTrail : Matrix (Fin (m - s)) (Fin (n - (s + k))) ℝ :=
  (P.R₂₂ * colPermMatrix σ).submatrix id (fun j : Fin (n - (s + k)) ↦ ⟨k + j, by omega⟩)

/-- Compact WY orthogonal matrix `Q̃ ∈ orthogonalGroup (Fin (m - s)) ℝ` for `P.blockPanel`. -/
noncomputable abbrev blockReflector : Matrix (Fin (m - s)) (Fin (m - s)) ℝ :=
  compactWYMatrix (panelHouseholderVecs (P.blockPanel hsn' σ))
end ExtendBlockLead

section ExtendBlockProps
variable {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : s ≤ m} {hsn : s ≤ n}
  (P : PartialPivotedQR A s hsm hsn) {k : ℕ}
  (hsm' : s + k ≤ m) (hsn' : s + k ≤ n) (σ : Equiv.Perm (Fin (n - s)))

/-- Upper-triangular `k × k` block `T = panelUpperT (P.blockPanel hsn' σ) _`. -/
noncomputable abbrev blockUpperT : Matrix (Fin k) (Fin k) ℝ :=
  panelUpperT (P.blockPanel hsn' σ) (by omega)

/-- Top `k × (n - (s + k))` block `T̄` of `(P.blockReflector hsn' σ)ᵀ * P.blockTrail hsn' σ`. -/
noncomputable abbrev blockUpperTrail : Matrix (Fin k) (Fin (n - (s + k))) ℝ :=
  ((P.blockReflector hsn' σ)ᵀ * P.blockTrail hsn' σ).submatrix (Fin.castLE (by omega)) id

private lemma partialQRMatrix_extendBlock_eq :
    partialQRMatrix hsm' hsn'
        ((fromBlocks P.R₁₁ (P.blockTopLead hsn' σ) 0 (P.blockUpperT hsm' hsn' σ)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm)
        ((fromRows (P.blockTopTrail hsn' σ) (P.blockUpperTrail hsm' hsn' σ)).submatrix
          finSumFinEquiv.symm id)
        (((P.blockReflector hsn' σ)ᵀ * P.blockTrail hsn' σ).submatrix
          (fun i : Fin (m - (s + k)) ↦ ⟨k + i, by omega⟩) id) =
      partialQRMatrix hsm hsn P.R₁₁ (P.R₁₂ * colPermMatrix σ)
        ((P.blockReflector hsn' σ)ᵀ * (P.R₂₂ * colPermMatrix σ)) := by
  ext i j; by_cases hi : (i : ℕ) < s
  · by_cases hj : (j : ℕ) < s
    · rw [partialQRMatrix_lt_lt hsm' hsn' _ _ _ (by omega) (by omega),
        partialQRMatrix_lt_lt hsm hsn _ _ _ hi hj, submatrix_apply,
        finSumFinEquiv_symm_lt s k hi, finSumFinEquiv_symm_lt s k hj]; rfl
    · replace hj := Nat.le_of_not_lt hj; by_cases hjsk : (j : ℕ) < s + k
      · rw [partialQRMatrix_lt_lt hsm' hsn' _ _ _ (by omega) hjsk,
          partialQRMatrix_lt_ge hsm hsn _ _ _ hi hj, submatrix_apply,
          finSumFinEquiv_symm_lt s k hi, finSumFinEquiv_symm_ge s k hj]; rfl
      · replace hjsk := Nat.le_of_not_lt hjsk
        rw [partialQRMatrix_lt_ge hsm' hsn' _ _ _ (by omega) hjsk,
          partialQRMatrix_lt_ge hsm hsn _ _ _ hi hj, submatrix_apply,
          finSumFinEquiv_symm_lt s k hi, id_eq, fromRows_apply_inl]
        dsimp only [blockTopTrail]
        rw [submatrix_apply, id_eq, mul_colPermMatrix_apply, mul_colPermMatrix_apply,
          show (⟨k + ((j : ℕ) - (s + k)), by omega⟩ : Fin (n - s)) = ⟨(j : ℕ) - s, by omega⟩
            by ext; simp; omega]
  · replace hi := Nat.le_of_not_lt hi; by_cases hj : (j : ℕ) < s
    · by_cases hisk : (i : ℕ) < s + k
      · rw [partialQRMatrix_lt_lt hsm' hsn' _ _ _ hisk (by omega),
          partialQRMatrix_ge_lt hsm hsn _ _ _ hi hj, submatrix_apply,
          finSumFinEquiv_symm_ge s k hi, finSumFinEquiv_symm_lt s k hj]; rfl
      · rw [partialQRMatrix_ge_lt hsm' hsn' _ _ _ (Nat.le_of_not_lt hisk) (by omega),
          partialQRMatrix_ge_lt hsm hsn _ _ _ hi hj]
    · replace hj := Nat.le_of_not_lt hj; rw [partialQRMatrix_ge_ge hsm hsn _ _ _ hi hj]
      by_cases hisk : (i : ℕ) < s + k <;> by_cases hjsk : (j : ℕ) < s + k
      · rw [partialQRMatrix_lt_lt hsm' hsn' _ _ _ hisk hjsk, submatrix_apply,
          finSumFinEquiv_symm_ge s k hi, finSumFinEquiv_symm_ge s k hj]
        simp only [fromBlocks_apply₂₂, panelUpperT_apply, submatrix_apply, id_eq, Matrix.mul_apply]
        rfl
      · replace hjsk := Nat.le_of_not_lt hjsk
        rw [partialQRMatrix_lt_ge hsm' hsn' _ _ _ hisk hjsk, submatrix_apply,
          finSumFinEquiv_symm_ge s k hi, id_eq, fromRows_apply_inr]
        dsimp only [blockUpperTrail, blockTrail]
        rw [submatrix_apply, id_eq, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [submatrix_apply, id_eq, Fin.castLE_mk]
        rw [show (⟨k + ((j : ℕ) - (s + k)), by omega⟩ : Fin (n - s)) = ⟨(j : ℕ) - s, by omega⟩
          by ext; simp; omega]
      · replace hisk := Nat.le_of_not_lt hisk; rw [partialQRMatrix_ge_lt hsm' hsn' _ _ _ hisk hjsk]
        have hpan := compactWYMatrix_transpose_mul_panel_eq_zero_of_le
          (P.blockPanel hsn' σ) ⟨(i : ℕ) - s, by omega⟩ (by simp; omega) ⟨(j : ℕ) - s, by omega⟩
        simpa only [Matrix.mul_apply, submatrix_apply, id_eq, Fin.castLE_mk] using hpan.symm
      · replace hisk := Nat.le_of_not_lt hisk; replace hjsk := Nat.le_of_not_lt hjsk
        rw [partialQRMatrix_ge_ge hsm' hsn' _ _ _ hisk hjsk]
        simp only [submatrix_apply, id_eq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [show (⟨k + ((i : ℕ) - (s + k)), by omega⟩ : Fin (m - s)) = ⟨(i : ℕ) - s, by omega⟩
          by ext; simp; omega,
          show (⟨k + ((j : ℕ) - (s + k)), by omega⟩ : Fin (n - s)) = ⟨(j : ℕ) - s, by omega⟩
          by ext; simp; omega]

/-- **Reusable block QR extension constructor**: advances a step-`s` partial pivoted QR
factorization `P` by `k` columns (`s + k ≤ m`, `s + k ≤ n`) selected by `σ`. -/
noncomputable def extendBlock : PartialPivotedQR A (s + k) hsm' hsn' where
  perm := P.perm * liftTrailingPerm hsn σ
  Q := P.Q * ⟨liftTrailingOrthogonal hsm (P.blockReflector hsn' σ),
    liftTrailingOrthogonal_mem hsm (compactWYMatrix_mem_orthogonalGroup _)⟩
  R₁₁ := (fromBlocks P.R₁₁ (P.blockTopLead hsn' σ) 0 (P.blockUpperT hsm' hsn' σ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  R₁₂ := (fromRows (P.blockTopTrail hsn' σ) (P.blockUpperTrail hsm' hsn' σ)).submatrix
    finSumFinEquiv.symm id
  R₂₂ := ((P.blockReflector hsn' σ)ᵀ * P.blockTrail hsn' σ).submatrix
    (fun i : Fin (m - (s + k)) ↦ ⟨k + i, by omega⟩) id
  isUpperTriangular_R₁₁ :=
    isUpperTriangular_fromBlocks_submatrix P.isUpperTriangular_R₁₁
      (isUpperTriangular_panelUpperT _ _)
  eq_mul := by
    rw [colPermMatrix_mul, ← Matrix.mul_assoc, P.eq_mul, Matrix.mul_assoc,
      partialQRMatrix_mul_liftTrailingPerm, Submonoid.coe_mul, Matrix.mul_assoc,
      P.partialQRMatrix_extendBlock_eq hsm' hsn' σ, liftTrailingOrthogonal_mul_partialQRMatrix,
      ← Matrix.mul_assoc, (mem_orthogonalGroup_iff _ _).mp (compactWYMatrix_mem_orthogonalGroup _),
      Matrix.one_mul]

@[simp] theorem extendBlock_R₁₁ : (P.extendBlock hsm' hsn' σ).R₁₁ =
    (fromBlocks P.R₁₁ (P.blockTopLead hsn' σ) 0 (P.blockUpperT hsm' hsn' σ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by rfl
@[simp] theorem extendBlock_R₁₂ : (P.extendBlock hsm' hsn' σ).R₁₂ =
    (fromRows (P.blockTopTrail hsn' σ) (P.blockUpperTrail hsm' hsn' σ)).submatrix
      finSumFinEquiv.symm id := by rfl
@[simp] theorem extendBlock_R₂₂ : (P.extendBlock hsm' hsn' σ).R₂₂ =
    ((P.blockReflector hsn' σ)ᵀ * P.blockTrail hsn' σ).submatrix
      (fun i : Fin (m - (s + k)) ↦ ⟨k + i, by omega⟩) id := by rfl

/-- The minimum singular value of `(P.extendBlock hsm' hsn' σ).R₁₁` equals that of `fromBlocks`. -/
theorem minSingularValue_extendBlock_R₁₁ :
    (P.extendBlock hsm' hsn' σ).R₁₁.minSingularValue =
      (fromBlocks P.R₁₁ (P.blockTopLead hsn' σ) 0
        (P.blockUpperT hsm' hsn' σ)).minSingularValue := by
  rw [extendBlock_R₁₁, minSingularValue_submatrix_equiv]

/-- Block triangularization `(Q̃ᵀ * (P.R₂₂ * colPermMatrix σ))` =
`[[T, T̄]; [0, (P.extendBlock hsm' hsn' σ).R₂₂]]`. -/
theorem transpose_blockReflector_mul_R₂₂_eq_fromBlocks :
    ((P.blockReflector hsn' σ)ᵀ * (P.R₂₂ * colPermMatrix σ)).submatrix
        (finSumFinEquiv.trans (finCongr (by omega : k + (m - (s + k)) = m - s)))
        (finSumFinEquiv.trans (finCongr (by omega : k + (n - (s + k)) = n - s))) =
      fromBlocks (P.blockUpperT hsm' hsn' σ) (P.blockUpperTrail hsm' hsn' σ) 0
        (P.extendBlock hsm' hsn' σ).R₂₂ := by
  have hm_eq : k + (m - (s + k)) = m - s := by omega
  have hn_eq : k + (n - (s + k)) = n - s := by omega
  ext x y; rcases x with i | i <;> rcases y with j | j
  · simp only [submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
      fromBlocks_apply₁₁, panelUpperT_apply, id_eq, Matrix.mul_apply]
    rw [show Fin.cast hm_eq (Fin.castAdd (m - (s + k)) i) = Fin.castLE (by omega) i by ext; simp,
      show Fin.cast hn_eq (Fin.castAdd (n - (s + k)) j) = Fin.castLE (by omega) j by ext; simp]
  · simp only [submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finCongr_apply, fromBlocks_apply₁₂, id_eq, Matrix.mul_apply]
    rw [show Fin.cast hm_eq (Fin.castAdd (m - (s + k)) i) = Fin.castLE (by omega) i by ext; simp,
      show Fin.cast hn_eq (Fin.natAdd k j) = ⟨k + j, by omega⟩ by ext; simp]
  · simp only [submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_right,
      finSumFinEquiv_apply_left, finCongr_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [show Fin.cast hm_eq (Fin.natAdd k i) = ⟨k + i, by omega⟩ by ext; simp,
      show Fin.cast hn_eq (Fin.castAdd (n - (s + k)) j) = Fin.castLE (by omega) j by ext; simp]
    simpa only [Matrix.mul_apply, submatrix_apply, id_eq] using
      compactWYMatrix_transpose_mul_panel_eq_zero_of_le (P.blockPanel hsn' σ)
        ⟨k + i, by omega⟩ (by simp) j
  · simp only [submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      fromBlocks_apply₂₂, extendBlock_R₂₂, id_eq, Matrix.mul_apply]
    rw [show Fin.cast hm_eq (Fin.natAdd k i) = ⟨k + i, by omega⟩ by ext; simp,
      show Fin.cast hn_eq (Fin.natAdd k j) = ⟨k + j, by omega⟩ by ext; simp]

/-- `P.blockUpperT hsm' hsn' σ` and `P.blockPanel hsn' σ` have identical singular values. -/
theorem singularValues_blockUpperT_eq :
    (P.blockUpperT hsm' hsn' σ).toEuclideanLin.singularValues =
      (P.blockPanel hsn' σ).toEuclideanLin.singularValues := by
  have hm_eq : k + (m - (s + k)) = m - s := by omega
  let e : Fin k ⊕ Fin (m - (s + k)) ≃ Fin (m - s) := finSumFinEquiv.trans (finCongr hm_eq)
  have hsub : ((P.blockReflector hsn' σ)ᵀ * P.blockPanel hsn' σ).submatrix e id =
      fromRows (P.blockUpperT hsm' hsn' σ) (0 : Matrix (Fin (m - (s + k))) (Fin k) ℝ) := by
    ext x j; rcases x with i | i
    · simp only [e, submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
        id_eq, fromRows_apply_inl, panelUpperT_apply]
      rw [show Fin.cast hm_eq (Fin.castAdd (m - (s + k)) i) = Fin.castLE (by omega) i by ext; simp]
    · simp only [e, submatrix_apply, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply, id_eq, fromRows_apply_inr, Matrix.zero_apply]
      rw [show Fin.cast hm_eq (Fin.natAdd k i) = ⟨k + i, by omega⟩ by ext; simp]
      exact compactWYMatrix_transpose_mul_panel_eq_zero_of_le (P.blockPanel hsn' σ)
        ⟨k + i, by omega⟩ (by simp) j
  calc (P.blockUpperT hsm' hsn' σ).toEuclideanLin.singularValues
      = (((P.blockReflector hsn' σ)ᵀ * P.blockPanel hsn' σ).submatrix
          e (Equiv.refl (Fin k))).toEuclideanLin.singularValues := by
        rw [← singularValues_toEuclideanLin_fromRows_zero (p := Fin (m - (s + k))), ← hsub]; rfl
    _ = (P.blockPanel hsn' σ).toEuclideanLin.singularValues :=
        (singularValues_toEuclideanLin_submatrix_equiv _ e (Equiv.refl _)).trans
          (singularValues_toEuclideanLin_orthogonal_mul
            (transpose_mem_orthogonalGroup (compactWYMatrix_mem_orthogonalGroup _)) _)

/-- `P.blockUpperT hsm' hsn' σ` and `P.blockPanel hsn' σ` have the same `minSingularValue`. -/
theorem minSingularValue_blockUpperT :
    (P.blockUpperT hsm' hsn' σ).minSingularValue = (P.blockPanel hsn' σ).minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def, P.singularValues_blockUpperT_eq]

open scoped Matrix.Norms.L2Operator in
/-- `‖fromRows (P.blockTopLead hsn' σ) (P.blockUpperT hsm' hsn' σ)‖ ≤ ‖A‖`. -/
theorem l2_opNorm_fromRows_blockTopLead_blockUpperT_le :
    ‖fromRows (P.blockTopLead hsn' σ) (P.blockUpperT hsm' hsn' σ)‖ ≤ ‖A‖ := by
  let P' := P.extendBlock hsm' hsn' σ
  let M := partialQRMatrix hsm' hsn' P'.R₁₁ P'.R₁₂ P'.R₂₂
  let g : Fin k ↪ Fin n :=
    ⟨fun j ↦ ⟨s + j, by omega⟩, fun a b hab ↦ Fin.ext (by simp only [Fin.mk.injEq] at hab; omega)⟩
  have hsub : M.submatrix (Fin.castLEEmb hsm') g =
      (fromRows (P.blockTopLead hsn' σ) (P.blockUpperT hsm' hsn' σ)).submatrix
        finSumFinEquiv.symm (Equiv.refl (Fin k)) := by
    ext i j; have hi : (Fin.castLEEmb hsm' i : ℕ) < s + k := i.isLt
    have hj : (g j : ℕ) < s + k := by change s + (j : ℕ) < s + k; omega
    change partialQRMatrix hsm' hsn' P'.R₁₁ P'.R₁₂ P'.R₂₂ (Fin.castLEEmb hsm' i) (g j) = _
    rw [partialQRMatrix_lt_lt hsm' hsn' _ _ _ hi hj,
      show (⟨(Fin.castLEEmb hsm' i : ℕ), hi⟩ : Fin (s + k)) = i from rfl,
      show (⟨(g j : ℕ), hj⟩ : Fin (s + k)) = Fin.natAdd s j by ext; rfl]
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i; rcases x with a | a <;> simp [P']
  have hnorm : ‖fromRows (P.blockTopLead hsn' σ) (P.blockUpperT hsm' hsn' σ)‖ =
      ‖M.submatrix (Fin.castLEEmb hsm') g‖ := by
    rw [hsub, l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
      singularValues_toEuclideanLin_submatrix_equiv]
  exact hnorm.trans_le ((l2_opNorm_submatrix_le M (Fin.castLEEmb hsm') g).trans_eq
    P'.l2_opNorm_partialQRMatrix_eq)

/-- Block partial column norm update directly along `P.extendBlock hsm' hsn' σ`. -/
theorem norm_colVec_extendBlock_R₂₂ (j : Fin (n - (s + k))) :
    ‖(colVec (P.extendBlock hsm' hsn' σ).R₂₂) j‖ =
      Real.sqrt (‖(colVec P.R₂₂) (σ ⟨k + j, by omega⟩)‖ ^ 2 -
        ∑ l : Fin k, (P.blockUpperTrail hsm' hsn' σ l j) ^ 2) := by
  let R₂₂_raw : Matrix (Fin ((m - s) - k)) (Fin (n - (s + k))) ℝ :=
    ((P.blockReflector hsn' σ)ᵀ * P.blockTrail hsn' σ).submatrix
      (fun i : Fin ((m - s) - k) ↦ ⟨k + i, by omega⟩) id
  have hraw := norm_colVec_of_orthogonal_transpose_mul_split
    (compactWYMatrix_mem_orthogonalGroup _) (by omega : k ≤ m - s)
    (Tbar := P.blockUpperTrail hsm' hsn' σ) (R₂₂' := R₂₂_raw) rfl rfl j
  have hcol_R : ‖(colVec (P.extendBlock hsm' hsn' σ).R₂₂) j‖ = ‖(colVec R₂₂_raw) j‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_colVec_sq, norm_colVec_sq, extendBlock_R₂₂]
      exact Fintype.sum_equiv (finCongr (by omega : m - (s + k) = (m - s) - k)) _ _ fun _ ↦ rfl)
  have hcol_C : ‖(colVec (P.blockTrail hsn' σ)) j‖ = ‖(colVec P.R₂₂) (σ ⟨k + j, by omega⟩)‖ := by
    congr 1; ext i; simp
  rw [hcol_R, hraw, hcol_C]

/-- Extending a partial pivoted QR factorization never increases `maxColNorm` of `R₂₂`. -/
theorem maxColNorm_extendBlock_R₂₂_le :
    (maxColNorm (P.extendBlock hsm' hsn' σ).R₂₂) ≤ (maxColNorm P.R₂₂) := by
  refine (maxColNorm_le_iff (maxColNorm_nonneg P.R₂₂)).mpr fun j ↦ ?_
  rw [P.norm_colVec_extendBlock_R₂₂ hsm' hsn' σ j]
  have hsum : 0 ≤ ∑ l : Fin k, (P.blockUpperTrail hsm' hsn' σ l j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (Real.sqrt_le_sqrt (by linarith)).trans
    ((Real.sqrt_sq (norm_nonneg _)).trans_le ((norm_colVec_le_maxColNorm P.R₂₂) _))
end ExtendBlockProps
end PartialPivotedQR

private noncomputable def maxColNormIndex {m' n' : ℕ} (hn' : 0 < n')
    (M : Matrix (Fin m') (Fin n') ℝ) : Fin n' :=
  @Classical.choose _ _ (@exists_norm_colVec_eq_maxColNorm _ _ _ _ ⟨⟨0, hn'⟩⟩ M)

@[simp] private lemma norm_colVec_maxColNormIndex {m' n' : ℕ} (hn' : 0 < n')
    (M : Matrix (Fin m') (Fin n') ℝ) : ‖(colVec M) (maxColNormIndex hn' M)‖ = (maxColNorm M) :=
  @Classical.choose_spec _ _ (@exists_norm_colVec_eq_maxColNorm _ _ _ _ ⟨⟨0, hn'⟩⟩ M)

namespace PartialPivotedQR
section QRPStep
variable {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : s ≤ m} {hsn : s ≤ n}
  (P : PartialPivotedQR A s hsm hsn)

/-- Trailing transposition moving a maximum-norm column of `P.R₂₂` to position `0`. -/
noncomputable def qrpPivotPerm (hsn' : s + 1 ≤ n) : Equiv.Perm (Fin (n - s)) :=
  swapLeadingPerm (by omega : 1 ≤ n - s)
    ⟨fun _ : Fin 1 ↦ maxColNormIndex (by omega) P.R₂₂, fun a b _ ↦ Subsingleton.elim a b⟩

/-- **Single greedy step of column-pivoted QR (`QRP`)**: advances step `s` to step `s + 1`. -/
noncomputable def qrpStep (hsm' : s + 1 ≤ m) (hsn' : s + 1 ≤ n) :
    PartialPivotedQR A (s + 1) hsm' hsn' :=
  P.extendBlock hsm' hsn' (P.qrpPivotPerm hsn')
/-- Definitional expansion of `PartialPivotedQR.qrpStep`. -/
theorem qrpStep_def (hsm' : s + 1 ≤ m) (hsn' : s + 1 ≤ n) :
    P.qrpStep hsm' hsn' = P.extendBlock hsm' hsn' (P.qrpPivotPerm hsn') := by rfl

private lemma abs_blockUpperT_qrpPivotPerm_zero (hsm' : s + 1 ≤ m) (hsn' : s + 1 ≤ n) :
    |P.blockUpperT hsm' hsn' (P.qrpPivotPerm hsn') 0 0| = (maxColNorm P.R₂₂) := by
  change |panelUpperT (P.blockPanel hsn' (P.qrpPivotPerm hsn')) (by omega)
    ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩| = (maxColNorm P.R₂₂)
  rw [abs_panelUpperT_zero_zero]
  have hcol : WithLp.toLp 2 (fun i ↦ P.blockPanel hsn' (P.qrpPivotPerm hsn') i ⟨0, Nat.one_pos⟩) =
      (colVec P.R₂₂) (maxColNormIndex (by omega) P.R₂₂) := by
    ext i; change (P.R₂₂ * colPermMatrix (P.qrpPivotPerm hsn')) i (Fin.castLE (by omega) 0) = _
    rw [mul_colPermMatrix_apply,
      show Fin.castLE (by omega : 1 ≤ n - s) (0 : Fin 1) = ⟨0, by omega⟩ from rfl,
      show P.qrpPivotPerm hsn' ⟨0, by omega⟩ = maxColNormIndex (by omega) P.R₂₂ from
        swapLeadingPerm_castLE (by omega : 1 ≤ n - s) _ 0, colVec_apply]
  rw [hcol, norm_colVec_maxColNormIndex]

@[simp] theorem abs_qrpStep_R₁₁_last (hsm' : s + 1 ≤ m) (hsn' : s + 1 ≤ n) :
    |(P.qrpStep hsm' hsn').R₁₁ ⟨s, by omega⟩ ⟨s, by omega⟩| = (maxColNorm P.R₂₂) := by
  rw [qrpStep_def, extendBlock_R₁₁,
    show (⟨s, by omega⟩ : Fin (s + 1)) = Fin.natAdd s (0 : Fin 1) by ext; simp]
  simp only [submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]
  exact P.abs_blockUpperT_qrpPivotPerm_zero hsm' hsn'

@[simp] theorem qrpStep_R₁₁_castSucc (hsm' : s + 1 ≤ m) (hsn' : s + 1 ≤ n) (i j : Fin s) :
    (P.qrpStep hsm' hsn').R₁₁ (Fin.castAdd 1 i) (Fin.castAdd 1 j) = P.R₁₁ i j := by
  rw [qrpStep_def, extendBlock_R₁₁]; simp
end QRPStep
end PartialPivotedQR

/-- `k`-step iterated column-pivoted QR factorization (`QRP`) from `PartialPivotedQR.init A`. -/
noncomputable def qrpIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (k : ℕ) → (hkm : k ≤ m) → (hkn : k ≤ n) → PartialPivotedQR A k hkm hkn
  | 0, _, _ => PartialPivotedQR.init A
  | k + 1, hkm, hkn =>
      (qrpIter A k (Nat.le_of_succ_le hkm) (Nat.le_of_succ_le hkn)).qrpStep hkm hkn

@[simp] theorem qrpIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hkm : 0 ≤ m) (hkn : 0 ≤ n) :
    qrpIter A 0 hkm hkn = PartialPivotedQR.init A := by rfl
@[simp] theorem qrpIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hkm : k + 1 ≤ m) (hkn : k + 1 ≤ n) :
    qrpIter A (k + 1) hkm hkn =
      (qrpIter A k (Nat.le_of_succ_le hkm) (Nat.le_of_succ_le hkn)).qrpStep hkm hkn := by rfl

private lemma maxColNorm_qrpIter_R₂₂_le_last_diag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) :
    (maxColNorm (qrpIter A k hkm hkn).R₂₂) ≤
      |(qrpIter A k hkm hkn).R₁₁ ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩| := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one.mpr hk; simp only [qrpIter_succ, Nat.add_sub_cancel]
  rw [(qrpIter A s _ _).abs_qrpStep_R₁₁_last hkm hkn]
  exact (qrpIter A s _ _).maxColNorm_extendBlock_R₂₂_le hkm hkn _

/-- **Diagonal modulus monotonicity of `QRP`**: the diagonal elements of `(qrpIter A k hkm hkn).R₁₁`
are monotonically non-increasing in absolute value. -/
theorem abs_diag_qrpIter_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) {i j : Fin k} (hij : i ≤ j) :
    |(qrpIter A k hkm hkn).R₁₁ j j| ≤ |(qrpIter A k hkm hkn).R₁₁ i i| := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    set Ps := qrpIter A s (Nat.le_of_succ_le hkm) (Nat.le_of_succ_le hkn)
    by_cases hjs : (j : ℕ) < s
    · have his : (i : ℕ) < s := lt_of_le_of_lt hij hjs
      rw [qrpIter_succ, show i = Fin.castAdd 1 ⟨i, his⟩ from rfl,
        show j = Fin.castAdd 1 ⟨j, hjs⟩ from rfl,
        Ps.qrpStep_R₁₁_castSucc, Ps.qrpStep_R₁₁_castSucc]
      exact ih (Nat.le_of_succ_le hkm) (Nat.le_of_succ_le hkn) hij
    · have hj_val : (j : ℕ) = s := by omega
      by_cases his : (i : ℕ) = s
      · rw [show i = j from Fin.ext (his.trans hj_val.symm)]
      · have hi_lt : (i : ℕ) < s := by omega
        rw [qrpIter_succ, show j = ⟨s, by omega⟩ from Fin.ext hj_val,
          show i = Fin.castAdd 1 ⟨i, hi_lt⟩ from rfl,
          Ps.abs_qrpStep_R₁₁_last, Ps.qrpStep_R₁₁_castSucc]
        exact (maxColNorm_qrpIter_R₂₂_le_last_diag A (by omega) _ _).trans
          (ih (Nat.le_of_succ_le hkm) (Nat.le_of_succ_le hkn)
            (show (⟨i, hi_lt⟩ : Fin s) ≤ ⟨s - 1, by omega⟩ by simp [Fin.le_iff_val_le_val]; omega))

/-- Full `min m n`-step `QRP` has monotonically non-increasing diagonal moduli in `R₁₁`. -/
theorem abs_diag_qrpIter_min_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (fun i : Fin (min m n) ↦
      |(qrpIter A (min m n) (Nat.min_le_left m n) (Nat.min_le_right m n)).R₁₁ i i|) :=
  fun _ _ hij ↦ abs_diag_qrpIter_antitone A (Nat.min_le_left m n) (Nat.min_le_right m n) hij

private lemma isUnit_of_minSingularValue_pos {s : ℕ} {R : Matrix (Fin s) (Fin s) ℝ}
    (h : 0 < R.minSingularValue) : IsUnit R := by
  have hinj_euc : Function.Injective R.toEuclideanLin := (R.minSingularValue_pos_iff.mp h).2
  have hinj_mv : Function.Injective R.mulVec := fun x y hxy ↦
    congrArg WithLp.ofLp (hinj_euc (WithLp.ofLp_injective 2 hxy))
  have hdet2 : IsUnit (Rᴴ * R).det := (Rᴴ * R).isUnit_iff_isUnit_det.mp
    ((isUnit_conjTranspose_mul_self_iff_mulVec_injective R).mpr hinj_mv)
  rw [det_mul, det_conjTranspose, star_trivial] at hdet2
  exact R.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr fun hd ↦
    not_isUnit_zero (by rwa [hd, zero_mul] at hdet2))

open scoped Matrix.Norms.L2Operator in
private lemma maxColNorm_fin_one (T : Matrix (Fin 1) (Fin 1) ℝ) : (maxColNorm T) = |T 0 0| := by
  have h0 : ‖(colVec T) 0‖ = |T 0 0| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    (by rw [(norm_colVec_sq T) 0, Fin.sum_univ_one, sq_abs])
  exact le_antisymm ((maxColNorm_le_iff (abs_nonneg _)).mpr fun j ↦ by fin_cases j; exact h0.le)
    (h0 ▸ (norm_colVec_le_maxColNorm T) 0)

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_fin_one (T : Matrix (Fin 1) (Fin 1) ℝ) : ‖T‖ = |T 0 0| :=
  le_antisymm ((l2_opNorm_le_sqrt_card_mul_maxColNorm T).trans_eq
    (by rw [Fintype.card_fin, maxColNorm_fin_one]; simp))
    (maxColNorm_fin_one T ▸ (maxColNorm_le_l2_opNorm T))

open scoped Matrix.Norms.L2Operator in
private lemma minSingularValue_fin_one (T : Matrix (Fin 1) (Fin 1) ℝ) :
    T.minSingularValue = |T 0 0| := by
  rw [minSingularValue_def, Fintype.card_fin]
  exact T.l2_opNorm_eq_singularValues_zero.symm.trans (l2_opNorm_fin_one T)

namespace PartialPivotedQR
open scoped Matrix.Norms.L2Operator in
/-- **Chan–Ipsen single-step `QRP` singular-value lower bound**: for `1 ≤ s`, `s + 1 ≤ m`,
`s + 1 ≤ n`, and `A ≠ 0`, `P.qrpStep hsm' hsn'` satisfies
`σ_{s+1}(A) * (σ_min(P.R₁₁) / ‖A‖) * (1 / √(2 * (n - s) * (s + 1))) ≤
  σ_min((P.qrpStep hsm' hsn').R₁₁)`. -/
theorem minSingularValue_qrpStep_ge {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : s ≤ m} {hsn : s ≤ n} (P : PartialPivotedQR A s hsm hsn)
    (hs : 1 ≤ s) (hsm' : s + 1 ≤ m) (hsn' : s + 1 ≤ n) (hA : A ≠ 0) :
    A.toEuclideanLin.singularValues s * (P.R₁₁.minSingularValue / ‖A‖) *
        (1 / Real.sqrt (2 * ((n - s : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ))) ≤
      (P.qrpStep hsm' hsn').R₁₁.minSingularValue := by
  rcases eq_or_lt_of_le P.R₁₁.minSingularValue_nonneg with hσ0 | hσ_pos
  · rw [← hσ0, zero_div, mul_zero, zero_mul]
    exact (P.qrpStep hsm' hsn').R₁₁.minSingularValue_nonneg
  by_cases hR₂₂ : P.R₂₂ = 0
  · have hsv0 : A.toEuclideanLin.singularValues s = 0 :=
      le_antisymm (P.singularValues_le_l2_opNorm_R₂₂.trans_eq (by rw [hR₂₂, norm_zero]))
        (A.toEuclideanLin.singularValues_nonneg s)
    rw [hsv0, zero_mul, zero_mul]; exact (P.qrpStep hsm' hsn').R₁₁.minSingularValue_nonneg
  · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
    set σ := P.qrpPivotPerm hsn'; set T := P.blockUpperT hsm' hsn' σ
    have hT_abs : |T 0 0| = (maxColNorm P.R₂₂) := P.abs_blockUpperT_qrpPivotPerm_zero hsm' hsn'
    have hmax_pos : 0 < maxColNorm P.R₂₂ := lt_of_le_of_ne (maxColNorm_nonneg P.R₂₂)
      (Ne.symm ((maxColNorm_eq_zero_iff (A := P.R₂₂)).not.mpr hR₂₂))
    have hT_unit : IsUnit T := T.isUnit_iff_isUnit_det.mpr
      (det_fin_one T ▸ isUnit_iff_ne_zero.mpr (abs_pos.mp (hT_abs ▸ hmax_pos)))
    have hsqrt_ns_pos : 0 < Real.sqrt ((n - s : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsv_le : A.toEuclideanLin.singularValues s / Real.sqrt ((n - s : ℕ) : ℝ) ≤
        T.minSingularValue := by
      rw [div_le_iff₀ hsqrt_ns_pos, (minSingularValue_fin_one T).trans hT_abs, mul_comm]
      exact P.singularValues_le_l2_opNorm_R₂₂.trans
        ((l2_opNorm_le_sqrt_card_mul_maxColNorm P.R₂₂).trans_eq (by rw [Fintype.card_fin]))
    have hfb := minSingularValue_fromBlocks_upper_ge (isUnit_of_minSingularValue_pos hσ_pos) hT_unit
      (P.l2_opNorm_fromRows_blockTopLead_blockUpperT_le hsm' hsn' σ)
      P.minSingularValue_R₁₁_le_l2_opNorm
    rw [← P.minSingularValue_extendBlock_R₁₁ hsm' hsn' σ, ← P.qrpStep_def hsm' hsn'] at hfb
    have hsqrt_le : Real.sqrt 2 * Real.sqrt ((n - s : ℕ) : ℝ) ≤
        Real.sqrt (2 * ((n - s : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul two_pos.le]; refine Real.sqrt_le_sqrt ?_
      have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 s
      nlinarith
    have hinv_le := one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr two_pos) hsqrt_ns_pos)
      hsqrt_le
    have hcoef : 0 ≤ A.toEuclideanLin.singularValues s * (P.R₁₁.minSingularValue / ‖A‖) :=
      mul_nonneg (A.toEuclideanLin.singularValues_nonneg s) (div_nonneg hσ_pos.le hA_pos.le)
    calc A.toEuclideanLin.singularValues s * (P.R₁₁.minSingularValue / ‖A‖) *
          (1 / Real.sqrt (2 * ((n - s : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ)))
        ≤ A.toEuclideanLin.singularValues s * (P.R₁₁.minSingularValue / ‖A‖) *
            (1 / (Real.sqrt 2 * Real.sqrt ((n - s : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le hcoef
      _ = P.R₁₁.minSingularValue *
            (A.toEuclideanLin.singularValues s / Real.sqrt ((n - s : ℕ) : ℝ)) /
            (Real.sqrt 2 * ‖A‖) := by ring
      _ ≤ P.R₁₁.minSingularValue * T.minSingularValue / (Real.sqrt 2 * ‖A‖) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsv_le hσ_pos.le) (by positivity)
      _ ≤ (P.qrpStep hsm' hsn').R₁₁.minSingularValue := hfb
end PartialPivotedQR

open scoped Matrix.Norms.L2Operator in
/-- **Chan–Ipsen singular-value bound along `qrpIter`**: step `s + 1` satisfies the Chan–Ipsen
lower bound in terms of step `s` (`1 ≤ s`, `s + 1 ≤ m`, `s + 1 ≤ n`, `A ≠ 0`). -/
theorem minSingularValue_qrpIter_succ_ge {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hs : 1 ≤ s) (hsm' : s + 1 ≤ m) (hsn' : s + 1 ≤ n) (hA : A ≠ 0) :
    A.toEuclideanLin.singularValues s *
        ((qrpIter A s (Nat.le_of_succ_le hsm') (Nat.le_of_succ_le hsn')).R₁₁.minSingularValue /
          ‖A‖) *
        (1 / Real.sqrt (2 * ((n - s : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ))) ≤
      (qrpIter A (s + 1) hsm' hsn').R₁₁.minSingularValue :=
  (qrpIter A s (Nat.le_of_succ_le hsm') (Nat.le_of_succ_le hsn')).minSingularValue_qrpStep_ge
    hs hsm' hsn' hA

end BlockExtensionAndQRP

/-! ### 4. Termination Criteria and Non-Reversibility Witnesses -/

section TerminationCriteria
open scoped Matrix.Norms.L2Operator

namespace PartialPivotedQR
/-- Under Golub's stopping criterion `‖P.R₂₂‖ ≤ ε₁ * ‖A‖`, `singularValues ns ≤ ε₁ * ‖A‖`. -/
theorem singularValues_le_of_l2_opNorm_R₂₂_le {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn) {ε₁ : ℝ}
    (hstop : ‖P.R₂₂‖ ≤ ε₁ * ‖A‖) : A.toEuclideanLin.singularValues ns ≤ ε₁ * ‖A‖ :=
  P.singularValues_le_l2_opNorm_R₂₂.trans hstop

/-- Under Golub's stopping criterion `‖P.R₂₂‖ ≤ ε₁ * ‖A‖` (`0 ≤ ε₁`), `A` has numerical
`(ε₁ * ‖A‖)`-rank at most `ns`. -/
theorem numericalRank_le_of_l2_opNorm_R₂₂_le {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn) {ε₁ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hstop : ‖P.R₂₂‖ ≤ ε₁ * ‖A‖) : A.numericalRank (ε₁ * ‖A‖) ≤ ns :=
  (A.numericalRank_le_iff (mul_nonneg hε₁ (norm_nonneg A)) ns).mpr
    (P.singularValues_le_of_l2_opNorm_R₂₂_le hstop)
end PartialPivotedQR

section PracticalCriterion
variable {m n m' ns : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Rhat₂₂ : Matrix (Fin m') (Fin (n - ns)) ℝ)

/-- **Practical stopping criterion implies Golub's criterion**: if `0 ≤ ε₁` and
`√(n - ns) * (maxColNorm Rhat₂₂) ≤ ε₁ * (maxColNorm A)`, then `‖Rhat₂₂‖ ≤ ε₁ * ‖A‖`. -/
theorem l2_opNorm_le_of_practical_stopping_criterion {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hprac : Real.sqrt ((n - ns : ℕ) : ℝ) * (maxColNorm Rhat₂₂) ≤ ε₁ * (maxColNorm A)) :
    ‖Rhat₂₂‖ ≤ ε₁ * ‖A‖ :=
  ((l2_opNorm_le_sqrt_card_mul_maxColNorm Rhat₂₂).trans_eq (by rw [Fintype.card_fin])).trans
    (hprac.trans (mul_le_mul_of_nonneg_left (maxColNorm_le_l2_opNorm A) hε₁))

/-- Specialization of `l2_opNorm_le_of_practical_stopping_criterion` to `ε₁ = ε * n` (`0 ≤ ε`). -/
theorem l2_opNorm_le_of_practical_stopping_criterion_mul_nat {ε : ℝ} (hε : 0 ≤ ε)
    (hprac : Real.sqrt ((n - ns : ℕ) : ℝ) * (maxColNorm Rhat₂₂) ≤ (ε * (n : ℝ)) * (maxColNorm A)) :
    ‖Rhat₂₂‖ ≤ (ε * (n : ℝ)) * ‖A‖ :=
  l2_opNorm_le_of_practical_stopping_criterion A Rhat₂₂ (mul_nonneg hε (Nat.cast_nonneg n)) hprac

/-- Specialization of `l2_opNorm_le_of_practical_stopping_criterion` to `ε₁ = ε * √n` (`0 ≤ ε`). -/
theorem l2_opNorm_le_of_practical_stopping_criterion_mul_sqrt {ε : ℝ} (hε : 0 ≤ ε)
    (hprac : Real.sqrt ((n - ns : ℕ) : ℝ) * (maxColNorm Rhat₂₂) ≤
      (ε * Real.sqrt (n : ℝ)) * (maxColNorm A)) :
    ‖Rhat₂₂‖ ≤ (ε * Real.sqrt (n : ℝ)) * ‖A‖ :=
  l2_opNorm_le_of_practical_stopping_criterion A Rhat₂₂ (mul_nonneg hε (Real.sqrt_nonneg _)) hprac
end PracticalCriterion

/-- **Non-reversibility of Golub's stopping criterion without pivoting**: explicit $2 \times 2$
witness with `0 < ε₁`, `A.toEuclideanLin.singularValues 1 ≤ ε₁ * ‖A‖`, and an unpivoted step-`1`
QR factorization (`P.perm = 1`) satisfying `ε₁ * ‖A‖ < ‖P.R₂₂‖`. -/
theorem exists_unpivoted_R₂₂_gt_of_singularValues_le :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ε₁ : ℝ)
      (P : PartialPivotedQR A 1 (by decide) (by decide)),
      0 < ε₁ ∧ P.perm = 1 ∧
        A.toEuclideanLin.singularValues 1 ≤ ε₁ * ‖A‖ ∧ ε₁ * ‖A‖ < ‖P.R₂₂‖ := by
  let d : Fin 2 → ℝ := ![(1 : ℝ), 1 / 4]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 0], ![0, 1]]
  have hA_sub : A = (diagonal d).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, d]
  have hd_anti : Antitone (fun i : Fin 2 ↦ ‖d i‖) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢; norm_num
  have hdiag_sv : ∀ j : Fin 2, (diagonal d).toEuclideanLin.singularValues j = ‖d j‖ := fun j ↦ by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal
      (EuclideanSpace.basisFun (Fin 2) ℝ) d (Equiv.refl (Fin 2)) hd_anti j
  have hA_norm : ‖A‖ = 1 := by
    rw [A.l2_opNorm_eq_singularValues_zero, hA_sub, singularValues_toEuclideanLin_submatrix_equiv]
    simpa [d] using hdiag_sv 0
  have hA_sv1 : A.toEuclideanLin.singularValues 1 = 1 / 4 := by
    rw [hA_sub, singularValues_toEuclideanLin_submatrix_equiv]; simpa [d] using hdiag_sv 1
  let P : PartialPivotedQR A 1 (by decide) (by decide) :=
    { perm := 1, Q := 1, R₁₁ := Matrix.of ![![1 / 4]], R₁₂ := Matrix.of ![![0]],
      R₂₂ := Matrix.of ![![1]],
      isUpperTriangular_R₁₁ := fun i j hij ↦ by fin_cases i; fin_cases j; omega,
      eq_mul := by
        ext i j; simp only [colPermMatrix_one, Matrix.mul_one, Submonoid.coe_one, Matrix.one_mul]
        fin_cases i <;> fin_cases j <;> simp [A] }
  have hR₂₂_norm : ‖P.R₂₂‖ = 1 := by rw [l2_opNorm_fin_one]; norm_num [P]
  exact ⟨A, 1 / 2, P, by norm_num, rfl, by rw [hA_sv1, hA_norm]; norm_num,
    by rw [hA_norm, hR₂₂_norm]; norm_num⟩

/-- **Non-reversibility of the practical stopping criterion**: explicit $2 \times 2$ witness at
step `ns = 1` where `0 < ε₁` and `‖Rhat₂₂‖ ≤ ε₁ * ‖A‖` holds, while
`√(2 - 1) * (maxColNorm Rhat₂₂) ≤ ε₁ * (maxColNorm A)` fails strictly. -/
theorem exists_golub_stop_not_practical_stop :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Rhat₂₂ : Matrix (Fin 1) (Fin (2 - 1)) ℝ) (ε₁ : ℝ),
      0 < ε₁ ∧ ‖Rhat₂₂‖ ≤ ε₁ * ‖A‖ ∧
        ε₁ * (maxColNorm A) < Real.sqrt ((2 - 1 : ℕ) : ℝ) * (maxColNorm Rhat₂₂) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 2], ![0, 1]]
  let Rhat₂₂ : Matrix (Fin 1) (Fin (2 - 1)) ℝ := Matrix.of ![![1]]
  have hR_norm : ‖Rhat₂₂‖ = 1 := by rw [l2_opNorm_fin_one]; norm_num [Rhat₂₂]
  have hR_col : (maxColNorm Rhat₂₂) = 1 := by rw [maxColNorm_fin_one]; norm_num [Rhat₂₂]
  have hcol0 : ‖(colVec A) 0‖ = 3 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [(norm_colVec_sq A) 0, Fin.sum_univ_two]; norm_num [A])
  have hcol1 : ‖(colVec A) 1‖ ≤ 3 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [(norm_colVec_sq A) 1, Fin.sum_univ_two]; norm_num [A])
  have hA_col : (maxColNorm A) = 3 := le_antisymm
    ((maxColNorm_le_iff (by norm_num)).mpr fun j ↦ by fin_cases j; exacts [hcol0.le, hcol1])
    (hcol0 ▸ (norm_colVec_le_maxColNorm A) 0)
  have hA_norm_ge : (7 / 2 : ℝ) ≤ ‖A‖ := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    have hx_sq : ‖x‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
    have hAx_sq : ‖A.toEuclideanLin x‖ ^ 2 = 26 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [toLpLin_apply, A, x]; norm_num
    have hmul : ‖A.toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
    rw [mul_pow, hx_sq, hAx_sq] at hmul
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg A)).mp (by nlinarith)
  exact ⟨A, Rhat₂₂, 2 / 7, by norm_num, by rw [hR_norm]; linarith,
    by rw [hA_col, hR_col]; simp; norm_num⟩

end TerminationCriteria

end Papers.arxiv_2106_03138
