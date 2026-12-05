/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Anthony Man-Cho So,
   "Linear Convergence of a Proximal Alternating Minimization Method with Extrapolation for
   $\ell_1$-Norm Principal Component Analysis", arXiv:2107.07107,
   https://arxiv.org/abs/2107.07107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07107.Defs
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.StiefelNormalCone
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Limiting Critical Points of Linear Optimization over the Stiefel Manifold

This module formalizes the subdifferential distance characterization, SVD reduction, distinct
singular value partition, explicit critical-set representation, and pairwise separation for linear
optimization over the Stiefel manifold (`arXiv:2107.07107`, Section 3.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07107

section SpectralHelper

open scoped Matrix.Norms.L2Operator

/-- Weyl perturbation bound for ascending Hermitian eigenvalues via `Matrix.spectralNorm`. -/
theorem abs_eigenvaluesInc_sub_le_spectralNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card n)) :
    |hA.eigenvaluesInc i - hB.eigenvaluesInc i| ≤ Matrix.spectralNorm (A - B) := by
  simpa only [← Matrix.spectralNorm_eq_l2OpNorm] using
    hA.abs_eigenvaluesInc_sub_le_l2_opNorm hB i

end SpectralHelper

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Subdifferential Distance and Stationarity -/

private lemma loocObj_eq_fn {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    loocObj A = fun Z : Matrix m n ℝ ↦
      (⟪A, Z⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet m n) Z :=
  funext fun Z ↦ loocObj_def A Z

/-- Exact limiting subdifferential distance formula for `loocObj A` on `stiefelMatrixSet m n`. -/
theorem loocObj_infDist_eq_norm_mul_canonicalGrad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) {Q : Matrix m n ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet m n) :
    Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) =
      ‖((1 : Matrix m m ℝ) - (1 / 2 : ℝ) • (Q * Qᵀ)) * Matrix.stiefelCanonicalGrad Q A‖ := by
  simpa only [loocObj_eq_fn A] using
    Matrix.infDist_zero_limitingSubdiff_linear_add_stiefel_eq_norm_mul_canonicalGrad (A := A) hQ

/-- Lower equivalence bound between `Matrix.stiefelCanonicalGrad` and subdifferential distance. -/
theorem loocObj_half_canonicalGrad_le_infDist {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {Q : Matrix m n ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet m n) :
    (1 / 2 : ℝ) * ‖Matrix.stiefelCanonicalGrad Q A‖ ≤
      Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) := by
  simpa only [loocObj_eq_fn A] using
    Matrix.one_half_norm_stiefelCanonicalGrad_le_infDist_linear_add_stiefel (A := A) hQ

/-- Upper equivalence bound between subdifferential distance and `Matrix.stiefelCanonicalGrad`. -/
theorem loocObj_infDist_le_canonicalGrad {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {Q : Matrix m n ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet m n) :
    Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (loocObj A) Q) ≤
      ‖Matrix.stiefelCanonicalGrad Q A‖ := by
  simpa only [loocObj_eq_fn A] using
    Matrix.infDist_linear_add_stiefel_le_norm_stiefelCanonicalGrad (A := A) hQ

/-- Limiting criticality characterization for `loocObj A`. -/
theorem zero_mem_limitingSubdiff_loocObj_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A Q : Matrix m n ℝ) :
    0 ∈ VariationalAnalysis.limitingSubdiff (loocObj A) Q ↔
      Q ∈ Matrix.stiefelMatrixSet m n ∧ Matrix.stiefelCanonicalGrad Q A = 0 := by
  simpa only [loocObj_eq_fn A] using
    Matrix.zero_mem_limitingSubdiff_linear_add_stiefel_iff (A := A) (Q := Q)

/-- Normal equations satisfied by any limiting critical point `Q ∈ stiefelMatrixSet m n`. -/
theorem stiefelCanonicalGrad_eq_zero_eqs {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A Q : Matrix m n ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet m n)
    (hgrad : Matrix.stiefelCanonicalGrad Q A = 0) :
    Qᵀ * A = Aᵀ * Q ∧ A - Q * Qᵀ * A = 0 := by
  have hQtQ : Qᵀ * Q = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
  have hAeq : A = Q * Aᵀ * Q :=
    sub_eq_zero.mp (by simpa [Matrix.stiefelCanonicalGrad_def] using hgrad)
  have hsym : Qᵀ * A = Aᵀ * Q := by
    calc Qᵀ * A = Qᵀ * (Q * Aᵀ * Q) := by conv_lhs => rw [hAeq]
      _ = (Qᵀ * Q) * (Aᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * Q := by rw [hQtQ, Matrix.one_mul]
  exact ⟨hsym, by rw [Matrix.mul_assoc Q Qᵀ A, hsym, ← Matrix.mul_assoc Q Aᵀ Q, ← hAeq, sub_self]⟩

/-! ### 2. Block Matrix Decomposition and Orthogonal-Pair SVD Reduction -/

private def finSplitEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))

private lemma finSplitEquiv_inl {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    finSplitEquiv hr (Sum.inl i) = Fin.castLE hr i := Fin.ext rfl

private lemma finSplitEquiv_inr {n r : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    finSplitEquiv hr (Sum.inr j) = ⟨r + j.1, by omega⟩ := Fin.ext rfl

private lemma finSplitEquiv_symm_castLE {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    (finSplitEquiv hr).symm (Fin.castLE hr i) = Sum.inl i :=
  (finSplitEquiv hr).symm_apply_eq.mpr (finSplitEquiv_inl hr i).symm

private lemma finSplitEquiv_symm_add {n r : ℕ} (hr : r ≤ n) (j : Fin (n - r))
    (h : r + j.1 < n) : (finSplitEquiv hr).symm ⟨r + j.1, h⟩ = Sum.inr j :=
  (finSplitEquiv hr).symm_apply_eq.mpr (finSplitEquiv_inr hr j).symm

/-- Assemble a `d × K` matrix from four blocks around rank `r`. -/
def blkMatrix {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    Matrix (Fin d) (Fin K) ℝ :=
  Matrix.reindex (finSplitEquiv hr_d) (finSplitEquiv hr_K) (Matrix.fromBlocks Q₁ Q₂ Q₃ Q₄)

/-- Top-left `r × r` block of a `d × K` matrix. -/
def topLeftBlock {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (Matrix.reindex (finSplitEquiv hr_d).symm (finSplitEquiv hr_K).symm Q).toBlocks₁₁

/-- Top-right `r × (K - r)` block of a `d × K` matrix. -/
def topRightBlock {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix (Fin r) (Fin (K - r)) ℝ :=
  (Matrix.reindex (finSplitEquiv hr_d).symm (finSplitEquiv hr_K).symm Q).toBlocks₁₂

/-- Bottom-left `(d - r) × r` block of a `d × K` matrix. -/
def botLeftBlock {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix (Fin (d - r)) (Fin r) ℝ :=
  (Matrix.reindex (finSplitEquiv hr_d).symm (finSplitEquiv hr_K).symm Q).toBlocks₂₁

/-- Bottom-right `(d - r) × (K - r)` block of a `d × K` matrix. -/
def botRightBlock {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix (Fin (d - r)) (Fin (K - r)) ℝ :=
  (Matrix.reindex (finSplitEquiv hr_d).symm (finSplitEquiv hr_K).symm Q).toBlocks₂₂

@[simp] theorem topLeftBlock_apply {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) (i j : Fin r) :
    topLeftBlock hr_d hr_K Q i j = Q (Fin.castLE hr_d i) (Fin.castLE hr_K j) := by
  simp [topLeftBlock, Matrix.toBlocks₁₁, Matrix.reindex_apply, finSplitEquiv_inl]

@[simp] theorem topRightBlock_apply {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) (i : Fin r) (j : Fin (K - r)) :
    topRightBlock hr_d hr_K Q i j = Q (Fin.castLE hr_d i) ⟨r + j.1, by omega⟩ := by
  simp [topRightBlock, Matrix.toBlocks₁₂, Matrix.reindex_apply, finSplitEquiv_inl,
    finSplitEquiv_inr]

@[simp] theorem botLeftBlock_apply {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) (i : Fin (d - r)) (j : Fin r) :
    botLeftBlock hr_d hr_K Q i j = Q ⟨r + i.1, by omega⟩ (Fin.castLE hr_K j) := by
  simp [botLeftBlock, Matrix.toBlocks₂₁, Matrix.reindex_apply, finSplitEquiv_inl,
    finSplitEquiv_inr]

@[simp] theorem botRightBlock_apply {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) (i : Fin (d - r)) (j : Fin (K - r)) :
    botRightBlock hr_d hr_K Q i j = Q ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩ := by
  simp [botRightBlock, Matrix.toBlocks₂₂, Matrix.reindex_apply, finSplitEquiv_inr]

@[simp] theorem topLeftBlock_blkMatrix {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    topLeftBlock hr_d hr_K (blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄) = Q₁ := by
  ext i j; simp [blkMatrix, Matrix.reindex_apply, finSplitEquiv_symm_castLE]

@[simp] theorem topRightBlock_blkMatrix {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    topRightBlock hr_d hr_K (blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄) = Q₂ := by
  ext i j; simp [blkMatrix, Matrix.reindex_apply, finSplitEquiv_symm_castLE,
    finSplitEquiv_symm_add hr_K j]

@[simp] theorem botLeftBlock_blkMatrix {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    botLeftBlock hr_d hr_K (blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄) = Q₃ := by
  ext i j; simp [blkMatrix, Matrix.reindex_apply, finSplitEquiv_symm_castLE,
    finSplitEquiv_symm_add hr_d i]

@[simp] theorem botRightBlock_blkMatrix {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    botRightBlock hr_d hr_K (blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄) = Q₄ := by
  ext i j; simp [blkMatrix, Matrix.reindex_apply, finSplitEquiv_symm_add hr_d i,
    finSplitEquiv_symm_add hr_K j]

theorem blkMatrix_blocks {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    blkMatrix hr_d hr_K (topLeftBlock hr_d hr_K Q) (topRightBlock hr_d hr_K Q)
      (botLeftBlock hr_d hr_K Q) (botRightBlock hr_d hr_K Q) = Q := by
  ext i j; simp only [blkMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h1 : (finSplitEquiv hr_d).symm i with a | a <;>
    rcases h2 : (finSplitEquiv hr_K).symm j with b | b <;>
    · conv_rhs => rw [← (finSplitEquiv hr_d).apply_symm_apply i,
        ← (finSplitEquiv hr_K).apply_symm_apply j]
      rw [h1, h2]; simp only [finSplitEquiv_inl, finSplitEquiv_inr]; simp

theorem blkMatrix_inj {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    {Q₁ Q₁' : Matrix (Fin r) (Fin r) ℝ} {Q₂ Q₂' : Matrix (Fin r) (Fin (K - r)) ℝ}
    {Q₃ Q₃' : Matrix (Fin (d - r)) (Fin r) ℝ} {Q₄ Q₄' : Matrix (Fin (d - r)) (Fin (K - r)) ℝ} :
    blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄ = blkMatrix hr_d hr_K Q₁' Q₂' Q₃' Q₄' ↔
      Q₁ = Q₁' ∧ Q₂ = Q₂' ∧ Q₃ = Q₃' ∧ Q₄ = Q₄' :=
  ⟨fun h ↦ ⟨by simpa using congrArg (topLeftBlock hr_d hr_K) h,
    by simpa using congrArg (topRightBlock hr_d hr_K) h,
    by simpa using congrArg (botLeftBlock hr_d hr_K) h,
    by simpa using congrArg (botRightBlock hr_d hr_K) h⟩,
   by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

@[simp] theorem blkMatrix_zero {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) :
    blkMatrix hr_d hr_K 0 0 0 0 = 0 := by simp [blkMatrix, Matrix.fromBlocks_zero]

@[simp] theorem blkMatrix_one {d r : ℕ} (hr_d : r ≤ d) :
    blkMatrix hr_d hr_d 1 0 0 1 = 1 := by
  simp only [blkMatrix, Matrix.fromBlocks_one, Matrix.reindex_apply]
  exact Matrix.submatrix_one_equiv (finSplitEquiv hr_d).symm

@[simp] theorem blkMatrix_add {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ Q₁' : Matrix (Fin r) (Fin r) ℝ) (Q₂ Q₂' : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ Q₃' : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ Q₄' : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄ + blkMatrix hr_d hr_K Q₁' Q₂' Q₃' Q₄' =
      blkMatrix hr_d hr_K (Q₁ + Q₁') (Q₂ + Q₂') (Q₃ + Q₃') (Q₄ + Q₄') := by
  simp only [blkMatrix, Matrix.reindex_apply]
  rw [← Matrix.fromBlocks_add, Matrix.submatrix_add]; rfl

@[simp] theorem blkMatrix_neg {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    -blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄ = blkMatrix hr_d hr_K (-Q₁) (-Q₂) (-Q₃) (-Q₄) := by
  simp only [blkMatrix, Matrix.reindex_apply]
  rw [← Matrix.fromBlocks_neg, Matrix.submatrix_neg]; rfl

@[simp] theorem blkMatrix_sub {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ Q₁' : Matrix (Fin r) (Fin r) ℝ) (Q₂ Q₂' : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ Q₃' : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ Q₄' : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄ - blkMatrix hr_d hr_K Q₁' Q₂' Q₃' Q₄' =
      blkMatrix hr_d hr_K (Q₁ - Q₁') (Q₂ - Q₂') (Q₃ - Q₃') (Q₄ - Q₄') := by
  simp only [sub_eq_add_neg, blkMatrix_neg, blkMatrix_add]

@[simp] theorem blkMatrix_smul {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (c : ℝ)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    c • blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄ =
      blkMatrix hr_d hr_K (c • Q₁) (c • Q₂) (c • Q₃) (c • Q₄) := by
  simp only [blkMatrix, Matrix.reindex_apply]
  rw [← Matrix.fromBlocks_smul, Matrix.submatrix_smul]; rfl

@[simp] theorem blkMatrix_transpose {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    (blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄)ᵀ = blkMatrix hr_K hr_d Q₁ᵀ Q₃ᵀ Q₂ᵀ Q₄ᵀ := by
  simp [blkMatrix, Matrix.fromBlocks_transpose]

@[simp] theorem blkMatrix_mul {d K m r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (hr_m : r ≤ m)
    (A₁ : Matrix (Fin r) (Fin r) ℝ) (A₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (A₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (A₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ)
    (B₁ : Matrix (Fin r) (Fin r) ℝ) (B₂ : Matrix (Fin r) (Fin (m - r)) ℝ)
    (B₃ : Matrix (Fin (K - r)) (Fin r) ℝ) (B₄ : Matrix (Fin (K - r)) (Fin (m - r)) ℝ) :
    blkMatrix hr_d hr_K A₁ A₂ A₃ A₄ * blkMatrix hr_K hr_m B₁ B₂ B₃ B₄ =
      blkMatrix hr_d hr_m (A₁ * B₁ + A₂ * B₃) (A₁ * B₂ + A₂ * B₄)
        (A₃ * B₁ + A₄ * B₃) (A₃ * B₂ + A₄ * B₄) := by
  simp [blkMatrix, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

@[simp] theorem topLeftBlock_sub {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (A B : Matrix (Fin d) (Fin K) ℝ) :
    topLeftBlock hr_d hr_K (A - B) = topLeftBlock hr_d hr_K A - topLeftBlock hr_d hr_K B := by rfl

@[simp] theorem topRightBlock_sub {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (A B : Matrix (Fin d) (Fin K) ℝ) :
    topRightBlock hr_d hr_K (A - B) =
      topRightBlock hr_d hr_K A - topRightBlock hr_d hr_K B := by rfl

@[simp] theorem botLeftBlock_sub {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (A B : Matrix (Fin d) (Fin K) ℝ) :
    botLeftBlock hr_d hr_K (A - B) = botLeftBlock hr_d hr_K A - botLeftBlock hr_d hr_K B := by rfl

@[simp] theorem botRightBlock_sub {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (A B : Matrix (Fin d) (Fin K) ℝ) :
    botRightBlock hr_d hr_K (A - B) =
      botRightBlock hr_d hr_K A - botRightBlock hr_d hr_K B := by rfl

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

private lemma frobenius_norm_sq_reindex {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] (e₁ : m ≃ m') (e₂ : n ≃ n') (M : Matrix m n ℝ) :
    ‖Matrix.reindex e₁ e₂ M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  refine Fintype.sum_equiv e₁.symm _ _ fun i ↦ Fintype.sum_equiv e₂.symm _ _ fun j ↦ ?_
  simp [Matrix.reindex_apply]

theorem blkMatrix_norm_sq {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (Q₂ : Matrix (Fin r) (Fin (K - r)) ℝ)
    (Q₃ : Matrix (Fin (d - r)) (Fin r) ℝ) (Q₄ : Matrix (Fin (d - r)) (Fin (K - r)) ℝ) :
    ‖blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄‖ ^ 2 = ‖Q₁‖ ^ 2 + ‖Q₂‖ ^ 2 + ‖Q₃‖ ^ 2 + ‖Q₄‖ ^ 2 := by
  rw [blkMatrix, frobenius_norm_sq_reindex, frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib,
    ← frobenius_norm_sq_eq_sum_sq]
  ring

theorem norm_sq_eq_blk_sum {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    ‖Q‖ ^ 2 = ‖topLeftBlock hr_d hr_K Q‖ ^ 2 + ‖topRightBlock hr_d hr_K Q‖ ^ 2 +
      ‖botLeftBlock hr_d hr_K Q‖ ^ 2 + ‖botRightBlock hr_d hr_K Q‖ ^ 2 := by
  conv_lhs => rw [← blkMatrix_blocks hr_d hr_K Q]
  exact blkMatrix_norm_sq hr_d hr_K _ _ _ _

theorem norm_topLeftBlock_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) : ‖topLeftBlock hr_d hr_K Q‖ ≤ ‖Q‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_blk_sum hr_d hr_K Q]
    linarith [sq_nonneg ‖topRightBlock hr_d hr_K Q‖, sq_nonneg ‖botLeftBlock hr_d hr_K Q‖,
      sq_nonneg ‖botRightBlock hr_d hr_K Q‖]

theorem norm_topRightBlock_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) : ‖topRightBlock hr_d hr_K Q‖ ≤ ‖Q‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_blk_sum hr_d hr_K Q]
    linarith [sq_nonneg ‖topLeftBlock hr_d hr_K Q‖, sq_nonneg ‖botLeftBlock hr_d hr_K Q‖,
      sq_nonneg ‖botRightBlock hr_d hr_K Q‖]

theorem norm_botLeftBlock_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) : ‖botLeftBlock hr_d hr_K Q‖ ≤ ‖Q‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_blk_sum hr_d hr_K Q]
    linarith [sq_nonneg ‖topLeftBlock hr_d hr_K Q‖, sq_nonneg ‖topRightBlock hr_d hr_K Q‖,
      sq_nonneg ‖botRightBlock hr_d hr_K Q‖]

theorem norm_botRightBlock_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) : ‖botRightBlock hr_d hr_K Q‖ ≤ ‖Q‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_blk_sum hr_d hr_K Q]
    linarith [sq_nonneg ‖topLeftBlock hr_d hr_K Q‖, sq_nonneg ‖topRightBlock hr_d hr_K Q‖,
      sq_nonneg ‖botLeftBlock hr_d hr_K Q‖]

/-- Block-diagonal singular value matrix `[[diag a, 0], [0, 0]]` of size `d × K`. -/
def blockDiagA {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (a : Fin r → ℝ) :
    Matrix (Fin d) (Fin K) ℝ :=
  blkMatrix hr_d hr_K (Matrix.diagonal a) 0 0 0

theorem blockDiagA_def {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (a : Fin r → ℝ) :
    blockDiagA hr_d hr_K a = blkMatrix hr_d hr_K (Matrix.diagonal a) 0 0 0 := by rfl

@[simp] theorem blockDiagA_apply {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (a : Fin r → ℝ)
    (i : Fin d) (j : Fin K) :
    blockDiagA hr_d hr_K a i j = if h : i.1 = j.1 ∧ i.1 < r then a ⟨i.1, h.2⟩ else 0 := by
  rw [blockDiagA_def]; simp only [blkMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hinl : ∀ {n} (hr : r ≤ n) {x : Fin n} {y : Fin r},
      (finSplitEquiv hr).symm x = Sum.inl y → x.1 = y.1 := fun {_} hr {x y} h ↦
    congrArg Fin.val (((finSplitEquiv hr).symm_apply_eq.mp h).trans (finSplitEquiv_inl hr _))
  have hinr : ∀ {n} (hr : r ≤ n) {x : Fin n} {y : Fin (n - r)},
      (finSplitEquiv hr).symm x = Sum.inr y → x.1 = r + y.1 := fun {_} hr {x y} h ↦
    congrArg Fin.val (((finSplitEquiv hr).symm_apply_eq.mp h).trans (finSplitEquiv_inr hr _))
  rcases h1 : (finSplitEquiv hr_d).symm i with a₁ | a₁ <;>
    rcases h2 : (finSplitEquiv hr_K).symm j with b₁ | b₁
  · have := hinl hr_d h1; have := hinl hr_K h2
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply]
    split_ifs with hab h
    · exact congrArg a (Fin.ext (by dsimp; omega))
    · exfalso; exact h ⟨by have := congrArg Fin.val hab; omega, by omega⟩
    · exfalso; exact hab (Fin.ext (by omega))
    · rfl
  · have := hinl hr_d h1; have := hinr hr_K h2
    simp [show ¬ (i.1 = j.1 ∧ i.1 < r) by omega]
  · have := hinr hr_d h1
    simp [show ¬ (i.1 = j.1 ∧ i.1 < r) by omega]
  · have := hinr hr_d h1
    simp [show ¬ (i.1 = j.1 ∧ i.1 < r) by omega]

@[simp] theorem blockDiagA_transpose {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K) (a : Fin r → ℝ) :
    (blockDiagA hr_d hr_K a)ᵀ = blockDiagA hr_K hr_d a := by simp [blockDiagA_def]

@[simp] theorem topLeftBlock_blockDiagA {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (a : Fin r → ℝ) : topLeftBlock hr_d hr_K (blockDiagA hr_d hr_K a) = Matrix.diagonal a := by
  simp [blockDiagA_def]

@[simp] theorem topRightBlock_blockDiagA {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (a : Fin r → ℝ) : topRightBlock hr_d hr_K (blockDiagA hr_d hr_K a) = 0 := by
  simp [blockDiagA_def]

@[simp] theorem botLeftBlock_blockDiagA {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (a : Fin r → ℝ) : botLeftBlock hr_d hr_K (blockDiagA hr_d hr_K a) = 0 := by
  simp [blockDiagA_def]

@[simp] theorem botRightBlock_blockDiagA {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (a : Fin r → ℝ) : botRightBlock hr_d hr_K (blockDiagA hr_d hr_K a) = 0 := by
  simp [blockDiagA_def]

/-- Full orthogonal SVD factorization of `A` into `U_A * blockDiagA hr_d hr_K a * V_Aᵀ` with
strictly positive antitone `a : Fin A.rank → ℝ`. -/
theorem exists_fullSVD_blockDiagA {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ) :
    ∃ (hr_d : A.rank ≤ d) (hr_K : A.rank ≤ K)
      (U_A : Matrix (Fin d) (Fin d) ℝ) (V_A : Matrix (Fin K) (Fin K) ℝ)
      (a : Fin A.rank → ℝ),
      U_A ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ V_A ∈ Matrix.orthogonalGroup (Fin K) ℝ ∧
      Antitone a ∧ (∀ i, 0 < a i) ∧ A = U_A * blockDiagA hr_d hr_K a * V_Aᵀ := by
  have hr_d : A.rank ≤ d := by simpa [Fintype.card_fin] using A.rank_le_card_height
  have hr_K : A.rank ≤ K := by simpa [Fintype.card_fin] using A.rank_le_card_width
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
  have hthin := hD.toOrderedThinSVD
  let a : Fin A.rank → ℝ := fun i ↦ D.s (Fin.castLE (le_min hr_d hr_K) i)
  have hpos : ∀ i : Fin A.rank, 0 < a i := fun i ↦ by
    have hp :=
      (hthin.singularValues_pos_iff_lt_rank (Fin.castLE (le_min hr_d hr_K) i)).mpr i.isLt
    simpa [D.toThin_s] using hp
  have hsig : D.sigmaMatrix = blockDiagA hr_d hr_K a := by
    ext i j
    rw [Matrix.FullSVD.sigmaMatrix_apply, blockDiagA_apply]
    split_ifs with h1 h2 h2
    · rfl
    · have hnot : ¬ (⟨i.1, Nat.lt_min.2 ⟨i.2, h1 ▸ j.2⟩⟩ : Fin (min d K)).1 < A.rank :=
        fun hlt ↦ h2 ⟨h1, hlt⟩
      have hnonpos : ¬ 0 < D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h1 ▸ j.2⟩⟩ := by
        rw [← D.toThin_s, hthin.singularValues_pos_iff_lt_rank]; exact hnot
      exact le_antisymm (not_lt.mp hnonpos) (hD.2.2.1 _)
    · exact absurd h2.1 h1
    · rfl
  exact ⟨hr_d, hr_K, D.U, D.V, a, hD.1, hD.2.1, fun i j hij ↦ hD.2.2.2.1 hij, hpos,
    by rw [← hsig]; exact hD.2.2.2.2⟩

/-- Orthogonal-pair conjugation preserves Stiefel manifold membership. -/
theorem orthogonal_conj_mem_stiefelMatrixSet_iff {d K : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin K) ℝ) (Q : Matrix (Fin d) (Fin K) ℝ) :
    Uᵀ * Q * V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ↔
      Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hV
  have hVV' : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hV
  simp only [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  have hprod : (Uᵀ * Q * V)ᵀ * (Uᵀ * Q * V) = Vᵀ * (Qᵀ * Q) * V := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
  rw [hprod]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_one, hVV']⟩
  calc Qᵀ * Q = (V * Vᵀ) * (Qᵀ * Q) * (V * Vᵀ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
    _ = V * (Vᵀ * (Qᵀ * Q) * V) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, hVV]

/-- Orthogonal-pair conjugation `Uᵀ * M * V` preserves the Frobenius norm. -/
theorem frobenius_norm_orthogonal_conj {d K : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin K) ℝ) (M : Matrix (Fin d) (Fin K) ℝ) :
    ‖Uᵀ * M * V‖ = ‖M‖ := by
  have hUorth : Uᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hVorth : Vᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hV
  rw [Matrix.mul_assoc, hUorth.frobenius_norm_mul_left_eq]
  simpa only [Matrix.transpose_transpose] using hVorth.frobenius_norm_mul_transpose_right M

/-- Orthogonal-pair conjugation preserves Frobenius distances. -/
theorem frobenius_norm_sub_orthogonal_conj {d K : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin K) ℝ) (Q₁ Q₂ : Matrix (Fin d) (Fin K) ℝ) :
    ‖Uᵀ * Q₁ * V - Uᵀ * Q₂ * V‖ = ‖Q₁ - Q₂‖ := by
  rw [show Uᵀ * Q₁ * V - Uᵀ * Q₂ * V = Uᵀ * (Q₁ - Q₂) * V by rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact frobenius_norm_orthogonal_conj hU hV _

/-- Orthogonal-pair conjugation preserves the Frobenius inner product. -/
theorem frobenius_inner_orthogonal_conj {d K : ℕ}
    (U : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin K) (Fin K) ℝ)
    (S Q : Matrix (Fin d) (Fin K) ℝ) :
    ⟪U * S * Vᵀ, Q⟫_ℝ = ⟪S, Uᵀ * Q * V⟫_ℝ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  exact (Matrix.trace_mul_comm V _).trans (by simp only [Matrix.mul_assoc])

/-- `loocObj` invariance under orthogonal-pair conjugation. -/
theorem loocObj_orthogonal_conj {d K : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin K) ℝ) (S Q : Matrix (Fin d) (Fin K) ℝ) :
    loocObj (U * S * Vᵀ) Q = loocObj S (Uᵀ * Q * V) := by
  rw [loocObj_def, loocObj_def, frobenius_inner_orthogonal_conj]
  by_cases hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
  · have hQ' := (orthogonal_conj_mem_stiefelMatrixSet_iff hU hV Q).mpr hQ
    rw [VariationalAnalysis.charIndicator_of_mem hQ, VariationalAnalysis.charIndicator_of_mem hQ']
  · have hQ' : Uᵀ * Q * V ∉ Matrix.stiefelMatrixSet (Fin d) (Fin K) :=
      mt (orthogonal_conj_mem_stiefelMatrixSet_iff hU hV Q).mp hQ
    rw [VariationalAnalysis.charIndicator_of_notMem hQ,
      VariationalAnalysis.charIndicator_of_notMem hQ']

/-- Equivariance of `Matrix.stiefelCanonicalGrad` under orthogonal-pair conjugation. -/
theorem stiefelCanonicalGrad_orthogonal_conj {d K : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin K) ℝ) (S Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix.stiefelCanonicalGrad (Uᵀ * Q * V) S =
      Uᵀ * Matrix.stiefelCanonicalGrad Q (U * S * Vᵀ) * V := by
  have hU'U : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hV
  rw [Matrix.stiefelCanonicalGrad_def, Matrix.stiefelCanonicalGrad_def, Matrix.mul_sub,
    Matrix.sub_mul]
  have hS : Uᵀ * (U * S * Vᵀ) * V = S := by
    calc Uᵀ * (U * S * Vᵀ) * V = (Uᵀ * U) * S * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hU'U, hV'V, Matrix.one_mul, Matrix.mul_one]
  have hterm : (Uᵀ * Q * V) * Sᵀ * (Uᵀ * Q * V) = Uᵀ * (Q * (U * S * Vᵀ)ᵀ * Q) * V := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hS, hterm]

/-- Norm invariance of `Matrix.stiefelCanonicalGrad` under orthogonal-pair conjugation. -/
theorem norm_stiefelCanonicalGrad_orthogonal_conj {d K : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin K) ℝ) (S Q : Matrix (Fin d) (Fin K) ℝ) :
    ‖Matrix.stiefelCanonicalGrad (Uᵀ * Q * V) S‖ =
      ‖Matrix.stiefelCanonicalGrad Q (U * S * Vᵀ)‖ := by
  rw [stiefelCanonicalGrad_orthogonal_conj hU hV, frobenius_norm_orthogonal_conj hU hV]

/-- Vanishing equivalence of `Matrix.stiefelCanonicalGrad` under orthogonal-pair conjugation. -/
theorem stiefelCanonicalGrad_orthogonal_conj_eq_zero_iff {d K : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin K) ℝ) (S Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix.stiefelCanonicalGrad (Uᵀ * Q * V) S = 0 ↔
      Matrix.stiefelCanonicalGrad Q (U * S * Vᵀ) = 0 := by
  rw [← norm_eq_zero, norm_stiefelCanonicalGrad_orthogonal_conj hU hV, norm_eq_zero]

/-! ### 3. Distinct Singular Value Partition and Sub-Block Algebra -/

/-- Partition of `{0, ..., r - 1}` into `p ≥ 1` contiguous blocks of equal positive singular
values ordered strictly decreasingly. -/
structure SingValPartition (r : ℕ) where
  /-- Number of distinct positive singular values. -/
  p : ℕ
  /-- Positivity of `p`. -/
  hp : 0 < p
  /-- Strict jump endpoints `0 = s 0 < s 1 < ... < s p = r`. -/
  s : Fin (p + 1) → ℕ
  /-- Initial endpoint `s 0 = 0`. -/
  s_zero : s 0 = 0
  /-- Strict monotonicity of block endpoints. -/
  s_strictMono : StrictMono s
  /-- Terminal endpoint `s p = r`. -/
  s_last : s ⟨p, Nat.lt_succ_self p⟩ = r
  /-- Distinct positive singular value on each block. -/
  val : Fin p → ℝ
  /-- Strict positivity of block values. -/
  val_pos : ∀ i, 0 < val i
  /-- Strict decreasing order of block values. -/
  val_strictAnti : StrictAnti val

namespace SingValPartition

/-- Multiplicity `h i = s (i + 1) - s i` of the `i`-th distinct positive singular value. -/
def h {r : ℕ} (P : SingValPartition r) (i : Fin P.p) : ℕ := P.s i.succ - P.s i.castSucc

theorem h_def {r : ℕ} (P : SingValPartition r) (i : Fin P.p) :
    P.h i = P.s i.succ - P.s i.castSucc := by rfl

theorem h_pos {r : ℕ} (P : SingValPartition r) (i : Fin P.p) : 0 < P.h i := by
  have hlt := P.s_strictMono (Fin.castSucc_lt_succ (i := i)); rw [h_def]; omega

theorem rank_pos {r : ℕ} (P : SingValPartition r) : 0 < r := by
  have hlt : P.s 0 < P.s ⟨P.p, Nat.lt_succ_self P.p⟩ := P.s_strictMono P.hp
  rwa [P.s_zero, P.s_last] at hlt

theorem s_castSucc_add_h {r : ℕ} (P : SingValPartition r) (i : Fin P.p) :
    P.s i.castSucc + P.h i = P.s i.succ := by
  have hlt := P.s_strictMono (Fin.castSucc_lt_succ (i := i)); rw [h_def]; omega

theorem s_succ_le_rank {r : ℕ} (P : SingValPartition r) (i : Fin P.p) : P.s i.succ ≤ r :=
  (P.s_strictMono.monotone (show i.succ ≤ ⟨P.p, Nat.lt_succ_self P.p⟩ from
    Fin.le_def.mpr i.isLt)).trans_eq P.s_last

private lemma exists_block_of_fin {r : ℕ} (P : SingValPartition r) (k : Fin r) :
    ∃ i : Fin P.p, P.s i.castSucc ≤ k.1 ∧ k.1 < P.s i.succ := by
  let S : Finset (Fin P.p) := Finset.univ.filter fun i : Fin P.p ↦ k.1 < P.s i.succ
  have hS : S.Nonempty := ⟨⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ : Fin P.p).succ =
      ⟨P.p, Nat.lt_succ_self P.p⟩ from Fin.ext (by have := P.hp; simp; omega), P.s_last]
    exact k.2⟩
  let i := S.min' hS
  refine ⟨i, ?_, (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
  by_cases hi0 : i.1 = 0
  · rw [show i.castSucc = 0 from Fin.ext hi0, P.s_zero]; exact Nat.zero_le _
  · let prev : Fin P.p := ⟨i.1 - 1, by omega⟩
    have hnot : prev ∉ S := fun hm ↦
      (S.min'_le prev hm).not_gt (Fin.lt_def.mpr (by simp [prev]; omega))
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    rwa [show prev.succ = i.castSucc from Fin.ext (by simp [prev]; omega)] at hnot

private def blockOf {r : ℕ} (P : SingValPartition r) (k : Fin r) : Fin P.p :=
  (P.exists_block_of_fin k).choose

private lemma s_castSucc_le_blockOf {r : ℕ} (P : SingValPartition r) (k : Fin r) :
    P.s (P.blockOf k).castSucc ≤ k.1 := (P.exists_block_of_fin k).choose_spec.1

private lemma lt_s_succ_blockOf {r : ℕ} (P : SingValPartition r) (k : Fin r) :
    k.1 < P.s (P.blockOf k).succ := (P.exists_block_of_fin k).choose_spec.2

private lemma block_unique {r : ℕ} (P : SingValPartition r) {i j : Fin P.p} {k : ℕ}
    (hi : P.s i.castSucc ≤ k ∧ k < P.s i.succ) (hj : P.s j.castSucc ≤ k ∧ k < P.s j.succ) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := P.s_strictMono.monotone (show i.succ ≤ j.castSucc from Fin.le_def.mpr
      (Nat.succ_le_of_lt (Fin.lt_def.mp hij))); omega
  · have := P.s_strictMono.monotone (show j.succ ≤ i.castSucc from Fin.le_def.mpr
      (Nat.succ_le_of_lt (Fin.lt_def.mp hji))); omega

private lemma fin_heq_of_val_eq {n m : ℕ} (h : n = m) {a : Fin n} {b : Fin m}
    (hv : a.1 = b.1) : HEq a b := by subst h; exact heq_of_eq (Fin.ext hv)

/-- Bijection between block-offset pairs `(i, l)` and flat indices `Fin r`. -/
def indexEquiv {r : ℕ} (P : SingValPartition r) : ((i : Fin P.p) × Fin (P.h i)) ≃ Fin r where
  toFun x := ⟨P.s x.1.castSucc + x.2.1,
    lt_of_lt_of_le (by have := P.s_castSucc_add_h x.1; have := x.2.2; omega)
      (P.s_succ_le_rank x.1)⟩
  invFun k := ⟨P.blockOf k, ⟨k.1 - P.s (P.blockOf k).castSucc, by
    have := P.s_castSucc_le_blockOf k; have := P.lt_s_succ_blockOf k; rw [P.h_def]; omega⟩⟩
  left_inv x := by
    let k : Fin r := ⟨P.s x.1.castSucc + x.2.1,
      lt_of_lt_of_le (by have := P.s_castSucc_add_h x.1; have := x.2.2; omega)
        (P.s_succ_le_rank x.1)⟩
    have hx : P.s x.1.castSucc ≤ k.1 ∧ k.1 < P.s x.1.succ := by
      have := P.s_castSucc_add_h x.1; have := x.2.2
      exact ⟨Nat.le_add_right _ _, by dsimp only [k]; omega⟩
    have hb : P.blockOf k = x.1 :=
      P.block_unique ⟨P.s_castSucc_le_blockOf k, P.lt_s_succ_blockOf k⟩ hx
    refine Sigma.ext hb (fin_heq_of_val_eq (congrArg P.h hb) ?_)
    change k.1 - P.s (P.blockOf k).castSucc = x.2.1; rw [hb]; simp [k]
  right_inv k := Fin.ext (by have := P.s_castSucc_le_blockOf k; simp; omega)

theorem indexEquiv_apply_val {r : ℕ} (P : SingValPartition r) (i : Fin P.p) (l : Fin (P.h i)) :
    (P.indexEquiv ⟨i, l⟩).1 = P.s i.castSucc + l.1 := by rfl

/-- Predicate stating that singular-value vector `a : Fin r → ℝ` matches partition `P`. -/
def Matches {r : ℕ} (P : SingValPartition r) (a : Fin r → ℝ) : Prop :=
  ∀ (i : Fin P.p) (l : Fin (P.h i)), a (P.indexEquiv ⟨i, l⟩) = P.val i

theorem matches_def {r : ℕ} (P : SingValPartition r) (a : Fin r → ℝ) :
    P.Matches a ↔ ∀ (i : Fin P.p) (l : Fin (P.h i)), a (P.indexEquiv ⟨i, l⟩) = P.val i := by
  rfl

theorem matches_apply {r : ℕ} {P : SingValPartition r} {a : Fin r → ℝ}
    (hP : P.Matches a) (i : Fin P.p) (l : Fin (P.h i)) :
    a (P.indexEquiv ⟨i, l⟩) = P.val i := hP i l

theorem lastVal_pos {r : ℕ} (P : SingValPartition r) :
    0 < P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ := P.val_pos _

theorem lastVal_le {r : ℕ} (P : SingValPartition r) (i : Fin P.p) :
    P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ≤ P.val i :=
  P.val_strictAnti.antitone (Fin.le_def.mpr (by simp; omega))

end SingValPartition

/-- Every positive antitone singular-value vector `a : Fin r → ℝ` (`1 ≤ r`) admits a matching
`SingValPartition r`. -/
theorem exists_singValPartition {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℝ)
    (hanti : Antitone a) (hpos : ∀ i, 0 < a i) :
    ∃ P : SingValPartition r, P.Matches a := by
  let J : Finset ℕ := insert 0 (insert r ((Finset.univ.filter fun k : Fin r ↦
    0 < k.1 ∧ a ⟨k.1 - 1, by omega⟩ ≠ a k).image Fin.val))
  have h0_mem : 0 ∈ J := Finset.mem_insert_self 0 _
  have hr_mem : r ∈ J := Finset.mem_insert_of_mem (Finset.mem_insert_self r _)
  have hcard_ge : 2 ≤ J.card := (Finset.card_pair (by omega : 0 ≠ r)) ▸
    Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hx']; exact hr_mem
  let p : ℕ := J.card - 1
  have hp : 0 < p := by omega
  have hp1 : p + 1 = J.card := by omega
  let e : Fin (p + 1) ↪o ℕ :=
    (Fin.castOrderIso hp1).toOrderEmbedding.trans (J.orderEmbOfFin rfl)
  have he_mem : ∀ j, e j ∈ J := fun j ↦ J.orderEmbOfFin_mem rfl _
  have he_range : ∀ x ∈ J, ∃ j : Fin (p + 1), e j = x := fun x hx ↦ by
    have hrng : x ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hrng with ⟨j₀, hj₀⟩; exact ⟨(Fin.castOrderIso hp1).symm j₀, by simp [e, hj₀]⟩
  have he_le_r : ∀ x ∈ J, x ≤ r := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1; · exact Nat.zero_le _
    rcases Finset.mem_insert.mp hx1 with rfl | hx2; · exact le_rfl
    rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩; exact k.2.le
  have hs_zero : e 0 = 0 := by
    obtain ⟨j, hj⟩ := he_range 0 h0_mem
    exact Nat.eq_zero_of_le_zero ((e.monotone (Fin.zero_le j)).trans_eq hj)
  have hs_last : e ⟨p, Nat.lt_succ_self p⟩ = r := by
    obtain ⟨j, hj⟩ := he_range r hr_mem
    exact le_antisymm (he_le_r _ (he_mem _)) (hj.symm.trans_le (e.monotone
      (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.isLt))))
  have hs_succ_le : ∀ i : Fin p, e i.succ ≤ r := fun i ↦
    (e.monotone (show i.succ ≤ ⟨p, Nat.lt_succ_self p⟩ from
      Fin.le_def.mpr i.isLt)).trans hs_last.le
  have hs_lt_r : ∀ i : Fin p, e i.castSucc < r := fun i ↦
    lt_of_lt_of_le (e.strictMono (Fin.castSucc_lt_succ (i := i))) (hs_succ_le i)
  let val : Fin p → ℝ := fun i ↦ a ⟨e i.castSucc, hs_lt_r i⟩
  have hconst : ∀ (i : Fin p) (t : ℕ) (ht : e i.castSucc + t < e i.succ),
      a ⟨e i.castSucc + t, lt_of_lt_of_le ht (hs_succ_le i)⟩ = val i := by
    intro i t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hsucc_lt : e i.castSucc + (t + 1) < r := lt_of_lt_of_le ht (hs_succ_le i)
      have hnot_mem : e i.castSucc + (t + 1) ∉ J := fun hmem ↦ by
        obtain ⟨j, hj⟩ := he_range _ hmem
        have h1 : i.castSucc < j := e.strictMono.lt_iff_lt.mp (by rw [hj]; omega)
        have h2 : j < i.succ := e.strictMono.lt_iff_lt.mp (by rw [hj]; exact ht)
        rw [Fin.lt_def] at h1 h2; simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
      have heq : a ⟨e i.castSucc + t, by omega⟩ = a ⟨e i.castSucc + (t + 1), hsucc_lt⟩ := by
        by_contra hne
        exact hnot_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨e i.castSucc + (t + 1), hsucc_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.succ_pos _, fun h ↦ hne (by rwa [show (⟨(e i.castSucc + (t + 1)) - 1,
              by omega⟩ : Fin r) = ⟨e i.castSucc + t, by omega⟩ from Fin.ext rfl] at h)⟩,
            rfl⟩)))
      rw [← ih (by omega), ← heq]
  have hval_anti : StrictAnti val := fun i₁ i₂ hi ↦ by
    have hle_step : i₁.succ ≤ i₂.castSucc :=
      Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hi))
    have hsucc_lt : e i₁.succ < r := lt_of_le_of_lt (e.monotone hle_step) (hs_lt_r i₂)
    have hsucc_pos : 0 < e i₁.succ := hs_zero ▸ e.strictMono
      (show (0 : Fin (p + 1)) < i₁.succ from Fin.lt_def.mpr (Nat.succ_pos _))
    have hne_prev : a ⟨e i₁.succ - 1, by omega⟩ ≠ a ⟨e i₁.succ, hsucc_lt⟩ := by
      rcases Finset.mem_insert.mp (he_mem i₁.succ) with h0 | h1; · omega
      rcases Finset.mem_insert.mp h1 with hr' | h2; · omega
      rcases Finset.mem_image.mp h2 with ⟨k, hk, hkv⟩
      rw [show (⟨e i₁.succ - 1, by omega⟩ : Fin r) = ⟨k.1 - 1, by omega⟩ from Fin.ext (by
          simp [hkv]), show (⟨e i₁.succ, hsucc_lt⟩ : Fin r) = k from Fin.ext hkv.symm]
      exact (Finset.mem_filter.mp hk).2.2
    have hlt_s := e.strictMono (Fin.castSucc_lt_succ (i := i₁))
    have heq_prev : a ⟨e i₁.succ - 1, by omega⟩ = val i₁ := by
      rw [show (⟨e i₁.succ - 1, by omega⟩ : Fin r) =
          ⟨e i₁.castSucc + (e i₁.succ - 1 - e i₁.castSucc),
            lt_of_lt_of_le (by omega) (hs_succ_le i₁)⟩ from Fin.ext (by simp; omega)]
      exact hconst i₁ (e i₁.succ - 1 - e i₁.castSucc) (by omega)
    have h1 : val i₂ ≤ a ⟨e i₁.succ, hsucc_lt⟩ := hanti (Fin.le_def.mpr (e.monotone hle_step))
    have h2 : a ⟨e i₁.succ, hsucc_lt⟩ ≤ val i₁ :=
      heq_prev ▸ hanti (Fin.le_def.mpr (Nat.sub_le _ 1))
    exact h1.trans_lt (lt_of_le_of_ne h2 (heq_prev ▸ hne_prev.symm))
  refine ⟨⟨p, hp, e, hs_zero, e.strictMono, hs_last, val, fun i ↦ hpos _, hval_anti⟩,
    fun i l ↦ ?_⟩
  have hl := l.2; simp only [SingValPartition.h] at hl
  exact hconst i l.1 (by have := e.strictMono (Fin.castSucc_lt_succ (i := i)); omega)

/-- Extract the `(i, j)` sub-block of size `P.h i × P.h j` from `Q₁`. -/
def diagSubBlock {r : ℕ} (P : SingValPartition r) (Q₁ : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin P.p) : Matrix (Fin (P.h i)) (Fin (P.h j)) ℝ :=
  Matrix.of fun a b ↦ Q₁ (P.indexEquiv ⟨i, a⟩) (P.indexEquiv ⟨j, b⟩)

theorem diagSubBlock_def {r : ℕ} (P : SingValPartition r) (Q₁ : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin P.p) :
    diagSubBlock P Q₁ i j =
      Matrix.of fun a b ↦ Q₁ (P.indexEquiv ⟨i, a⟩) (P.indexEquiv ⟨j, b⟩) := by rfl

@[simp] theorem diagSubBlock_apply {r : ℕ} (P : SingValPartition r)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (i j : Fin P.p) (a : Fin (P.h i)) (b : Fin (P.h j)) :
    diagSubBlock P Q₁ i j a b = Q₁ (P.indexEquiv ⟨i, a⟩) (P.indexEquiv ⟨j, b⟩) := by rfl

@[simp] theorem diagSubBlock_zero {r : ℕ} (P : SingValPartition r) (i j : Fin P.p) :
    diagSubBlock P 0 i j = 0 := by rfl

@[simp] theorem diagSubBlock_add {r : ℕ} (P : SingValPartition r) (M N : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin P.p) :
    diagSubBlock P (M + N) i j = diagSubBlock P M i j + diagSubBlock P N i j := by rfl

@[simp] theorem diagSubBlock_sub {r : ℕ} (P : SingValPartition r) (M N : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin P.p) :
    diagSubBlock P (M - N) i j = diagSubBlock P M i j - diagSubBlock P N i j := by rfl

@[simp] theorem diagSubBlock_smul {r : ℕ} (P : SingValPartition r) (c : ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin P.p) :
    diagSubBlock P (c • M) i j = c • diagSubBlock P M i j := by rfl

@[simp] theorem diagSubBlock_transpose {r : ℕ} (P : SingValPartition r)
    (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin P.p) :
    diagSubBlock P Mᵀ i j = (diagSubBlock P M j i)ᵀ := by rfl

theorem diagSubBlock_one_self {r : ℕ} (P : SingValPartition r) (i : Fin P.p) :
    diagSubBlock P 1 i i = 1 := by
  ext a b; simp [diagSubBlock_apply, Matrix.one_apply, P.indexEquiv.injective.eq_iff]

theorem diagSubBlock_one_ne {r : ℕ} (P : SingValPartition r) {i j : Fin P.p} (hij : i ≠ j) :
    diagSubBlock P 1 i j = 0 := by
  ext a b
  have hne : P.indexEquiv ⟨i, a⟩ ≠ P.indexEquiv ⟨j, b⟩ := fun h ↦
    hij (congrArg Sigma.fst (P.indexEquiv.injective h))
  simp [diagSubBlock_apply, hne]

theorem diagSubBlock_mul {r : ℕ} (P : SingValPartition r) (M N : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin P.p) :
    diagSubBlock P (M * N) i j = ∑ k : Fin P.p, diagSubBlock P M i k * diagSubBlock P N k j := by
  ext a b; simp only [diagSubBlock_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [(Fintype.sum_equiv P.indexEquiv
    (fun x ↦ M (P.indexEquiv ⟨i, a⟩) (P.indexEquiv x) * N (P.indexEquiv x) (P.indexEquiv ⟨j, b⟩))
    (fun k ↦ M (P.indexEquiv ⟨i, a⟩) k * N k (P.indexEquiv ⟨j, b⟩)) (fun _ ↦ rfl)).symm,
    Fintype.sum_sigma]

theorem norm_sq_eq_sum_diagSubBlock {r : ℕ} (P : SingValPartition r)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) :
    ‖Q₁‖ ^ 2 = ∑ i : Fin P.p, ∑ j : Fin P.p, ‖diagSubBlock P Q₁ i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, (Fintype.sum_equiv P.indexEquiv
    (fun x ↦ ∑ l : Fin r, Q₁ (P.indexEquiv x) l ^ 2)
    (fun k ↦ ∑ l : Fin r, Q₁ k l ^ 2) (fun _ ↦ rfl)).symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ a : Fin (P.h i), ∑ l : Fin r, Q₁ (P.indexEquiv ⟨i, a⟩) l ^ 2
      = ∑ a : Fin (P.h i), ∑ y : (j : Fin P.p) × Fin (P.h j),
          Q₁ (P.indexEquiv ⟨i, a⟩) (P.indexEquiv y) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ (Fintype.sum_equiv P.indexEquiv
          (fun y ↦ Q₁ (P.indexEquiv ⟨i, a⟩) (P.indexEquiv y) ^ 2) _ (fun _ ↦ rfl)).symm
    _ = ∑ j : Fin P.p, ∑ a : Fin (P.h i), ∑ b : Fin (P.h j), diagSubBlock P Q₁ i j a b ^ 2 := by
        simp_rw [Fintype.sum_sigma, diagSubBlock_apply]; rw [Finset.sum_comm]
    _ = ∑ j : Fin P.p, ‖diagSubBlock P Q₁ i j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (frobenius_norm_sq_eq_sum_sq _).symm

theorem norm_diagSubBlock_le {r : ℕ} (P : SingValPartition r)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (i j : Fin P.p) : ‖diagSubBlock P Q₁ i j‖ ≤ ‖Q₁‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_sum_diagSubBlock P Q₁]
    exact (Finset.single_le_sum (f := fun k ↦ ‖diagSubBlock P Q₁ i k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun l ↦ ∑ k : Fin P.p, ‖diagSubBlock P Q₁ l k‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Block-diagonal `r × r` matrix built from diagonal blocks. -/
def blkDiagonalBlock {r : ℕ} (P : SingValPartition r)
    (B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.reindex P.indexEquiv P.indexEquiv (Matrix.blockDiagonal' B)

theorem blkDiagonalBlock_def {r : ℕ} (P : SingValPartition r)
    (B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) :
    blkDiagonalBlock P B =
      Matrix.reindex P.indexEquiv P.indexEquiv (Matrix.blockDiagonal' B) := by rfl

@[simp] theorem diagSubBlock_blkDiagonalBlock_self {r : ℕ} (P : SingValPartition r)
    (B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) (i : Fin P.p) :
    diagSubBlock P (blkDiagonalBlock P B) i i = B i := by
  ext a b; simp [diagSubBlock_apply, blkDiagonalBlock, Matrix.reindex_apply]

theorem diagSubBlock_blkDiagonalBlock_ne {r : ℕ} (P : SingValPartition r)
    (B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) {i j : Fin P.p} (hij : i ≠ j) :
    diagSubBlock P (blkDiagonalBlock P B) i j = 0 := by
  ext a b; simp [diagSubBlock_apply, blkDiagonalBlock, Matrix.reindex_apply,
    Matrix.blockDiagonal'_apply_ne B a b hij]

@[simp] theorem blkDiagonalBlock_one {r : ℕ} (P : SingValPartition r) :
    blkDiagonalBlock P (fun _ ↦ 1) = 1 := by
  rw [blkDiagonalBlock_def, show (fun i : Fin P.p ↦ (1 : Matrix (Fin (P.h i)) _ ℝ)) = 1 from rfl,
    Matrix.blockDiagonal'_one, Matrix.reindex_apply]
  exact Matrix.submatrix_one_equiv P.indexEquiv.symm

@[simp] theorem blkDiagonalBlock_transpose {r : ℕ} (P : SingValPartition r)
    (B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) :
    (blkDiagonalBlock P B)ᵀ = blkDiagonalBlock P (fun i ↦ (B i)ᵀ) := by
  simp [blkDiagonalBlock, Matrix.blockDiagonal'_transpose]

@[simp] theorem blkDiagonalBlock_mul {r : ℕ} (P : SingValPartition r)
    (A B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) :
    blkDiagonalBlock P A * blkDiagonalBlock P B = blkDiagonalBlock P (fun i ↦ A i * B i) := by
  simp [blkDiagonalBlock, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal'_mul]

theorem blkDiagonalBlock_diagonal {r : ℕ} (P : SingValPartition r)
    (d : ∀ i : Fin P.p, Fin (P.h i) → ℝ) :
    blkDiagonalBlock P (fun i ↦ Matrix.diagonal (d i)) =
      Matrix.diagonal (fun k ↦ d (P.indexEquiv.symm k).1 (P.indexEquiv.symm k).2) := by
  ext k l
  simp only [blkDiagonalBlock, Matrix.reindex_apply, Matrix.blockDiagonal'_diagonal,
    Matrix.diagonal_apply]
  by_cases h : k = l
  · subst h; simp
  · have hne : P.indexEquiv.symm k ≠ P.indexEquiv.symm l := fun hs ↦
      h (P.indexEquiv.symm.injective hs)
    simp [h, hne]

theorem diagonal_eq_blkDiagonalBlock_of_matches {r : ℕ} {P : SingValPartition r}
    {a : Fin r → ℝ} (hP : P.Matches a) :
    Matrix.diagonal a =
      blkDiagonalBlock P (fun i ↦ P.val i • (1 : Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ)) := by
  rw [show (fun i : Fin P.p ↦ P.val i • (1 : Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ)) =
      fun i ↦ Matrix.diagonal (fun _ : Fin (P.h i) ↦ P.val i) from funext fun i ↦ by
        ext x y; simp [Matrix.diagonal_apply, Matrix.one_apply], blkDiagonalBlock_diagonal]
  ext k l; simp only [Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    have hkl := P.matches_apply hP (P.indexEquiv.symm k).1 (P.indexEquiv.symm k).2
    simpa only [Sigma.eta, Equiv.apply_symm_apply] using hkl
  · rfl

theorem norm_sub_blkDiagonalBlock_sq {r : ℕ} (P : SingValPartition r)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ)
    (B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) :
    ‖Q₁ - blkDiagonalBlock P B‖ ^ 2 =
      (∑ i : Fin P.p, ∑ j ∈ Finset.univ.erase i, ‖diagSubBlock P Q₁ i j‖ ^ 2) +
        ∑ i : Fin P.p, ‖diagSubBlock P Q₁ i i - B i‖ ^ 2 := by
  rw [norm_sq_eq_sum_diagSubBlock P (Q₁ - blkDiagonalBlock P B)]
  have hrow : ∀ i : Fin P.p,
      ∑ j : Fin P.p, ‖diagSubBlock P (Q₁ - blkDiagonalBlock P B) i j‖ ^ 2 =
        (∑ j ∈ Finset.univ.erase i, ‖diagSubBlock P Q₁ i j‖ ^ 2) +
          ‖diagSubBlock P Q₁ i i - B i‖ ^ 2 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), diagSubBlock_sub,
      diagSubBlock_blkDiagonalBlock_self, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [diagSubBlock_sub, diagSubBlock_blkDiagonalBlock_ne P B (Finset.mem_erase.mp hj).1.symm,
      sub_zero]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- Restrict `q : Fin r → ℝ` to the `i`-th singular-value block of `P`. -/
def qBlock {r : ℕ} (P : SingValPartition r) (q : Fin r → ℝ) (i : Fin P.p) : Fin (P.h i) → ℝ :=
  fun a ↦ q (P.indexEquiv ⟨i, a⟩)

theorem qBlock_def {r : ℕ} (P : SingValPartition r) (q : Fin r → ℝ) (i : Fin P.p) :
    qBlock P q i = fun a ↦ q (P.indexEquiv ⟨i, a⟩) := by rfl

@[simp] theorem qBlock_apply {r : ℕ} (P : SingValPartition r) (q : Fin r → ℝ)
    (i : Fin P.p) (a : Fin (P.h i)) : qBlock P q i a = q (P.indexEquiv ⟨i, a⟩) := by rfl

theorem blkDiagonalBlock_diagonal_qBlock {r : ℕ} (P : SingValPartition r) (q : Fin r → ℝ) :
    blkDiagonalBlock P (fun i ↦ Matrix.diagonal (qBlock P q i)) = Matrix.diagonal q := by
  rw [blkDiagonalBlock_diagonal]; congr 1; ext k; simp [qBlock_apply]

/-! ### 4. Limiting Critical Point Structure for Block-Diagonal Matrices -/

/-- Critical block component `Q_q` associated with sign vector `q : Fin r → ℝ`. -/
def critBlockSet {d K r : ℕ} (P : SingValPartition r) (hr_d : r ≤ d) (hr_K : r ≤ K)
    (q : Fin r → ℝ) : Set (Matrix (Fin d) (Fin K) ℝ) :=
  {W : Matrix (Fin d) (Fin K) ℝ |
    ∃ (U : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ)
      (V : Matrix (Fin (d - r)) (Fin (K - r)) ℝ),
      (∀ i, U i ∈ Matrix.orthogonalGroup (Fin (P.h i)) ℝ) ∧
      V ∈ Matrix.stiefelMatrixSet (Fin (d - r)) (Fin (K - r)) ∧
      W = blkMatrix hr_d hr_K
        (blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ))
        0 0 V}

theorem critBlockSet_def {d K r : ℕ} (P : SingValPartition r) (hr_d : r ≤ d) (hr_K : r ≤ K)
    (q : Fin r → ℝ) :
    critBlockSet P hr_d hr_K q =
      {W : Matrix (Fin d) (Fin K) ℝ |
        ∃ (U : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ)
          (V : Matrix (Fin (d - r)) (Fin (K - r)) ℝ),
          (∀ i, U i ∈ Matrix.orthogonalGroup (Fin (P.h i)) ℝ) ∧
          V ∈ Matrix.stiefelMatrixSet (Fin (d - r)) (Fin (K - r)) ∧
          W = blkMatrix hr_d hr_K
            (blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ))
            0 0 V} := by rfl

@[simp] theorem mem_critBlockSet_iff {d K r : ℕ} {P : SingValPartition r} {hr_d : r ≤ d}
    {hr_K : r ≤ K} {q : Fin r → ℝ} {W : Matrix (Fin d) (Fin K) ℝ} :
    W ∈ critBlockSet P hr_d hr_K q ↔
      ∃ (U : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ)
        (V : Matrix (Fin (d - r)) (Fin (K - r)) ℝ),
        (∀ i, U i ∈ Matrix.orthogonalGroup (Fin (P.h i)) ℝ) ∧
        V ∈ Matrix.stiefelMatrixSet (Fin (d - r)) (Fin (K - r)) ∧
        W = blkMatrix hr_d hr_K
          (blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ))
          0 0 V := by rfl

theorem isCompact_orthogonalGroup (m : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
  have hsub : (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) ⊆
      Matrix.stiefelMatrixSet (Fin m) (Fin m) := fun U hU ↦
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU)
  have hclosed : IsClosed
      (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    rw [show (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
        (fun U : Matrix (Fin m) (Fin m) ℝ ↦ U * Uᵀ) ⁻¹' {1} by
      ext U; simp [Matrix.mem_orthogonalGroup_iff]]
    exact isClosed_singleton.preimage (continuous_id.matrix_mul continuous_id.matrix_transpose)
  exact (Matrix.isCompact_stiefelMatrixSet (Fin m) (Fin m)).of_isClosed_subset hclosed hsub

theorem isCompact_critBlockSet {d K r : ℕ} (P : SingValPartition r) (hr_d : r ≤ d) (hr_K : r ≤ K)
    (q : Fin r → ℝ) : IsCompact (critBlockSet P hr_d hr_K q) := by
  let Φ : (∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) ×
      Matrix (Fin (d - r)) (Fin (K - r)) ℝ → Matrix (Fin d) (Fin K) ℝ := fun p ↦
    blkMatrix hr_d hr_K
      (blkDiagonalBlock P (fun i ↦ p.1 i * Matrix.diagonal (qBlock P q i) * (p.1 i)ᵀ)) 0 0 p.2
  have hcont_blk : Continuous fun (B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) ↦
      blkDiagonalBlock P B := continuous_matrix fun k l ↦ by
    simp only [blkDiagonalBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply]
    split_ifs
    · exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _))
    · exact continuous_const
  have hcont : Continuous Φ := by
    have hdiag_prod : Continuous fun p : (∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) ×
        Matrix (Fin (d - r)) (Fin (K - r)) ℝ ↦
        blkDiagonalBlock P (fun i ↦ p.1 i * Matrix.diagonal (qBlock P q i) * (p.1 i)ᵀ) :=
      hcont_blk.comp <| continuous_pi fun i ↦
        have hUi : Continuous fun p : (∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ) ×
            Matrix (Fin (d - r)) (Fin (K - r)) ℝ ↦ p.1 i :=
          (continuous_apply i).comp continuous_fst
        (hUi.matrix_mul continuous_const).matrix_mul hUi.matrix_transpose
    refine continuous_matrix fun a b ↦ ?_
    simp only [Φ, blkMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (finSplitEquiv hr_d).symm a with a₁ | a₂ <;>
      rcases (finSplitEquiv hr_K).symm b with b₁ | b₂
    · simp only [Matrix.fromBlocks_apply₁₁]
      exact (continuous_apply b₁).comp ((continuous_apply a₁).comp hdiag_prod)
    · simp only [Matrix.fromBlocks_apply₁₂]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₁]; exact continuous_const
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact (continuous_apply b₂).comp ((continuous_apply a₂).comp continuous_snd)
  have himg : critBlockSet P hr_d hr_K q = Φ ''
      ((Set.pi Set.univ fun i ↦ (Matrix.orthogonalGroup (Fin (P.h i)) ℝ : Set _)) ×ˢ
        Matrix.stiefelMatrixSet (Fin (d - r)) (Fin (K - r))) := by
    ext W
    simp only [mem_critBlockSet_iff, Set.mem_image, Set.mem_prod, Set.mem_pi,
      Set.mem_univ, true_imp_iff, Prod.exists, Φ]
    exact ⟨fun ⟨U, V, hU, hV, hW⟩ ↦ ⟨U, V, ⟨hU, hV⟩, hW.symm⟩,
      fun ⟨U, V, ⟨hU, hV⟩, hW⟩ ↦ ⟨U, V, hU, hV, hW.symm⟩⟩
  rw [himg]
  exact ((isCompact_univ_pi fun i ↦ isCompact_orthogonalGroup (P.h i)).prod
    (Matrix.isCompact_stiefelMatrixSet (Fin (d - r)) (Fin (K - r)))).image hcont

theorem isClosed_critBlockSet {d K r : ℕ} (P : SingValPartition r) (hr_d : r ≤ d) (hr_K : r ≤ K)
    (q : Fin r → ℝ) : IsClosed (critBlockSet P hr_d hr_K q) :=
  (isCompact_critBlockSet P hr_d hr_K q).isClosed

theorem critBlockSet_nonempty {d K r : ℕ} (P : SingValPartition r) (hr_d : r ≤ d) (hr_K : r ≤ K)
    (hKd : K ≤ d) (q : Fin r → ℝ) : (critBlockSet P hr_d hr_K q).Nonempty := by
  have hst : (Matrix.stiefelMatrixSet (Fin (d - r)) (Fin (K - r))).Nonempty := by
    rw [Matrix.stiefelMatrixSet_nonempty_iff, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨V, hV⟩ := hst
  exact ⟨_, mem_critBlockSet_iff.mpr ⟨fun _ ↦ 1, V, fun _ ↦ OneMemClass.one_mem _, hV, rfl⟩⟩

private lemma orth_conj_diag_transpose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    (U * Matrix.diagonal v * Uᵀ)ᵀ = U * Matrix.diagonal v * Uᵀ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

private lemma orth_conj_diag_isHermitian {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) : (U * Matrix.diagonal v * Uᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, orth_conj_diag_transpose]

private lemma orth_conj_diag_sq_eq_one {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) {v : Fin m → ℝ}
    (hv : ∀ a, v a = 1 ∨ v a = -1) :
    (U * Matrix.diagonal v * Uᵀ) * (U * Matrix.diagonal v * Uᵀ) = 1 := by
  have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hU1 : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  have hdiag : Matrix.diagonal v * Matrix.diagonal v = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext a b
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rcases hv a with h1 | h1 <;> simp [h1]
    · rfl
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hU', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal v),
    hdiag, Matrix.one_mul, hU1]

theorem mem_stiefelMatrixSet_of_mem_critBlockSet {d K r : ℕ} {P : SingValPartition r}
    {hr_d : r ≤ d} {hr_K : r ≤ K} {q : Fin r → ℝ} (hq : ∀ j, q j = 1 ∨ q j = -1)
    {W : Matrix (Fin d) (Fin K) ℝ} (hW : W ∈ critBlockSet P hr_d hr_K q) :
    W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) := by
  rcases mem_critBlockSet_iff.mp hW with ⟨U, V, hU, hV, rfl⟩
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  have hV' : Vᵀ * V = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hV)
  have hblock_sq : ∀ i : Fin P.p,
      (U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)ᵀ *
        (U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ) = 1 := fun i ↦ by
    rw [orth_conj_diag_transpose,
      orth_conj_diag_sq_eq_one (hU i) (v := qBlock P q i) fun a ↦ hq _]
  rw [blkMatrix_transpose, blkMatrix_mul]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    blkDiagonalBlock_transpose, blkDiagonalBlock_mul, hblock_sq, blkDiagonalBlock_one, hV',
    blkMatrix_one]

private lemma mul_diagonal_inv_eq_zero_imp {r m : ℕ} {a : Fin r → ℝ} (ha : ∀ k, 0 < a k)
    {M : Matrix (Fin r) (Fin m) ℝ} (hM : Matrix.diagonal a * M = 0) : M = 0 := by
  ext i j
  have h := congrArg (fun X : Matrix _ _ ℝ ↦ X i j) hM
  simp only [Matrix.diagonal_mul, Matrix.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left (ha i).ne'

private lemma mul_diagonal_inv_right_eq_zero_imp {m r : ℕ} {a : Fin r → ℝ} (ha : ∀ k, 0 < a k)
    {M : Matrix (Fin m) (Fin r) ℝ} (hM : M * Matrix.diagonal a = 0) : M = 0 := by
  ext i j
  have h := congrArg (fun X : Matrix _ _ ℝ ↦ X i j) hM
  simp only [Matrix.mul_diagonal, Matrix.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_right (ha j).ne'

private lemma offDiag_blocks_eq_zero_of_crit {r : ℕ} (P : SingValPartition r) {a : Fin r → ℝ}
    (hP : P.Matches a) {Q₁ : Matrix (Fin r) (Fin r) ℝ}
    (hQ₁_orth : Q₁ ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hQ₁_comm : Q₁ᵀ * Matrix.diagonal a = Matrix.diagonal a * Q₁) :
    ∀ i j : Fin P.p, i ≠ j → diagSubBlock P Q₁ i j = 0 := by
  let D := Matrix.diagonal a
  have hDt : Dᵀ = D := Matrix.diagonal_transpose a
  have hQQ : Q₁ * Q₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₁_orth
  have hD_sq : Q₁ᵀ * (D * D) * Q₁ = D * D := by
    calc Q₁ᵀ * (D * D) * Q₁ = (D * Q₁)ᵀ * (D * Q₁) := by
          simp only [Matrix.transpose_mul, hDt, Matrix.mul_assoc]
      _ = (Q₁ᵀ * D)ᵀ * (Q₁ᵀ * D) := by rw [← hQ₁_comm]
      _ = D * (Q₁ * Q₁ᵀ) * D := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDt, Matrix.mul_assoc]
      _ = D * D := by rw [hQQ, Matrix.mul_one]
  have hcomm_sq : (D * D) * Q₁ = Q₁ * (D * D) := by
    calc (D * D) * Q₁ = (Q₁ * Q₁ᵀ) * (D * D) * Q₁ := by rw [hQQ, Matrix.one_mul]
      _ = Q₁ * (Q₁ᵀ * (D * D) * Q₁) := by simp only [Matrix.mul_assoc]
      _ = Q₁ * (D * D) := by rw [hD_sq]
  rw [show D * D = Matrix.diagonal (fun k ↦ a k ^ 2) from by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; exact (sq (a k)).symm] at hcomm_sq
  intro i j hij; ext c d
  have hentry := congrArg (fun M : Matrix _ _ ℝ ↦ M (P.indexEquiv ⟨i, c⟩) (P.indexEquiv ⟨j, d⟩))
    hcomm_sq
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, P.matches_apply hP] at hentry
  have hne : P.val i ^ 2 ≠ P.val j ^ 2 := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ne_of_gt (by nlinarith [P.val_strictAnti hlt, P.val_pos j])
    · exact ne_of_lt (by nlinarith [P.val_strictAnti hgt, P.val_pos i])
  exact (mul_eq_zero.mp (by linarith : (P.val i ^ 2 - P.val j ^ 2) *
    Q₁ (P.indexEquiv ⟨i, c⟩) (P.indexEquiv ⟨j, d⟩) = 0)).resolve_left (sub_ne_zero.mpr hne)

private lemma real_isHermitian_spectral {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
  refine ⟨(hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ), ?_, ?_⟩
  · exact (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mpr <| by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  · simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp, Matrix.mul_assoc] using hB.spectral_theorem

/-- Characterization of limiting critical points of `loocObj` for a block-diagonal matrix. -/
theorem crit_looc_blockDiag_iff {d K r : ℕ} (P : SingValPartition r)
    (hr_d : r ≤ d) (hr_K : r ≤ K) {a : Fin r → ℝ} (hP : P.Matches a)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a) = 0 ↔
      ∃ q : Fin r → ℝ, (∀ j, q j = 1 ∨ q j = -1) ∧ Q ∈ critBlockSet P hr_d hr_K q := by
  let A := blockDiagA hr_d hr_K a
  have ha_pos : ∀ k : Fin r, 0 < a k := fun k ↦ by
    have hk := P.matches_apply hP (P.indexEquiv.symm k).1 (P.indexEquiv.symm k).2
    simp only [Sigma.eta, Equiv.apply_symm_apply] at hk; exact hk ▸ P.val_pos _
  constructor
  · rintro ⟨hQ, hgrad⟩
    obtain ⟨heq2, heq3⟩ := stiefelCanonicalGrad_eq_zero_eqs hQ hgrad
    let Q₁ := topLeftBlock hr_d hr_K Q; let Q₂ := topRightBlock hr_d hr_K Q
    let Q₃ := botLeftBlock hr_d hr_K Q; let Q₄ := botRightBlock hr_d hr_K Q
    have hQ_blk : Q = blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄ := (blkMatrix_blocks hr_d hr_K Q).symm
    have heq2_blk :
        blkMatrix hr_K hr_K (Q₁ᵀ * Matrix.diagonal a) 0 (Q₂ᵀ * Matrix.diagonal a) 0 =
        blkMatrix hr_K hr_K (Matrix.diagonal a * Q₁) (Matrix.diagonal a * Q₂) 0 0 := by
      calc _ = Qᵀ * A := by conv_rhs => rw [hQ_blk, blkMatrix_transpose]; simp [A, blockDiagA_def]
        _ = Aᵀ * Q := heq2
        _ = _ := by conv_lhs => rw [hQ_blk]; simp [A, blockDiagA_def]
    obtain ⟨hQ₁_comm, hQ₂_mul, _, _⟩ := (blkMatrix_inj hr_K hr_K).mp heq2_blk
    have hQ₂ : Q₂ = 0 := mul_diagonal_inv_eq_zero_imp ha_pos hQ₂_mul.symm
    have hQtQ : Qᵀ * Q = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
    have hQtQ_blk :
        blkMatrix hr_K hr_K (Q₁ᵀ * Q₁ + Q₃ᵀ * Q₃) (Q₃ᵀ * Q₄) (Q₄ᵀ * Q₃) (Q₄ᵀ * Q₄) =
        blkMatrix hr_K hr_K 1 0 0 1 := by
      calc _ = (blkMatrix hr_d hr_K Q₁ 0 Q₃ Q₄)ᵀ * blkMatrix hr_d hr_K Q₁ 0 Q₃ Q₄ := by
            simp [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul]
        _ = Qᵀ * Q := by rw [← hQ₂, ← hQ_blk]
        _ = _ := by rw [hQtQ, blkMatrix_one]
    obtain ⟨_, _, _, hQ₄_orth⟩ := (blkMatrix_inj hr_K hr_K).mp hQtQ_blk
    have hQ₄ : Q₄ ∈ Matrix.stiefelMatrixSet (Fin (d - r)) (Fin (K - r)) :=
      Matrix.mem_stiefelMatrixSet_iff.mpr (Matrix.isOrthonormalCols_iff.mpr hQ₄_orth)
    have heq3_blk : blkMatrix hr_d hr_K (Matrix.diagonal a - Q₁ * Q₁ᵀ * Matrix.diagonal a) 0
        (-(Q₃ * Q₁ᵀ * Matrix.diagonal a)) 0 = blkMatrix hr_d hr_K 0 0 0 0 := by
      calc _ = A - blkMatrix hr_d hr_K Q₁ 0 Q₃ Q₄ *
            (blkMatrix hr_d hr_K Q₁ 0 Q₃ Q₄)ᵀ * A := by simp [A, blockDiagA_def, Matrix.mul_assoc]
        _ = A - Q * Qᵀ * A := by rw [← hQ₂, ← hQ_blk]
        _ = _ := by rw [heq3, blkMatrix_zero]
    obtain ⟨hQ₁_da, _, hQ₃_da, _⟩ := (blkMatrix_inj hr_d hr_K).mp heq3_blk
    have hQ₁_orth : Q₁ ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr
        (sub_eq_zero.mp (mul_diagonal_inv_right_eq_zero_imp ha_pos
          (by simpa only [Matrix.sub_mul, Matrix.one_mul] using hQ₁_da))).symm
    have hQ₃ : Q₃ = 0 := by
      rw [← Matrix.mul_one Q₃, ← (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ₁_orth,
        ← Matrix.mul_assoc, mul_diagonal_inv_right_eq_zero_imp ha_pos (neg_eq_zero.mp hQ₃_da),
        Matrix.zero_mul]
    have hoff := offDiag_blocks_eq_zero_of_crit P hP hQ₁_orth hQ₁_comm
    let B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ :=
      fun i ↦ diagSubBlock P Q₁ i i
    have hQ₁_eq_blk : Q₁ = blkDiagonalBlock P B := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_blkDiagonalBlock_sq,
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
          by rw [hoff i j (Finset.mem_erase.mp hj).1.symm, norm_zero, sq, mul_zero], zero_add]
      simp [B]
    have hcomm_blk : Q₁ᵀ * blkDiagonalBlock P (fun i ↦ P.val i • (1 : Matrix _ _ ℝ)) =
        (blkDiagonalBlock P (fun i ↦ P.val i • (1 : Matrix _ _ ℝ)))ᵀ * Q₁ := by
      rwa [← diagonal_eq_blkDiagonalBlock_of_matches hP, Matrix.diagonal_transpose]
    have hB_symm : ∀ i : Fin P.p, (B i).IsHermitian := fun i ↦ by
      have hsub := congrArg (fun M ↦ diagSubBlock P M i i) hcomm_blk
      rw [diagSubBlock_mul, diagSubBlock_mul, Finset.sum_eq_single i, Finset.sum_eq_single i]
        at hsub
      · rw [blkDiagonalBlock_transpose, diagSubBlock_blkDiagonalBlock_self,
          diagSubBlock_blkDiagonalBlock_self, diagSubBlock_transpose] at hsub
        simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul] at hsub
        exact smul_right_injective _ (P.val_pos i).ne' hsub
      · intro k _ hki; rw [blkDiagonalBlock_transpose,
          diagSubBlock_blkDiagonalBlock_ne P _ hki.symm, Matrix.zero_mul]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      · intro k _ hki; rw [diagSubBlock_blkDiagonalBlock_ne P _ hki, Matrix.mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    have hB_orth : ∀ i : Fin P.p, (B i)ᵀ * B i = 1 := fun i ↦ by
      have h1 : blkDiagonalBlock P (fun j ↦ (B j)ᵀ * B j) = 1 := by
        rw [← blkDiagonalBlock_mul, ← blkDiagonalBlock_transpose, ← hQ₁_eq_blk]
        exact (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ₁_orth
      simpa [diagSubBlock_blkDiagonalBlock_self, diagSubBlock_one_self] using
        congrArg (fun M ↦ diagSubBlock P M i i) h1
    choose U hU_mem hB_spec using fun i ↦ real_isHermitian_spectral (hB_symm i)
    have heig_pm : ∀ (i : Fin P.p) (c : Fin (P.h i)),
        (hB_symm i).eigenvalues c = 1 ∨ (hB_symm i).eigenvalues c = -1 := fun i c ↦ by
      have hUi' : (U i)ᵀ * U i = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin (P.h i)) ℝ).mp (hU_mem i)
      have hBt : (B i)ᵀ = B i := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hB_symm i).eq
      have hb := hB_orth i; rw [hBt, hB_spec i] at hb
      have hdiag1 : Matrix.diagonal (fun b ↦ (hB_symm i).eigenvalues b ^ 2) = 1 := by
        calc Matrix.diagonal (fun b ↦ (hB_symm i).eigenvalues b ^ 2)
            = Matrix.diagonal (hB_symm i).eigenvalues *
                Matrix.diagonal (hB_symm i).eigenvalues := by
              rw [Matrix.diagonal_mul_diagonal]; congr 1; ext b; exact sq _
          _ = (U i)ᵀ * ((U i * Matrix.diagonal (hB_symm i).eigenvalues * (U i)ᵀ) *
                (U i * Matrix.diagonal (hB_symm i).eigenvalues * (U i)ᵀ)) * U i := by
              simp only [Matrix.mul_assoc]; rw [hUi', Matrix.mul_one,
                ← Matrix.mul_assoc (U i)ᵀ (U i), hUi', Matrix.one_mul,
                ← Matrix.mul_assoc (U i)ᵀ (U i), hUi', Matrix.one_mul]
          _ = 1 := by rw [hb, Matrix.mul_one, hUi']
      have hc := congrArg (fun M : Matrix _ _ ℝ ↦ M c c) hdiag1
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hc; exact sq_eq_one_iff.mp hc
    let q : Fin r → ℝ := fun k ↦
      (hB_symm (P.indexEquiv.symm k).1).eigenvalues (P.indexEquiv.symm k).2
    refine ⟨q, fun k ↦ heig_pm _ _, mem_critBlockSet_iff.mpr ⟨U, Q₄, hU_mem, hQ₄, ?_⟩⟩
    have hq_blk : ∀ i : Fin P.p, qBlock P q i = (hB_symm i).eigenvalues := fun i ↦ by
      ext c; rw [qBlock_apply]; dsimp only [q]; rw [Equiv.symm_apply_apply]
    simp_rw [hq_blk, ← hB_spec]; rwa [← hQ₁_eq_blk, ← hQ₂, ← hQ₃]
  · rintro ⟨q, hq, hW⟩
    refine ⟨mem_stiefelMatrixSet_of_mem_critBlockSet hq hW, ?_⟩
    rcases mem_critBlockSet_iff.mp hW with ⟨U, V, hU, _, rfl⟩
    let Q₁ := blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)
    have hQ₁_prod : Q₁ * Matrix.diagonal a * Q₁ = Matrix.diagonal a := by
      rw [diagonal_eq_blkDiagonalBlock_of_matches hP]; simp only [Q₁, blkDiagonalBlock_mul]
      congr 2; funext i
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        orth_conj_diag_sq_eq_one (hU i) (v := qBlock P q i) fun a ↦ hq _]
    rw [Matrix.stiefelCanonicalGrad_def]
    simp only [blockDiagA_def, blkMatrix_transpose, Matrix.diagonal_transpose,
      Matrix.transpose_zero, blkMatrix_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [hQ₁_prod, sub_self]

/-- Constant value of `⟪blockDiagA hr_d hr_K a, W⟫_ℝ` on `critBlockSet P hr_d hr_K q`. -/
theorem inner_blockDiagA_eq_of_mem_critBlockSet {d K r : ℕ} {P : SingValPartition r}
    {hr_d : r ≤ d} {hr_K : r ≤ K} {a : Fin r → ℝ} (hP : P.Matches a) {q : Fin r → ℝ}
    {W : Matrix (Fin d) (Fin K) ℝ} (hW : W ∈ critBlockSet P hr_d hr_K q) :
    ⟪blockDiagA hr_d hr_K a, W⟫_ℝ =
      ∑ i : Fin P.p, ∑ j : Fin (P.h i), P.val i * qBlock P q i j := by
  rcases mem_critBlockSet_iff.mp hW with ⟨U, V, hU, _, rfl⟩
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, blockDiagA_def, blkMatrix_transpose,
    Matrix.diagonal_transpose, Matrix.transpose_zero, blkMatrix_mul, Matrix.mul_zero,
    Matrix.zero_mul, add_zero]
  have htr : ∀ M : Matrix (Fin r) (Fin r) ℝ, (blkMatrix hr_K hr_K M 0 0 0).trace = M.trace :=
    fun M ↦ ((Fintype.sum_equiv (finSplitEquiv hr_K)
      (fun x ↦ Matrix.fromBlocks M (0 : Matrix _ (Fin (K - r)) ℝ) 0 0 x x)
      (fun k ↦ (blkMatrix hr_K hr_K M 0 0 0).diag k)
      (fun x ↦ by simp [blkMatrix, Matrix.reindex_apply])).symm.trans (by
        rw [Fintype.sum_sum_type]; simp [Matrix.trace]))
  have htr_blk : ∀ B : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ,
      (blkDiagonalBlock P B).trace = ∑ i : Fin P.p, (B i).trace := fun B ↦
    ((Fintype.sum_equiv P.indexEquiv (fun x ↦ Matrix.blockDiagonal' B x x)
      (fun k ↦ (blkDiagonalBlock P B).diag k)
      (fun x ↦ by simp [blkDiagonalBlock, Matrix.reindex_apply])).symm.trans (by
        rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.trace]))
  rw [htr, diagonal_eq_blkDiagonalBlock_of_matches hP, blkDiagonalBlock_mul, htr_blk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hUi' : (U i)ᵀ * U i = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (P.h i)) ℝ).mp (hU i)
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm (U i), Matrix.mul_assoc (Matrix.diagonal (qBlock P q i)) (U i)ᵀ (U i),
    hUi', Matrix.mul_one, Matrix.trace_diagonal, Finset.mul_sum]

/-- Value of `loocObj (blockDiagA hr_d hr_K a)` on `critBlockSet P hr_d hr_K q`. -/
theorem loocObj_eq_coe_of_mem_critBlockSet {d K r : ℕ} {P : SingValPartition r}
    {hr_d : r ≤ d} {hr_K : r ≤ K} {a : Fin r → ℝ} (hP : P.Matches a) {q : Fin r → ℝ}
    (hq : ∀ j, q j = 1 ∨ q j = -1) {W : Matrix (Fin d) (Fin K) ℝ}
    (hW : W ∈ critBlockSet P hr_d hr_K q) :
    loocObj (blockDiagA hr_d hr_K a) W =
      ((∑ i : Fin P.p, ∑ j : Fin (P.h i), P.val i * qBlock P q i j : ℝ) : EReal) := by
  rw [loocObj_def, VariationalAnalysis.charIndicator_of_mem
      (mem_stiefelMatrixSet_of_mem_critBlockSet hq hW), add_zero,
    inner_blockDiagA_eq_of_mem_critBlockSet hP hW]

/-- `loocObj (blockDiagA hr_d hr_K a)` is constant across `critBlockSet P hr_d hr_K q`. -/
theorem loocObj_const_on_critBlockSet {d K r : ℕ} {P : SingValPartition r}
    {hr_d : r ≤ d} {hr_K : r ≤ K} {a : Fin r → ℝ} (hP : P.Matches a) {q : Fin r → ℝ}
    (hq : ∀ j, q j = 1 ∨ q j = -1) {W W' : Matrix (Fin d) (Fin K) ℝ}
    (hW : W ∈ critBlockSet P hr_d hr_K q) (hW' : W' ∈ critBlockSet P hr_d hr_K q) :
    loocObj (blockDiagA hr_d hr_K a) W = loocObj (blockDiagA hr_d hr_K a) W' := by
  rw [loocObj_eq_coe_of_mem_critBlockSet hP hq hW, loocObj_eq_coe_of_mem_critBlockSet hP hq hW']

/-! ### 5. Separation of Critical Point Components -/

private def negCount {m : ℕ} (v : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun a : Fin m ↦ v a = -1).card

private lemma negCount_le {m : ℕ} (v : Fin m → ℝ) : negCount v ≤ m :=
  (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun a ↦ v a = -1)).trans_eq
    (Fintype.card_fin m)

private lemma exists_perm_sort_pm_one {m : ℕ} (v : Fin m → ℝ) (hv : ∀ a, v a = 1 ∨ v a = -1) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, v (σ i) = if i.1 < negCount v then -1 else 1 := by
  classical
  let k := negCount v
  have hcard_in : Fintype.card {i : Fin m // i.1 < k} = Fintype.card {a : Fin m // v a = -1} := by
    have hk : k ≤ m := negCount_le v
    simp only [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hk]; rfl
  have hcard_out : Fintype.card {i : Fin m // ¬ i.1 < k} =
      Fintype.card {a : Fin m // ¬ v a = -1} := by
    have := Fintype.card_subtype_compl (fun i : Fin m ↦ i.1 < k)
    have := Fintype.card_subtype_compl (fun a : Fin m ↦ v a = -1); omega
  let eIn := Fintype.equivOfCardEq hcard_in; let eOut := Fintype.equivOfCardEq hcard_out
  let σ : Equiv.Perm (Fin m) := (Equiv.sumCompl (fun i : Fin m ↦ i.1 < k)).symm.trans
    ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (fun a : Fin m ↦ v a = -1)))
  refine ⟨σ, fun i ↦ ?_⟩
  by_cases hi : i.1 < k
  · simp only [show i.1 < negCount v from hi, ↓reduceIte, σ, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun j : Fin m ↦ j.1 < k) hi,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (eIn ⟨i, hi⟩).2
  · simp only [show ¬ i.1 < negCount v from hi, ↓reduceIte, σ, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_neg (p := fun j : Fin m ↦ j.1 < k) hi,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact (hv (eOut ⟨i, hi⟩).1).resolve_right (eOut ⟨i, hi⟩).2

private lemma permMatrix_mem_orthogonalGroup {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

private lemma permMatrix_mul_diagonal_mul_transpose {m : ℕ} (σ : Equiv.Perm (Fin m))
    (f : Fin m → ℝ) :
    σ.permMatrix ℝ * Matrix.diagonal f * (σ.permMatrix ℝ)ᵀ = Matrix.diagonal (f ∘ σ) := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ x, (σ.permMatrix ℝ) i x = if x = σ i then 1 else 0 := fun x ↦ by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Ascending eigenvalues of `U * diagonal v * Uᵀ` for `U ∈ orthogonalGroup (Fin m) ℝ` and
`±1`-valued `v`. -/
theorem eigenvaluesInc_orthogonal_conj_diagonal_of_pm_one {m : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {v : Fin m → ℝ} (hv : ∀ a, v a = 1 ∨ v a = -1)
    (hM : (U * Matrix.diagonal v * Uᵀ).IsHermitian) (i : Fin (Fintype.card (Fin m))) :
    hM.eigenvaluesInc i =
      if i.1 < (Finset.univ.filter fun a : Fin m ↦ v a = -1).card then -1 else 1 := by
  obtain ⟨σ, hσ⟩ := exists_perm_sort_pm_one v hv
  let d : Fin m → ℝ := fun a ↦ if a.1 < negCount v then -1 else 1
  have hd_mono : Monotone d := fun a b hab ↦ by
    have := Fin.le_def.mp hab; dsimp only [d]
    split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num
  let W : Matrix (Fin m) (Fin m) ℝ := U * σ⁻¹.permMatrix ℝ
  have hW_unit : Wᵀᴴ * Wᵀ = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp
      (Submonoid.mul_mem _ hU (permMatrix_mem_orthogonalGroup σ⁻¹))
  have hD_herm : (Matrix.diagonal d).IsHermitian := by simp [Matrix.IsHermitian]
  have hM_eq : U * Matrix.diagonal v * Uᵀ = Wᵀᴴ * Matrix.diagonal d * Wᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have hdiag : Matrix.diagonal v =
        σ⁻¹.permMatrix ℝ * Matrix.diagonal d * (σ⁻¹.permMatrix ℝ)ᵀ := by
      rw [permMatrix_mul_diagonal_mul_transpose σ⁻¹ d]
      congr 1; ext a; simpa [d] using hσ (σ⁻¹ a)
    rw [hdiag]; simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.IsHermitian.eigenvaluesInc_congr hM_eq hM
      (Matrix.isHermitian_conjTranspose_mul_mul Wᵀ hD_herm),
    Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hD_herm hW_unit i,
    Matrix.IsHermitian.eigenvaluesInc_diagonal hd_mono hD_herm i]
  rfl

/-- Any two critical block sets `critBlockSet P hr_d hr_K q` and `critBlockSet P hr_d hr_K q'`
for `±1`-valued `q, q'` are either equal or disjoint with Frobenius separation at least `2`. -/
theorem critBlockSet_eq_or_disjoint_dist_ge_two {d K r : ℕ} (P : SingValPartition r)
    (hr_d : r ≤ d) (hr_K : r ≤ K) {q q' : Fin r → ℝ}
    (hq : ∀ j, q j = 1 ∨ q j = -1) (hq' : ∀ j, q' j = 1 ∨ q' j = -1) :
    critBlockSet P hr_d hr_K q = critBlockSet P hr_d hr_K q' ∨
      (critBlockSet P hr_d hr_K q ∩ critBlockSet P hr_d hr_K q' = ∅ ∧
        ∀ W ∈ critBlockSet P hr_d hr_K q, ∀ W' ∈ critBlockSet P hr_d hr_K q',
          2 ≤ ‖W - W'‖) := by
  by_cases hcnt : ∀ i : Fin P.p, negCount (qBlock P q i) = negCount (qBlock P q' i)
  · left
    have hex_perm : ∀ i : Fin P.p, ∃ τ : Equiv.Perm (Fin (P.h i)),
        qBlock P q i = qBlock P q' i ∘ τ := fun i ↦ by
      obtain ⟨σ, hσ⟩ := exists_perm_sort_pm_one (qBlock P q i) fun a ↦ hq _
      obtain ⟨σ', hσ'⟩ := exists_perm_sort_pm_one (qBlock P q' i) fun a ↦ hq' _
      refine ⟨σ' * σ⁻¹, funext fun a ↦ ?_⟩
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using
        ((hσ (σ.symm a)).trans (by rw [hcnt i])).trans (hσ' (σ.symm a)).symm
    have hsub : ∀ {q₁ q₂ : Fin r → ℝ},
        (∀ i : Fin P.p, ∃ τ : Equiv.Perm (Fin (P.h i)), qBlock P q₁ i = qBlock P q₂ i ∘ τ) →
        critBlockSet P hr_d hr_K q₁ ⊆ critBlockSet P hr_d hr_K q₂ := by
      intro q₁ q₂ hτ W hW
      rcases mem_critBlockSet_iff.mp hW with ⟨U, V, hU, hV, rfl⟩
      choose τ hτ_eq using hτ
      refine mem_critBlockSet_iff.mpr ⟨fun i ↦ U i * (τ i).permMatrix ℝ, V,
        fun i ↦ Submonoid.mul_mem _ (hU i) (permMatrix_mem_orthogonalGroup (τ i)), hV, ?_⟩
      congr 2; ext i; rw [hτ_eq i, ← permMatrix_mul_diagonal_mul_transpose (τ i) (qBlock P q₂ i)]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    refine Set.Subset.antisymm (hsub hex_perm) (hsub fun i ↦ ?_)
    obtain ⟨τ, hτ⟩ := hex_perm i
    exact ⟨τ⁻¹, funext fun a ↦ by simpa using (congrFun hτ (τ.symm a)).symm⟩
  · right; push Not at hcnt; obtain ⟨j, hj⟩ := hcnt
    have hdist : ∀ W ∈ critBlockSet P hr_d hr_K q, ∀ W' ∈ critBlockSet P hr_d hr_K q',
        2 ≤ ‖W - W'‖ := by
      intro W hW W' hW'
      rcases mem_critBlockSet_iff.mp hW with ⟨U, V, hU, _, rfl⟩
      rcases mem_critBlockSet_iff.mp hW' with ⟨U', V', hU', _, rfl⟩
      let M := U j * Matrix.diagonal (qBlock P q j) * (U j)ᵀ
      let M' := U' j * Matrix.diagonal (qBlock P q' j) * (U' j)ᵀ
      have hM : M.IsHermitian := orth_conj_diag_isHermitian (U j) _
      have hM' : M'.IsHermitian := orth_conj_diag_isHermitian (U' j) _
      let k := min (negCount (qBlock P q j)) (negCount (qBlock P q' j))
      have hk_lt : k < P.h j := by
        have := negCount_le (qBlock P q j); have := negCount_le (qBlock P q' j); omega
      let idx : Fin (Fintype.card (Fin (P.h j))) :=
        ⟨k, by simpa only [Fintype.card_fin] using hk_lt⟩
      have heig1 : hM.eigenvaluesInc idx = if k < negCount (qBlock P q j) then -1 else 1 :=
        eigenvaluesInc_orthogonal_conj_diagonal_of_pm_one (hU j) (fun a ↦ hq _) hM idx
      have heig2 : hM'.eigenvaluesInc idx = if k < negCount (qBlock P q' j) then -1 else 1 :=
        eigenvaluesInc_orthogonal_conj_diagonal_of_pm_one (hU' j) (fun a ↦ hq' _) hM' idx
      have hdiff_eig : 2 ≤ |hM.eigenvaluesInc idx - hM'.eigenvaluesInc idx| := by
        rw [heig1, heig2]
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · simp only [show ¬ k < negCount (qBlock P q j) by dsimp [k]; omega, ↓reduceIte,
            show k < negCount (qBlock P q' j) by dsimp [k]; omega]; norm_num
        · simp only [show k < negCount (qBlock P q j) by dsimp [k]; omega, ↓reduceIte,
            show ¬ k < negCount (qBlock P q' j) by dsimp [k]; omega]; norm_num
      have hweyl : 2 ≤ ‖M - M'‖ :=
        hdiff_eig.trans ((abs_eigenvaluesInc_sub_le_spectralNorm hM hM' idx).trans
          (Matrix.spectralNorm_le_frobenius_norm (M - M')))
      have hM_sub : M - M' = diagSubBlock P (topLeftBlock hr_d hr_K
          (blkMatrix hr_d hr_K
            (blkDiagonalBlock P fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ) 0 0 V -
           blkMatrix hr_d hr_K
            (blkDiagonalBlock P fun i ↦ U' i * Matrix.diagonal (qBlock P q' i) * (U' i)ᵀ)
            0 0 V')) j j := by
        rw [blkMatrix_sub, topLeftBlock_blkMatrix, diagSubBlock_sub,
          diagSubBlock_blkDiagonalBlock_self, diagSubBlock_blkDiagonalBlock_self]
      rw [hM_sub] at hweyl
      exact hweyl.trans ((norm_diagSubBlock_le P _ j j).trans (norm_topLeftBlock_le hr_d hr_K _))
    refine ⟨Set.eq_empty_of_forall_notMem fun W hW ↦ ?_, hdist⟩
    have h2 := hdist W hW.1 W hW.2; rw [sub_self, norm_zero] at h2; linarith

end Papers.arxiv_2107_07107
