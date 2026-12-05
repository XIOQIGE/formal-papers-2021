module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif, "Eigenvalue
   Bounds for Double Saddle-Point Systems", arXiv:2110.13328, https://arxiv.org/abs/2110.13328.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Core Definitions for Double Saddle-Point Systems

Core block-matrix definitions, Schur complements, exact and approximate block-diagonal
preconditioners, extremal spectral quantities, and characteristic cubic polynomials for
Bradley and Greif's analysis of double saddle-point systems (`arXiv:2110.13328`).

## Main declarations

- Block saddle-point matrices and preconditioners: `saddleK`, `saddleK0`, `saddleK₂`, `saddleKE0`,
  `schur1`, `schur2`, `precondM`, `approxPrecondM`, `HasSpectralEquiv`.
- Extremal eigenvalues and singular values: `minEig`, `maxEig`, `minSing`, `maxSing`.
- Characteristic cubic polynomials and ordered roots: `tripleMat`, `cubicPoly`, `cubicNegRoot`,
  `cubicMidRoot`, `cubicMaxRoot`, `precCubicPoly`, `modelCubicPoly`, `zetaMinus`, `zetaPlusMin`,
  `zetaPlusMax`.
- Polynomials for unpreconditioned and inexact-preconditioned bounds: `unprecPolyP`, `unprecPolyQ`,
  `unprecPolyR`, `unprecZeroPolyP`, `unprecZeroPolyQ`, `unprecZeroPolyR`, `inexactPolyU`,
  `inexactPolyV`, `inexactPolyW`, `inexactPolyUbar`, `inexactPolyUhat`, `inexactPolyUhatBar`,
  `inexactPolyVhat`, `inexactPolyWbar`.

## Source correspondence

Corresponds to `bg22_tech_report.tex` (`arXiv:2110.13328`):
- Section 1 (`\label{eqn:2spdef}`, `\label{eq:sK0}`, `\label{eq:M}`, `\label{eq:S12}`):
  `saddleK`, `saddleK0`, `schur1`, `schur2`, `precondM`, `minEig`, `maxEig`, `minSing`, `maxSing`.
- Section 2 (`\label{cor:cubic-poly}`, `\label{eq:pqr}`, `\label{eq:ptqtrt}`):
  `tripleMat`, `cubicPoly`, `cubicNegRoot`, `cubicMidRoot`, `cubicMaxRoot`,
  `unprecPolyP`, `unprecPolyQ`, `unprecPolyR`, `unprecZeroPolyP`, `unprecZeroPolyQ`,
  `unprecZeroPolyR`.
- Section 3 (`\label{thm:bounds_prec_d0}`, `\label{eqn:cubic_j}`, `\label{thm:bounds_prec}`):
  `precCubicPoly`, `modelCubicPoly`, `zetaMinus`, `zetaPlusMin`, `zetaPlusMax`.
- Section 4 (`\label{eqn:pdtilde}`, `\label{thm:spec_equiv}`, `\label{eq:bound_approx}`,
  `\label{cor:inexact_precon_bounds_de0}`): `approxPrecondM`, `HasSpectralEquiv`,
  `inexactPolyU`, `inexactPolyV`, `inexactPolyW`, `inexactPolyUbar`, `inexactPolyUhat`,
  `inexactPolyUhatBar`, `inexactPolyVhat`, `inexactPolyWbar`.

## Formalization notes

See `README.md#formalization-notes` for notes on Lemma 2 (`\label{lem:inv_times_sum}`) and other
source adjustments.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2110_13328

/-! ### 1. Double Saddle-Point Matrices, Schur Complements, and Preconditioners -/

section BlockDefinitions

variable {ι₁ ι₂ ι₃ R : Type*}

/-- The symmetric double saddle-point matrix
`[[A, Bᵀ, 0], [B, -D, Cᵀ], [0, C, E]]` (`\eqref{eqn:2spdef}`). -/
def saddleK [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  fromBlocks3 A Bᵀ 0 B (-D) Cᵀ 0 C E

/-- Definitional unfolding of `saddleK`. -/
theorem saddleK_def [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    saddleK A B C D E = fromBlocks3 A Bᵀ 0 B (-D) Cᵀ 0 C E := by rfl

/-- The unregularized double saddle-point matrix `K₀` with `D = 0` and `E = 0`
(`\eqref{eq:sK0}`). -/
def saddleK0 [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  saddleK A B C 0 0

/-- Definitional unfolding of `saddleK0`. -/
theorem saddleK0_def [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) : saddleK0 A B C = saddleK A B C 0 0 := by rfl

/-- The leading `2 × 2` saddle-point block `K₂ = [[A, Bᵀ], [B, -D]]` (`\eqref{eqn:partition}`). -/
def saddleK₂ [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  fromBlocks A Bᵀ B (-D)

/-- Definitional unfolding of `saddleK₂`. -/
theorem saddleK₂_def [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    saddleK₂ A B D = fromBlocks A Bᵀ B (-D) := by rfl

/-- The `(E = 0)` double saddle-point matrix `K_{E=0}` used in lower positive bounds. -/
def saddleKE0 [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  saddleK A B C D 0

/-- Definitional unfolding of `saddleKE0`. -/
theorem saddleKE0_def [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) :
    saddleKE0 A B C D = saddleK A B C D 0 := by rfl

@[simp] theorem saddleK_apply₁₁ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i j : ι₁) :
    saddleK A B C D E (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = A i j := by
  rw [saddleK_def, fromBlocks3_apply₁₁]

@[simp] theorem saddleK_apply₁₂ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i : ι₁) (j : ι₂) :
    saddleK A B C D E (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = B j i := by
  rw [saddleK_def, fromBlocks3_apply₁₂, transpose_apply]

@[simp] theorem saddleK_apply₁₃ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i : ι₁) (j : ι₃) :
    saddleK A B C D E (Sum.inl (Sum.inl i)) (Sum.inr j) = 0 := by
  rw [saddleK_def, fromBlocks3_apply₁₃]; rfl

@[simp] theorem saddleK_apply₂₁ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i : ι₂) (j : ι₁) :
    saddleK A B C D E (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = B i j := by
  rw [saddleK_def, fromBlocks3_apply₂₁]

@[simp] theorem saddleK_apply₂₂ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i j : ι₂) :
    saddleK A B C D E (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = -D i j := by
  rw [saddleK_def, fromBlocks3_apply₂₂]; rfl

@[simp] theorem saddleK_apply₂₃ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i : ι₂) (j : ι₃) :
    saddleK A B C D E (Sum.inl (Sum.inr i)) (Sum.inr j) = C j i := by
  rw [saddleK_def, fromBlocks3_apply₂₃, transpose_apply]

@[simp] theorem saddleK_apply₃₁ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i : ι₃) (j : ι₁) :
    saddleK A B C D E (Sum.inr i) (Sum.inl (Sum.inl j)) = 0 := by
  rw [saddleK_def, fromBlocks3_apply₃₁]; rfl

@[simp] theorem saddleK_apply₃₂ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i : ι₃) (j : ι₂) :
    saddleK A B C D E (Sum.inr i) (Sum.inl (Sum.inr j)) = C i j := by
  rw [saddleK_def, fromBlocks3_apply₃₂]

@[simp] theorem saddleK_apply₃₃ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R)
    (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) (i j : ι₃) :
    saddleK A B C D E (Sum.inr i) (Sum.inr j) = E i j := by
  rw [saddleK_def, fromBlocks3_apply₃₃]

/-- `saddleK` is symmetric whenever `A`, `D`, and `E` are symmetric. -/
theorem isSymm_saddleK [Zero R] [Neg R] {A : Matrix ι₁ ι₁ R} {D : Matrix ι₂ ι₂ R}
    {E : Matrix ι₃ ι₃ R} (hA : A.IsSymm) (hD : D.IsSymm) (hE : E.IsSymm)
    (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R) : (saddleK A B C D E).IsSymm := by
  rw [saddleK_def]
  simp only [Matrix.IsSymm, fromBlocks3_transpose, hA.eq, hE.eq, transpose_zero,
    transpose_neg, hD.eq, transpose_transpose]

/-- `saddleK0` is symmetric whenever `A` is symmetric. -/
theorem isSymm_saddleK0 [AddCommGroup R] {A : Matrix ι₁ ι₁ R}
    (hA : A.IsSymm) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R) : (saddleK0 A B C).IsSymm :=
  isSymm_saddleK hA isSymm_zero isSymm_zero B C

/-- `saddleK₂` is symmetric whenever `A` and `D` are symmetric. -/
theorem isSymm_saddleK₂ [Neg R] {A : Matrix ι₁ ι₁ R} {D : Matrix ι₂ ι₂ R}
    (hA : A.IsSymm) (hD : D.IsSymm) (B : Matrix ι₂ ι₁ R) : (saddleK₂ A B D).IsSymm := by
  rw [saddleK₂_def]
  exact IsSymm.fromBlocks hA rfl
    (by simpa [Matrix.IsSymm, transpose_neg] using congrArg (-·) hD.eq)

/-- `saddleK` decomposed as a `2 × 2` block matrix around `saddleK₂` (`\eqref{eqn:partition}`). -/
theorem saddleK_eq_fromBlocks_saddleK₂ [Zero R] [Neg R] (A : Matrix ι₁ ι₁ R)
    (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    saddleK A B C D E =
      fromBlocks (saddleK₂ A B D) (fromRows (0 : Matrix ι₁ ι₃ R) Cᵀ)
        (fromCols (0 : Matrix ι₃ ι₁ R) C) E := by
  rw [saddleK_def, saddleK₂_def, fromBlocks3_def]

/-- Block matrix-vector product of `saddleK` with `vec3 x y z`. -/
theorem saddleK_mulVec_vec3 [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Ring R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R)
    (E : Matrix ι₃ ι₃ R) (x : ι₁ → R) (y : ι₂ → R) (z : ι₃ → R) :
    saddleK A B C D E *ᵥ vec3 x y z =
      vec3 (A *ᵥ x + Bᵀ *ᵥ y) (B *ᵥ x - D *ᵥ y + Cᵀ *ᵥ z) (C *ᵥ y + E *ᵥ z) := by
  rw [saddleK_def, fromBlocks3_mulVec_vec3, zero_mulVec, zero_mulVec, add_zero, zero_add,
    neg_mulVec, sub_eq_add_neg]

/-- Quadratic form of `saddleK` (`\eqref{eqn:vtkv}`). -/
theorem dotProduct_vec3_saddleK_mulVec_vec3 [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [CommRing R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R) (D : Matrix ι₂ ι₂ R)
    (E : Matrix ι₃ ι₃ R) (x : ι₁ → R) (y : ι₂ → R) (z : ι₃ → R) :
    vec3 x y z ⬝ᵥ (saddleK A B C D E *ᵥ vec3 x y z) =
      x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (D *ᵥ y) + z ⬝ᵥ (E *ᵥ z) +
        2 * (x ⬝ᵥ (Bᵀ *ᵥ y)) + 2 * (y ⬝ᵥ (Cᵀ *ᵥ z)) := by
  rw [saddleK_mulVec_vec3, dotProduct_vec3, dotProduct_add, dotProduct_add, dotProduct_sub,
    dotProduct_add]
  have hxy : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Bᵀ *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hyz : z ⬝ᵥ (C *ᵥ y) = y ⬝ᵥ (Cᵀ *ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [hxy, hyz]
  ring

section SchurAndPrecond

/-- First Schur complement `S₁ = D + B * A⁻¹ * Bᵀ` (`\eqref{eq:S12}`). -/
noncomputable def schur1 [Fintype ι₁] [DecidableEq ι₁] [CommRing R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    Matrix ι₂ ι₂ R :=
  D + B * A⁻¹ * Bᵀ

/-- Definitional unfolding of `schur1`. -/
theorem schur1_def [Fintype ι₁] [DecidableEq ι₁] [CommRing R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (D : Matrix ι₂ ι₂ R) :
    schur1 A B D = D + B * A⁻¹ * Bᵀ := by rfl

@[simp] theorem schur1_zero [Fintype ι₁] [DecidableEq ι₁] [CommRing R]
    (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) :
    schur1 A B 0 = schurComplement1 A B := by
  rw [schur1_def, zero_add, schurComplement1_def]

section SecondSchur

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [CommRing R]

/-- Second Schur complement `S₂ = E + C * S₁⁻¹ * Cᵀ` (`\eqref{eq:S12}`). -/
noncomputable def schur2 (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) : Matrix ι₃ ι₃ R :=
  E + C * (schur1 A B D)⁻¹ * Cᵀ

/-- Definitional unfolding of `schur2`. -/
theorem schur2_def (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    schur2 A B C D E = E + C * (schur1 A B D)⁻¹ * Cᵀ := by rfl

/-- Exact block-diagonal preconditioner `M = diag(A, S₁, S₂)` (`\eqref{eq:M}`). -/
noncomputable def precondM (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  fromBlocks3 A 0 0 0 (schur1 A B D) 0 0 0 (schur2 A B C D E)

/-- Definitional unfolding of `precondM`. -/
theorem precondM_def (A : Matrix ι₁ ι₁ R) (B : Matrix ι₂ ι₁ R) (C : Matrix ι₃ ι₂ R)
    (D : Matrix ι₂ ι₂ R) (E : Matrix ι₃ ι₃ R) :
    precondM A B C D E = fromBlocks3 A 0 0 0 (schur1 A B D) 0 0 0 (schur2 A B C D E) := by rfl

end SecondSchur

/-- Approximate block-diagonal preconditioner `M̃ = diag(Ã, S̃₁, S̃₂)` (`\eqref{eqn:pdtilde}`). -/
def approxPrecondM [Zero R] (Atilde : Matrix ι₁ ι₁ R) (S1tilde : Matrix ι₂ ι₂ R)
    (S2tilde : Matrix ι₃ ι₃ R) : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  fromBlocks3 Atilde 0 0 0 S1tilde 0 0 0 S2tilde

/-- Definitional unfolding of `approxPrecondM`. -/
theorem approxPrecondM_def [Zero R] (Atilde : Matrix ι₁ ι₁ R) (S1tilde : Matrix ι₂ ι₂ R)
    (S2tilde : Matrix ι₃ ι₃ R) :
    approxPrecondM Atilde S1tilde S2tilde = fromBlocks3 Atilde 0 0 0 S1tilde 0 0 0 S2tilde := by
  rfl

end SchurAndPrecond

section RealSchurProperties

section Schur1Props

variable [Fintype ι₁] [DecidableEq ι₁]

/-- `schur1 A B D` is symmetric when `A` and `D` are symmetric. -/
theorem isSymm_schur1 {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    (hA : A.IsSymm) (hD : D.IsSymm) (B : Matrix ι₂ ι₁ ℝ) : (schur1 A B D).IsSymm := by
  rw [schur1_def, Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hA.eq, hD.eq, Matrix.mul_assoc]

/-- `schur1 A B D` is positive semidefinite when `A.PosDef` and `D.PosSemidef`. -/
theorem posSemidef_schur1 [Finite ι₂] {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) (B : Matrix ι₂ ι₁ ℝ) : (schur1 A B D).PosSemidef := by
  rw [schur1_def]
  have hB : (B * A⁻¹ * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hA.inv.posSemidef.mul_mul_conjTranspose_same B
  exact hD.add hB

/-- `schur1 A B D` is positive definite when `A.PosDef`, `D.PosSemidef`, and `B.HasFullRowRank`. -/
theorem posDef_schur1_of_hasFullRowRank [Finite ι₂] {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) {B : Matrix ι₂ ι₁ ℝ} (hB : B.HasFullRowRank) :
    (schur1 A B D).PosDef :=
  Matrix.PosDef.posSemidef_add hD (hB.posDef_mul_inv_mul_transpose hA)

end Schur1Props

section Schur2Props

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- `schur2 A B C D E` is symmetric when `A`, `D`, and `E` are symmetric. -/
theorem isSymm_schur2 {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}
    (hA : A.IsSymm) (hD : D.IsSymm) (hE : E.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) : (schur2 A B C D E).IsSymm := by
  rw [schur2_def, Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, (isSymm_schur1 hA hD B).eq, hE.eq,
    Matrix.mul_assoc]

/-- `schur2 A B C D E` is positive semidefinite when `S₁.PosDef` and `E.PosSemidef`. -/
theorem posSemidef_schur2 [Finite ι₃] {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ}
    {B : Matrix ι₂ ι₁ ℝ} (hS₁ : (schur1 A B D).PosDef) (hE : E.PosSemidef)
    (C : Matrix ι₃ ι₂ ℝ) : (schur2 A B C D E).PosSemidef := by
  rw [schur2_def]
  have hC : (C * (schur1 A B D)⁻¹ * Cᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hS₁.inv.posSemidef.mul_mul_conjTranspose_same C
  exact hE.add hC

/-- `schur2 A B C D E` is positive definite when `S₁.PosDef`, `E.PosSemidef`,
and `C.HasFullRowRank`. -/
theorem posDef_schur2_of_hasFullRowRank [Finite ι₃] {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    {E : Matrix ι₃ ι₃ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    (hS₁ : (schur1 A B D).PosDef) (hE : E.PosSemidef) (hC : C.HasFullRowRank) :
    (schur2 A B C D E).PosDef :=
  Matrix.PosDef.posSemidef_add hE (hC.posDef_mul_inv_mul_transpose hS₁)

/-- `precondM` is positive definite when `A`, `schur1`, and `schur2` are positive definite. -/
theorem posDef_precondM {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₁ ℝ} {C : Matrix ι₃ ι₂ ℝ}
    {D : Matrix ι₂ ι₂ ℝ} {E : Matrix ι₃ ι₃ ℝ} (hA : A.PosDef)
    (hS₁ : (schur1 A B D).PosDef) (hS₂ : (schur2 A B C D E).PosDef) :
    (precondM A B C D E).PosDef := by
  rw [precondM_def, fromBlocks3_def, fromRows_zero, fromCols_zero,
    PosDef.fromBlocks_diagonal_iff, PosDef.fromBlocks_diagonal_iff]
  exact ⟨⟨hA, hS₁⟩, hS₂⟩

end Schur2Props

/-- `approxPrecondM` is positive definite when `Atilde`, `S1tilde`, and `S2tilde` are. -/
theorem posDef_approxPrecondM {Atilde : Matrix ι₁ ι₁ ℝ} {S1tilde : Matrix ι₂ ι₂ ℝ}
    {S2tilde : Matrix ι₃ ι₃ ℝ} (hA : Atilde.PosDef) (hS₁ : S1tilde.PosDef) (hS₂ : S2tilde.PosDef) :
    (approxPrecondM Atilde S1tilde S2tilde).PosDef := by
  rw [approxPrecondM_def, fromBlocks3_def, fromRows_zero, fromCols_zero,
    PosDef.fromBlocks_diagonal_iff, PosDef.fromBlocks_diagonal_iff]
  exact ⟨⟨hA, hS₁⟩, hS₂⟩

section SpectralEquiv

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

/-- Spectral equivalence assumption (`Assumption 5`, `\label{thm:spec_equiv}`). -/
def HasSpectralEquiv
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₁ ℝ) (C : Matrix ι₃ ι₂ ℝ)
    (D : Matrix ι₂ ι₂ ℝ) (E : Matrix ι₃ ι₃ ℝ)
    (Atilde : Matrix ι₁ ι₁ ℝ) (S1tilde : Matrix ι₂ ι₂ ℝ) (S2tilde : Matrix ι₃ ι₃ ℝ)
    (α₀ β₀ α₁ β₁ α₂ β₂ : ℝ) : Prop :=
  0 < α₀ ∧ α₀ ≤ 1 ∧ 1 ≤ β₀ ∧
  0 < α₁ ∧ α₁ ≤ 1 ∧ 1 ≤ β₁ ∧
  0 < α₂ ∧ α₂ ≤ 1 ∧ 1 ≤ β₂ ∧
  Atilde.PosDef ∧ S1tilde.PosDef ∧ S2tilde.PosDef ∧
  spectrum ℝ (Atilde⁻¹ * A) ⊆ Set.Icc α₀ β₀ ∧
  spectrum ℝ (S1tilde⁻¹ * schur1 A B D) ⊆ Set.Icc α₁ β₁ ∧
  spectrum ℝ (S2tilde⁻¹ * schur2 A B C D E) ⊆ Set.Icc α₂ β₂

/-- Definitional unfolding of `HasSpectralEquiv`. -/
theorem hasSpectralEquiv_def
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₁ ℝ) (C : Matrix ι₃ ι₂ ℝ)
    (D : Matrix ι₂ ι₂ ℝ) (E : Matrix ι₃ ι₃ ℝ)
    (Atilde : Matrix ι₁ ι₁ ℝ) (S1tilde : Matrix ι₂ ι₂ ℝ) (S2tilde : Matrix ι₃ ι₃ ℝ)
    (α₀ β₀ α₁ β₁ α₂ β₂ : ℝ) :
    HasSpectralEquiv A B C D E Atilde S1tilde S2tilde α₀ β₀ α₁ β₁ α₂ β₂ ↔
      0 < α₀ ∧ α₀ ≤ 1 ∧ 1 ≤ β₀ ∧
      0 < α₁ ∧ α₁ ≤ 1 ∧ 1 ≤ β₁ ∧
      0 < α₂ ∧ α₂ ≤ 1 ∧ 1 ≤ β₂ ∧
      Atilde.PosDef ∧ S1tilde.PosDef ∧ S2tilde.PosDef ∧
      spectrum ℝ (Atilde⁻¹ * A) ⊆ Set.Icc α₀ β₀ ∧
      spectrum ℝ (S1tilde⁻¹ * schur1 A B D) ⊆ Set.Icc α₁ β₁ ∧
      spectrum ℝ (S2tilde⁻¹ * schur2 A B C D E) ⊆ Set.Icc α₂ β₂ := by rfl

end SpectralEquiv

end RealSchurProperties

end BlockDefinitions

/-! ### 2. Extremal Eigenvalues and Singular Values of Matrix Blocks -/

section BlockExtrema

section EigExtrema

variable {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]

/-- Smallest eigenvalue `μ_min^A` of a real symmetric matrix `A`. -/
noncomputable def minEig {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) : ℝ :=
  (isHermitian_iff_isSymm.mpr hA).minEigenvalue

/-- Largest eigenvalue `μ_max^A` of a real symmetric matrix `A`. -/
noncomputable def maxEig {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) : ℝ :=
  (isHermitian_iff_isSymm.mpr hA).maxEigenvalue

/-- Definitional unfolding of `minEig`. -/
theorem minEig_def {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) :
    minEig hA = (isHermitian_iff_isSymm.mpr hA).minEigenvalue := by rfl

/-- Definitional unfolding of `maxEig`. -/
theorem maxEig_def {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) :
    maxEig hA = (isHermitian_iff_isSymm.mpr hA).maxEigenvalue := by rfl

/-- For any real symmetric matrix `A`, `0 = minEig` when `A = 0`. -/
@[simp] theorem minEig_zero :
    minEig (isSymm_zero : (0 : Matrix ι₁ ι₁ ℝ).IsSymm) = 0 := by
  rw [minEig_def]
  exact IsHermitian.minEigenvalue_zero

/-- For any real symmetric matrix `A`, `0 = maxEig` when `A = 0`. -/
@[simp] theorem maxEig_zero :
    maxEig (isSymm_zero : (0 : Matrix ι₁ ι₁ ℝ).IsSymm) = 0 := by
  rw [maxEig_def]
  exact IsHermitian.maxEigenvalue_zero

end EigExtrema

section SingExtrema

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]

/-- Smallest singular value `σ_min^B` (at index `card ι₂ - 1`) of `B : Matrix ι₂ ι₁ ℝ`. -/
noncomputable def minSing (B : Matrix ι₂ ι₁ ℝ) : ℝ :=
  B.singularValue (Fintype.card ι₂ - 1)

/-- Largest singular value `σ_max^B` (at index `0`) of `B : Matrix ι₂ ι₁ ℝ`. -/
noncomputable def maxSing (B : Matrix ι₂ ι₁ ℝ) : ℝ :=
  B.singularValue 0

/-- Definitional unfolding of `minSing`. -/
theorem minSing_def (B : Matrix ι₂ ι₁ ℝ) :
    minSing B = B.singularValue (Fintype.card ι₂ - 1) := by rfl

/-- Definitional unfolding of `maxSing`. -/
theorem maxSing_def (B : Matrix ι₂ ι₁ ℝ) :
    maxSing B = B.singularValue 0 := by rfl

theorem minSing_nonneg (B : Matrix ι₂ ι₁ ℝ) : 0 ≤ minSing B :=
  B.singularValue_nonneg _

theorem maxSing_nonneg (B : Matrix ι₂ ι₁ ℝ) : 0 ≤ maxSing B :=
  B.singularValue_nonneg 0

theorem minSing_le_maxSing (B : Matrix ι₂ ι₁ ℝ) : minSing B ≤ maxSing B :=
  B.singularValue_antitone (Nat.zero_le _)

end SingExtrema

end BlockExtrema

/-! ### 3. Characteristic Cubic Polynomials and Ordered Roots -/

section CubicPolynomials

/-- The symmetric `3 × 3` matrix `P = [[a, b, 0], [b, -d, c], [0, c, e]]` from Corollary 1. -/
def tripleMat (a b c d e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => b
    | 1, 1 => -d
    | 1, 2 => c
    | 2, 1 => c
    | 2, 2 => e
    | _, _ => 0

@[simp] theorem tripleMat_apply (a b c d e : ℝ) (i j : Fin 3) :
    tripleMat a b c d e i j = match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => b
      | 1, 1 => -d
      | 1, 2 => c
      | 2, 1 => c
      | 2, 2 => e
      | _, _ => 0 := by rfl

/-- `tripleMat a b c d e` is symmetric. -/
theorem tripleMat_isSymm (a b c d e : ℝ) : (tripleMat a b c d e).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The cubic polynomial of Corollary 1 (`\label{cor:cubic-poly}`). -/
noncomputable def cubicPoly (a b c d e : ℝ) : ℝ[X] :=
  X ^ 3 + C (d - a - e) * X ^ 2 + C (a * e - a * d - d * e - b ^ 2 - c ^ 2) * X +
    C (a * d * e + a * c ^ 2 + b ^ 2 * e)

/-- Definitional unfolding of `cubicPoly`. -/
theorem cubicPoly_def (a b c d e : ℝ) :
    cubicPoly a b c d e =
      X ^ 3 + C (d - a - e) * X ^ 2 + C (a * e - a * d - d * e - b ^ 2 - c ^ 2) * X +
        C (a * d * e + a * c ^ 2 + b ^ 2 * e) := by rfl

@[simp] theorem cubicPoly_eval (a b c d e x : ℝ) :
    (cubicPoly a b c d e).eval x =
      x ^ 3 + (d - a - e) * x ^ 2 + (a * e - a * d - d * e - b ^ 2 - c ^ 2) * x +
        (a * d * e + a * c ^ 2 + b ^ 2 * e) := by
  rw [cubicPoly_def]
  simp [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- The characteristic polynomial of `tripleMat a b c d e` equals `cubicPoly a b c d e`. -/
theorem charpoly_tripleMat (a b c d e : ℝ) :
    (tripleMat a b c d e).charpoly = cubicPoly a b c d e := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_three, cubicPoly_eval]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, tripleMat_apply,
    Fin.isValue]
  norm_num
  ring

/-- The smallest root (negative root) of `cubicPoly a b c d e`. -/
noncomputable def cubicNegRoot (a b c d e : ℝ) : ℝ :=
  (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)).eigenvaluesInc 0

/-- The middle root (`p^+_min`) of `cubicPoly a b c d e`. -/
noncomputable def cubicMidRoot (a b c d e : ℝ) : ℝ :=
  (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)).eigenvaluesInc 1

/-- The largest root (`p^+_max`) of `cubicPoly a b c d e`. -/
noncomputable def cubicMaxRoot (a b c d e : ℝ) : ℝ :=
  (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)).eigenvaluesInc 2

/-- Definitional unfolding of `cubicNegRoot`. -/
theorem cubicNegRoot_def (a b c d e : ℝ) :
    cubicNegRoot a b c d e =
      (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)).eigenvaluesInc 0 := by rfl

/-- Definitional unfolding of `cubicMidRoot`. -/
theorem cubicMidRoot_def (a b c d e : ℝ) :
    cubicMidRoot a b c d e =
      (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)).eigenvaluesInc 1 := by rfl

/-- Definitional unfolding of `cubicMaxRoot`. -/
theorem cubicMaxRoot_def (a b c d e : ℝ) :
    cubicMaxRoot a b c d e =
      (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)).eigenvaluesInc 2 := by rfl

/-- Ordering of the three real roots `cubicNegRoot ≤ cubicMidRoot ≤ cubicMaxRoot`. -/
theorem cubicNegRoot_le_cubicMidRoot (a b c d e : ℝ) :
    cubicNegRoot a b c d e ≤ cubicMidRoot a b c d e :=
  (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)).eigenvaluesInc_mono (by decide)

theorem cubicMidRoot_le_cubicMaxRoot (a b c d e : ℝ) :
    cubicMidRoot a b c d e ≤ cubicMaxRoot a b c d e :=
  (isHermitian_iff_isSymm.mpr (tripleMat_isSymm a b c d e)).eigenvaluesInc_mono (by decide)

/-- The cubic polynomial `λ³ - (2 - δ)λ² - 2δλ + 1` in Theorem 3 (`\eqref{eqn:cubic_j}`). -/
noncomputable def precCubicPoly (δ : ℝ) : ℝ[X] :=
  X ^ 3 - C (2 - δ) * X ^ 2 - C (2 * δ) * X + 1

/-- Definitional unfolding of `precCubicPoly`. -/
theorem precCubicPoly_def (δ : ℝ) :
    precCubicPoly δ = X ^ 3 - C (2 - δ) * X ^ 2 - C (2 * δ) * X + 1 := by rfl

@[simp] theorem precCubicPoly_eval (δ x : ℝ) :
    (precCubicPoly δ).eval x = x ^ 3 - (2 - δ) * x ^ 2 - 2 * δ * x + 1 := by
  rw [precCubicPoly_def]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]

/-- The model cubic polynomial `λ³ - λ² - 2λ + 1` of Section 3 (`\label{thm:bounds_prec}`). -/
noncomputable def modelCubicPoly : ℝ[X] :=
  cubicPoly 1 1 1 0 0

/-- Definitional unfolding of `modelCubicPoly`. -/
theorem modelCubicPoly_def : modelCubicPoly = cubicPoly 1 1 1 0 0 := by rfl

@[simp] theorem modelCubicPoly_eval (x : ℝ) :
    modelCubicPoly.eval x = x ^ 3 - x ^ 2 - 2 * x + 1 := by
  rw [modelCubicPoly_def, cubicPoly_eval]; ring

theorem modelCubicPoly_eq : modelCubicPoly = X ^ 3 - X ^ 2 - C 2 * X + 1 := by
  apply Polynomial.funext; intro x
  rw [modelCubicPoly_eval]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]

/-- Negative root `ζ⁻` of `λ³ - λ² - 2λ + 1`. -/
noncomputable def zetaMinus : ℝ := cubicNegRoot 1 1 1 0 0

/-- Smallest positive root `ζ^+_min` of `λ³ - λ² - 2λ + 1`. -/
noncomputable def zetaPlusMin : ℝ := cubicMidRoot 1 1 1 0 0

/-- Largest positive root `ζ^+_max` of `λ³ - λ² - 2λ + 1`. -/
noncomputable def zetaPlusMax : ℝ := cubicMaxRoot 1 1 1 0 0

theorem zetaMinus_def : zetaMinus = cubicNegRoot 1 1 1 0 0 := by rfl
theorem zetaPlusMin_def : zetaPlusMin = cubicMidRoot 1 1 1 0 0 := by rfl
theorem zetaPlusMax_def : zetaPlusMax = cubicMaxRoot 1 1 1 0 0 := by rfl

section PaperPolynomials

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃]

/-- The cubic polynomial `p(λ)` of Eq. `(10a)` (`\eqref{eq:p}`). -/
noncomputable def unprecPolyP [Nonempty ι₂] {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm)
    (B : Matrix ι₂ ι₁ ℝ) (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ} (hD : D.IsSymm) : ℝ[X] :=
  cubicPoly (minEig hA) (maxSing B) (minSing C) (maxEig hD) 0

/-- The cubic polynomial `p̂(λ)` of Eq. `(16a)` (`\eqref{eq:pt}`). -/
noncomputable def unprecZeroPolyP {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) : ℝ[X] :=
  cubicPoly (minEig hA) (maxSing B) (minSing C) 0 0

/-- The cubic polynomial `q̂(λ)` of Eq. `(16b)` (`\eqref{eq:qt}`). -/
noncomputable def unprecZeroPolyQ {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) : ℝ[X] :=
  cubicPoly (maxEig hA) (maxSing B) (maxSing C) 0 0

/-- The cubic polynomial `r̂(λ)` of Eq. `(16c)` (`\eqref{eq:rt}`). -/
noncomputable def unprecZeroPolyR {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) : ℝ[X] :=
  cubicPoly (minEig hA) (maxSing B) (maxSing C) 0 0

theorem unprecPolyP_def [Nonempty ι₂] {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ} (hD : D.IsSymm) :
    unprecPolyP hA B C hD =
      cubicPoly (minEig hA) (maxSing B) (minSing C) (maxEig hD) 0 := by rfl

theorem unprecZeroPolyP_def {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) :
    unprecZeroPolyP hA B C = cubicPoly (minEig hA) (maxSing B) (minSing C) 0 0 := by rfl

theorem unprecZeroPolyQ_def {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) :
    unprecZeroPolyQ hA B C = cubicPoly (maxEig hA) (maxSing B) (maxSing C) 0 0 := by rfl

theorem unprecZeroPolyR_def {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) :
    unprecZeroPolyR hA B C = cubicPoly (minEig hA) (maxSing B) (maxSing C) 0 0 := by rfl

section FullBlockPolys

variable [Nonempty ι₂] [DecidableEq ι₃] [Nonempty ι₃]

/-- The cubic polynomial `q(λ)` of Eq. `(10b)` (`\eqref{eq:q}`). -/
noncomputable def unprecPolyQ {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ} (hD : D.IsSymm)
    {E : Matrix ι₃ ι₃ ℝ} (hE : E.IsSymm) : ℝ[X] :=
  cubicPoly (maxEig hA) (maxSing B) (maxSing C) (minEig hD) (maxEig hE)

/-- The cubic polynomial `r(λ)` of Eq. `(10c)` (`\eqref{eq:r}`). -/
noncomputable def unprecPolyR {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ} (hD : D.IsSymm)
    {E : Matrix ι₃ ι₃ ℝ} (hE : E.IsSymm) : ℝ[X] :=
  cubicPoly (minEig hA) (maxSing B) (maxSing C) (maxEig hD) (minEig hE)

theorem unprecPolyQ_def {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ} (hD : D.IsSymm)
    {E : Matrix ι₃ ι₃ ℝ} (hE : E.IsSymm) :
    unprecPolyQ hA B C hD hE =
      cubicPoly (maxEig hA) (maxSing B) (maxSing C) (minEig hD) (maxEig hE) := by rfl

theorem unprecPolyR_def {A : Matrix ι₁ ι₁ ℝ} (hA : A.IsSymm) (B : Matrix ι₂ ι₁ ℝ)
    (C : Matrix ι₃ ι₂ ℝ) {D : Matrix ι₂ ι₂ ℝ} (hD : D.IsSymm)
    {E : Matrix ι₃ ι₃ ℝ} (hE : E.IsSymm) :
    unprecPolyR hA B C hD hE =
      cubicPoly (minEig hA) (maxSing B) (maxSing C) (maxEig hD) (minEig hE) := by rfl

end FullBlockPolys

end PaperPolynomials

section InexactPolynomials

/-- The cubic polynomial `u(λ)` of Section 4 (`(31a)`). -/
noncomputable def inexactPolyU (α₀ β₀ α₁ β₁ α₂ ηE : ℝ) : ℝ[X] :=
  cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂ / (1 + ηE))) β₁ 0

/-- The cubic polynomial `v(λ)` of Section 4 (`(31b)`). -/
noncomputable def inexactPolyV (β₀ β₁ β₂ : ℝ) : ℝ[X] :=
  cubicPoly β₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 β₂

/-- The cubic polynomial `w(λ)` of Section 4 (`(31c)`). -/
noncomputable def inexactPolyW (α₀ β₀ β₁ β₂ : ℝ) : ℝ[X] :=
  cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) β₁ 0

/-- The cubic polynomial `ū(λ)` (`D = 0`) of Section 4 (`(33a)`). -/
noncomputable def inexactPolyUbar (α₀ β₀ α₁ β₁ α₂ ηE : ℝ) : ℝ[X] :=
  cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂ / (1 + ηE))) 0 0

/-- The cubic polynomial `û(λ)` (`E = 0`) of Section 4 (`(33b)`). -/
noncomputable def inexactPolyUhat (α₀ β₀ α₁ β₁ α₂ : ℝ) : ℝ[X] :=
  cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂)) β₁ 0

/-- The cubic polynomial `û̄(λ)` (`D = E = 0`) of Section 4 (`(33c)`). -/
noncomputable def inexactPolyUhatBar (α₀ β₀ α₁ β₁ α₂ : ℝ) : ℝ[X] :=
  cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂)) 0 0

/-- The cubic polynomial `v̂(λ)` (`E = 0`) of Section 4 (`(33d)`). -/
noncomputable def inexactPolyVhat (β₀ β₁ β₂ : ℝ) : ℝ[X] :=
  cubicPoly β₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 0

/-- The cubic polynomial `w̄(λ)` (`D = 0`) of Section 4 (`(33e)`). -/
noncomputable def inexactPolyWbar (α₀ β₀ β₁ β₂ : ℝ) : ℝ[X] :=
  cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 0

theorem inexactPolyU_def (α₀ β₀ α₁ β₁ α₂ ηE : ℝ) :
    inexactPolyU α₀ β₀ α₁ β₁ α₂ ηE =
      cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂ / (1 + ηE))) β₁ 0 := by rfl

theorem inexactPolyV_def (β₀ β₁ β₂ : ℝ) :
    inexactPolyV β₀ β₁ β₂ =
      cubicPoly β₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 β₂ := by rfl

theorem inexactPolyW_def (α₀ β₀ β₁ β₂ : ℝ) :
    inexactPolyW α₀ β₀ β₁ β₂ =
      cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) β₁ 0 := by rfl

theorem inexactPolyUbar_def (α₀ β₀ α₁ β₁ α₂ ηE : ℝ) :
    inexactPolyUbar α₀ β₀ α₁ β₁ α₂ ηE =
      cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂ / (1 + ηE))) 0 0 := by rfl

theorem inexactPolyUhat_def (α₀ β₀ α₁ β₁ α₂ : ℝ) :
    inexactPolyUhat α₀ β₀ α₁ β₁ α₂ =
      cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂)) β₁ 0 := by rfl

theorem inexactPolyUhatBar_def (α₀ β₀ α₁ β₁ α₂ : ℝ) :
    inexactPolyUhatBar α₀ β₀ α₁ β₁ α₂ =
      cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (α₁ * α₂)) 0 0 := by rfl

theorem inexactPolyVhat_def (β₀ β₁ β₂ : ℝ) :
    inexactPolyVhat β₀ β₁ β₂ =
      cubicPoly β₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 0 := by rfl

theorem inexactPolyWbar_def (α₀ β₀ β₁ β₂ : ℝ) :
    inexactPolyWbar α₀ β₀ β₁ β₂ =
      cubicPoly α₀ (Real.sqrt (β₀ * β₁)) (Real.sqrt (β₁ * β₂)) 0 0 := by rfl

end InexactPolynomials

end CubicPolynomials

end Papers.arxiv_2110_13328
