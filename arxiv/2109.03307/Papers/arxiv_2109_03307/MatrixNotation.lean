module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic

/-!
# Multilinear, Diagonal, and Hadamard Operators

This module formalizes Section II (`\label{Sec.Notations}`) of Rafal Wisniewski and Manuela L.
Bujorianu, *Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
the constant-ones vector `onesVec`, the Hadamard product `hadamardProd`, the square-matrix
diagonal `matrixDiag`, and the multilinear `(2,1)`, `(2,2)`, and `(2,3)` tensor contractions and
first-slot diagonal `diag3_1`.

## Main declarations

* `Papers.«arxiv-2109.03307».onesVec`, `Papers.«arxiv-2109.03307».hadamardProd`,
  `Papers.«arxiv-2109.03307».matrixDiag`, `Papers.«arxiv-2109.03307».matrixTensor21`,
  `Papers.«arxiv-2109.03307».tensorContract22`, `Papers.«arxiv-2109.03307».tensorContract23`,
  `Papers.«arxiv-2109.03307».diag3_1`

## Source correspondence

* `\label{Sec.Notations}` — `onesVec`, `hadamardProd`, `matrixDiag`, `matrixTensor21`,
  `matrixTensor21_eq_mul`, `tensorContract22`, `tensorContract23`, `diag3_1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_03307

/-! ### Section II: Multilinear, diagonal, and Hadamard operators -/

/-- The vector of all ones on an index type `U`. -/
def onesVec (U : Type*) : U → ℝ := fun _ ↦ 1
theorem onesVec_def (U : Type*) : onesVec U = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem onesVec_apply (U : Type*) (u : U) : onesVec U u = 1 := by rfl
theorem onesVec_nonneg (U : Type*) : 0 ≤ onesVec U := fun _ ↦ zero_le_one

section VectorAndDiagOps

variable {U : Type*}

/-- Entrywise (Hadamard) product `(v ∘ w)(i) = v(i) w(i)` of two real vectors on `U`. -/
def hadamardProd (v w : U → ℝ) : U → ℝ := fun i ↦ v i * w i
theorem hadamardProd_def (v w : U → ℝ) : hadamardProd v w = fun i ↦ v i * w i := by rfl
@[simp, grind =]
theorem hadamardProd_apply (v w : U → ℝ) (i : U) : hadamardProd v w i = v i * w i := by rfl
theorem hadamardProd_comm (v w : U → ℝ) : hadamardProd v w = hadamardProd w v := by
  ext i; exact mul_comm (v i) (w i)
theorem hadamardProd_assoc (u v w : U → ℝ) :
    hadamardProd (hadamardProd u v) w = hadamardProd u (hadamardProd v w) := by
  ext i; exact mul_assoc (u i) (v i) (w i)
theorem hadamardProd_add (u v w : U → ℝ) :
    hadamardProd u (v + w) = hadamardProd u v + hadamardProd u w := by
  ext i; exact mul_add (u i) (v i) (w i)
theorem add_hadamardProd (u v w : U → ℝ) :
    hadamardProd (u + v) w = hadamardProd u w + hadamardProd v w := by
  ext i; exact add_mul (u i) (v i) (w i)
theorem hadamardProd_smul (c : ℝ) (v w : U → ℝ) :
    hadamardProd v (c • w) = c • hadamardProd v w := by
  ext i; simp only [hadamardProd_apply, Pi.smul_apply, smul_eq_mul]; ring
@[simp, grind =] theorem hadamardProd_onesVec (v : U → ℝ) : hadamardProd v (onesVec U) = v := by
  ext i; simp
@[simp, grind =] theorem onesVec_hadamardProd (v : U → ℝ) : hadamardProd (onesVec U) v = v := by
  ext i; simp
theorem hadamardProd_nonneg {v w : U → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ hadamardProd v w :=
  fun i ↦ mul_nonneg (hv i) (hw i)
theorem hadamardProd_mono_left {u v w : U → ℝ} (huv : u ≤ v) (hw : 0 ≤ w) :
    hadamardProd u w ≤ hadamardProd v w := fun i ↦ mul_le_mul_of_nonneg_right (huv i) (hw i)
theorem hadamardProd_mono_right {u v w : U → ℝ} (hu : 0 ≤ u) (hvw : v ≤ w) :
    hadamardProd u v ≤ hadamardProd u w := fun i ↦ mul_le_mul_of_nonneg_left (hvw i) (hu i)

/-- First diagonal operator `diag₁(A)(i) = A(i, i)` extracting the diagonal of a square matrix. -/
def matrixDiag (A : Matrix U U ℝ) : U → ℝ := fun i ↦ A i i
theorem matrixDiag_def (A : Matrix U U ℝ) : matrixDiag A = fun i ↦ A i i := by rfl
@[simp, grind =]
theorem matrixDiag_apply (A : Matrix U U ℝ) (i : U) : matrixDiag A i = A i i := by rfl
theorem matrixDiag_add (A B : Matrix U U ℝ) :
    matrixDiag (A + B) = matrixDiag A + matrixDiag B := by rfl
theorem matrixDiag_smul (c : ℝ) (A : Matrix U U ℝ) : matrixDiag (c • A) = c • matrixDiag A := by rfl
@[simp, grind =]
theorem matrixDiag_one [DecidableEq U] : matrixDiag (1 : Matrix U U ℝ) = onesVec U := by ext i; simp

end VectorAndDiagOps

/-- The `(2, 1)`-contraction `A ⊗_{(2,1)} B` of two matrices (`\label{Sec.Notations}`). -/
def matrixTensor21 {I J K : Type*} [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    Matrix I K ℝ := Matrix.of fun i k ↦ ∑ γ : J, A i γ * B γ k
theorem matrixTensor21_def {I J K : Type*} [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    matrixTensor21 A B = Matrix.of fun i k ↦ ∑ γ : J, A i γ * B γ k := by rfl
@[simp, grind =] theorem matrixTensor21_apply {I J K : Type*} [Fintype J]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K) :
    matrixTensor21 A B i k = ∑ γ : J, A i γ * B γ k := by rfl
/-- For standard matrices, `A ⊗_{(2,1)} B` coincides with matrix multiplication `A * B`. -/
theorem matrixTensor21_eq_mul {I J K : Type*} [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    matrixTensor21 A B = A * B := by rfl

/-- Contraction of the second index of `A : Matrix X U ℝ` against the second index of `B`. -/
def tensorContract22 {X U Y : Type*} [Fintype U] (A : Matrix X U ℝ) (B : X → U → Y → ℝ) :
    X → X → Y → ℝ := fun i i' j ↦ ∑ u : U, A i u * B i' u j
theorem tensorContract22_def {X U Y : Type*} [Fintype U] (A : Matrix X U ℝ) (B : X → U → Y → ℝ) :
    tensorContract22 A B = fun i i' j ↦ ∑ u : U, A i u * B i' u j := by rfl
@[simp, grind =] theorem tensorContract22_apply {X U Y : Type*} [Fintype U]
    (A : Matrix X U ℝ) (B : X → U → Y → ℝ) (i i' : X) (j : Y) :
    tensorContract22 A B i i' j = ∑ u : U, A i u * B i' u j := by rfl

/-- Contraction of the second index of `A : Matrix X U ℝ` against the third index of `B`. -/
def tensorContract23 {X Y U : Type*} [Fintype U] (A : Matrix X U ℝ) (B : X → Y → U → ℝ) :
    X → X → Y → ℝ := fun i i' j ↦ ∑ u : U, A i u * B i' j u
theorem tensorContract23_def {X Y U : Type*} [Fintype U] (A : Matrix X U ℝ) (B : X → Y → U → ℝ) :
    tensorContract23 A B = fun i i' j ↦ ∑ u : U, A i u * B i' j u := by rfl
@[simp, grind =] theorem tensorContract23_apply {X Y U : Type*} [Fintype U]
    (A : Matrix X U ℝ) (B : X → Y → U → ℝ) (i i' : X) (j : Y) :
    tensorContract23 A B i i' j = ∑ u : U, A i u * B i' j u := by rfl

/-- First-slot diagonal contraction `diag₁(T)(i, j) = T(i, i, j)` of a 3-tensor `T`. -/
def diag3_1 {X Y : Type*} (T : X → X → Y → ℝ) : Matrix X Y ℝ := Matrix.of fun i j ↦ T i i j
theorem diag3_1_def {X Y : Type*} (T : X → X → Y → ℝ) :
    diag3_1 T = Matrix.of fun i j ↦ T i i j := by rfl
@[simp, grind =] theorem diag3_1_apply {X Y : Type*} (T : X → X → Y → ℝ) (i : X) (j : Y) :
    diag3_1 T i j = T i i j := by rfl
@[grind =] theorem diag3_1_tensorContract22_apply {X U Y : Type*} [Fintype U]
    (A : Matrix X U ℝ) (B : X → U → Y → ℝ) (i : X) (j : Y) :
    diag3_1 (tensorContract22 A B) i j = ∑ u : U, A i u * B i u j := by rfl
@[grind =] theorem diag3_1_tensorContract23_apply {X Y U : Type*} [Fintype U]
    (A : Matrix X U ℝ) (B : X → Y → U → ℝ) (i : X) (j : Y) :
    diag3_1 (tensorContract23 A B) i j = ∑ u : U, A i u * B i j u := by rfl
theorem diag3_1_tensorContract22_add {X U Y : Type*} [Fintype U]
    (A₁ A₂ : Matrix X U ℝ) (B : X → U → Y → ℝ) :
    diag3_1 (tensorContract22 (A₁ + A₂) B) =
      diag3_1 (tensorContract22 A₁ B) + diag3_1 (tensorContract22 A₂ B) := by
  ext i j; simp [add_mul, Finset.sum_add_distrib]
theorem diag3_1_tensorContract22_smul {X U Y : Type*} [Fintype U]
    (c : ℝ) (A : Matrix X U ℝ) (B : X → U → Y → ℝ) :
    diag3_1 (tensorContract22 (c • A) B) = c • diag3_1 (tensorContract22 A B) := by
  ext i j; simp [mul_assoc, Finset.mul_sum]
theorem diag3_1_tensorContract23_add {X Y U : Type*} [Fintype U]
    (A₁ A₂ : Matrix X U ℝ) (B : X → Y → U → ℝ) :
    diag3_1 (tensorContract23 (A₁ + A₂) B) =
      diag3_1 (tensorContract23 A₁ B) + diag3_1 (tensorContract23 A₂ B) := by
  ext i j; simp [add_mul, Finset.sum_add_distrib]
theorem diag3_1_tensorContract23_smul {X Y U : Type*} [Fintype U]
    (c : ℝ) (A : Matrix X U ℝ) (B : X → Y → U → ℝ) :
    diag3_1 (tensorContract23 (c • A) B) = c • diag3_1 (tensorContract23 A B) := by
  ext i j; simp [mul_assoc, Finset.mul_sum]

end Papers.arxiv_2109_03307

end

end
