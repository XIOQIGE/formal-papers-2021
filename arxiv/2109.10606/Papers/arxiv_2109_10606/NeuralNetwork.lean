module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Andolfo, Luigi Coppolino, Salvatore
   D'Antonio, Giovanni Mazzeo, Luigi Romano, Matthew Ficke, Arne Hollum, Darshan Vaydia,
   "Privacy-preserving Credit Scoring via Functional Encryption", arXiv:2109.10606,
   https://arxiv.org/abs/2109.10606, DOI: https://doi.org/10.1007/978-3-030-87010-2_3. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.PredictionMarket.LMSR
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Neural Network Algebra and Softmax Normalization for FE-Based Credit Scoring

This module formalizes the bilinear quadratic polynomial representation, the one-hidden-layer
square-activation credit-scoring neural network, its algebraic reduction to a family of diagonal
single-variable quadratic forms, and softmax probability normalization from
Andolfo et al., *Privacy-preserving Credit Scoring via Functional Encryption* (`arXiv:2109.10606`,
Sections 2.2, 4.1, and 4.2, Equations (1), (2), (4), (5), (6), and (7)).

## Main definitions

* `Papers.arxiv_2109_10606.bilinearPoly`: the two-variable quadratic polynomial
  `∑ i, ∑ j, F i j * x i * y j` of Equation (1) (`main.tex:95-97`).
* `Papers.arxiv_2109_10606.bilinearMatrixEval`: the matrix product `Xᵀ * F * Y` of Equation (1).
* `Papers.arxiv_2109_10606.singleVarQuadMatrixEval`: the single-variable quadratic evaluation
  `Kᵀ * F * K` of Equation (5) (`main.tex:209-211`).
* `Papers.arxiv_2109_10606.squareElemWise`: element-wise squaring activation (`main.tex:11, 152`).
* `Papers.arxiv_2109_10606.nnPrediction`: the neural network output
  `squareElemWise (X * Pr) * D` of Equation (2) (`main.tex:155-159`).
* `Papers.arxiv_2109_10606.defaultScore`: the per-label score
  `squareElemWise (X * Pr) * D_i` of Equation (6) (`main.tex:213-215`).
* `Papers.arxiv_2109_10606.projectedVector`, `Papers.arxiv_2109_10606.labelDiag`:
  the projected hidden-layer vector `K = Prᵀ * Xᵀ` and diagonal matrix `Diag_i`
  (`main.tex:187, 221-227`).
* `Papers.arxiv_2109_10606.softMax`, `Papers.arxiv_2109_10606.defaultProbabilities`:
  softmax normalization of raw scores via `Cslib.GameTheory.PredictionMarket.lmsrPrice 1`
  (Equation (4), `main.tex:12, 160, 199-201`).

## Main results

* `Papers.arxiv_2109_10606.eq1_bilinear_matrix_eq_sum`: Equation (1) (`main.tex:95-97`),
  `(Xᵀ * F * Y) 0 0 = ∑ i, ∑ j, F i j * X i 0 * Y j 0`.
* `Papers.arxiv_2109_10606.nnPrediction_apply_eq_defaultScore`: equivalence between Equation (2)
  and Equation (6) (`main.tex:155-159, 213-215`).
* `Papers.arxiv_2109_10606.defaultScore_eq_quadratic_form`: Equation (7) (`main.tex:219-227`),
  `defaultScore X Pr D i = (Prᵀ * Xᵀ)ᵀ * labelDiag D i * (Prᵀ * Xᵀ)`.
* `Papers.arxiv_2109_10606.defaultProbabilities_eq_fe_softMax`: softmax of Equation (2) equals
  softmax of the per-label FE quadratic evaluations of Equation (7).
* `Papers.arxiv_2109_10606.softMax_lt_iff`, `Papers.arxiv_2109_10606.softMax_fin2_gt_half_iff`:
  strict monotonicity (`argmax` preservation) and binary default classification properties.
* `Papers.arxiv_2109_10606.row_diagonal_ne_defaultScore`: compiling witness clarifying that
  `D_i` in Equation (6) (`main.tex:214`) is the `i`-th column (rather than row, `main.tex:187`)
  of the `d × l` weight matrix `D`.
-/

public section

namespace Papers.arxiv_2109_10606

open scoped Matrix BigOperators

/-! ### Architecture Dimension Constants (`main.tex:153`) -/

/-- Number of borrower input attributes in the X-Margin credit scoring network (`n = 130`,
`main.tex:153`). -/
abbrev xMarginInputDim : ℕ := 130

/-- Hidden-layer width in the X-Margin credit scoring network (`d = 20`, `main.tex:153`). -/
abbrev xMarginHiddenDim : ℕ := 20

/-- Number of mutually exclusive output classes in the X-Margin credit scoring network (`l = 2`,
default vs. non-default, `main.tex:153, 160, 197`). -/
abbrev xMarginLabelDim : ℕ := 2

/-! ### Bilinear and Single-Variable Quadratic Polynomials (Equations (1) and (5)) -/

section Bilinear

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]

/-- The two-variable quadratic polynomial `f(x, y) = ∑ i, ∑ j, F i j * x i * y j` of Equation (1)
(`main.tex:95-97`). -/
def bilinearPoly (F : Matrix ι κ R) (x : ι → R) (y : κ → R) : R :=
  ∑ i : ι, ∑ j : κ, F i j * x i * y j

/-- Sum expansion of `bilinearPoly` (`main.tex:95-97`). -/
theorem bilinearPoly_apply (F : Matrix ι κ R) (x : ι → R) (y : κ → R) :
    bilinearPoly F x y = ∑ i : ι, ∑ j : κ, F i j * x i * y j := by
  rfl

/-- The matrix product `Xᵀ * F * Y` (`1 × 1` matrix) representing Equation (1)
(`main.tex:95-97`). -/
def bilinearMatrixEval (X : Matrix ι (Fin 1) R) (F : Matrix ι κ R)
    (Y : Matrix κ (Fin 1) R) : Matrix (Fin 1) (Fin 1) R :=
  Xᵀ * F * Y

/-- Equation (1) (`main.tex:95-97`) in `dotProduct` / `mulVec` form:
`x ⬝ᵥ (F *ᵥ y) = ∑ i, ∑ j, F i j * x i * y j`. -/
theorem eq1_bilinear_dotProduct_eq_sum (F : Matrix ι κ R) (x : ι → R) (y : κ → R) :
    dotProduct x (F *ᵥ y) = bilinearPoly F x y := by
  simp only [dotProduct, Matrix.mulVec, bilinearPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Equation (1) (`main.tex:95-97`) in matrix-product form:
`(Xᵀ * F * Y) 0 0 = ∑ i, ∑ j, F i j * X i 0 * Y j 0`. -/
theorem eq1_bilinear_matrix_eq_sum (X : Matrix ι (Fin 1) R) (F : Matrix ι κ R)
    (Y : Matrix κ (Fin 1) R) :
    bilinearMatrixEval X F Y 0 0 = bilinearPoly F (fun i => X i 0) (fun j => Y j 0) := by
  simp only [bilinearMatrixEval, Matrix.mul_apply, Matrix.transpose_apply, bilinearPoly]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Evaluating `bilinearPoly` at the zero matrix yields `0`. -/
@[simp]
theorem bilinearPoly_zero (x : ι → R) (y : κ → R) :
    bilinearPoly (0 : Matrix ι κ R) x y = 0 := by
  simp [bilinearPoly]

/-- `bilinearPoly` commutes with any semiring homomorphism applied entrywise. -/
theorem bilinearPoly_map {S : Type*} [CommSemiring S] (φ : R →+* S)
    (F : Matrix ι κ R) (x : ι → R) (y : κ → R) :
    φ (bilinearPoly F x y) = bilinearPoly (F.map φ) (fun i => φ (x i)) (fun j => φ (y j)) := by
  simp [bilinearPoly, map_sum, map_mul]

/-- The single-variable quadratic matrix evaluation `f(k) = Kᵀ * F * K` of Equation (5)
(`main.tex:209-211`). -/
def singleVarQuadMatrixEval (F : Matrix ι ι R) (K : Matrix ι (Fin 1) R) :
    Matrix (Fin 1) (Fin 1) R :=
  Kᵀ * F * K

/-- Equation (5) (`main.tex:209-211`) is the specialization of Equation (1) to `X = Y = K`. -/
theorem singleVarQuadMatrixEval_eq_bilinear (F : Matrix ι ι R) (K : Matrix ι (Fin 1) R) :
    singleVarQuadMatrixEval F K = bilinearMatrixEval K F K := by
  rfl

/-- Entrywise expansion of Equation (5) (`main.tex:209-211`). -/
theorem singleVarQuadMatrixEval_apply (F : Matrix ι ι R) (K : Matrix ι (Fin 1) R) :
    singleVarQuadMatrixEval F K 0 0 = bilinearPoly F (fun i => K i 0) (fun i => K i 0) :=
  eq1_bilinear_matrix_eq_sum K F K

/-- Diagonal matrix evaluation collapses `bilinearPoly (Matrix.diagonal w) x y` to the weighted
inner product `∑ i, w i * x i * y i`. -/
theorem bilinearPoly_diagonal [DecidableEq ι] (w x y : ι → R) :
    bilinearPoly (Matrix.diagonal w) x y = ∑ i : ι, w i * x i * y i := by
  simp only [bilinearPoly, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : i ≠ j := hji.symm
    simp [hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end Bilinear

section QuadraticFormBridge

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Connection between Equation (5) (`main.tex:209-211`) and Mathlib's canonical
`Matrix.toQuadraticForm'`. -/
theorem singleVarQuadMatrixEval_eq_toQuadraticForm' (F : Matrix ι ι R) (K : Matrix ι (Fin 1) R) :
    singleVarQuadMatrixEval F K 0 0 = F.toQuadraticForm' (fun i => K i 0) := by
  rw [singleVarQuadMatrixEval_apply, Matrix.toQuadraticForm'_apply, eq1_bilinear_dotProduct_eq_sum]

end QuadraticFormBridge

/-! ### Credit Scoring Neural Network and Algebraic Reduction (Equations (2), (6), and (7)) -/

section LabelWeightCol

variable {d l : ℕ} {R : Type*}

/-- The `d × 1` column vector `D_i` containing the hidden-layer weights connected to output
label `i` (`main.tex:187, 214-216`). -/
def labelWeightCol (D : Matrix (Fin d) (Fin l) R) (i : Fin l) : Matrix (Fin d) (Fin 1) R :=
  Matrix.of fun j _ => D j i

/-- Entrywise evaluation of `labelWeightCol`. -/
@[simp]
theorem labelWeightCol_apply (D : Matrix (Fin d) (Fin l) R) (i : Fin l) (j : Fin d) (k : Fin 1) :
    labelWeightCol D i j k = D j i := by
  rfl

end LabelWeightCol

section NeuralNetwork

variable {n d l : ℕ} {R : Type*} [CommSemiring R]

/-- Element-wise squaring activation `\squareElemWise` (`main.tex:11, 152, 156`). -/
def squareElemWise {α β : Type*} (M : Matrix α β R) : Matrix α β R :=
  Matrix.of fun i j => (M i j) ^ 2

/-- Entrywise evaluation of `squareElemWise`. -/
@[simp]
theorem squareElemWise_apply {α β : Type*} (M : Matrix α β R) (i : α) (j : β) :
    squareElemWise M i j = (M i j) ^ 2 := by
  rfl

/-- Element-wise squaring commutes with applying a semiring homomorphism entrywise. -/
theorem squareElemWise_map {α β S : Type*} [CommSemiring S] (φ : R →+* S) (M : Matrix α β R) :
    (squareElemWise M).map φ = squareElemWise (M.map φ) := by
  ext i j
  simp [squareElemWise, map_pow]

/-- Output of the single-hidden-layer credit-scoring neural network with element-wise square
activation (Equation (2), `main.tex:155-159`):
`prediction = squareElemWise (X * Pr) * D`. -/
def nnPrediction (X : Matrix (Fin 1) (Fin n) R) (Pr : Matrix (Fin n) (Fin d) R)
    (D : Matrix (Fin d) (Fin l) R) : Matrix (Fin 1) (Fin l) R :=
  squareElemWise (X * Pr) * D

/-- The `d × d` diagonal matrix `Diag_i` formed from the weights `D_i` connected to label `i`
(`main.tex:187, 221, 225`). -/
def labelDiag (D : Matrix (Fin d) (Fin l) R) (i : Fin l) : Matrix (Fin d) (Fin d) R :=
  Matrix.diagonal fun j => D j i

/-- Explicit diagonal-matrix representation of `labelDiag`. -/
theorem labelDiag_eq_diagonal (D : Matrix (Fin d) (Fin l) R) (i : Fin l) :
    labelDiag D i = Matrix.diagonal fun j => D j i := by
  rfl

/-- Per-label neural network credit risk score `defaultScore_i` (Equation (6), `main.tex:213-216`):
`squareElemWise (X * Pr) * D_i`. -/
def defaultScore (X : Matrix (Fin 1) (Fin n) R) (Pr : Matrix (Fin n) (Fin d) R)
    (D : Matrix (Fin d) (Fin l) R) (i : Fin l) : Matrix (Fin 1) (Fin 1) R :=
  squareElemWise (X * Pr) * labelWeightCol D i

/-- The projected hidden-layer column vector `K = Prᵀ * Xᵀ` (`d × 1`) introduced in Equation (7)
and `main.tex:221, 227`. -/
def projectedVector (X : Matrix (Fin 1) (Fin n) R) (Pr : Matrix (Fin n) (Fin d) R) :
    Matrix (Fin d) (Fin 1) R :=
  Prᵀ * Xᵀ

/-- Transpose-product reversal step of `main.tex:225`: `Kᵀ = (Prᵀ * Xᵀ)ᵀ = X * Pr`. -/
theorem projectedVector_transpose (X : Matrix (Fin 1) (Fin n) R) (Pr : Matrix (Fin n) (Fin d) R) :
    (projectedVector X Pr)ᵀ = X * Pr := by
  simp [projectedVector, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Column entry `j` of `projectedVector X Pr` equals `(Prᵀ *ᵥ (X 0)) j`. -/
theorem projectedVector_apply (X : Matrix (Fin 1) (Fin n) R) (Pr : Matrix (Fin n) (Fin d) R)
    (j : Fin d) :
    projectedVector X Pr j 0 = (Prᵀ *ᵥ fun r => X 0 r) j := by
  simp [projectedVector, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Equivalence between the full prediction vector (Equation (2), `main.tex:155-159`) and the
per-label score `defaultScore_i` (Equation (6), `main.tex:213-215`). -/
theorem nnPrediction_apply_eq_defaultScore (X : Matrix (Fin 1) (Fin n) R)
    (Pr : Matrix (Fin n) (Fin d) R) (D : Matrix (Fin d) (Fin l) R) (i : Fin l) :
    nnPrediction X Pr D 0 i = defaultScore X Pr D i 0 0 := by
  simp [nnPrediction, defaultScore, labelWeightCol, Matrix.mul_apply]

/-- Entrywise sum formula for `nnPrediction` (Equation (2), `main.tex:155-159`). -/
theorem nnPrediction_apply (X : Matrix (Fin 1) (Fin n) R) (Pr : Matrix (Fin n) (Fin d) R)
    (D : Matrix (Fin d) (Fin l) R) (i : Fin l) :
    nnPrediction X Pr D 0 i = ∑ j : Fin d, ((X * Pr) 0 j) ^ 2 * D j i := by
  simp [nnPrediction, Matrix.mul_apply, squareElemWise]

/-- Equation (7) (`main.tex:219-227`), first equality: rewriting the single-hidden-layer neural
network output for label `i` as the quadratic form `((Pr)ᵀ * (X)ᵀ)ᵀ * Diag_i * ((Pr)ᵀ * (X)ᵀ)`. -/
theorem defaultScore_eq_quadratic_form (X : Matrix (Fin 1) (Fin n) R)
    (Pr : Matrix (Fin n) (Fin d) R) (D : Matrix (Fin d) (Fin l) R) (i : Fin l) :
    defaultScore X Pr D i = (Prᵀ * Xᵀ)ᵀ * labelDiag D i * (Prᵀ * Xᵀ) := by
  ext r c
  fin_cases r
  fin_cases c
  have hK : (Prᵀ * Xᵀ)ᵀ = X * Pr := projectedVector_transpose X Pr
  have hquad :
      ((Prᵀ * Xᵀ)ᵀ * labelDiag D i * (Prᵀ * Xᵀ)) 0 0 =
        bilinearPoly (labelDiag D i) (fun j => (Prᵀ * Xᵀ) j 0) (fun j => (Prᵀ * Xᵀ) j 0) :=
    eq1_bilinear_matrix_eq_sum (Prᵀ * Xᵀ) (labelDiag D i) (Prᵀ * Xᵀ)
  have hdiag :
      bilinearPoly (labelDiag D i) (fun j => (Prᵀ * Xᵀ) j 0) (fun j => (Prᵀ * Xᵀ) j 0) =
        ∑ j : Fin d, D j i * (Prᵀ * Xᵀ) j 0 * (Prᵀ * Xᵀ) j 0 :=
    bilinearPoly_diagonal (fun j => D j i) _ _
  change defaultScore X Pr D i 0 0 = ((Prᵀ * Xᵀ)ᵀ * labelDiag D i * (Prᵀ * Xᵀ)) 0 0
  rw [hquad, hdiag, ← nnPrediction_apply_eq_defaultScore, nnPrediction_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hproj : (Prᵀ * Xᵀ) j 0 = (X * Pr) 0 j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hK 0) j
  rw [hproj]
  ring

/-- Equation (7) (`main.tex:219-227`), second equality: `defaultScore_i = Kᵀ * Diag_i * K`,
matching the single-variable FE functionality of Equation (5) (`main.tex:209-211`) with shared
projected input `K = projectedVector X Pr` and label-specific diagonal matrix `Diag_i`. -/
theorem defaultScore_eq_singleVarQuad (X : Matrix (Fin 1) (Fin n) R)
    (Pr : Matrix (Fin n) (Fin d) R) (D : Matrix (Fin d) (Fin l) R) (i : Fin l) :
    defaultScore X Pr D i = singleVarQuadMatrixEval (labelDiag D i) (projectedVector X Pr) :=
  defaultScore_eq_quadratic_form X Pr D i

/-- Combining Equations (2), (5), (6), and (7): the `i`-th entry of `nnPrediction X Pr D` equals
the `(0, 0)` entry of `Kᵀ * Diag_i * K`. -/
theorem nnPrediction_eq_singleVarQuad_entry (X : Matrix (Fin 1) (Fin n) R)
    (Pr : Matrix (Fin n) (Fin d) R) (D : Matrix (Fin d) (Fin l) R) (i : Fin l) :
    nnPrediction X Pr D 0 i =
      singleVarQuadMatrixEval (labelDiag D i) (projectedVector X Pr) 0 0 := by
  rw [nnPrediction_apply_eq_defaultScore, defaultScore_eq_singleVarQuad]

/-- Combining Equations (1), (2), (5), (6), and (7): the `i`-th neural network output equals the
bilinear polynomial `bilinearPoly (labelDiag D i)` evaluated on `(Prᵀ *ᵥ X 0, Prᵀ *ᵥ X 0)`. -/
theorem nnPrediction_eq_bilinearPoly_projected (X : Matrix (Fin 1) (Fin n) R)
    (Pr : Matrix (Fin n) (Fin d) R) (D : Matrix (Fin d) (Fin l) R) (i : Fin l) :
    nnPrediction X Pr D 0 i =
      bilinearPoly (labelDiag D i) (Prᵀ *ᵥ fun r => X 0 r) (Prᵀ *ᵥ fun r => X 0 r) := by
  rw [nnPrediction_eq_singleVarQuad_entry, singleVarQuadMatrixEval_apply]
  simp only [projectedVector_apply]

/-- Functoriality of `nnPrediction` under any semiring homomorphism `φ : R →+* S` (used to bridge
integer-quantized data in Step 1(f), `main.tex:149`, between `ℤ`, `ZMod q`, and `ℝ`). -/
theorem nnPrediction_map {S : Type*} [CommSemiring S] (φ : R →+* S)
    (X : Matrix (Fin 1) (Fin n) R) (Pr : Matrix (Fin n) (Fin d) R)
    (D : Matrix (Fin d) (Fin l) R) :
    (nnPrediction X Pr D).map φ = nnPrediction (X.map φ) (Pr.map φ) (D.map φ) := by
  ext r i
  fin_cases r
  change φ (nnPrediction X Pr D 0 i) = nnPrediction (X.map φ) (Pr.map φ) (D.map φ) 0 i
  rw [nnPrediction_apply, nnPrediction_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow]
  have hmul : φ ((X * Pr) 0 j) = (X.map φ * Pr.map φ) 0 j := by
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmul, Matrix.map_apply]

end NeuralNetwork

section NeuralNetworkRing

variable {n d l : ℕ} {R : Type*} [CommRing R]

/-- Mathlib `QuadraticForm` formulation of Equation (7): the `i`-th neural network score is the
quadratic form `(labelDiag D i).toQuadraticForm'` evaluated at `Prᵀ *ᵥ X 0`. -/
theorem nnPrediction_eq_toQuadraticForm' (X : Matrix (Fin 1) (Fin n) R)
    (Pr : Matrix (Fin n) (Fin d) R) (D : Matrix (Fin d) (Fin l) R) (i : Fin l) :
    nnPrediction X Pr D 0 i =
      (labelDiag D i).toQuadraticForm' (Prᵀ *ᵥ fun r => X 0 r) := by
  rw [nnPrediction_eq_singleVarQuad_entry, singleVarQuadMatrixEval_eq_toQuadraticForm']
  have hfun : (fun j => projectedVector X Pr j 0) = Prᵀ *ᵥ fun r => X 0 r := by
    ext j
    exact projectedVector_apply X Pr j
  rw [hfun]

/-- Sign invariance of the square-activation credit-scoring network: negating a borrower's input
record leaves all label scores unchanged. -/
theorem nnPrediction_neg_input (X : Matrix (Fin 1) (Fin n) R)
    (Pr : Matrix (Fin n) (Fin d) R) (D : Matrix (Fin d) (Fin l) R) :
    nnPrediction (-X) Pr D = nnPrediction X Pr D := by
  ext r i
  fin_cases r
  change nnPrediction (-X) Pr D 0 i = nnPrediction X Pr D 0 i
  simp [nnPrediction_apply, Matrix.neg_mul]

/-- Clarifying witness for `main.tex:187` vs. `main.tex:157, 214`: while `main.tex:187` informally
describes `D_i` as the `i`-th row of `D`, `D` has dimensions `d × l` (`main.tex:157`) and `D_i` has
dimensions `d × 1` (`main.tex:214`), so `D_i` is the `i`-th column of `D`. Even for a square
`2 × 2` matrix `D`, diagonalizing the `i`-th row instead of the `i`-th column disagrees with the
neural network prediction of Equation (2). -/
theorem row_diagonal_ne_defaultScore :
    let X : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j => if j = 0 then 1 else 2
    let Pr : Matrix (Fin 2) (Fin 2) ℤ := 1
    let D : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j => if i = 0 then (if j = 0 then 1 else 3) else (if j = 0 then 2 else 5)
    let K := projectedVector X Pr
    singleVarQuadMatrixEval (Matrix.diagonal (D 0)) K 0 0 ≠ nnPrediction X Pr D 0 0 ∧
      singleVarQuadMatrixEval (labelDiag D 0) K 0 0 = nnPrediction X Pr D 0 0 := by
  intro X Pr D K
  constructor
  · rw [singleVarQuadMatrixEval_apply, bilinearPoly_diagonal, nnPrediction_apply]
    have h1 :
        ∑ j : Fin 2, D 0 j * K j 0 * K j 0 = 13 := by
      simp [K, projectedVector, X, Pr, D, Fin.sum_univ_two]
    have h2 :
        ∑ j : Fin 2, ((X * Pr) 0 j) ^ 2 * D j 0 = 9 := by
      simp [X, Pr, D, Fin.sum_univ_two, Matrix.mul_apply]
    omega
  · exact (nnPrediction_eq_singleVarQuad_entry X Pr D 0).symm

end NeuralNetworkRing

/-! ### Softmax Normalization and Binary Default Probabilities (Equation (4)) -/

section Softmax

open Cslib.GameTheory.PredictionMarket

variable {l : ℕ}

/-- Softmax normalization `\softMax` (Equation (4), `main.tex:12, 160, 199-201`), defined directly
as unit-temperature `Cslib.GameTheory.PredictionMarket.lmsrPrice 1`. -/
noncomputable def softMax (scores : Fin l → ℝ) : Fin l → ℝ :=
  lmsrPrice 1 scores

/-- Explicit formula `softMax scores i = exp (scores i) / ∑ j, exp (scores j)`. -/
theorem softMax_apply (scores : Fin l → ℝ) (i : Fin l) :
    softMax scores i = Real.exp (scores i) / ∑ j : Fin l, Real.exp (scores j) := by
  simp [softMax, lmsrPrice_apply]

/-- Every softmax probability is strictly positive when `l > 0`. -/
theorem softMax_pos [NeZero l] (scores : Fin l → ℝ) (i : Fin l) :
    0 < softMax scores i :=
  lmsrPrice_pos 1 scores i

/-- Softmax probabilities sum to `1` when `l > 0` (`main.tex:160, 197`). -/
theorem sum_softMax [NeZero l] (scores : Fin l → ℝ) :
    ∑ i : Fin l, softMax scores i = 1 :=
  sum_lmsrPrice 1 scores

/-- Softmax maps any raw score vector into `Cslib.GameTheory.PredictionMarket.openProbSimplex`. -/
theorem softMax_mem_openProbSimplex [NeZero l] (scores : Fin l → ℝ) :
    softMax scores ∈ openProbSimplex (Fin l) :=
  lmsrPrice_mem_openProbSimplex 1 scores

/-- Translation (shift) invariance of softmax: adding a constant to every score does not change
the normalized probabilities. -/
theorem softMax_add_const (scores : Fin l → ℝ) (c : ℝ) :
    softMax (fun i => scores i + c) = softMax scores :=
  lmsrPrice_add_const (b := 1) scores c

/-- When there are at least two classes (`2 ≤ l`), every softmax probability is strictly less
than `1`. -/
theorem softMax_lt_one (hl : 2 ≤ l) (scores : Fin l → ℝ) (i : Fin l) :
    softMax scores i < 1 := by
  have : NeZero l := ⟨by omega⟩
  have hsum := sum_softMax scores
  obtain ⟨j, hj⟩ : ∃ j : Fin l, j ≠ i := by
    by_cases hi : i.1 = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have hval := congrArg Fin.val h
      simp [hi] at hval
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h
      have hval := congrArg Fin.val h
      exact hi hval.symm
  have hpos_j : 0 < softMax scores j := softMax_pos scores j
  have hle : softMax scores i + softMax scores j ≤ ∑ k : Fin l, softMax scores k := by
    have hpair :
        softMax scores i + softMax scores j =
          ∑ k ∈ ({i, j} : Finset (Fin l)), softMax scores k := by
      rw [Finset.sum_pair hj.symm]
    rw [hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      le_of_lt (softMax_pos scores k)
  linarith

/-- Strict order preservation (`argmax` preservation, `main.tex:10, 160`): label `i` receives a
strictly higher softmax probability than label `j` if and only if its raw score is strictly
higher. -/
theorem softMax_lt_iff (scores : Fin l → ℝ) (i j : Fin l) :
    softMax scores i < softMax scores j ↔ scores i < scores j := by
  have hden : 0 < ∑ k : Fin l, Real.exp (scores k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  rw [softMax_apply, softMax_apply, div_lt_div_iff_of_pos_right hden, Real.exp_lt_exp]

/-- Weak order preservation of softmax. -/
theorem softMax_le_iff (scores : Fin l → ℝ) (i j : Fin l) :
    softMax scores i ≤ softMax scores j ↔ scores i ≤ scores j := by
  have hden : 0 < ∑ k : Fin l, Real.exp (scores k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  rw [softMax_apply, softMax_apply, div_le_div_iff_of_pos_right hden, Real.exp_le_exp]

/-- Binary classification specialization (`l = 2`, `main.tex:153, 160, 197`): the default and
non-default probabilities sum to `1`. -/
theorem softMax_fin2_add (scores : Fin 2 → ℝ) :
    softMax scores 0 + softMax scores 1 = 1 := by
  simpa [Fin.sum_univ_two] using sum_softMax scores

/-- Binary classification logistic formula (`l = 2`): `softMax scores 0` equals the logistic
sigmoid `(1 + exp (scores 1 - scores 0))⁻¹`. -/
theorem softMax_fin2_eq_logistic (scores : Fin 2 → ℝ) :
    softMax scores 0 = (1 + Real.exp (scores 1 - scores 0))⁻¹ := by
  rw [softMax_apply, Fin.sum_univ_two, Real.exp_sub, inv_eq_one_div]
  have h0_ne : Real.exp (scores 0) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hden : Real.exp (scores 0) + Real.exp (scores 1) ≠ 0 := by positivity
  have hlog : 1 + Real.exp (scores 1) / Real.exp (scores 0) ≠ 0 := by positivity
  field_simp [h0_ne, hden, hlog]

/-- Binary classification decision boundary (`l = 2`, `main.tex:160, 197`): the default probability
exceeds `1 / 2` if and only if the default score strictly exceeds the non-default score. -/
theorem softMax_fin2_gt_half_iff (scores : Fin 2 → ℝ) :
    (1 : ℝ) / 2 < softMax scores 0 ↔ scores 1 < scores 0 := by
  have hsum := softMax_fin2_add scores
  have hlt := softMax_lt_iff scores 1 0
  constructor
  · intro h
    exact hlt.mp (by linarith)
  · intro h
    have h' : softMax scores 1 < softMax scores 0 := hlt.mpr h
    linarith

/-- End-to-end plaintext credit-scoring default probabilities (Equations (2) and (4),
`main.tex:155-160, 199-201`). -/
noncomputable def defaultProbabilities {n d : ℕ} (X : Matrix (Fin 1) (Fin n) ℝ)
    (Pr : Matrix (Fin n) (Fin d) ℝ) (D : Matrix (Fin d) (Fin l) ℝ) : Fin l → ℝ :=
  softMax fun i => nnPrediction X Pr D 0 i

/-- Characterization of `defaultProbabilities` as `softMax` applied to `nnPrediction`. -/
theorem defaultProbabilities_eq_softMax {n d : ℕ} (X : Matrix (Fin 1) (Fin n) ℝ)
    (Pr : Matrix (Fin n) (Fin d) ℝ) (D : Matrix (Fin d) (Fin l) ℝ) :
    defaultProbabilities X Pr D = softMax fun i => nnPrediction X Pr D 0 i := by
  rfl

/-- Equivalence of normalized credit-scoring probabilities: applying `softMax` (Equation (4)) to
the neural network outputs (Equation (2)) produces the exact same probability distribution as
applying `softMax` to the per-label quadratic FE evaluations (Equation (7)). -/
theorem defaultProbabilities_eq_fe_softMax {n d : ℕ} (X : Matrix (Fin 1) (Fin n) ℝ)
    (Pr : Matrix (Fin n) (Fin d) ℝ) (D : Matrix (Fin d) (Fin l) ℝ) :
    defaultProbabilities X Pr D =
      softMax fun i => singleVarQuadMatrixEval (labelDiag D i) (projectedVector X Pr) 0 0 := by
  unfold defaultProbabilities
  congr 1
  ext i
  exact nnPrediction_eq_singleVarQuad_entry X Pr D i

end Softmax

end Papers.arxiv_2109_10606
