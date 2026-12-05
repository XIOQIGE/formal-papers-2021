module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Krämer, Jonathan Schmidt, Philipp
   Hennig, "Probabilistic Numerical Method of Lines for Time-Dependent Partial Differential
   Equations", arXiv:2110.11847, https://arxiv.org/abs/2110.11847. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2110_11847.Discretisation
public import Papers.arxiv_2110_11847.InferenceAndCalibration
public import Papers.arxiv_2110_11847.SpatiotemporalPrior

import Mathlib.Analysis.Matrix.PosDef

/-!
# Non-Degenerate End-to-End Instantiation of PNMOL on a 3-Point Spatial Grid

Concrete, non-degenerate domain instantiation of the PNMOL discretisation, Kronecker SDE time
discretisation, and quasi-MLE output-scale calibration on a 3-point equispaced spatial grid
`exampleGrid : Fin 3 → ℝ := ![0, 1, 2]` with the rational quadratic spatial kernel
$k_x(x, y) = (1 + (x - y)^2)^{-2}$ (`pnmol_paper.tex:548`) and the 1D Laplacian differential
operator $\mathcal{D} = \partial_{xx}$:

1. **Exact spatial kernel derivatives (`hasDerivAt_exampleSpatialKernel_xx`,
   `hasDerivAt_exampleLaplacianDx_yy`)**:
   Calculus verification that `exampleLaplacianDx x y = ∂²/∂x² k_x(x, y)` and
   `exampleLaplacianD2x x y = ∂²/∂y² (∂²/∂x² k_x)(x, y)`.
2. **Non-degenerate 3-point Gram matrix, PN differentiation stencil, and error covariance**:
   - `posDef_exampleGridGram`: $K = k_x(\mathbb{X}, \mathbb{X}) \succ 0$ (`Matrix.PosDef`) and
     `isUnit_exampleGridGram` (`IsUnit K`), with exact rational inverse
     `exampleGridGram_inv_eq`.
   - `exampleLaplacianDiffMatrix_row_one`: exact interior probabilistic finite-difference stencil
     $D_{1, \cdot} = (400/183, -932/183, 400/183)$ for $\partial_{xx}$ on $h = 1$.
   - `posDef_exampleErrorCov` and `exampleErrorCov_ne_zero`: the Schur complement error
     covariance $E = \mathcal{D}^2 k_x(\mathbb{X}, \mathbb{X}) - D K D^\top$ is strictly
     positive definite ($E \succ 0$, hence $E \succeq 0$ and $E \ne 0$, with interior error
     variance $E_{1, 1} = 8648 / 183 > 0$).
3. **End-to-end PNMOL pipeline witness (`exampleHeatEndToEnd`)**:
   Simultaneously verifies `IsUnit K`, `E.PosDef`, `E ≠ 0`, the exact covariance decomposition
   $D K D^\top + E = \mathcal{D}^2 k_x(\mathbb{X}, \mathbb{X})$, positive semidefiniteness of the
   Kronecker error process noise covariance $\Sigma_\xi(h) \succeq 0$, and global minimality of
   the quasi-MLE output scale $\hat{\gamma}^2 > 0$.

## Main declarations

- `Papers.«arxiv-2110.11847».exampleSpatialKernel`,
  `Papers.«arxiv-2110.11847».exampleLaplacianDx`,
  `Papers.«arxiv-2110.11847».exampleLaplacianD2x`,
  `Papers.«arxiv-2110.11847».hasDerivAt_exampleSpatialKernel_xx`,
  `Papers.«arxiv-2110.11847».hasDerivAt_exampleLaplacianDx_yy`
- `Papers.«arxiv-2110.11847».exampleGrid`,
  `Papers.«arxiv-2110.11847».posDef_exampleGridGram`,
  `Papers.«arxiv-2110.11847».isUnit_exampleGridGram`,
  `Papers.«arxiv-2110.11847».exampleLaplacianDiffMatrix_row_one`,
  `Papers.«arxiv-2110.11847».posDef_exampleErrorCov`,
  `Papers.«arxiv-2110.11847».exampleErrorCov_ne_zero`,
  `Papers.«arxiv-2110.11847».exampleHeatEndToEnd`

## Source correspondence

- `\label{eq:approximation_of_d}`, `\label{eq:error_matrix_E}` (`pnmol_paper.tex:251-265`) and
  `\label{sec:hyper_parameters}` (`pnmol_paper.tex:548`): `exampleSpatialKernel`,
  `exampleLaplacianDx`, `exampleLaplacianD2x`, `exampleGrid`, `posDef_exampleGridGram`,
  `exampleLaplacianDiffMatrix_row_one`, `posDef_exampleErrorCov`, `exampleHeatEndToEnd`.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Kronecker MatrixOrder NNReal

namespace Papers.arxiv_2110_11847

/-! ### 1. Rational Quadratic Spatial Kernel and Exact Laplacian Derivatives -/

section SpatialKernelDerivatives

/-- Rational quadratic spatial covariance kernel $k_x(x, y) = (1 + (x - y)^2)^{-2}$
(`pnmol_paper.tex:548`). -/
def exampleSpatialKernel (x y : ℝ) : ℝ :=
  1 / (1 + (x - y) ^ 2) ^ 2

/-- First partial derivative $\partial_x k_x(x, y) = -4(x - y)(1 + (x - y)^2)^{-3}$. -/
def exampleSpatialKernelDx1 (x y : ℝ) : ℝ :=
  -4 * (x - y) / (1 + (x - y) ^ 2) ^ 3

/-- Second partial derivative $(\mathcal{D} k_x)(x, y) = \partial_x^2 k_x(x, y) =
4(5(x - y)^2 - 1)(1 + (x - y)^2)^{-4}$ for $\mathcal{D} = \partial_{xx}$. -/
def exampleLaplacianDx (x y : ℝ) : ℝ :=
  4 * (5 * (x - y) ^ 2 - 1) / (1 + (x - y) ^ 2) ^ 4

/-- Mixed third partial derivative $\partial_y (\partial_x^2 k_x)(x, y) =
8(x - y)(15(x - y)^2 - 9)(1 + (x - y)^2)^{-5}$. -/
def exampleLaplacianDxDy1 (x y : ℝ) : ℝ :=
  8 * (x - y) * (15 * (x - y) ^ 2 - 9) / (1 + (x - y) ^ 2) ^ 5

/-- Fourth mixed partial derivative $(\mathcal{D}^2 k_x)(x, y) = \partial_y^2 \partial_x^2 k_x(x, y)
= 24(35(x - y)^4 - 42(x - y)^2 + 3)(1 + (x - y)^2)^{-6}$ for $\mathcal{D} = \partial_{xx}$. -/
def exampleLaplacianD2x (x y : ℝ) : ℝ :=
  24 * (35 * (x - y) ^ 4 - 42 * (x - y) ^ 2 + 3) / (1 + (x - y) ^ 2) ^ 6

private lemma one_add_sq_ne_zero (r : ℝ) : 1 + r ^ 2 ≠ 0 := by nlinarith [sq_nonneg r]

private lemma hasDerivAt_sub_const_right (x y : ℝ) : HasDerivAt (fun t ↦ t - y) 1 x := by
  simpa using (hasDerivAt_id x).sub_const y

private lemma hasDerivAt_const_sub_left (x y : ℝ) : HasDerivAt (fun s ↦ x - s) (-1) y := by
  simpa using (hasDerivAt_id y).const_sub x

/-- Exact first derivative $\partial_x k_x(x, y) = \mathrm{exampleSpatialKernelDx1}(x, y)$. -/
theorem hasDerivAt_exampleSpatialKernel_x (x y : ℝ) :
    HasDerivAt (fun t ↦ exampleSpatialKernel t y) (exampleSpatialKernelDx1 x y) x := by
  have h1 : HasDerivAt (fun t ↦ 1 + (t - y) ^ 2) (2 * (x - y)) x := by
    have hp := ((hasDerivAt_sub_const_right x y).pow 2).const_add 1
    convert hp using 1; ring
  have h2 : HasDerivAt (fun t ↦ (1 + (t - y) ^ 2) ^ 2)
      (2 * (1 + (x - y) ^ 2) ^ 1 * (2 * (x - y))) x := h1.pow 2
  have hne : (1 + (x - y) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_sq_ne_zero _)
  have h3 := (hasDerivAt_const x (1 : ℝ)).div h2 hne
  convert h3 using 1
  · rfl
  · unfold exampleSpatialKernelDx1
    have hbase : 1 + (x - y) ^ 2 ≠ 0 := one_add_sq_ne_zero _
    field_simp [hbase]
    ring

/-- Exact second derivative $\partial_x^2 k_x(x, y) = \mathrm{exampleLaplacianDx}(x, y)$. -/
theorem hasDerivAt_exampleSpatialKernel_xx (x y : ℝ) :
    HasDerivAt (fun t ↦ exampleSpatialKernelDx1 t y) (exampleLaplacianDx x y) x := by
  have hnum : HasDerivAt (fun t ↦ -4 * (t - y)) (-4) x := by
    simpa using (hasDerivAt_sub_const_right x y).const_mul (-4)
  have h1 : HasDerivAt (fun t ↦ 1 + (t - y) ^ 2) (2 * (x - y)) x := by
    have hp := ((hasDerivAt_sub_const_right x y).pow 2).const_add 1
    convert hp using 1; ring
  have hden : HasDerivAt (fun t ↦ (1 + (t - y) ^ 2) ^ 3)
      (3 * (1 + (x - y) ^ 2) ^ 2 * (2 * (x - y))) x := h1.pow 3
  have hne : (1 + (x - y) ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 (one_add_sq_ne_zero _)
  have h3 := hnum.div hden hne
  convert h3 using 1
  · rfl
  · unfold exampleLaplacianDx
    have hbase : 1 + (x - y) ^ 2 ≠ 0 := one_add_sq_ne_zero _
    field_simp [hbase]
    ring

/-- Exact first $y$-derivative $\partial_y (\partial_x^2 k_x)(x, y) =
\mathrm{exampleLaplacianDxDy1}(x, y)$. -/
theorem hasDerivAt_exampleLaplacianDx_y (x y : ℝ) :
    HasDerivAt (fun s ↦ exampleLaplacianDx x s) (exampleLaplacianDxDy1 x y) y := by
  have hr : HasDerivAt (fun s ↦ x - s) (-1) y := hasDerivAt_const_sub_left x y
  have hnum : HasDerivAt (fun s ↦ 4 * (5 * (x - s) ^ 2 - 1)) (-40 * (x - y)) y := by
    have hp := ((hr.pow 2).const_mul 5 |>.sub_const 1).const_mul 4
    convert hp using 1; ring
  have h1 : HasDerivAt (fun s ↦ 1 + (x - s) ^ 2) (-2 * (x - y)) y := by
    have hp := (hr.pow 2).const_add 1
    convert hp using 1; ring
  have hden : HasDerivAt (fun s ↦ (1 + (x - s) ^ 2) ^ 4)
      (4 * (1 + (x - y) ^ 2) ^ 3 * (-2 * (x - y))) y := h1.pow 4
  have hne : (1 + (x - y) ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 (one_add_sq_ne_zero _)
  have h3 := hnum.div hden hne
  convert h3 using 1
  · rfl
  · unfold exampleLaplacianDxDy1
    have hbase : 1 + (x - y) ^ 2 ≠ 0 := one_add_sq_ne_zero _
    field_simp [hbase]
    ring

/-- Exact second $y$-derivative $\partial_y^2 \partial_x^2 k_x(x, y) =
\mathrm{exampleLaplacianD2x}(x, y)$. -/
theorem hasDerivAt_exampleLaplacianDx_yy (x y : ℝ) :
    HasDerivAt (fun s ↦ exampleLaplacianDxDy1 x s) (exampleLaplacianD2x x y) y := by
  have hr : HasDerivAt (fun s ↦ x - s) (-1) y := hasDerivAt_const_sub_left x y
  have hnum : HasDerivAt (fun s ↦ 8 * (x - s) * (15 * (x - s) ^ 2 - 9))
      (72 - 360 * (x - y) ^ 2) y := by
    have hmul := (hr.const_mul 8).mul ((hr.pow 2).const_mul 15 |>.sub_const 9)
    convert hmul using 1
    dsimp only [Pi.pow_apply]
    ring
  have h1 : HasDerivAt (fun s ↦ 1 + (x - s) ^ 2) (-2 * (x - y)) y := by
    have hp := (hr.pow 2).const_add 1
    convert hp using 1; ring
  have hden : HasDerivAt (fun s ↦ (1 + (x - s) ^ 2) ^ 5)
      (5 * (1 + (x - y) ^ 2) ^ 4 * (-2 * (x - y))) y := h1.pow 5
  have hne : (1 + (x - y) ^ 2) ^ 5 ≠ 0 := pow_ne_zero 5 (one_add_sq_ne_zero _)
  have h3 := hnum.div hden hne
  convert h3 using 1
  · rfl
  · unfold exampleLaplacianD2x
    have hbase : 1 + (x - y) ^ 2 ≠ 0 := one_add_sq_ne_zero _
    field_simp [hbase]
    ring

end SpatialKernelDerivatives

/-! ### 2. 3-Point Equispaced Grid Gram Matrix, PN Stencil, and Error Covariance -/

section ThreePointGrid

/-- Equispaced 3-point spatial grid $\mathbb{X} = (0, 1, 2) \in \mathbb{R}^{\mathrm{Fin}\,3}$. -/
def exampleGrid : Fin 3 → ℝ := ![0, 1, 2]

/-- Closed-form inverse of `kernelGramMatrix exampleSpatialKernel exampleGrid`. -/
def exampleGridGramInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 0 => 3125 / 2928
    | 0, 1 => -50 / 183
    | 0, 2 => 25 / 976
    | 1, 0 => -50 / 183
    | 1, 1 => 208 / 183
    | 1, 2 => -50 / 183
    | 2, 0 => 25 / 976
    | 2, 1 => -50 / 183
    | 2, 2 => 3125 / 2928

private lemma exampleGridGram_entries :
    kernelGramMatrix exampleSpatialKernel exampleGrid =
      Matrix.of fun
        | (0 : Fin 3), (0 : Fin 3) => (1 : ℝ)
        | 0, 1 => 1 / 4
        | 0, 2 => 1 / 25
        | 1, 0 => 1 / 4
        | 1, 1 => 1
        | 1, 2 => 1 / 4
        | 2, 0 => 1 / 25
        | 2, 1 => 1 / 4
        | 2, 2 => 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kernelGramMatrix_apply, exampleSpatialKernel, exampleGrid] <;> norm_num

/-- The $3 \times 3$ kernel Gram matrix $K = k_x(\mathbb{X}, \mathbb{X})$ on `exampleGrid` is
symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_exampleGridGram :
    (kernelGramMatrix exampleSpatialKernel exampleGrid).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext i j; rw [exampleGridGram_entries]
    fin_cases i <;> fin_cases j <;> simp
  · have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra! h
      exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])
    have hquad : star v ⬝ᵥ kernelGramMatrix exampleSpatialKernel exampleGrid *ᵥ v =
        (v 0 + (1 / 4 : ℝ) * v 1 + (1 / 25 : ℝ) * v 2) ^ 2 +
          (15 / 16 : ℝ) * (v 1 + (32 / 125 : ℝ) * v 2) ^ 2 +
          (2928 / 3125 : ℝ) * (v 2) ^ 2 := by
      rw [exampleGridGram_entries]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.of_apply, Fin.isValue]
      norm_num; ring
    rw [hquad]
    by_cases hv2 : v 2 ≠ 0
    · have : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero hv2
      nlinarith [sq_nonneg (v 0 + (1 / 4 : ℝ) * v 1 + (1 / 25 : ℝ) * v 2),
        sq_nonneg (v 1 + (32 / 125 : ℝ) * v 2)]
    · push Not at hv2
      by_cases hv1 : v 1 ≠ 0
      · have : 0 < (v 1 + (32 / 125 : ℝ) * v 2) ^ 2 :=
          sq_pos_of_ne_zero (by simp [hv2, hv1])
        nlinarith [sq_nonneg (v 0 + (1 / 4 : ℝ) * v 1 + (1 / 25 : ℝ) * v 2), sq_nonneg (v 2)]
      · push Not at hv1
        have hv0 : v 0 ≠ 0 := by
          rcases hne with h0 | h1 | h2
          · exact h0
          · exact absurd hv1 h1
          · exact absurd hv2 h2
        have : 0 < (v 0 + (1 / 4 : ℝ) * v 1 + (1 / 25 : ℝ) * v 2) ^ 2 :=
          sq_pos_of_ne_zero (by simp [hv2, hv1, hv0])
        nlinarith [sq_nonneg (v 1 + (32 / 125 : ℝ) * v 2), sq_nonneg (v 2)]

/-- `kernelGramMatrix exampleSpatialKernel exampleGrid` is invertible (`IsUnit`). -/
theorem isUnit_exampleGridGram :
    IsUnit (kernelGramMatrix exampleSpatialKernel exampleGrid) :=
  posDef_exampleGridGram.isUnit

/-- Exact inverse formula `K⁻¹ = exampleGridGramInv`. -/
theorem exampleGridGram_inv_eq :
    (kernelGramMatrix exampleSpatialKernel exampleGrid)⁻¹ = exampleGridGramInv := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [exampleGridGram_entries]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, exampleGridGramInv] <;>
    norm_num

/-- Exact interior probabilistic finite-difference stencil at $x_1 = 1$:
$D_{1, \cdot} = (400 / 183,\ -932 / 183,\ 400 / 183)$. -/
theorem exampleLaplacianDiffMatrix_row_one :
    pnDiffMatrix exampleSpatialKernel exampleLaplacianDx exampleGrid 1 =
      ![400 / 183, -932 / 183, 400 / 183] := by
  ext j
  rw [pnDiffMatrix_def, exampleGridGram_inv_eq]
  fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, kernelGramMatrix_apply,
      exampleLaplacianDx, exampleGrid, exampleGridGramInv] <;>
    norm_num

private lemma exampleErrorCov_entries :
    pnErrorCov exampleSpatialKernel exampleLaplacianDx exampleLaplacianD2x exampleGrid =
      Matrix.of fun
        | (0 : Fin 3), (0 : Fin 3) => (1182104 / 22875 : ℝ)
        | 0, 1 => 110443 / 9150
        | 0, 2 => -1926456 / 953125
        | 1, 0 => 110443 / 9150
        | 1, 1 => 8648 / 183
        | 1, 2 => 110443 / 9150
        | 2, 0 => -1926456 / 953125
        | 2, 1 => 110443 / 9150
        | 2, 2 => 1182104 / 22875 := by
  ext i j
  rw [pnErrorCov_def, pnDiffMatrix_def, exampleGridGram_inv_eq, exampleGridGram_entries]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Function.swap,
      Fin.sum_univ_three, kernelGramMatrix_apply, exampleLaplacianDx, exampleLaplacianD2x,
      exampleGrid, exampleGridGramInv] <;>
    norm_num

/-- The spatial discretisation error covariance
$E = \mathrm{pnErrorCov}\;\mathrm{exampleSpatialKernel}\;\mathrm{exampleLaplacianDx}\;
\mathrm{exampleLaplacianD2x}\;\mathrm{exampleGrid}$ is strictly positive definite (`Matrix.PosDef`)
on the 3-point grid. -/
theorem posDef_exampleErrorCov :
    (pnErrorCov exampleSpatialKernel exampleLaplacianDx
      exampleLaplacianD2x exampleGrid).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext i j; rw [exampleErrorCov_entries]
    fin_cases i <;> fin_cases j <;> simp
  · have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra! h
      exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])
    set e00 : ℝ := 1182104 / 22875
    set e01 : ℝ := 110443 / 9150
    set e02 : ℝ := -1926456 / 953125
    set e11 : ℝ := 8648 / 183
    have hquad : star v ⬝ᵥ
        pnErrorCov exampleSpatialKernel exampleLaplacianDx exampleLaplacianD2x exampleGrid *ᵥ v =
        e00 * (v 0 + (e01 / e00) * v 1 + (e02 / e00) * v 2) ^ 2 +
          ((e00 * e11 - e01 ^ 2) / e00) *
            (v 1 + (e01 * (e00 - e02) / (e00 * e11 - e01 ^ 2)) * v 2) ^ 2 +
          ((e00 - e02) * (e11 * (e00 + e02) - 2 * e01 ^ 2) / (e00 * e11 - e01 ^ 2)) *
            (v 2) ^ 2 := by
      rw [exampleErrorCov_entries]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.of_apply, Fin.isValue, e00, e01, e02, e11]
      norm_num; ring
    rw [hquad]
    have hc1 : 0 < e00 := by norm_num [e00]
    have hc2 : 0 < (e00 * e11 - e01 ^ 2) / e00 := by norm_num [e00, e01, e11]
    have hc3 : 0 < (e00 - e02) * (e11 * (e00 + e02) - 2 * e01 ^ 2) /
        (e00 * e11 - e01 ^ 2) := by
      norm_num [e00, e01, e02, e11]
    by_cases hv2 : v 2 ≠ 0
    · have : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero hv2
      nlinarith [sq_nonneg (v 0 + (e01 / e00) * v 1 + (e02 / e00) * v 2),
        sq_nonneg (v 1 + (e01 * (e00 - e02) / (e00 * e11 - e01 ^ 2)) * v 2)]
    · push Not at hv2
      by_cases hv1 : v 1 ≠ 0
      · have : 0 < (v 1 + (e01 * (e00 - e02) / (e00 * e11 - e01 ^ 2)) * v 2) ^ 2 :=
          sq_pos_of_ne_zero (by simp [hv2, hv1])
        nlinarith [sq_nonneg (v 0 + (e01 / e00) * v 1 + (e02 / e00) * v 2), sq_nonneg (v 2)]
      · push Not at hv1
        have hv0 : v 0 ≠ 0 := by
          rcases hne with h0 | h1 | h2
          · exact h0
          · exact absurd hv1 h1
          · exact absurd hv2 h2
        have : 0 < (v 0 + (e01 / e00) * v 1 + (e02 / e00) * v 2) ^ 2 :=
          sq_pos_of_ne_zero (by simp [hv2, hv1, hv0])
        nlinarith [sq_nonneg (v 1 + (e01 * (e00 - e02) / (e00 * e11 - e01 ^ 2)) * v 2),
          sq_nonneg (v 2)]

/-- Non-degeneracy of the discretisation error covariance: $E \ne 0$ (with interior variance
$E_{1, 1} = 8648 / 183 > 0$). -/
theorem exampleErrorCov_ne_zero :
    pnErrorCov exampleSpatialKernel exampleLaplacianDx exampleLaplacianD2x exampleGrid ≠ 0 := by
  intro h0
  have h11 := congr_fun (congr_fun h0 1) 1
  rw [exampleErrorCov_entries] at h11
  norm_num at h11

/-- **End-to-end non-degenerate PNMOL pipeline witness on `Fin 3`**:
For the 1D Laplacian $\mathcal{D} = \partial_{xx}$ on `exampleGrid = ![0, 1, 2]` with the rational
quadratic kernel `exampleSpatialKernel` and a Wiener temporal SDE ($d = \mathrm{Fin}\,1$, $A = 0$,
$B = 1$, $h = 1/10 > 0$), all structural PNMOL invariants hold simultaneously:
1. `IsUnit K` and `E.PosDef` with `E ≠ 0`,
2. Exact kernel covariance decomposition $D K D^\top + E =
   \mathcal{D}^2 k_x(\mathbb{X}, \mathbb{X})$,
3. Positive semidefiniteness of the Kronecker error process noise covariance
   $\Sigma_\xi(h) \succeq 0$,
4. Global minimality of the positive quasi-MLE output scale $\hat{\gamma}^2 > 0$. -/
theorem exampleHeatEndToEnd :
    let K := kernelGramMatrix exampleSpatialKernel exampleGrid
    let D := pnDiffMatrix exampleSpatialKernel exampleLaplacianDx exampleGrid
    let E := pnErrorCov exampleSpatialKernel exampleLaplacianDx exampleLaplacianD2x exampleGrid
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Fin 1 → ℝ := fun _ ↦ 1
    let m : ℕ → Fin 3 → ℝ := fun _ _ ↦ 1
    IsUnit K ∧ E.PosDef ∧ E ≠ 0 ∧
      D * K * Dᵀ + E = kernelGramMatrix exampleLaplacianD2x exampleGrid ∧
      (errorProcessNoiseCov A B exampleSpatialKernel exampleLaplacianDx
        exampleLaplacianD2x exampleGrid (1 / 10 : ℝ)).PosSemidef ∧
      0 < quasiMleOutputScaleSq 0 (fun _ ↦ 1) m ∧
      ∀ γ : ℝ, γ ≠ 0 →
        pnmolQuasiNegLogLik 0 (fun _ ↦ 1) m
          (Real.sqrt (quasiMleOutputScaleSq 0 (fun _ ↦ 1) m)) ≤
          pnmolQuasiNegLogLik 0 (fun _ ↦ 1) m γ := by
  intro K D E A B m
  have hQ : 0 < ∑ k ∈ Finset.range 1,
      dotProduct (m k) (((1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ m k) := by
    simp only [Finset.range_one, Finset.sum_singleton, inv_one, Matrix.one_mulVec,
      dotProduct, Fin.sum_univ_three, m]
    norm_num
  have hγhat : 0 < quasiMleOutputScaleSq 0 (fun _ ↦ 1) m := by
    rw [quasiMleOutputScaleSq_def]
    have hcard : (Fintype.card (Fin 3) : ℝ) * ((0 + 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [hcard]
    linarith
  refine ⟨isUnit_exampleGridGram, posDef_exampleErrorCov, exampleErrorCov_ne_zero,
    pnDiffMatrix_mul_add_pnErrorCov exampleSpatialKernel exampleLaplacianDx
      exampleLaplacianD2x exampleGrid,
    posSemidef_errorProcessNoiseCov A B exampleLaplacianDx
      exampleLaplacianD2x exampleGrid (by norm_num) posDef_exampleErrorCov.posSemidef,
    hγhat,
    fun γ hγ ↦ pnmolQuasiNegLogLik_ge_quasiMle 0 (fun _ ↦ 1) m hQ hγ⟩

end ThreePointGrid

end Papers.arxiv_2110_11847
