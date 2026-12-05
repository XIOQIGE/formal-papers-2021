module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062, https://arxiv.org/abs/2107.13062, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_13062.LocalParameterization

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotation-Free Kirchhoff--Love Shell Kinematics and Surface Curvature Benchmarks

Formalization of Section 2.2 (*Thin Shell Kinematics*) and Section 4.1 (*Geometry Tests*) of
Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, and Yuri Bazilevs,
*A General-Purpose, Inelastic, Rotation-Free Kirchhoff--Love Shell Formulation for Peridynamics*
(`arXiv:2107.13062`, `main.tex`).

## Main declarations

* **Kirchhoff--Love kinematic operators**:
  `Papers.arxiv_2107_13062.shellNormalVec`, `Papers.arxiv_2107_13062.shellPos3D`,
  `Papers.arxiv_2107_13062.shellAuxA`,
  `Papers.arxiv_2107_13062.shellAuxB1`, `Papers.arxiv_2107_13062.shellAuxB2`,
  `Papers.arxiv_2107_13062.shellNormalRateVec`, `Papers.arxiv_2107_13062.shellVel3D`,
  `Papers.arxiv_2107_13062.shellAuxADeriv`, `Papers.arxiv_2107_13062.shellAuxB1Deriv`,
  `Papers.arxiv_2107_13062.shellAuxB2Deriv`, `Papers.arxiv_2107_13062.shellVelParamGrad3D`,
  `Papers.arxiv_2107_13062.shellJacobian3D`, `Papers.arxiv_2107_13062.shellSpatialVelGrad3D`,
  `Papers.arxiv_2107_13062.det_shellJacobian3D_zero`,
  `Papers.arxiv_2107_13062.exists_pos_det_shellJacobian3D_through_thickness`.
* **Differential calculus derivations**: `Papers.arxiv_2107_13062.hasDerivAt_shellNormalVec`,
  `Papers.arxiv_2107_13062.hasDerivAt_shellAuxA_apply`,
  `Papers.arxiv_2107_13062.hasDerivAt_shellAuxB1_apply`,
  `Papers.arxiv_2107_13062.hasDerivAt_shellAuxB2_apply`,
  `Papers.arxiv_2107_13062.hasDerivAt_shellVel3D_time`,
  `Papers.arxiv_2107_13062.hasDerivAt_shellPos3D_inPlane`,
  `Papers.arxiv_2107_13062.hasDerivAt_shellVel3D_inPlane`,
  `Papers.arxiv_2107_13062.eq_shellSpatialVelGrad3D_of_hasFDerivAt`.
* **Geometry benchmarks: RMS error and principal curvatures**:
  `Papers.arxiv_2107_13062.rmsScalarError`, `Papers.arxiv_2107_13062.rmsVecError`,
  `Papers.arxiv_2107_13062.surfaceGaussianCurvature`,
  `Papers.arxiv_2107_13062.surfaceMeanCurvature`,
  `Papers.arxiv_2107_13062.sub_surfaceGaussianCurvature_nonneg`,
  `Papers.arxiv_2107_13062.principalCurvatureMax`,
  `Papers.arxiv_2107_13062.principalCurvatureMin`, `Papers.arxiv_2107_13062.ellipticalCylinder`,
  `Papers.arxiv_2107_13062.principalCurvatures_ellipticalCylinder`,
  `Papers.arxiv_2107_13062.revolutionSurface`,
  `Papers.arxiv_2107_13062.curvatures_revolutionSurface`.

## Source correspondence

* `main.tex`:
  * Section 2.2 (`\label{sec:kinematics}`, lines 219--366): `\label{eqn:x3d}`, `\label{eqn:defF}`.
  * Section 4.1 (`\label{sec:geometry_tests}`, lines 1151--1194): RMS error (Eq. (38), line 1168),
    principal curvatures, elliptical cylinder, and vase
    surface of revolution.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2107_13062

/-! ### Column-assembled $3 \times 3$ matrices and continuous linear action -/

/-- Assemble a $3 \times 3$ matrix `Mat3` from its three column vectors `c0, c1, c2 : Vec3`. -/
def colMat3 (c0 c1 c2 : Vec3) : Mat3 := Matrix.of fun i j ↦ ![c0 i, c1 i, c2 i] j
theorem colMat3_def (c0 c1 c2 : Vec3) :
    colMat3 c0 c1 c2 = Matrix.of fun i j ↦ ![c0 i, c1 i, c2 i] j := rfl
@[simp, grind =] theorem colMat3_apply_zero (c0 c1 c2 : Vec3) (i : Fin 3) :
    colMat3 c0 c1 c2 i 0 = c0 i := rfl
@[simp, grind =] theorem colMat3_apply_one (c0 c1 c2 : Vec3) (i : Fin 3) :
    colMat3 c0 c1 c2 i 1 = c1 i := rfl
@[simp, grind =] theorem colMat3_apply_two (c0 c1 c2 : Vec3) (i : Fin 3) :
    colMat3 c0 c1 c2 i 2 = c2 i := rfl

/-- Determinant of `colMat3 c0 c1 c2` as the scalar triple product
$\langle \mathbf{c}_0 \times \mathbf{c}_1, \mathbf{c}_2 \rangle$. -/
theorem det_colMat3 (c0 c1 c2 : Vec3) : (colMat3 c0 c1 c2).det = ⟪cross3 c0 c1, c2⟫_ℝ := by
  rw [Matrix.det_fin_three, inner_vec3_eq_coord, cross3_apply_zero, cross3_apply_one,
    cross3_apply_two]
  simp only [Fin.isValue, colMat3_apply_zero, colMat3_apply_one, colMat3_apply_two]; ring

/-- Continuous linear endomorphism on `Vec3` induced by `M : Mat3`. -/
noncomputable def vec3CLM (M : Mat3) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
@[simp, grind =] theorem vec3CLM_apply (M : Mat3) (v : Vec3) : vec3CLM M v = matMulVec3 M v := rfl
theorem vec3CLM_injective {M N : Mat3} (h : vec3CLM M = vec3CLM N) : M = N := by
  ext i j; let ej : Vec3 := EuclideanSpace.single j 1
  have hij := congrArg (fun w : Vec3 ↦ w i) (congrArg (fun L : Vec3 →L[ℝ] Vec3 ↦ L ej) h)
  simpa only [vec3CLM_apply, matMulVec3_apply, ej, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hij

/-! ### Kirchhoff--Love director, auxiliary tensors, and 3D kinematics -/

/-- Unit surface normal vector $\mathbf{n} = \|\mathbf{x}_{,\xi_1} \times \mathbf{x}_{,\xi_2}\|^{-1}
(\mathbf{x}_{,\xi_1} \times \mathbf{x}_{,\xi_2})$ from in-plane tangent vectors `dx1, dx2`. -/
noncomputable def shellNormalVec (dx1 dx2 : Vec3) : Vec3 :=
  (‖cross3 dx1 dx2‖)⁻¹ • cross3 dx1 dx2
theorem shellNormalVec_def (dx1 dx2 : Vec3) :
    shellNormalVec dx1 dx2 = (‖cross3 dx1 dx2‖)⁻¹ • cross3 dx1 dx2 := rfl
@[simp, grind =] theorem shellNormalVec_apply (dx1 dx2 : Vec3) (i : Fin 3) :
    shellNormalVec dx1 dx2 i = (‖cross3 dx1 dx2‖)⁻¹ * cross3 dx1 dx2 i := rfl

/-- When `cross3 dx1 dx2 ≠ 0`, `shellNormalVec dx1 dx2` has unit Euclidean norm. -/
theorem norm_shellNormalVec {dx1 dx2 : Vec3} (hc : cross3 dx1 dx2 ≠ 0) :
    ‖shellNormalVec dx1 dx2‖ = 1 := by
  have hn : ‖cross3 dx1 dx2‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [shellNormalVec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]

/-- Rescaling `shellNormalVec dx1 dx2` by `‖cross3 dx1 dx2‖` recovers `cross3 dx1 dx2`. -/
theorem smul_norm_shellNormalVec (dx1 dx2 : Vec3) :
    ‖cross3 dx1 dx2‖ • shellNormalVec dx1 dx2 = cross3 dx1 dx2 := by
  by_cases hc : cross3 dx1 dx2 = 0
  · simp only [shellNormalVec_def, hc, norm_zero, _root_.inv_zero, zero_smul]
  · rw [shellNormalVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_smul]

@[simp, grind =] theorem inner_shellNormalVec_left (dx1 dx2 : Vec3) :
    ⟪shellNormalVec dx1 dx2, dx1⟫_ℝ = 0 := by
  rw [shellNormalVec_def, real_inner_smul_left, real_inner_comm dx1, inner_self_left_cross3,
    mul_zero]
@[simp, grind =] theorem inner_shellNormalVec_right (dx1 dx2 : Vec3) :
    ⟪shellNormalVec dx1 dx2, dx2⟫_ℝ = 0 := by
  rw [shellNormalVec_def, real_inner_smul_left, real_inner_comm dx2, inner_self_right_cross3,
    mul_zero]

/-- Three-dimensional Kirchhoff--Love position vector
$\mathbf{x}^{\mathrm{3D}} = \mathbf{x}^{\mathrm{2D}} + \frac{h}{2}\xi_3\,\mathbf{n}$. -/
noncomputable def shellPos3D (x2D : Vec3) (h xi3 : ℝ) (n : Vec3) : Vec3 := x2D + (h / 2 * xi3) • n
theorem shellPos3D_def (x2D : Vec3) (h xi3 : ℝ) (n : Vec3) :
    shellPos3D x2D h xi3 n = x2D + (h / 2 * xi3) • n := rfl
@[simp, grind =] theorem shellPos3D_apply (x2D : Vec3) (h xi3 : ℝ) (n : Vec3) (i : Fin 3) :
    shellPos3D x2D h xi3 n i = x2D i + h / 2 * xi3 * n i := rfl
@[simp, grind =] theorem shellPos3D_zero_xi3 (x2D : Vec3) (h : ℝ) (n : Vec3) :
    shellPos3D x2D h 0 n = x2D := by simp only [shellPos3D_def, mul_zero, zero_smul, add_zero]

/-- Scaled normal-plane projection tensor
$\mathbf{A} = \|\mathbf{x}_{,\xi_1} \times \mathbf{x}_{,\xi_2}\|^{-1}
(\mathbf{I} - \mathbf{n} \otimes \mathbf{n})$. -/
noncomputable def shellAuxA (dx1 dx2 : Vec3) : Mat3 :=
  (‖cross3 dx1 dx2‖)⁻¹ • (1 - outer3 (shellNormalVec dx1 dx2) (shellNormalVec dx1 dx2))
theorem shellAuxA_def (dx1 dx2 : Vec3) : shellAuxA dx1 dx2 =
    (‖cross3 dx1 dx2‖)⁻¹ • (1 - outer3 (shellNormalVec dx1 dx2) (shellNormalVec dx1 dx2)) := rfl
@[simp, grind =] theorem shellAuxA_apply (dx1 dx2 : Vec3) (i j : Fin 3) :
    shellAuxA dx1 dx2 i j = (‖cross3 dx1 dx2‖)⁻¹ *
      ((1 : Mat3) i j - shellNormalVec dx1 dx2 i * shellNormalVec dx1 dx2 j) := rfl
/-- The auxiliary projection tensor `shellAuxA dx1 dx2` is symmetric. -/
theorem isSymm_shellAuxA (dx1 dx2 : Vec3) : (shellAuxA dx1 dx2).IsSymm := by
  ext i j; simp only [transpose_apply, shellAuxA_apply, Matrix.one_apply, eq_comm, mul_comm]
theorem matMulVec3_shellAuxA (dx1 dx2 w : Vec3) :
    matMulVec3 (shellAuxA dx1 dx2) w =
      (‖cross3 dx1 dx2‖)⁻¹ • (w - ⟪shellNormalVec dx1 dx2, w⟫_ℝ • shellNormalVec dx1 dx2) := by
  ext i; simp only [shellAuxA_def, matMulVec3_smul_left, PiLp.smul_apply, smul_eq_mul]; congr 1
  have hsub : (1 : Mat3) - outer3 (shellNormalVec dx1 dx2) (shellNormalVec dx1 dx2) =
      1 + (-1 : ℝ) • outer3 (shellNormalVec dx1 dx2) (shellNormalVec dx1 dx2) := by
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsub, matMulVec3_add_left, matMulVec3_one, matMulVec3_smul_left, matMulVec3_outer3]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
@[simp, grind =] theorem matMulVec3_shellAuxA_normal (dx1 dx2 : Vec3) :
    matMulVec3 (shellAuxA dx1 dx2) (shellNormalVec dx1 dx2) = 0 := by
  by_cases hc : cross3 dx1 dx2 = 0
  · simp only [shellNormalVec_def, hc, smul_zero, matMulVec3_zero_right]
  · rw [matMulVec3_shellAuxA, real_inner_self_eq_norm_sq, norm_shellNormalVec hc, one_pow,
      one_smul, sub_self, smul_zero]
/-- On any vector `w` orthogonal to `shellNormalVec dx1 dx2`, `shellAuxA dx1 dx2` scales by
`(‖cross3 dx1 dx2‖)⁻¹`. -/
theorem matMulVec3_shellAuxA_of_orth {dx1 dx2 w : Vec3}
    (hw : ⟪shellNormalVec dx1 dx2, w⟫_ℝ = 0) :
    matMulVec3 (shellAuxA dx1 dx2) w = (‖cross3 dx1 dx2‖)⁻¹ • w := by
  rw [matMulVec3_shellAuxA, hw, zero_smul, sub_zero]

/-- First auxiliary director-rate coupling tensor $B^1_{ik} = A_{ij}\,\epsilon_{jkl}\,(dx_2)_l$. -/
noncomputable def shellAuxB1 (dx1 dx2 : Vec3) : Mat3 :=
  Matrix.of fun i k ↦ ∑ j : Fin 3, ∑ l : Fin 3, shellAuxA dx1 dx2 i j * leviCivita j k l * dx2 l
theorem shellAuxB1_def (dx1 dx2 : Vec3) : shellAuxB1 dx1 dx2 = Matrix.of fun i k ↦
    ∑ j : Fin 3, ∑ l : Fin 3, shellAuxA dx1 dx2 i j * leviCivita j k l * dx2 l := rfl
@[simp, grind =] theorem shellAuxB1_apply (dx1 dx2 : Vec3) (i k : Fin 3) :
    shellAuxB1 dx1 dx2 i k =
      ∑ j : Fin 3, ∑ l : Fin 3, shellAuxA dx1 dx2 i j * leviCivita j k l * dx2 l := rfl
/-- Second auxiliary director-rate coupling tensor $B^2_{il} = A_{ij}\,\epsilon_{jkl}\,(dx_1)_k$. -/
noncomputable def shellAuxB2 (dx1 dx2 : Vec3) : Mat3 :=
  Matrix.of fun i l ↦ ∑ j : Fin 3, ∑ k : Fin 3, shellAuxA dx1 dx2 i j * leviCivita j k l * dx1 k
theorem shellAuxB2_def (dx1 dx2 : Vec3) : shellAuxB2 dx1 dx2 = Matrix.of fun i l ↦
    ∑ j : Fin 3, ∑ k : Fin 3, shellAuxA dx1 dx2 i j * leviCivita j k l * dx1 k := rfl
@[simp, grind =] theorem shellAuxB2_apply (dx1 dx2 : Vec3) (i l : Fin 3) :
    shellAuxB2 dx1 dx2 i l =
      ∑ j : Fin 3, ∑ k : Fin 3, shellAuxA dx1 dx2 i j * leviCivita j k l * dx1 k := rfl
/-- Action identity $\mathbf{B}^1 \mathbf{w} =
\mathbf{A}(\mathbf{w} \times \mathbf{x}_{,\xi_2})$. -/
theorem matMulVec3_shellAuxB1 (dx1 dx2 w : Vec3) :
    matMulVec3 (shellAuxB1 dx1 dx2) w = matMulVec3 (shellAuxA dx1 dx2) (cross3 w dx2) := by
  ext i; simp only [matMulVec3_apply, shellAuxB1_apply, cross3_apply_eq_sum_leviCivita,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring
/-- Action identity $\mathbf{B}^2 \mathbf{w} =
\mathbf{A}(\mathbf{x}_{,\xi_1} \times \mathbf{w})$. -/
theorem matMulVec3_shellAuxB2 (dx1 dx2 w : Vec3) :
    matMulVec3 (shellAuxB2 dx1 dx2) w = matMulVec3 (shellAuxA dx1 dx2) (cross3 dx1 w) := by
  ext i; simp only [matMulVec3_apply, shellAuxB2_apply, cross3_apply_eq_sum_leviCivita,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Material rate of the unit director
$\dot{\mathbf{n}} = \mathbf{B}^1 \mathbf{v}^{\mathrm{2D}}_{,\xi_1} +
\mathbf{B}^2 \mathbf{v}^{\mathrm{2D}}_{,\xi_2}$. -/
noncomputable def shellNormalRateVec (dx1 dx2 dv1 dv2 : Vec3) : Vec3 :=
  matMulVec3 (shellAuxB1 dx1 dx2) dv1 + matMulVec3 (shellAuxB2 dx1 dx2) dv2
theorem shellNormalRateVec_def (dx1 dx2 dv1 dv2 : Vec3) : shellNormalRateVec dx1 dx2 dv1 dv2 =
    matMulVec3 (shellAuxB1 dx1 dx2) dv1 + matMulVec3 (shellAuxB2 dx1 dx2) dv2 := rfl
/-- Equivalence between index-contracted $\mathbf{B}^1 \mathbf{v}_{,\xi_1} +
\mathbf{B}^2 \mathbf{v}_{,\xi_2}$ and vector cross-product form
$\mathbf{A}(\mathbf{v}_{,\xi_1} \times \mathbf{x}_{,\xi_2} +
\mathbf{x}_{,\xi_1} \times \mathbf{v}_{,\xi_2})$. -/
theorem shellNormalRateVec_eq_shellAuxA_cross3 (dx1 dx2 dv1 dv2 : Vec3) :
    shellNormalRateVec dx1 dx2 dv1 dv2 =
      matMulVec3 (shellAuxA dx1 dx2) (cross3 dv1 dx2 + cross3 dx1 dv2) := by
  rw [shellNormalRateVec_def, matMulVec3_shellAuxB1, matMulVec3_shellAuxB2, ← matMulVec3_add]
@[simp, grind =] theorem inner_shellNormalVec_shellNormalRateVec (dx1 dx2 dv1 dv2 : Vec3) :
    ⟪shellNormalVec dx1 dx2, shellNormalRateVec dx1 dx2 dv1 dv2⟫_ℝ = 0 := by
  rw [shellNormalRateVec_eq_shellAuxA_cross3, real_inner_comm, inner_matMulVec3_left,
    (isSymm_shellAuxA dx1 dx2).eq, matMulVec3_shellAuxA_normal, inner_zero_right]

/-- Three-dimensional Kirchhoff--Love velocity vector
$\mathbf{v}^{\mathrm{3D}} = \mathbf{v}^{\mathrm{2D}} + \frac{h}{2}\xi_3\,\dot{\mathbf{n}}$. -/
noncomputable def shellVel3D (v2D : Vec3) (h xi3 : ℝ) (nDot : Vec3) : Vec3 :=
  v2D + (h / 2 * xi3) • nDot
theorem shellVel3D_def (v2D : Vec3) (h xi3 : ℝ) (nDot : Vec3) :
    shellVel3D v2D h xi3 nDot = v2D + (h / 2 * xi3) • nDot := rfl
@[simp, grind =] theorem shellVel3D_apply (v2D : Vec3) (h xi3 : ℝ) (nDot : Vec3) (i : Fin 3) :
    shellVel3D v2D h xi3 nDot i = v2D i + h / 2 * xi3 * nDot i := rfl
/-- Componentwise expansion of `shellVel3D` with `shellNormalRateVec` in terms of `shellAuxB1`
and `shellAuxB2`. -/
theorem shellVel3D_shellNormalRateVec_apply (v2D dx1 dx2 dv1 dv2 : Vec3) (h xi3 : ℝ) (i : Fin 3) :
    shellVel3D v2D h xi3 (shellNormalRateVec dx1 dx2 dv1 dv2) i =
      v2D i + h / 2 * xi3 * (∑ k : Fin 3, shellAuxB1 dx1 dx2 i k * dv1 k +
        ∑ l : Fin 3, shellAuxB2 dx1 dx2 i l * dv2 l) := by
  simp only [shellVel3D_apply, shellNormalRateVec_def, PiLp.add_apply, matMulVec3_apply]

/-! ### Parametric derivatives of auxiliary tensors, Jacobian, and spatial velocity gradient -/

/-- Parametric partial derivative $A_{ip,\xi_j}$ of `shellAuxA` along `j : Fin 2`. -/
noncomputable def shellAuxADeriv (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (j : Fin 2) : Mat3 :=
  Matrix.of fun i p ↦ -∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
    leviCivita k l m * ((shellAuxA dx1 dx2 i k * shellNormalVec dx1 dx2 p +
        shellAuxA dx1 dx2 p k * shellNormalVec dx1 dx2 i +
        shellAuxA dx1 dx2 i p * shellNormalVec dx1 dx2 k) / ‖cross3 dx1 dx2‖) *
      (d2x 0 j l * dx2 m + dx1 l * d2x 1 j m)

theorem shellAuxADeriv_def (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (j : Fin 2) :
    shellAuxADeriv dx1 dx2 d2x j = Matrix.of fun i p ↦ -∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      leviCivita k l m * ((shellAuxA dx1 dx2 i k * shellNormalVec dx1 dx2 p +
          shellAuxA dx1 dx2 p k * shellNormalVec dx1 dx2 i +
          shellAuxA dx1 dx2 i p * shellNormalVec dx1 dx2 k) / ‖cross3 dx1 dx2‖) *
        (d2x 0 j l * dx2 m + dx1 l * d2x 1 j m) := rfl
@[simp, grind =] theorem shellAuxADeriv_apply (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (j : Fin 2) (i p : Fin 3) :
    shellAuxADeriv dx1 dx2 d2x j i p = -∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      leviCivita k l m * ((shellAuxA dx1 dx2 i k * shellNormalVec dx1 dx2 p +
          shellAuxA dx1 dx2 p k * shellNormalVec dx1 dx2 i +
          shellAuxA dx1 dx2 i p * shellNormalVec dx1 dx2 k) / ‖cross3 dx1 dx2‖) *
        (d2x 0 j l * dx2 m + dx1 l * d2x 1 j m) := rfl
/-- Parametric partial derivative $B^1_{ik,\xi_j}$ of `shellAuxB1` along `j : Fin 2`. -/
noncomputable def shellAuxB1Deriv (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (j : Fin 2) :
    Mat3 := Matrix.of fun i k ↦ ∑ p : Fin 3, ∑ l : Fin 3,
  leviCivita p k l * (shellAuxADeriv dx1 dx2 d2x j i p * dx2 l + shellAuxA dx1 dx2 i p * d2x 1 j l)
theorem shellAuxB1Deriv_def (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (j : Fin 2) :
    shellAuxB1Deriv dx1 dx2 d2x j = Matrix.of fun i k ↦ ∑ p : Fin 3, ∑ l : Fin 3,
      leviCivita p k l *
        (shellAuxADeriv dx1 dx2 d2x j i p * dx2 l + shellAuxA dx1 dx2 i p * d2x 1 j l) := rfl
@[simp, grind =] theorem shellAuxB1Deriv_apply (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (j : Fin 2) (i k : Fin 3) :
    shellAuxB1Deriv dx1 dx2 d2x j i k = ∑ p : Fin 3, ∑ l : Fin 3,
      leviCivita p k l *
        (shellAuxADeriv dx1 dx2 d2x j i p * dx2 l + shellAuxA dx1 dx2 i p * d2x 1 j l) := rfl
/-- Parametric partial derivative $B^2_{il,\xi_j}$ of `shellAuxB2` along `j : Fin 2`. -/
noncomputable def shellAuxB2Deriv (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (j : Fin 2) :
    Mat3 := Matrix.of fun i l ↦ ∑ p : Fin 3, ∑ k : Fin 3,
  leviCivita p k l * (shellAuxADeriv dx1 dx2 d2x j i p * dx1 k + shellAuxA dx1 dx2 i p * d2x 0 j k)
theorem shellAuxB2Deriv_def (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (j : Fin 2) :
    shellAuxB2Deriv dx1 dx2 d2x j = Matrix.of fun i l ↦ ∑ p : Fin 3, ∑ k : Fin 3,
      leviCivita p k l *
        (shellAuxADeriv dx1 dx2 d2x j i p * dx1 k + shellAuxA dx1 dx2 i p * d2x 0 j k) := rfl
@[simp, grind =] theorem shellAuxB2Deriv_apply (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (j : Fin 2) (i l : Fin 3) :
    shellAuxB2Deriv dx1 dx2 d2x j i l = ∑ p : Fin 3, ∑ k : Fin 3,
      leviCivita p k l *
        (shellAuxADeriv dx1 dx2 d2x j i p * dx1 k + shellAuxA dx1 dx2 i p * d2x 0 j k) := rfl
/-- In-plane parametric derivative $\mathbf{v}^{\mathrm{3D}}_{,\xi_j}$ ($j \in \{0, 1\}$). -/
noncomputable def shellVelInPlaneDeriv (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (dv1 dv2 : Vec3) (d2v : Fin 2 → Fin 2 → Vec3) (h xi3 : ℝ) (j : Fin 2) : Vec3 :=
  (![dv1, dv2] j) + (h / 2 * xi3) • (matMulVec3 (shellAuxB1Deriv dx1 dx2 d2x j) dv1 +
    matMulVec3 (shellAuxB1 dx1 dx2) (d2v 0 j) + matMulVec3 (shellAuxB2Deriv dx1 dx2 d2x j) dv2 +
    matMulVec3 (shellAuxB2 dx1 dx2) (d2v 1 j))
/-- Parametric 3D velocity gradient $\nabla_{\boldsymbol\xi} \mathbf{v}^{\mathrm{3D}}$ with columns
$(\mathbf{v}^{\mathrm{3D}}_{,\xi_1}, \mathbf{v}^{\mathrm{3D}}_{,\xi_2},
\frac{h}{2}\dot{\mathbf{n}})$. -/
noncomputable def shellVelParamGrad3D (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (dv1 dv2 : Vec3) (d2v : Fin 2 → Fin 2 → Vec3) (h xi3 : ℝ) : Mat3 :=
  colMat3 (shellVelInPlaneDeriv dx1 dx2 d2x dv1 dv2 d2v h xi3 0)
    (shellVelInPlaneDeriv dx1 dx2 d2x dv1 dv2 d2v h xi3 1)
    ((h / 2) • shellNormalRateVec dx1 dx2 dv1 dv2)
theorem shellVelParamGrad3D_def (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (dv1 dv2 : Vec3) (d2v : Fin 2 → Fin 2 → Vec3) (h xi3 : ℝ) :
    shellVelParamGrad3D dx1 dx2 d2x dv1 dv2 d2v h xi3 =
      colMat3 (shellVelInPlaneDeriv dx1 dx2 d2x dv1 dv2 d2v h xi3 0)
        (shellVelInPlaneDeriv dx1 dx2 d2x dv1 dv2 d2v h xi3 1)
        ((h / 2) • shellNormalRateVec dx1 dx2 dv1 dv2) := rfl
/-- In-plane parametric derivative $\mathbf{x}^{\mathrm{3D}}_{,\xi_j}$ ($j \in \{0, 1\}$). -/
noncomputable def shellPosInPlaneDeriv (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (h xi3 : ℝ) (j : Fin 2) : Vec3 :=
  (![dx1, dx2] j) + (h / 2 * xi3) •
    (matMulVec3 (shellAuxB1 dx1 dx2) (d2x 0 j) + matMulVec3 (shellAuxB2 dx1 dx2) (d2x 1 j))
/-- Three-dimensional parametric-to-physical Jacobian matrix $\mathbf{F}^{\mathrm{3D}}$ with columns
$(\mathbf{x}^{\mathrm{3D}}_{,\xi_1}, \mathbf{x}^{\mathrm{3D}}_{,\xi_2}, \frac{h}{2}\mathbf{n})$. -/
noncomputable def shellJacobian3D (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (h xi3 : ℝ) :
    Mat3 := colMat3 (shellPosInPlaneDeriv dx1 dx2 d2x h xi3 0)
  (shellPosInPlaneDeriv dx1 dx2 d2x h xi3 1) ((h / 2) • shellNormalVec dx1 dx2)
theorem shellJacobian3D_def (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (h xi3 : ℝ) :
    shellJacobian3D dx1 dx2 d2x h xi3 = colMat3 (shellPosInPlaneDeriv dx1 dx2 d2x h xi3 0)
      (shellPosInPlaneDeriv dx1 dx2 d2x h xi3 1) ((h / 2) • shellNormalVec dx1 dx2) := rfl
/-- Spatial 3D velocity gradient tensor
$\nabla \mathbf{v}^{\mathrm{3D}} = (\nabla_{\boldsymbol\xi} \mathbf{v}^{\mathrm{3D}})
(\mathbf{F}^{\mathrm{3D}})^{-1}$. -/
noncomputable def shellSpatialVelGrad3D (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (dv1 dv2 : Vec3) (d2v : Fin 2 → Fin 2 → Vec3) (h xi3 : ℝ) : Mat3 :=
  shellVelParamGrad3D dx1 dx2 d2x dv1 dv2 d2v h xi3 * (shellJacobian3D dx1 dx2 d2x h xi3)⁻¹
theorem shellSpatialVelGrad3D_def (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (dv1 dv2 : Vec3) (d2v : Fin 2 → Fin 2 → Vec3) (h xi3 : ℝ) :
    shellSpatialVelGrad3D dx1 dx2 d2x dv1 dv2 d2v h xi3 =
      shellVelParamGrad3D dx1 dx2 d2x dv1 dv2 d2v h xi3 * (shellJacobian3D dx1 dx2 d2x h xi3)⁻¹ :=
  rfl

/-- Polynomial expansion in $t = \frac{h}{2}\xi_3$ of
`(shellJacobian3D dx1 dx2 d2x h xi3).det`. -/
theorem det_shellJacobian3D_eq (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) (h xi3 : ℝ) :
    (shellJacobian3D dx1 dx2 d2x h xi3).det = (h / 2) * (‖cross3 dx1 dx2‖ +
      (h / 2 * xi3) * ⟪cross3 (matMulVec3 (shellAuxB1 dx1 dx2) (d2x 0 0) +
          matMulVec3 (shellAuxB2 dx1 dx2) (d2x 1 0)) dx2 +
        cross3 dx1 (matMulVec3 (shellAuxB1 dx1 dx2) (d2x 0 1) +
          matMulVec3 (shellAuxB2 dx1 dx2) (d2x 1 1)), shellNormalVec dx1 dx2⟫_ℝ +
      (h / 2 * xi3) ^ 2 * ⟪cross3 (matMulVec3 (shellAuxB1 dx1 dx2) (d2x 0 0) +
          matMulVec3 (shellAuxB2 dx1 dx2) (d2x 1 0))
        (matMulVec3 (shellAuxB1 dx1 dx2) (d2x 0 1) +
          matMulVec3 (shellAuxB2 dx1 dx2) (d2x 1 1)), shellNormalVec dx1 dx2⟫_ℝ) := by
  rw [shellJacobian3D_def, det_colMat3, shellPosInPlaneDeriv, shellPosInPlaneDeriv]
  simp only [Fin.isValue, cons_val_zero, cons_val_one]
  rw [real_inner_smul_right, cross3_add_left, cross3_add_right, cross3_add_right,
    cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right, smul_smul,
    inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, inner_add_left]
  have hc0 : ⟪cross3 dx1 dx2, shellNormalVec dx1 dx2⟫_ℝ = ‖cross3 dx1 dx2‖ := by
    by_cases hc : cross3 dx1 dx2 = 0
    · simp only [hc, inner_zero_left, norm_zero]
    · rw [shellNormalVec_def, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]
  rw [hc0]; ring

/-- **Midsurface Jacobian Determinant Formula**: at $\xi_3 = 0$,
$\det \mathbf{F}^{\mathrm{3D}} = \frac{h}{2} \|\mathbf{x}_{,\xi_1} \times \mathbf{x}_{,\xi_2}\|$. -/
@[simp, grind =] theorem det_shellJacobian3D_zero (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3)
    (h : ℝ) : (shellJacobian3D dx1 dx2 d2x h 0).det = (h / 2) * ‖cross3 dx1 dx2‖ := by
  rw [det_shellJacobian3D_eq]; ring

/-- Midsurface Jacobian positivity and invertibility for $h > 0$ and regular tangents. -/
theorem det_shellJacobian3D_zero_pos {dx1 dx2 : Vec3} (d2x : Fin 2 → Fin 2 → Vec3) {h : ℝ}
    (hh : 0 < h) (hc : cross3 dx1 dx2 ≠ 0) :
    0 < (shellJacobian3D dx1 dx2 d2x h 0).det ∧ IsUnit (shellJacobian3D dx1 dx2 d2x h 0).det := by
  have hpos : 0 < (shellJacobian3D dx1 dx2 d2x h 0).det := by
    rw [det_shellJacobian3D_zero]; exact mul_pos (half_pos hh) (norm_pos_iff.mpr hc)
  exact ⟨hpos, isUnit_iff_ne_zero.mpr hpos.ne'⟩

/-- **Through-Thickness Jacobian Positivity**: for any regular midsurface point
(`cross3 dx1 dx2 ≠ 0`) and curvature jet `d2x`, there exists `h₀ > 0` such that
`(shellJacobian3D dx1 dx2 d2x h xi3).det > 0` for all `h ∈ (0, h₀)` and `xi3 ∈ [-1, 1]`. -/
theorem exists_pos_det_shellJacobian3D_through_thickness {dx1 dx2 : Vec3}
    (d2x : Fin 2 → Fin 2 → Vec3) (hc : cross3 dx1 dx2 ≠ 0) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ xi3 ∈ Set.Icc (-1 : ℝ) 1,
      0 < (shellJacobian3D dx1 dx2 d2x h xi3).det := by
  let g0 := matMulVec3 (shellAuxB1 dx1 dx2) (d2x 0 0) + matMulVec3 (shellAuxB2 dx1 dx2) (d2x 1 0)
  let g1 := matMulVec3 (shellAuxB1 dx1 dx2) (d2x 0 1) + matMulVec3 (shellAuxB2 dx1 dx2) (d2x 1 1)
  let α := ⟪cross3 g0 dx2 + cross3 dx1 g1, shellNormalVec dx1 dx2⟫_ℝ
  let β := ⟪cross3 g0 g1, shellNormalVec dx1 dx2⟫_ℝ
  have hc_pos : 0 < ‖cross3 dx1 dx2‖ := norm_pos_iff.mpr hc
  let M : ℝ := 1 + |α| + |β|
  have hM_pos : 0 < M := by positivity
  refine ⟨min 2 (‖cross3 dx1 dx2‖ / M), lt_min two_pos (div_pos hc_pos hM_pos), ?_⟩
  intro h hh xi3 hxi3
  let t : ℝ := h / 2 * xi3
  have ht_abs : |t| ≤ h / 2 := by
    rw [abs_mul, abs_of_pos (half_pos hh.1)]
    exact mul_le_of_le_one_right (half_pos hh.1).le (abs_le.mpr ⟨hxi3.1, hxi3.2⟩)
  have hh_lt2 : h < 2 := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_ltM : h < ‖cross3 dx1 dx2‖ / M := lt_of_lt_of_le hh.2 (min_le_right _ _)
  have ht_le1 : |t| ≤ 1 := by linarith
  have htM : |t| * M < ‖cross3 dx1 dx2‖ / 2 := by
    have hmul := (lt_div_iff₀ hM_pos).mp hh_ltM
    have h2 : |t| * M ≤ (h / 2) * M := mul_le_mul_of_nonneg_right ht_abs hM_pos.le
    linarith
  have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
  have habs_lin : -(|t| * |α|) ≤ t * α := by rw [← abs_mul]; exact neg_abs_le (t * α)
  have habs_quad : -(|t| ^ 2 * |β|) ≤ t ^ 2 * β := by
    have hsq : |t ^ 2 * β| = |t| ^ 2 * |β| := by rw [abs_mul, abs_pow]
    rw [← hsq]; exact neg_abs_le (t ^ 2 * β)
  have hquad_le : |t| ^ 2 * |β| ≤ |t| * |β| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg β)
  have hM_def : |t| * M = |t| + |t| * |α| + |t| * |β| := by simp only [M]; ring
  have hpoly : 0 < ‖cross3 dx1 dx2‖ + t * α + t ^ 2 * β := by linarith [abs_nonneg t]
  rw [det_shellJacobian3D_eq]; exact mul_pos (half_pos hh.1) hpoly

/-! ### Differential calculus proofs of Section 2.2 identities -/

private theorem hasDerivAt_norm_sq_vec3 {c : ℝ → Vec3} {c' : Vec3} {t : ℝ}
    (hc : HasDerivAt c c' t) : HasDerivAt (fun s ↦ ‖c s‖ ^ 2) (2 * ⟪c t, c'⟫_ℝ) t := by
  have hcoord := hasDerivAt_vec3_iff.mp hc
  have h0 := ((hcoord 0).mul (hcoord 0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ sq (c s 0))
  have h1 := ((hcoord 1).mul (hcoord 1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ sq (c s 1))
  have h2 := ((hcoord 2).mul (hcoord 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ sq (c s 2))
  have hsum := ((h0.add h1).add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ norm_sq_vec3_eq_coord (c s))
  exact hsum.congr_deriv (by rw [inner_vec3_eq_coord]; ring)

/-- Derivative of the Euclidean norm `s ↦ ‖c s‖` at a nonzero vector `c t ≠ 0`. -/
theorem hasDerivAt_norm_vec3 {c : ℝ → Vec3} {c' : Vec3} {t : ℝ}
    (hc : HasDerivAt c c' t) (hne : c t ≠ 0) :
    HasDerivAt (fun s ↦ ‖c s‖) (⟪c t, c'⟫_ℝ / ‖c t‖) t := by
  have hsq_ne : ‖c t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hsqrt := (hasDerivAt_norm_sq_vec3 hc).sqrt hsq_ne
  have heq : (fun s ↦ ‖c s‖) = fun s ↦ Real.sqrt (‖c s‖ ^ 2) :=
    funext fun s ↦ (Real.sqrt_sq (norm_nonneg (c s))).symm
  rw [heq]; exact hsqrt.congr_deriv (by
    rw [Real.sqrt_sq (norm_nonneg (c t)), mul_div_mul_left _ _ two_ne_zero])

/-- Derivative of the unit normalization `s ↦ ‖c s‖⁻¹ • c s` at `c t ≠ 0`. -/
theorem hasDerivAt_inv_norm_smul_vec3 {c : ℝ → Vec3} {c' : Vec3} {t : ℝ}
    (hc : HasDerivAt c c' t) (hne : c t ≠ 0) :
    HasDerivAt (fun s ↦ (‖c s‖)⁻¹ • c s)
      ((‖c t‖)⁻¹ • (c' - ⟪(‖c t‖)⁻¹ • c t, c'⟫_ℝ • ((‖c t‖)⁻¹ • c t))) t := by
  have hn_ne : ‖c t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hinv := (hasDerivAt_norm_vec3 hc hne).inv hn_ne
  refine (hinv.smul hc).congr_deriv ?_
  ext i
  simp only [Pi.inv_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    real_inner_smul_left]
  field_simp [hn_ne]; ring

/-- **Calculus proof of Eqs. (8) & (10)**: differentiating `shellNormalVec (dx1 s) (dx2 s)` along
curves with `HasDerivAt dx1 dv1 t`, `HasDerivAt dx2 dv2 t`, and `cross3 (dx1 t) (dx2 t) ≠ 0` yields
`shellNormalRateVec (dx1 t) (dx2 t) dv1 dv2`. -/
theorem hasDerivAt_shellNormalVec {dx1 dx2 : ℝ → Vec3} {dv1 dv2 : Vec3} {t : ℝ}
    (h1 : HasDerivAt dx1 dv1 t) (h2 : HasDerivAt dx2 dv2 t) (hc : cross3 (dx1 t) (dx2 t) ≠ 0) :
    HasDerivAt (fun s ↦ shellNormalVec (dx1 s) (dx2 s))
      (shellNormalRateVec (dx1 t) (dx2 t) dv1 dv2) t := by
  have hunit := hasDerivAt_inv_norm_smul_vec3 (hasDerivAt_cross3 h1 h2) hc
  refine (hunit.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
  rw [shellNormalRateVec_eq_shellAuxA_cross3, matMulVec3_shellAuxA, shellNormalVec_def]

/-- **Calculus proof of Eq. (15)**: entrywise derivative of `shellAuxA` along parametric coordinate
`j : Fin 2` equals `shellAuxADeriv`. -/
theorem hasDerivAt_shellAuxA_apply {dx1 dx2 : ℝ → Vec3} {d2x : Fin 2 → Fin 2 → Vec3}
    {j : Fin 2} {t : ℝ} (h1 : HasDerivAt dx1 (d2x 0 j) t) (h2 : HasDerivAt dx2 (d2x 1 j) t)
    (hc : cross3 (dx1 t) (dx2 t) ≠ 0) (i p : Fin 3) :
    HasDerivAt (fun s ↦ shellAuxA (dx1 s) (dx2 s) i p)
      (shellAuxADeriv (dx1 t) (dx2 t) d2x j i p) t := by
  let δ : ℝ := (1 : Mat3) i p
  have hn_ne : ‖cross3 (dx1 t) (dx2 t)‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hcross := hasDerivAt_cross3 h1 h2
  have hinv := (hasDerivAt_norm_vec3 hcross hc).inv hn_ne
  have hn := hasDerivAt_vec3_iff.mp (hasDerivAt_shellNormalVec h1 h2 hc)
  have hprod := hinv.mul ((hasDerivAt_const t δ).sub ((hn i).mul (hn p)))
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
  let c' := cross3 (d2x 0 j) (dx2 t) + cross3 (dx1 t) (d2x 1 j)
  have hc'_coord : ∀ k : Fin 3, c' k = ∑ l : Fin 3, ∑ m : Fin 3,
      leviCivita k l m * (d2x 0 j l * dx2 t m + dx1 t l * d2x 1 j m) := fun k ↦ by
    simp only [c', PiLp.add_apply, cross3_apply_eq_sum_leviCivita, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have hrate : ∀ r : Fin 3, shellNormalRateVec (dx1 t) (dx2 t) (d2x 0 j) (d2x 1 j) r =
      ∑ k : Fin 3, shellAuxA (dx1 t) (dx2 t) r k * c' k := fun r ↦ by
    rw [shellNormalRateVec_eq_shellAuxA_cross3, matMulVec3_apply]
  have hinner : ⟪cross3 (dx1 t) (dx2 t), c'⟫_ℝ / ‖cross3 (dx1 t) (dx2 t)‖ =
      ∑ k : Fin 3, shellNormalVec (dx1 t) (dx2 t) k * c' k := by
    rw [div_eq_inv_mul, ← real_inner_smul_left, ← shellNormalVec_def, inner_vec3_eq_sum]
  have hrhs : shellAuxADeriv (dx1 t) (dx2 t) d2x j i p =
      -∑ k : Fin 3, ((shellAuxA (dx1 t) (dx2 t) i k * shellNormalVec (dx1 t) (dx2 t) p +
          shellAuxA (dx1 t) (dx2 t) p k * shellNormalVec (dx1 t) (dx2 t) i +
          shellAuxA (dx1 t) (dx2 t) i p * shellNormalVec (dx1 t) (dx2 t) k) /
        ‖cross3 (dx1 t) (dx2 t)‖) * c' k := by
    rw [shellAuxADeriv_apply]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc'_coord k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  dsimp only [Pi.inv_apply, Pi.sub_apply, Pi.mul_apply]
  rw [hinner, hrate i, hrate p, hrhs, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [shellAuxA_apply (dx1 t) (dx2 t) i p, δ]; field_simp [hn_ne]; ring

/-- **Calculus proof of Eq. (14a)**: entrywise derivative of `shellAuxB1` along `j : Fin 2` equals
`shellAuxB1Deriv`. -/
theorem hasDerivAt_shellAuxB1_apply {dx1 dx2 : ℝ → Vec3} {d2x : Fin 2 → Fin 2 → Vec3}
    {j : Fin 2} {t : ℝ} (h1 : HasDerivAt dx1 (d2x 0 j) t) (h2 : HasDerivAt dx2 (d2x 1 j) t)
    (hc : cross3 (dx1 t) (dx2 t) ≠ 0) (i k : Fin 3) :
    HasDerivAt (fun s ↦ shellAuxB1 (dx1 s) (dx2 s) i k)
      (shellAuxB1Deriv (dx1 t) (dx2 t) d2x j i k) t := by
  have h2c := hasDerivAt_vec3_iff.mp h2
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
      ((hasDerivAt_shellAuxA_apply h1 h2 hc i p).mul_const (leviCivita p k l)).mul (h2c l)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
  rw [shellAuxB1Deriv_apply]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    dsimp only [Pi.mul_apply]; ring

/-- **Calculus proof of Eq. (14b)**: entrywise derivative of `shellAuxB2` along `j : Fin 2` equals
`shellAuxB2Deriv`. -/
theorem hasDerivAt_shellAuxB2_apply {dx1 dx2 : ℝ → Vec3} {d2x : Fin 2 → Fin 2 → Vec3}
    {j : Fin 2} {t : ℝ} (h1 : HasDerivAt dx1 (d2x 0 j) t) (h2 : HasDerivAt dx2 (d2x 1 j) t)
    (hc : cross3 (dx1 t) (dx2 t) ≠ 0) (i l : Fin 3) :
    HasDerivAt (fun s ↦ shellAuxB2 (dx1 s) (dx2 s) i l)
      (shellAuxB2Deriv (dx1 t) (dx2 t) d2x j i l) t := by
  have h1c := hasDerivAt_vec3_iff.mp h1
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      ((hasDerivAt_shellAuxA_apply h1 h2 hc i p).mul_const (leviCivita p k l)).mul (h1c k)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
  rw [shellAuxB2Deriv_apply]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [Pi.mul_apply]; ring

/-- **Calculus proof of Eq. (7)**: material time derivative of `shellPos3D` equals `shellVel3D`. -/
theorem hasDerivAt_shellVel3D_time {x2D dx1 dx2 : ℝ → Vec3} {v2D dv1 dv2 : Vec3} {h xi3 t : ℝ}
    (hx : HasDerivAt x2D v2D t) (h1 : HasDerivAt dx1 dv1 t) (h2 : HasDerivAt dx2 dv2 t)
    (hc : cross3 (dx1 t) (dx2 t) ≠ 0) :
    HasDerivAt (fun s ↦ shellPos3D (x2D s) h xi3 (shellNormalVec (dx1 s) (dx2 s)))
      (shellVel3D v2D h xi3 (shellNormalRateVec (dx1 t) (dx2 t) dv1 dv2)) t :=
  hx.add ((hasDerivAt_shellNormalVec h1 h2 hc).const_smul (h / 2 * xi3))

/-- **Calculus proof of Eq. (16)**: in-plane and through-thickness parametric derivatives of
`shellPos3D` match the columns of `shellJacobian3D`. -/
theorem hasDerivAt_shellPos3D_inPlane {x2D dx1 dx2 : ℝ → Vec3} {d2x : Fin 2 → Fin 2 → Vec3}
    {j : Fin 2} {h xi3 t : ℝ} (hx : HasDerivAt x2D (![dx1 t, dx2 t] j) t)
    (h1 : HasDerivAt dx1 (d2x 0 j) t) (h2 : HasDerivAt dx2 (d2x 1 j) t)
    (hc : cross3 (dx1 t) (dx2 t) ≠ 0) :
    HasDerivAt (fun s ↦ shellPos3D (x2D s) h xi3 (shellNormalVec (dx1 s) (dx2 s)))
      (shellPosInPlaneDeriv (dx1 t) (dx2 t) d2x h xi3 j) t ∧
      HasDerivAt (fun s ↦ shellPos3D (x2D t) h s (shellNormalVec (dx1 t) (dx2 t)))
        ((h / 2) • shellNormalVec (dx1 t) (dx2 t)) xi3 := by
  refine ⟨hx.add ((hasDerivAt_shellNormalVec h1 h2 hc).const_smul (h / 2 * xi3)), ?_⟩
  exact ((hasDerivAt_const xi3 (x2D t)).add
    (((hasDerivAt_id xi3).const_mul (h / 2)).smul_const
      (shellNormalVec (dx1 t) (dx2 t)))).congr_deriv (by simp only [mul_one, zero_add])

/-- **Calculus proof of Eq. (13)**: in-plane and through-thickness parametric derivatives of
`shellVel3D` match the columns of `shellVelParamGrad3D`. -/
theorem hasDerivAt_shellVel3D_inPlane {v2D dx1 dx2 dv1 dv2 : ℝ → Vec3}
    {d2x d2v : Fin 2 → Fin 2 → Vec3} {j : Fin 2} {h xi3 t : ℝ}
    (hv : HasDerivAt v2D (![dv1 t, dv2 t] j) t)
    (h1 : HasDerivAt dx1 (d2x 0 j) t) (h2 : HasDerivAt dx2 (d2x 1 j) t)
    (hv1 : HasDerivAt dv1 (d2v 0 j) t) (hv2 : HasDerivAt dv2 (d2v 1 j) t)
    (hc : cross3 (dx1 t) (dx2 t) ≠ 0) :
    HasDerivAt
      (fun s ↦ shellVel3D (v2D s) h xi3 (shellNormalRateVec (dx1 s) (dx2 s) (dv1 s) (dv2 s)))
      (shellVelInPlaneDeriv (dx1 t) (dx2 t) d2x (dv1 t) (dv2 t) d2v h xi3 j) t ∧
      HasDerivAt
        (fun s ↦ shellVel3D (v2D t) h s (shellNormalRateVec (dx1 t) (dx2 t) (dv1 t) (dv2 t)))
        ((h / 2) • shellNormalRateVec (dx1 t) (dx2 t) (dv1 t) (dv2 t)) xi3 := by
  constructor
  · rw [hasDerivAt_vec3_iff]; intro i
    have hvc := (hasDerivAt_vec3_iff.mp hv) i
    have hdv1c := hasDerivAt_vec3_iff.mp hv1
    have hdv2c := hasDerivAt_vec3_iff.mp hv2
    have hB1 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (hasDerivAt_shellAuxB1_apply h1 h2 hc i k).mul (hdv1c k)
    have hB2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
      (hasDerivAt_shellAuxB2_apply h1 h2 hc i l).mul (hdv2c l)
    have htot := hvc.add ((hB1.add hB2).const_mul (h / 2 * xi3))
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · exact (shellVel3D_shellNormalRateVec_apply
        (v2D s) (dx1 s) (dx2 s) (dv1 s) (dv2 s) h xi3 i).symm
    · simp only [shellVelInPlaneDeriv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        matMulVec3_apply, Finset.sum_add_distrib]; ring
  · exact ((hasDerivAt_const xi3 (v2D t)).add
      (((hasDerivAt_id xi3).const_mul (h / 2)).smul_const
        (shellNormalRateVec (dx1 t) (dx2 t) (dv1 t) (dv2 t)))).congr_deriv
      (by simp only [mul_one, zero_add])

/-- **Multivariable Chain Rule for Eq. (17)**: if `xMap : Vec3 → Vec3` has Fréchet derivative
`vec3CLM (shellJacobian3D ...)` with invertible Jacobian determinant, and `vSpatial : Vec3 → Vec3`
has Fréchet derivative `vec3CLM L` at `xMap ξ` whose pullback `vSpatial ∘ xMap` has Fréchet
derivative `vec3CLM (shellVelParamGrad3D ...)` at `ξ`, then `L = shellSpatialVelGrad3D ...`. -/
theorem eq_shellSpatialVelGrad3D_of_hasFDerivAt {xMap vSpatial : Vec3 → Vec3}
    {dx1 dx2 dv1 dv2 : Vec3} {d2x d2v : Fin 2 → Fin 2 → Vec3} {h : ℝ} {ξ : Vec3} {L : Mat3}
    (hx : HasFDerivAt xMap (vec3CLM (shellJacobian3D dx1 dx2 d2x h (ξ 2))) ξ)
    (hvSpatial : HasFDerivAt vSpatial (vec3CLM L) (xMap ξ))
    (hvParam : HasFDerivAt (vSpatial ∘ xMap)
      (vec3CLM (shellVelParamGrad3D dx1 dx2 d2x dv1 dv2 d2v h (ξ 2))) ξ)
    (hdet : IsUnit (shellJacobian3D dx1 dx2 d2x h (ξ 2)).det) :
    L = shellSpatialVelGrad3D dx1 dx2 d2x dv1 dv2 d2v h (ξ 2) := by
  have hcomp : HasFDerivAt (vSpatial ∘ xMap)
      ((vec3CLM L).comp (vec3CLM (shellJacobian3D dx1 dx2 d2x h (ξ 2)))) ξ :=
    hvSpatial.comp ξ hx
  have hclm_eq : (vec3CLM L).comp (vec3CLM (shellJacobian3D dx1 dx2 d2x h (ξ 2))) =
      vec3CLM (L * shellJacobian3D dx1 dx2 d2x h (ξ 2)) := by
    ext v i; simp only [ContinuousLinearMap.comp_apply, vec3CLM_apply, matMulVec3_mul]
  rw [hclm_eq] at hcomp
  have hmat := vec3CLM_injective (hcomp.unique hvParam)
  rw [shellSpatialVelGrad3D_def, ← hmat, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]

/-! ### Section 4.1: RMS error norm and surface principal curvatures -/

/-- Root-mean-square (RMS) scalar nodal error $\|e\|_2 = \sqrt{\frac{1}{N}\sum_{i=1}^N e_i^2}$. -/
noncomputable def rmsScalarError {N : ℕ} (e : Fin N → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin N, e i ^ 2) / N)
theorem rmsScalarError_def {N : ℕ} (e : Fin N → ℝ) :
    rmsScalarError e = Real.sqrt ((∑ i : Fin N, e i ^ 2) / N) := rfl
/-- Root-mean-square (RMS) Euclidean vector nodal error on `Fin N → Vec3`. -/
noncomputable def rmsVecError {N : ℕ} (e : Fin N → Vec3) : ℝ :=
  Real.sqrt ((∑ i : Fin N, ‖e i‖ ^ 2) / N)
theorem rmsVecError_def {N : ℕ} (e : Fin N → Vec3) :
    rmsVecError e = Real.sqrt ((∑ i : Fin N, ‖e i‖ ^ 2) / N) := rfl
theorem rmsScalarError_nonneg {N : ℕ} (e : Fin N → ℝ) : 0 ≤ rmsScalarError e := Real.sqrt_nonneg _
theorem rmsVecError_nonneg {N : ℕ} (e : Fin N → Vec3) : 0 ≤ rmsVecError e := Real.sqrt_nonneg _

/-- For `0 < N`, `rmsScalarError e = 0` holds if and only if `e = 0`. -/
theorem rmsScalarError_eq_zero_iff {N : ℕ} (hN : 0 < N) (e : Fin N → ℝ) :
    rmsScalarError e = 0 ↔ e = 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_nn : 0 ≤ ∑ i : Fin N, e i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (e i)
  rw [rmsScalarError_def, Real.sqrt_eq_zero (div_nonneg hsum_nn hN_pos.le), div_eq_zero_iff,
    or_iff_left hN_pos.ne', Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (e i))]
  exact ⟨fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by rw [h, Pi.zero_apply, zero_pow two_ne_zero]⟩

/-- For `0 < N`, `rmsVecError e = 0` holds if and only if `e = 0`. -/
theorem rmsVecError_eq_zero_iff {N : ℕ} (hN : 0 < N) (e : Fin N → Vec3) :
    rmsVecError e = 0 ↔ e = 0 := by
  have h := rmsScalarError_eq_zero_iff hN (fun i ↦ ‖e i‖)
  rw [rmsVecError_def, ← rmsScalarError_def]
  exact h.trans ⟨fun h0 ↦ funext fun i ↦ norm_eq_zero.mp (congrFun h0 i),
    fun h0 ↦ funext fun i ↦ by simp only [h0, Pi.zero_apply, norm_zero]⟩

/-- First Fundamental Form coefficient $E = \|\mathbf{x}_{,\xi_1}\|^2$. -/
noncomputable def firstFundE (dx1 : Vec3) : ℝ := ⟪dx1, dx1⟫_ℝ
/-- First Fundamental Form coefficient $F =
\langle \mathbf{x}_{,\xi_1}, \mathbf{x}_{,\xi_2}\rangle$. -/
noncomputable def firstFundF (dx1 dx2 : Vec3) : ℝ := ⟪dx1, dx2⟫_ℝ
/-- First Fundamental Form coefficient $G = \|\mathbf{x}_{,\xi_2}\|^2$. -/
noncomputable def firstFundG (dx2 : Vec3) : ℝ := ⟪dx2, dx2⟫_ℝ
/-- Area-element Lagrange identity $E G - F^2 =
\|\mathbf{x}_{,\xi_1} \times \mathbf{x}_{,\xi_2}\|^2$. -/
theorem firstFund_det_eq_norm_sq_cross3 (dx1 dx2 : Vec3) :
    firstFundE dx1 * firstFundG dx2 - firstFundF dx1 dx2 ^ 2 = ‖cross3 dx1 dx2‖ ^ 2 := by
  rw [firstFundE, firstFundG, firstFundF, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sq_cross3]
/-- Second Fundamental Form coefficient $L =
\langle \mathbf{n}, \mathbf{x}_{,\xi_1\xi_1}\rangle$. -/
noncomputable def secondFundL (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) : ℝ :=
  ⟪shellNormalVec dx1 dx2, d2x 0 0⟫_ℝ
/-- Second Fundamental Form coefficient $M =
\langle \mathbf{n}, \mathbf{x}_{,\xi_1\xi_2}\rangle$. -/
noncomputable def secondFundM (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) : ℝ :=
  ⟪shellNormalVec dx1 dx2, d2x 0 1⟫_ℝ
/-- Second Fundamental Form coefficient $N =
\langle \mathbf{n}, \mathbf{x}_{,\xi_2\xi_2}\rangle$. -/
noncomputable def secondFundN (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) : ℝ :=
  ⟪shellNormalVec dx1 dx2, d2x 1 1⟫_ℝ
/-- Gaussian curvature $K = \frac{L N - M^2}{E G - F^2}$ of a parameterized surface patch. -/
noncomputable def surfaceGaussianCurvature (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) : ℝ :=
  (secondFundL dx1 dx2 d2x * secondFundN dx1 dx2 d2x - secondFundM dx1 dx2 d2x ^ 2) /
    (firstFundE dx1 * firstFundG dx2 - firstFundF dx1 dx2 ^ 2)
/-- Mean curvature $H = \frac{E N - 2 F M + G L}{2 (E G - F^2)}$ of a surface patch. -/
noncomputable def surfaceMeanCurvature (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) : ℝ :=
  (firstFundE dx1 * secondFundN dx1 dx2 d2x - 2 * firstFundF dx1 dx2 * secondFundM dx1 dx2 d2x +
      firstFundG dx2 * secondFundL dx1 dx2 d2x) /
    (2 * (firstFundE dx1 * firstFundG dx2 - firstFundF dx1 dx2 ^ 2))

/-- **Euler Curvature Inequality**: the principal-curvature discriminant $H^2 - K$ is always
nonnegative. -/
theorem sub_surfaceGaussianCurvature_nonneg (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) :
    0 ≤ surfaceMeanCurvature dx1 dx2 d2x ^ 2 - surfaceGaussianCurvature dx1 dx2 d2x := by
  let E := firstFundE dx1; let F := firstFundF dx1 dx2; let G := firstFundG dx2
  let L := secondFundL dx1 dx2 d2x; let M := secondFundM dx1 dx2 d2x
  let N := secondFundN dx1 dx2 d2x
  have hD : E * G - F ^ 2 = ‖cross3 dx1 dx2‖ ^ 2 := firstFund_det_eq_norm_sq_cross3 dx1 dx2
  by_cases hc : cross3 dx1 dx2 = 0
  · simp only [surfaceMeanCurvature, surfaceGaussianCurvature]
    change 0 ≤ (_ / (2 * (E * G - F ^ 2))) ^ 2 - _ / (E * G - F ^ 2)
    rw [hD, hc, norm_zero, zero_pow two_ne_zero, mul_zero, div_zero, div_zero]; norm_num
  · have hD_pos : 0 < E * G - F ^ 2 := by rw [hD]; exact sq_pos_of_pos (norm_pos_iff.mpr hc)
    have hdx1_ne : dx1 ≠ 0 := fun h0 ↦ hc (by rw [h0, cross3_zero_left])
    have hE_pos : 0 < E := by
      simp only [E, firstFundE, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hdx1_ne)
    have hnum_id :
        E ^ 2 * ((E * N - 2 * F * M + G * L) ^ 2 - 4 * (E * G - F ^ 2) * (L * N - M ^ 2)) =
          (E ^ 2 * N - 2 * E * F * M + (2 * F ^ 2 - E * G) * L) ^ 2 +
            4 * (E * G - F ^ 2) * (E * M - F * L) ^ 2 := by ring
    have hnum_nn : 0 ≤ (E * N - 2 * F * M + G * L) ^ 2 - 4 * (E * G - F ^ 2) * (L * N - M ^ 2) := by
      have hrhs_nn : 0 ≤ (E ^ 2 * N - 2 * E * F * M + (2 * F ^ 2 - E * G) * L) ^ 2 +
          4 * (E * G - F ^ 2) * (E * M - F * L) ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right (hnum_id ▸ hrhs_nn) (sq_pos_of_pos hE_pos)
    have hquot : surfaceMeanCurvature dx1 dx2 d2x ^ 2 - surfaceGaussianCurvature dx1 dx2 d2x =
        ((E * N - 2 * F * M + G * L) ^ 2 - 4 * (E * G - F ^ 2) * (L * N - M ^ 2)) /
          (4 * (E * G - F ^ 2) ^ 2) := by
      simp only [surfaceMeanCurvature, surfaceGaussianCurvature, E, F, G, L, M, N]
      field_simp [hD_pos.ne']; ring
    rw [hquot]; exact div_nonneg hnum_nn (by positivity)

/-- Maximum principal curvature $\kappa_{\max} = H + \sqrt{H^2 - K}$. -/
noncomputable def principalCurvatureMax (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) : ℝ :=
  surfaceMeanCurvature dx1 dx2 d2x +
    Real.sqrt (surfaceMeanCurvature dx1 dx2 d2x ^ 2 - surfaceGaussianCurvature dx1 dx2 d2x)
/-- Minimum principal curvature $\kappa_{\min} = H - \sqrt{H^2 - K}$. -/
noncomputable def principalCurvatureMin (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) : ℝ :=
  surfaceMeanCurvature dx1 dx2 d2x -
    Real.sqrt (surfaceMeanCurvature dx1 dx2 d2x ^ 2 - surfaceGaussianCurvature dx1 dx2 d2x)
/-- Vieta trace and determinant identities $\kappa_{\max} + \kappa_{\min} = 2 H$ and
$\kappa_{\max} \kappa_{\min} = K$. -/
theorem principalCurvature_sum_and_mul (dx1 dx2 : Vec3) (d2x : Fin 2 → Fin 2 → Vec3) :
    principalCurvatureMax dx1 dx2 d2x + principalCurvatureMin dx1 dx2 d2x =
      2 * surfaceMeanCurvature dx1 dx2 d2x ∧
      principalCurvatureMax dx1 dx2 d2x * principalCurvatureMin dx1 dx2 d2x =
        surfaceGaussianCurvature dx1 dx2 d2x := by
  refine ⟨by simp only [principalCurvatureMax, principalCurvatureMin]; ring, ?_⟩
  have hmul : principalCurvatureMax dx1 dx2 d2x * principalCurvatureMin dx1 dx2 d2x =
      surfaceMeanCurvature dx1 dx2 d2x ^ 2 -
        Real.sqrt (surfaceMeanCurvature dx1 dx2 d2x ^ 2 -
          surfaceGaussianCurvature dx1 dx2 d2x) ^ 2 := by
    simp only [principalCurvatureMax, principalCurvatureMin]; ring
  rw [hmul, Real.sq_sqrt (sub_surfaceGaussianCurvature_nonneg dx1 dx2 d2x), sub_sub_cancel]

private theorem rpow_three_halves_of_pos {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-! ### Benchmark geometry (i): Elliptical cylinder -/

/-- Elliptical cylinder parameterization $\boldsymbol\sigma(\xi_0, \xi_1) =
(a \cos \xi_0, b \sin \xi_0, \xi_1)$ with semi-axes `a, b`. -/
noncomputable def ellipticalCylinder (a b : ℝ) (ξ : Vec2) : Vec3 :=
  vec3Mk (a * Real.cos (ξ 0)) (b * Real.sin (ξ 0)) (ξ 1)
/-- First in-plane tangent vector of `ellipticalCylinder a b` at `ξ`. -/
noncomputable def ellipticalCylinderDx1 (a b : ℝ) (ξ : Vec2) : Vec3 :=
  vec3Mk (-a * Real.sin (ξ 0)) (b * Real.cos (ξ 0)) 0
/-- Second in-plane tangent vector of `ellipticalCylinder` at `ξ`. -/
noncomputable def ellipticalCylinderDx2 : Vec3 := vec3Mk 0 0 1
/-- Second-order partial derivative jet of `ellipticalCylinder a b` at `ξ`. -/
noncomputable def ellipticalCylinderD2x (a b : ℝ) (ξ : Vec2) : Fin 2 → Fin 2 → Vec3
  | 0, 0 => vec3Mk (-a * Real.cos (ξ 0)) (-b * Real.sin (ξ 0)) 0
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 0

private theorem hasDerivAt_vec3Mk {x y z : ℝ → ℝ} {x' y' z' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ vec3Mk (x s) (y s) (z s)) (vec3Mk x' y' z') t := by
  rw [hasDerivAt_vec3_iff]; intro i; fin_cases i
  · rw [Fin.zero_eta]; simpa only [vec3Mk_apply_zero] using hx
  · rw [Fin.mk_one]; simpa only [vec3Mk_apply_one] using hy
  · simpa only [Fin.reduceFinMk, vec3Mk_apply_two] using hz

/-- Directional `HasDerivAt` verification that `ellipticalCylinderDx1`, `ellipticalCylinderDx2`,
and `ellipticalCylinderD2x` are the exact partial derivatives of `ellipticalCylinder a b`. -/
theorem hasDerivAt_ellipticalCylinder (a b : ℝ) (ξ : Vec2) :
    HasDerivAt (fun s ↦ ellipticalCylinder a b (vec2Mk s (ξ 1)))
      (ellipticalCylinderDx1 a b ξ) (ξ 0) ∧
      HasDerivAt (fun s ↦ ellipticalCylinder a b (vec2Mk (ξ 0) s))
        ellipticalCylinderDx2 (ξ 1) ∧
      HasDerivAt (fun s ↦ ellipticalCylinderDx1 a b (vec2Mk s (ξ 1)))
        (ellipticalCylinderD2x a b ξ 0 0) (ξ 0) :=
  ⟨by simpa only [ellipticalCylinder, ellipticalCylinderDx1, vec2Mk_apply_zero, vec2Mk_apply_one,
        mul_neg, neg_mul] using hasDerivAt_vec3Mk ((Real.hasDerivAt_cos (ξ 0)).const_mul a)
        ((Real.hasDerivAt_sin (ξ 0)).const_mul b) (hasDerivAt_const (ξ 0) (ξ 1)),
   by simpa only [ellipticalCylinder, ellipticalCylinderDx2, vec2Mk_apply_zero, vec2Mk_apply_one]
        using hasDerivAt_vec3Mk (hasDerivAt_const (ξ 1) (a * Real.cos (ξ 0)))
          (hasDerivAt_const (ξ 1) (b * Real.sin (ξ 0))) (hasDerivAt_id' (ξ 1)),
   by simpa only [ellipticalCylinderDx1, ellipticalCylinderD2x, vec2Mk_apply_zero, mul_neg, neg_mul]
        using hasDerivAt_vec3Mk ((Real.hasDerivAt_sin (ξ 0)).const_mul (-a))
          ((Real.hasDerivAt_cos (ξ 0)).const_mul b) (hasDerivAt_const (ξ 0) 0)⟩

/-- Exact regularity, zero Gaussian curvature, and closed-form principal curvatures
$\{0, -ab / (a^2 \sin^2 \xi_0 + b^2 \cos^2 \xi_0)^{3/2}\}$ of `ellipticalCylinder a b`. -/
theorem principalCurvatures_ellipticalCylinder {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ξ : Vec2) :
    cross3 (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2 ≠ 0 ∧
      surfaceGaussianCurvature (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
        (ellipticalCylinderD2x a b ξ) = 0 ∧
      principalCurvatureMax (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
        (ellipticalCylinderD2x a b ξ) = 0 ∧
      principalCurvatureMin (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
        (ellipticalCylinderD2x a b ξ) =
          -(a * b) / (a ^ 2 * Real.sin (ξ 0) ^ 2 + b ^ 2 * Real.cos (ξ 0) ^ 2) ^ (3 / 2 : ℝ) := by
  let S : ℝ := a ^ 2 * Real.sin (ξ 0) ^ 2 + b ^ 2 * Real.cos (ξ 0) ^ 2
  have hS_pos : 0 < S := by
    have hm_pos : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
    have htrig := Real.sin_sq_add_cos_sq (ξ 0)
    have hle1 :=
      mul_le_mul_of_nonneg_right (min_le_left (a ^ 2) (b ^ 2)) (sq_nonneg (Real.sin (ξ 0)))
    have hle2 :=
      mul_le_mul_of_nonneg_right (min_le_right (a ^ 2) (b ^ 2)) (sq_nonneg (Real.cos (ξ 0)))
    have hmin_eq : min (a ^ 2) (b ^ 2) * Real.sin (ξ 0) ^ 2 +
        min (a ^ 2) (b ^ 2) * Real.cos (ξ 0) ^ 2 = min (a ^ 2) (b ^ 2) := by
      rw [← mul_add, htrig, mul_one]
    simp only [S]; linarith
  have hc_eq : cross3 (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2 =
      vec3Mk (b * Real.cos (ξ 0)) (a * Real.sin (ξ 0)) 0 := by
    refine ext_vec3 ?_ ?_ ?_ <;>
      · simp only [ellipticalCylinderDx1, ellipticalCylinderDx2, cross3_apply_zero,
          cross3_apply_one, cross3_apply_two, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
        ring
  have hc_norm : ‖cross3 (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2‖ = Real.sqrt S := by
    have hsq : ‖cross3 (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2‖ ^ 2 = S := by
      rw [hc_eq, norm_sq_vec3Mk]; simp only [S]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hc_ne : cross3 (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hc_norm]; exact (Real.sqrt_pos.mpr hS_pos).ne')
  have hE : firstFundE (ellipticalCylinderDx1 a b ξ) = S := by
    rw [firstFundE, real_inner_self_eq_norm_sq, ellipticalCylinderDx1, norm_sq_vec3Mk]
    simp only [S]; ring
  have hF : firstFundF (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2 = 0 := by
    rw [firstFundF, ellipticalCylinderDx1, ellipticalCylinderDx2, inner_vec3Mk]; ring
  have hG : firstFundG ellipticalCylinderDx2 = 1 := by
    rw [firstFundG, real_inner_self_eq_norm_sq, ellipticalCylinderDx2, norm_sq_vec3Mk]; norm_num
  have hL : secondFundL (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
      (ellipticalCylinderD2x a b ξ) = -(a * b) / Real.sqrt S := by
    rw [secondFundL, shellNormalVec_def, real_inner_smul_left, hc_norm, hc_eq,
      ellipticalCylinderD2x, inner_vec3Mk]
    have hdot : b * Real.cos (ξ 0) * (-a * Real.cos (ξ 0)) +
        a * Real.sin (ξ 0) * (-b * Real.sin (ξ 0)) + 0 * 0 = -(a * b) := by
      linear_combination -(a * b) * Real.sin_sq_add_cos_sq (ξ 0)
    rw [hdot, div_eq_inv_mul]
  have hM : secondFundM (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
      (ellipticalCylinderD2x a b ξ) = 0 := by
    rw [secondFundM]; change ⟪_, (0 : Vec3)⟫_ℝ = 0; exact inner_zero_right _
  have hN : secondFundN (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
      (ellipticalCylinderD2x a b ξ) = 0 := by
    rw [secondFundN]; change ⟪_, (0 : Vec3)⟫_ℝ = 0; exact inner_zero_right _
  have hK : surfaceGaussianCurvature (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
      (ellipticalCylinderD2x a b ξ) = 0 := by rw [surfaceGaussianCurvature, hL, hM, hN]; ring
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
  have hH : surfaceMeanCurvature (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
      (ellipticalCylinderD2x a b ξ) = -(a * b) / (2 * (S * Real.sqrt S)) := by
    rw [surfaceMeanCurvature, hE, hF, hG, hL, hM, hN]; field_simp [hS_pos.ne', hsqrt_pos.ne']; ring
  have hH_neg : surfaceMeanCurvature (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
      (ellipticalCylinderD2x a b ξ) ≤ 0 := by
    rw [hH]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos ha hb).le) (by positivity)
  have hsqrt_H : Real.sqrt (surfaceMeanCurvature (ellipticalCylinderDx1 a b ξ)
      ellipticalCylinderDx2 (ellipticalCylinderD2x a b ξ) ^ 2 -
      surfaceGaussianCurvature (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
        (ellipticalCylinderD2x a b ξ)) =
      -surfaceMeanCurvature (ellipticalCylinderDx1 a b ξ) ellipticalCylinderDx2
        (ellipticalCylinderD2x a b ξ) := by
    rw [hK, sub_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos hH_neg]
  refine ⟨hc_ne, hK, by rw [principalCurvatureMax, hsqrt_H, add_neg_cancel], ?_⟩
  rw [principalCurvatureMin, hsqrt_H, sub_neg_eq_add, hH, rpow_three_halves_of_pos hS_pos]
  field_simp [hS_pos.ne', hsqrt_pos.ne']; ring

/-! ### Benchmark geometry (ii): Vase surface of revolution -/

/-- Surface of revolution $\boldsymbol\sigma(\xi_0, \xi_1) =
(r(\xi_1)\cos\xi_0, r(\xi_1)\sin\xi_0, \xi_1)$ with radial profile `r : ℝ → ℝ`. -/
noncomputable def revolutionSurface (r : ℝ → ℝ) (ξ : Vec2) : Vec3 :=
  vec3Mk (r (ξ 1) * Real.cos (ξ 0)) (r (ξ 1) * Real.sin (ξ 0)) (ξ 1)
/-- First in-plane tangent vector of `revolutionSurface r` at `ξ`. -/
noncomputable def revolutionSurfaceDx1 (r : ℝ → ℝ) (ξ : Vec2) : Vec3 :=
  vec3Mk (-r (ξ 1) * Real.sin (ξ 0)) (r (ξ 1) * Real.cos (ξ 0)) 0
/-- Second in-plane tangent vector of `revolutionSurface r` at `ξ`. -/
noncomputable def revolutionSurfaceDx2 (r : ℝ → ℝ) (ξ : Vec2) : Vec3 :=
  vec3Mk (deriv r (ξ 1) * Real.cos (ξ 0)) (deriv r (ξ 1) * Real.sin (ξ 0)) 1
/-- Second-order partial derivative jet of `revolutionSurface r` at `ξ`. -/
noncomputable def revolutionSurfaceD2x (r : ℝ → ℝ) (ξ : Vec2) : Fin 2 → Fin 2 → Vec3
  | 0, 0 => vec3Mk (-r (ξ 1) * Real.cos (ξ 0)) (-r (ξ 1) * Real.sin (ξ 0)) 0
  | 0, 1 => vec3Mk (-deriv r (ξ 1) * Real.sin (ξ 0)) (deriv r (ξ 1) * Real.cos (ξ 0)) 0
  | 1, 0 => vec3Mk (-deriv r (ξ 1) * Real.sin (ξ 0)) (deriv r (ξ 1) * Real.cos (ξ 0)) 0
  | 1, 1 => vec3Mk (deriv (deriv r) (ξ 1) * Real.cos (ξ 0))
      (deriv (deriv r) (ξ 1) * Real.sin (ξ 0)) 0

/-- Directional `HasDerivAt` verification of the tangent jet of `revolutionSurface r`. -/
theorem hasDerivAt_revolutionSurface {r : ℝ → ℝ} {ξ : Vec2} (hr : DifferentiableAt ℝ r (ξ 1)) :
    HasDerivAt (fun s ↦ revolutionSurface r (vec2Mk s (ξ 1)))
      (revolutionSurfaceDx1 r ξ) (ξ 0) ∧
      HasDerivAt (fun s ↦ revolutionSurface r (vec2Mk (ξ 0) s))
        (revolutionSurfaceDx2 r ξ) (ξ 1) :=
  ⟨by simpa only [revolutionSurface, revolutionSurfaceDx1, vec2Mk_apply_zero, vec2Mk_apply_one,
        mul_neg, neg_mul] using hasDerivAt_vec3Mk
          ((Real.hasDerivAt_cos (ξ 0)).const_mul (r (ξ 1)))
          ((Real.hasDerivAt_sin (ξ 0)).const_mul (r (ξ 1))) (hasDerivAt_const (ξ 0) (ξ 1)),
   by simpa only [revolutionSurface, revolutionSurfaceDx2, vec2Mk_apply_zero, vec2Mk_apply_one]
        using hasDerivAt_vec3Mk (hr.hasDerivAt.mul_const (Real.cos (ξ 0)))
          (hr.hasDerivAt.mul_const (Real.sin (ξ 0))) (hasDerivAt_id' (ξ 1))⟩

/-- Exact area-element norm, regularity, Gaussian curvature
$K = -\frac{r''}{r(1 + r'^2)^2}$, and mean curvature
$H = \frac{r r'' - (1 + r'^2)}{2 r (1 + r'^2)^{3/2}}$ of `revolutionSurface r`
when `0 < r (ξ 1)`. -/
theorem curvatures_revolutionSurface {r : ℝ → ℝ} {ξ : Vec2} (hr : 0 < r (ξ 1)) :
    ‖cross3 (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)‖ =
      r (ξ 1) * Real.sqrt (1 + deriv r (ξ 1) ^ 2) ∧
      0 < ‖cross3 (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)‖ ∧
      surfaceGaussianCurvature (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)
        (revolutionSurfaceD2x r ξ) =
          -deriv (deriv r) (ξ 1) / (r (ξ 1) * (1 + deriv r (ξ 1) ^ 2) ^ 2) ∧
      surfaceMeanCurvature (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)
        (revolutionSurfaceD2x r ξ) =
          (r (ξ 1) * deriv (deriv r) (ξ 1) - (1 + deriv r (ξ 1) ^ 2)) /
            (2 * r (ξ 1) * (1 + deriv r (ξ 1) ^ 2) ^ (3 / 2 : ℝ)) := by
  let W := 1 + deriv r (ξ 1) ^ 2
  have hr_ne : r (ξ 1) ≠ 0 := hr.ne'
  have hW_pos : 0 < W := by simp only [W]; positivity
  have hsqrtW_pos : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW_pos
  have htrig := Real.sin_sq_add_cos_sq (ξ 0)
  have hc_eq : cross3 (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ) =
      vec3Mk (r (ξ 1) * Real.cos (ξ 0)) (r (ξ 1) * Real.sin (ξ 0))
        (-r (ξ 1) * deriv r (ξ 1)) := by
    refine ext_vec3 ?_ ?_ ?_
    · simp only [revolutionSurfaceDx1, revolutionSurfaceDx2, cross3_apply_zero, vec3Mk_apply_zero,
        vec3Mk_apply_one, vec3Mk_apply_two]; ring
    · simp only [revolutionSurfaceDx1, revolutionSurfaceDx2, cross3_apply_one, vec3Mk_apply_zero,
        vec3Mk_apply_one, vec3Mk_apply_two]; ring
    · simp only [revolutionSurfaceDx1, revolutionSurfaceDx2, cross3_apply_two, vec3Mk_apply_zero,
        vec3Mk_apply_one, vec3Mk_apply_two]
      linear_combination -r (ξ 1) * deriv r (ξ 1) * htrig
  have hc_norm :
      ‖cross3 (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)‖ = r (ξ 1) * Real.sqrt W := by
    have hsq : ‖cross3 (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)‖ ^ 2 =
        (r (ξ 1) * Real.sqrt W) ^ 2 := by
      rw [hc_eq, norm_sq_vec3Mk, mul_pow (r (ξ 1)) (Real.sqrt W), Real.sq_sqrt hW_pos.le]
      simp only [W]; linear_combination r (ξ 1) ^ 2 * htrig
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le hsqrtW_pos.le)).mp hsq
  have hc_pos : 0 < ‖cross3 (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)‖ := by
    rw [hc_norm]; exact mul_pos hr hsqrtW_pos
  have hE : firstFundE (revolutionSurfaceDx1 r ξ) = r (ξ 1) ^ 2 := by
    rw [firstFundE, real_inner_self_eq_norm_sq, revolutionSurfaceDx1, norm_sq_vec3Mk]
    linear_combination r (ξ 1) ^ 2 * htrig
  have hF : firstFundF (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ) = 0 := by
    rw [firstFundF, revolutionSurfaceDx1, revolutionSurfaceDx2, inner_vec3Mk]; ring
  have hG : firstFundG (revolutionSurfaceDx2 r ξ) = W := by
    rw [firstFundG, real_inner_self_eq_norm_sq, revolutionSurfaceDx2, norm_sq_vec3Mk]
    simp only [W]; linear_combination deriv r (ξ 1) ^ 2 * htrig
  have hL : secondFundL (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)
      (revolutionSurfaceD2x r ξ) = -r (ξ 1) / Real.sqrt W := by
    rw [secondFundL, shellNormalVec_def, real_inner_smul_left, hc_norm, hc_eq,
      revolutionSurfaceD2x, inner_vec3Mk]
    have hdot : r (ξ 1) * Real.cos (ξ 0) * (-r (ξ 1) * Real.cos (ξ 0)) +
        r (ξ 1) * Real.sin (ξ 0) * (-r (ξ 1) * Real.sin (ξ 0)) +
        -r (ξ 1) * deriv r (ξ 1) * 0 = -r (ξ 1) ^ 2 := by
      linear_combination -r (ξ 1) ^ 2 * htrig
    rw [hdot]; field_simp [hr_ne, hsqrtW_pos.ne']
  have hM : secondFundM (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)
      (revolutionSurfaceD2x r ξ) = 0 := by
    rw [secondFundM, shellNormalVec_def, real_inner_smul_left, hc_eq, revolutionSurfaceD2x,
      inner_vec3Mk]; ring
  have hN : secondFundN (revolutionSurfaceDx1 r ξ) (revolutionSurfaceDx2 r ξ)
      (revolutionSurfaceD2x r ξ) = deriv (deriv r) (ξ 1) / Real.sqrt W := by
    rw [secondFundN, shellNormalVec_def, real_inner_smul_left, hc_norm, hc_eq,
      revolutionSurfaceD2x, inner_vec3Mk]
    have hdot : r (ξ 1) * Real.cos (ξ 0) * (deriv (deriv r) (ξ 1) * Real.cos (ξ 0)) +
        r (ξ 1) * Real.sin (ξ 0) * (deriv (deriv r) (ξ 1) * Real.sin (ξ 0)) +
        -r (ξ 1) * deriv r (ξ 1) * 0 = r (ξ 1) * deriv (deriv r) (ξ 1) := by
      linear_combination r (ξ 1) * deriv (deriv r) (ξ 1) * htrig
    rw [hdot]; field_simp [hr_ne, hsqrtW_pos.ne']
  refine ⟨hc_norm, hc_pos, ?_, ?_⟩
  · rw [surfaceGaussianCurvature, hE, hF, hG, hL, hM, hN]
    have hsqW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW_pos.le
    have hW_def : W = 1 + deriv r (ξ 1) ^ 2 := rfl
    rw [← hW_def]; field_simp [hr_ne, hW_pos.ne', hsqrtW_pos.ne']; rw [hsqW]; ring
  · rw [surfaceMeanCurvature, hE, hF, hG, hL, hM, hN, rpow_three_halves_of_pos hW_pos]
    have hW_def : W = 1 + deriv r (ξ 1) ^ 2 := rfl
    rw [← hW_def]; field_simp [hr_ne, hW_pos.ne', hsqrtW_pos.ne']; ring

end Papers.arxiv_2107_13062
