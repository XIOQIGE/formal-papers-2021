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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Local Parameterization of a Shell Midsurface from a Point Cloud

Shared three-dimensional and two-dimensional Euclidean, tensor, Levi-Civita, and cross-product
primitives together with the meshfree Principal Component Analysis (PCA) local tangent-plane
parameterization of a shell midsurface from a reference-configuration point cloud in
Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, and Yuri Bazilevs,
*A General-Purpose, Inelastic, Rotation-Free Kirchhoff--Love Shell Formulation for Peridynamics*
(`arXiv:2107.13062`, `main.tex`, Section 2.1).

## Main declarations

* **Euclidean and tensor primitives**: `Papers.arxiv_2107_13062.Vec3`,
  `Papers.arxiv_2107_13062.Vec2`,
  `Papers.arxiv_2107_13062.Mat3`, `Papers.arxiv_2107_13062.vec3Mk`,
  `Papers.arxiv_2107_13062.vec2Mk`,
  `Papers.arxiv_2107_13062.inner_vec3_eq_sum`, `Papers.arxiv_2107_13062.norm_sq_vec3_eq_sum`,
  `Papers.arxiv_2107_13062.inner_vec2_eq_sum`, `Papers.arxiv_2107_13062.norm_sq_vec2_eq_sum`,
  `Papers.arxiv_2107_13062.outer3`, `Papers.arxiv_2107_13062.matMulVec3`,
  `Papers.arxiv_2107_13062.leviCivita`,
  `Papers.arxiv_2107_13062.sum_leviCivita_mul_leviCivita`, `Papers.arxiv_2107_13062.cross3`,
  `Papers.arxiv_2107_13062.cross3_apply_eq_sum_leviCivita`,
  `Papers.arxiv_2107_13062.norm_sq_cross3`,
  `Papers.arxiv_2107_13062.hasDerivAt_cross3`.
* **PCA local midsurface parameterization**: `Papers.arxiv_2107_13062.neighborhoodCenter`,
  `Papers.arxiv_2107_13062.sum_sub_neighborhoodCenter`,
  `Papers.arxiv_2107_13062.neighborhoodCenter_add_const`,
  `Papers.arxiv_2107_13062.neighborhoodCenter_const`, `Papers.arxiv_2107_13062.neighborhoodCov`,
  `Papers.arxiv_2107_13062.isSymm_neighborhoodCov`,
  `Papers.arxiv_2107_13062.isHermitian_neighborhoodCov`,
  `Papers.arxiv_2107_13062.quadForm_neighborhoodCov`,
  `Papers.arxiv_2107_13062.posSemidef_neighborhoodCov`,
  `Papers.arxiv_2107_13062.trace_neighborhoodCov`,
  `Papers.arxiv_2107_13062.neighborhoodCov_add_const`,
  `Papers.arxiv_2107_13062.neighborhoodCov_matMulVec3`, `Papers.arxiv_2107_13062.pcaEigenvalue`,
  `Papers.arxiv_2107_13062.pcaOrthonormalBasis`, `Papers.arxiv_2107_13062.pcaBasisVec`,
  `Papers.arxiv_2107_13062.rayleigh_bounds_neighborhoodCov`,
  `Papers.arxiv_2107_13062.IsOrthonormalTangentPair`,
  `Papers.arxiv_2107_13062.isOrthonormalTangentPair_pcaBasisVec`,
  `Papers.arxiv_2107_13062.localParamCoord`,
  `Papers.arxiv_2107_13062.localTangentProj`,
  `Papers.arxiv_2107_13062.norm_sq_localParamCoord_le`,
  `Papers.arxiv_2107_13062.norm_sq_localParamCoord_eq_iff_mem_span`,
  `Papers.arxiv_2107_13062.pca_plane_recovery`, `Papers.arxiv_2107_13062.planarStencil`,
  `Papers.arxiv_2107_13062.pcaEigenvalue_planarStencil`.

## Source correspondence

* `main.tex`:
  * Section 2.1 (`\label{sec:manifold}`, lines 176--217):
    `Papers.arxiv_2107_13062.neighborhoodCenter`
    (Eq. (1)), `Papers.arxiv_2107_13062.neighborhoodCov` (Eq. (2)),
    `Papers.arxiv_2107_13062.pcaEigenvalue`,
    `Papers.arxiv_2107_13062.pcaBasisVec`, `Papers.arxiv_2107_13062.IsOrthonormalTangentPair`,
    `Papers.arxiv_2107_13062.localParamCoord`, `Papers.arxiv_2107_13062.localTangentProj`,
    and `Papers.arxiv_2107_13062.pca_plane_recovery` (Remarks 1--2).
  * Section 2.2:
    `Papers.arxiv_2107_13062.leviCivita` and `Papers.arxiv_2107_13062.cross3`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2107_13062

/-! ### Three-dimensional and two-dimensional Euclidean primitives -/

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$ with the $L^2$ inner product and norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional real Euclidean parametric space $\mathbb{R}^2$ with the $L^2$ norm. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Real $3 \times 3$ matrices representing second-order tensors on $\mathbb{R}^3$. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Construct a vector in `Vec3` from its three Cartesian coordinates. -/
noncomputable def vec3Mk (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

theorem vec3Mk_def (x y z : ℝ) : vec3Mk x y z = WithLp.toLp 2 ![x, y, z] := rfl
@[simp, grind =] theorem vec3Mk_apply_zero (x y z : ℝ) : vec3Mk x y z 0 = x := rfl
@[simp, grind =] theorem vec3Mk_apply_one (x y z : ℝ) : vec3Mk x y z 1 = y := rfl
@[simp, grind =] theorem vec3Mk_apply_two (x y z : ℝ) : vec3Mk x y z 2 = z := rfl

/-- Extensionality for `Vec3` by its three coordinates `0`, `1`, and `2`. -/
theorem ext_vec3 {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp, grind =] theorem vec3Mk_zero : vec3Mk 0 0 0 = 0 := ext_vec3 rfl rfl rfl
theorem vec3Mk_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3Mk (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = vec3Mk x₁ y₁ z₁ + vec3Mk x₂ y₂ z₂ := ext_vec3 rfl rfl rfl
theorem vec3Mk_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3Mk (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) = vec3Mk x₁ y₁ z₁ - vec3Mk x₂ y₂ z₂ := ext_vec3 rfl rfl rfl
theorem vec3Mk_neg (x y z : ℝ) : vec3Mk (-x) (-y) (-z) = -vec3Mk x y z := ext_vec3 rfl rfl rfl
theorem vec3Mk_smul (c x y z : ℝ) : vec3Mk (c * x) (c * y) (c * z) = c • vec3Mk x y z :=
  ext_vec3 rfl rfl rfl

/-- Construct a vector in `Vec2` from its two parametric coordinates. -/
noncomputable def vec2Mk (x y : ℝ) : Vec2 := WithLp.toLp 2 ![x, y]

theorem vec2Mk_def (x y : ℝ) : vec2Mk x y = WithLp.toLp 2 ![x, y] := rfl
@[simp, grind =] theorem vec2Mk_apply_zero (x y : ℝ) : vec2Mk x y 0 = x := rfl
@[simp, grind =] theorem vec2Mk_apply_one (x y : ℝ) : vec2Mk x y 1 = y := rfl

/-- Extensionality for `Vec2` by its two coordinates `0` and `1`. -/
theorem ext_vec2 {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

@[simp, grind =] theorem vec2Mk_zero : vec2Mk 0 0 = 0 := ext_vec2 rfl rfl
theorem vec2Mk_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2Mk (x₁ + x₂) (y₁ + y₂) = vec2Mk x₁ y₁ + vec2Mk x₂ y₂ := ext_vec2 rfl rfl
theorem vec2Mk_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2Mk (x₁ - x₂) (y₁ - y₂) = vec2Mk x₁ y₁ - vec2Mk x₂ y₂ := ext_vec2 rfl rfl
theorem vec2Mk_neg (x y : ℝ) : vec2Mk (-x) (-y) = -vec2Mk x y := ext_vec2 rfl rfl
theorem vec2Mk_smul (c x y : ℝ) : vec2Mk (c * x) (c * y) = c • vec2Mk x y := ext_vec2 rfl rfl

/-- The Euclidean inner product on `Vec3` equals the sum of coordinatewise products. -/
theorem inner_vec3_eq_sum (u v : Vec3) : ⟪u, v⟫_ℝ = ∑ i : Fin 3, u i * v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_vec3_eq_coord (u v : Vec3) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [inner_vec3_eq_sum, Fin.sum_univ_three]

/-- The squared Euclidean norm on `Vec3` equals the sum of squared coordinates. -/
theorem norm_sq_vec3_eq_sum (u : Vec3) : ‖u‖ ^ 2 = ∑ i : Fin 3, u i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (u i)).symm

theorem norm_sq_vec3_eq_coord (u : Vec3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [norm_sq_vec3_eq_sum, Fin.sum_univ_three]
theorem norm_sq_vec3Mk (x y z : ℝ) : ‖vec3Mk x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_vec3_eq_coord, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
theorem inner_vec3Mk (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3Mk x₁ y₁ z₁, vec3Mk x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_vec3_eq_coord, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
    vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]

/-- The Euclidean inner product on `Vec2` equals the sum of coordinatewise products. -/
theorem inner_vec2_eq_sum (u v : Vec2) : ⟪u, v⟫_ℝ = ∑ i : Fin 2, u i * v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_vec2_eq_coord (u v : Vec2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [inner_vec2_eq_sum, Fin.sum_univ_two]

/-- The squared Euclidean norm on `Vec2` equals the sum of squared coordinates. -/
theorem norm_sq_vec2_eq_sum (u : Vec2) : ‖u‖ ^ 2 = ∑ i : Fin 2, u i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (u i)).symm

theorem norm_sq_vec2_eq_coord (u : Vec2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [norm_sq_vec2_eq_sum, Fin.sum_univ_two]
theorem norm_sq_vec2Mk (x y : ℝ) : ‖vec2Mk x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_vec2_eq_coord, vec2Mk_apply_zero, vec2Mk_apply_one]
theorem inner_vec2Mk (x₁ y₁ x₂ y₂ : ℝ) : ⟪vec2Mk x₁ y₁, vec2Mk x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_vec2_eq_coord, vec2Mk_apply_zero, vec2Mk_apply_one, vec2Mk_apply_zero, vec2Mk_apply_one]

/-! ### Rank-one outer products and matrix-vector action on `Vec3` -/

/-- Rank-one outer product $\mathbf{u} \otimes \mathbf{v}$ on `Vec3` with entries
$(\mathbf{u} \otimes \mathbf{v})_{ij} = u_i v_j$. -/
def outer3 (u v : Vec3) : Mat3 := Matrix.of fun i j ↦ u i * v j

theorem outer3_def (u v : Vec3) : outer3 u v = Matrix.of fun i j ↦ u i * v j := rfl
@[simp, grind =] theorem outer3_apply (u v : Vec3) (i j : Fin 3) : outer3 u v i j = u i * v j := rfl
@[simp, grind =] theorem transpose_outer3 (u v : Vec3) : (outer3 u v)ᵀ = outer3 v u := by
  ext i j; simp only [transpose_apply, outer3_apply, mul_comm]
/-- A self-dyadic product $\mathbf{u} \otimes \mathbf{u}$ is symmetric. -/
theorem isSymm_outer3_self (u : Vec3) : (outer3 u u).IsSymm := transpose_outer3 u u
/-- A self-dyadic product $\mathbf{u} \otimes \mathbf{u}$ is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_outer3_self (u : Vec3) : (outer3 u u).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, outer3_apply, mul_comm]
@[simp, grind =] theorem trace_outer3 (u v : Vec3) : (outer3 u v).trace = ⟪u, v⟫_ℝ := by
  rw [Matrix.trace, inner_vec3_eq_sum]; rfl
theorem trace_outer3_self (u : Vec3) : (outer3 u u).trace = ‖u‖ ^ 2 := by
  rw [trace_outer3, real_inner_self_eq_norm_sq]
@[simp, grind =] theorem outer3_zero_left (v : Vec3) : outer3 0 v = 0 := by
  ext i j; simp only [outer3_apply, PiLp.zero_apply, zero_mul, Matrix.zero_apply]
@[simp, grind =] theorem outer3_zero_right (u : Vec3) : outer3 u 0 = 0 := by
  ext i j; simp only [outer3_apply, PiLp.zero_apply, mul_zero, Matrix.zero_apply]
theorem outer3_add_left (u₁ u₂ v : Vec3) : outer3 (u₁ + u₂) v = outer3 u₁ v + outer3 u₂ v := by
  ext i j; simp only [outer3_apply, PiLp.add_apply, Matrix.add_apply, add_mul]
theorem outer3_add_right (u v₁ v₂ : Vec3) : outer3 u (v₁ + v₂) = outer3 u v₁ + outer3 u v₂ := by
  ext i j; simp only [outer3_apply, PiLp.add_apply, Matrix.add_apply, mul_add]
theorem outer3_smul_left (c : ℝ) (u v : Vec3) : outer3 (c • u) v = c • outer3 u v := by
  ext i j; simp only [outer3_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
theorem outer3_smul_right (c : ℝ) (u v : Vec3) : outer3 u (c • v) = c • outer3 u v := by
  ext i j; simp only [outer3_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm]

/-- Action of a $3 \times 3$ matrix `M : Mat3` on a Euclidean vector `v : Vec3`. -/
noncomputable def matMulVec3 (M : Mat3) (v : Vec3) : Vec3 := WithLp.toLp 2 (M *ᵥ v.ofLp)

theorem matMulVec3_def (M : Mat3) (v : Vec3) : matMulVec3 M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl
@[simp, grind =] theorem matMulVec3_apply (M : Mat3) (v : Vec3) (i : Fin 3) :
    matMulVec3 M v i = ∑ j : Fin 3, M i j * v j := rfl
@[simp, grind =] theorem matMulVec3_zero_left (v : Vec3) : matMulVec3 0 v = 0 := by
  ext i; simp only [matMulVec3_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    PiLp.zero_apply]
@[simp, grind =] theorem matMulVec3_zero_right (M : Mat3) : matMulVec3 M 0 = 0 := by
  ext i; simp only [matMulVec3_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
theorem matMulVec3_add_left (M N : Mat3) (v : Vec3) :
    matMulVec3 (M + N) v = matMulVec3 M v + matMulVec3 N v := by
  ext i; simp only [matMulVec3_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
    PiLp.add_apply]
theorem matMulVec3_add (M : Mat3) (u v : Vec3) :
    matMulVec3 M (u + v) = matMulVec3 M u + matMulVec3 M v := by
  ext i; simp only [matMulVec3_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
theorem matMulVec3_sub (M : Mat3) (u v : Vec3) :
    matMulVec3 M (u - v) = matMulVec3 M u - matMulVec3 M v := by
  ext i; simp only [matMulVec3_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem matMulVec3_smul_left (c : ℝ) (M : Mat3) (v : Vec3) :
    matMulVec3 (c • M) v = c • matMulVec3 M v := by
  ext i; simp only [matMulVec3_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]
theorem matMulVec3_smul (M : Mat3) (c : ℝ) (v : Vec3) :
    matMulVec3 M (c • v) = c • matMulVec3 M v := by
  ext i; simp only [matMulVec3_apply, PiLp.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
theorem matMulVec3_sum {ι : Type*} (s : Finset ι) (M : Mat3) (f : ι → Vec3) :
    matMulVec3 M (∑ q ∈ s, f q) = ∑ q ∈ s, matMulVec3 M (f q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, matMulVec3_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matMulVec3_add, ih]
theorem sum_matMulVec3 {ι : Type*} (s : Finset ι) (F : ι → Mat3) (v : Vec3) :
    matMulVec3 (∑ q ∈ s, F q) v = ∑ q ∈ s, matMulVec3 (F q) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, matMulVec3_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matMulVec3_add_left, ih]
@[simp, grind =] theorem matMulVec3_one (v : Vec3) : matMulVec3 1 v = v := by
  ext i; simp only [matMulVec3_def, one_mulVec, toLp_ofLp]

/-- Associativity of matrix multiplication with `matMulVec3`. -/
theorem matMulVec3_mul (M N : Mat3) (v : Vec3) :
    matMulVec3 (M * N) v = matMulVec3 M (matMulVec3 N v) := by
  simp only [matMulVec3_def, mulVec_mulVec]

/-- Transpose adjointness of `matMulVec3` with respect to the Euclidean inner product. -/
theorem inner_matMulVec3_left (M : Mat3) (u v : Vec3) :
    ⟪matMulVec3 M u, v⟫_ℝ = ⟪u, matMulVec3 Mᵀ v⟫_ℝ := by
  simp only [inner_vec3_eq_sum, matMulVec3_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[simp, grind =] theorem matMulVec3_outer3 (u v w : Vec3) :
    matMulVec3 (outer3 u v) w = ⟪v, w⟫_ℝ • u := by
  ext i
  simp only [matMulVec3_apply, outer3_apply, PiLp.smul_apply, smul_eq_mul, inner_vec3_eq_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Congruence transformation of a rank-one outer product under linear action `matMulVec3 R`. -/
theorem outer3_matMulVec3 (R : Mat3) (u v : Vec3) :
    outer3 (matMulVec3 R u) (matMulVec3 R v) = R * outer3 u v * Rᵀ := by
  ext i j
  simp only [outer3_apply, matMulVec3_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-! ### Three-dimensional Levi-Civita alternator and Euclidean cross product -/

/-- Three-dimensional Levi-Civita alternating symbol $\epsilon_{ijk} \in \{-1, 0, 1\}$. -/
def leviCivita (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

theorem leviCivita_def (i j k : Fin 3) :
    leviCivita i j k =
      if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
      else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
      else 0 := rfl

/-- Swapping the first and second indices negates `leviCivita`. -/
theorem leviCivita_swap12 (i j k : Fin 3) : leviCivita j i k = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita]
/-- Swapping the second and third indices negates `leviCivita`. -/
theorem leviCivita_swap23 (i j k : Fin 3) : leviCivita i k j = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita]
/-- Swapping the first and third indices negates `leviCivita`. -/
theorem leviCivita_swap13 (i j k : Fin 3) : leviCivita k j i = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita]
/-- Cyclic permutation of indices preserves `leviCivita`. -/
theorem leviCivita_cyclic (i j k : Fin 3) : leviCivita j k i = leviCivita i j k := by
  rw [leviCivita_swap13, leviCivita_swap23, neg_neg]
@[simp, grind =] theorem leviCivita_self12 (i k : Fin 3) : leviCivita i i k = 0 := by
  linarith [leviCivita_swap12 i i k]
@[simp, grind =] theorem leviCivita_self23 (i j : Fin 3) : leviCivita i j j = 0 := by
  linarith [leviCivita_swap23 i j j]
@[simp, grind =] theorem leviCivita_self13 (i j : Fin 3) : leviCivita i j i = 0 := by
  linarith [leviCivita_swap13 i j i]

/-- Single-index $\epsilon$-$\delta$ contraction identity
$\sum_i \epsilon_{ijk} \epsilon_{ilm} = \delta_{jl}\delta_{km} - \delta_{jm}\delta_{kl}$. -/
theorem sum_leviCivita_mul_leviCivita (j k l m : Fin 3) :
    ∑ i : Fin 3, leviCivita i j k * leviCivita i l m =
      (if j = l then (1 : ℝ) else 0) * (if k = m then 1 else 0) -
        (if j = m then 1 else 0) * (if k = l then 1 else 0) := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;>
    norm_num [Fin.sum_univ_three, leviCivita]

/-- Euclidean cross product $\mathbf{u} \times \mathbf{v}$ on `Vec3`. -/
noncomputable def cross3 (u v : Vec3) : Vec3 := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

theorem cross3_def (u v : Vec3) : cross3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := rfl
@[simp, grind =] theorem cross3_apply_zero (u v : Vec3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 :=
  rfl
@[simp, grind =] theorem cross3_apply_one (u v : Vec3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 :=
  rfl
@[simp, grind =] theorem cross3_apply_two (u v : Vec3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 :=
  rfl

/-- Coordinate expansion of `cross3` via the Levi-Civita symbol:
$(\mathbf{u} \times \mathbf{v})_i = \sum_{j,k} \epsilon_{ijk} u_j v_k$. -/
theorem cross3_apply_eq_sum_leviCivita (u v : Vec3) (i : Fin 3) :
    cross3 u v i = ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k * u j * v k := by
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cross3_apply_zero,
        cross3_apply_one, cross3_apply_two, Fin.sum_univ_three, leviCivita]
      norm_num; ring

/-- Skew-symmetry $\mathbf{u} \times \mathbf{v} = -(\mathbf{v} \times \mathbf{u})$ on `Vec3`. -/
theorem cross3_anticomm (u v : Vec3) : cross3 u v = -cross3 v u := by
  rw [cross3_def, cross3_def, ← toLp_neg, cross_anticomm]

@[simp, grind =] theorem cross3_self (u : Vec3) : cross3 u u = 0 := by
  simp only [cross3_def, cross_self, toLp_zero]
@[simp, grind =] theorem cross3_zero_left (v : Vec3) : cross3 0 v = 0 := by
  simp only [cross3_def, ofLp_zero, map_zero, LinearMap.zero_apply, toLp_zero]
@[simp, grind =] theorem cross3_zero_right (u : Vec3) : cross3 u 0 = 0 := by
  simp only [cross3_def, ofLp_zero, map_zero, toLp_zero]
theorem cross3_add_left (u₁ u₂ v : Vec3) : cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  simp only [cross3_def, ofLp_add, map_add, LinearMap.add_apply, toLp_add]
theorem cross3_add_right (u v₁ v₂ : Vec3) : cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  simp only [cross3_def, ofLp_add, map_add, toLp_add]
theorem cross3_sub_left (u₁ u₂ v : Vec3) : cross3 (u₁ - u₂) v = cross3 u₁ v - cross3 u₂ v := by
  simp only [cross3_def, ofLp_sub, map_sub, LinearMap.sub_apply, toLp_sub]
theorem cross3_sub_right (u v₁ v₂ : Vec3) : cross3 u (v₁ - v₂) = cross3 u v₁ - cross3 u v₂ := by
  simp only [cross3_def, ofLp_sub, map_sub, toLp_sub]
theorem cross3_smul_left (c : ℝ) (u v : Vec3) : cross3 (c • u) v = c • cross3 u v := by
  simp only [cross3_def, ofLp_smul, map_smul, LinearMap.smul_apply, toLp_smul]
theorem cross3_smul_right (c : ℝ) (u v : Vec3) : cross3 u (c • v) = c • cross3 u v := by
  simp only [cross3_def, ofLp_smul, map_smul, toLp_smul]
@[simp, grind =] theorem inner_self_left_cross3 (u v : Vec3) : ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [inner_vec3_eq_coord, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
@[simp, grind =] theorem inner_self_right_cross3 (u v : Vec3) : ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [inner_vec3_eq_coord, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Binet--Cauchy scalar quadruple product identity for `cross3`. -/
theorem inner_cross3_cross3 (u₁ v₁ u₂ v₂ : Vec3) :
    ⟪cross3 u₁ v₁, cross3 u₂ v₂⟫_ℝ =
      ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ - ⟪u₁, v₂⟫_ℝ * ⟪v₁, u₂⟫_ℝ := by
  simp only [inner_vec3_eq_coord, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- Lagrange's identity $\|\mathbf{u} \times \mathbf{v}\|^2 = \|\mathbf{u}\|^2 \|\mathbf{v}\|^2 -
\langle \mathbf{u}, \mathbf{v} \rangle^2$ on `Vec3`. -/
theorem norm_sq_cross3 (u v : Vec3) : ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross3_cross3, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm u v, ← sq]

/-- Coordinatewise characterization of `HasDerivAt` for curves in `Vec3`. -/
theorem hasDerivAt_vec3_iff {u : ℝ → Vec3} {u' : Vec3} {t : ℝ} :
    HasDerivAt u u' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' i) t :=
  ⟨fun hu i ↦ (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt t hu,
   fun hu ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
     (hasDerivAt_pi.mpr hu)⟩

/-- Product rule for differentiating the Euclidean cross product of two curves `u, v : ℝ → Vec3`. -/
theorem hasDerivAt_cross3 {u v : ℝ → Vec3} {u' v' : Vec3} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ cross3 (u s) (v s)) (cross3 u' (v t) + cross3 (u t) v') t := by
  rw [hasDerivAt_vec3_iff] at hu hv ⊢
  intro i; fin_cases i
  · rw [Fin.zero_eta]
    exact (((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))).congr_deriv
      (by simp only [cross3_apply_zero, PiLp.add_apply]; ring)
  · rw [Fin.mk_one]
    exact (((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))).congr_deriv
      (by simp only [cross3_apply_one, PiLp.add_apply]; ring)
  · simp only [Fin.reduceFinMk]
    exact (((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))).congr_deriv
      (by simp only [cross3_apply_two, PiLp.add_apply]; ring)

/-! ### Neighborhood centroid and empirical covariance matrix -/

/-- Empirical centroid $\bar{\mathbf{X}} = \frac{1}{|s|} \sum_{q \in s} \mathbf{X}_q$ of a finite
point cloud `X` indexed by `s`. -/
noncomputable def neighborhoodCenter {ι : Type*} (s : Finset ι) (X : ι → Vec3) : Vec3 :=
  (s.card : ℝ)⁻¹ • ∑ q ∈ s, X q

theorem neighborhoodCenter_def {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    neighborhoodCenter s X = (s.card : ℝ)⁻¹ • ∑ q ∈ s, X q := rfl
@[simp, grind =] theorem neighborhoodCenter_empty {ι : Type*} (X : ι → Vec3) :
    neighborhoodCenter (∅ : Finset ι) X = 0 := by
  simp only [neighborhoodCenter_def, Finset.card_empty, Nat.cast_zero, _root_.inv_zero, zero_smul]
theorem neighborhoodCenter_apply {ι : Type*} (s : Finset ι) (X : ι → Vec3) (i : Fin 3) :
    neighborhoodCenter s X i = (s.card : ℝ)⁻¹ * ∑ q ∈ s, X q i := by
  simp only [neighborhoodCenter_def, PiLp.smul_apply, smul_eq_mul]; congr 1
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Zero-sum centering identity $\sum_{q \in s} (\mathbf{X}_q - \bar{\mathbf{X}}) = \mathbf{0}$
for any nonempty finite neighborhood `s`. -/
theorem sum_sub_neighborhoodCenter {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (X : ι → Vec3) :
    ∑ q ∈ s, (X q - neighborhoodCenter s X) = 0 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    neighborhoodCenter_def, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- Translation equivariance of `neighborhoodCenter` on any nonempty finite neighborhood `s`. -/
theorem neighborhoodCenter_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (X : ι → Vec3) (c : Vec3) :
    neighborhoodCenter s (fun q ↦ X q + c) = neighborhoodCenter s X + c := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [neighborhoodCenter_def, Finset.sum_add_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hcard, one_smul,
    ← neighborhoodCenter_def]

/-- Constant-cloud fixed-point identity for `neighborhoodCenter` on any nonempty neighborhood. -/
theorem neighborhoodCenter_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : Vec3) :
    neighborhoodCenter s (fun _ ↦ c) = c := by
  simpa only [zero_add, neighborhoodCenter_def, Finset.sum_const_zero, smul_zero] using
    neighborhoodCenter_add_const hs (fun _ ↦ (0 : Vec3)) c

/-- Linear equivariance of `neighborhoodCenter` under any $3 \times 3$ matrix `R`. -/
theorem neighborhoodCenter_matMulVec3 {ι : Type*} (s : Finset ι) (R : Mat3) (X : ι → Vec3) :
    neighborhoodCenter s (fun q ↦ matMulVec3 R (X q)) = matMulVec3 R (neighborhoodCenter s X) := by
  rw [neighborhoodCenter_def, neighborhoodCenter_def, matMulVec3_smul, matMulVec3_sum]

/-- Empirical neighborhood covariance matrix $\pmb{\mathcal{C}} = \frac{1}{|s|} \sum_{q \in s}
(\mathbf{X}_q - \bar{\mathbf{X}})(\mathbf{X}_q - \bar{\mathbf{X}})^{\mathsf{T}}$. -/
noncomputable def neighborhoodCov {ι : Type*} (s : Finset ι) (X : ι → Vec3) : Mat3 :=
  (s.card : ℝ)⁻¹ • ∑ q ∈ s, outer3 (X q - neighborhoodCenter s X) (X q - neighborhoodCenter s X)

theorem neighborhoodCov_def {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    neighborhoodCov s X = (s.card : ℝ)⁻¹ •
      ∑ q ∈ s, outer3 (X q - neighborhoodCenter s X) (X q - neighborhoodCenter s X) := rfl
@[simp, grind =] theorem neighborhoodCov_empty {ι : Type*} (X : ι → Vec3) :
    neighborhoodCov (∅ : Finset ι) X = 0 := by
  simp only [neighborhoodCov_def, Finset.card_empty, Nat.cast_zero, _root_.inv_zero,
    Finset.sum_empty, zero_smul]
theorem neighborhoodCov_const {ι : Type*} (s : Finset ι) (c : Vec3) :
    neighborhoodCov s (fun _ ↦ c) = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact neighborhoodCov_empty _
  · simp only [neighborhoodCov_def, neighborhoodCenter_const hs, sub_self, outer3_zero_left,
      Finset.sum_const_zero, smul_zero]
theorem neighborhoodCov_apply {ι : Type*} (s : Finset ι) (X : ι → Vec3) (i j : Fin 3) :
    neighborhoodCov s X i j = (s.card : ℝ)⁻¹ * ∑ q ∈ s,
      (X q i - neighborhoodCenter s X i) * (X q j - neighborhoodCenter s X j) := by
  simp only [neighborhoodCov_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    outer3_apply, PiLp.sub_apply]

/-- The empirical covariance matrix `neighborhoodCov s X` is symmetric. -/
theorem isSymm_neighborhoodCov {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    (neighborhoodCov s X).IsSymm := by
  ext i j; simp only [transpose_apply, neighborhoodCov_apply, mul_comm]
/-- The empirical covariance matrix `neighborhoodCov s X` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_neighborhoodCov {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    (neighborhoodCov s X).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, neighborhoodCov_apply, mul_comm]

theorem matMulVec3_neighborhoodCov {ι : Type*} (s : Finset ι) (X : ι → Vec3) (v : Vec3) :
    matMulVec3 (neighborhoodCov s X) v = (s.card : ℝ)⁻¹ • ∑ q ∈ s,
      ⟪X q - neighborhoodCenter s X, v⟫_ℝ • (X q - neighborhoodCenter s X) := by
  rw [neighborhoodCov_def, matMulVec3_smul_left, sum_matMulVec3]; simp only [matMulVec3_outer3]

/-- Directional variance quadratic-form identity
$\langle \mathbf{v}, \pmb{\mathcal{C}}\mathbf{v} \rangle = \frac{1}{|s|} \sum_{q \in s}
\langle \mathbf{X}_q - \bar{\mathbf{X}}, \mathbf{v} \rangle^2$. -/
theorem quadForm_neighborhoodCov {ι : Type*} (s : Finset ι) (X : ι → Vec3) (v : Vec3) :
    ⟪v, matMulVec3 (neighborhoodCov s X) v⟫_ℝ =
      (s.card : ℝ)⁻¹ * ∑ q ∈ s, ⟪X q - neighborhoodCenter s X, v⟫_ℝ ^ 2 := by
  rw [matMulVec3_neighborhoodCov, real_inner_smul_right, inner_sum]; congr 1
  exact Finset.sum_congr rfl fun q _ ↦ by rw [real_inner_smul_right, real_inner_comm v, sq]

/-- Every empirical covariance matrix `neighborhoodCov s X` is positive semidefinite. -/
theorem posSemidef_neighborhoodCov {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    (neighborhoodCov s X).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_neighborhoodCov s X) fun x ↦ ?_
  have hquad := quadForm_neighborhoodCov s X (WithLp.toLp 2 x)
  have hdot : star x ⬝ᵥ (neighborhoodCov s X *ᵥ x) =
      ⟪WithLp.toLp 2 x, matMulVec3 (neighborhoodCov s X) (WithLp.toLp 2 x)⟫_ℝ := by
    simp only [star_trivial, dotProduct, mulVec, inner_vec3_eq_sum, matMulVec3_apply]
  rw [hdot, hquad]; positivity

/-- The trace of `neighborhoodCov s X` equals the mean squared Euclidean distance to the
centroid. -/
theorem trace_neighborhoodCov {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    (neighborhoodCov s X).trace =
      (s.card : ℝ)⁻¹ * ∑ q ∈ s, ‖X q - neighborhoodCenter s X‖ ^ 2 := by
  rw [neighborhoodCov_def, trace_smul, smul_eq_mul, trace_sum]; simp only [trace_outer3_self]

/-- Translation invariance of `neighborhoodCov` on any nonempty finite neighborhood `s`. -/
theorem neighborhoodCov_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (X : ι → Vec3) (c : Vec3) :
    neighborhoodCov s (fun q ↦ X q + c) = neighborhoodCov s X := by
  simp only [neighborhoodCov_def, neighborhoodCenter_add_const hs, add_sub_add_right_eq_sub]

/-- Congruence covariance $\pmb{\mathcal{C}}(\mathbf{R}\mathbf{X}) =
\mathbf{R}\pmb{\mathcal{C}}(\mathbf{X})\mathbf{R}^{\mathsf{T}}$ under any `R : Mat3`. -/
theorem neighborhoodCov_matMulVec3 {ι : Type*} (s : Finset ι) (R : Mat3) (X : ι → Vec3) :
    neighborhoodCov s (fun q ↦ matMulVec3 R (X q)) = R * neighborhoodCov s X * Rᵀ := by
  rw [neighborhoodCov_def, neighborhoodCov_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [neighborhoodCenter_matMulVec3, ← matMulVec3_sub, outer3_matMulVec3]

/-! ### Spectral PCA tangent-plane basis -/

/-- Sorted eigenvalues $\lambda_0 \ge \lambda_1 \ge \lambda_2$ of `neighborhoodCov s X` in
non-increasing order. -/
noncomputable def pcaEigenvalue {ι : Type*} (s : Finset ι) (X : ι → Vec3) (k : Fin 3) : ℝ :=
  (isHermitian_neighborhoodCov s X).eigenvalues₀ ((Fin.castOrderIso (Fintype.card_fin 3)).symm k)

theorem pcaEigenvalue_def {ι : Type*} (s : Finset ι) (X : ι → Vec3) (k : Fin 3) :
    pcaEigenvalue s X k = (isHermitian_neighborhoodCov s X).eigenvalues₀
      ((Fin.castOrderIso (Fintype.card_fin 3)).symm k) := rfl

/-- Index permutation aligning `IsHermitian.eigenvectorBasis` with `eigenvalues₀`. -/
noncomputable def pcaEigenPerm : Fin 3 ≃ Fin 3 :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))).symm.trans
    (Fin.castOrderIso (Fintype.card_fin 3)).toEquiv

/-- Canonical orthonormal basis of `Vec3` consisting of eigenvectors of `neighborhoodCov s X`
ordered by non-increasing eigenvalues `pcaEigenvalue s X`. -/
noncomputable def pcaOrthonormalBasis {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    OrthonormalBasis (Fin 3) ℝ Vec3 :=
  (isHermitian_neighborhoodCov s X).eigenvectorBasis.reindex pcaEigenPerm

private theorem eigenvalues_pcaEigenPerm_symm {ι : Type*} (s : Finset ι) (X : ι → Vec3)
    (k : Fin 3) :
    (isHermitian_neighborhoodCov s X).eigenvalues (pcaEigenPerm.symm k) = pcaEigenvalue s X k := by
  simp only [IsHermitian.eigenvalues, pcaEigenPerm, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, pcaEigenvalue_def]; rfl

/-- The `k`-th orthonormal PCA eigenvector of `neighborhoodCov s X`, where `k = 0, 1` span the
approximate tangent plane $(\boldsymbol\psi_1, \boldsymbol\psi_2)$. -/
noncomputable def pcaBasisVec {ι : Type*} (s : Finset ι) (X : ι → Vec3) (k : Fin 3) : Vec3 :=
  pcaOrthonormalBasis s X k

theorem pcaBasisVec_def {ι : Type*} (s : Finset ι) (X : ι → Vec3) (k : Fin 3) :
    pcaBasisVec s X k = pcaOrthonormalBasis s X k := rfl

/-- The PCA eigenvalues `pcaEigenvalue s X` are sorted in non-increasing (`Antitone`) order. -/
theorem antitone_pcaEigenvalue {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    Antitone (pcaEigenvalue s X) :=
  (isHermitian_neighborhoodCov s X).eigenvalues₀_antitone.comp_monotone
    (Fin.castOrderIso (Fintype.card_fin 3)).symm.monotone

theorem pcaEigenvalue_one_le_zero {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    pcaEigenvalue s X 1 ≤ pcaEigenvalue s X 0 := antitone_pcaEigenvalue s X (by decide)
theorem pcaEigenvalue_two_le_one {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    pcaEigenvalue s X 2 ≤ pcaEigenvalue s X 1 := antitone_pcaEigenvalue s X (by decide)

/-- Every PCA eigenvalue of `neighborhoodCov s X` is nonnegative. -/
theorem pcaEigenvalue_nonneg {ι : Type*} (s : Finset ι) (X : ι → Vec3) (k : Fin 3) :
    0 ≤ pcaEigenvalue s X k := by
  rw [← eigenvalues_pcaEigenPerm_symm]; exact (posSemidef_neighborhoodCov s X).eigenvalues_nonneg _

/-- The sum of the three PCA eigenvalues equals the trace of `neighborhoodCov s X`. -/
theorem sum_pcaEigenvalue_eq_trace {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    ∑ k : Fin 3, pcaEigenvalue s X k = (neighborhoodCov s X).trace := by
  rw [(isHermitian_neighborhoodCov s X).trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← pcaEigenPerm.symm.sum_comp (isHermitian_neighborhoodCov s X).eigenvalues]
  exact Finset.sum_congr rfl fun k _ ↦ (eigenvalues_pcaEigenPerm_symm s X k).symm

/-- Spectral eigenvalue equation $\pmb{\mathcal{C}} \boldsymbol\psi_k = \lambda_k \boldsymbol\psi_k$
for each PCA basis vector `pcaBasisVec s X k`. -/
theorem matMulVec3_neighborhoodCov_pcaBasisVec {ι : Type*} (s : Finset ι) (X : ι → Vec3)
    (k : Fin 3) :
    matMulVec3 (neighborhoodCov s X) (pcaBasisVec s X k) =
      pcaEigenvalue s X k • pcaBasisVec s X k := by
  have hmul := (isHermitian_neighborhoodCov s X).mulVec_eigenvectorBasis (pcaEigenPerm.symm k)
  ext i
  simpa only [pcaBasisVec_def, pcaOrthonormalBasis, OrthonormalBasis.reindex_apply,
    eigenvalues_pcaEigenPerm_symm, matMulVec3_def, ofLp_toLp, PiLp.smul_apply, Pi.smul_apply]
    using congrArg (fun w : Fin 3 → ℝ ↦ w i) hmul

/-- The three PCA eigenvectors `pcaBasisVec s X` form an orthonormal family in `Vec3`. -/
theorem orthonormal_pcaBasisVec {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    Orthonormal ℝ (pcaBasisVec s X) := (pcaOrthonormalBasis s X).orthonormal

@[simp, grind =] theorem norm_pcaBasisVec {ι : Type*} (s : Finset ι) (X : ι → Vec3) (k : Fin 3) :
    ‖pcaBasisVec s X k‖ = 1 := (orthonormal_pcaBasisVec s X).1 k
theorem inner_pcaBasisVec_eq_ite {ι : Type*} (s : Finset ι) (X : ι → Vec3) (j k : Fin 3) :
    ⟪pcaBasisVec s X j, pcaBasisVec s X k⟫_ℝ = if j = k then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_pcaBasisVec s X) j k
theorem inner_pcaBasisVec_of_ne {ι : Type*} (s : Finset ι) (X : ι → Vec3)
    {j k : Fin 3} (hjk : j ≠ k) : ⟪pcaBasisVec s X j, pcaBasisVec s X k⟫_ℝ = 0 :=
  (orthonormal_pcaBasisVec s X).2 hjk

/-- Orthonormal basis expansion of any vector `v : Vec3` in `pcaBasisVec s X`. -/
theorem sum_inner_smul_pcaBasisVec {ι : Type*} (s : Finset ι) (X : ι → Vec3) (v : Vec3) :
    ∑ k : Fin 3, ⟪pcaBasisVec s X k, v⟫_ℝ • pcaBasisVec s X k = v :=
  (pcaOrthonormalBasis s X).sum_repr' v

/-- Parseval norm-squared identity in the PCA orthonormal basis `pcaBasisVec s X`. -/
theorem sum_sq_inner_pcaBasisVec {ι : Type*} (s : Finset ι) (X : ι → Vec3) (v : Vec3) :
    ∑ k : Fin 3, ⟪v, pcaBasisVec s X k⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have hrepr : ‖(pcaOrthonormalBasis s X).repr v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [(pcaOrthonormalBasis s X).repr.norm_map]
  rw [← hrepr, norm_sq_vec3_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, pcaBasisVec_def]

/-- Spectral diagonalization $\langle \mathbf{v}, \pmb{\mathcal{C}}\mathbf{v} \rangle =
\sum_{k=0}^2 \lambda_k \langle \mathbf{v}, \boldsymbol\psi_k \rangle^2$. -/
theorem quadForm_neighborhoodCov_eq_sum_pcaEigenvalue {ι : Type*} (s : Finset ι)
    (X : ι → Vec3) (v : Vec3) :
    ⟪v, matMulVec3 (neighborhoodCov s X) v⟫_ℝ =
      ∑ k : Fin 3, pcaEigenvalue s X k * ⟪v, pcaBasisVec s X k⟫_ℝ ^ 2 := by
  have hv : matMulVec3 (neighborhoodCov s X) v = matMulVec3 (neighborhoodCov s X)
      (∑ k : Fin 3, ⟪pcaBasisVec s X k, v⟫_ℝ • pcaBasisVec s X k) := by
    rw [sum_inner_smul_pcaBasisVec]
  rw [hv, matMulVec3_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matMulVec3_smul, matMulVec3_neighborhoodCov_pcaBasisVec, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm v (pcaBasisVec s X k)]; ring

/-- Rayleigh--Ritz extremal bounds $\lambda_2 \le \langle \mathbf{u}, \pmb{\mathcal{C}}\mathbf{u}
\rangle \le \lambda_0$ for any unit vector `u : Vec3`. -/
theorem rayleigh_bounds_neighborhoodCov {ι : Type*} (s : Finset ι) (X : ι → Vec3) {u : Vec3}
    (hu : ‖u‖ = 1) :
    pcaEigenvalue s X 2 ≤ ⟪u, matMulVec3 (neighborhoodCov s X) u⟫_ℝ ∧
      ⟪u, matMulVec3 (neighborhoodCov s X) u⟫_ℝ ≤ pcaEigenvalue s X 0 := by
  have hparseval := sum_sq_inner_pcaBasisVec s X u
  have hspec := quadForm_neighborhoodCov_eq_sum_pcaEigenvalue s X u
  rw [hu, one_pow, Fin.sum_univ_three] at hparseval
  rw [Fin.sum_univ_three] at hspec
  have h01 := pcaEigenvalue_one_le_zero s X
  have h12 := pcaEigenvalue_two_le_one s X
  have s0 := sq_nonneg ⟪u, pcaBasisVec s X 0⟫_ℝ
  have s1 := sq_nonneg ⟪u, pcaBasisVec s X 1⟫_ℝ
  have s2 := sq_nonneg ⟪u, pcaBasisVec s X 2⟫_ℝ
  constructor
  · calc pcaEigenvalue s X 2
      _ = pcaEigenvalue s X 2 * (⟪u, pcaBasisVec s X 0⟫_ℝ ^ 2 +
            ⟪u, pcaBasisVec s X 1⟫_ℝ ^ 2 + ⟪u, pcaBasisVec s X 2⟫_ℝ ^ 2) := by
          rw [hparseval, mul_one]
      _ ≤ ⟪u, matMulVec3 (neighborhoodCov s X) u⟫_ℝ := by
          rw [hspec]; linarith [mul_le_mul_of_nonneg_right (le_trans h12 h01) s0,
            mul_le_mul_of_nonneg_right h12 s1]
  · calc ⟪u, matMulVec3 (neighborhoodCov s X) u⟫_ℝ
      _ ≤ pcaEigenvalue s X 0 * (⟪u, pcaBasisVec s X 0⟫_ℝ ^ 2 +
            ⟪u, pcaBasisVec s X 1⟫_ℝ ^ 2 + ⟪u, pcaBasisVec s X 2⟫_ℝ ^ 2) := by
          rw [hspec]; linarith [mul_le_mul_of_nonneg_right h01 s1,
            mul_le_mul_of_nonneg_right (le_trans h12 h01) s2]
      _ = pcaEigenvalue s X 0 := by rw [hparseval, mul_one]

/-- Any strictly positive PCA eigenvalue implies that `s` is nonempty. -/
theorem nonempty_of_pcaEigenvalue_pos {ι : Type*} {s : Finset ι} {X : ι → Vec3} {k : Fin 3}
    (hk : 0 < pcaEigenvalue s X k) : s.Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exfalso
    have htr : ∑ j : Fin 3, pcaEigenvalue (∅ : Finset ι) X j = 0 := by
      rw [sum_pcaEigenvalue_eq_trace, neighborhoodCov_empty, trace_zero]
    have hle := Finset.single_le_sum (fun j _ ↦ pcaEigenvalue_nonneg ∅ X j) (Finset.mem_univ k)
    linarith
  · exact hs

/-- Predicate stating that `ψ₁, ψ₂ : Vec3` form an orthonormal tangent-plane basis pair. -/
def IsOrthonormalTangentPair (ψ₁ ψ₂ : Vec3) : Prop := ‖ψ₁‖ = 1 ∧ ‖ψ₂‖ = 1 ∧ ⟪ψ₁, ψ₂⟫_ℝ = 0

@[simp, grind =] theorem isOrthonormalTangentPair_iff (ψ₁ ψ₂ : Vec3) :
    IsOrthonormalTangentPair ψ₁ ψ₂ ↔ ‖ψ₁‖ = 1 ∧ ‖ψ₂‖ = 1 ∧ ⟪ψ₁, ψ₂⟫_ℝ = 0 := Iff.rfl
theorem IsOrthonormalTangentPair.symm {ψ₁ ψ₂ : Vec3} (h : IsOrthonormalTangentPair ψ₁ ψ₂) :
    IsOrthonormalTangentPair ψ₂ ψ₁ := ⟨h.2.1, h.1, by rw [real_inner_comm, h.2.2]⟩
theorem IsOrthonormalTangentPair.norm_cross3 {ψ₁ ψ₂ : Vec3}
    (h : IsOrthonormalTangentPair ψ₁ ψ₂) : ‖cross3 ψ₁ ψ₂‖ = 1 := by
  have hsq : ‖cross3 ψ₁ ψ₂‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_cross3, h.1, h.2.1, h.2.2]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- The first two PCA eigenvectors `(pcaBasisVec s X 0, pcaBasisVec s X 1)` form an orthonormal
tangent pair. -/
theorem isOrthonormalTangentPair_pcaBasisVec {ι : Type*} (s : Finset ι) (X : ι → Vec3) :
    IsOrthonormalTangentPair (pcaBasisVec s X 0) (pcaBasisVec s X 1) :=
  ⟨norm_pcaBasisVec s X 0, norm_pcaBasisVec s X 1, inner_pcaBasisVec_of_ne s X (by decide)⟩

/-! ### Local bond parametric coordinates and exact 2-plane recovery -/

/-- Local in-plane parametric coordinates
$\boldsymbol\xi_{\langle \mathrm{P}-\mathrm{Q} \rangle} =
((\mathbf{X}_{\mathrm{Q}} - \mathbf{X}_{\mathrm{P}}) \cdot \boldsymbol\psi_1,
 (\mathbf{X}_{\mathrm{Q}} - \mathbf{X}_{\mathrm{P}}) \cdot \boldsymbol\psi_2) \in \mathbb{R}^2$. -/
noncomputable def localParamCoord (xP xQ ψ₁ ψ₂ : Vec3) : Vec2 :=
  vec2Mk ⟪xQ - xP, ψ₁⟫_ℝ ⟪xQ - xP, ψ₂⟫_ℝ

theorem localParamCoord_def (xP xQ ψ₁ ψ₂ : Vec3) :
    localParamCoord xP xQ ψ₁ ψ₂ = vec2Mk ⟪xQ - xP, ψ₁⟫_ℝ ⟪xQ - xP, ψ₂⟫_ℝ := rfl
@[simp, grind =] theorem localParamCoord_apply_zero (xP xQ ψ₁ ψ₂ : Vec3) :
    localParamCoord xP xQ ψ₁ ψ₂ 0 = ⟪xQ - xP, ψ₁⟫_ℝ := rfl
@[simp, grind =] theorem localParamCoord_apply_one (xP xQ ψ₁ ψ₂ : Vec3) :
    localParamCoord xP xQ ψ₁ ψ₂ 1 = ⟪xQ - xP, ψ₂⟫_ℝ := rfl

/-- Orthogonal reconstruction $\xi_1 \boldsymbol\psi_1 + \xi_2 \boldsymbol\psi_2 \in \mathbb{R}^3$
of the relative bond vector `xQ - xP` in the local tangent plane spanned by `ψ₁, ψ₂`. -/
noncomputable def localTangentProj (xP xQ ψ₁ ψ₂ : Vec3) : Vec3 :=
  localParamCoord xP xQ ψ₁ ψ₂ 0 • ψ₁ + localParamCoord xP xQ ψ₁ ψ₂ 1 • ψ₂

theorem localTangentProj_def (xP xQ ψ₁ ψ₂ : Vec3) :
    localTangentProj xP xQ ψ₁ ψ₂ =
      localParamCoord xP xQ ψ₁ ψ₂ 0 • ψ₁ + localParamCoord xP xQ ψ₁ ψ₂ 1 • ψ₂ := rfl
@[simp, grind =] theorem localParamCoord_self (xP ψ₁ ψ₂ : Vec3) : localParamCoord xP xP ψ₁ ψ₂ = 0 :=
  by simp only [localParamCoord_def, sub_self, inner_zero_left, vec2Mk_zero]
@[simp, grind =] theorem localTangentProj_self (xP ψ₁ ψ₂ : Vec3) :
    localTangentProj xP xP ψ₁ ψ₂ = 0 := by
  simp only [localTangentProj_def, localParamCoord_self, PiLp.zero_apply, zero_smul, add_zero]

/-- Reversing bond endpoints negates `localParamCoord`. -/
theorem localParamCoord_swap (xP xQ ψ₁ ψ₂ : Vec3) :
    localParamCoord xQ xP ψ₁ ψ₂ = -localParamCoord xP xQ ψ₁ ψ₂ := by
  rw [localParamCoord_def, localParamCoord_def, ← neg_sub xQ xP, inner_neg_left, inner_neg_left,
    vec2Mk_neg]
theorem localTangentProj_swap (xP xQ ψ₁ ψ₂ : Vec3) :
    localTangentProj xQ xP ψ₁ ψ₂ = -localTangentProj xP xQ ψ₁ ψ₂ := by
  rw [localTangentProj_def, localTangentProj_def, localParamCoord_swap]
  simp only [PiLp.neg_apply, neg_smul]; abel
theorem localParamCoord_add_const (xP xQ c ψ₁ ψ₂ : Vec3) :
    localParamCoord (xP + c) (xQ + c) ψ₁ ψ₂ = localParamCoord xP xQ ψ₁ ψ₂ := by
  simp only [localParamCoord_def, add_sub_add_right_eq_sub]

/-- For an orthonormal tangent pair `(ψ₁, ψ₂)`, the projection residual is orthogonal to `ψ₁`. -/
theorem inner_sub_localTangentProj_left {ψ₁ ψ₂ : Vec3} (hψ : IsOrthonormalTangentPair ψ₁ ψ₂)
    (xP xQ : Vec3) : ⟪(xQ - xP) - localTangentProj xP xQ ψ₁ ψ₂, ψ₁⟫_ℝ = 0 := by
  rcases hψ with ⟨h1, _, h12⟩
  rw [localTangentProj_def, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, h1, real_inner_comm ψ₁ ψ₂, h12]
  simp only [localParamCoord_apply_zero, one_pow, mul_one, mul_zero, add_zero, sub_self]

/-- For an orthonormal tangent pair `(ψ₁, ψ₂)`, the projection residual is orthogonal to `ψ₂`. -/
theorem inner_sub_localTangentProj_right {ψ₁ ψ₂ : Vec3} (hψ : IsOrthonormalTangentPair ψ₁ ψ₂)
    (xP xQ : Vec3) : ⟪(xQ - xP) - localTangentProj xP xQ ψ₁ ψ₂, ψ₂⟫_ℝ = 0 := by
  rcases hψ with ⟨_, h2, h12⟩
  rw [localTangentProj_def, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, h2, h12]
  simp only [localParamCoord_apply_one, one_pow, mul_one, mul_zero, zero_add, sub_self]

theorem inner_localTangentProj_sub {ψ₁ ψ₂ : Vec3} (hψ : IsOrthonormalTangentPair ψ₁ ψ₂)
    (xP xQ : Vec3) :
    ⟪localTangentProj xP xQ ψ₁ ψ₂, (xQ - xP) - localTangentProj xP xQ ψ₁ ψ₂⟫_ℝ = 0 := by
  have h1 := inner_sub_localTangentProj_left hψ xP xQ
  have h2 := inner_sub_localTangentProj_right hψ xP xQ
  rw [real_inner_comm] at h1 h2; nth_rw 1 [localTangentProj_def]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2, mul_zero, mul_zero,
    add_zero]

theorem norm_sq_localTangentProj {ψ₁ ψ₂ : Vec3} (hψ : IsOrthonormalTangentPair ψ₁ ψ₂)
    (xP xQ : Vec3) : ‖localTangentProj xP xQ ψ₁ ψ₂‖ ^ 2 = ‖localParamCoord xP xQ ψ₁ ψ₂‖ ^ 2 := by
  rw [localTangentProj_def, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hψ.2.2,
    norm_smul, norm_smul, hψ.1, hψ.2.1, localParamCoord_def, norm_sq_vec2Mk, vec2Mk_apply_zero,
    vec2Mk_apply_one]
  simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]

/-- Pythagorean decomposition of the squared bond length into tangential parametric length squared
plus normal residual norm squared. -/
theorem norm_sq_sub_eq_norm_sq_localParamCoord_add_residual {ψ₁ ψ₂ : Vec3}
    (hψ : IsOrthonormalTangentPair ψ₁ ψ₂) (xP xQ : Vec3) :
    ‖xQ - xP‖ ^ 2 = ‖localParamCoord xP xQ ψ₁ ψ₂‖ ^ 2 +
      ‖(xQ - xP) - localTangentProj xP xQ ψ₁ ψ₂‖ ^ 2 := by
  have hsplit : xQ - xP = localTangentProj xP xQ ψ₁ ψ₂ +
      ((xQ - xP) - localTangentProj xP xQ ψ₁ ψ₂) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, inner_localTangentProj_sub hψ, mul_zero, add_zero,
    norm_sq_localTangentProj hψ]

/-- Bessel inequality $\|\boldsymbol\xi_{\langle \mathrm{P}-\mathrm{Q} \rangle}\|^2 \le
\|\mathbf{X}_{\mathrm{Q}} - \mathbf{X}_{\mathrm{P}}\|^2$ for any orthonormal tangent pair. -/
theorem norm_sq_localParamCoord_le {ψ₁ ψ₂ : Vec3} (hψ : IsOrthonormalTangentPair ψ₁ ψ₂)
    (xP xQ : Vec3) : ‖localParamCoord xP xQ ψ₁ ψ₂‖ ^ 2 ≤ ‖xQ - xP‖ ^ 2 := by
  rw [norm_sq_sub_eq_norm_sq_localParamCoord_add_residual hψ xP xQ]
  linarith [sq_nonneg ‖(xQ - xP) - localTangentProj xP xQ ψ₁ ψ₂‖]

/-- Exact isometric preservation $\|\boldsymbol\xi_{\langle \mathrm{P}-\mathrm{Q} \rangle}\|^2 =
\|\mathbf{X}_{\mathrm{Q}} - \mathbf{X}_{\mathrm{P}}\|^2$ holds iff the bond vector lies in
$\mathrm{span}_{\mathbb{R}}\{\boldsymbol\psi_1, \boldsymbol\psi_2\}$. -/
theorem norm_sq_localParamCoord_eq_iff_mem_span {ψ₁ ψ₂ : Vec3}
    (hψ : IsOrthonormalTangentPair ψ₁ ψ₂) (xP xQ : Vec3) :
    ‖localParamCoord xP xQ ψ₁ ψ₂‖ ^ 2 = ‖xQ - xP‖ ^ 2 ↔
      xQ - xP ∈ Submodule.span ℝ {ψ₁, ψ₂} := by
  rw [norm_sq_sub_eq_norm_sq_localParamCoord_add_residual hψ xP xQ]
  constructor
  · intro heq
    have hres_sq : ‖(xQ - xP) - localTangentProj xP xQ ψ₁ ψ₂‖ ^ 2 = 0 := by linarith
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hres_sq)), localTangentProj_def]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert ψ₁ {ψ₂})))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem ψ₁ (Set.mem_singleton ψ₂))))
  · intro hmem
    rcases Submodule.mem_span_pair.mp hmem with ⟨a, b, hab⟩
    have ha : localParamCoord xP xQ ψ₁ ψ₂ 0 = a := by
      rcases hψ with ⟨h1, _, h12⟩
      rw [localParamCoord_apply_zero, ← hab, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, h1, real_inner_comm ψ₁ ψ₂, h12]; ring
    have hb : localParamCoord xP xQ ψ₁ ψ₂ 1 = b := by
      rcases hψ with ⟨_, h2, h12⟩
      rw [localParamCoord_apply_one, ← hab, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, h2, h12]; ring
    have hproj : localTangentProj xP xQ ψ₁ ψ₂ = xQ - xP := by rw [localTangentProj_def, ha, hb, hab]
    rw [hproj, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]

/-- Centered displacements of a nonempty point cloud in an affine plane orthogonal to `ν` are
orthogonal to `ν`. -/
theorem inner_sub_neighborhoodCenter_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Vec3} {x₀ ν : Vec3} (horth : ∀ q ∈ s, ⟪X q - x₀, ν⟫_ℝ = 0) {q : ι} (hq : q ∈ s) :
    ⟪X q - neighborhoodCenter s X, ν⟫_ℝ = 0 := by
  have hcenter : ⟪neighborhoodCenter s X - x₀, ν⟫_ℝ = 0 := by
    rw [← neighborhoodCenter_const hs x₀, neighborhoodCenter_def, neighborhoodCenter_def,
      ← smul_sub, ← Finset.sum_sub_distrib, real_inner_smul_left, sum_inner]
    simp only [Finset.sum_eq_zero horth, mul_zero]
  have hsplit : X q - neighborhoodCenter s X = (X q - x₀) - (neighborhoodCenter s X - x₀) := by abel
  rw [hsplit, inner_sub_left, horth q hq, hcenter, sub_self]

/-- **Exact PCA tangent-plane recovery**: if all centered displacements of a point cloud are
orthogonal to a unit normal `ν : Vec3` and `0 < pcaEigenvalue s X 1`, then
`pcaEigenvalue s X 2 = 0`, both PCA tangent vectors are orthogonal to `ν`, and their span equals
`(ℝ ∙ ν)ᗮ`. -/
theorem pca_plane_recovery {ι : Type*} {s : Finset ι} {X : ι → Vec3} {ν : Vec3}
    (hν : ‖ν‖ = 1) (horth : ∀ q ∈ s, ⟪X q - neighborhoodCenter s X, ν⟫_ℝ = 0)
    (hlam1 : 0 < pcaEigenvalue s X 1) :
    pcaEigenvalue s X 2 = 0 ∧ ⟪pcaBasisVec s X 0, ν⟫_ℝ = 0 ∧ ⟪pcaBasisVec s X 1, ν⟫_ℝ = 0 ∧
      Submodule.span ℝ {pcaBasisVec s X 0, pcaBasisVec s X 1} = (ℝ ∙ ν)ᗮ := by
  have hlam0 : 0 < pcaEigenvalue s X 0 := lt_of_lt_of_le hlam1 (pcaEigenvalue_one_le_zero s X)
  have hlam2_nn : 0 ≤ pcaEigenvalue s X 2 := pcaEigenvalue_nonneg s X 2
  have hqν : ⟪ν, matMulVec3 (neighborhoodCov s X) ν⟫_ℝ = 0 := by
    rw [quadForm_neighborhoodCov, Finset.sum_eq_zero fun q hq ↦ by
      rw [horth q hq, zero_pow two_ne_zero], mul_zero]
  have hspec : pcaEigenvalue s X 0 * ⟪ν, pcaBasisVec s X 0⟫_ℝ ^ 2 +
      pcaEigenvalue s X 1 * ⟪ν, pcaBasisVec s X 1⟫_ℝ ^ 2 +
      pcaEigenvalue s X 2 * ⟪ν, pcaBasisVec s X 2⟫_ℝ ^ 2 = 0 := by
    have h := quadForm_neighborhoodCov_eq_sum_pcaEigenvalue s X ν
    rw [hqν, Fin.sum_univ_three] at h; exact h.symm
  have ht0_nn := mul_nonneg hlam0.le (sq_nonneg ⟪ν, pcaBasisVec s X 0⟫_ℝ)
  have ht1_nn := mul_nonneg hlam1.le (sq_nonneg ⟪ν, pcaBasisVec s X 1⟫_ℝ)
  have ht2_nn := mul_nonneg hlam2_nn (sq_nonneg ⟪ν, pcaBasisVec s X 2⟫_ℝ)
  have hsq0 : ⟪ν, pcaBasisVec s X 0⟫_ℝ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : pcaEigenvalue s X 0 * _ = 0)).resolve_left hlam0.ne'
  have hsq1 : ⟪ν, pcaBasisVec s X 1⟫_ℝ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : pcaEigenvalue s X 1 * _ = 0)).resolve_left hlam1.ne'
  have he0 : ⟪pcaBasisVec s X 0, ν⟫_ℝ = 0 := by rw [real_inner_comm]; exact sq_eq_zero_iff.mp hsq0
  have he1 : ⟪pcaBasisVec s X 1, ν⟫_ℝ = 0 := by rw [real_inner_comm]; exact sq_eq_zero_iff.mp hsq1
  have hparseval := sum_sq_inner_pcaBasisVec s X ν
  rw [Fin.sum_univ_three, hsq0, hsq1, hν, one_pow, zero_add, zero_add] at hparseval
  have ht2_zero : pcaEigenvalue s X 2 * ⟪ν, pcaBasisVec s X 2⟫_ℝ ^ 2 = 0 := by linarith
  have hlam2 : pcaEigenvalue s X 2 = 0 := by rw [hparseval, mul_one] at ht2_zero; exact ht2_zero
  refine ⟨hlam2, he0, he1, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; intro v hv
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact he0
    · rw [Set.mem_singleton_iff.mp hv']; exact he1
  · intro w hw
    have hwν : ⟪ν, w⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    have hν_exp := sum_inner_smul_pcaBasisVec s X ν
    rw [Fin.sum_univ_three, he0, he1, zero_smul, zero_smul, zero_add, zero_add] at hν_exp
    have he2_ne : ⟪pcaBasisVec s X 2, ν⟫_ℝ ≠ 0 := by
      rw [real_inner_comm]; intro h0
      rw [h0, zero_pow two_ne_zero] at hparseval; norm_num at hparseval
    have hw2 : ⟪pcaBasisVec s X 2, w⟫_ℝ = 0 := by
      rw [← hν_exp, real_inner_smul_left] at hwν
      exact (mul_eq_zero.mp hwν).resolve_left he2_ne
    have hw_exp := (sum_inner_smul_pcaBasisVec s X w).symm
    rw [Fin.sum_univ_three, hw2, zero_smul, add_zero] at hw_exp; rw [hw_exp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-! ### Concrete 4-point non-collinear stencil witness in $\mathbb{R}^3$ -/

/-- Non-collinear 4-point planar stencil $\{(2,0,0), (-2,0,0), (0,1,0), (0,-1,0)\}$ in the
horizontal plane of $\mathbb{R}^3$. -/
noncomputable def planarStencil : Fin 4 → Vec3
  | 0 => vec3Mk 2 0 0
  | 1 => vec3Mk (-2) 0 0
  | 2 => vec3Mk 0 1 0
  | 3 => vec3Mk 0 (-1) 0

@[simp, grind =] theorem neighborhoodCenter_planarStencil :
    neighborhoodCenter Finset.univ planarStencil = 0 := by
  refine ext_vec3 ?_ ?_ ?_ <;>
    · rw [neighborhoodCenter_apply, Fin.sum_univ_four]
      simp only [Fin.isValue, planarStencil, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
        PiLp.zero_apply]
      norm_num

/-- Explicit diagonal covariance matrix $\mathrm{diag}(2, 1/2, 0)$ of `planarStencil`. -/
theorem neighborhoodCov_planarStencil :
    neighborhoodCov Finset.univ planarStencil = Matrix.diagonal ![2, 1 / 2, 0] := by
  ext i j; rw [neighborhoodCov_apply, neighborhoodCenter_planarStencil, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, planarStencil,
        PiLp.zero_apply, sub_zero, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
        Matrix.diagonal_apply, cons_val_zero, cons_val_one, cons_val]
      norm_num

/-- On `planarStencil`, the sorted PCA eigenvalues are $\lambda_0 = 2$, $\lambda_1 = 1/2 > 0$,
and $\lambda_2 = 0$, and the first two PCA eigenvectors span
$(\mathbb{R} \cdot \mathbf{e}_3)^{\perp}$. -/
theorem pcaEigenvalue_planarStencil :
    pcaEigenvalue Finset.univ planarStencil 0 = 2 ∧
      pcaEigenvalue Finset.univ planarStencil 1 = 1 / 2 ∧
      0 < pcaEigenvalue Finset.univ planarStencil 1 ∧
      pcaEigenvalue Finset.univ planarStencil 2 = 0 ∧
      Submodule.span ℝ
        {pcaBasisVec Finset.univ planarStencil 0, pcaBasisVec Finset.univ planarStencil 1} =
          (ℝ ∙ vec3Mk 0 0 1)ᗮ := by
  have hcov_vec : ∀ v : Vec3, matMulVec3 (neighborhoodCov Finset.univ planarStencil) v =
      vec3Mk (2 * v 0) (1 / 2 * v 1) 0 := by
    intro v; rw [neighborhoodCov_planarStencil]
    refine ext_vec3 ?_ ?_ ?_ <;>
      · simp only [matMulVec3_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue,
          cons_val_zero, cons_val_one, cons_val, vec3Mk_apply_zero, vec3Mk_apply_one,
          vec3Mk_apply_two]
        norm_num
  have hlam0_le : pcaEigenvalue Finset.univ planarStencil 0 ≤ 2 := by
    let e0 := pcaBasisVec Finset.univ planarStencil 0
    have heig := matMulVec3_neighborhoodCov_pcaBasisVec Finset.univ planarStencil 0
    have hnorm : e0 0 ^ 2 + e0 1 ^ 2 + e0 2 ^ 2 = 1 := by
      rw [← norm_sq_vec3_eq_coord, norm_pcaBasisVec, one_pow]
    have hq1 : ⟪e0, matMulVec3 (neighborhoodCov Finset.univ planarStencil) e0⟫_ℝ =
        pcaEigenvalue Finset.univ planarStencil 0 := by
      rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_pcaBasisVec Finset.univ planarStencil 0, one_pow, mul_one]
    have hq2 : ⟪e0, matMulVec3 (neighborhoodCov Finset.univ planarStencil) e0⟫_ℝ =
        2 * e0 0 ^ 2 + 1 / 2 * e0 1 ^ 2 := by
      rw [hcov_vec e0, inner_vec3_eq_coord, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
      ring
    linarith [sq_nonneg (e0 1), sq_nonneg (e0 2)]
  have hu0_norm : ‖vec3Mk 1 0 0‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_vec3Mk]; norm_num)
  have hlam0_ge : 2 ≤ pcaEigenvalue Finset.univ planarStencil 0 := by
    have hr := (rayleigh_bounds_neighborhoodCov Finset.univ planarStencil hu0_norm).2
    rw [hcov_vec] at hr
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, inner_vec3Mk] at hr; linarith
  have hlam0 : pcaEigenvalue Finset.univ planarStencil 0 = 2 := le_antisymm hlam0_le hlam0_ge
  let ν : Vec3 := vec3Mk 0 0 1
  have hν_norm : ‖ν‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_vec3Mk]; norm_num)
  have hν_orth : ∀ q ∈ (Finset.univ : Finset (Fin 4)),
      ⟪planarStencil q - neighborhoodCenter Finset.univ planarStencil, ν⟫_ℝ = 0 := by
    intro q _; rw [neighborhoodCenter_planarStencil, sub_zero]
    fin_cases q <;> · simp only [planarStencil, ν, inner_vec3Mk]; norm_num
  have hlam2 : pcaEigenvalue Finset.univ planarStencil 2 = 0 := by
    have hr := (rayleigh_bounds_neighborhoodCov Finset.univ planarStencil hν_norm).1
    rw [hcov_vec] at hr
    simp only [ν, vec3Mk_apply_zero, vec3Mk_apply_one, inner_vec3Mk] at hr
    linarith [pcaEigenvalue_nonneg Finset.univ planarStencil 2]
  have htr : ∑ k : Fin 3, pcaEigenvalue Finset.univ planarStencil k = 5 / 2 := by
    rw [sum_pcaEigenvalue_eq_trace, neighborhoodCov_planarStencil, trace_diagonal,
      Fin.sum_univ_three]; norm_num
  rw [Fin.sum_univ_three, hlam0, hlam2] at htr
  have hlam1 : pcaEigenvalue Finset.univ planarStencil 1 = 1 / 2 := by linarith
  have hlam1_pos : 0 < pcaEigenvalue Finset.univ planarStencil 1 := by linarith
  exact ⟨hlam0, hlam1, hlam1_pos, hlam2, (pca_plane_recovery hν_norm hν_orth hlam1_pos).2.2.2⟩

end Papers.arxiv_2107_13062
