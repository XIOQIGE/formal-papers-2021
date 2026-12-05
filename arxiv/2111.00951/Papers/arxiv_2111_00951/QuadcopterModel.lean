module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# 9D Quadcopter Dynamics and Differential Flatness

This module formalizes Section II.A of Freire and Xu (`arXiv:2111.00951v1`):

1. **World and body coordinate frames**: standard world unit vectors `xW`, `yW`, `zW`, 3D cross
   product `cross3` on `EuclideanSpace ℝ (Fin 3)`, Z-Y-X Euler rotation matrix `rotMatrix` in
   `Matrix.specialOrthogonalGroup (Fin 3) ℝ` via `rotZ * rotY * rotX`, angular-rate map
   `angVelMap` (`N(ξ)`), and frame-derivative identity `hasDerivAt_bodyZ`.
2. **State/input vectors and differential flatness map `Φ`**: canonical `Fin 9 → ℝ` states
   `(x, y, z, φ, θ, ψ, ẋ, ẏ, ż)` and `Fin 4 → ℝ` inputs `(T, p, q, r)`, the paper's flatness
   map `flatMap` (`\eqref{flat_map}`), frame reconstruction theorem (`rotMatrix` agrees with
   `(x_B, y_B, z_B)` on `0 < r'' 2 + g`), dynamical consistency with Newton-Euler acceleration
   `\eqref{dyn_model_acc}` and `(p, q)` angular-rate kinematics, and the exact yaw-rate
   `flatRRepaired` (accounting for the `-θ̇ sin φ` term omitted from `\eqref{flat_map}`).
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_00951

/-! ### 1. 3D Euclidean Vectors, Cross Product, and Z-Y-X Euler Rotations -/

/-- Canonical Euclidean 3-vector carrier `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a `Vec3` from coordinates `(x, y, z)`. -/
def vec3 (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl
@[simp] theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

/-- World-frame x-axis `x_W = (1, 0, 0)`. -/
def xW : Vec3 := vec3 1 0 0

/-- World-frame y-axis `y_W = (0, 1, 0)`. -/
def yW : Vec3 := vec3 0 1 0

/-- World-frame z-axis `z_W = (0, 0, 1)`. -/
def zW : Vec3 := vec3 0 0 1

theorem xW_def : xW = vec3 1 0 0 := rfl
theorem yW_def : yW = vec3 0 1 0 := rfl
theorem zW_def : zW = vec3 0 0 1 := rfl
@[simp] theorem xW_zero : xW 0 = 1 := rfl
@[simp] theorem xW_one : xW 1 = 0 := rfl
@[simp] theorem xW_two : xW 2 = 0 := rfl
@[simp] theorem yW_zero : yW 0 = 0 := rfl
@[simp] theorem yW_one : yW 1 = 1 := rfl
@[simp] theorem yW_two : yW 2 = 0 := rfl
@[simp] theorem zW_zero : zW 0 = 0 := rfl
@[simp] theorem zW_one : zW 1 = 0 := rfl
@[simp] theorem zW_two : zW 2 = 1 := rfl

@[simp] theorem norm_zW : ‖zW‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_three]

/-- Cross product on `Vec3` lifted from `Mathlib`'s `crossProduct`. -/
def cross3 (u v : Vec3) : Vec3 := WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

theorem cross3_def (u v : Vec3) :
    cross3 u v = WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) := rfl

@[simp] theorem cross3_apply_zero (u v : Vec3) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3, cross_apply]

@[simp] theorem cross3_apply_one (u v : Vec3) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3, cross_apply]

@[simp] theorem cross3_apply_two (u v : Vec3) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3, cross_apply]

theorem inner_vec3 (u v : Vec3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

theorem norm_sq_vec3 (u : Vec3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]
  ring

theorem inner_self_cross3 (u v : Vec3) : inner ℝ u (cross3 u v) = 0 := by
  rw [inner_vec3, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

theorem inner_cross3_self (u v : Vec3) : inner ℝ v (cross3 u v) = 0 := by
  rw [inner_vec3, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

theorem norm_sq_cross3 (u v : Vec3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [norm_sq_vec3, norm_sq_vec3, norm_sq_vec3, inner_vec3,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  ring

/-- Elementary rotation matrix around the x-axis by roll angle `φ`. -/
noncomputable def rotX (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, cos φ, -sin φ; 0, sin φ, cos φ]

/-- Elementary rotation matrix around the y-axis by pitch angle `θ`. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos θ, 0, sin θ; 0, 1, 0; -sin θ, 0, cos θ]

/-- Elementary rotation matrix around the z-axis by yaw angle `ψ`. -/
noncomputable def rotZ (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos ψ, -sin ψ, 0; sin ψ, cos ψ, 0; 0, 0, 1]

/-- Z-Y-X Euler rotation matrix `R_B^W(φ, θ, ψ)` matching Eq. `(1d)` of `arXiv:2111.00951v1`. -/
noncomputable def rotMatrix (ξ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let φ := ξ 0
  let θ := ξ 1
  let ψ := ξ 2
  !![cos θ * cos ψ, sin φ * sin θ * cos ψ - cos φ * sin ψ, sin φ * sin ψ + cos φ * sin θ * cos ψ;
     cos θ * sin ψ, sin φ * sin θ * sin ψ + cos φ * cos ψ, cos φ * sin θ * sin ψ - sin φ * cos ψ;
     -sin θ,        sin φ * cos θ,                         cos φ * cos θ]

theorem rotMatrix_eq_mul (ξ : Fin 3 → ℝ) :
    rotMatrix ξ = rotZ (ξ 2) * rotY (ξ 1) * rotX (ξ 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrix, rotZ, rotY, rotX, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem rotX_mem_SO3 (φ : ℝ) : rotX φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, Matrix.mul_apply, Fin.sum_univ_three, mul_comm (sin φ) (cos φ), ← pow_two]
  · simp [rotX, Matrix.det_fin_three]
    linear_combination cos_sq_add_sin_sq φ

private theorem rotY_mem_SO3 (θ : ℝ) : rotY θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotY, Matrix.mul_apply, Fin.sum_univ_three, mul_comm (sin θ) (cos θ), ← pow_two]
  · simp [rotY, Matrix.det_fin_three]
    linear_combination cos_sq_add_sin_sq θ

private theorem rotZ_mem_SO3 (ψ : ℝ) : rotZ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, mul_comm (sin ψ) (cos ψ), ← pow_two]
  · simp [rotZ, Matrix.det_fin_three]
    linear_combination cos_sq_add_sin_sq ψ

/-- For every Euler vector `ξ`, `rotMatrix ξ ∈ SO(3)`. -/
theorem rotMatrix_mem_SO3 (ξ : Fin 3 → ℝ) :
    rotMatrix ξ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rotMatrix_eq_mul]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (rotZ_mem_SO3 _) (rotY_mem_SO3 _))
    (rotX_mem_SO3 _)

/-- First column `x_B` of `R_B^W(ξ)`. -/
noncomputable def bodyX (ξ : Fin 3 → ℝ) : Vec3 := WithLp.toLp 2 (fun i ↦ rotMatrix ξ i 0)

/-- Second column `y_B` of `R_B^W(ξ)`. -/
noncomputable def bodyY (ξ : Fin 3 → ℝ) : Vec3 := WithLp.toLp 2 (fun i ↦ rotMatrix ξ i 1)

/-- Third column `z_B` of `R_B^W(ξ)`. -/
noncomputable def bodyZ (ξ : Fin 3 → ℝ) : Vec3 := WithLp.toLp 2 (fun i ↦ rotMatrix ξ i 2)

@[simp] theorem bodyX_apply (ξ : Fin 3 → ℝ) :
    bodyX ξ = vec3 (cos (ξ 1) * cos (ξ 2)) (cos (ξ 1) * sin (ξ 2)) (-sin (ξ 1)) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem bodyY_apply (ξ : Fin 3 → ℝ) :
    bodyY ξ = vec3 (sin (ξ 0) * sin (ξ 1) * cos (ξ 2) - cos (ξ 0) * sin (ξ 2))
      (sin (ξ 0) * sin (ξ 1) * sin (ξ 2) + cos (ξ 0) * cos (ξ 2))
      (sin (ξ 0) * cos (ξ 1)) := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem bodyZ_apply (ξ : Fin 3 → ℝ) :
    bodyZ ξ = vec3 (sin (ξ 0) * sin (ξ 2) + cos (ξ 0) * sin (ξ 1) * cos (ξ 2))
      (cos (ξ 0) * sin (ξ 1) * sin (ξ 2) - sin (ξ 0) * cos (ξ 2))
      (cos (ξ 0) * cos (ξ 1)) := by
  ext i
  fin_cases i <;> rfl

/-- Angular-rate conversion matrix `N(ξ)` relating `ξ̇` and body angular velocity `ω = N(ξ) ξ̇`
(Eq. `(1c)`). -/
noncomputable def angVelMap (ξ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, -sin (ξ 1);
     0, cos (ξ 0), sin (ξ 0) * cos (ξ 1);
     0, -sin (ξ 0), cos (ξ 0) * cos (ξ 1)]

theorem angVelMap_def (ξ : Fin 3 → ℝ) :
    angVelMap ξ =
      !![1, 0, -sin (ξ 1);
         0, cos (ξ 0), sin (ξ 0) * cos (ξ 1);
         0, -sin (ξ 0), cos (ξ 0) * cos (ξ 1)] := rfl

theorem det_angVelMap (ξ : Fin 3 → ℝ) : (angVelMap ξ).det = cos (ξ 1) := by
  simp [angVelMap, Matrix.det_fin_three]
  linear_combination cos (ξ 1) * cos_sq_add_sin_sq (ξ 0)

/-- Time-derivative of `bodyZ (ξ t)` along a differentiable Euler trajectory `ξ` equals
`(N(ξ t) ξ'(t))₁ x_B(t) - (N(ξ t) ξ'(t))₀ y_B(t)`. -/
theorem hasDerivAt_bodyZ {ξ ξ' : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hφ : HasDerivAt (fun s ↦ ξ s 0) (ξ' t 0) t)
    (hθ : HasDerivAt (fun s ↦ ξ s 1) (ξ' t 1) t)
    (hψ : HasDerivAt (fun s ↦ ξ s 2) (ξ' t 2) t) :
    let ω := Matrix.mulVec (angVelMap (ξ t)) (ξ' t)
    HasDerivAt (fun s ↦ bodyZ (ξ s)) (ω 1 • bodyX (ξ t) - ω 0 • bodyY (ξ t)) t := by
  intro ω
  have hω0 : ω 0 = ξ' t 0 - ξ' t 2 * sin (ξ t 1) := by
    simp [ω, angVelMap, dotProduct, Fin.sum_univ_three]; ring
  have hω1 : ω 1 = ξ' t 1 * cos (ξ t 0) + ξ' t 2 * sin (ξ t 0) * cos (ξ t 1) := by
    simp [ω, angVelMap, dotProduct, Fin.sum_univ_three]; ring
  have h0 : HasDerivAt (fun s ↦ bodyZ (ξ s) 0)
      ((ω 1 • bodyX (ξ t) - ω 0 • bodyY (ξ t)) 0) t := by
    have h0' := (hφ.sin.mul hψ.sin).add ((hφ.cos.mul hθ.sin).mul hψ.cos)
    have heq : (fun s ↦ bodyZ (ξ s) 0) =
        ((fun x ↦ sin (ξ x 0)) * fun x ↦ sin (ξ x 2)) +
          (((fun x ↦ cos (ξ x 0)) * fun x ↦ sin (ξ x 1)) * fun x ↦ cos (ξ x 2)) := rfl
    rw [heq]
    refine h0'.congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.add_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, bodyX_apply, bodyY_apply,
      vec3_apply_zero, hω0, hω1]
    linear_combination (-sin (ξ t 0) * cos (ξ t 2) * ξ' t 2) * cos_sq_add_sin_sq (ξ t 1)
  have h1 : HasDerivAt (fun s ↦ bodyZ (ξ s) 1)
      ((ω 1 • bodyX (ξ t) - ω 0 • bodyY (ξ t)) 1) t := by
    have h1' := ((hφ.cos.mul hθ.sin).mul hψ.sin).sub (hφ.sin.mul hψ.cos)
    have heq : (fun s ↦ bodyZ (ξ s) 1) =
        (((fun x ↦ cos (ξ x 0)) * fun x ↦ sin (ξ x 1)) * fun x ↦ sin (ξ x 2)) -
          ((fun x ↦ sin (ξ x 0)) * fun x ↦ cos (ξ x 2)) := rfl
    rw [heq]
    refine h1'.congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, bodyX_apply, bodyY_apply,
      vec3_apply_one, hω0, hω1]
    linear_combination (-sin (ξ t 0) * sin (ξ t 2) * ξ' t 2) * cos_sq_add_sin_sq (ξ t 1)
  have h2 : HasDerivAt (fun s ↦ bodyZ (ξ s) 2)
      ((ω 1 • bodyX (ξ t) - ω 0 • bodyY (ξ t)) 2) t := by
    have h2' := hφ.cos.mul hθ.cos
    have heq : (fun s ↦ bodyZ (ξ s) 2) =
        (fun x ↦ cos (ξ x 0)) * fun x ↦ cos (ξ x 1) := rfl
    rw [heq]
    refine h2'.congr_deriv ?_
    dsimp only [Pi.mul_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, bodyX_apply, bodyY_apply,
      vec3_apply_two, hω0, hω1]
    ring
  have hpi : HasDerivAt (fun s ↦ (bodyZ (ξ s)).ofLp)
      (ω 1 • bodyX (ξ t) - ω 0 • bodyY (ξ t)).ofLp t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

/-! ### 2. Quadcopter 9D State, 4D Input, and Differential Flatness Map `Φ` -/

/-- Pack `(r, ξ, v)` into the 9D state vector `x = (x, y, z, φ, θ, ψ, ẋ, ẏ, ż) ∈ ℝ⁹`
(Eq. `(2a)`). -/
def mkQuadState (r : Vec3) (ξ : Fin 3 → ℝ) (v : Vec3) : Fin 9 → ℝ :=
  ![r 0, r 1, r 2, ξ 0, ξ 1, ξ 2, v 0, v 1, v 2]

/-- Extract position `r ∈ ℝ³` from 9D state `x`. -/
def statePos (x : Fin 9 → ℝ) : Vec3 := vec3 (x 0) (x 1) (x 2)

/-- Extract Z-Y-X Euler angles `ξ = (φ, θ, ψ)` from 9D state `x`. -/
def stateEuler (x : Fin 9 → ℝ) : Fin 3 → ℝ := ![x 3, x 4, x 5]

/-- Extract linear velocity `v = ṙ ∈ ℝ³` from 9D state `x`. -/
def stateVel (x : Fin 9 → ℝ) : Vec3 := vec3 (x 6) (x 7) (x 8)

@[simp] theorem statePos_mkQuadState (r : Vec3) (ξ : Fin 3 → ℝ) (v : Vec3) :
    statePos (mkQuadState r ξ v) = r := by
  ext i; fin_cases i <;> rfl

@[simp] theorem stateEuler_mkQuadState (r : Vec3) (ξ : Fin 3 → ℝ) (v : Vec3) :
    stateEuler (mkQuadState r ξ v) = ξ := by
  ext i; fin_cases i <;> rfl

@[simp] theorem stateVel_mkQuadState (r : Vec3) (ξ : Fin 3 → ℝ) (v : Vec3) :
    stateVel (mkQuadState r ξ v) = v := by
  ext i; fin_cases i <;> rfl

/-- Pack `(T, p, q, r)` into the 4D input vector `u = (T, p, q, r) ∈ ℝ⁴` (Eq. `(2b)`). -/
def mkQuadInput (T p q r : ℝ) : Fin 4 → ℝ := ![T, p, q, r]

@[simp] theorem mkQuadInput_zero (T p q r : ℝ) : mkQuadInput T p q r 0 = T := rfl
@[simp] theorem mkQuadInput_one (T p q r : ℝ) : mkQuadInput T p q r 1 = p := rfl
@[simp] theorem mkQuadInput_two (T p q r : ℝ) : mkQuadInput T p q r 2 = q := rfl
@[simp] theorem mkQuadInput_three (T p q r : ℝ) : mkQuadInput T p q r 3 = r := rfl

/-- Intermediate thrust vector `T_vec = r̈ + g z_W` in Eq. `(3)`. -/
def flatThrustVec (g : ℝ) (accel : Vec3) : Vec3 := accel + g • zW

theorem flatThrustVec_def (g : ℝ) (accel : Vec3) :
    flatThrustVec g accel = accel + g • zW := rfl

@[simp] theorem flatThrustVec_zero (g : ℝ) (accel : Vec3) :
    flatThrustVec g accel 0 = accel 0 := by simp [flatThrustVec]
@[simp] theorem flatThrustVec_one (g : ℝ) (accel : Vec3) :
    flatThrustVec g accel 1 = accel 1 := by simp [flatThrustVec]
@[simp] theorem flatThrustVec_two (g : ℝ) (accel : Vec3) :
    flatThrustVec g accel 2 = accel 2 + g := by simp [flatThrustVec]

/-- Intermediate horizontal vector `y_C = (-sin ψ, cos ψ, 0)` in Eq. `(3)`. -/
noncomputable def flatYC (ψ : ℝ) : Vec3 := vec3 (-sin ψ) (cos ψ) 0

/-- Intermediate horizontal vector `x_C = (cos ψ, sin ψ, 0)` (see Figure 1). -/
noncomputable def flatXC (ψ : ℝ) : Vec3 := vec3 (cos ψ) (sin ψ) 0

theorem flatYC_def (ψ : ℝ) : flatYC ψ = vec3 (-sin ψ) (cos ψ) 0 := rfl
theorem flatXC_def (ψ : ℝ) : flatXC ψ = vec3 (cos ψ) (sin ψ) 0 := rfl
@[simp] theorem flatYC_zero (ψ : ℝ) : flatYC ψ 0 = -sin ψ := rfl
@[simp] theorem flatYC_one (ψ : ℝ) : flatYC ψ 1 = cos ψ := rfl
@[simp] theorem flatYC_two (ψ : ℝ) : flatYC ψ 2 = 0 := rfl
@[simp] theorem flatXC_zero (ψ : ℝ) : flatXC ψ 0 = cos ψ := rfl
@[simp] theorem flatXC_one (ψ : ℝ) : flatXC ψ 1 = sin ψ := rfl
@[simp] theorem flatXC_two (ψ : ℝ) : flatXC ψ 2 = 0 := rfl

/-- Flatness-recovered thrust magnitude `T = ‖r̈ + g z_W‖₂` (Eq. `(4c)`, `\eqref{flat_T_map}`). -/
noncomputable def flatThrust (g : ℝ) (accel : Vec3) : ℝ := ‖flatThrustVec g accel‖

theorem flatThrust_apply (g : ℝ) (accel : Vec3) :
    flatThrust g accel = ‖flatThrustVec g accel‖ := rfl

/-- Flatness-recovered body z-axis `z_B = T_vec / ‖T_vec‖₂`. -/
noncomputable def flatBodyZ (g : ℝ) (accel : Vec3) : Vec3 :=
  (flatThrust g accel)⁻¹ • flatThrustVec g accel

theorem flatBodyZ_def (g : ℝ) (accel : Vec3) :
    flatBodyZ g accel = (flatThrust g accel)⁻¹ • flatThrustVec g accel := rfl

/-- Flatness-recovered body x-axis `x_B = (y_C × z_B) / ‖y_C × z_B‖₂`. -/
noncomputable def flatBodyX (g : ℝ) (accel : Vec3) (ψ : ℝ) : Vec3 :=
  ‖cross3 (flatYC ψ) (flatBodyZ g accel)‖⁻¹ • cross3 (flatYC ψ) (flatBodyZ g accel)

theorem flatBodyX_def (g : ℝ) (accel : Vec3) (ψ : ℝ) :
    flatBodyX g accel ψ =
      ‖cross3 (flatYC ψ) (flatBodyZ g accel)‖⁻¹ • cross3 (flatYC ψ) (flatBodyZ g accel) := rfl

/-- Flatness-recovered body y-axis `y_B = z_B × x_B`. -/
noncomputable def flatBodyY (g : ℝ) (accel : Vec3) (ψ : ℝ) : Vec3 :=
  cross3 (flatBodyZ g accel) (flatBodyX g accel ψ)

theorem flatBodyY_def (g : ℝ) (accel : Vec3) (ψ : ℝ) :
    flatBodyY g accel ψ = cross3 (flatBodyZ g accel) (flatBodyX g accel ψ) := rfl

/-- Flatness-recovered pitch angle `θ = -arcsin(z_W · x_B)` (Eq. `(4b)`). -/
noncomputable def flatTheta (g : ℝ) (accel : Vec3) (ψ : ℝ) : ℝ :=
  -arcsin (inner ℝ zW (flatBodyX g accel ψ))

theorem flatTheta_def (g : ℝ) (accel : Vec3) (ψ : ℝ) :
    flatTheta g accel ψ = -arcsin (inner ℝ zW (flatBodyX g accel ψ)) := rfl

/-- Flatness-recovered roll angle `φ = arcsin((z_W · y_B) / cos(arcsin(z_W · x_B)))`
(Eq. `(4a)`). -/
noncomputable def flatPhi (g : ℝ) (accel : Vec3) (ψ : ℝ) : ℝ :=
  arcsin (inner ℝ zW (flatBodyY g accel ψ) / cos (arcsin (inner ℝ zW (flatBodyX g accel ψ))))

theorem flatPhi_def (g : ℝ) (accel : Vec3) (ψ : ℝ) :
    flatPhi g accel ψ =
      arcsin (inner ℝ zW (flatBodyY g accel ψ) /
        cos (arcsin (inner ℝ zW (flatBodyX g accel ψ)))) := rfl

/-- Intermediate jerk projection `h_ω = T⁻¹ (r⃛ - (z_B · r⃛) z_B)` in Eq. `(4)`. -/
noncomputable def flatHOmega (g : ℝ) (accel jerk : Vec3) : Vec3 :=
  (flatThrust g accel)⁻¹ • (jerk - inner ℝ (flatBodyZ g accel) jerk • flatBodyZ g accel)

theorem flatHOmega_def (g : ℝ) (accel jerk : Vec3) :
    flatHOmega g accel jerk =
      (flatThrust g accel)⁻¹ •
        (jerk - inner ℝ (flatBodyZ g accel) jerk • flatBodyZ g accel) := rfl

/-- Flatness-recovered roll rate `p = -y_B · h_ω` (Eq. `(4d)`, `\eqref{flat_p_map}`). -/
noncomputable def flatP (g : ℝ) (accel jerk : Vec3) (ψ : ℝ) : ℝ :=
  -inner ℝ (flatBodyY g accel ψ) (flatHOmega g accel jerk)

theorem flatP_def (g : ℝ) (accel jerk : Vec3) (ψ : ℝ) :
    flatP g accel jerk ψ = -inner ℝ (flatBodyY g accel ψ) (flatHOmega g accel jerk) := rfl

/-- Flatness-recovered pitch rate `q = x_B · h_ω` (Eq. `(4e)`, `\eqref{flat_q_map}`). -/
noncomputable def flatQ (g : ℝ) (accel jerk : Vec3) (ψ : ℝ) : ℝ :=
  inner ℝ (flatBodyX g accel ψ) (flatHOmega g accel jerk)

theorem flatQ_def (g : ℝ) (accel jerk : Vec3) (ψ : ℝ) :
    flatQ g accel jerk ψ = inner ℝ (flatBodyX g accel ψ) (flatHOmega g accel jerk) := rfl

/-- Paper's Eq. `(4f)` yaw rate formula `r = z_B · (ψ̇ z_W)`. -/
noncomputable def flatR (g : ℝ) (accel : Vec3) (ψ' : ℝ) : ℝ :=
  inner ℝ (flatBodyZ g accel) (ψ' • zW)

theorem flatR_def (g : ℝ) (accel : Vec3) (ψ' : ℝ) :
    flatR g accel ψ' = inner ℝ (flatBodyZ g accel) (ψ' • zW) := rfl

/-- Repaired body yaw rate matching the 3rd row of `N(ξ) ξ̇`:
`r = -θ̇ sin φ + ψ̇ cos φ cos θ` (which equals `θ̇ (y_C · z_B) + ψ̇ (z_W · z_B)`). -/
noncomputable def flatRRepaired (φ θ θ' ψ' : ℝ) : ℝ :=
  -θ' * sin φ + ψ' * cos φ * cos θ

theorem flatRRepaired_def (φ θ θ' ψ' : ℝ) :
    flatRRepaired φ θ θ' ψ' = -θ' * sin φ + ψ' * cos φ * cos θ := rfl

/-- Differential flatness map `(x, u) = Φ(σ, σ̇, σ̈, σ⃛)` matching Eq. `(3)` of
`arXiv:2111.00951v1`. -/
noncomputable def flatMap (g : ℝ) (pos vel accel jerk : Vec3) (ψ ψ' : ℝ) :
    (Fin 9 → ℝ) × (Fin 4 → ℝ) :=
  (mkQuadState pos ![flatPhi g accel ψ, flatTheta g accel ψ, ψ] vel,
    mkQuadInput (flatThrust g accel) (flatP g accel jerk ψ)
      (flatQ g accel jerk ψ) (flatR g accel ψ'))

theorem flatMap_def (g : ℝ) (pos vel accel jerk : Vec3) (ψ ψ' : ℝ) :
    flatMap g pos vel accel jerk ψ ψ' =
      (mkQuadState pos ![flatPhi g accel ψ, flatTheta g accel ψ, ψ] vel,
        mkQuadInput (flatThrust g accel) (flatP g accel jerk ψ)
          (flatQ g accel jerk ψ) (flatR g accel ψ')) := rfl

theorem flatThrust_def (g : ℝ) (accel : Vec3) :
    flatThrust g accel = √(accel 0 ^ 2 + accel 1 ^ 2 + (accel 2 + g) ^ 2) := by
  rw [flatThrust, PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_three]

theorem flatThrust_pos_of_z_pos {g : ℝ} {accel : Vec3} (hz : 0 < accel 2 + g) :
    0 < flatThrust g accel := by
  rw [flatThrust_def]
  exact Real.sqrt_pos.mpr (by positivity)

theorem flatBodyZ_norm {g : ℝ} {accel : Vec3} (hT : flatThrust g accel ≠ 0) :
    ‖flatBodyZ g accel‖ = 1 := by
  rw [flatBodyZ, norm_smul, flatThrust, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (by simpa [flatThrust] using hT)

theorem flatXC_norm (ψ : ℝ) : ‖flatXC ψ‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [flatXC, Fin.sum_univ_three, cos_sq_add_sin_sq]

theorem flatYC_norm (ψ : ℝ) : ‖flatYC ψ‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [flatYC, Fin.sum_univ_three, sin_sq_add_cos_sq]

theorem decomp_flatBodyZ (g : ℝ) (accel : Vec3) (ψ : ℝ) :
    let zB := flatBodyZ g accel
    let u := inner ℝ (flatXC ψ) zB
    let v := inner ℝ (flatYC ψ) zB
    let w := inner ℝ zW zB
    zB = u • flatXC ψ + v • flatYC ψ + w • zW ∧
      (flatThrust g accel ≠ 0 → u ^ 2 + v ^ 2 + w ^ 2 = 1) := by
  intro zB u v w
  have hz_eq : zB = u • flatXC ψ + v • flatYC ψ + w • zW := by
    ext i
    simp only [u, v, w, inner_vec3, flatXC, flatYC, zW, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change zB 0 = (cos ψ * zB 0 + sin ψ * zB 1 + 0 * zB 2) * cos ψ +
          (-(sin ψ) * zB 0 + cos ψ * zB 1 + 0 * zB 2) * -(sin ψ) +
          (0 * zB 0 + 0 * zB 1 + 1 * zB 2) * 0
      linear_combination (-zB 0) * cos_sq_add_sin_sq ψ
    · change zB 1 = (cos ψ * zB 0 + sin ψ * zB 1 + 0 * zB 2) * sin ψ +
          (-(sin ψ) * zB 0 + cos ψ * zB 1 + 0 * zB 2) * cos ψ +
          (0 * zB 0 + 0 * zB 1 + 1 * zB 2) * 0
      linear_combination (-zB 1) * cos_sq_add_sin_sq ψ
    · simp
  refine ⟨hz_eq, fun hT ↦ ?_⟩
  have hnorm : ‖zB‖ ^ 2 = 1 := by rw [flatBodyZ_norm hT, one_pow]
  rw [norm_sq_vec3, hz_eq] at hnorm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, flatXC, flatYC, zW,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hnorm
  linear_combination hnorm - (u ^ 2 + v ^ 2) * cos_sq_add_sin_sq ψ

theorem cross_flatYC_zB (g : ℝ) (accel : Vec3) (ψ : ℝ) :
    let zB := flatBodyZ g accel
    let u := inner ℝ (flatXC ψ) zB
    let w := inner ℝ zW zB
    cross3 (flatYC ψ) zB = w • flatXC ψ - u • zW ∧
      ‖cross3 (flatYC ψ) zB‖ ^ 2 = u ^ 2 + w ^ 2 := by
  intro zB u w
  have hc : cross3 (flatYC ψ) zB = w • flatXC ψ - u • zW := by
    ext i
    simp only [w, u, inner_vec3, flatXC, flatYC, zW, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change cos ψ * zB 2 - 0 * zB 1 =
          (0 * zB 0 + 0 * zB 1 + 1 * zB 2) * cos ψ -
            (cos ψ * zB 0 + sin ψ * zB 1 + 0 * zB 2) * 0
      ring
    · change 0 * zB 0 - -(sin ψ) * zB 2 =
          (0 * zB 0 + 0 * zB 1 + 1 * zB 2) * sin ψ -
            (cos ψ * zB 0 + sin ψ * zB 1 + 0 * zB 2) * 0
      ring
    · change -(sin ψ) * zB 1 - cos ψ * zB 0 =
          (0 * zB 0 + 0 * zB 1 + 1 * zB 2) * 0 -
            (cos ψ * zB 0 + sin ψ * zB 1 + 0 * zB 2) * 1
      ring
  have hnorm : ‖cross3 (flatYC ψ) zB‖ ^ 2 = u ^ 2 + w ^ 2 := by
    rw [norm_sq_vec3, hc]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, flatXC, zW,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    linear_combination w ^ 2 * sin_sq_add_cos_sq ψ
  exact ⟨hc, hnorm⟩

theorem cross3_yC_zB_ne_zero_of_z_pos {g : ℝ} {accel : Vec3} (hz : 0 < accel 2 + g) (ψ : ℝ) :
    cross3 (flatYC ψ) (flatBodyZ g accel) ≠ 0 := by
  have hT := flatThrust_pos_of_z_pos hz
  have hw : 0 < inner ℝ zW (flatBodyZ g accel) := by
    rw [inner_vec3, flatBodyZ]
    simp only [zW_zero, zW_one, zW_two, zero_mul, zero_add, one_mul, PiLp.smul_apply,
      smul_eq_mul, flatThrustVec_two]
    exact mul_pos (inv_pos.mpr hT) hz
  have hsq : ‖cross3 (flatYC ψ) (flatBodyZ g accel)‖ ^ 2 =
      (inner ℝ (flatXC ψ) (flatBodyZ g accel)) ^ 2 + (inner ℝ zW (flatBodyZ g accel)) ^ 2 :=
    (cross_flatYC_zB g accel ψ).2
  intro h0
  rw [h0, norm_zero, sq_eq_zero_iff.mpr rfl] at hsq
  nlinarith [sq_pos_of_pos hw, sq_nonneg (inner ℝ (flatXC ψ) (flatBodyZ g accel))]

theorem flatBodyX_norm_of_z_pos {g : ℝ} {accel : Vec3} (hz : 0 < accel 2 + g) (ψ : ℝ) :
    ‖flatBodyX g accel ψ‖ = 1 := by
  have hne := cross3_yC_zB_ne_zero_of_z_pos hz ψ
  rw [flatBodyX, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

theorem flatBodyY_norm_of_z_pos {g : ℝ} {accel : Vec3} (hz : 0 < accel 2 + g) (ψ : ℝ) :
    ‖flatBodyY g accel ψ‖ = 1 := by
  have hT := (flatThrust_pos_of_z_pos hz).ne'
  have hperp : inner ℝ (flatBodyZ g accel) (flatBodyX g accel ψ) = 0 := by
    rw [flatBodyX, inner_smul_right,
      show inner ℝ (flatBodyZ g accel) (cross3 (flatYC ψ) (flatBodyZ g accel)) = 0 from
        inner_cross3_self _ _,
      mul_zero]
  have hsq := norm_sq_cross3 (flatBodyZ g accel) (flatBodyX g accel ψ)
  rw [← flatBodyY] at hsq
  rw [flatBodyZ_norm hT, flatBodyX_norm_of_z_pos hz ψ, hperp] at hsq
  nlinarith [norm_nonneg (flatBodyY g accel ψ)]

theorem flatBodyY_decomp {g : ℝ} {accel : Vec3} (ψ : ℝ) :
    let zB := flatBodyZ g accel
    let u := inner ℝ (flatXC ψ) zB
    let v := inner ℝ (flatYC ψ) zB
    let w := inner ℝ zW zB
    flatBodyY g accel ψ = ‖cross3 (flatYC ψ) zB‖⁻¹ •
      (-(u * v) • flatXC ψ + (u ^ 2 + w ^ 2) • flatYC ψ - (v * w) • zW) := by
  intro zB u v w
  obtain ⟨hz_eq, -⟩ := decomp_flatBodyZ g accel ψ
  obtain ⟨hc_eq, -⟩ := cross_flatYC_zB g accel ψ
  rw [flatBodyY, flatBodyX]
  ext i
  have hxy : cross3 (flatBodyZ g accel)
      (‖cross3 (flatYC ψ) (flatBodyZ g accel)‖⁻¹ • cross3 (flatYC ψ) (flatBodyZ g accel)) =
      ‖cross3 (flatYC ψ) (flatBodyZ g accel)‖⁻¹ •
        cross3 (flatBodyZ g accel) (w • flatXC ψ - u • zW) := by
    rw [← hc_eq]
    ext k
    fin_cases k <;> simp <;> ring
  rw [show (cross3 (flatBodyZ g accel)
      (‖cross3 (flatYC ψ) (flatBodyZ g accel)‖⁻¹ • cross3 (flatYC ψ) (flatBodyZ g accel))) i =
      ‖cross3 (flatYC ψ) zB‖⁻¹ * (cross3 (flatBodyZ g accel) (w • flatXC ψ - u • zW)) i by
    simpa [zB] using congrArg (fun f : Vec3 ↦ f i) hxy]
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  congr 1
  rw [hz_eq]
  fin_cases i
  · change ((u • flatXC ψ + v • flatYC ψ + w • zW) 1) * ((w • flatXC ψ - u • zW) 2) -
        ((u • flatXC ψ + v • flatYC ψ + w • zW) 2) * ((w • flatXC ψ - u • zW) 1) =
        -(u * v) * flatXC ψ 0 + (u ^ 2 + w ^ 2) * flatYC ψ 0 - v * w * zW 0
    simp only [flatXC, flatYC, zW, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    ring
  · change ((u • flatXC ψ + v • flatYC ψ + w • zW) 2) * ((w • flatXC ψ - u • zW) 0) -
        ((u • flatXC ψ + v • flatYC ψ + w • zW) 0) * ((w • flatXC ψ - u • zW) 2) =
        -(u * v) * flatXC ψ 1 + (u ^ 2 + w ^ 2) * flatYC ψ 1 - v * w * zW 1
    simp only [flatXC, flatYC, zW, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    ring
  · change ((u • flatXC ψ + v • flatYC ψ + w • zW) 0) * ((w • flatXC ψ - u • zW) 1) -
        ((u • flatXC ψ + v • flatYC ψ + w • zW) 1) * ((w • flatXC ψ - u • zW) 0) =
        -(u * v) * flatXC ψ 2 + (u ^ 2 + w ^ 2) * flatYC ψ 2 - v * w * zW 2
    simp only [flatXC, flatYC, zW, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    linear_combination (-v * w) * cos_sq_add_sin_sq ψ

/-- Whenever `0 < accel 2 + g`, the Z-Y-X Euler rotation matrix `rotMatrix ![φ, θ, ψ]`
reconstructs `(flatBodyX, flatBodyY, flatBodyZ)`. -/
theorem rotMatrix_flatMap_eq {g : ℝ} {accel : Vec3} (hz : 0 < accel 2 + g) (ψ : ℝ) :
    let ξ := ![flatPhi g accel ψ, flatTheta g accel ψ, ψ]
    bodyX ξ = flatBodyX g accel ψ ∧ bodyY ξ = flatBodyY g accel ψ ∧
      bodyZ ξ = flatBodyZ g accel := by
  intro ξ
  have hTpos := flatThrust_pos_of_z_pos hz
  have hT := hTpos.ne'
  set zB := flatBodyZ g accel
  set u := inner ℝ (flatXC ψ) zB
  set v := inner ℝ (flatYC ψ) zB
  set w := inner ℝ zW zB
  have hw_pos : 0 < w := by
    rw [show w = inner ℝ zW (flatBodyZ g accel) by rfl, inner_vec3, flatBodyZ]
    simp only [zW_zero, zW_one, zW_two, zero_mul, zero_add, one_mul, PiLp.smul_apply,
      smul_eq_mul, flatThrustVec_two]
    exact mul_pos (inv_pos.mpr hTpos) hz
  obtain ⟨hz_eq, huw_sum⟩ := decomp_flatBodyZ g accel ψ
  have hsum1 : u ^ 2 + v ^ 2 + w ^ 2 = 1 := huw_sum hT
  have ⟨hc_eq, hc_sq⟩ := cross_flatYC_zB g accel ψ
  set r := ‖cross3 (flatYC ψ) zB‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (cross3_yC_zB_ne_zero_of_z_pos hz ψ)
  have hr_sq : r ^ 2 = u ^ 2 + w ^ 2 := hc_sq
  have h_zWxB : inner ℝ zW (flatBodyX g accel ψ) = -u / r := by
    rw [flatBodyX, inner_smul_right]
    have hinner : inner ℝ zW (cross3 (flatYC ψ) zB) = -u := by
      rw [hc_eq, inner_sub_right, inner_smul_right, inner_smul_right]
      have h1 : inner ℝ zW (flatXC ψ) = 0 := by rw [inner_vec3]; simp [flatXC]
      have h2 : inner ℝ zW zW = 1 := by rw [real_inner_self_eq_norm_sq, norm_zW, one_pow]
      rw [h1, h2]; ring
    rw [show flatBodyZ g accel = zB from rfl, hinner]
    change r⁻¹ * (-u) = -u / r
    ring
  have hx_bound : (-u / r) ^ 2 ≤ 1 := by
    rw [div_pow, neg_sq, div_le_one (sq_pos_of_pos hr_pos), hr_sq]
    linarith [sq_nonneg w]
  have h_abs_u_div : |-u / r| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact hx_bound
  have hcos_θ : cos (flatTheta g accel ψ) = w / r := by
    rw [flatTheta, cos_neg, Real.cos_arcsin, h_zWxB]
    have h1sub : 1 - (-u / r) ^ 2 = (w / r) ^ 2 := by
      have : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
      field_simp [this]; linarith [hr_sq]
    rw [h1sub, Real.sqrt_sq (div_nonneg hw_pos.le hr_pos.le)]
  have hsin_θ : sin (flatTheta g accel ψ) = u / r := by
    rw [flatTheta, sin_neg, h_zWxB, Real.sin_arcsin (abs_le.mp h_abs_u_div).1
      (abs_le.mp h_abs_u_div).2]
    ring
  have hyB_eq : flatBodyY g accel ψ =
      r⁻¹ • (-(u * v) • flatXC ψ + (u ^ 2 + w ^ 2) • flatYC ψ - (v * w) • zW) :=
    flatBodyY_decomp ψ
  have h_zWyB : inner ℝ zW (flatBodyY g accel ψ) = -(v * w) / r := by
    rw [hyB_eq, inner_smul_right, inner_sub_right, inner_add_right]
    simp only [inner_smul_right, inner_vec3, zW_zero, zW_one, zW_two, flatXC, flatYC,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    dsimp [r, v, w]
    ring
  have harg_φ : inner ℝ zW (flatBodyY g accel ψ) / cos (arcsin (inner ℝ zW (flatBodyX g accel ψ))) =
      -v := by
    have hcos_eq : cos (arcsin (inner ℝ zW (flatBodyX g accel ψ))) = w / r := by
      simpa [flatTheta, cos_neg] using hcos_θ
    rw [h_zWyB, hcos_eq]
    field_simp [hr_pos.ne', hw_pos.ne']
  have hv_le : |-v| ≤ 1 := by
    rw [abs_neg, ← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg u, sq_nonneg w]
  have hsin_φ : sin (flatPhi g accel ψ) = -v := by
    rw [flatPhi, harg_φ, Real.sin_arcsin (abs_le.mp hv_le).1 (abs_le.mp hv_le).2]
  have hcos_φ : cos (flatPhi g accel ψ) = r := by
    rw [flatPhi, harg_φ, Real.cos_arcsin]
    have : 1 - (-v) ^ 2 = r ^ 2 := by rw [hr_sq]; linarith [hsum1]
    rw [this, Real.sqrt_sq hr_pos.le]
  have hbx : bodyX ξ = flatBodyX g accel ψ := by
    ext i
    change rotMatrix ξ i 0 = flatBodyX g accel ψ i
    rw [flatBodyX, PiLp.smul_apply, smul_eq_mul]
    conv_rhs => rhs; rw [hc_eq]
    dsimp [r, w, u]
    fin_cases i
    · change cos (flatTheta g accel ψ) * cos ψ = r⁻¹ * (w * flatXC ψ 0 - u * zW 0)
      simp only [flatXC, zW, vec3_apply_zero, hcos_θ]; ring
    · change cos (flatTheta g accel ψ) * sin ψ = r⁻¹ * (w * flatXC ψ 1 - u * zW 1)
      simp only [flatXC, zW, vec3_apply_one, hcos_θ]; ring
    · change -sin (flatTheta g accel ψ) = r⁻¹ * (w * flatXC ψ 2 - u * zW 2)
      simp only [flatXC, zW, vec3_apply_two, hsin_θ]; ring
  have hby : bodyY ξ = flatBodyY g accel ψ := by
    ext i
    change rotMatrix ξ i 1 = flatBodyY g accel ψ i
    rw [hyB_eq, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change sin (flatPhi g accel ψ) * sin (flatTheta g accel ψ) * cos ψ -
          cos (flatPhi g accel ψ) * sin ψ =
          r⁻¹ * (-(u * v) * cos ψ + (u ^ 2 + w ^ 2) * (-sin ψ) - v * w * 0)
      rw [hsin_φ, hsin_θ, hcos_φ]
      field_simp [hr_pos.ne']
      rw [hr_sq]; ring
    · change sin (flatPhi g accel ψ) * sin (flatTheta g accel ψ) * sin ψ +
          cos (flatPhi g accel ψ) * cos ψ =
          r⁻¹ * (-(u * v) * sin ψ + (u ^ 2 + w ^ 2) * cos ψ - v * w * 0)
      rw [hsin_φ, hsin_θ, hcos_φ]
      field_simp [hr_pos.ne']
      rw [hr_sq]; ring
    · change sin (flatPhi g accel ψ) * cos (flatTheta g accel ψ) =
          r⁻¹ * (-(u * v) * 0 + (u ^ 2 + w ^ 2) * 0 - v * w * 1)
      rw [hsin_φ, hcos_θ]; ring
  have hbz : bodyZ ξ = flatBodyZ g accel := by
    rw [bodyZ_apply, hz_eq]
    ext i
    fin_cases i
    · change sin (flatPhi g accel ψ) * sin ψ +
          cos (flatPhi g accel ψ) * sin (flatTheta g accel ψ) * cos ψ =
          u * cos ψ + v * (-sin ψ) + w * 0
      rw [hsin_φ, hcos_φ, hsin_θ]; field_simp [hr_pos.ne']; ring
    · change cos (flatPhi g accel ψ) * sin (flatTheta g accel ψ) * sin ψ -
          sin (flatPhi g accel ψ) * cos ψ =
          u * sin ψ + v * cos ψ + w * 0
      rw [hsin_φ, hcos_φ, hsin_θ]; field_simp [hr_pos.ne']; ring
    · change cos (flatPhi g accel ψ) * cos (flatTheta g accel ψ) = u * 0 + v * 0 + w * 1
      rw [hcos_φ, hcos_θ]; field_simp [hr_pos.ne']; ring
  exact ⟨hbx, hby, hbz⟩

/-- Newton-Euler acceleration identity `\eqref{dyn_model_acc}` for the flatness map. -/
theorem flatThrust_smul_flatBodyZ (g : ℝ) (accel : Vec3) (hT : flatThrust g accel ≠ 0) :
    flatThrust g accel • flatBodyZ g accel - g • zW = accel := by
  rw [flatBodyZ, smul_smul, mul_inv_cancel₀ hT, one_smul, flatThrustVec, add_sub_cancel_right]

/-- Exact algebraic differential identity: if `z_B(t)` has derivative `h_ω(t)` along a trajectory
and `(x_B, y_B, z_B)` matches `R(φ, θ, ψ)` with `Ṙ = R [N(ξ) ξ̇]_×`, then the first two components
of `N(ξ) ξ̇` equal `(-y_B · h_ω, x_B · h_ω) = (flatP, flatQ)`. -/
theorem angVelMap_first_two_eq_flatPQ (g : ℝ) (ξ ξ' : Fin 3 → ℝ) (accel jerk : Vec3)
    (hz : 0 < accel 2 + g) (hξ : ξ = ![flatPhi g accel (ξ 2), flatTheta g accel (ξ 2), ξ 2])
    (hzB_deriv :
      Matrix.mulVec (angVelMap ξ) ξ' 1 • bodyX ξ -
        Matrix.mulVec (angVelMap ξ) ξ' 0 • bodyY ξ = flatHOmega g accel jerk) :
    flatP g accel jerk (ξ 2) = Matrix.mulVec (angVelMap ξ) ξ' 0 ∧
      flatQ g accel jerk (ξ 2) = Matrix.mulVec (angVelMap ξ) ξ' 1 := by
  have hframes := rotMatrix_flatMap_eq hz (ξ 2)
  rw [← hξ] at hframes
  rcases hframes with ⟨hxB, hyB, _⟩
  have hxnorm : ‖bodyX ξ‖ = 1 := by rw [hxB]; exact flatBodyX_norm_of_z_pos hz (ξ 2)
  have hynorm : ‖bodyY ξ‖ = 1 := by rw [hyB]; exact flatBodyY_norm_of_z_pos hz (ξ 2)
  have hxy : inner ℝ (bodyX ξ) (bodyY ξ) = 0 := by
    rw [hxB, hyB, flatBodyY, inner_cross3_self]
  have hyx : inner ℝ (bodyY ξ) (bodyX ξ) = 0 := by
    rw [real_inner_comm, hxy]
  set p' : ℝ := Matrix.mulVec (angVelMap ξ) ξ' 0
  set q' : ℝ := Matrix.mulVec (angVelMap ξ) ξ' 1
  have h_eq : q' • bodyX ξ - p' • bodyY ξ = flatHOmega g accel jerk := by
    simpa [p', q'] using hzB_deriv
  refine ⟨?_, ?_⟩
  · rw [flatP, ← hyB, ← h_eq, inner_sub_right, inner_smul_right, inner_smul_right, hyx,
      real_inner_self_eq_norm_sq, hynorm]
    ring
  · rw [flatQ, ← hxB, ← h_eq, inner_sub_right, inner_smul_right, inner_smul_right, hxy,
      real_inner_self_eq_norm_sq, hxnorm]
    ring

end Papers.arxiv_2111_00951
