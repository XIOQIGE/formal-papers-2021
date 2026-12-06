module

public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Quadcopter Rigid-Body Dynamics, Attitude Kinematics, and Feedback Linearization

Single-quadcopter physical model, 3-2-1 Euler kinematics, rotor mixing, 12D nonlinear dynamics,
and 14D dynamically extended feedback linearization from Table 1, Section 6, and Appendices A–B of
Emadi–Uppaluru–Ashrafiuon–Rastgoftar (`arXiv:2111.05821`).

## Main declarations

- **Parameters & Hover**: `RigidQuadcopter`, `RigidQuadcopter.IsPhysical`,
  `RigidQuadcopter.inertiaMatrix`, `standardQuadcopter`,
  `isPhysical_standardQuadcopter`, `hoverRotorSpeedSq`, `hoverRotorSpeed`,
  `hoverRotorSpeed_lt_750_standard`.
- **3-2-1 Rotations & `SO(3)`**: `rotX`, `rotY`, `rotZ`, `eulerRotMatrix`,
  `eulerRotMatrix_eq_rotZ_mul_rotY_mul_rotX`, `eulerRotMatrix_mem_specialOrthogonalGroup`,
  `mulVec_crossProduct_of_mem_SO3`, `erratum_eulerRotMatrix_literal_product_ne`.
- **Mixing & 12D Kinematics**: `rotorMixingMatrix`, `rotorMixingMatrixInv`,
  `det_rotorMixingMatrix`, `isUnit_rotorMixingMatrix`, `eulerRateMatrix`, `eulerRateMatrixInv`,
  `det_eulerRateMatrix`, `isUnit_eulerRateMatrix_iff`, `erratum_bodyFrame_axis_inversion`,
  `tildeB2`, `hasDerivAt_eulerRateMatrix_mulVec`, `quadDrift`, `quadControlMat`,
  `torque_eq_eulerAccel_add_coriolis`.
- **Feedback Linearization**: `extQuadDrift`, `extQuadControlCol`,
  `extQuadDrift_eq_quadDrift_add_thrustCol`, `hasDerivAt_comp_extQuadDynamics`,
  `iteratedLieDeriv_extQuadDrift_one`..`four`, `erratum_lieDeriv_yawTorque_eq_zero`,
  `decoupling3x3`, `decoupling3x3_eq`, `det_decoupling3x3`, `isUnit_decoupling3x3`,
  `literalInternalYawClosedLoop`, `repairedInternalYawClosedLoop`,
  `erratum_internalYawMatrix_not_convergent`, `isHurwitzStable_repairedInternalYawMatrix_iff`,
  `matrixO1`, `vecO2`, `matrixO3Literal`, `matrixO3Repaired`, `vecO4Literal`, `vecO4Repaired`,
  `erratum_O3_order_mismatch`, `erratum_O4_omitted_inv_gamma`, `matrixO1_mul_matrixO3Repaired`,
  `det_firstThreeCols_O1_mul_O3Repaired`, `isUnit_firstThreeCols_O1_mul_O3Repaired`,
  `accel4_eq_O1_mulVec_add_O2`, `thetaVec_eq_O3Repaired_mulVec_add_O4Repaired`,
  `feedforward_linearization_eq`.

## Source correspondence & errata

`mainECC.tex`: Sec. 2 Eq. (4) (`safety omega`, L191–193),
Sec. 6 (Table 1, L405–420, 468), App. A (Assumptions 1–2, Eqs. (24)–(38), L481–614),
App. B (Def. 1, Eqs. (39)–(53), L616–742).
- **Erratum 5**: Eq. (24) reverses 3-2-1 order vs. Eq. (25)
  (`erratum_eulerRotMatrix_literal_product_ne`); L581 uses forward rotations instead of the
  transpose maps in `Γ` (`erratum_bodyFrame_axis_inversion`).
- **Erratum 6**: L659 claims `L_{g̃_i} L_{f̃}^3 q ≠ 0` for `i = 1..4`, whereas
  `L_{g̃_4} L_{f̃}^3 q = 0` (`extQuadControlCol p 3`, `erratum_lieDeriv_yawTorque_eq_zero`);
  Eq. (42) gives eigenvalue `0` (`erratum_internalYawMatrix_not_convergent`); Eq. (51) reverses
  `(J Γ)⁻¹` to `J⁻¹ Γ⁻¹` (with `0_{1×3}` bottom-left) and Eq. (52) omits `Γ⁻¹` before `J⁻¹(ω × Jω)`
  (`erratum_O3_order_mismatch`, `erratum_O4_omitted_inv_gamma`).
-/

public section
open scoped Matrix
namespace Papers.arxiv_2111_05821

/-! ### 1. Physical Parameters and Hover Rotor Speed (Table 1, Assumptions 1–2) -/
section Parameters

/-- Rigid-body physical and aerodynamic parameters of a quadcopter from Table 1. -/
@[ext] structure RigidQuadcopter where
  /-- Vehicle mass `m` (kg). -/ m : ℝ
  /-- Gravitational acceleration `g` (m/s²). -/ g : ℝ
  /-- Rotor arm length `l` (m). -/ l : ℝ
  /-- Roll moment of inertia `I_x` (kg·m²). -/ Ix : ℝ
  /-- Pitch moment of inertia `I_y` (kg·m²). -/ Iy : ℝ
  /-- Yaw moment of inertia `I_z` (kg·m²). -/ Iz : ℝ
  /-- Aerodynamic thrust constant `b` (N·s²). -/ b : ℝ
  /-- Aerodynamic drag torque constant `k` (N·m·s²). -/ k : ℝ

/-- Strict positivity of all eight quadcopter parameters. -/
def RigidQuadcopter.IsPhysical (p : RigidQuadcopter) : Prop :=
  0 < p.m ∧ 0 < p.g ∧ 0 < p.l ∧ 0 < p.Ix ∧ 0 < p.Iy ∧ 0 < p.Iz ∧ 0 < p.b ∧ 0 < p.k
lemma RigidQuadcopter.isPhysical_def (p : RigidQuadcopter) : p.IsPhysical =
    (0 < p.m ∧ 0 < p.g ∧ 0 < p.l ∧ 0 < p.Ix ∧ 0 < p.Iy ∧ 0 < p.Iz ∧ 0 < p.b ∧ 0 < p.k) := by rfl
@[simp, grind =] lemma RigidQuadcopter.isPhysical_iff {p : RigidQuadcopter} : p.IsPhysical ↔
    0 < p.m ∧ 0 < p.g ∧ 0 < p.l ∧ 0 < p.Ix ∧ 0 < p.Iy ∧ 0 < p.Iz ∧ 0 < p.b ∧ 0 < p.k := Iff.rfl

namespace RigidQuadcopter.IsPhysical
variable {p : RigidQuadcopter} (hp : p.IsPhysical)
include hp
lemma m_pos : 0 < p.m := hp.1
lemma g_pos : 0 < p.g := hp.2.1
lemma l_pos : 0 < p.l := hp.2.2.1
lemma Ix_pos : 0 < p.Ix := hp.2.2.2.1
lemma Iy_pos : 0 < p.Iy := hp.2.2.2.2.1
lemma Iz_pos : 0 < p.Iz := hp.2.2.2.2.2.1
lemma b_pos : 0 < p.b := hp.2.2.2.2.2.2.1
lemma k_pos : 0 < p.k := hp.2.2.2.2.2.2.2
lemma m_ne_zero : p.m ≠ 0 := hp.m_pos.ne'
lemma g_ne_zero : p.g ≠ 0 := hp.g_pos.ne'
lemma l_ne_zero : p.l ≠ 0 := hp.l_pos.ne'
lemma Ix_ne_zero : p.Ix ≠ 0 := hp.Ix_pos.ne'
lemma Iy_ne_zero : p.Iy ≠ 0 := hp.Iy_pos.ne'
lemma Iz_ne_zero : p.Iz ≠ 0 := hp.Iz_pos.ne'
lemma b_ne_zero : p.b ≠ 0 := hp.b_pos.ne'
lemma k_ne_zero : p.k ≠ 0 := hp.k_pos.ne'
end RigidQuadcopter.IsPhysical

/-- Diagonal body-frame inertia tensor `J = diag(Ix, Iy, Iz)` (Assumption 1). -/
def RigidQuadcopter.inertiaMatrix (p : RigidQuadcopter) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![p.Ix, p.Iy, p.Iz]
lemma RigidQuadcopter.inertiaMatrix_def (p : RigidQuadcopter) :
    p.inertiaMatrix = Matrix.diagonal ![p.Ix, p.Iy, p.Iz] := by rfl
@[simp, grind =] lemma RigidQuadcopter.inertiaMatrix_apply (p : RigidQuadcopter) (i j : Fin 3) :
    p.inertiaMatrix i j = if i = j then ![p.Ix, p.Iy, p.Iz] i else 0 := by
  simp [RigidQuadcopter.inertiaMatrix, Matrix.diagonal_apply]

/-- Determinant of `p.inertiaMatrix` equals `Ix * Iy * Iz`. -/
theorem RigidQuadcopter.det_inertiaMatrix (p : RigidQuadcopter) :
    p.inertiaMatrix.det = p.Ix * p.Iy * p.Iz := by
  rw [RigidQuadcopter.inertiaMatrix, Matrix.det_diagonal, Fin.prod_univ_three]; simp [mul_assoc]

/-- Invertibility of `p.inertiaMatrix` under `p.IsPhysical`. -/
theorem RigidQuadcopter.isUnit_inertiaMatrix {p : RigidQuadcopter} (hp : p.IsPhysical) :
    IsUnit p.inertiaMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, p.det_inertiaMatrix, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero hp.Ix_ne_zero hp.Iy_ne_zero) hp.Iz_ne_zero

/-- Explicit inverse of `p.inertiaMatrix` under `p.IsPhysical`. -/
theorem RigidQuadcopter.inv_inertiaMatrix {p : RigidQuadcopter} (hp : p.IsPhysical) :
    p.inertiaMatrix⁻¹ = Matrix.diagonal ![p.Ix⁻¹, p.Iy⁻¹, p.Iz⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [RigidQuadcopter.inertiaMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      hp.Ix_ne_zero, hp.Iy_ne_zero, hp.Iz_ne_zero]

/-- Off-diagonal entries in column `2` of `p.inertiaMatrix⁻¹` vanish unconditionally. -/
theorem RigidQuadcopter.inv_inertiaMatrix_col_two (p : RigidQuadcopter) {i : Fin 3}
    (hi : i ≠ 2) : p.inertiaMatrix⁻¹ i 2 = 0 := by
  rw [RigidQuadcopter.inertiaMatrix, Matrix.inv_diagonal, Matrix.diagonal_apply_ne _ hi]

/-- Standard quadcopter benchmark parameters from Table 1 of `arXiv:2111.05821`. -/
noncomputable def standardQuadcopter : RigidQuadcopter where
  m := 0.468; g := 9.81; l := 0.225; Ix := 4.856e-3; Iy := 4.856e-3
  Iz := 8.801e-3; b := 2.98e-6; k := 1.14e-7
@[simp, grind =] lemma standardQuadcopter_m : standardQuadcopter.m = 0.468 := by rfl
@[simp, grind =] lemma standardQuadcopter_g : standardQuadcopter.g = 9.81 := by rfl
@[simp, grind =] lemma standardQuadcopter_l : standardQuadcopter.l = 0.225 := by rfl
@[simp, grind =] lemma standardQuadcopter_Ix : standardQuadcopter.Ix = 4.856e-3 := by rfl
@[simp, grind =] lemma standardQuadcopter_Iy : standardQuadcopter.Iy = 4.856e-3 := by rfl
@[simp, grind =] lemma standardQuadcopter_Iz : standardQuadcopter.Iz = 8.801e-3 := by rfl
@[simp, grind =] lemma standardQuadcopter_b : standardQuadcopter.b = 2.98e-6 := by rfl
@[simp, grind =] lemma standardQuadcopter_k : standardQuadcopter.k = 1.14e-7 := by rfl

/-- `standardQuadcopter` satisfies `RigidQuadcopter.IsPhysical`. -/
theorem isPhysical_standardQuadcopter : standardQuadcopter.IsPhysical := by
  rw [RigidQuadcopter.isPhysical_iff]; norm_num [standardQuadcopter]

/-- Non-tautology witness showing `RigidQuadcopter.IsPhysical` excludes zero mass. -/
theorem exists_not_isPhysical_rigidQuadcopter : ∃ p : RigidQuadcopter, ¬ p.IsPhysical :=
  ⟨⟨0, 1, 1, 1, 1, 1, 1, 1⟩, by simp⟩

/-- Squared hover rotor angular speed `m * g / (4 * b)`. -/
noncomputable def hoverRotorSpeedSq (p : RigidQuadcopter) : ℝ := p.m * p.g / (4 * p.b)
lemma hoverRotorSpeedSq_def (p : RigidQuadcopter) :
    hoverRotorSpeedSq p = p.m * p.g / (4 * p.b) := by rfl
/-- Hover rotor angular speed `√(m * g / (4 * b))`. -/
noncomputable def hoverRotorSpeed (p : RigidQuadcopter) : ℝ := Real.sqrt (hoverRotorSpeedSq p)
lemma hoverRotorSpeed_def (p : RigidQuadcopter) :
    hoverRotorSpeed p = Real.sqrt (hoverRotorSpeedSq p) := by rfl

/-- Positivity of `hoverRotorSpeedSq p` and `hoverRotorSpeed p` under `p.IsPhysical`. -/
theorem hoverRotorSpeed_pos {p : RigidQuadcopter} (hp : p.IsPhysical) :
    0 < hoverRotorSpeedSq p ∧ 0 < hoverRotorSpeed p := by
  have hsq : 0 < hoverRotorSpeedSq p := by
    rw [hoverRotorSpeedSq_def]; have := hp.m_pos; have := hp.g_pos; have := hp.b_pos; positivity
  exact ⟨hsq, Real.sqrt_pos.mpr hsq⟩

/-- Squaring `hoverRotorSpeed p` recovers `hoverRotorSpeedSq p` under `p.IsPhysical`. -/
theorem hoverRotorSpeed_sq {p : RigidQuadcopter} (hp : p.IsPhysical) :
    hoverRotorSpeed p ^ 2 = hoverRotorSpeedSq p := Real.sq_sqrt (hoverRotorSpeed_pos hp).1.le

/-- Table 1 hover rotor speed lies strictly inside `(0, 750)` (Section 6 `ω_r^max = 750`). -/
theorem hoverRotorSpeed_lt_750_standard :
    0 < hoverRotorSpeed standardQuadcopter ∧
      hoverRotorSpeed standardQuadcopter < 750 := by
  refine ⟨(hoverRotorSpeed_pos isPhysical_standardQuadcopter).2, ?_⟩
  rw [hoverRotorSpeed_def, hoverRotorSpeedSq_def, Real.sqrt_lt' (by norm_num)]
  norm_num [standardQuadcopter]

end Parameters

/-! ### 2. 3-2-1 Euler Rotation Matrices and `SO(3)` Membership (Eqs. 24–25, Erratum 5) -/
section EulerRotation

/-- Elementary roll rotation about the body `x`-axis. -/
noncomputable def rotX (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Real.cos φ, -Real.sin φ], ![0, Real.sin φ, Real.cos φ]]
/-- Elementary pitch rotation about the intermediate `y`-axis. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]]
/-- Elementary yaw rotation about the inertial `z`-axis. -/
noncomputable def rotZ (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos ψ, -Real.sin ψ, 0], ![Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]]
/-- Explicit 3-2-1 body-to-inertial Euler rotation matrix `R(φ, θ, ψ)` from Eq. (25). -/
noncomputable def eulerRotMatrix (φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
  ![Real.cos θ * Real.cos ψ, Real.sin θ * Real.cos ψ * Real.sin φ - Real.sin ψ * Real.cos φ,
    Real.sin θ * Real.cos ψ * Real.cos φ + Real.sin ψ * Real.sin φ],
  ![Real.cos θ * Real.sin ψ, Real.sin θ * Real.sin ψ * Real.sin φ + Real.cos ψ * Real.cos φ,
    Real.sin θ * Real.sin ψ * Real.cos φ - Real.cos ψ * Real.sin φ],
  ![-Real.sin θ, Real.cos θ * Real.sin φ, Real.cos θ * Real.cos φ]]

lemma rotX_def (φ : ℝ) : rotX φ =
    Matrix.of ![![1, 0, 0], ![0, Real.cos φ, -Real.sin φ], ![0, Real.sin φ, Real.cos φ]] := by rfl
lemma rotY_def (θ : ℝ) : rotY θ =
    Matrix.of ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]] := by rfl
lemma rotZ_def (ψ : ℝ) : rotZ ψ =
    Matrix.of ![![Real.cos ψ, -Real.sin ψ, 0], ![Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]] := by rfl
lemma eulerRotMatrix_def (φ θ ψ : ℝ) : eulerRotMatrix φ θ ψ = Matrix.of ![
    ![Real.cos θ * Real.cos ψ, Real.sin θ * Real.cos ψ * Real.sin φ - Real.sin ψ * Real.cos φ,
      Real.sin θ * Real.cos ψ * Real.cos φ + Real.sin ψ * Real.sin φ],
    ![Real.cos θ * Real.sin ψ, Real.sin θ * Real.sin ψ * Real.sin φ + Real.cos ψ * Real.cos φ,
      Real.sin θ * Real.sin ψ * Real.cos φ - Real.cos ψ * Real.sin φ],
    ![-Real.sin θ, Real.cos θ * Real.sin φ, Real.cos θ * Real.cos φ]] := by rfl

private lemma mem_SO3_of_trig {M : Matrix (Fin 3) (Fin 3) ℝ} (h1 : M * Mᵀ = 1) (h2 : M.det = 1) :
    M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr h1, h2⟩

/-- `rotX φ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotX_mem_specialOrthogonalGroup (φ : ℝ) :
    rotX φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mem_SO3_of_trig (by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotX, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.cos_sq_add_sin_sq φ])
  (by rw [Matrix.det_fin_three]; simp [rotX]; nlinarith [Real.cos_sq_add_sin_sq φ])

/-- `rotY θ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotY_mem_specialOrthogonalGroup (θ : ℝ) :
    rotY θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mem_SO3_of_trig (by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotY, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.cos_sq_add_sin_sq θ])
  (by rw [Matrix.det_fin_three]; simp [rotY]; nlinarith [Real.cos_sq_add_sin_sq θ])

/-- `rotZ ψ` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotZ_mem_specialOrthogonalGroup (ψ : ℝ) :
    rotZ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mem_SO3_of_trig (by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.cos_sq_add_sin_sq ψ])
  (by rw [Matrix.det_fin_three]; simp [rotZ]; nlinarith [Real.cos_sq_add_sin_sq ψ])

/-- Intrinsic 3-2-1 Euler factorization `eulerRotMatrix φ θ ψ = rotZ ψ * rotY θ * rotX φ`. -/
theorem eulerRotMatrix_eq_rotZ_mul_rotY_mul_rotX (φ θ ψ : ℝ) :
    eulerRotMatrix φ θ ψ = rotZ ψ * rotY θ * rotX φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eulerRotMatrix, rotZ, rotY, rotX, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Every 3-2-1 attitude matrix `eulerRotMatrix φ θ ψ` lies in `SO(3)`. -/
theorem eulerRotMatrix_mem_specialOrthogonalGroup (φ θ ψ : ℝ) :
    eulerRotMatrix φ θ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [eulerRotMatrix_eq_rotZ_mul_rotY_mul_rotX]
  exact mul_mem (mul_mem (rotZ_mem_specialOrthogonalGroup ψ) (rotY_mem_specialOrthogonalGroup θ))
    (rotX_mem_specialOrthogonalGroup φ)

/-- Left orthogonality `(eulerRotMatrix φ θ ψ)ᵀ * eulerRotMatrix φ θ ψ = 1`. -/
theorem eulerRotMatrix_transpose_mul (φ θ ψ : ℝ) :
    (eulerRotMatrix φ θ ψ)ᵀ * eulerRotMatrix φ θ ψ = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp (eulerRotMatrix_mem_specialOrthogonalGroup φ θ ψ)).1

/-- Right orthogonality `eulerRotMatrix φ θ ψ * (eulerRotMatrix φ θ ψ)ᵀ = 1`. -/
theorem eulerRotMatrix_mul_transpose (φ θ ψ : ℝ) :
    eulerRotMatrix φ θ ψ * (eulerRotMatrix φ θ ψ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp (eulerRotMatrix_mem_specialOrthogonalGroup φ θ ψ)).1

/-- Unimodularity `(eulerRotMatrix φ θ ψ).det = 1`. -/
@[simp] theorem det_eulerRotMatrix (φ θ ψ : ℝ) : (eulerRotMatrix φ θ ψ).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (eulerRotMatrix_mem_specialOrthogonalGroup φ θ ψ)).2

/-- Every `R ∈ SO(3)` preserves the 3D cross product `R *ᵥ (u ⨯₃ v) = (R *ᵥ u) ⨯₃ (R *ᵥ v)`. -/
theorem mulVec_crossProduct_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    R *ᵥ (u ⨯₃ v) = (R *ᵥ u) ⨯₃ (R *ᵥ v) := by
  obtain ⟨hO, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hR
  have hRT : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hO
  ext i; let a : Fin 3 → ℝ := Rᵀ *ᵥ Pi.single i 1
  have ha : R *ᵥ a = Pi.single i 1 := by
    dsimp [a]; rw [Matrix.mulVec_mulVec, hRT, Matrix.one_mulVec]
  have hdet_eq : Matrix.det (Matrix.of ![R *ᵥ a, R *ᵥ u, R *ᵥ v]) =
      Matrix.det (Matrix.of ![a, u, v] * Rᵀ) := by
    congr 1; ext r c; fin_cases r <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hpi : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ (R *ᵥ (u ⨯₃ v)) =
      (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v)) := calc
    (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ (R *ᵥ (u ⨯₃ v))
        = a ⬝ᵥ (u ⨯₃ v) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = Matrix.det (Matrix.of ![a, u, v]) := triple_product_eq_det a u v
    _ = Matrix.det (Matrix.of ![a, u, v]) * Rᵀ.det := by rw [Matrix.det_transpose, hdet, mul_one]
    _ = Matrix.det (Matrix.of ![a, u, v] * Rᵀ) := (Matrix.det_mul _ _).symm
    _ = Matrix.det (Matrix.of ![R *ᵥ a, R *ᵥ u, R *ᵥ v]) := hdet_eq.symm
    _ = (R *ᵥ a) ⬝ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v)) := (triple_product_eq_det _ _ _).symm
    _ = (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v)) := by rw [ha]
  simpa [single_one_dotProduct] using hpi

/-- **Erratum 5 (3-2-1 Euler multiplication order)**: `rotX (π / 2) * rotY (π / 2) * rotZ 0`
from Eq. (24) does not equal `eulerRotMatrix (π / 2) (π / 2) 0` from Eq. (25). -/
theorem erratum_eulerRotMatrix_literal_product_ne :
    rotX (Real.pi / 2) * rotY (Real.pi / 2) * rotZ 0 ≠
      eulerRotMatrix (Real.pi / 2) (Real.pi / 2) 0 := by
  intro h; have h02 := congrFun (congrFun h 0) 2
  simp [rotX, rotY, rotZ, eulerRotMatrix, Matrix.mul_apply, Fin.sum_univ_three] at h02

end EulerRotation

/-! ### 3. Rotor Mixing, Euler-Rate Kinematics, and 12D Dynamics (Eqs. 26–38) -/
section MixingAndKinematics

/-- 4×4 rotor thrust/torque mixing matrix `M(b, l, k)` from Eq. (30). -/
def rotorMixingMatrix (b l k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![b, b, b, b], ![0, -(b * l), 0, b * l], ![-(b * l), 0, b * l, 0], ![-k, k, -k, k]]
/-- Explicit inverse `M(b, l, k)⁻¹` of `rotorMixingMatrix b l k`. -/
noncomputable def rotorMixingMatrixInv (b l k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
  ![1 / (4 * b), 0, -(1 / (2 * b * l)), -(1 / (4 * k))],
  ![1 / (4 * b), -(1 / (2 * b * l)), 0, 1 / (4 * k)],
  ![1 / (4 * b), 0, 1 / (2 * b * l), -(1 / (4 * k))],
  ![1 / (4 * b), 1 / (2 * b * l), 0, 1 / (4 * k)]]
lemma rotorMixingMatrix_def (b l k : ℝ) : rotorMixingMatrix b l k = Matrix.of ![
    ![b, b, b, b], ![0, -(b * l), 0, b * l], ![-(b * l), 0, b * l, 0], ![-k, k, -k, k]] := by rfl
lemma rotorMixingMatrixInv_def (b l k : ℝ) : rotorMixingMatrixInv b l k = Matrix.of ![
    ![1 / (4 * b), 0, -(1 / (2 * b * l)), -(1 / (4 * k))],
    ![1 / (4 * b), -(1 / (2 * b * l)), 0, 1 / (4 * k)],
    ![1 / (4 * b), 0, 1 / (2 * b * l), -(1 / (4 * k))],
    ![1 / (4 * b), 1 / (2 * b * l), 0, 1 / (4 * k)]] := by rfl

/-- Exact determinant `(rotorMixingMatrix b l k).det = -8 * b ^ 3 * l ^ 2 * k`. -/
theorem det_rotorMixingMatrix (b l k : ℝ) :
    (rotorMixingMatrix b l k).det = -8 * b ^ 3 * l ^ 2 * k := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, rotorMixingMatrix, Matrix.of_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, Fin.lt_def, Fin.val_zero,
    Fin.val_one, Fin.val_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num; ring

/-- Right inverse `rotorMixingMatrix b l k * rotorMixingMatrixInv b l k = 1`. -/
theorem rotorMixingMatrix_mul_inv {b l k : ℝ} (hb : b ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0) :
    rotorMixingMatrix b l k * rotorMixingMatrixInv b l k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotorMixingMatrix, rotorMixingMatrixInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hb, hl, hk] <;> ring

/-- Left inverse `rotorMixingMatrixInv b l k * rotorMixingMatrix b l k = 1`. -/
theorem rotorMixingMatrix_inv_mul {b l k : ℝ} (hb : b ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0) :
    rotorMixingMatrixInv b l k * rotorMixingMatrix b l k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotorMixingMatrix, rotorMixingMatrixInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hb, hl, hk] <;> ring

/-- `rotorMixingMatrix b l k` is invertible whenever `b ≠ 0`, `l ≠ 0`, and `k ≠ 0`. -/
theorem isUnit_rotorMixingMatrix {b l k : ℝ} (hb : b ≠ 0) (hl : l ≠ 0) (hk : k ≠ 0) :
    IsUnit (rotorMixingMatrix b l k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_rotorMixingMatrix, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hb))
    (pow_ne_zero 2 hl)) hk

/-- At hover rotor speed `hoverRotorSpeed p`, the mixing output equals `[m * g, 0, 0, 0]`. -/
theorem rotorMixingMatrix_hover {p : RigidQuadcopter} (hp : p.IsPhysical) :
    rotorMixingMatrix p.b p.l p.k *ᵥ (fun _ ↦ hoverRotorSpeed p ^ 2) =
      ![p.m * p.g, 0, 0, 0] := by
  rw [hoverRotorSpeed_sq hp, hoverRotorSpeedSq_def]
  ext i; fin_cases i <;> simp [rotorMixingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · field_simp [hp.b_ne_zero]; ring

/-- Euler-rate to body-angular-velocity matrix `Γ(φ, θ)` from Eq. (34). -/
noncomputable def eulerRateMatrix (φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -Real.sin θ], ![0, Real.cos φ, Real.cos θ * Real.sin φ],
    ![0, -Real.sin φ, Real.cos φ * Real.cos θ]]
lemma eulerRateMatrix_def (φ θ : ℝ) : eulerRateMatrix φ θ =
    Matrix.of ![![1, 0, -Real.sin θ], ![0, Real.cos φ, Real.cos θ * Real.sin φ],
      ![0, -Real.sin φ, Real.cos φ * Real.cos θ]] := by rfl

/-- Totalized inverse `(cos θ)⁻¹ • adjugate(Γ(φ, θ))` matching `(eulerRateMatrix φ θ)⁻¹`. -/
noncomputable def eulerRateMatrixInv (φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.cos θ)⁻¹ • Matrix.of ![
    ![Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ * Real.sin θ],
    ![0, Real.cos φ * Real.cos θ, -(Real.sin φ * Real.cos θ)], ![0, Real.sin φ, Real.cos φ]]
lemma eulerRateMatrixInv_def (φ θ : ℝ) : eulerRateMatrixInv φ θ = (Real.cos θ)⁻¹ • Matrix.of ![
    ![Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ * Real.sin θ],
    ![0, Real.cos φ * Real.cos θ, -(Real.sin φ * Real.cos θ)],
    ![0, Real.sin φ, Real.cos φ]] := by rfl

/-- Determinant `(eulerRateMatrix φ θ).det = Real.cos θ`. -/
theorem det_eulerRateMatrix (φ θ : ℝ) : (eulerRateMatrix φ θ).det = Real.cos θ := by
  rw [Matrix.det_fin_three]; simp [eulerRateMatrix]
  linear_combination Real.cos θ * Real.cos_sq_add_sin_sq φ

/-- `IsUnit (eulerRateMatrix φ θ) ↔ Real.cos θ ≠ 0`. -/
theorem isUnit_eulerRateMatrix_iff (φ θ : ℝ) :
    IsUnit (eulerRateMatrix φ θ) ↔ Real.cos θ ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eulerRateMatrix, isUnit_iff_ne_zero]

/-- Right inverse `eulerRateMatrix φ θ * eulerRateMatrixInv φ θ = 1` when `Real.cos θ ≠ 0`. -/
theorem eulerRateMatrix_mul_inv {φ θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    eulerRateMatrix φ θ * eulerRateMatrixInv φ θ = 1 := by
  have hsc : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eulerRateMatrix, eulerRateMatrixInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hcos] <;> ring_nf <;> simp only [hsc] <;> ring

/-- Left inverse `eulerRateMatrixInv φ θ * eulerRateMatrix φ θ = 1` when `Real.cos θ ≠ 0`. -/
theorem eulerRateMatrix_inv_mul {φ θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    eulerRateMatrixInv φ θ * eulerRateMatrix φ θ = 1 := by
  have hsc : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eulerRateMatrix, eulerRateMatrixInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hcos] <;> ring_nf <;> simp only [hsc] <;> ring

/-- `eulerRateMatrixInv φ θ = (eulerRateMatrix φ θ)⁻¹` for all `(φ, θ)`. -/
theorem eulerRateMatrixInv_eq_inv (φ θ : ℝ) :
    eulerRateMatrixInv φ θ = (eulerRateMatrix φ θ)⁻¹ := by
  by_cases hcos : Real.cos θ = 0
  · rw [eulerRateMatrixInv_def, hcos, inv_zero, zero_smul]
    exact (Matrix.nonsing_inv_apply_not_isUnit _ (by rw [det_eulerRateMatrix, hcos]; simp)).symm
  · exact (Matrix.inv_eq_right_inv (eulerRateMatrix_mul_inv hcos)).symm

/-- Explicit entry formula for `eulerRateMatrixInv φ θ` when `Real.cos θ ≠ 0`. -/
theorem eulerRateMatrixInv_of_cos_ne_zero {φ θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    eulerRateMatrixInv φ θ = Matrix.of ![
      ![1, Real.sin φ * Real.sin θ / Real.cos θ, Real.cos φ * Real.sin θ / Real.cos θ],
      ![0, Real.cos φ, -Real.sin φ], ![0, Real.sin φ / Real.cos θ, Real.cos φ / Real.cos θ]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eulerRateMatrixInv] <;> field_simp [hcos]

/-- **Erratum 5 (body-frame axis representation in `Γ`)**: columns `1` and `2` of
`eulerRateMatrix φ θ` equal `(rotX φ)ᵀ *ᵥ ![0, 1, 0]` and `(rotY θ * rotX φ)ᵀ *ᵥ ![0, 0, 1]`
rather than `rotX φ *ᵥ ![0, 1, 0]` and `eulerRotMatrix φ θ 0 *ᵥ ![0, 0, 1]`. -/
theorem erratum_bodyFrame_axis_inversion :
    (∀ φ θ : ℝ,
      (fun i ↦ eulerRateMatrix φ θ i 1) = (rotX φ)ᵀ *ᵥ ![0, 1, 0] ∧
      (fun i ↦ eulerRateMatrix φ θ i 2) = (rotY θ * rotX φ)ᵀ *ᵥ ![0, 0, 1]) ∧
    rotX (Real.pi / 2) *ᵥ ![0, 1, 0] ≠ (fun i ↦ eulerRateMatrix (Real.pi / 2) 0 i 1) ∧
    eulerRotMatrix (Real.pi / 2) 0 0 *ᵥ ![0, 0, 1] ≠
      (fun i ↦ eulerRateMatrix (Real.pi / 2) 0 i 2) := by
  refine ⟨fun φ θ ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [eulerRateMatrix, rotX, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      simp [eulerRateMatrix, rotY, rotX, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · intro h; have h2 := congrFun h 2
    simp [rotX, eulerRateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2; linarith
  · intro h; have h1 := congrFun h 1
    simp [eulerRotMatrix, eulerRateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    linarith

/-- Coriolis/centripetal Euler-rate coupling vector `B̃₂` from Eq. (36) in body coordinates. -/
noncomputable def tildeB2 (φ θ φ' θ' ψ' : ℝ) : Fin 3 → ℝ :=
  (θ' * ψ') • ((fun i ↦ eulerRateMatrix φ θ i 2) ⨯₃ (fun i ↦ eulerRateMatrix φ θ i 1)) +
    (φ' • (ψ' • (fun i ↦ eulerRateMatrix φ θ i 2) +
      θ' • (fun i ↦ eulerRateMatrix φ θ i 1))) ⨯₃ (fun i ↦ eulerRateMatrix φ θ i 0)
lemma tildeB2_def (φ θ φ' θ' ψ' : ℝ) : tildeB2 φ θ φ' θ' ψ' =
    (θ' * ψ') • ((fun i ↦ eulerRateMatrix φ θ i 2) ⨯₃ (fun i ↦ eulerRateMatrix φ θ i 1)) +
      (φ' • (ψ' • (fun i ↦ eulerRateMatrix φ θ i 2) +
        θ' • (fun i ↦ eulerRateMatrix φ θ i 1))) ⨯₃ (fun i ↦ eulerRateMatrix φ θ i 0) := by rfl

private lemma hasDerivAt_eulerRate_raw {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' φ'' θ'' ψ'' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (_hψ : HasDerivAt ψ ψ' t)
    (hφ' : HasDerivAt (deriv φ) φ'' t) (hθ' : HasDerivAt (deriv θ) θ'' t)
    (hψ' : HasDerivAt (deriv ψ) ψ'' t)
    (_hdφ : deriv φ t = φ') (hdθ : deriv θ t = θ') (hdψ : deriv ψ t = ψ') :
    HasDerivAt (fun s ↦ eulerRateMatrix (φ s) (θ s) *ᵥ ![deriv φ s, deriv θ s, deriv ψ s])
      (eulerRateMatrix (φ t) (θ t) *ᵥ ![φ'', θ'', ψ''] + tildeB2 (φ t) (θ t) φ' θ' ψ') t := by
  have hsin : Real.sin (φ t) ^ 2 = 1 - Real.cos (φ t) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (φ t)]
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · change HasDerivAt (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ
        ![deriv φ s, deriv θ s, deriv ψ s]) 0) _ t
    rw [show (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![deriv φ s, deriv θ s, deriv ψ s]) 0) =
        fun s ↦ deriv φ s + -Real.sin (θ s) * deriv ψ s by
      ext s; simp [eulerRateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    refine (hφ'.fun_add (hθ.sin.fun_neg.fun_mul hψ')).congr_deriv ?_
    simp [tildeB2, cross_apply, eulerRateMatrix, hdψ]; ring_nf; simp only [hsin]; ring
  · change HasDerivAt (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ
        ![deriv φ s, deriv θ s, deriv ψ s]) 1) _ t
    rw [show (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![deriv φ s, deriv θ s, deriv ψ s]) 1) =
        fun s ↦ Real.cos (φ s) * deriv θ s + Real.cos (θ s) * Real.sin (φ s) * deriv ψ s by
      ext s; simp [eulerRateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    refine ((hφ.cos.fun_mul hθ').fun_add ((hθ.cos.fun_mul hφ.sin).fun_mul hψ')).congr_deriv ?_
    simp [tildeB2, cross_apply, eulerRateMatrix, hdθ, hdψ]; ring
  · change HasDerivAt (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ
        ![deriv φ s, deriv θ s, deriv ψ s]) 2) _ t
    rw [show (fun s ↦ (eulerRateMatrix (φ s) (θ s) *ᵥ ![deriv φ s, deriv θ s, deriv ψ s]) 2) =
        fun s ↦ -Real.sin (φ s) * deriv θ s + Real.cos (φ s) * Real.cos (θ s) * deriv ψ s by
      ext s; simp [eulerRateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    refine ((hφ.sin.fun_neg.fun_mul hθ').fun_add ((hφ.cos.fun_mul hθ.cos).fun_mul hψ')).congr_deriv
      ?_
    simp [tildeB2, cross_apply, eulerRateMatrix, hdθ, hdψ]; ring_nf

/-- Exact angular-acceleration kinematics (Eq. 35) along `C²` Euler curves `φ, θ, ψ`. -/
theorem hasDerivAt_eulerRateMatrix_mulVec {φ θ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t) (hθ : ContDiffAt ℝ 2 θ t) (hψ : ContDiffAt ℝ 2 ψ t) :
    HasDerivAt (fun s ↦ eulerRateMatrix (φ s) (θ s) *ᵥ ![deriv φ s, deriv θ s, deriv ψ s])
      (eulerRateMatrix (φ t) (θ t) *ᵥ ![deriv (deriv φ) t, deriv (deriv θ) t, deriv (deriv ψ) t] +
        tildeB2 (φ t) (θ t) (deriv φ t) (deriv θ t) (deriv ψ t)) t := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  exact hasDerivAt_eulerRate_raw (hφ.differentiableAt (by norm_num)).hasDerivAt
    (hθ.differentiableAt (by norm_num)).hasDerivAt (hψ.differentiableAt (by norm_num)).hasDerivAt
    ((hφ.derivWithin h12).differentiableAt one_ne_zero).hasDerivAt
    ((hθ.derivWithin h12).differentiableAt one_ne_zero).hasDerivAt
    ((hψ.derivWithin h12).differentiableAt one_ne_zero).hasDerivAt rfl rfl rfl

private lemma hasDerivAt_mat_mulVec {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {M' : Matrix (Fin 3) (Fin 3) ℝ} {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ M s *ᵥ u s) (M' *ᵥ u t + M t *ᵥ u') t := by
  rw [hasDerivAt_pi]; intro i; have hu' := hasDerivAt_pi.mp hu
  rw [show (fun s ↦ (M s *ᵥ u s) i) =
      fun s ↦ M s i 0 * u s 0 + (M s i 1 * u s 1 + M s i 2 * u s 2) by
    ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]]
  refine (((hM i 0).fun_mul (hu' 0)).fun_add
    (((hM i 1).fun_mul (hu' 1)).fun_add ((hM i 2).fun_mul (hu' 2)))).congr_deriv ?_
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma hasDerivAt_rotX_mulVec {φ : ℝ → ℝ} {φ' : ℝ} {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ}
    {t : ℝ} (hφ : HasDerivAt φ φ' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ rotX (φ s) *ᵥ u s) (rotX (φ t) *ᵥ (φ' • (![1, 0, 0] ⨯₃ u t) + u')) t := by
  refine (hasDerivAt_mat_mulVec (M' := Matrix.of ![![0, 0, 0],
      ![0, -Real.sin (φ t) * φ', -(Real.cos (φ t) * φ')],
      ![0, Real.cos (φ t) * φ', -Real.sin (φ t) * φ']]) (fun i j ↦ ?_) hu).congr_deriv ?_
  · fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply, rotX, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.cons_val] <;>
      first | exact hasDerivAt_const t _ | exact hφ.cos | exact hφ.sin | exact hφ.sin.fun_neg
  · ext i; fin_cases i <;>
      simp [rotX, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

private lemma hasDerivAt_rotY_mulVec {θ : ℝ → ℝ} {θ' : ℝ} {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ}
    {t : ℝ} (hθ : HasDerivAt θ θ' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ rotY (θ s) *ᵥ u s) (rotY (θ t) *ᵥ (θ' • (![0, 1, 0] ⨯₃ u t) + u')) t := by
  refine (hasDerivAt_mat_mulVec (M' := Matrix.of ![![-Real.sin (θ t) * θ', 0, Real.cos (θ t) * θ'],
      ![0, 0, 0], ![-(Real.cos (θ t) * θ'), 0, -Real.sin (θ t) * θ']])
      (fun i j ↦ ?_) hu).congr_deriv ?_
  · fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply, rotY, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.cons_val] <;>
      first | exact hasDerivAt_const t _ | exact hθ.cos | exact hθ.sin | exact hθ.sin.fun_neg
  · ext i; fin_cases i <;>
      simp [rotY, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

private lemma hasDerivAt_rotZ_mulVec {ψ : ℝ → ℝ} {ψ' : ℝ} {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ}
    {t : ℝ} (hψ : HasDerivAt ψ ψ' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ rotZ (ψ s) *ᵥ u s) (rotZ (ψ t) *ᵥ (ψ' • (![0, 0, 1] ⨯₃ u t) + u')) t := by
  refine (hasDerivAt_mat_mulVec (M' := Matrix.of ![![-Real.sin (ψ t) * ψ',
      -(Real.cos (ψ t) * ψ'), 0], ![Real.cos (ψ t) * ψ', -Real.sin (ψ t) * ψ', 0], ![0, 0, 0]])
      (fun i j ↦ ?_) hu).congr_deriv ?_
  · fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply, rotZ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.cons_val] <;>
      first | exact hasDerivAt_const t _ | exact hψ.cos | exact hψ.sin | exact hψ.sin.fun_neg
  · ext i; fin_cases i <;>
      simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- Derivative of `s ↦ eulerRotMatrix (φ s) (θ s) (ψ s) *ᵥ w` along differentiable Euler
curves `φ, θ, ψ` equals `R(φ, θ, ψ) *ᵥ ((Γ(φ, θ) *ᵥ [φ', θ', ψ']) ⨯₃ w)`. -/
theorem hasDerivAt_eulerRotMatrix_mulVec_const {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t) (w : Fin 3 → ℝ) :
    HasDerivAt (fun s ↦ eulerRotMatrix (φ s) (θ s) (ψ s) *ᵥ w)
      (eulerRotMatrix (φ t) (θ t) (ψ t) *ᵥ
        ((eulerRateMatrix (φ t) (θ t) *ᵥ ![φ', θ', ψ']) ⨯₃ w)) t := by
  rw [show (fun s ↦ eulerRotMatrix (φ s) (θ s) (ψ s) *ᵥ w) =
      fun s ↦ rotZ (ψ s) *ᵥ (rotY (θ s) *ᵥ (rotX (φ s) *ᵥ w)) from funext fun s ↦ by
    rw [eulerRotMatrix_eq_rotZ_mul_rotY_mul_rotX, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]]
  refine (hasDerivAt_rotZ_mulVec hψ
    (hasDerivAt_rotY_mulVec hθ (hasDerivAt_rotX_mulVec hφ (hasDerivAt_const t w)))).congr_deriv ?_
  have hRxSO := rotX_mem_specialOrthogonalGroup (φ t)
  have hRyxSO : rotY (θ t) * rotX (φ t) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mul_mem (rotY_mem_specialOrthogonalGroup (θ t)) hRxSO
  have hRxT : rotX (φ t) * (rotX (φ t))ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hRxSO).1
  have hRyxT : (rotY (θ t) * rotX (φ t)) * (rotY (θ t) * rotX (φ t))ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hRyxSO).1
  have hcols := erratum_bodyFrame_axis_inversion.1 (φ t) (θ t)
  have he1 : ![0, (1 : ℝ), 0] ⨯₃ (rotX (φ t) *ᵥ w) =
      rotX (φ t) *ᵥ ((fun i ↦ eulerRateMatrix (φ t) (θ t) i 1) ⨯₃ w) := by
    rw [show ![0, (1 : ℝ), 0] = rotX (φ t) *ᵥ (fun i ↦ eulerRateMatrix (φ t) (θ t) i 1) by
      rw [hcols.1, Matrix.mulVec_mulVec, hRxT, Matrix.one_mulVec],
      ← mulVec_crossProduct_of_mem_SO3 hRxSO]
  have he2 : ![0, 0, (1 : ℝ)] ⨯₃ (rotY (θ t) *ᵥ (rotX (φ t) *ᵥ w)) =
      (rotY (θ t) * rotX (φ t)) *ᵥ ((fun i ↦ eulerRateMatrix (φ t) (θ t) i 2) ⨯₃ w) := by
    rw [Matrix.mulVec_mulVec, show ![0, 0, (1 : ℝ)] = (rotY (θ t) * rotX (φ t)) *ᵥ
      (fun i ↦ eulerRateMatrix (φ t) (θ t) i 2) by
      rw [hcols.2, Matrix.mulVec_mulVec, hRyxT, Matrix.one_mulVec],
      ← mulVec_crossProduct_of_mem_SO3 hRyxSO]
  have hgam : eulerRateMatrix (φ t) (θ t) *ᵥ ![φ', θ', ψ'] =
      ψ' • (fun i ↦ eulerRateMatrix (φ t) (θ t) i 2) +
        θ' • (fun i ↦ eulerRateMatrix (φ t) (θ t) i 1) + φ' • ![1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [eulerRateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [add_zero, he1, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, he2]
  simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← eulerRotMatrix_eq_rotZ_mul_rotY_mul_rotX, hgam]
  simp only [LinearMap.map_add, LinearMap.add_apply, LinearMap.map_smul, LinearMap.smul_apply,
    add_assoc]

/-- Concatenates `(r, v, η, ω)` into a 12D state vector `Fin 12 → ℝ`. -/
def mkState12 (r v η ω : Fin 3 → ℝ) : Fin 12 → ℝ := fun i ↦
  if h0 : i.val < 3 then r ⟨i.val, h0⟩ else if h1 : i.val < 6 then v ⟨i.val - 3, by omega⟩
  else if h2 : i.val < 9 then η ⟨i.val - 6, by omega⟩ else ω ⟨i.val - 9, by omega⟩

@[simp] lemma mkState12_pos (r v η ω : Fin 3 → ℝ) (q : Fin 3) :
    mkState12 r v η ω ⟨q.1, by omega⟩ = r q := by simp [mkState12, q.isLt]
@[simp] lemma mkState12_vel (r v η ω : Fin 3 → ℝ) (q : Fin 3) :
    mkState12 r v η ω ⟨3 + q.1, by omega⟩ = v q := by
  simp [mkState12, show ¬ 3 + q.1 < 3 by omega, show 3 + q.1 < 6 by omega]
@[simp] lemma mkState12_euler (r v η ω : Fin 3 → ℝ) (q : Fin 3) :
    mkState12 r v η ω ⟨6 + q.1, by omega⟩ = η q := by
  simp [mkState12, show ¬ 6 + q.1 < 3 by omega, show ¬ 6 + q.1 < 6 by omega,
    show 6 + q.1 < 9 by omega]
@[simp] lemma mkState12_omega (r v η ω : Fin 3 → ℝ) (q : Fin 3) :
    mkState12 r v η ω ⟨9 + q.1, by omega⟩ = ω q := by
  simp [mkState12, show ¬ 9 + q.1 < 3 by omega, show ¬ 9 + q.1 < 6 by omega,
    show ¬ 9 + q.1 < 9 by omega]

/-- 12D nonlinear quadcopter drift vector field `f(x)` from Eq. (32). -/
noncomputable def quadDrift (p : RigidQuadcopter) (x : Fin 12 → ℝ) : Fin 12 → ℝ :=
  let ω : Fin 3 → ℝ := ![x 9, x 10, x 11]
  mkState12 ![x 3, x 4, x 5] ![0, 0, -p.g] (eulerRateMatrixInv (x 6) (x 7) *ᵥ ω)
    (-(p.inertiaMatrix⁻¹ *ᵥ (ω ⨯₃ (p.inertiaMatrix *ᵥ ω))))

/-- 12×4 nonlinear quadcopter control input matrix `g(x)` from Eq. (33). -/
noncomputable def quadControlMat (p : RigidQuadcopter) (x : Fin 12 → ℝ) :
    Matrix (Fin 12) (Fin 4) ℝ :=
  let col0 := mkState12 0 ((1 / p.m) • (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ ![0, 0, 1])) 0 0
  let cols : Fin 4 → Fin 12 → ℝ :=
    Fin.cases col0 fun j ↦ mkState12 0 0 0 (fun r ↦ p.inertiaMatrix⁻¹ r j)
  Matrix.of fun i j ↦ cols j i

/-- Eq. (38) Euler-acceleration torque balance under physical inertia `J`. -/
theorem torque_eq_eulerAccel_add_coriolis {p : RigidQuadcopter} (hp : p.IsPhysical)
    (φ θ φ' θ' ψ' φ'' θ'' ψ'' u2 u3 u4 : ℝ) :
    let ω := eulerRateMatrix φ θ *ᵥ ![φ', θ', ψ']
    let ω' := eulerRateMatrix φ θ *ᵥ ![φ'', θ'', ψ''] + tildeB2 φ θ φ' θ' ψ'
    ![u2, u3, u4] = p.inertiaMatrix *ᵥ (eulerRateMatrix φ θ *ᵥ ![φ'', θ'', ψ'']) +
        p.inertiaMatrix *ᵥ tildeB2 φ θ φ' θ' ψ' + ω ⨯₃ (p.inertiaMatrix *ᵥ ω) ↔
      ω' = p.inertiaMatrix⁻¹ *ᵥ (-(ω ⨯₃ (p.inertiaMatrix *ᵥ ω)) + ![u2, u3, u4]) := by
  intro ω ω'
  have hdet := (Matrix.isUnit_iff_isUnit_det p.inertiaMatrix).mp (p.isUnit_inertiaMatrix hp)
  have hinv := Matrix.nonsing_inv_mul _ hdet
  have hmul := Matrix.mul_nonsing_inv _ hdet
  constructor
  · intro hu
    have hsub : ![u2, u3, u4] - ω ⨯₃ (p.inertiaMatrix *ᵥ ω) = p.inertiaMatrix *ᵥ ω' := by
      dsimp [ω']; rw [Matrix.mulVec_add, hu]; abel
    calc ω' = (p.inertiaMatrix⁻¹ * p.inertiaMatrix) *ᵥ ω' := by rw [hinv, Matrix.one_mulVec]
      _ = p.inertiaMatrix⁻¹ *ᵥ (p.inertiaMatrix *ᵥ ω') := (Matrix.mulVec_mulVec _ _ _).symm
      _ = _ := by rw [← hsub, sub_eq_neg_add]
  · intro hω'
    have hJ : p.inertiaMatrix *ᵥ ω' = -(ω ⨯₃ (p.inertiaMatrix *ᵥ ω)) + ![u2, u3, u4] := by
      rw [hω', Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    dsimp [ω'] at hJ; rw [Matrix.mulVec_add] at hJ
    calc ![u2, u3, u4] = (-(ω ⨯₃ (p.inertiaMatrix *ᵥ ω)) + ![u2, u3, u4]) +
          ω ⨯₃ (p.inertiaMatrix *ᵥ ω) := by abel
      _ = _ := by rw [← hJ]

end MixingAndKinematics

/-! ### 4. Dynamic Extension, Lie Derivatives, and Feedback Linearization (Appendix B, Erratum 6) -/
section FeedbackLinearization

open Dynamics (lieDeriv iteratedLieDeriv lieDeriv_def iteratedLieDeriv_zero
  iteratedLieDeriv_succ iteratedLieDeriv_one)

/-- Concatenates `(r, v, η, ω, p, pDot)` into a 14D dynamically extended state `Fin 14 → ℝ`. -/
def mkState14 (r v η ω : Fin 3 → ℝ) (thrust thrustDot : ℝ) : Fin 14 → ℝ := fun i ↦
  if h : i.val < 12 then mkState12 r v η ω ⟨i.val, h⟩
  else if i.val = 12 then thrust else thrustDot

@[simp] lemma mkState14_pos (r v η ω : Fin 3 → ℝ) (td tdd : ℝ) (q : Fin 3) :
    mkState14 r v η ω td tdd ⟨q.1, by omega⟩ = r q := by simp [mkState14, show q.1 < 12 by omega]
@[simp] lemma mkState14_vel (r v η ω : Fin 3 → ℝ) (td tdd : ℝ) (q : Fin 3) :
    mkState14 r v η ω td tdd ⟨3 + q.1, by omega⟩ = v q := by
  simp [mkState14, show 3 + q.1 < 12 by omega]
@[simp] lemma mkState14_euler (r v η ω : Fin 3 → ℝ) (td tdd : ℝ) (q : Fin 3) :
    mkState14 r v η ω td tdd ⟨6 + q.1, by omega⟩ = η q := by
  simp [mkState14, show 6 + q.1 < 12 by omega]
@[simp] lemma mkState14_omega (r v η ω : Fin 3 → ℝ) (td tdd : ℝ) (q : Fin 3) :
    mkState14 r v η ω td tdd ⟨9 + q.1, by omega⟩ = ω q := by
  simp [mkState14, show 9 + q.1 < 12 by omega]
@[simp] lemma mkState14_twelve (r v η ω : Fin 3 → ℝ) (td tdd : ℝ) :
    mkState14 r v η ω td tdd 12 = td := by simp [mkState14]
@[simp] lemma mkState14_thirteen (r v η ω : Fin 3 → ℝ) (td tdd : ℝ) :
    mkState14 r v η ω td tdd 13 = tdd := by simp [mkState14]

/-- Extended 14D drift vector field `f̃(x̃)` from Eq. (39). -/
noncomputable def extQuadDrift (p : RigidQuadcopter) (x : Fin 14 → ℝ) : Fin 14 → ℝ :=
  let ω : Fin 3 → ℝ := ![x 9, x 10, x 11]
  let kb : Fin 3 → ℝ := eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ ![0, 0, 1]
  mkState14 ![x 3, x 4, x 5] ((x 12 / p.m) • kb - ![0, 0, p.g])
    (eulerRateMatrixInv (x 6) (x 7) *ᵥ ω)
    (-(p.inertiaMatrix⁻¹ *ᵥ (ω ⨯₃ (p.inertiaMatrix *ᵥ ω)))) (x 13) 0

/-- `i`-th column `g̃_i(x̃)` of the extended 14D input matrix `g̃(x̃)` from Eq. (40). -/
noncomputable def extQuadControlCol (p : RigidQuadcopter) (i : Fin 4) (_x : Fin 14 → ℝ) :
    Fin 14 → ℝ :=
  if hi : i = 0 then mkState14 0 0 0 0 0 1
  else mkState14 0 0 0 (fun r ↦ p.inertiaMatrix⁻¹ r ⟨i.1 - 1, by omega⟩) 0 0
lemma extQuadDrift_def (p : RigidQuadcopter) (x : Fin 14 → ℝ) : extQuadDrift p x =
    mkState14 ![x 3, x 4, x 5]
      ((x 12 / p.m) • (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ ![0, 0, 1]) - ![0, 0, p.g])
      (eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11])
      (-(p.inertiaMatrix⁻¹ *ᵥ (![x 9, x 10, x 11] ⨯₃
        (p.inertiaMatrix *ᵥ ![x 9, x 10, x 11])))) (x 13) 0 := by rfl
lemma extQuadControlCol_def (p : RigidQuadcopter) (i : Fin 4) (x : Fin 14 → ℝ) :
    extQuadControlCol p i x = if hi : i = 0 then mkState14 0 0 0 0 0 1
      else mkState14 0 0 0 (fun r ↦ p.inertiaMatrix⁻¹ r ⟨i.1 - 1, by omega⟩) 0 0 := by rfl

/-- Compatibility of the 14D extended drift `extQuadDrift` with the 12D `(quadDrift,
quadControlMat)` model (Eqs. 32–33) on the first `12` coordinates:
`(f̃(x̃))_{0..11} = f(x) + g(x) [p, 0, 0, 0]ᵀ`. -/
theorem extQuadDrift_eq_quadDrift_add_thrustCol (p : RigidQuadcopter) (x : Fin 14 → ℝ)
    (k : Fin 12) :
    let x12 : Fin 12 → ℝ := fun j ↦ x ⟨j.1, by omega⟩
    extQuadDrift p x ⟨k.1, by omega⟩ =
      quadDrift p x12 k + (quadControlMat p x12 *ᵥ ![x 12, 0, 0, 0]) k := by
  intro x12
  fin_cases k <;>
    simp [extQuadDrift, quadDrift, quadControlMat, x12, mkState14, mkState12,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Trajectory chain rule along the 14D dynamically extended quadcopter system
`ẋ = f̃(x) + ∑ i, u_i g̃_i(x)` (Eq. 40), using `Dynamics.lieDeriv`. -/
theorem hasDerivAt_comp_extQuadDynamics (p : RigidQuadcopter) (x : ℝ → Fin 14 → ℝ)
    (u : Fin 4 → ℝ) (φ : (Fin 14 → ℝ) → ℝ) (t : ℝ)
    (hx : HasDerivAt x (extQuadDrift p (x t) + ∑ i : Fin 4, u i • extQuadControlCol p i (x t)) t)
    (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivAt (fun s ↦ φ (x s))
      (lieDeriv (extQuadDrift p) φ (x t) +
        ∑ i : Fin 4, u i * lieDeriv (extQuadControlCol p i) φ (x t)) t := by
  have hcomp := hφ.hasFDerivAt.comp_hasDerivAt t hx
  simpa only [Function.comp_def, lieDeriv_def, map_add, map_sum, map_smul, smul_eq_mul] using
    hcomp

/-- First iterated Lie derivative of position `L_{f̃} q = v_q`. -/
theorem iteratedLieDeriv_extQuadDrift_one (p : RigidQuadcopter) (q : Fin 3) (x : Fin 14 → ℝ) :
    iteratedLieDeriv (extQuadDrift p) 1 (fun y ↦ y ⟨q.1, by omega⟩) x = x ⟨3 + q.1, by omega⟩ := by
  rw [iteratedLieDeriv_one, lieDeriv_def]
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) ⟨q.1, by omega⟩) x (extQuadDrift p x) = _
  rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]
  fin_cases q <;> simp [extQuadDrift, mkState14, mkState12]

/-- Second iterated Lie derivative of position `L_{f̃}^2 q = (p / m) (k_b)_q - g δ_{q,2}`. -/
theorem iteratedLieDeriv_extQuadDrift_two (p : RigidQuadcopter) (q : Fin 3) (x : Fin 14 → ℝ) :
    iteratedLieDeriv (extQuadDrift p) 2 (fun y ↦ y ⟨q.1, by omega⟩) x =
      (x 12 / p.m) * eulerRotMatrix (x 6) (x 7) (x 8) q 2 - (if q = 2 then p.g else 0) := by
  rw [iteratedLieDeriv_succ, lieDeriv_def,
    show iteratedLieDeriv (extQuadDrift p) 1 (fun y ↦ y ⟨q.1, by omega⟩) =
      fun y ↦ y ⟨3 + q.1, by omega⟩ from funext (iteratedLieDeriv_extQuadDrift_one p q)]
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) ⟨3 + q.1, by omega⟩) x (extQuadDrift p x) = _
  rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]
  fin_cases q <;> simp [extQuadDrift, mkState14, mkState12, Matrix.vecHead, Matrix.vecTail,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private noncomputable def h2Pos (p : RigidQuadcopter) (q : Fin 3) (y : Fin 14 → ℝ) : ℝ :=
  (y 12 / p.m) * eulerRotMatrix (y 6) (y 7) (y 8) q 2 - (if q = 2 then p.g else 0)
private noncomputable def h3Smooth (p : RigidQuadcopter) (q : Fin 3) (y : Fin 14 → ℝ) : ℝ :=
  (y 13 / p.m) * eulerRotMatrix (y 6) (y 7) (y 8) q 2 +
    (y 12 / p.m) * (eulerRotMatrix (y 6) (y 7) (y 8) *ᵥ (![y 9, y 10, y 11] ⨯₃ ![0, 0, 1])) q

private lemma differentiableAt_coord (k : Fin 14) (x : Fin 14 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 14 → ℝ ↦ y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) k : (Fin 14 → ℝ) →L[ℝ] ℝ).differentiableAt

private lemma differentiableAt_eulerRot_entry (i j : Fin 3) (x : Fin 14 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 14 → ℝ ↦ eulerRotMatrix (y 6) (y 7) (y 8) i j) x := by
  have hd := fun k ↦ differentiableAt_coord k x
  fin_cases i <;> fin_cases j <;>
    (change DifferentiableAt ℝ _ x; dsimp only [eulerRotMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.cons_val])
  exacts [(hd 7).cos.fun_mul (hd 8).cos,
    (((hd 7).sin.fun_mul (hd 8).cos).fun_mul (hd 6).sin).fun_sub ((hd 8).sin.fun_mul (hd 6).cos),
    (((hd 7).sin.fun_mul (hd 8).cos).fun_mul (hd 6).cos).fun_add ((hd 8).sin.fun_mul (hd 6).sin),
    (hd 7).cos.fun_mul (hd 8).sin,
    (((hd 7).sin.fun_mul (hd 8).sin).fun_mul (hd 6).sin).fun_add ((hd 8).cos.fun_mul (hd 6).cos),
    (((hd 7).sin.fun_mul (hd 8).sin).fun_mul (hd 6).cos).fun_sub ((hd 8).cos.fun_mul (hd 6).sin),
    (hd 7).sin.fun_neg, (hd 7).cos.fun_mul (hd 6).sin, (hd 7).cos.fun_mul (hd 6).cos]

private lemma differentiableAt_divConst (k : Fin 14) (c : ℝ) (x : Fin 14 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 14 → ℝ ↦ y k / c) x := by
  simpa [div_eq_mul_inv] using (differentiableAt_coord k x).fun_mul (differentiableAt_const c⁻¹)

private lemma differentiableAt_h2Pos (p : RigidQuadcopter) (q : Fin 3) (x : Fin 14 → ℝ) :
    DifferentiableAt ℝ (h2Pos p q) x :=
  ((differentiableAt_divConst 12 p.m x).fun_mul
    (differentiableAt_eulerRot_entry q 2 x)).fun_sub (differentiableAt_const _)

private lemma differentiableAt_h3Smooth (p : RigidQuadcopter) (q : Fin 3) (x : Fin 14 → ℝ) :
    DifferentiableAt ℝ (h3Smooth p q) x := by
  have hd := fun k ↦ differentiableAt_coord k x
  have hcr : (fun y : Fin 14 → ℝ ↦
      (eulerRotMatrix (y 6) (y 7) (y 8) *ᵥ (![y 9, y 10, y 11] ⨯₃ ![0, 0, 1])) q) =
      fun y ↦ eulerRotMatrix (y 6) (y 7) (y 8) q 0 * y 10 -
        eulerRotMatrix (y 6) (y 7) (y 8) q 1 * y 9 := funext fun y ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply]; ring
  rw [show h3Smooth p q = fun y ↦ (y 13 / p.m) * eulerRotMatrix (y 6) (y 7) (y 8) q 2 +
      (y 12 / p.m) * (eulerRotMatrix (y 6) (y 7) (y 8) q 0 * y 10 -
        eulerRotMatrix (y 6) (y 7) (y 8) q 1 * y 9) from
    funext fun y ↦ by dsimp only [h3Smooth]; rw [congrFun hcr y]]
  exact ((differentiableAt_divConst 13 p.m x).fun_mul
      (differentiableAt_eulerRot_entry q 2 x)).fun_add
    ((differentiableAt_divConst 12 p.m x).fun_mul
      (((differentiableAt_eulerRot_entry q 0 x).fun_mul (hd 10)).fun_sub
        ((differentiableAt_eulerRot_entry q 1 x).fun_mul (hd 9))))

private lemma hasDerivAt_lin (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

private lemma fderiv_apply_eq_deriv_line {n : ℕ} {h : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ}
    (hdiff : DifferentiableAt ℝ h x) {val : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ h (x + t • v)) val 0) : fderiv ℝ h x v = val := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • v) := by simpa using hdiff.hasFDerivAt
  exact (h0.comp_hasDerivAt 0 hline).unique hd

private lemma fderiv_apply_eq_zero_of_const_along {n : ℕ} {h : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ}
    (hc : ∀ t : ℝ, h (x + t • v) = h x) : fderiv ℝ h x v = 0 := by
  by_cases hdiff : DifferentiableAt ℝ h x
  · exact fderiv_apply_eq_deriv_line hdiff (by simpa [hc] using hasDerivAt_const (0 : ℝ) (h x))
  · rw [fderiv_zero_of_not_differentiableAt hdiff]; simp

private lemma extQuadDrift_euler_mul (p : RigidQuadcopter) (x : Fin 14 → ℝ)
    (hcos : Real.cos (x 7) ≠ 0) :
    let fx := extQuadDrift p x
    eulerRateMatrix (x 6) (x 7) *ᵥ ![fx 6, fx 7, fx 8] = ![x 9, x 10, x 11] := by
  intro fx
  have he : ![fx 6, fx 7, fx 8] = eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11] := by
    ext j; fin_cases j <;> simp [fx, extQuadDrift, mkState14, mkState12]
  rw [he, Matrix.mulVec_mulVec, eulerRateMatrix_mul_inv hcos, Matrix.one_mulVec]

private lemma hasDerivAt_extDrift_rot (p : RigidQuadcopter) (x : Fin 14 → ℝ)
    (hcos : Real.cos (x 7) ≠ 0) (w : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ eulerRotMatrix (x 6 + t * extQuadDrift p x 6)
        (x 7 + t * extQuadDrift p x 7) (x 8 + t * extQuadDrift p x 8) *ᵥ w)
      (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (![x 9, x 10, x 11] ⨯₃ w)) 0 := by
  have hR := hasDerivAt_eulerRotMatrix_mulVec_const (hasDerivAt_lin (x 6) (extQuadDrift p x 6))
    (hasDerivAt_lin (x 7) (extQuadDrift p x 7)) (hasDerivAt_lin (x 8) (extQuadDrift p x 8)) w
  simpa [extQuadDrift_euler_mul p x hcos] using hR

/-- Third iterated Lie derivative of position `L_{f̃}^3 q` away from `cos θ = 0`. -/
theorem iteratedLieDeriv_extQuadDrift_three (p : RigidQuadcopter) (q : Fin 3)
    (x : Fin 14 → ℝ) (hcos : Real.cos (x 7) ≠ 0) :
    iteratedLieDeriv (extQuadDrift p) 3 (fun y ↦ y ⟨q.1, by omega⟩) x =
      (x 13 / p.m) * eulerRotMatrix (x 6) (x 7) (x 8) q 2 +
        (x 12 / p.m) *
          (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (![x 9, x 10, x 11] ⨯₃ ![0, 0, 1])) q := by
  rw [iteratedLieDeriv_succ, lieDeriv_def,
    show iteratedLieDeriv (extQuadDrift p) 2 (fun y ↦ y ⟨q.1, by omega⟩) = h2Pos p q from
      funext (iteratedLieDeriv_extQuadDrift_two p q)]
  let fx := extQuadDrift p x
  have hprod := (((hasDerivAt_lin (x 12) (fx 12)).div_const p.m).fun_mul
    (hasDerivAt_pi.mp (hasDerivAt_extDrift_rot p x hcos ![0, 0, 1]) q)).sub_const
    (if q = 2 then p.g else 0)
  have hmatch : (fun t : ℝ ↦ h2Pos p q (x + t • fx)) = fun t : ℝ ↦
      ((x 12 + t * fx 12) / p.m) *
        (eulerRotMatrix (x 6 + t * fx 6) (x 7 + t * fx 7) (x 8 + t * fx 8) *ᵥ ![0, 0, 1]) q -
        (if q = 2 then p.g else 0) := by
    ext t; simp [h2Pos, fx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [← hmatch] at hprod
  have hfx12 : fx 12 = x 13 := by simp [fx, extQuadDrift]
  rw [fderiv_apply_eq_deriv_line (differentiableAt_h2Pos p q x) hprod, hfx12]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma iteratedLieDeriv_three_eventuallyEq {p : RigidQuadcopter} {q : Fin 3}
    {x : Fin 14 → ℝ} (hcos : Real.cos (x 7) ≠ 0) :
    iteratedLieDeriv (extQuadDrift p) 3 (fun y ↦ y ⟨q.1, by omega⟩) =ᶠ[nhds x] h3Smooth p q :=
  Filter.eventuallyEq_of_mem ((isOpen_ne.preimage (Real.continuous_cos.comp
    (continuous_apply (7 : Fin 14) : Continuous fun y : Fin 14 → ℝ ↦ y 7))).mem_nhds hcos)
    fun y hy ↦ iteratedLieDeriv_extQuadDrift_three p q y hy

/-- Fourth iterated Lie derivative of position `L_{f̃}^4 q` away from `cos θ = 0`. -/
theorem iteratedLieDeriv_extQuadDrift_four (p : RigidQuadcopter) (q : Fin 3)
    (x : Fin 14 → ℝ) (hcos : Real.cos (x 7) ≠ 0) :
    let ω := ![x 9, x 10, x 11]
    let α := -(p.inertiaMatrix⁻¹ *ᵥ (ω ⨯₃ (p.inertiaMatrix *ᵥ ω)))
    iteratedLieDeriv (extQuadDrift p) 4 (fun y ↦ y ⟨q.1, by omega⟩) x =
      (1 / p.m) * (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ
        (x 12 • (α ⨯₃ ![0, 0, 1]) + x 12 • (ω ⨯₃ (ω ⨯₃ ![0, 0, 1])) +
          (2 * x 13) • (ω ⨯₃ ![0, 0, 1]))) q := by
  intro ω α
  rw [iteratedLieDeriv_succ, lieDeriv_def, (iteratedLieDeriv_three_eventuallyEq hcos).fderiv_eq]
  let fx := extQuadDrift p x
  have hfx9 : fx 9 = α 0 := by simp [fx, extQuadDrift, mkState14, mkState12, α, ω]
  have hfx10 : fx 10 = α 1 := by simp [fx, extQuadDrift, mkState14, mkState12, α, ω]
  have hfx11 : fx 11 = α 2 := by simp [fx, extQuadDrift, mkState14, mkState12, α, ω]
  have hfx12 : fx 12 = x 13 := by simp [fx, extQuadDrift]
  have hfx13 : fx 13 = 0 := by simp [fx, extQuadDrift]
  let u : ℝ → Fin 3 → ℝ := fun t ↦ ![x 9 + t * α 0, x 10 + t * α 1, x 11 + t * α 2] ⨯₃ ![0, 0, 1]
  have hu0 : u 0 = ω ⨯₃ ![0, 0, 1] := by simp [u, ω]
  have hu : HasDerivAt u (α ⨯₃ ![0, 0, 1]) 0 := by
    rw [show u = fun t ↦ ![x 10 + t * α 1, -(x 9 + t * α 0), 0] from by
        ext t i; fin_cases i <;> simp [u, cross_apply],
      show α ⨯₃ ![0, 0, (1 : ℝ)] = ![α 1, -α 0, 0] from by
        ext i; fin_cases i <;> simp [cross_apply], hasDerivAt_pi]
    intro i; fin_cases i
    exacts [hasDerivAt_lin (x 10) (α 1), (hasDerivAt_lin (x 9) (α 0)).fun_neg,
      hasDerivAt_const (0 : ℝ) (0 : ℝ)]
  let M' := eulerRotMatrix (x 6) (x 7) (x 8) *
    Matrix.of ![![0, -(ω 2), ω 1], ![ω 2, 0, -(ω 0)], ![-(ω 1), ω 0, 0]]
  have heul : ∀ i j, HasDerivAt
      (fun t : ℝ ↦ eulerRotMatrix (x 6 + t * fx 6) (x 7 + t * fx 7) (x 8 + t * fx 8) i j)
      (M' i j) 0 := fun i j ↦ by
    have hj := hasDerivAt_pi.mp (hasDerivAt_extDrift_rot p x hcos (Pi.single j 1)) i
    rw [show (fun t : ℝ ↦ eulerRotMatrix (x 6 + t * fx 6) (x 7 + t * fx 7) (x 8 + t * fx 8) i j) =
        fun t ↦ (eulerRotMatrix (x 6 + t * fx 6) (x 7 + t * fx 7) (x 8 + t * fx 8) *ᵥ
          Pi.single j 1) i by ext t; simp [fx]]
    refine hj.congr_deriv ?_
    fin_cases j <;> simp [M', Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cross_apply, ω]
  have hm : M' *ᵥ u 0 = eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (ω ⨯₃ (ω ⨯₃ ![0, 0, 1])) := by
    dsimp only [M']; rw [← Matrix.mulVec_mulVec]; congr 1; ext i; fin_cases i <;>
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, ω]; ring
  have hRu := (hasDerivAt_pi.mp (hasDerivAt_mat_mulVec heul hu) q).congr_deriv (by
    simp only [zero_mul, add_zero, hm]; rw [← Matrix.mulVec_add])
  have h13 : HasDerivAt (fun t : ℝ ↦ (x 13 + t * fx 13) / p.m) 0 0 := by
    simpa [hfx13] using hasDerivAt_const (0 : ℝ) (x 13 / p.m)
  have h12 : HasDerivAt (fun t : ℝ ↦ (x 12 + t * fx 12) / p.m) (x 13 / p.m) 0 := by
    simpa [hfx12] using (hasDerivAt_lin (x 12) (fx 12)).div_const p.m
  have hRk := hasDerivAt_pi.mp (hasDerivAt_extDrift_rot p x hcos ![0, 0, 1]) q
  have hsum := (h13.fun_mul hRk).fun_add (h12.fun_mul hRu)
  have hmatch : (fun t : ℝ ↦ h3Smooth p q (x + t • fx)) = fun t ↦
      ((x 13 + t * fx 13) / p.m) *
        (eulerRotMatrix (x 6 + t * fx 6) (x 7 + t * fx 7) (x 8 + t * fx 8) *ᵥ ![0, 0, 1]) q +
      ((x 12 + t * fx 12) / p.m) *
        (eulerRotMatrix (x 6 + t * fx 6) (x 7 + t * fx 7) (x 8 + t * fx 8) *ᵥ u t) q := by
    ext t; simp [h3Smooth, fx, u, hfx9, hfx10, hfx11, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [← hmatch] at hsum
  rw [fderiv_apply_eq_deriv_line (differentiableAt_h3Smooth p q x) hsum]
  simp only [zero_add, zero_mul, add_zero, hu0, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma fderiv_h2Pos_shift (p : RigidQuadcopter) (q : Fin 3) (x c : Fin 14 → ℝ)
    (hc : ∀ y, h2Pos p q (y + c) = h2Pos p q y) :
    fderiv ℝ (h2Pos p q) (x + c) = fderiv ℝ (h2Pos p q) x := by
  ext v
  have hl1 : HasDerivAt (fun t : ℝ ↦ (x + c) + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x + c)
  have hl2 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h01 : HasFDerivAt (h2Pos p q) (fderiv ℝ (h2Pos p q) (x + c)) ((x + c) + (0 : ℝ) • v) := by
    simpa using (differentiableAt_h2Pos p q (x + c)).hasFDerivAt
  have h02 : HasFDerivAt (h2Pos p q) (fderiv ℝ (h2Pos p q) x) (x + (0 : ℝ) • v) := by
    simpa using (differentiableAt_h2Pos p q x).hasFDerivAt
  have h1 := h01.comp_hasDerivAt 0 hl1
  have h2 : HasDerivAt (fun t : ℝ ↦ h2Pos p q (x + t • v)) (fderiv ℝ (h2Pos p q) x v) 0 := by
    simpa [Function.comp_def] using h02.comp_hasDerivAt 0 hl2
  rw [show (h2Pos p q ∘ fun t : ℝ ↦ x + c + t • v) = fun t ↦ h2Pos p q (x + t • v) from
    funext fun t ↦ by rw [Function.comp_apply, add_right_comm, hc]] at h1
  exact h1.unique h2

private lemma iteratedLieDeriv_three_const_along_yaw (p : RigidQuadcopter) (q : Fin 3)
    (x : Fin 14 → ℝ) (t : ℝ) :
    iteratedLieDeriv (extQuadDrift p) 3 (fun y ↦ y ⟨q.1, by omega⟩) (x + t • Pi.single 11 1) =
      iteratedLieDeriv (extQuadDrift p) 3 (fun y ↦ y ⟨q.1, by omega⟩) x := by
  by_cases hcos : Real.cos (x 7) = 0
  · rw [iteratedLieDeriv_succ, lieDeriv_def, lieDeriv_def,
      show iteratedLieDeriv (extQuadDrift p) 2 (fun y ↦ y ⟨q.1, by omega⟩) = h2Pos p q from
        funext (iteratedLieDeriv_extQuadDrift_two p q),
      fderiv_h2Pos_shift p q x (t • Pi.single 11 1) (fun y ↦ by simp [h2Pos])]
    have hzero : ∀ k ∈ ({9, 10, 11} : Finset (Fin 14)),
        fderiv ℝ (h2Pos p q) x (Pi.single k 1) = 0 := fun k hk ↦
      fderiv_apply_eq_zero_of_const_along fun s ↦ by fin_cases hk <;> simp [h2Pos]
    have hdiff_v : extQuadDrift p (x + t • Pi.single 11 1) - extQuadDrift p x =
        ∑ k ∈ ({9, 10, 11} : Finset (Fin 14)),
          (extQuadDrift p (x + t • Pi.single 11 1) k - extQuadDrift p x k) • Pi.single k 1 := by
      ext i; have heul0 : eulerRateMatrixInv (x 6) (x 7) = 0 := by simp [eulerRateMatrixInv, hcos]
      fin_cases i <;>
        simp [extQuadDrift, mkState14, mkState12, heul0, Pi.single_apply, Finset.sum_apply]
    have hd : fderiv ℝ (h2Pos p q) x
        (extQuadDrift p (x + t • Pi.single 11 1) - extQuadDrift p x) = 0 := by
      rw [hdiff_v, map_sum]
      exact Finset.sum_eq_zero fun k hk ↦ by rw [map_smul, hzero k hk, smul_zero]
    rw [map_sub, sub_eq_zero] at hd; exact hd
  · have hcos_t : Real.cos ((x + t • (Pi.single 11 (1 : ℝ) : Fin 14 → ℝ)) 7) ≠ 0 := by
      simpa using hcos
    rw [iteratedLieDeriv_extQuadDrift_three p q _ hcos_t,
      iteratedLieDeriv_extQuadDrift_three p q x hcos]
    have hc : ![x 9, x 10, x 11 + t] ⨯₃ ![0, 0, 1] = ![x 9, x 10, x 11] ⨯₃ ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [cross_apply]
    simp [hc]

/-- **Erratum 6a (yaw torque decoupling vanishing)**: under Assumption 1 (`p.inertiaMatrix`
diagonal), `L_{g̃_4} L_{f̃}^3 q = 0` (`extQuadControlCol p 3`) for all `q : Fin 3` and
`x : Fin 14 → ℝ`. -/
theorem erratum_lieDeriv_yawTorque_eq_zero (p : RigidQuadcopter) (q : Fin 3) (x : Fin 14 → ℝ) :
    lieDeriv (extQuadControlCol p 3)
      (iteratedLieDeriv (extQuadDrift p) 3 (fun y ↦ y ⟨q.1, by omega⟩)) x = 0 := by
  rw [lieDeriv_def]
  have hcol : extQuadControlCol p 3 x = p.inertiaMatrix⁻¹ 2 2 • Pi.single 11 (1 : ℝ) := by
    ext i; fin_cases i <;>
      simp [extQuadControlCol, mkState14, mkState12, p.inv_inertiaMatrix_col_two]
  rw [hcol, map_smul,
    fderiv_apply_eq_zero_of_const_along (iteratedLieDeriv_three_const_along_yaw p q x), smul_zero]

private lemma fderiv_h3Smooth_const_angles (p : RigidQuadcopter) (q : Fin 3) (x v : Fin 14 → ℝ)
    (hv6 : v 6 = 0) (hv7 : v 7 = 0) (hv8 : v 8 = 0) :
    fderiv ℝ (h3Smooth p q) x v =
      (v 13 / p.m) * eulerRotMatrix (x 6) (x 7) (x 8) q 2 +
        (x 12 / p.m) *
          (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (![v 9, v 10, v 11] ⨯₃ ![0, 0, 1])) q +
        (v 12 / p.m) *
          (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (![x 9, x 10, x 11] ⨯₃ ![0, 0, 1])) q := by
  refine fderiv_apply_eq_deriv_line (differentiableAt_h3Smooth p q x) ?_
  have hcr (t : ℝ) : ![x 9 + t * v 9, x 10 + t * v 10, x 11 + t * v 11] ⨯₃ ![0, 0, 1] =
      ![x 9, x 10, x 11] ⨯₃ ![0, 0, 1] + t • (![v 9, v 10, v 11] ⨯₃ ![0, 0, 1]) := by
    ext i; fin_cases i <;> simp [cross_apply]; ring
  rw [show (fun t : ℝ ↦ h3Smooth p q (x + t • v)) = fun t ↦
      ((x 13 + t * v 13) / p.m) * eulerRotMatrix (x 6) (x 7) (x 8) q 2 +
        ((x 12 + t * v 12) / p.m) *
          ((eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (![x 9, x 10, x 11] ⨯₃ ![0, 0, 1])) q +
            t * (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (![v 9, v 10, v 11] ⨯₃ ![0, 0, 1])) q) from by
    ext t; simp [h3Smooth, hv6, hv7, hv8, hcr, Matrix.mulVec_add, Matrix.mulVec_smul]]
  have hd1 := ((hasDerivAt_lin (x 13) (v 13)).div_const p.m).mul_const
    (eulerRotMatrix (x 6) (x 7) (x 8) q 2)
  have hd2 := ((hasDerivAt_lin (x 12) (v 12)).div_const p.m).fun_mul
    (hasDerivAt_lin ((eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (![x 9, x 10, x 11] ⨯₃ ![0, 0, 1])) q)
      ((eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ (![v 9, v 10, v 11] ⨯₃ ![0, 0, 1])) q))
  exact (hd1.fun_add hd2).congr_deriv (by ring)

/-- 3×3 decoupling matrix for position outputs `(x, y, z)` and inputs `(u_p, τ_φ, τ_θ)`. -/
noncomputable def decoupling3x3 (p : RigidQuadcopter) (x : Fin 14 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun q j ↦ lieDeriv (extQuadControlCol p j.castSucc)
    (iteratedLieDeriv (extQuadDrift p) 3 (fun y ↦ y ⟨q.1, by omega⟩)) x

/-- Explicit formula for `decoupling3x3 p x` when `p.IsPhysical` and `Real.cos (x 7) ≠ 0`. -/
theorem decoupling3x3_eq {p : RigidQuadcopter} (hp : p.IsPhysical) (x : Fin 14 → ℝ)
    (hcos : Real.cos (x 7) ≠ 0) :
    decoupling3x3 p x = eulerRotMatrix (x 6) (x 7) (x 8) *
      Matrix.of ![![0, 0, x 12 / (p.m * p.Iy)], ![0, -(x 12 / (p.m * p.Ix)), 0],
        ![1 / p.m, 0, 0]] := by
  ext q j; simp only [decoupling3x3, Matrix.of_apply, lieDeriv_def]
  rw [(iteratedLieDeriv_three_eventuallyEq (p := p) (q := q) hcos).fderiv_eq,
    fderiv_h3Smooth_const_angles p q x _
      (by fin_cases j <;> simp [extQuadControlCol, mkState14, mkState12])
      (by fin_cases j <;> simp [extQuadControlCol, mkState14, mkState12])
      (by fin_cases j <;> simp [extQuadControlCol, mkState14, mkState12])]
  fin_cases j <;>
    simp [extQuadControlCol, mkState14, mkState12, p.inv_inertiaMatrix hp, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- Determinant of the 3×3 decoupling matrix equals `thrust ^ 2 / (p.m ^ 3 * p.Ix * p.Iy)`. -/
theorem det_decoupling3x3 {p : RigidQuadcopter} (hp : p.IsPhysical) (x : Fin 14 → ℝ)
    (hcos : Real.cos (x 7) ≠ 0) :
    (decoupling3x3 p x).det = x 12 ^ 2 / (p.m ^ 3 * p.Ix * p.Iy) := by
  rw [decoupling3x3_eq hp x hcos, Matrix.det_mul, det_eulerRotMatrix, one_mul, Matrix.det_fin_three]
  simp; field_simp [hp.m_ne_zero, hp.Ix_ne_zero, hp.Iy_ne_zero]

/-- `decoupling3x3 p x` is invertible whenever `p.IsPhysical`, `cos θ ≠ 0`, and `x 12 ≠ 0`. -/
theorem isUnit_decoupling3x3 {p : RigidQuadcopter} (hp : p.IsPhysical) (x : Fin 14 → ℝ)
    (hcos : Real.cos (x 7) ≠ 0) (hthrust : x 12 ≠ 0) : IsUnit (decoupling3x3 p x) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_decoupling3x3 hp x hcos, isUnit_iff_ne_zero]
  exact div_ne_zero (pow_ne_zero 2 hthrust)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hp.m_ne_zero) hp.Ix_ne_zero) hp.Iy_ne_zero)

/-- Literal open-loop matrix `[[0, 0], [0, 1]]` from Eq. (42). -/
def literalInternalYawDrift : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
/-- Literal closed-loop matrix `[[0, 0], [-K₂, 1 - K₁]]` from Eq. (42). -/
def literalInternalYawClosedLoop (K1 K2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![-K2, 1 - K1]]
/-- Repaired double-integrator closed-loop matrix `[[0, 1], [-K₂, -K₁]]`. -/
def repairedInternalYawClosedLoop (K1 K2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-K2, -K1]]

/-- **Erratum 6b (literal Eq. 42 internal yaw instability)**: `literalInternalYawClosedLoop` has
eigenvalue `0`, admits nonzero constant solutions, preserves `ζ t 0 = ζ 0 0`, and the unforced
drift admits `t ↦ ![ψ0, 0]`. -/
theorem erratum_internalYawMatrix_not_convergent (K1 K2 : ℝ) :
    ((literalInternalYawClosedLoop K1 K2).map Complex.ofReal).charpoly.eval 0 = 0 ∧
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ v) (literalInternalYawClosedLoop K1 K2 *ᵥ v) t) ∧
      ¬ Filter.Tendsto (fun _ : ℝ ↦ v) Filter.atTop (nhds 0)) ∧
    (∀ ζ : ℝ → Fin 2 → ℝ,
      (∀ t : ℝ, HasDerivAt ζ (literalInternalYawClosedLoop K1 K2 *ᵥ ζ t) t) →
      ζ 0 0 ≠ 0 → (∀ t : ℝ, ζ t 0 = ζ 0 0) ∧ ¬ Filter.Tendsto ζ Filter.atTop (nhds 0)) ∧
    (∀ ψ0 : ℝ, ψ0 ≠ 0 →
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ ![ψ0, 0]) (literalInternalYawDrift *ᵥ ![ψ0, 0]) t) ∧
      ¬ Filter.Tendsto (fun _ : ℝ ↦ ![ψ0, 0]) Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two]
    simp [literalInternalYawClosedLoop, Matrix.trace_fin_two, Matrix.det_fin_two]
  · refine if h : K1 = 1 then ⟨![0, 1], fun hv ↦ by simpa using congrFun hv 1,
        fun t ↦ ?_, fun hlim ↦ ?_⟩
      else ⟨![1 - K1, K2], fun hv ↦ sub_ne_zero.mpr (Ne.symm h) (by simpa using congrFun hv 0),
        fun t ↦ ?_, fun hlim ↦ ?_⟩
    · have hmv : literalInternalYawClosedLoop K1 K2 *ᵥ ![0, 1] = 0 := by
        ext i; fin_cases i <;> simp [literalInternalYawClosedLoop, Matrix.mulVec, dotProduct, h]
      rw [hmv]; exact hasDerivAt_const t _
    · have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (![0, (1 : ℝ)]) 1) Filter.atTop (nhds 1))
        ((continuous_apply 1).continuousAt.tendsto.comp hlim)
      norm_num at h01
    · have hmv : literalInternalYawClosedLoop K1 K2 *ᵥ ![1 - K1, K2] = 0 := by
        ext i; fin_cases i <;>
          simp [literalInternalYawClosedLoop, Matrix.mulVec, dotProduct]; ring
      rw [hmv]; exact hasDerivAt_const t _
    · have h0 : 1 - K1 = 0 := tendsto_nhds_unique
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (![1 - K1, K2]) 0) Filter.atTop (nhds _))
        ((continuous_apply 0).continuousAt.tendsto.comp hlim)
      exact h (sub_eq_zero.mp h0).symm
  · intro ζ hζ h0
    have hconst : ∀ t : ℝ, ζ t 0 = ζ 0 0 := fun t ↦ by
      have hp : ∀ s : ℝ, HasDerivAt (fun u ↦ ζ u 0)
          ((literalInternalYawClosedLoop K1 K2 *ᵥ ζ s) 0) s := fun s ↦
        (ContinuousLinearMap.proj (R := ℝ) 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
          (hζ s)
      exact is_const_of_deriv_eq_zero (fun s ↦ (hp s).differentiableAt) (fun s ↦ by
        rw [(hp s).deriv]; simp [literalInternalYawClosedLoop, Matrix.mulVec, dotProduct]) t 0
    refine ⟨hconst, fun hlim ↦ h0 ?_⟩
    have hlim0 : Filter.Tendsto (fun t ↦ ζ t 0) Filter.atTop (nhds 0) :=
      (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hlim
    rw [show (fun t ↦ ζ t 0) = fun _ ↦ ζ 0 0 from funext hconst] at hlim0
    exact tendsto_nhds_unique tendsto_const_nhds hlim0
  · intro ψ0 hψ0
    refine ⟨fun t ↦ ?_, fun hlim ↦ hψ0 ?_⟩
    · have hmv : literalInternalYawDrift *ᵥ ![ψ0, 0] = 0 := by
        ext i; fin_cases i <;> simp [literalInternalYawDrift, Matrix.mulVec, dotProduct]
      rw [hmv]; exact hasDerivAt_const t _
    · exact tendsto_nhds_unique
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ ψ0) Filter.atTop (nhds ψ0))
        ((continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hlim)

/-- Repaired yaw double integrator `[[0, 1], [-K₂, -K₁]]` is Hurwitz iff `0 < K₁ ∧ 0 < K₂`. -/
theorem isHurwitzStable_repairedInternalYawMatrix_iff (K1 K2 : ℝ) :
    (∀ μ : ℂ,
      ((repairedInternalYawClosedLoop K1 K2).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ↔
      0 < K1 ∧ 0 < K2 := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff]
  simp [repairedInternalYawClosedLoop, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- 3×4 matrix `O₁` from Eq. (48) in inertial coordinates. -/
noncomputable def matrixO1 (φ θ ψ thrust : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  let R := eulerRotMatrix φ θ ψ; let kb := R *ᵥ ![0, 0, 1]
  let cols : Fin 4 → Fin 3 → ℝ := ![kb, (-thrust) • (R *ᵥ ![0, 1, 0]),
    thrust • ((R *ᵥ (fun i ↦ eulerRateMatrix φ θ i 1)) ⨯₃ kb),
    thrust • ((R *ᵥ (fun i ↦ eulerRateMatrix φ θ i 2)) ⨯₃ kb)]
  Matrix.of fun i j ↦ cols j i

/-- 3-vector `O₂` from Eq. (49) in inertial coordinates. -/
noncomputable def vecO2 (φ θ ψ thrust thrustDot : ℝ) (ω : Fin 3 → ℝ) (φ' θ' ψ' : ℝ) :
    Fin 3 → ℝ :=
  let R := eulerRotMatrix φ θ ψ; let kb := R *ᵥ ![0, 0, 1]; let ωi := R *ᵥ ω
  thrust • ((R *ᵥ tildeB2 φ θ φ' θ' ψ') ⨯₃ kb) +
    ωi ⨯₃ (ωi ⨯₃ (thrust • kb)) + (2 * thrustDot) • (ωi ⨯₃ kb)

/-- Literal matrix `O₃ = blockDiag(1, J⁻¹ Γ⁻¹)` from Eq. (51). -/
noncomputable def matrixO3Literal (p : RigidQuadcopter) (φ θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let M := p.inertiaMatrix⁻¹ * eulerRateMatrixInv φ θ
  Matrix.of fun i j ↦ if hi : i = 0 then (if j = 0 then 1 else 0)
    else if hj : j = 0 then 0 else M ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩

/-- Repaired matrix `O₃ = blockDiag(1, Γ⁻¹ J⁻¹)` with `0_{3×1}` bottom-left block. -/
noncomputable def matrixO3Repaired (p : RigidQuadcopter) (φ θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let M := eulerRateMatrixInv φ θ * p.inertiaMatrix⁻¹
  Matrix.of fun i j ↦ if hi : i = 0 then (if j = 0 then 1 else 0)
    else if hj : j = 0 then 0 else M ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩

/-- Literal vector `O₄ = [0, -Γ⁻¹ B̃₂ - J⁻¹ (ω × (J ω))]ᵀ` from Eq. (52). -/
noncomputable def vecO4Literal (p : RigidQuadcopter) (φ θ : ℝ) (ω : Fin 3 → ℝ)
    (φ' θ' ψ' : ℝ) : Fin 4 → ℝ :=
  Fin.cases 0 (-(eulerRateMatrixInv φ θ *ᵥ tildeB2 φ θ φ' θ' ψ') -
    p.inertiaMatrix⁻¹ *ᵥ (ω ⨯₃ (p.inertiaMatrix *ᵥ ω)))

/-- Repaired vector `O₄ = [0, -Γ⁻¹ (B̃₂ + J⁻¹ (ω × (J ω)))]ᵀ`. -/
noncomputable def vecO4Repaired (p : RigidQuadcopter) (φ θ : ℝ) (ω : Fin 3 → ℝ)
    (φ' θ' ψ' : ℝ) : Fin 4 → ℝ :=
  Fin.cases 0 (-(eulerRateMatrixInv φ θ *ᵥ
    (tildeB2 φ θ φ' θ' ψ' + p.inertiaMatrix⁻¹ *ᵥ (ω ⨯₃ (p.inertiaMatrix *ᵥ ω)))))

/-- First three columns of a 3×4 matrix as a 3×3 matrix. -/
def firstThreeCols (M : Matrix (Fin 3) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ M i j.castSucc

@[simp] private lemma finCases_one {α} (a : α) (b : Fin 3 → α) : Fin.cases a b 1 = b 0 := rfl
@[simp] private lemma finCases_two {α} (a : α) (b : Fin 3 → α) : Fin.cases a b 2 = b 1 := rfl
@[simp] private lemma finCases_three {α} (a : α) (b : Fin 3 → α) : Fin.cases a b 3 = b 2 := rfl

private lemma finCases_add {n : ℕ} (a c : ℝ) (b d : Fin n → ℝ) :
    Fin.cases (motive := fun _ ↦ ℝ) a b + Fin.cases (motive := fun _ ↦ ℝ) c d =
      Fin.cases (motive := fun _ ↦ ℝ) (a + c) (b + d) :=
  funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

private lemma matrixO1_mulVec (φ θ ψ thrust v0 : ℝ) (v : Fin 3 → ℝ) :
    matrixO1 φ θ ψ thrust *ᵥ Fin.cases v0 v = eulerRotMatrix φ θ ψ *ᵥ
      (v0 • ![0, 0, 1] + thrust • ((eulerRateMatrix φ θ *ᵥ v) ⨯₃ ![0, 0, 1])) := by
  have hSO := eulerRotMatrix_mem_specialOrthogonalGroup φ θ ψ
  have hv : eulerRateMatrix φ θ *ᵥ v =
      v 0 • ![1, 0, 0] + v 1 • (fun i ↦ eulerRateMatrix φ θ i 1) +
        v 2 • (fun i ↦ eulerRateMatrix φ θ i 2) := by
    ext i; fin_cases i <;> simp only [eulerRateMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · exact (by ring : 1 * v 0 + 0 * v 1 + (-Real.sin θ) * v 2 =
        v 0 * 1 + v 1 * 0 + v 2 * (-Real.sin θ))
    · exact (by ring : 0 * v 0 + Real.cos φ * v 1 + (Real.cos θ * Real.sin φ) * v 2 =
        v 0 * 0 + v 1 * Real.cos φ + v 2 * (Real.cos θ * Real.sin φ))
    · exact (by ring : 0 * v 0 + (-Real.sin φ) * v 1 + (Real.cos φ * Real.cos θ) * v 2 =
        v 0 * 0 + v 1 * (-Real.sin φ) + v 2 * (Real.cos φ * Real.cos θ))
  have hc0 : ![1, 0, (0 : ℝ)] ⨯₃ ![0, 0, 1] = -![0, 1, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  simp only [hv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hc0, smul_neg,
    smul_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg,
    mulVec_crossProduct_of_mem_SO3 hSO]
  ext i
  simp only [matrixO1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, Fin.cases_zero, finCases_one, finCases_two, finCases_three]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma matrixO3Repaired_mulVec (p : RigidQuadcopter) (φ θ u0 : ℝ) (u : Fin 3 → ℝ) :
    matrixO3Repaired p φ θ *ᵥ Fin.cases u0 u =
      Fin.cases u0 (eulerRateMatrixInv φ θ *ᵥ (p.inertiaMatrix⁻¹ *ᵥ u)) := by
  ext i; fin_cases i <;>
    simp [matrixO3Repaired, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.mul_apply, finCases_one, finCases_two, finCases_three]

/-- **Erratum 6c (`O₃` inverse order mismatch)**: on `standardQuadcopter` at
`φ = 0, θ = π / 4`, `matrixO3Literal ≠ matrixO3Repaired` and column 3 of
`matrixO1 * matrixO3Literal` is nonzero, whereas column 3 of `matrixO1 * matrixO3Repaired`
vanishes identically for all parameters, attitudes, and thrust. -/
theorem erratum_O3_order_mismatch :
    matrixO3Literal standardQuadcopter 0 (Real.pi / 4) ≠
      matrixO3Repaired standardQuadcopter 0 (Real.pi / 4) ∧
    (fun i ↦ (matrixO1 0 (Real.pi / 4) 0 1 *
      matrixO3Literal standardQuadcopter 0 (Real.pi / 4)) i 3) ≠ 0 ∧
    (∀ (p : RigidQuadcopter) (φ θ ψ thrust : ℝ) (i : Fin 3),
      (matrixO1 φ θ ψ thrust * matrixO3Repaired p φ θ) i 3 = 0) := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro h; have h13 := congrFun (congrFun h 1) 3
    simp only [matrixO3Literal, matrixO3Repaired, Matrix.of_apply,
      standardQuadcopter.inv_inertiaMatrix isPhysical_standardQuadcopter,
      eulerRateMatrixInv_of_cos_ne_zero hcos, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply] at h13
    norm_num [Real.sin_pi_div_four, Real.cos_pi_div_four, standardQuadcopter] at h13
  · intro h; have h1 := congrFun h 1
    have ho1 : matrixO1 0 (Real.pi / 4) 0 1 1 0 = 0 ∧
        matrixO1 0 (Real.pi / 4) 0 1 1 1 = -1 ∧ matrixO1 0 (Real.pi / 4) 0 1 1 2 = 0 ∧
        matrixO1 0 (Real.pi / 4) 0 1 1 3 = Real.sqrt 2 / 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [matrixO1, eulerRotMatrix, eulerRateMatrix, Matrix.mulVec, dotProduct,
          cross_apply, Real.sin_pi_div_four, Real.cos_pi_div_four]
      linear_combination (Real.sqrt 2 / 4) * hsq
    have ho3 : matrixO3Literal standardQuadcopter 0 (Real.pi / 4) 0 3 = 0 ∧
        matrixO3Literal standardQuadcopter 0 (Real.pi / 4) 1 3 =
          standardQuadcopter.Ix⁻¹ ∧
        matrixO3Literal standardQuadcopter 0 (Real.pi / 4) 2 3 = 0 ∧
        matrixO3Literal standardQuadcopter 0 (Real.pi / 4) 3 3 =
          Real.sqrt 2 * standardQuadcopter.Iz⁻¹ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [matrixO3Literal, standardQuadcopter.inv_inertiaMatrix
          isPhysical_standardQuadcopter, eulerRateMatrixInv_of_cos_ne_zero hcos,
          Matrix.mul_apply, Matrix.diagonal_apply, Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring
    rw [Matrix.mul_apply, Fin.sum_univ_four, ho1.1, ho1.2.1, ho1.2.2.1, ho1.2.2.2,
      ho3.1, ho3.2.1, ho3.2.2.1, ho3.2.2.2] at h1
    simp only [Pi.zero_apply, standardQuadcopter] at h1
    have h1' : -(125000 / 607 : ℝ) + 1 / 2 * (1000000 / 8801) * (Real.sqrt 2 * Real.sqrt 2) =
        0 := by linear_combination h1
    rw [hsq] at h1'; norm_num at h1'
  · intro p φ θ ψ thrust i
    by_cases h0 : Real.cos θ = 0
    · simp [matrixO3Repaired, eulerRateMatrixInv, h0, Matrix.mul_apply]
    · have hvec : (matrixO1 φ θ ψ thrust * matrixO3Repaired p φ θ) *ᵥ Pi.single 3 1 = 0 := by
        have hp3 : (Pi.single 3 (1 : ℝ) : Fin 4 → ℝ) = Fin.cases 0 ![0, 0, 1] := by
          ext j; fin_cases j <;> rfl
        rw [← Matrix.mulVec_mulVec, hp3, matrixO3Repaired_mulVec, matrixO1_mulVec,
          Matrix.mulVec_mulVec, eulerRateMatrix_mul_inv h0, Matrix.one_mulVec]
        have hcol2 : p.inertiaMatrix⁻¹ *ᵥ ![0, 0, 1] = ![0, 0, p.inertiaMatrix⁻¹ 2 2] := by
          ext r; fin_cases r <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, p.inv_inertiaMatrix_col_two]
        have hcr : ![0, 0, p.inertiaMatrix⁻¹ 2 2] ⨯₃ ![0, 0, 1] = 0 := by
          ext r; fin_cases r <;> simp [cross_apply]
        simp [hcol2, hcr]
      simpa [Matrix.mulVec_single_one] using congrFun hvec i

/-- Repaired Eq. (50)/(53) product identity `O₁ O₃_rep`. -/
theorem matrixO1_mul_matrixO3Repaired {p : RigidQuadcopter} (hp : p.IsPhysical)
    (φ θ ψ thrust : ℝ) (hcos : Real.cos θ ≠ 0) :
    matrixO1 φ θ ψ thrust * matrixO3Repaired p φ θ =
      eulerRotMatrix φ θ ψ *
        Matrix.of ![![0, 0, thrust / p.Iy, 0], ![0, -(thrust / p.Ix), 0, 0], ![1, 0, 0, 0]] := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  have hpi : ∀ u0 u,
      (matrixO1 φ θ ψ thrust * matrixO3Repaired p φ θ) *ᵥ Fin.cases u0 u =
      (eulerRotMatrix φ θ ψ * Matrix.of ![![0, 0, thrust / p.Iy, 0],
        ![0, -(thrust / p.Ix), 0, 0], ![1, 0, 0, 0]]) *ᵥ Fin.cases u0 u := fun u0 u ↦ by
    rw [← Matrix.mulVec_mulVec, matrixO3Repaired_mulVec, matrixO1_mulVec, Matrix.mulVec_mulVec,
      eulerRateMatrix_mul_inv hcos, Matrix.one_mulVec, p.inv_inertiaMatrix hp,
      ← Matrix.mulVec_mulVec]
    congr 1; ext r; fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cross_apply, Matrix.diagonal_apply,
        finCases_one, finCases_two] <;> ring
  have hfc : (Pi.single j (1 : ℝ) : Fin 4 → ℝ) =
      Fin.cases ((Pi.single j (1 : ℝ) : Fin 4 → ℝ) 0)
        (fun k ↦ (Pi.single j (1 : ℝ) : Fin 4 → ℝ) k.succ) := by
    ext k; rcases k with ⟨_ | m, hm⟩ <;> rfl
  rw [hfc]; exact hpi _ _

/-- Determinant of the first three columns of `O₁ O₃_rep` equals `thrust ^ 2 / (p.Ix * p.Iy)`. -/
theorem det_firstThreeCols_O1_mul_O3Repaired {p : RigidQuadcopter} (hp : p.IsPhysical)
    (φ θ ψ thrust : ℝ) (hcos : Real.cos θ ≠ 0) :
    (firstThreeCols (matrixO1 φ θ ψ thrust * matrixO3Repaired p φ θ)).det =
      thrust ^ 2 / (p.Ix * p.Iy) := by
  have hcol : firstThreeCols (matrixO1 φ θ ψ thrust * matrixO3Repaired p φ θ) =
      eulerRotMatrix φ θ ψ *
        Matrix.of ![![0, 0, thrust / p.Iy], ![0, -(thrust / p.Ix), 0], ![1, 0, 0]] := by
    rw [firstThreeCols, matrixO1_mul_matrixO3Repaired hp φ θ ψ thrust hcos]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hcol, Matrix.det_mul, det_eulerRotMatrix, one_mul, Matrix.det_fin_three]
  simp; field_simp [hp.Ix_ne_zero, hp.Iy_ne_zero]

/-- First 3 columns of `O₁ O₃_rep` are invertible under `p.IsPhysical`, `cos θ ≠ 0`,
and `thrust ≠ 0`. -/
theorem isUnit_firstThreeCols_O1_mul_O3Repaired {p : RigidQuadcopter} (hp : p.IsPhysical)
    {φ θ ψ thrust : ℝ} (hcos : Real.cos θ ≠ 0) (hthrust : thrust ≠ 0) :
    IsUnit (firstThreeCols (matrixO1 φ θ ψ thrust * matrixO3Repaired p φ θ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_firstThreeCols_O1_mul_O3Repaired hp φ θ ψ thrust hcos,
    isUnit_iff_ne_zero]
  exact div_ne_zero (pow_ne_zero 2 hthrust) (mul_ne_zero hp.Ix_ne_zero hp.Iy_ne_zero)

/-- Algebraic fourth-derivative identity (Eq. 47) expressing snap in terms of `O₁` and `O₂`. -/
theorem accel4_eq_O1_mulVec_add_O2 (φ θ ψ thrust thrust' thrust'' φ' θ' ψ' φ'' θ'' ψ'' : ℝ) :
    let ω := eulerRateMatrix φ θ *ᵥ ![φ', θ', ψ']
    let ω' := eulerRateMatrix φ θ *ᵥ ![φ'', θ'', ψ''] + tildeB2 φ θ φ' θ' ψ'
    eulerRotMatrix φ θ ψ *ᵥ
        (thrust'' • ![0, 0, 1] + thrust • (ω' ⨯₃ ![0, 0, 1]) +
          thrust • (ω ⨯₃ (ω ⨯₃ ![0, 0, 1])) + (2 * thrust') • (ω ⨯₃ ![0, 0, 1])) =
      matrixO1 φ θ ψ thrust *ᵥ ![thrust'', φ'', θ'', ψ''] +
        vecO2 φ θ ψ thrust thrust' ω φ' θ' ψ' := by
  intro ω ω'
  have hSO := eulerRotMatrix_mem_specialOrthogonalGroup φ θ ψ
  rw [show ![thrust'', φ'', θ'', ψ''] = Fin.cases thrust'' ![φ'', θ'', ψ''] from
    funext fun i ↦ by fin_cases i <;> rfl, matrixO1_mulVec]
  dsimp [ω', vecO2]
  simp only [LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply, Matrix.mulVec_add,
    Matrix.mulVec_smul, mulVec_crossProduct_of_mem_SO3 hSO, smul_add]
  abel

/-- Repaired Eq. (51)–(52) relation solving Eq. (38) for `[p'', φ'', θ'', ψ'']ᵀ`. -/
theorem thetaVec_eq_O3Repaired_mulVec_add_O4Repaired {p : RigidQuadcopter} (hp : p.IsPhysical)
    {φ θ φ' θ' ψ' φ'' θ'' ψ'' thrust'' u2 u3 u4 : ℝ} (hcos : Real.cos θ ≠ 0)
    (hu : ![u2, u3, u4] =
      p.inertiaMatrix *ᵥ (eulerRateMatrix φ θ *ᵥ ![φ'', θ'', ψ'']) +
        p.inertiaMatrix *ᵥ tildeB2 φ θ φ' θ' ψ' +
        (eulerRateMatrix φ θ *ᵥ ![φ', θ', ψ']) ⨯₃
          (p.inertiaMatrix *ᵥ (eulerRateMatrix φ θ *ᵥ ![φ', θ', ψ']))) :
    ![thrust'', φ'', θ'', ψ''] =
      matrixO3Repaired p φ θ *ᵥ ![thrust'', u2, u3, u4] +
        vecO4Repaired p φ θ (eulerRateMatrix φ θ *ᵥ ![φ', θ', ψ']) φ' θ' ψ' := by
  rw [show ![thrust'', u2, u3, u4] = Fin.cases thrust'' ![u2, u3, u4] from
      funext fun i ↦ by fin_cases i <;> rfl,
    show ![thrust'', φ'', θ'', ψ''] = Fin.cases thrust'' ![φ'', θ'', ψ''] from
      funext fun i ↦ by fin_cases i <;> rfl, matrixO3Repaired_mulVec]
  unfold vecO4Repaired
  have hJ := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det p.inertiaMatrix).mp (p.isUnit_inertiaMatrix hp))
  have hG : eulerRateMatrixInv φ θ * eulerRateMatrix φ θ = 1 := eulerRateMatrix_inv_mul hcos
  ext i; rcases i with ⟨_ | k, hk⟩
  · simp
  · simp only [Pi.add_apply]
    have hsol : ![φ'', θ'', ψ''] = eulerRateMatrixInv φ θ *ᵥ (p.inertiaMatrix⁻¹ *ᵥ ![u2, u3, u4]) +
        -(eulerRateMatrixInv φ θ *ᵥ (tildeB2 φ θ φ' θ' ψ' +
          p.inertiaMatrix⁻¹ *ᵥ ((eulerRateMatrix φ θ *ᵥ ![φ', θ', ψ']) ⨯₃
            (p.inertiaMatrix *ᵥ (eulerRateMatrix φ θ *ᵥ ![φ', θ', ψ']))))) := by
      rw [hu]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hJ, Matrix.one_mul,
        hG, Matrix.one_mulVec]; abel
    exact congrFun hsol ⟨k, by omega⟩

/-- **Erratum 6d (`O₄` omitted `Γ⁻¹` factor)**: on `standardQuadcopter` at
`φ = π / 2, θ = 0` with `ω = Γ *ᵥ ![1, 1, 0]`, `vecO4Literal ≠ vecO4Repaired`, and substituting
`vecO4Literal` into Eq. (50) fails to recover `[p'', φ'', θ'', ψ'']ᵀ` under Eq. (38). -/
theorem erratum_O4_omitted_inv_gamma :
    let p := standardQuadcopter
    let φ := Real.pi / 2
    let θ : ℝ := 0
    let ω := eulerRateMatrix φ θ *ᵥ ![1, 1, 0]
    let uVec := p.inertiaMatrix *ᵥ tildeB2 φ θ 1 1 0 + ω ⨯₃ (p.inertiaMatrix *ᵥ ω)
    vecO4Literal p φ θ ω 1 1 0 ≠ vecO4Repaired p φ θ ω 1 1 0 ∧
      ![0, 0, 0, 0] ≠ matrixO3Repaired p φ θ *ᵥ ![0, uVec 0, uVec 1, uVec 2] +
        vecO4Literal p φ θ ω 1 1 0 := by
  intro p φ θ ω uVec
  have hcos : Real.cos θ ≠ 0 := by norm_num [θ]
  have hGinv : eulerRateMatrixInv φ θ = Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := by
    rw [eulerRateMatrixInv_of_cos_ne_zero hcos]
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, θ]
  have hω : ω = ![1, 0, -1] := by ext i; fin_cases i <;> simp [ω, eulerRateMatrix, φ, θ]
  have hdiff : vecO4Literal p φ θ ω 1 1 0 2 ≠ vecO4Repaired p φ θ ω 1 1 0 2 := by
    have hcor : (p.inertiaMatrix⁻¹ *ᵥ (ω ⨯₃ (p.inertiaMatrix *ᵥ ω))) =
        ![0, (p.Iz - p.Ix) / p.Iy, 0] := by
      rw [p.inv_inertiaMatrix isPhysical_standardQuadcopter, hω]
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, cross_apply, Matrix.diagonal_apply]
      · simp [Matrix.mulVec, dotProduct, cross_apply, Matrix.diagonal_apply, div_eq_mul_inv]; ring
      · simp [Matrix.mulVec, dotProduct, cross_apply, Matrix.diagonal_apply]
    have hGcor :
        (eulerRateMatrixInv φ θ *ᵥ (p.inertiaMatrix⁻¹ *ᵥ (ω ⨯₃ (p.inertiaMatrix *ᵥ ω)))) 1 =
          0 := by
      rw [hcor, hGinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    intro heq
    have hsub : vecO4Literal p φ θ ω 1 1 0 2 = vecO4Repaired p φ θ ω 1 1 0 2 := heq
    simp only [vecO4Literal, vecO4Repaired, finCases_two, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply, Matrix.mulVec_add, neg_add, hGcor, neg_zero, add_zero] at hsub
    have hcor1 : (p.inertiaMatrix⁻¹ *ᵥ (ω ⨯₃ (p.inertiaMatrix *ᵥ ω))) 1 =
        (p.Iz - p.Ix) / p.Iy := by rw [hcor]; rfl
    rw [hcor1] at hsub
    have hzero : (p.Iz - p.Ix) / p.Iy = 0 := by linarith
    norm_num [p, standardQuadcopter] at hzero
  refine ⟨fun h ↦ hdiff (congrFun h 2), fun heq ↦ hdiff ?_⟩
  have hrep : ![0, 0, 0, (0 : ℝ)] =
      matrixO3Repaired p φ θ *ᵥ ![0, uVec 0, uVec 1, uVec 2] + vecO4Repaired p φ θ ω 1 1 0 := by
    have h0 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    have hu : ![uVec 0, uVec 1, uVec 2] =
        p.inertiaMatrix *ᵥ (eulerRateMatrix φ θ *ᵥ ![0, 0, 0]) +
          p.inertiaMatrix *ᵥ tildeB2 φ θ 1 1 0 + ω ⨯₃ (p.inertiaMatrix *ᵥ ω) := by
      rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add]
      ext i; fin_cases i <;> rfl
    exact thetaVec_eq_O3Repaired_mulVec_add_O4Repaired isPhysical_standardQuadcopter hcos hu
  simpa using congrFun (heq.symm.trans hrep) 2

/-- Repaired Eq. (53) feedback linearization law connecting
`(1 / m) • (O₁ (O₃_rep u + O₄_rep) + O₂)` to `decoupling3x3 *ᵥ [u_p, τ_φ, τ_θ]ᵀ + L_{f̃}^4 q`. -/
theorem feedforward_linearization_eq {p : RigidQuadcopter} (hp : p.IsPhysical)
    (x : Fin 14 → ℝ) (hcos : Real.cos (x 7) ≠ 0) (u : Fin 4 → ℝ) (q : Fin 3) :
    ((1 / p.m) • (matrixO1 (x 6) (x 7) (x 8) (x 12) *ᵥ
        (matrixO3Repaired p (x 6) (x 7) *ᵥ u +
          vecO4Repaired p (x 6) (x 7) ![x 9, x 10, x 11]
            ((eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11]) 0)
            ((eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11]) 1)
            ((eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11]) 2)) +
      vecO2 (x 6) (x 7) (x 8) (x 12) (x 13) ![x 9, x 10, x 11]
        ((eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11]) 0)
        ((eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11]) 1)
        ((eulerRateMatrixInv (x 6) (x 7) *ᵥ ![x 9, x 10, x 11]) 2))) q =
      (decoupling3x3 p x *ᵥ ![u 0, u 1, u 2]) q +
        iteratedLieDeriv (extQuadDrift p) 4 (fun y ↦ y ⟨q.1, by omega⟩) x := by
  have hSO := eulerRotMatrix_mem_specialOrthogonalGroup (x 6) (x 7) (x 8)
  have hu_fc : u = Fin.cases (u 0) ![u 1, u 2, u 3] := by ext i; fin_cases i <;> rfl
  rw [iteratedLieDeriv_extQuadDrift_four p q x hcos, decoupling3x3_eq hp x hcos]
  conv_lhs => rw [hu_fc]
  unfold vecO4Repaired
  rw [matrixO3Repaired_mulVec, finCases_add, add_zero, matrixO1_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    eulerRateMatrix_mul_inv hcos, Matrix.one_mul, Matrix.one_mulVec]
  have hdec : ((eulerRotMatrix (x 6) (x 7) (x 8) * Matrix.of ![![0, 0, x 12 / (p.m * p.Iy)],
      ![0, -(x 12 / (p.m * p.Ix)), 0], ![1 / p.m, 0, 0]]) *ᵥ ![u 0, u 1, u 2]) q =
      (1 / p.m) * (eulerRotMatrix (x 6) (x 7) (x 8) *ᵥ
        (u 0 • ![0, 0, 1] + x 12 • ((p.inertiaMatrix⁻¹ *ᵥ ![u 1, u 2, u 3]) ⨯₃ ![0, 0, 1]))) q := by
    rw [← Matrix.mulVec_mulVec, p.inv_inertiaMatrix hp]
    have hinner : Matrix.of ![![0, 0, x 12 / (p.m * p.Iy)],
        ![0, -(x 12 / (p.m * p.Ix)), 0], ![1 / p.m, 0, 0]] *ᵥ ![u 0, u 1, u 2] =
        (1 / p.m) • (u 0 • ![0, 0, 1] + x 12 • ((Matrix.diagonal ![p.Ix⁻¹, p.Iy⁻¹, p.Iz⁻¹] *ᵥ
          ![u 1, u 2, u 3]) ⨯₃ ![0, 0, 1])) := by
      ext r; fin_cases r <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply,
          Matrix.diagonal_apply] <;> ring
    rw [hinner, Matrix.mulVec_smul]; rfl
  rw [hdec]
  dsimp only [vecO2]
  simp only [LinearMap.map_add, LinearMap.map_neg, LinearMap.map_smul, LinearMap.add_apply,
    LinearMap.neg_apply, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
    mulVec_crossProduct_of_mem_SO3 hSO, smul_add, smul_neg, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul]; ring

end FeedbackLinearization

attribute [nolint defsWithUnderscore] RigidQuadcopter.m RigidQuadcopter.g RigidQuadcopter.l
  RigidQuadcopter.Ix RigidQuadcopter.Iy RigidQuadcopter.Iz RigidQuadcopter.b RigidQuadcopter.k
  RigidQuadcopter.IsPhysical RigidQuadcopter.inertiaMatrix standardQuadcopter hoverRotorSpeedSq
  hoverRotorSpeed rotX rotY rotZ eulerRotMatrix rotorMixingMatrix rotorMixingMatrixInv
  eulerRateMatrix eulerRateMatrixInv tildeB2 mkState12 quadDrift quadControlMat mkState14
  extQuadDrift extQuadControlCol decoupling3x3 literalInternalYawDrift
  literalInternalYawClosedLoop repairedInternalYawClosedLoop matrixO1 vecO2 matrixO3Literal
  matrixO3Repaired vecO4Literal vecO4Repaired firstThreeCols

end Papers.arxiv_2111_05821
