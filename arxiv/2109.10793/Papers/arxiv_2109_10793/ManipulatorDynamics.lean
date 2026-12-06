module

/- Source paper attribution (adapted work):
   Adapted from: Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger,
   "Physics-informed Neural Networks-based Model Predictive Control for Multi-link
   Manipulators", arXiv:2109.10793 (v1), https://arxiv.org/abs/2109.10793.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2109_10793.ControlSystem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Link Manipulator Equations of Motion, Descriptor Reformulation, and Passivity

Mechanical application model from Section 2 (*Problem formulation*, lines 232–258) of
Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger, *Physics-informed Neural
Networks-based Model Predictive Control for Multi-link Manipulators* (`arXiv:2109.10793v1`):

1. **State packing and Euler–Lagrange equations of motion**: state packing
   `packManipState : ℝ² × ℝ² → ℝ⁴` (`manipPos`, `manipVel`), the second-order Euler–Lagrange
   equations `ManipulatorEquation` (`M(q) q̈ + k(q, q̇) = h(q, q̇) + B u`), block-diagonal
   descriptor matrix `descriptorMatrix` and residual `descriptorResidual`, and equivalence with
   `daeResidual` when `M` is nonsingular (`descriptorResidual_eq_zero_iff_daeResidual`).
2. **Concrete 2-DOF serial manipulator (`powerCubeManipulator`) and passivity**: smooth
   positive-definite mass matrix `M(α, β) = [[3 + 2 cos β, 1 + cos β], [1 + cos β, 1]]`,
   centrifugal/Coriolis coupling `k`, gravitational and smooth dissipative forces `h`, input matrix
   `B = I₂`, kinetic energy dissipation (`manipKineticEnergy`), explicit tube bound
   `powerCubeAprioriRadius`, and global constant-control Carathéodory existence on `[0, τ]`
   (`isCaratheodorySolutionOn_powerCubeManipulator_const`).

## Main declarations

- `Papers.arxiv_2109_10793.packManipState`, `Papers.arxiv_2109_10793.manipPos`,
  `Papers.arxiv_2109_10793.manipVel`, `Papers.arxiv_2109_10793.norm_sq_packManipState`.
- `Papers.arxiv_2109_10793.ManipulatorEquation`,
  `Papers.arxiv_2109_10793.ManipulatorEquation.IsNonsingular`,
  `Papers.arxiv_2109_10793.ManipulatorEquation.secondOrderResidual`,
  `Papers.arxiv_2109_10793.ManipulatorEquation.descriptorMatrix`,
  `Papers.arxiv_2109_10793.ManipulatorEquation.descriptorResidual`,
  `Papers.arxiv_2109_10793.ManipulatorEquation.vectorField`,
  `Papers.arxiv_2109_10793.ManipulatorEquation.det_descriptorMatrix`,
  `Papers.arxiv_2109_10793.ManipulatorEquation.descriptorResidual_packManipState_eq_zero_iff`,
  `Papers.arxiv_2109_10793.ManipulatorEquation.descriptorResidual_eq_zero_iff_daeResidual`.
- `Papers.arxiv_2109_10793.powerCubeManipulator`,
  `Papers.arxiv_2109_10793.det_powerCubeManipulator_massMatrix`,
  `Papers.arxiv_2109_10793.one_le_det_powerCubeManipulator_massMatrix`,
  `Papers.arxiv_2109_10793.posDef_powerCubeManipulator_massMatrix`,
  `Papers.arxiv_2109_10793.isNonsingular_powerCubeManipulator`,
  `Papers.arxiv_2109_10793.powerCubeManipulator_vectorField_zero`,
  `Papers.arxiv_2109_10793.contDiff_powerCubeManipulator_vectorField`,
  `Papers.arxiv_2109_10793.manipKineticEnergy`,
  `Papers.arxiv_2109_10793.manipKineticEnergy_nonneg`,
  `Papers.arxiv_2109_10793.powerCubeAprioriRadius`,
  `Papers.arxiv_2109_10793.isCaratheodorySolutionOn_powerCubeManipulator_const`.

## Source correspondence

In `NicKFU21.tex` (`arXiv:2109.10793v1`):
- Section 2 (*Problem formulation*, lines 245–258): `packManipState`, `manipPos`,
  `manipVel`, `ManipulatorEquation`, `ManipulatorEquation.secondOrderResidual`,
  `ManipulatorEquation.descriptorMatrix`, `ManipulatorEquation.descriptorResidual`,
  `ManipulatorEquation.vectorField`,
  `ManipulatorEquation.descriptorResidual_eq_zero_iff_daeResidual`, `powerCubeManipulator`,
  `isCaratheodorySolutionOn_powerCubeManipulator_const`.

## Formalization Notes

- `powerCubeManipulator` instantiates `ManipulatorEquation` with representative synthetic 2-DOF
  planar robot parameters (`NicKFU21.tex` cites external references without tabulating explicit
  numerical PowerCube model coefficients). Energy-based passivity in
  `isCaratheodorySolutionOn_powerCubeManipulator_const` establishes global constant-control
  Carathéodory existence on `[0, τ]` for `powerCubeManipulator`, whose quadratic Coriolis terms are
  only locally Lipschitz in the velocity coordinates.
-/

public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped Matrix NNReal Nat Topology

namespace Papers.arxiv_2109_10793

/-! ### Section 2: Multi-link manipulator equations of motion and first-order reformulation -/

section Manipulator

/-- Packs generalized joint coordinates `q ∈ ℝ²` and velocities `dq ∈ ℝ²` into `[q, dq]ᵀ ∈ ℝ⁴`. -/
@[expose] def packManipState (q dq : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ match i with
    | ⟨0, _⟩ => q.ofLp 0 | ⟨1, _⟩ => q.ofLp 1 | ⟨2, _⟩ => dq.ofLp 0 | ⟨3, _⟩ => dq.ofLp 1

/-- Extracts generalized joint coordinates `q = [x₀, x₁]ᵀ ∈ ℝ²` from `x ∈ ℝ⁴`. -/
@[expose] def manipPos (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => x.ofLp 0 | ⟨1, _⟩ => x.ofLp 1

/-- Extracts generalized joint velocities `dq = [x₂, x₃]ᵀ ∈ ℝ²` from `x ∈ ℝ⁴`. -/
@[expose] def manipVel (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => x.ofLp 2 | ⟨1, _⟩ => x.ofLp 3

@[simp, grind =] theorem manipPos_packManipState (q dq : EuclideanSpace ℝ (Fin 2)) :
    manipPos (packManipState q dq) = q := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem manipVel_packManipState (q dq : EuclideanSpace ℝ (Fin 2)) :
    manipVel (packManipState q dq) = dq := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem packManipState_manipPos_manipVel (x : EuclideanSpace ℝ (Fin 4)) :
    packManipState (manipPos x) (manipVel x) = x := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem packManipState_zero : packManipState 0 0 = 0 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem manipPos_zero : manipPos 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem manipVel_zero : manipVel 0 = 0 := by ext i; fin_cases i <;> rfl
private lemma packManipState_sub (q₁ dq₁ q₂ dq₂ : EuclideanSpace ℝ (Fin 2)) :
    packManipState (q₁ - q₂) (dq₁ - dq₂) = packManipState q₁ dq₁ - packManipState q₂ dq₂ := by
  ext i; fin_cases i <;> rfl

/-- Euclidean norm-squared decomposition `‖[q, dq]ᵀ‖² = ‖q‖² + ‖dq‖²`. -/
theorem norm_sq_packManipState (q dq : EuclideanSpace ℝ (Fin 2)) :
    ‖packManipState q dq‖ ^ 2 = ‖q‖ ^ 2 + ‖dq‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
    Fin.sum_univ_two, packManipState]; ring

/-- Second-order Euler–Lagrange mechanical equation of motion `M(q) q̈ + k(q, q̇) = h(q, q̇) + B u`
for a 2-DOF multi-link manipulator. -/
@[ext]
structure ManipulatorEquation where
  /-- Configuration-dependent mass matrix `M(q) ∈ ℝ^{2×2}`. -/
  massMatrix : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ
  /-- Centrifugal, Coriolis, and gyroscopic force vector `k(q, q̇) ∈ ℝ²`. -/
  coriolisForces : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  /-- Applied gravitational and dissipative force vector `h(q, q̇) ∈ ℝ²`. -/
  appliedForces : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  /-- Joint torque/current input matrix `B ∈ ℝ^{2×2}`. -/
  inputMatrix : Matrix (Fin 2) (Fin 2) ℝ

namespace ManipulatorEquation

/-- Nonsingularity of the configuration-dependent mass matrix `M(q)` for all `q ∈ ℝ²`. -/
@[expose] def IsNonsingular (M : ManipulatorEquation) : Prop :=
  ∀ q : EuclideanSpace ℝ (Fin 2), IsUnit (M.massMatrix q).det

/-- Second-order residual `M(q) q̈ + k(q, q̇) - h(q, q̇) - B u ∈ ℝ²` of the equations of motion. -/
@[expose] def secondOrderResidual (M : ManipulatorEquation)
    (q dq ddq u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((M.massMatrix q).mulVec ddq.ofLp) + M.coriolisForces q dq -
    M.appliedForces q dq - WithLp.toLp 2 (M.inputMatrix.mulVec u.ofLp)

/-- Block-diagonal 4×4 descriptor matrix `diag(I₂, M(q))` of the first-order reformulation. -/
@[expose] def descriptorMatrix (M : ManipulatorEquation) (q : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨2, _⟩, ⟨2, _⟩ => M.massMatrix q 0 0 | ⟨2, _⟩, ⟨3, _⟩ => M.massMatrix q 0 1
    | ⟨3, _⟩, ⟨2, _⟩ => M.massMatrix q 1 0 | ⟨3, _⟩, ⟨3, _⟩ => M.massMatrix q 1 1
    | _, _ => 0

/-- First-order descriptor residual
`diag(I₂, M(q)) dx - [q̇, h(q, q̇) - k(q, q̇)]ᵀ - [0, B u]ᵀ ∈ ℝ⁴`. -/
@[expose] def descriptorResidual (M : ManipulatorEquation)
    (x dx : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  let q := manipPos x; let dq := manipVel x
  WithLp.toLp 2 ((M.descriptorMatrix q).mulVec dx.ofLp) -
    packManipState dq (M.appliedForces q dq - M.coriolisForces q dq) -
    packManipState 0 (WithLp.toLp 2 (M.inputMatrix.mulVec u.ofLp))

/-- Explicit first-order vector field `f([q, q̇], u) = [q̇, M(q)⁻¹ (h(q, q̇) - k(q, q̇) + B u)]ᵀ`.
-/
@[expose] noncomputable def vectorField (M : ManipulatorEquation)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  let q := manipPos x; let dq := manipVel x
  let rhs := M.appliedForces q dq - M.coriolisForces q dq +
    WithLp.toLp 2 (M.inputMatrix.mulVec u.ofLp)
  packManipState dq (WithLp.toLp 2 ((M.massMatrix q)⁻¹.mulVec rhs.ofLp))

/-- The determinant of the 4×4 block-diagonal descriptor matrix `diag(I₂, M(q))` is `det(M(q))`. -/
theorem det_descriptorMatrix (M : ManipulatorEquation) (q : EuclideanSpace ℝ (Fin 2)) :
    (M.descriptorMatrix q).det = (M.massMatrix q).det := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hblock : M.descriptorMatrix q =
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (M.massMatrix q)).submatrix
        e.symm e.symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hblock, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    one_mul]

private lemma descriptorMatrix_mulVec_packManipState (M : ManipulatorEquation)
    (q v w : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 ((M.descriptorMatrix q).mulVec (packManipState v w).ofLp) =
      packManipState v (WithLp.toLp 2 ((M.massMatrix q).mulVec w.ofLp)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, packManipState,
    WithLp.ofLp_toLp]
  fin_cases i
  · change 1 * v.ofLp 0 + 0 * v.ofLp 1 + 0 * w.ofLp 0 + 0 * w.ofLp 1 = v.ofLp 0; ring
  · change 0 * v.ofLp 0 + 1 * v.ofLp 1 + 0 * w.ofLp 0 + 0 * w.ofLp 1 = v.ofLp 1; ring
  · change 0 * v.ofLp 0 + 0 * v.ofLp 1 + M.massMatrix q 0 0 * w.ofLp 0 +
      M.massMatrix q 0 1 * w.ofLp 1 = M.massMatrix q 0 0 * w.ofLp 0 + M.massMatrix q 0 1 * w.ofLp 1
    ring
  · change 0 * v.ofLp 0 + 0 * v.ofLp 1 + M.massMatrix q 1 0 * w.ofLp 0 +
      M.massMatrix q 1 1 * w.ofLp 1 = M.massMatrix q 1 0 * w.ofLp 0 + M.massMatrix q 1 1 * w.ofLp 1
    ring

/-- Vanishing of `M.descriptorResidual` at `x = [q, dq]ᵀ` and `dx = [v, ddq]ᵀ` is equivalent to
`v = dq` together with `M.secondOrderResidual q dq ddq u = 0`. -/
theorem descriptorResidual_packManipState_eq_zero_iff (M : ManipulatorEquation)
    (q dq v ddq u : EuclideanSpace ℝ (Fin 2)) :
    M.descriptorResidual (packManipState q dq) (packManipState v ddq) u = 0 ↔
      v = dq ∧ M.secondOrderResidual q dq ddq u = 0 := by
  have hdesc : M.descriptorResidual (packManipState q dq) (packManipState v ddq) u =
      packManipState (v - dq) (M.secondOrderResidual q dq ddq u) := by
    simp only [descriptorResidual, manipPos_packManipState, manipVel_packManipState,
      descriptorMatrix_mulVec_packManipState, ← packManipState_sub, secondOrderResidual]
    congr 1 <;> ext i <;> fin_cases i <;> simp <;> ring
  rw [hdesc]; refine ⟨fun h ↦ ⟨sub_eq_zero.mp (by simpa using congrArg manipPos h),
    by simpa using congrArg manipVel h⟩,
    fun ⟨hv, hsec⟩ ↦ by rw [hv, sub_self, hsec, packManipState_zero]⟩

/-- When `M.IsNonsingular` holds, `M.descriptorResidual x dx u = 0` is equivalent to the explicit
DAE equation `daeResidual M.vectorField x dx u = 0`. -/
theorem descriptorResidual_eq_zero_iff_daeResidual {M : ManipulatorEquation} (hM : M.IsNonsingular)
    (x dx : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    M.descriptorResidual x dx u = 0 ↔ daeResidual M.vectorField x dx u = 0 := by
  set q := manipPos x; set dq := manipVel x; set v := manipPos dx; set ddq := manipVel dx
  rw [(packManipState_manipPos_manipVel x).symm, (packManipState_manipPos_manipVel dx).symm,
    descriptorResidual_packManipState_eq_zero_iff, daeResidual_eq_zero_iff]
  simp only [vectorField, manipPos_packManipState, manipVel_packManipState]
  set rhs := M.appliedForces q dq - M.coriolisForces q dq +
    WithLp.toLp 2 (M.inputMatrix.mulVec u.ofLp)
  have hpack_eq : packManipState v ddq =
      packManipState dq (WithLp.toLp 2 ((M.massMatrix q)⁻¹.mulVec rhs.ofLp)) ↔
      v = dq ∧ ddq = WithLp.toLp 2 ((M.massMatrix q)⁻¹.mulVec rhs.ofLp) :=
    ⟨fun h ↦ ⟨by simpa using congrArg manipPos h, by simpa using congrArg manipVel h⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  rw [hpack_eq]; refine and_congr_right fun _ ↦ ?_
  have hsub : M.secondOrderResidual q dq ddq u =
      WithLp.toLp 2 ((M.massMatrix q).mulVec ddq.ofLp) - rhs := by
    ext i; fin_cases i <;> simp [secondOrderResidual, rhs] <;> ring
  rw [hsub, sub_eq_zero]
  refine ⟨fun hmul ↦ WithLp.ofLp_injective 2 ?_, fun hddq ↦ WithLp.ofLp_injective 2 ?_⟩
  · change ddq.ofLp = (M.massMatrix q)⁻¹.mulVec rhs.ofLp
    rw [← congrArg WithLp.ofLp hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (hM q), Matrix.one_mulVec]
  · change (M.massMatrix q).mulVec ddq.ofLp = rhs.ofLp
    rw [congrArg WithLp.ofLp hddq, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (hM q), Matrix.one_mulVec]

end ManipulatorEquation

/-! #### Concrete 2-DOF serial manipulator (`powerCubeManipulator`) -/

/-- Concrete smooth, positive-definite 2-DOF planar serial robot equation of motion with mass
matrix `M(α, β) = [[3 + 2 cos β, 1 + cos β], [1 + cos β, 1]]`, centrifugal/Coriolis forces
`k(q, q̇) = [-sin β · β̇ (2 α̇ + β̇), sin β · α̇²]ᵀ`, gravitational plus smooth `tanh`/viscous joint
friction forces `h`, and identity input matrix `B = I₂`. -/
@[expose] noncomputable def powerCubeManipulator : ManipulatorEquation where
  massMatrix q := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 3 + 2 * Real.cos (q.ofLp 1) | ⟨0, _⟩, ⟨1, _⟩ => 1 + Real.cos (q.ofLp 1)
    | ⟨1, _⟩, ⟨0, _⟩ => 1 + Real.cos (q.ofLp 1)     | ⟨1, _⟩, ⟨1, _⟩ => 1
  coriolisForces q dq := WithLp.toLp 2 fun i : Fin 2 ↦ match i with
    | ⟨0, _⟩ => -Real.sin (q.ofLp 1) * dq.ofLp 1 * (2 * dq.ofLp 0 + dq.ofLp 1)
    | ⟨1, _⟩ => Real.sin (q.ofLp 1) * (dq.ofLp 0) ^ 2
  appliedForces q dq := WithLp.toLp 2 fun i : Fin 2 ↦ match i with
    | ⟨0, _⟩ => -2 * Real.sin (q.ofLp 0) - Real.sin (q.ofLp 0 + q.ofLp 1) -
        (1 / 5) * dq.ofLp 0 - (1 / 10) * Real.tanh (dq.ofLp 0)
    | ⟨1, _⟩ => -Real.sin (q.ofLp 0 + q.ofLp 1) - (1 / 5) * dq.ofLp 1 -
        (1 / 10) * Real.tanh (dq.ofLp 1)
  inputMatrix := 1

/-- Exact determinant formula `det M(q) = 2 - cos² β` for `powerCubeManipulator`. -/
theorem det_powerCubeManipulator_massMatrix (q : EuclideanSpace ℝ (Fin 2)) :
    (powerCubeManipulator.massMatrix q).det = 2 - Real.cos (q.ofLp 1) ^ 2 := by
  rw [Matrix.det_fin_two]; dsimp [powerCubeManipulator]; ring

/-- Uniform positive lower bound `1 ≤ det M(q)` for `powerCubeManipulator`. -/
theorem one_le_det_powerCubeManipulator_massMatrix (q : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ (powerCubeManipulator.massMatrix q).det := by
  rw [det_powerCubeManipulator_massMatrix]; linarith [Real.cos_sq_le_one (q.ofLp 1)]

/-- Every configuration mass matrix `powerCubeManipulator.massMatrix q` is positive definite. -/
theorem posDef_powerCubeManipulator_massMatrix (q : EuclideanSpace ℝ (Fin 2)) :
    (powerCubeManipulator.massMatrix q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [show star x ⬝ᵥ (powerCubeManipulator.massMatrix q) *ᵥ x =
        x 0 ^ 2 + (1 - Real.cos (q.ofLp 1) ^ 2) * x 0 ^ 2 +
          (Real.cos (q.ofLp 1) * x 0 + (x 0 + x 1)) ^ 2 by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, powerCubeManipulator,
        Matrix.of_apply]; ring]
    have hmid := mul_nonneg (sub_nonneg.2 (Real.cos_sq_le_one (q.ofLp 1))) (sq_nonneg (x 0))
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
      simp only [hx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      exact sq_pos_of_ne_zero hx1
    · linarith [sq_pos_of_ne_zero hx0, sq_nonneg (Real.cos (q.ofLp 1) * x 0 + (x 0 + x 1))]

/-- `powerCubeManipulator` has a nonsingular mass matrix at every joint configuration. -/
theorem isNonsingular_powerCubeManipulator : powerCubeManipulator.IsNonsingular := fun q ↦
  isUnit_iff_ne_zero.mpr (zero_lt_one.trans_le (one_le_det_powerCubeManipulator_massMatrix q)).ne'

/-- The upright equilibrium `(x = 0, u = 0)` is a rest point of `powerCubeManipulator.vectorField`.
-/
@[simp, grind =]
theorem powerCubeManipulator_vectorField_zero : powerCubeManipulator.vectorField 0 0 = 0 := by
  have hforces : powerCubeManipulator.appliedForces 0 0 - powerCubeManipulator.coriolisForces 0 0 +
      WithLp.toLp 2 (powerCubeManipulator.inputMatrix.mulVec (0 : EuclideanSpace ℝ (Fin 2)).ofLp)
        = 0 := by ext i; fin_cases i <;> simp [powerCubeManipulator]
  dsimp only [ManipulatorEquation.vectorField]; rw [manipPos_zero, manipVel_zero, hforces]; simp

private lemma contDiff_tanh_real : ContDiff ℝ ⊤ Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun s ↦ (Real.cosh_pos s).ne'

/-- Joint `ContDiff ℝ k` regularity of `uncurry powerCubeManipulator.vectorField` on `ℝ⁴ × ℝ²` for
every regularity order `k : WithTop ℕ∞` (including `C^∞` and `C^ω`). -/
theorem contDiff_powerCubeManipulator_vectorField {k : WithTop ℕ∞} :
    ContDiff ℝ k (uncurry powerCubeManipulator.vectorField) := by
  suffices htop : ContDiff ℝ ⊤ (uncurry powerCubeManipulator.vectorField) from htop.of_le le_top
  have hc (i : Fin 4) :
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.1.ofLp i) :=
    (contDiff_piLp_apply (p := 2) (i := i)).comp contDiff_fst
  have huc (j : Fin 2) :
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp j) :=
    (contDiff_piLp_apply (p := 2) (i := j)).comp contDiff_snd
  let α := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.1.ofLp 0
  let β := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.1.ofLp 1
  let dα := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.1.ofLp 2
  let dβ := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.1.ofLp 3
  let u₀ := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp 0
  let u₁ := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp 1
  have hα : ContDiff ℝ ⊤ α := hc 0; have hβ : ContDiff ℝ ⊤ β := hc 1
  have hdα : ContDiff ℝ ⊤ dα := hc 2; have hdβ : ContDiff ℝ ⊤ dβ := hc 3
  have hu₀ : ContDiff ℝ ⊤ u₀ := huc 0; have hu₁ : ContDiff ℝ ⊤ u₁ := huc 1
  let detF := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ 2 - Real.cos (β p) ^ 2
  have hdet : ContDiff ℝ ⊤ detF := contDiff_const.sub ((Real.contDiff_cos.comp hβ).pow 2)
  have hdet_ne : ∀ p, detF p ≠ 0 := fun p ↦ by linarith [Real.cos_sq_le_one (β p)]
  let r₀ := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
    (-2 * Real.sin (α p) - Real.sin (α p + β p) - (1 / 5) * dα p - (1 / 10) * Real.tanh (dα p)) -
      (-Real.sin (β p) * dβ p * (2 * dα p + dβ p)) + u₀ p
  let r₁ := fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
    (-Real.sin (α p + β p) - (1 / 5) * dβ p - (1 / 10) * Real.tanh (dβ p)) -
      (Real.sin (β p) * dα p ^ 2) + u₁ p
  have hr₀ : ContDiff ℝ ⊤ r₀ :=
    (((((contDiff_const.mul (Real.contDiff_sin.comp hα)).sub (Real.contDiff_sin.comp
      (hα.add hβ))).sub (contDiff_const.mul hdα)).sub (contDiff_const.mul
      (contDiff_tanh_real.comp hdα))).sub (((Real.contDiff_sin.comp hβ).neg.mul hdβ).mul
      ((contDiff_const.mul hdα).add hdβ))).add hu₀
  have hr₁ : ContDiff ℝ ⊤ r₁ :=
    ((((Real.contDiff_sin.comp (hα.add hβ)).neg.sub (contDiff_const.mul hdβ)).sub
      (contDiff_const.mul (contDiff_tanh_real.comp hdβ))).sub
      ((Real.contDiff_sin.comp hβ).mul (hdα.pow 2))).add hu₁
  have hinv_eq : ∀ p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2),
      let q := manipPos p.1; let dq := manipVel p.1
      let rhs := powerCubeManipulator.appliedForces q dq -
        powerCubeManipulator.coriolisForces q dq +
        WithLp.toLp 2 (powerCubeManipulator.inputMatrix.mulVec p.2.ofLp)
      (powerCubeManipulator.massMatrix q)⁻¹.mulVec rhs.ofLp = fun j : Fin 2 ↦ match j with
        | ⟨0, _⟩ => (1 * r₀ p - (1 + Real.cos (β p)) * r₁ p) / detF p
        | ⟨1, _⟩ => (-(1 + Real.cos (β p)) * r₀ p + (3 + 2 * Real.cos (β p)) * r₁ p) / detF p := by
    intro p; dsimp only; set q := manipPos p.1
    have hq0 : q.ofLp 0 = α p := rfl; have hq1 : q.ofLp 1 = β p := rfl
    let w : Fin 2 → ℝ := fun j ↦ match j with
      | ⟨0, _⟩ => (1 * r₀ p - (1 + Real.cos (β p)) * r₁ p) / detF p
      | ⟨1, _⟩ => (-(1 + Real.cos (β p)) * r₀ p + (3 + 2 * Real.cos (β p)) * r₁ p) / detF p
    set rhs := powerCubeManipulator.appliedForces q (manipVel p.1) -
      powerCubeManipulator.coriolisForces q (manipVel p.1) +
      WithLp.toLp 2 (powerCubeManipulator.inputMatrix.mulVec p.2.ofLp)
    have hMw : (powerCubeManipulator.massMatrix q).mulVec w = rhs.ofLp := by
      have hne : 2 - Real.cos (β p) ^ 2 ≠ 0 := hdet_ne p
      ext j; fin_cases j <;>
        (dsimp [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]
         dsimp [powerCubeManipulator, w, detF, rhs, manipVel, dα, dβ, u₀, u₁, r₀, r₁]
         rw [hq0, hq1]; simp only [Matrix.one_mulVec]; field_simp [hne]; ring)
    rw [← hMw, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isNonsingular_powerCubeManipulator q), Matrix.one_mulVec]
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact hdα
  · exact hdβ
  · change ContDiff ℝ ⊤ (fun p ↦ (uncurry powerCubeManipulator.vectorField p).ofLp 2)
    rw [show (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
        (uncurry powerCubeManipulator.vectorField p).ofLp 2) =
        fun p ↦ (1 * r₀ p - (1 + Real.cos (β p)) * r₁ p) / detF p from funext fun p ↦ by
      simpa [uncurry, ManipulatorEquation.vectorField, packManipState] using congrFun (hinv_eq p) 0]
    exact ((contDiff_const.mul hr₀).sub
      ((contDiff_const.add (Real.contDiff_cos.comp hβ)).mul hr₁)).div hdet hdet_ne
  · change ContDiff ℝ ⊤ (fun p ↦ (uncurry powerCubeManipulator.vectorField p).ofLp 3)
    rw [show (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦
        (uncurry powerCubeManipulator.vectorField p).ofLp 3) =
        fun p ↦ (-(1 + Real.cos (β p)) * r₀ p + (3 + 2 * Real.cos (β p)) * r₁ p) / detF p from
      funext fun p ↦ by
        simpa [uncurry, ManipulatorEquation.vectorField, packManipState] using
          congrFun (hinv_eq p) 1]
    exact (((contDiff_const.add (Real.contDiff_cos.comp hβ)).neg.mul hr₀).add
      ((contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp hβ))).mul hr₁)).div
      hdet hdet_ne

/-- Configuration-dependent kinetic energy `½ q̇ᵀ M(q) q̇` of `powerCubeManipulator`. -/
@[expose] noncomputable def manipKineticEnergy (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 / 2) * dotProduct (manipVel x).ofLp
    ((powerCubeManipulator.massMatrix (manipPos x)).mulVec (manipVel x).ofLp)

theorem manipKineticEnergy_def (x : EuclideanSpace ℝ (Fin 4)) :
    manipKineticEnergy x = (1 / 2) * dotProduct (manipVel x).ofLp
      ((powerCubeManipulator.massMatrix (manipPos x)).mulVec (manipVel x).ofLp) := rfl

/-- `manipKineticEnergy` is nonnegative at every state `x ∈ ℝ⁴`. -/
theorem manipKineticEnergy_nonneg (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ manipKineticEnergy x :=
  mul_nonneg (by norm_num)
    ((posDef_powerCubeManipulator_massMatrix (manipPos x)).posSemidef.dotProduct_mulVec_nonneg _)

/-- Explicit a priori Euclidean norm bound for constant-control trajectories of
`powerCubeManipulator.vectorField` on `[0, τ]` starting in `Metric.closedBall 0 Rx` with control in
`Metric.closedBall 0 Ru`. -/
@[expose] noncomputable def powerCubeAprioriRadius (Rx Ru τ : ℝ) : ℝ :=
  2 * Rx + (2 * τ + 1) * Real.sqrt (18 * (4 * Rx ^ 2 + 3 * (4 + Ru) ^ 2 * τ))

theorem powerCubeAprioriRadius_def (Rx Ru τ : ℝ) :
    powerCubeAprioriRadius Rx Ru τ =
      2 * Rx + (2 * τ + 1) * Real.sqrt (18 * (4 * Rx ^ 2 + 3 * (4 + Ru) ^ 2 * τ)) := rfl

private def euclidCoordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

private lemma manipKineticEnergy_eq (x : EuclideanSpace ℝ (Fin 4)) :
    manipKineticEnergy x = (1 / 2) * ((3 + 2 * Real.cos (x.ofLp 1)) * (x.ofLp 2) ^ 2 +
      2 * (1 + Real.cos (x.ofLp 1)) * (x.ofLp 2) * (x.ofLp 3) + (x.ofLp 3) ^ 2) := by
  simp only [manipKineticEnergy, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    powerCubeManipulator, Matrix.of_apply, manipPos, manipVel]; ring

private lemma vel_sq_le_manipKineticEnergy (x : EuclideanSpace ℝ (Fin 4)) :
    (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 ≤ 18 * manipKineticEnergy x := by
  rw [manipKineticEnergy_eq]; set c := Real.cos (x.ofLp 1); set a := x.ofLp 2; set b := x.ofLp 3
  have hident : 18 * ((1 / 2) * ((3 + 2 * c) * a ^ 2 + 2 * (1 + c) * a * b + b ^ 2)) -
      (a ^ 2 + b ^ 2) =
      8 * (b + (9 / 8) * (1 + c) * a) ^ 2 + ((127 - 18 * c - 81 * c ^ 2) / 8) * a ^ 2 := by ring
  have hc_pos : 0 ≤ (127 - 18 * c - 81 * c ^ 2) / 8 := by
    have hcs := Real.cos_sq_le_one (x.ofLp 1)
    linarith [Real.neg_one_le_cos (x.ofLp 1), Real.cos_le_one (x.ofLp 1)]
  linarith [sq_nonneg (b + (9 / 8) * (1 + c) * a), mul_nonneg hc_pos (sq_nonneg a)]

private lemma manipKineticEnergy_le_mul_norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    manipKineticEnergy x ≤ 4 * ‖x‖ ^ 2 := by
  rw [manipKineticEnergy_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  set c := Real.cos (x.ofLp 1); set a := x.ofLp 2; set b := x.ofLp 3
  have hident : 4 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + a ^ 2 + b ^ 2) -
      (1 / 2) * ((3 + 2 * c) * a ^ 2 + 2 * (1 + c) * a * b + b ^ 2) = 4 * (x.ofLp 0) ^ 2 +
        4 * (x.ofLp 1) ^ 2 + (7 / 2) * (b - ((1 + c) / 7) * a) ^ 2 +
        ((34 - 16 * c - c ^ 2) / 14) * a ^ 2 := by ring
  have hc_pos : 0 ≤ (34 - 16 * c - c ^ 2) / 14 := by
    have hcs := Real.cos_sq_le_one (x.ofLp 1)
    linarith [Real.neg_one_le_cos (x.ofLp 1), Real.cos_le_one (x.ofLp 1)]
  linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1),
    sq_nonneg (b - ((1 + c) / 7) * a), mul_nonneg hc_pos (sq_nonneg a)]

private lemma abs_tanh_le_one (s : ℝ) : |Real.tanh s| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos s),
    div_le_one (Real.cosh_pos s), ← sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos s).le, sq_abs]
  linarith [Real.cosh_sq_sub_sinh_sq s]

private lemma hasDerivAt_manipKineticEnergy_le {y : ℝ → EuclideanSpace ℝ (Fin 4)}
    {u : EuclideanSpace ℝ (Fin 2)} {t Ru : ℝ} (hRu : 0 ≤ Ru) (hu : ‖u‖ ≤ Ru)
    (hy : HasDerivAt y (powerCubeManipulator.vectorField (y t) u) t) :
    ∃ dE : ℝ, HasDerivAt (fun s ↦ manipKineticEnergy (y s)) dE t ∧ dE ≤ 3 * (4 + Ru) ^ 2 := by
  set dy := powerCubeManipulator.vectorField (y t) u
  have hc (i : Fin 4) : HasDerivAt (fun s ↦ (y s).ofLp i) (dy.ofLp i) t :=
    (euclidCoordCLM i).hasFDerivAt.comp_hasDerivAt t hy
  have hcos : HasDerivAt (fun s ↦ Real.cos ((y s).ofLp 1))
      (-Real.sin ((y t).ofLp 1) * dy.ofLp 1) t := (Real.hasDerivAt_cos _).comp t (hc 1)
  have hd_raw := (((hasDerivAt_const t (3 : ℝ)).add (hcos.const_mul 2)).mul ((hc 2).pow 2)
    |>.add ((((hasDerivAt_const t (1 : ℝ)).add hcos).const_mul 2).mul (hc 2) |>.mul (hc 3))
    |>.add ((hc 3).pow 2)).const_mul (1 / 2)
  refine ⟨_, hd_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_), ?_⟩
  · dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; exact manipKineticEnergy_eq (y s)
  · dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    have hdy1 : dy.ofLp 1 = (y t).ofLp 3 := rfl
    set q := manipPos (y t); set dq := manipVel (y t)
    set rhs := powerCubeManipulator.appliedForces q dq - powerCubeManipulator.coriolisForces q dq +
      WithLp.toLp 2 (powerCubeManipulator.inputMatrix.mulVec u.ofLp)
    have hacc : (fun j : Fin 2 ↦ match j with | ⟨0, _⟩ => dy.ofLp 2 | ⟨1, _⟩ => dy.ofLp 3) =
        (powerCubeManipulator.massMatrix q)⁻¹.mulVec rhs.ofLp := by ext j; fin_cases j <;> rfl
    have hM_mul : (powerCubeManipulator.massMatrix q).mulVec
        (fun j : Fin 2 ↦ match j with | ⟨0, _⟩ => dy.ofLp 2 | ⟨1, _⟩ => dy.ofLp 3) = rhs.ofLp := by
      rw [hacc, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isNonsingular_powerCubeManipulator q), Matrix.one_mulVec]
    have hrow0 := congrFun hM_mul 0; have hrow1 := congrFun hM_mul 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, powerCubeManipulator, Matrix.of_apply,
      rhs, q, dq, manipPos, manipVel, Matrix.one_mulVec, WithLp.ofLp_add, WithLp.ofLp_sub,
      Pi.add_apply, Pi.sub_apply] at hrow0 hrow1
    set B₀ := -2 * Real.sin ((y t).ofLp 0) - Real.sin ((y t).ofLp 0 + (y t).ofLp 1) -
      (1 / 10) * Real.tanh ((y t).ofLp 2) + u.ofLp 0
    set B₁ := -Real.sin ((y t).ofLp 0 + (y t).ofLp 1) -
      (1 / 10) * Real.tanh ((y t).ofLp 3) + u.ofLp 1
    have hval_eq :
        (1 / 2) * (((0 + 2 * (-Real.sin ((y t).ofLp 1) * dy.ofLp 1)) * ((y t).ofLp 2) ^ 2 +
          (3 + 2 * Real.cos ((y t).ofLp 1)) * ((2 : ℕ) * (y t).ofLp 2 ^ (2 - 1) * dy.ofLp 2)) +
          ((2 * (0 + (-Real.sin ((y t).ofLp 1) * dy.ofLp 1)) * (y t).ofLp 2 +
            2 * (1 + Real.cos ((y t).ofLp 1)) * dy.ofLp 2) * (y t).ofLp 3 +
            2 * (1 + Real.cos ((y t).ofLp 1)) * (y t).ofLp 2 * dy.ofLp 3) +
          (2 : ℕ) * (y t).ofLp 3 ^ (2 - 1) * dy.ofLp 3) =
        (5 / 4) * B₀ ^ 2 + (5 / 4) * B₁ ^ 2 - (1 / 5) * ((y t).ofLp 2 - (5 / 2) * B₀) ^ 2 -
          (1 / 5) * ((y t).ofLp 3 - (5 / 2) * B₁) ^ 2 := by
      push_cast; rw [hdy1]; dsimp only [B₀, B₁]
      linear_combination (y t).ofLp 2 * hrow0 + (y t).ofLp 3 * hrow1
    rw [hval_eq]
    have hu0 := ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le u 0)).trans hu
    have hu1 := ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le u 1)).trans hu
    have h1 := Real.abs_sin_le_one ((y t).ofLp 0)
    have h2 := Real.abs_sin_le_one ((y t).ofLp 0 + (y t).ofLp 1)
    have h3 := abs_tanh_le_one ((y t).ofLp 2); have h4 := abs_tanh_le_one ((y t).ofLp 3)
    rw [abs_le] at h1 h2 h3 h4 hu0 hu1
    have hB0 : B₀ ^ 2 ≤ (4 + Ru) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (a := 4 + Ru) (by linarith), abs_le]
      constructor <;> dsimp only [B₀] <;> linarith
    have hB1 : B₁ ^ 2 ≤ (4 + Ru) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (a := 4 + Ru) (by linarith), abs_le]
      constructor <;> dsimp only [B₁] <;> linarith
    linarith [sq_nonneg ((y t).ofLp 2 - (5 / 2) * B₀), sq_nonneg ((y t).ofLp 3 - (5 / 2) * B₁),
      sq_nonneg (4 + Ru)]

private lemma hasDerivAt_of_isCaratheodorySolutionOn_const
    {y : ℝ → EuclideanSpace ℝ (Fin 4)} {u₀ : EuclideanSpace ℝ (Fin 2)} {t₀ T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} (ht₀ : t₀ ≤ T)
    (hy : IsCaratheodorySolutionOn powerCubeManipulator.vectorField (fun _ ↦ u₀) t₀ T x₀ y) :
    ∀ t ∈ Ioo t₀ T, HasDerivAt y (powerCubeManipulator.vectorField (y t) u₀) t := fun t ht ↦ by
  have hf_cont : Continuous (fun z ↦ powerCubeManipulator.vectorField z u₀) :=
    (contDiff_powerCubeManipulator_vectorField (k := 0)).continuous.comp
      (continuous_id.prodMk continuous_const)
  let yMap : C(Icc t₀ T, EuclideanSpace ℝ (Fin 4)) := ⟨(Icc t₀ T).domRestrict y, hy.1.domRestrict⟩
  let yExt : ℝ → EuclideanSpace ℝ (Fin 4) := IccExtend ht₀ yMap
  have hfExt : Continuous (fun s ↦ powerCubeManipulator.vectorField (yExt s) u₀) :=
    hf_cont.comp yMap.continuous.Icc_extend'
  have hprim :
      HasDerivAt (fun s ↦ x₀ + ∫ ξ in t₀..s, powerCubeManipulator.vectorField (yExt ξ) u₀)
        (powerCubeManipulator.vectorField (yExt t) u₀) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hfExt.intervalIntegrable t₀ t)
      hfExt.aestronglyMeasurable.stronglyMeasurableAtFilter hfExt.continuousAt).const_add x₀
  rw [show yExt t = y t from IccExtend_of_mem ht₀ _ (Ioo_subset_Icc_self ht)] at hprim
  refine hprim.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ ?_)
  rw [hy.2.2 s hs]; congr 1; refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hs.1] at hξ
  rw [show yExt ξ = y ξ from IccExtend_of_mem ht₀ _ ⟨hξ.1, hξ.2.trans hs.2⟩]

private lemma norm_le_powerCubeAprioriRadius_of_caratheodory
    {y : ℝ → EuclideanSpace ℝ (Fin 4)} {x₀ : EuclideanSpace ℝ (Fin 4)}
    {u : EuclideanSpace ℝ (Fin 2)} {r τ Rx Ru : ℝ}
    (hr : 0 ≤ r) (hrτ : r ≤ τ) (hRx : 0 ≤ Rx) (hRu : 0 ≤ Ru) (hx₀ : ‖x₀‖ ≤ Rx) (hu : ‖u‖ ≤ Ru)
    (hy : IsCaratheodorySolutionOn powerCubeManipulator.vectorField (fun _ ↦ u) 0 r x₀ y) :
    ∀ t ∈ Icc 0 r, ‖y t‖ ≤ powerCubeAprioriRadius Rx Ru τ := by
  have hτ_nn : 0 ≤ τ := hr.trans hrτ; have hy0 : y 0 = x₀ := hy.init hr
  have hy_deriv := hasDerivAt_of_isCaratheodorySolutionOn_const hr hy
  have hE_cont : Continuous manipKineticEnergy := by
    have hp (i : Fin 4) : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp i) :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    have hc := Real.continuous_cos.comp (hp 1); rw [funext manipKineticEnergy_eq]
    exact (((continuous_const.add (continuous_const.mul hc)).mul ((hp 2).pow 2)).add
      (((continuous_const.mul (continuous_const.add hc)).mul (hp 2)).mul (hp 3))).add
      ((hp 3).pow 2) |>.const_mul (1 / 2)
  have hE_le : ∀ t ∈ Icc 0 r, manipKineticEnergy (y t) ≤ 4 * Rx ^ 2 + 3 * (4 + Ru) ^ 2 * τ := by
    intro t ht
    have hE0 : manipKineticEnergy x₀ ≤ 4 * Rx ^ 2 := (manipKineticEnergy_le_mul_norm_sq x₀).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg x₀]) hx₀) (by norm_num))
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hy0]; linarith [mul_nonneg (show 0 ≤ 3 * (4 + Ru) ^ 2 by positivity) hτ_nn]
    · choose dE hdE hdE_le using fun s (hs : s ∈ Ioo 0 t) ↦
        hasDerivAt_manipKineticEnergy_le hRu hu (hy_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      let f' : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioo 0 t then dE s hs else 0
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ manipKineticEnergy (y s)) f'
        ht_pos (hE_cont.comp_continuousOn (hy.1.mono (Icc_subset_Icc_right ht.2)))
        (fun s hs ↦ by simp only [f', hs, ↓reduceDIte]; exact hdE s hs)
      have hc_le : f' c ≤ 3 * (4 + Ru) ^ 2 := by simp only [f', hc, ↓reduceDIte]; exact hdE_le c hc
      rw [sub_zero] at hc_eq; have hslope := (div_le_iff₀ ht_pos).mp (hc_eq.symm.trans_le hc_le)
      rw [hy0] at hslope; have htτ : t ≤ τ := ht.2.trans hrτ; nlinarith [sq_nonneg (4 + Ru)]
  let V : ℝ := Real.sqrt (18 * (4 * Rx ^ 2 + 3 * (4 + Ru) ^ 2 * τ))
  have hV_nn : 0 ≤ V := Real.sqrt_nonneg _
  have hvel_sq : ∀ s ∈ Icc 0 r, ((y s).ofLp 2) ^ 2 + ((y s).ofLp 3) ^ 2 ≤ V ^ 2 := fun s hs ↦ by
    rw [Real.sq_sqrt (by positivity)]
    exact (vel_sq_le_manipKineticEnergy (y s)).trans (by linarith [hE_le s hs])
  have hpos_coord (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 r) :
      |(y t).ofLp ⟨i.1, by omega⟩| ≤ Rx + V * τ := by
    let idx : Fin 4 := ⟨i.1, by omega⟩; let vidx : Fin 4 := ⟨i.1 + 2, by omega⟩
    have h0_le : |(y 0).ofLp idx| ≤ Rx := by
      rw [hy0]; exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x₀ idx)).trans hx₀
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · linarith [mul_nonneg hV_nn hτ_nn]
    · have hc_cont : ContinuousOn (fun s ↦ (y s).ofLp idx) (Icc 0 t) :=
        ((continuous_apply idx).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
          (hy.1.mono (Icc_subset_Icc_right ht.2))
      have hc_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun ξ ↦ (y ξ).ofLp idx) ((y s).ofLp vidx) s :=
        fun s hs ↦ by
          have hd := (euclidCoordCLM idx).hasFDerivAt.comp_hasDerivAt s
            (hy_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
          change HasDerivAt (fun ξ ↦ (y ξ).ofLp idx)
            ((powerCubeManipulator.vectorField (y s) u).ofLp idx) s at hd
          rwa [show (powerCubeManipulator.vectorField (y s) u).ofLp idx = (y s).ofLp vidx by
            fin_cases i <;> rfl] at hd
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (y s).ofLp idx)
        (fun s ↦ (y s).ofLp vidx) ht_pos hc_cont hc_deriv
      rw [sub_zero] at hc_eq
      have hvc : |(y c).ofLp vidx| ≤ V := by
        rw [← sq_le_sq₀ (abs_nonneg _) hV_nn, sq_abs]
        have hvs := hvel_sq c ⟨hc.1.le, hc.2.le.trans ht.2⟩
        fin_cases i <;> dsimp [vidx] <;>
          linarith [sq_nonneg ((y c).ofLp 2), sq_nonneg ((y c).ofLp 3)]
      have h_abs : |((y t).ofLp idx - (y 0).ofLp idx) / t| ≤ V := hc_eq ▸ hvc
      rw [abs_div, abs_of_pos ht_pos] at h_abs
      have hdiff := (div_le_iff₀ ht_pos).mp h_abs; have htτ : t ≤ τ := ht.2.trans hrτ
      have htri := abs_add_le ((y t).ofLp idx - (y 0).ofLp idx) ((y 0).ofLp idx)
      rw [sub_add_cancel] at htri; nlinarith
  intro t ht
  have hR_nn : 0 ≤ powerCubeAprioriRadius Rx Ru τ := by rw [powerCubeAprioriRadius_def]; positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hR_nn, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    powerCubeAprioriRadius_def]
  have h0 := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hpos_coord 0 t ht)
  have h1 := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hpos_coord 1 t ht)
  rw [sq_abs] at h0 h1; change (y t).ofLp 0 ^ 2 ≤ (Rx + V * τ) ^ 2 at h0
  change (y t).ofLp 1 ^ 2 ≤ (Rx + V * τ) ^ 2 at h1; have hv := hvel_sq t ht
  change ((y t).ofLp 0) ^ 2 + ((y t).ofLp 1) ^ 2 + ((y t).ofLp 2) ^ 2 + ((y t).ofLp 3) ^ 2 ≤
    (2 * Rx + (2 * τ + 1) * V) ^ 2
  nlinarith [mul_nonneg hRx hV_nn, mul_nonneg hRx hτ_nn, mul_nonneg hV_nn hτ_nn,
    sq_nonneg Rx, sq_nonneg V, sq_nonneg (V * τ)]

/-- **Global constant-control Carathéodory existence and tube containment for
`powerCubeManipulator`**: for every horizon `τ ≥ 0`, initial state `x₀ ∈ Metric.closedBall 0 Rx`,
and constant torque `u ∈ Metric.closedBall 0 Ru`, `t ↦ elapsedFlow powerCubeManipulator.vectorField
t (fun _ ↦ u) x₀` is a Carathéodory solution on `[0, τ]` and stays inside
`Metric.closedBall 0 (powerCubeAprioriRadius Rx Ru τ)`. -/
theorem isCaratheodorySolutionOn_powerCubeManipulator_const
    {Rx Ru τ : ℝ} (hRx : 0 ≤ Rx) (hRu : 0 ≤ Ru) (hτ : 0 ≤ τ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} {u : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : ‖x₀‖ ≤ Rx) (hu : ‖u‖ ≤ Ru) :
    IsCaratheodorySolutionOn powerCubeManipulator.vectorField (fun _ ↦ u) 0 τ x₀
        (fun t ↦ elapsedFlow powerCubeManipulator.vectorField t (fun _ ↦ u) x₀) ∧
      ∀ t ∈ Icc 0 τ, elapsedFlow powerCubeManipulator.vectorField t (fun _ ↦ u) x₀ ∈
        Metric.closedBall 0 (powerCubeAprioriRadius Rx Ru τ) := by
  have hRx_le : Rx ≤ powerCubeAprioriRadius Rx Ru τ := by
    dsimp [powerCubeAprioriRadius]
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * τ + 1)
      (Real.sqrt_nonneg (18 * (4 * Rx ^ 2 + 3 * (4 + Ru) ^ 2 * τ)))]
  have hRap_nn : 0 ≤ powerCubeAprioriRadius Rx Ru τ := hRx.trans hRx_le
  simpa only [elapsedFlow_def] using exists_caratheodory_Icc_of_apriori_bound hτ hRap_nn
    (contDiff_powerCubeManipulator_vectorField (k := 0)).continuous (memLp_top_const u)
    (locallyLipschitz_of_contDiff contDiff_powerCubeManipulator_vectorField) (hx₀.trans hRx_le)
    fun r hr y hy _ ↦ norm_le_powerCubeAprioriRadius_of_caratheodory hr.1 hr.2 hRx hRu hx₀ hu hy

end Manipulator

end Papers.arxiv_2109_10793
