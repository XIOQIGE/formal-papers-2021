module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihong Xia, Tingjie Zhou, "Symmetry in
   n-body problem via group representations", arXiv:2106.06346,
   https://arxiv.org/abs/2106.06346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06346.CharacterTables
public import Papers.arxiv_2106_06346.EquivariantSpectral
public import Papers.arxiv_2106_06346.PotentialHessian
public import Papers.arxiv_2106_06346.Preliminaries
public import Papers.arxiv_2106_06346.SquareCentralConfig

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Square Relative Equilibrium, Hessian $H_4$, and $D_4$ Trace Spectrum

This module formalizes the circular square relative equilibrium, the $8 \times 8$ potential
Hessian $H_4$, the $16 \times 16$ Fréchet linearization `squareLinMat16`, and the $D_4$
trace-character reduction of $H_4$ from Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body
problem via group representations* (`arXiv:2106.06346`), in Lean under standard Lean axioms.

## Main declarations

- `squareAngularVel`, `isOmegaCentralConfig_square`, `relEquilibriumPos_square_apply`,
  `isInertialHamiltonSolution_square`, `isRotatingSecondOrderSolution_square`,
  `rotatingPhaseField4_square_eq_zero`: circular square relative equilibrium with
  $\omega'^2 = \frac{\sqrt{2}}{16} + \frac{1}{32}$, trigonometric coordinates, inertial and
  rotating-frame equations of motion, and vanishing of the $16$-dimensional rotating vector field
  at $(z_0, 0)$.
- `H4`, `H4_isSymm`, `hessianMatrix_potentialVec4_square`, `squareLinMat16`,
  `fderiv_rotatingPhaseField4_square`: the explicit $8 \times 8$ real symmetric Hessian $H_4$ of
  $U$ at $z_0$, proved equal to the genuine Fréchet Hessian, and the $16 \times 16$ Fréchet
  Jacobian at $(z_0, 0)$.
- `H4_comm_squareD4RealRep`, `squareSymBasis_conj_H4`, `trace_H4_mul_squareD4RealRep`,
  `trace_H4_mul_d4a_mul_d4r`, `trace_H4_mul_d4ar_ne_neg`, `not_printed_d4ar_trace_eq_of_eigenvals`,
  `square_H4_trace_linear_system_iff`, `ker_H4_mulVecLin`, `charpoly_H4`: $D_4$-equivariance,
  diagonalization, conjugacy-class trace equations (including verification of the sign discrepancy
  at $A = ar$), two-dimensional translation kernel, and characteristic polynomial of $H_4$.

## Source correspondence

From `main_rev.tex` (`arXiv:2106.06346`, §4.2):
- Square relative equilibrium and rotating rest point: `squareAngularVel`,
  `isOmegaCentralConfig_square`, `relEquilibriumPos_square_apply`,
  `isInertialHamiltonSolution_square`, `isRotatingSecondOrderSolution_square`,
  `rotatingPhaseField4_square_eq_zero`.
- Hessian $H_4$ and $16 \times 16$ linearization: `H4`, `hessianMatrix_potentialVec4_square`,
  `squareLinMat16`, `fderiv_rotatingPhaseField4_square`.
- $D_4$-invariance, trace equations, spectrum, and translation kernel of $H_4$:
  `H4_comm_squareD4RealRep`, `squareSymBasis_conj_H4`, `trace_H4_mul_squareD4RealRep`,
  `square_H4_trace_linear_system_iff`, `ker_H4_mulVecLin`, `charpoly_H4`.

## Formalization notes

In `arXiv:2106.06346` (`main_rev.tex`):
1. The displayed trace equation for $A = ar$ prints
   $\lambda_1 - \lambda_2 - \lambda_3 + \lambda_4 = -\frac{3\sqrt{2}}{8}$ with a leading minus
   sign, whereas $\mathrm{Tr}(H_4 \mathscr{D}(ar)) = +\frac{3\sqrt{2}}{8}$ and the eigenvalues
   $\lambda_1 = \frac{1}{16} + \frac{\sqrt{2}}{8}$,
   $\lambda_2 = -\frac{1}{32} - \frac{\sqrt{2}}{16}$,
   $\lambda_3 = \frac{1}{16} - \frac{\sqrt{2}}{16}$,
   $\lambda_4 = -\frac{1}{32} + \frac{\sqrt{2}}{8}$
   satisfy $\lambda_1 - \lambda_2 - \lambda_3 + \lambda_4 = +\frac{3\sqrt{2}}{8}$
   (`trace_H4_mul_d4ar_ne_neg`, `not_printed_d4ar_trace_eq_of_eigenvals`,
   `square_H4_trace_linear_system_iff`).
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators InnerProductSpace Matrix Polynomial

/-! ### Square Circular Relative Equilibrium & Rotating Rest Point -/

/-- Positive circular angular frequency $\omega' = \sqrt{\frac{\sqrt{2}}{16} + \frac{1}{32}}$ of
the equal-mass planar four-body square relative equilibrium. -/
noncomputable def squareAngularVel : ℝ :=
  Real.sqrt (Real.sqrt 2 / 16 + 1 / 32)

/-- Definitional unfolding lemma for `squareAngularVel`. -/
theorem squareAngularVel_def : squareAngularVel = Real.sqrt (Real.sqrt 2 / 16 + 1 / 32) := by rfl

private lemma sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
private lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two

private lemma squareAngularVel_radicand_pos : 0 < Real.sqrt 2 / 16 + 1 / 32 := by
  have h : 0 < Real.sqrt 2 := sqrt2_pos
  linarith

/-- Strict positivity $0 < \omega'$ of `squareAngularVel`. -/
theorem squareAngularVel_pos : 0 < squareAngularVel := by
  rw [squareAngularVel_def]
  exact Real.sqrt_pos.mpr squareAngularVel_radicand_pos

/-- Exact squared angular velocity identity $\omega'^2 = \frac{\sqrt{2}}{16} + \frac{1}{32}$. -/
theorem sq_squareAngularVel : squareAngularVel ^ 2 = Real.sqrt 2 / 16 + 1 / 32 := by
  rw [squareAngularVel_def, Real.sq_sqrt squareAngularVel_radicand_pos.le]

/-- Equivalent radical form $\omega' = \frac{\sqrt{2 + 4\sqrt{2}}}{8}$ of `squareAngularVel`. -/
theorem squareAngularVel_eq : squareAngularVel = Real.sqrt (2 + 4 * Real.sqrt 2) / 8 := by
  rw [squareAngularVel_def]
  have hrad : Real.sqrt 2 / 16 + 1 / 32 = (2 + 4 * Real.sqrt 2) / 64 := by ring
  rw [hrad, Real.sqrt_div (by positivity), show (64 : ℝ) = 8 ^ 2 by norm_num,
    Real.sqrt_sq (by positivity)]

/-- The equal-mass square configuration satisfies `IsOmegaCentralConfig` with angular velocity
`squareAngularVel`. -/
theorem isOmegaCentralConfig_square :
    IsOmegaCentralConfig squareMasses squareAngularVel squareConfig := by
  rw [isOmegaCentralConfig_iff_isPlanarCentralConfigWith (fun _ ↦ by norm_num),
    sq_squareAngularVel]
  simpa using isPlanarCentralConfigWith_square

private lemma squareConfig_apply_zero : squareConfig 0 = !₂[2, 0] := by
  rw [squareConfig_def, vec8EquivConfig_zero, squareVec_def]
  ext c; fin_cases c <;> simp

private lemma squareConfig_apply_one : squareConfig 1 = !₂[0, 2] := by
  rw [squareConfig_def, vec8EquivConfig_one, squareVec_def]
  ext c; fin_cases c <;> simp

private lemma squareConfig_apply_two : squareConfig 2 = !₂[-2, 0] := by
  rw [squareConfig_def, vec8EquivConfig_two, squareVec_def]
  ext c; fin_cases c <;> simp

private lemma squareConfig_apply_three : squareConfig 3 = !₂[0, -2] := by
  rw [squareConfig_def, vec8EquivConfig_three, squareVec_def]
  ext c; fin_cases c <;> simp

/-- Explicit trigonometric coordinates of the circular square relative equilibrium trajectory
`relEquilibriumPos squareAngularVel squareConfig t` for each of the four particles. -/
theorem relEquilibriumPos_square_apply (t : ℝ) :
    relEquilibriumPos squareAngularVel squareConfig t 0 =
        !₂[2 * Real.cos (squareAngularVel * t), 2 * Real.sin (squareAngularVel * t)] ∧
      relEquilibriumPos squareAngularVel squareConfig t 1 =
        !₂[2 * Real.cos (squareAngularVel * t + Real.pi / 2),
          2 * Real.sin (squareAngularVel * t + Real.pi / 2)] ∧
      relEquilibriumPos squareAngularVel squareConfig t 2 =
        !₂[2 * Real.cos (squareAngularVel * t + Real.pi),
          2 * Real.sin (squareAngularVel * t + Real.pi)] ∧
      relEquilibriumPos squareAngularVel squareConfig t 3 =
        !₂[2 * Real.cos (squareAngularVel * t + 3 * Real.pi / 2),
          2 * Real.sin (squareAngularVel * t + 3 * Real.pi / 2)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [relEquilibriumPos_def, squareConfig_apply_zero]
    ext c; fin_cases c <;> simp [planarRot_apply_zero, planarRot_apply_one] <;> ring
  · rw [relEquilibriumPos_def, squareConfig_apply_one]
    ext c; fin_cases c <;>
      simp [planarRot_apply_zero, planarRot_apply_one, Real.cos_add, Real.sin_add] <;> ring
  · rw [relEquilibriumPos_def, squareConfig_apply_two]
    ext c; fin_cases c <;>
      simp [planarRot_apply_zero, planarRot_apply_one, Real.cos_add, Real.sin_add] <;> ring
  · rw [relEquilibriumPos_def, squareConfig_apply_three]
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]; simp
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]; simp
    ext c; fin_cases c <;>
      simp [planarRot_apply_zero, planarRot_apply_one, Real.cos_add, Real.sin_add, hcos, hsin] <;>
      ring

/-- The circular square relative equilibrium `(q*, p*)` solves the inertial planar four-body
Hamilton equations `IsInertialHamiltonSolution`. -/
theorem isInertialHamiltonSolution_square :
    IsInertialHamiltonSolution squareMasses
      (relEquilibriumPos squareAngularVel squareConfig)
      (relEquilibriumMom squareMasses squareAngularVel squareConfig) :=
  (isInertialHamiltonSolution_relEquilibrium_iff (fun _ ↦ by norm_num) squareAngularVel
    squareConfig).mpr isOmegaCentralConfig_square

/-- In uniformly rotating coordinates of frequency `squareAngularVel`, the constant square
configuration `fun _ ↦ squareConfig` solves the second-order rotating ODE
`IsRotatingSecondOrderSolution`. -/
theorem isRotatingSecondOrderSolution_square :
    IsRotatingSecondOrderSolution squareMasses squareAngularVel (fun _ ↦ squareConfig) := by
  have hham : IsRotatingHamiltonSolution squareMasses squareAngularVel (fun _ ↦ squareConfig)
      (fun _ i ↦ (-squareMasses i * squareAngularVel) • planarJLin (squareConfig i)) :=
    (isRotatingHamiltonSolution_const_iff (fun _ ↦ by norm_num) squareAngularVel squareConfig
      (fun i ↦ (-squareMasses i * squareAngularVel) • planarJLin (squareConfig i))).mpr
      ⟨isOmegaCentralConfig_square, fun _ ↦ rfl⟩
  exact (exists_isRotatingHamiltonSolution_iff_secondOrder (fun _ ↦ by norm_num)
    squareAngularVel (fun _ ↦ squareConfig)).mp ⟨_, hham⟩

private lemma pairDist4_squareVec_all :
    pairDist4 squareVec 0 1 = 2 * Real.sqrt 2 ∧
      pairDist4 squareVec 0 2 = 4 ∧
      pairDist4 squareVec 0 3 = 2 * Real.sqrt 2 ∧
      pairDist4 squareVec 1 2 = 2 * Real.sqrt 2 ∧
      pairDist4 squareVec 1 3 = 4 ∧
      pairDist4 squareVec 2 3 = 2 * Real.sqrt 2 :=
  ⟨pairDist4_squareVec_01, pairDist4_squareVec_02, pairDist4_squareVec_03,
    pairDist4_squareVec_12, pairDist4_squareVec_13, pairDist4_squareVec_23⟩

private lemma inv_two_sqrt2_cube : ((2 * Real.sqrt 2) ^ 3)⁻¹ = Real.sqrt 2 / 32 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination ((Real.sqrt 2 ^ 2 + 2) / 4) * sq_sqrt2

private lemma inv_two_sqrt2_fifth : ((2 * Real.sqrt 2) ^ 5)⁻¹ = Real.sqrt 2 / 256 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination ((Real.sqrt 2 ^ 4 + 2 * Real.sqrt 2 ^ 2 + 4) / 8) * sq_sqrt2

/-- The $16$-dimensional rotating-frame phase-space vector field `rotatingPhaseField4` vanishes at
the square rest point `(squareVec, 0)`. -/
theorem rotatingPhaseField4_square_eq_zero :
    rotatingPhaseField4 squareMasses squareAngularVel
      (Fin.append squareVec (0 : Fin 8 → ℝ)) = 0 := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig squareVec) := by
    rw [← squareConfig_def]; exact isCollisionFree_squareConfig
  rw [rotatingPhaseField4_append, Matrix.mulVec_zero, smul_zero, zero_add]
  ext i
  refine Fin.addCases (m := 8) (n := 8) (fun k ↦ ?_) (fun k ↦ ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      invMassDiag8_mulVec_apply, massVec8_squareMasses, inv_one, one_mul,
      gradVec_potentialVec4_apply squareMasses hcf, explicitPotentialGrad4_apply,
      sq_squareAngularVel]
    obtain ⟨d01, d02, d03, d12, d13, d23⟩ := pairDist4_squareVec_all
    have d10 : pairDist4 squareVec 1 0 = 2 * Real.sqrt 2 := by rw [pairDist4_comm, d01]
    have d20 : pairDist4 squareVec 2 0 = 4 := by rw [pairDist4_comm, d02]
    have d30 : pairDist4 squareVec 3 0 = 2 * Real.sqrt 2 := by rw [pairDist4_comm, d03]
    have d21 : pairDist4 squareVec 2 1 = 2 * Real.sqrt 2 := by rw [pairDist4_comm, d12]
    have d31 : pairDist4 squareVec 3 1 = 4 := by rw [pairDist4_comm, d13]
    have d32 : pairDist4 squareVec 3 2 = 2 * Real.sqrt 2 := by rw [pairDist4_comm, d23]
    simp only [squareVec_def] at d01 d02 d03 d12 d13 d23 d10 d20 d30 d21 d31 d32
    fin_cases k <;>
      simp [Fin.sum_univ_four, squareVec_def, div_eq_mul_inv, d01, d02, d03, d10, d12, d13,
        d20, d21, d23, d30, d31, d32, inv_two_sqrt2_cube] <;>
      ring

/-! ### Explicit Hessian $H_4$ of $U$ at $z_0$ and 16D Fréchet Linearization -/

/-- Explicit $8 \times 8$ real Hessian matrix $H_4 = D^2 U(z_0)$ of the Newtonian potential $U$
at the equal-mass planar square configuration $z_0 = (2, 0, 0, 2, -2, 0, 0, -2)$. -/
noncomputable def H4 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of
    ![![Real.sqrt 2 / 32 + 1 / 32, 0, -Real.sqrt 2 / 64, 3 * Real.sqrt 2 / 64,
        -1 / 32, 0, -Real.sqrt 2 / 64, -3 * Real.sqrt 2 / 64],
      ![0, Real.sqrt 2 / 32 - 1 / 64, 3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64,
        0, 1 / 64, -3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64],
      ![-Real.sqrt 2 / 64, 3 * Real.sqrt 2 / 64, Real.sqrt 2 / 32 - 1 / 64, 0,
        -Real.sqrt 2 / 64, -3 * Real.sqrt 2 / 64, 1 / 64, 0],
      ![3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64, 0, Real.sqrt 2 / 32 + 1 / 32,
        -3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64, 0, -1 / 32],
      ![-1 / 32, 0, -Real.sqrt 2 / 64, -3 * Real.sqrt 2 / 64,
        Real.sqrt 2 / 32 + 1 / 32, 0, -Real.sqrt 2 / 64, 3 * Real.sqrt 2 / 64],
      ![0, 1 / 64, -3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64,
        0, Real.sqrt 2 / 32 - 1 / 64, 3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64],
      ![-Real.sqrt 2 / 64, -3 * Real.sqrt 2 / 64, 1 / 64, 0,
        -Real.sqrt 2 / 64, 3 * Real.sqrt 2 / 64, Real.sqrt 2 / 32 - 1 / 64, 0],
      ![-3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64, 0, -1 / 32,
        3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64, 0, Real.sqrt 2 / 32 + 1 / 32]]

/-- Definitional unfolding lemma for `H4`. -/
theorem H4_def :
    H4 =
      Matrix.of
        ![![Real.sqrt 2 / 32 + 1 / 32, 0, -Real.sqrt 2 / 64, 3 * Real.sqrt 2 / 64,
            -1 / 32, 0, -Real.sqrt 2 / 64, -3 * Real.sqrt 2 / 64],
          ![0, Real.sqrt 2 / 32 - 1 / 64, 3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64,
            0, 1 / 64, -3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64],
          ![-Real.sqrt 2 / 64, 3 * Real.sqrt 2 / 64, Real.sqrt 2 / 32 - 1 / 64, 0,
            -Real.sqrt 2 / 64, -3 * Real.sqrt 2 / 64, 1 / 64, 0],
          ![3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64, 0, Real.sqrt 2 / 32 + 1 / 32,
            -3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64, 0, -1 / 32],
          ![-1 / 32, 0, -Real.sqrt 2 / 64, -3 * Real.sqrt 2 / 64,
            Real.sqrt 2 / 32 + 1 / 32, 0, -Real.sqrt 2 / 64, 3 * Real.sqrt 2 / 64],
          ![0, 1 / 64, -3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64,
            0, Real.sqrt 2 / 32 - 1 / 64, 3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64],
          ![-Real.sqrt 2 / 64, -3 * Real.sqrt 2 / 64, 1 / 64, 0,
            -Real.sqrt 2 / 64, 3 * Real.sqrt 2 / 64, Real.sqrt 2 / 32 - 1 / 64, 0],
          ![-3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64, 0, -1 / 32,
            3 * Real.sqrt 2 / 64, -Real.sqrt 2 / 64, 0, Real.sqrt 2 / 32 + 1 / 32]] := by rfl

/-- Symmetry `H4ᵀ = H4` of the Hessian matrix `H4`. -/
theorem H4_isSymm : H4.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H4_def]

/-- The genuine Fréchet Hessian matrix `hessianMatrix (potentialVec4 squareMasses)` evaluated at
`squareVec` equals `H4`. -/
theorem hessianMatrix_potentialVec4_square :
    hessianMatrix (potentialVec4 squareMasses) squareVec = H4 := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig squareVec) := by
    rw [← squareConfig_def]; exact isCollisionFree_squareConfig
  rw [hessianMatrix_potentialVec4_eq squareMasses hcf]
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := pairDist4_squareVec_all
  have d10 : pairDist4 squareVec 1 0 = 2 * Real.sqrt 2 := by rw [pairDist4_comm, d01]
  have d20 : pairDist4 squareVec 2 0 = 4 := by rw [pairDist4_comm, d02]
  have d30 : pairDist4 squareVec 3 0 = 2 * Real.sqrt 2 := by rw [pairDist4_comm, d03]
  have d21 : pairDist4 squareVec 2 1 = 2 * Real.sqrt 2 := by rw [pairDist4_comm, d12]
  have d31 : pairDist4 squareVec 3 1 = 4 := by rw [pairDist4_comm, d13]
  have d32 : pairDist4 squareVec 3 2 = 2 * Real.sqrt 2 := by rw [pairDist4_comm, d23]
  simp only [squareVec_def] at d01 d02 d03 d12 d13 d23 d10 d20 d30 d21 d31 d32
  ext i j
  rw [explicitPotentialHessian4_apply]
  simp_rw [Fin.sum_univ_four, potentialHessianPairTerm4_def]
  fin_cases i <;> fin_cases j <;>
    simp [squareVec_def, H4_def, div_eq_mul_inv, d01, d02, d03, d10, d12, d13,
      d20, d21, d23, d30, d31, d32, inv_two_sqrt2_cube, inv_two_sqrt2_fifth] <;>
    ring

/-- The $16 \times 16$ linearized rotating-frame system matrix at the equal-mass square relative
equilibrium. -/
noncomputable def squareLinMat16 : Matrix (Fin 16) (Fin 16) ℝ :=
  linearizedRotatingMatrix16 squareMasses squareAngularVel H4

/-- Definitional unfolding lemma for `squareLinMat16`. -/
theorem squareLinMat16_def :
    squareLinMat16 = linearizedRotatingMatrix16 squareMasses squareAngularVel H4 := by rfl

/-- Exact $16$-dimensional Fréchet Jacobian identity at the square rest point `(squareVec, 0)`:
the Jacobian matrix of `rotatingPhaseField4 squareMasses squareAngularVel` equals
`linearizedRotatingMatrix16 squareMasses squareAngularVel H4`. -/
theorem fderiv_rotatingPhaseField4_square :
    (Matrix.of fun i j ↦
        fderiv ℝ (rotatingPhaseField4 squareMasses squareAngularVel)
          (Fin.append squareVec (0 : Fin 8 → ℝ)) (Pi.single j 1) i) =
      linearizedRotatingMatrix16 squareMasses squareAngularVel H4 := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig squareVec) := by
    rw [← squareConfig_def]; exact isCollisionFree_squareConfig
  rw [fderiv_rotatingPhaseField4_eq_linearizedRotatingMatrix16 squareMasses squareAngularVel hcf,
    hessianMatrix_potentialVec4_square]

/-! ### $D_4$-Equivariance, Trace Equations (with Line 1325 Sign Check), and Spectrum of $H_4$ -/

/-- Ordered eight-tuple of eigenvalues of $H_4$ in the $D_4$-adapted basis `squareSymBasis`:
$(\lambda_1, \lambda_2, \lambda_3, \lambda_4, \lambda_5, \lambda_5, \lambda_6, \lambda_6)$. -/
noncomputable def squareH4DiagVec : Fin 8 → ℝ :=
  ![1 / 16 + Real.sqrt 2 / 8, -1 / 32 - Real.sqrt 2 / 16,
    1 / 16 - Real.sqrt 2 / 16, -1 / 32 + Real.sqrt 2 / 8,
    0, 0, Real.sqrt 2 / 16, Real.sqrt 2 / 16]

/-- Definitional unfolding lemma for `squareH4DiagVec`. -/
theorem squareH4DiagVec_def :
    squareH4DiagVec =
      ![1 / 16 + Real.sqrt 2 / 8, -1 / 32 - Real.sqrt 2 / 16,
        1 / 16 - Real.sqrt 2 / 16, -1 / 32 + Real.sqrt 2 / 8,
        0, 0, Real.sqrt 2 / 16, Real.sqrt 2 / 16] := by rfl

private lemma H4_mul_squareSymBasis :
    H4 * squareSymBasis = squareSymBasis * Matrix.diagonal squareH4DiagVec := by
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [H4_def, squareSymBasis_def, squareH4DiagVec_def, Matrix.mul_apply,
      Fin.sum_univ_eight, Function.swap] <;>
    ring

/-- Conjugation by `squareSymBasis` diagonalizes `H4` into
`Matrix.diagonal ![1/16 + √2/8, -1/32 - √2/16, 1/16 - √2/16, -1/32 + √2/8, 0, 0, √2/16, √2/16]`. -/
theorem squareSymBasis_conj_H4 :
    squareSymBasisᵀ * H4 * squareSymBasis =
      Matrix.diagonal
        ![1 / 16 + Real.sqrt 2 / 8, -1 / 32 - Real.sqrt 2 / 16,
          1 / 16 - Real.sqrt 2 / 16, -1 / 32 + Real.sqrt 2 / 8,
          0, 0, Real.sqrt 2 / 16, Real.sqrt 2 / 16] := by
  rw [Matrix.mul_assoc, H4_mul_squareSymBasis, ← Matrix.mul_assoc,
    squareSymBasis_transpose_mul_self, Matrix.one_mul, squareH4DiagVec_def]

/-- $D_4$-equivariance of `H4`: $H_4 \mathscr{D}(A) = \mathscr{D}(A) H_4$ for every $A \in D_4$. -/
theorem H4_comm_squareD4RealRep (A : DihedralGroup 4) :
    H4 * (squareD4RealRep A).1 = (squareD4RealRep A).1 * H4 := by
  have hconj_mul : ∀ M N : Matrix (Fin 8) (Fin 8) ℝ,
      squareSymBasisᵀ * (M * N) * squareSymBasis =
        (squareSymBasisᵀ * M * squareSymBasis) * (squareSymBasisᵀ * N * squareSymBasis) := by
    intro M N
    calc
      squareSymBasisᵀ * (M * N) * squareSymBasis
          = squareSymBasisᵀ * M * (squareSymBasis * squareSymBasisᵀ) * N * squareSymBasis := by
            rw [squareSymBasis_mul_transpose_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (squareSymBasisᵀ * M * squareSymBasis) * (squareSymBasisᵀ * N * squareSymBasis) := by
            simp only [Matrix.mul_assoc]
  have hinj : ∀ {M N : Matrix (Fin 8) (Fin 8) ℝ},
      squareSymBasisᵀ * M * squareSymBasis = squareSymBasisᵀ * N * squareSymBasis → M = N := by
    intro M N h
    calc
      M = squareSymBasis * (squareSymBasisᵀ * M * squareSymBasis) * squareSymBasisᵀ := by
        simp only [← Matrix.mul_assoc, squareSymBasis_mul_transpose_self, Matrix.one_mul]
        rw [Matrix.mul_assoc, squareSymBasis_mul_transpose_self, Matrix.mul_one]
      _ = squareSymBasis * (squareSymBasisᵀ * N * squareSymBasis) * squareSymBasisᵀ := by rw [h]
      _ = N := by
        simp only [← Matrix.mul_assoc, squareSymBasis_mul_transpose_self, Matrix.one_mul]
        rw [Matrix.mul_assoc, squareSymBasis_mul_transpose_self, Matrix.mul_one]
  apply hinj
  rw [hconj_mul, hconj_mul, squareSymBasis_conj_H4, squareSymBasis_conj_squareD4RealRep]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [squareD4BlockDiagReal_def, mul_comm]

/-- Equivariant trace decomposition of $\mathrm{Tr}(H_4 \mathscr{D}(A))$ as a linear combination of
the irreducible $D_4$-characters $\chi_1, \dots, \chi_5$ weighted by the eigenvalues of $H_4$. -/
theorem trace_H4_mul_squareD4RealRep (A : DihedralGroup 4) :
    ((Matrix.trace (H4 * (squareD4RealRep A).1) : ℝ) : ℂ) =
      ((1 / 16 + Real.sqrt 2 / 8 : ℝ) : ℂ) * matCharacter d4Irrep1 A +
        ((-1 / 32 - Real.sqrt 2 / 16 : ℝ) : ℂ) * matCharacter d4Irrep2 A +
        ((1 / 16 - Real.sqrt 2 / 16 : ℝ) : ℂ) * matCharacter d4Irrep3 A +
        ((-1 / 32 + Real.sqrt 2 / 8 : ℝ) : ℂ) * matCharacter d4Irrep4 A +
        ((0 : ℝ) : ℂ) * matCharacter d4Irrep5 A +
        ((Real.sqrt 2 / 16 : ℝ) : ℂ) * matCharacter d4Irrep5 A :=
  trace_mul_squareD4RealRep_of_conj_diagonal H4
    (1 / 16 + Real.sqrt 2 / 8) (-1 / 32 - Real.sqrt 2 / 16)
    (1 / 16 - Real.sqrt 2 / 16) (-1 / 32 + Real.sqrt 2 / 8)
    0 (Real.sqrt 2 / 16) squareSymBasis_conj_H4 A

/-- Explicit trace $\mathrm{Tr}(H_4) = \frac{\sqrt{2}}{4} + \frac{1}{16}$. -/
theorem trace_H4 : Matrix.trace H4 = Real.sqrt 2 / 4 + 1 / 16 := by
  have h : (squareD4RealRep d4e).1 = 1 := by
    change (squareD4RealRep 1).1 = 1
    rw [map_one, Units.val_one]
  apply Complex.ofReal_injective
  have ht := trace_H4_mul_squareD4RealRep d4e
  rw [h, Matrix.mul_one, d4_charTable_irrep1.1, d4_charTable_irrep2.1, d4_charTable_irrep3.1,
    d4_charTable_irrep4.1, d4_charTable_irrep5.1] at ht
  rw [ht]
  push_cast; ring

/-- Explicit trace $\mathrm{Tr}(H_4 \mathscr{D}(e)) = \frac{\sqrt{2}}{4} + \frac{1}{16}$. -/
theorem trace_H4_mul_d4e :
    Matrix.trace (H4 * (squareD4RealRep d4e).1) = Real.sqrt 2 / 4 + 1 / 16 := by
  have h : (squareD4RealRep d4e).1 = 1 := by
    change (squareD4RealRep 1).1 = 1
    rw [map_one, Units.val_one]
  rw [h, Matrix.mul_one, trace_H4]

/-- Explicit trace $\mathrm{Tr}(H_4 \mathscr{D}(a)) = 0$. -/
theorem trace_H4_mul_d4a : Matrix.trace (H4 * (squareD4RealRep d4a).1) = 0 := by
  apply Complex.ofReal_injective
  rw [trace_H4_mul_squareD4RealRep d4a, d4_charTable_irrep1.2.1, d4_charTable_irrep2.2.1,
    d4_charTable_irrep3.2.1, d4_charTable_irrep4.2.1, d4_charTable_irrep5.2.1]
  push_cast; ring

/-- Explicit trace $\mathrm{Tr}(H_4 \mathscr{D}(a^2)) = \frac{1}{16}$. -/
theorem trace_H4_mul_d4a_sq : Matrix.trace (H4 * (squareD4RealRep (d4a ^ 2)).1) = 1 / 16 := by
  apply Complex.ofReal_injective
  rw [trace_H4_mul_squareD4RealRep (d4a ^ 2), d4_charTable_irrep1.2.2.2.1,
    d4_charTable_irrep2.2.2.2.1, d4_charTable_irrep3.2.2.2.1, d4_charTable_irrep4.2.2.2.1,
    d4_charTable_irrep5.2.2.2.1]
  push_cast; ring

/-- Explicit trace $\mathrm{Tr}(H_4 \mathscr{D}(r)) = \frac{3}{16}$. -/
theorem trace_H4_mul_d4r : Matrix.trace (H4 * (squareD4RealRep d4r).1) = 3 / 16 := by
  apply Complex.ofReal_injective
  rw [trace_H4_mul_squareD4RealRep d4r, d4_charTable_irrep1.2.2.2.2.1,
    d4_charTable_irrep2.2.2.2.2.1, d4_charTable_irrep3.2.2.2.2.1, d4_charTable_irrep4.2.2.2.2.1,
    d4_charTable_irrep5.2.2.2.2.1]
  push_cast; ring

/-- Explicit trace $\mathrm{Tr}(H_4 \mathscr{D}(ar)) = +\frac{3\sqrt{2}}{8}$. -/
theorem trace_H4_mul_d4a_mul_d4r :
    Matrix.trace (H4 * (squareD4RealRep (d4a * d4r)).1) = 3 * Real.sqrt 2 / 8 := by
  apply Complex.ofReal_injective
  rw [trace_H4_mul_squareD4RealRep (d4a * d4r), d4_charTable_irrep1.2.2.2.2.2.2.1,
    d4_charTable_irrep2.2.2.2.2.2.2.1, d4_charTable_irrep3.2.2.2.2.2.2.1,
    d4_charTable_irrep4.2.2.2.2.2.2.1, d4_charTable_irrep5.2.2.2.2.2.2.1]
  push_cast; ring

/-- The actual trace $\mathrm{Tr}(H_4 \mathscr{D}(ar)) = \frac{3\sqrt{2}}{8}$ does not equal the
negated value $-\frac{3\sqrt{2}}{8}$ printed in the $A = ar$ trace equation. -/
theorem trace_H4_mul_d4ar_ne_neg :
    Matrix.trace (H4 * (squareD4RealRep (d4a * d4r)).1) ≠ -(3 * Real.sqrt 2 / 8) := by
  rw [trace_H4_mul_d4a_mul_d4r]
  have hpos : 0 < 3 * Real.sqrt 2 / 8 := by linarith [sqrt2_pos]
  linarith

/-- The true eigenvalues $\lambda_1 = \frac{1}{16} + \frac{\sqrt{2}}{8}$,
$\lambda_2 = -\frac{1}{32} - \frac{\sqrt{2}}{16}$, $\lambda_3 = \frac{1}{16} - \frac{\sqrt{2}}{16}$,
and $\lambda_4 = -\frac{1}{32} + \frac{\sqrt{2}}{8}$ satisfy
$\lambda_1 - \lambda_2 - \lambda_3 + \lambda_4 = +\frac{3\sqrt{2}}{8}$ and therefore violate the
printed minus-signed equation
$\lambda_1 - \lambda_2 - \lambda_3 + \lambda_4 = -\frac{3\sqrt{2}}{8}$. -/
theorem not_printed_d4ar_trace_eq_of_eigenvals :
    (1 / 16 + Real.sqrt 2 / 8) - (-1 / 32 - Real.sqrt 2 / 16) -
        (1 / 16 - Real.sqrt 2 / 16) + (-1 / 32 + Real.sqrt 2 / 8) ≠
      -(3 * Real.sqrt 2 / 8) := by
  have hpos : 0 < Real.sqrt 2 := sqrt2_pos
  intro h
  linarith

/-- Algebraic resolution of the repaired five-equation $D_4$ trace system for $H_4$ (with
$+\frac{3\sqrt{2}}{8}$ at $A = ar$): the five trace equations hold if and only if
$\lambda_1 = \frac{1}{16} + \frac{\sqrt{2}}{8}$, $\lambda_2 = -\frac{1}{32} - \frac{\sqrt{2}}{16}$,
$\lambda_3 = \frac{1}{16} - \frac{\sqrt{2}}{16}$, $\lambda_4 = -\frac{1}{32} + \frac{\sqrt{2}}{8}$,
and $\lambda_5 + \lambda_6 = \frac{\sqrt{2}}{16}$. -/
theorem square_H4_trace_linear_system_iff (lam1 lam2 lam3 lam4 lam5 lam6 : ℝ) :
    (lam1 + lam2 + lam3 + lam4 + 2 * (lam5 + lam6) = Real.sqrt 2 / 4 + 1 / 16 ∧
      lam1 + lam2 - lam3 - lam4 = 0 ∧
      lam1 + lam2 + lam3 + lam4 - 2 * (lam5 + lam6) = 1 / 16 ∧
      lam1 - lam2 + lam3 - lam4 = 3 / 16 ∧
      lam1 - lam2 - lam3 + lam4 = 3 * Real.sqrt 2 / 8) ↔
      (lam1 = 1 / 16 + Real.sqrt 2 / 8 ∧
        lam2 = -1 / 32 - Real.sqrt 2 / 16 ∧
        lam3 = 1 / 16 - Real.sqrt 2 / 16 ∧
        lam4 = -1 / 32 + Real.sqrt 2 / 8 ∧
        lam5 + lam6 = Real.sqrt 2 / 16) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, h56⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def squareSymBasisGL : Matrix.GeneralLinearGroup (Fin 8) ℝ :=
  ⟨squareSymBasisᵀ, squareSymBasis, squareSymBasis_transpose_mul_self,
    squareSymBasis_mul_transpose_self⟩

/-- Exact characteristic polynomial of $H_4$:
$\chi_{H_4}(X) = X^2 (X - (\frac{1}{16} + \frac{\sqrt{2}}{8}))
(X - (-\frac{1}{32} - \frac{\sqrt{2}}{16}))
(X - (\frac{1}{16} - \frac{\sqrt{2}}{16}))
(X - (-\frac{1}{32} + \frac{\sqrt{2}}{8}))
(X - \frac{\sqrt{2}}{16})^2$. -/
theorem charpoly_H4 :
    H4.charpoly =
      Polynomial.X ^ 2 *
        (Polynomial.X - Polynomial.C (1 / 16 + Real.sqrt 2 / 8)) *
        (Polynomial.X - Polynomial.C (-1 / 32 - Real.sqrt 2 / 16)) *
        (Polynomial.X - Polynomial.C (1 / 16 - Real.sqrt 2 / 16)) *
        (Polynomial.X - Polynomial.C (-1 / 32 + Real.sqrt 2 / 8)) *
        (Polynomial.X - Polynomial.C (Real.sqrt 2 / 16)) ^ 2 := by
  have hconj : squareSymBasisGL.1 * H4 * (squareSymBasisGL⁻¹).1 =
      Matrix.diagonal squareH4DiagVec := by
    change squareSymBasisᵀ * H4 * squareSymBasis = _
    rw [squareH4DiagVec_def]; exact squareSymBasis_conj_H4
  rw [← charpoly_conj_eq squareSymBasisGL H4, hconj, Matrix.charpoly_diagonal, Fin.prod_univ_eight]
  simp only [squareH4DiagVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  simp only [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, map_zero, sub_zero]
  ring

private lemma squareSymBasis_col4_eq :
    (fun i ↦ squareSymBasis i 4) = (1 / 2 : ℝ) • ![1, 0, 1, 0, 1, 0, 1, 0] := by
  ext i; fin_cases i <;> simp [squareSymBasis_def, Function.swap]

private lemma squareSymBasis_col5_eq :
    (fun i ↦ squareSymBasis i 5) = (1 / 2 : ℝ) • ![0, 1, 0, 1, 0, 1, 0, 1] := by
  ext i; fin_cases i <;> simp [squareSymBasis_def, Function.swap]

private lemma H4_mulVec_squareSymBasis_col {k : Fin 8} (hk : squareH4DiagVec k = 0) :
    H4 *ᵥ (fun i ↦ squareSymBasis i k) = 0 := by
  ext i
  have h := congrArg (fun M ↦ M i k) H4_mul_squareSymBasis
  rw [Matrix.mul_diagonal, hk, mul_zero] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- Linear independence of the uniform horizontal and vertical translation vectors in
$\mathbb{R}^8$. -/
theorem linearIndependent_square_trans_modes :
    LinearIndependent ℝ ![(![1, 0, 1, 0, 1, 0, 1, 0] : Fin 8 → ℝ), ![0, 1, 0, 1, 0, 1, 0, 1]] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at h0 h1
  intro k; fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- The kernel `LinearMap.ker H4.mulVecLin` of `H4` is spanned by the two uniform translation
vectors `(1, 0, 1, 0, 1, 0, 1, 0)` and `(0, 1, 0, 1, 0, 1, 0, 1)`. -/
theorem ker_H4_mulVecLin :
    LinearMap.ker H4.mulVecLin =
      Submodule.span ℝ {(![1, 0, 1, 0, 1, 0, 1, 0] : Fin 8 → ℝ), ![0, 1, 0, 1, 0, 1, 0, 1]} := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    set c : Fin 8 → ℝ := squareSymBasisᵀ *ᵥ w
    have hw_rep : w = squareSymBasis *ᵥ c := by
      simp only [c, Matrix.mulVec_mulVec, squareSymBasis_mul_transpose_self, Matrix.one_mulVec]
    have hdiag : Matrix.diagonal squareH4DiagVec *ᵥ c = 0 := by
      have h1 : (squareSymBasisᵀ * H4 * squareSymBasis) *ᵥ c = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw_rep, hw,
          Matrix.mulVec_zero]
      rwa [squareSymBasis_conj_H4, ← squareH4DiagVec_def] at h1
    have hc_zero : ∀ k : Fin 8, k ≠ 4 → k ≠ 5 → c k = 0 := fun k hk4 hk5 ↦ by
      have hk := congrFun hdiag k
      rw [Matrix.mulVec_diagonal, Pi.zero_apply] at hk
      have hd_ne : squareH4DiagVec k ≠ 0 := by
        fin_cases k
        · change (1 / 16 + Real.sqrt 2 / 8 : ℝ) ≠ 0; positivity
        · change (-1 / 32 - Real.sqrt 2 / 16 : ℝ) ≠ 0; linarith [sqrt2_pos]
        · change (1 / 16 - Real.sqrt 2 / 16 : ℝ) ≠ 0
          have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [sq_sqrt2]; norm_num
          nlinarith [sqrt2_pos]
        · change (-1 / 32 + Real.sqrt 2 / 8 : ℝ) ≠ 0
          have hsq : (1 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by rw [mul_pow, sq_sqrt2]; norm_num
          nlinarith [sqrt2_pos]
        · exact (hk4 rfl).elim
        · exact (hk5 rfl).elim
        · change (Real.sqrt 2 / 16 : ℝ) ≠ 0; positivity
        · change (Real.sqrt 2 / 16 : ℝ) ≠ 0; positivity
      exact (mul_eq_zero.mp hk).resolve_left hd_ne
    have hcol : w = c 4 • (fun i ↦ squareSymBasis i 4) +
        c 5 • (fun i ↦ squareSymBasis i 5) := by
      ext i; rw [hw_rep]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
        hc_zero 0 (by decide) (by decide), hc_zero 1 (by decide) (by decide),
        hc_zero 2 (by decide) (by decide), hc_zero 3 (by decide) (by decide),
        hc_zero 6 (by decide) (by decide), hc_zero 7 (by decide) (by decide),
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcol, squareSymBasis_col4_eq, squareSymBasis_col5_eq, smul_smul, smul_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rcases hw with rfl | rfl
    · have hv4 : (![1, 0, 1, 0, 1, 0, 1, 0] : Fin 8 → ℝ) =
          (2 : ℝ) • (fun i ↦ squareSymBasis i 4) := by
        rw [squareSymBasis_col4_eq, smul_smul]; norm_num
      rw [hv4, Matrix.mulVec_smul, H4_mulVec_squareSymBasis_col rfl, smul_zero]
    · have hv5 : (![0, 1, 0, 1, 0, 1, 0, 1] : Fin 8 → ℝ) =
          (2 : ℝ) • (fun i ↦ squareSymBasis i 5) := by
        rw [squareSymBasis_col5_eq, smul_smul]; norm_num
      rw [hv5, Matrix.mulVec_smul, H4_mulVec_squareSymBasis_col rfl, smul_zero]

/-- The kernel `LinearMap.ker H4.mulVecLin` of `H4` has dimension $2$. -/
theorem finrank_ker_H4_mulVecLin : Module.finrank ℝ (LinearMap.ker H4.mulVecLin) = 2 := by
  have hrange :
      Set.range ![(![1, 0, 1, 0, 1, 0, 1, 0] : Fin 8 → ℝ), ![0, 1, 0, 1, 0, 1, 0, 1]] =
        {![1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1]} := by
    ext x; simp; tauto
  rw [ker_H4_mulVecLin, ← hrange, finrank_span_eq_card linearIndependent_square_trans_modes,
    Fintype.card_fin]

end Papers.arxiv_2106_06346
