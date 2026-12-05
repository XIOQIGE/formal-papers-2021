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

public import Papers.arxiv_2106_06346.Preliminaries
public import Papers.arxiv_2106_06346.PotentialHessian
public import Papers.arxiv_2106_06346.CharacterTables
public import Papers.arxiv_2106_06346.EquivariantSpectral
public import Papers.arxiv_2106_06346.TriangleCenterConfig

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Triangle + Center Relative Equilibrium, Potential Hessian $H_3(m)$, and $S_3$ Spectrum

This module formalizes the first half of the linear stability analysis of the equilateral triangle
plus center relative equilibrium from Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body problem
via group representations* (`arXiv:2106.06346`, §4.1), in Lean under standard Lean axioms.

## Main declarations

- `triAngularVel`: angular frequency $\omega(m) = \sqrt{\sqrt{3}/3 + m}$, together with
  `isOmegaCentralConfig_triangleCenter`, the explicit circular relative-equilibrium formulas
  `relEquilibriumPos_triangleCenter_*`, and rotating rest-point theorems
  (`isInertialHamiltonSolution_triangleCenter`, `isRotatingSecondOrderSolution_triangleCenter`,
  `rotatingPhaseField4_triangleCenter_eq_zero`).
- `H3`, `H3_isSymm`, `hessianMatrix_potentialVec4_triangleCenter`,
  `fderiv_rotatingPhaseField4_triangleCenter`: the $8 \times 8$ real symmetric potential Hessian
  $H_3(m)$ at $z_0$ and the exact $16 \times 16$ Fréchet Jacobian of `rotatingPhaseField4` at
  $(z_0, 0)$.
- `H3_comm_triS3RealRep`, `triPotEig1`..`triPotEig5`, `triPotDiscr`, `trace_H3`,
  `trace_H3_mul_s3R`, `trace_H3_mul_s3T`, `trace_H3_mul_triS3RealRep_eq`,
  `solve_trace_equations_H3`, `potentialVec4_add_uniform_trans`, `uniform_trans_mem_ker_H3`,
  `triPotReducedM3`, `triSymBasis_conj_H3`, `charpoly_triPotReducedM3`, `charpoly_H3`,
  `det_H3_add_one`: $S_3$-equivariance, trace equations, translation invariance, $3 \times 3$ block
  reduction, shifted determinant identity, and complete characteristic polynomial factorization of
  $H_3(m)$.

## Source correspondence

From `main_rev.tex` (`arXiv:2106.06346`, §4.1, lines 1072–1190):
- Circular relative equilibrium and rotating rest point (lines 1086–1134): `triAngularVel`,
  `isOmegaCentralConfig_triangleCenter`, `relEquilibriumPos_triangleCenter_zero`,
  `relEquilibriumPos_triangleCenter_one`, `relEquilibriumPos_triangleCenter_two`,
  `relEquilibriumPos_triangleCenter_three`, `isInertialHamiltonSolution_triangleCenter`,
  `isRotatingSecondOrderSolution_triangleCenter`, `rotatingPhaseField4_triangleCenter_eq_zero`.
- Potential Hessian $H_3(m)$ and 16D linearization (lines 1135–1159): `H3`,
  `hessianMatrix_potentialVec4_triangleCenter`, `fderiv_rotatingPhaseField4_triangleCenter`.
- $S_3$-equivariance, trace equations (`\label{character}`), and spectrum of $H_3(m)$
  (lines 1160–1190): `H3_comm_triS3RealRep`, `trace_H3`, `trace_H3_mul_s3R`,
  `trace_H3_mul_s3T`, `trace_H3_mul_triS3RealRep_eq`, `solve_trace_equations_H3`,
  `potentialVec4_add_uniform_trans`, `uniform_trans_mem_ker_H3`, `triSymBasis_conj_H3`,
  `triPotEig4_add_one_mul_triPotEig5_add_one`, `det_H3_add_one`, `charpoly_H3`.

## Formalization notes

None in the relative-equilibrium, $H_3(m)$, and $S_3$ trace-spectrum derivation (lines 1072–1190).
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators InnerProductSpace Matrix Polynomial

/-! ### Private $\mathbb{Z}[\sqrt{3}]$ and square-root helpers -/

private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma mul_self_sqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)
private lemma inv_sqrt3 : (Real.sqrt 3)⁻¹ = Real.sqrt 3 * (1 / 3) :=
  mul_left_cancel₀ sqrt3_ne_zero <| by
    rw [mul_inv_cancel₀ sqrt3_ne_zero, ← mul_assoc, mul_self_sqrt3]; norm_num
private lemma cube_sqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  linear_combination Real.sqrt 3 * sq_sqrt3
private lemma fourth_sqrt3 : Real.sqrt 3 ^ 4 = 9 := by
  linear_combination (Real.sqrt 3 ^ 2 + 3) * sq_sqrt3
private lemma fifth_sqrt3 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
  linear_combination Real.sqrt 3 * fourth_sqrt3
private lemma s3BarR_val :
    s3BarR = !![-1 / 2, -Real.sqrt 3 / 2; Real.sqrt 3 / 2, -1 / 2] := rfl
private lemma s3BarT_val : s3BarT = !![1, 0; 0, -1] := rfl

private lemma pairDist4_tc_10 : pairDist4 triangleCenterVec 1 0 = Real.sqrt 3 := by
  rw [pairDist4_comm, pairDist4_tc_01]
private lemma pairDist4_tc_20 : pairDist4 triangleCenterVec 2 0 = Real.sqrt 3 := by
  rw [pairDist4_comm, pairDist4_tc_02]
private lemma pairDist4_tc_21 : pairDist4 triangleCenterVec 2 1 = Real.sqrt 3 := by
  rw [pairDist4_comm, pairDist4_tc_12]
private lemma pairDist4_tc_30 : pairDist4 triangleCenterVec 3 0 = 1 := by
  rw [pairDist4_comm, pairDist4_tc_03]
private lemma pairDist4_tc_31 : pairDist4 triangleCenterVec 3 1 = 1 := by
  rw [pairDist4_comm, pairDist4_tc_13]
private lemma pairDist4_tc_32 : pairDist4 triangleCenterVec 3 2 = 1 := by
  rw [pairDist4_comm, pairDist4_tc_23]

private def z (a b : ℤ) : Zsqrtd 3 := ⟨a, b⟩
private def zAdd (x y : Zsqrtd 3) : Zsqrtd 3 := ⟨x.re + y.re, x.im + y.im⟩
private def zMul (x y : Zsqrtd 3) : Zsqrtd 3 :=
  ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩
private noncomputable def zToReal (x : Zsqrtd 3) : ℝ := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 3

private lemma zToReal_add (x y : Zsqrtd 3) : zToReal (zAdd x y) = zToReal x + zToReal y := by
  simp only [zToReal, zAdd, Int.cast_add]; ring

private lemma zToReal_mul (x y : Zsqrtd 3) : zToReal (zMul x y) = zToReal x * zToReal y := by
  simp only [zToReal, zMul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [sq_sqrt3]

private def zRow8 (a0 a1 a2 a3 a4 a5 a6 a7 : Zsqrtd 3) : Fin 8 → Zsqrtd 3
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7

private def zMat8 (r0 r1 r2 r3 r4 r5 r6 r7 : Fin 8 → Zsqrtd 3) :
    Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  Matrix.of fun
    | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | 5 => r5 | 6 => r6 | 7 => r7

private def zMatMul8 (A B : Matrix (Fin 8) (Fin 8) (Zsqrtd 3)) :
    Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  Matrix.of fun i j ↦
    zAdd (zMul (A i 0) (B 0 j)) (zAdd (zMul (A i 1) (B 1 j))
      (zAdd (zMul (A i 2) (B 2 j)) (zAdd (zMul (A i 3) (B 3 j))
        (zAdd (zMul (A i 4) (B 4 j)) (zAdd (zMul (A i 5) (B 5 j))
          (zAdd (zMul (A i 6) (B 6 j)) (zMul (A i 7) (B 7 j))))))))

private lemma zMat8_ext_decide {A B : Matrix (Fin 8) (Fin 8) (Zsqrtd 3)}
    (h : ((List.finRange 8).all fun i ↦
        (List.finRange 8).all fun j ↦ decide (A i j = B i j)) = true) : A = B := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq] at h
  exact h i trivial j trivial

private noncomputable def zMatToReal8 (A : Matrix (Fin 8) (Fin 8) (Zsqrtd 3)) :
    Matrix (Fin 8) (Fin 8) ℝ := A.map zToReal

private lemma zMatToReal8_mul (A B : Matrix (Fin 8) (Fin 8) (Zsqrtd 3)) :
    zMatToReal8 (zMatMul8 A B) = zMatToReal8 A * zMatToReal8 B := by
  ext i j
  simp only [zMatToReal8, zMatMul8, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    Fin.sum_univ_eight, zToReal_add, zToReal_mul]; ring

private lemma zMatToReal8_transpose (A : Matrix (Fin 8) (Fin 8) (Zsqrtd 3)) :
    (zMatToReal8 A)ᵀ = zMatToReal8 Aᵀ := by ext i j; rfl

/-! ### 1. Circular relative equilibrium & rotating rest point -/

/-- Angular velocity $\omega(m) = \sqrt{\sqrt{3}/3 + m}$ of the equilateral triangle plus center
relative equilibrium. -/
noncomputable def triAngularVel (m : ℝ) : ℝ := Real.sqrt (Real.sqrt 3 / 3 + m)

/-- Definitional equality for `triAngularVel`. -/
lemma triAngularVel_def (m : ℝ) : triAngularVel m = Real.sqrt (Real.sqrt 3 / 3 + m) := by rfl

/-- Positivity of `triAngularVel m` whenever $0 < \sqrt{3}/3 + m$. -/
lemma triAngularVel_pos {m : ℝ} (hm : 0 < Real.sqrt 3 / 3 + m) : 0 < triAngularVel m :=
  Real.sqrt_pos.mpr hm

/-- Positivity of `triAngularVel m` for positive center mass $m > 0$. -/
lemma triAngularVel_pos_of_pos {m : ℝ} (hm : 0 < m) : 0 < triAngularVel m :=
  triAngularVel_pos (by linarith [sqrt3_pos])

/-- Squared angular velocity identity $\omega(m)^2 = \sqrt{3}/3 + m$ whenever
$0 \le \sqrt{3}/3 + m$. -/
lemma sq_triAngularVel {m : ℝ} (hm : 0 ≤ Real.sqrt 3 / 3 + m) :
    triAngularVel m ^ 2 = Real.sqrt 3 / 3 + m :=
  Real.sq_sqrt hm

/-- For every $m > 0$, `triangleCenterConfig` satisfies `IsOmegaCentralConfig` with
angular velocity `triAngularVel m`. -/
theorem isOmegaCentralConfig_triangleCenter {m : ℝ} (hm : 0 < m) :
    IsOmegaCentralConfig (triangleCenterMasses m) (triAngularVel m) triangleCenterConfig := by
  rw [isOmegaCentralConfig_iff_isPlanarCentralConfigWith (triangleCenterMasses_pos hm),
    sq_triAngularVel (by linarith [sqrt3_pos])]
  exact isPlanarCentralConfigWith_triangleCenter hm

/-- Particle $0$ of `relEquilibriumPos (triAngularVel m) triangleCenterConfig t` equals
$(\cos(\omega t), \sin(\omega t))$. -/
theorem relEquilibriumPos_triangleCenter_zero (m t : ℝ) :
    relEquilibriumPos (triAngularVel m) triangleCenterConfig t 0 =
      !₂[Real.cos (triAngularVel m * t), Real.sin (triAngularVel m * t)] := by
  ext c; fin_cases c <;>
    simp [relEquilibriumPos_def, triangleCenterConfig_def, planarRot_apply]

/-- Particle $1$ of `relEquilibriumPos (triAngularVel m) triangleCenterConfig t` equals
$(\cos(\omega t + 2\pi/3), \sin(\omega t + 2\pi/3))$. -/
theorem relEquilibriumPos_triangleCenter_one (m t : ℝ) :
    relEquilibriumPos (triAngularVel m) triangleCenterConfig t 1 =
      !₂[Real.cos (triAngularVel m * t + 2 * Real.pi / 3),
        Real.sin (triAngularVel m * t + 2 * Real.pi / 3)] := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  ext c; fin_cases c <;>
    simp [relEquilibriumPos_def, triangleCenterConfig_def, planarRot_apply, Real.cos_add,
      Real.sin_add, hc, hs]

/-- Particle $2$ of `relEquilibriumPos (triAngularVel m) triangleCenterConfig t` equals
$(\cos(\omega t + 4\pi/3), \sin(\omega t + 4\pi/3))$. -/
theorem relEquilibriumPos_triangleCenter_two (m t : ℝ) :
    relEquilibriumPos (triAngularVel m) triangleCenterConfig t 2 =
      !₂[Real.cos (triAngularVel m * t + 4 * Real.pi / 3),
        Real.sin (triAngularVel m * t + 4 * Real.pi / 3)] := by
  have hc : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hs : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
    ring
  ext c; fin_cases c <;>
    simp [relEquilibriumPos_def, triangleCenterConfig_def, planarRot_apply, Real.cos_add,
      Real.sin_add, hc, hs]

/-- Particle $3$ (the central particle) of `relEquilibriumPos (triAngularVel m)
triangleCenterConfig t` stays at $(0, 0)$. -/
theorem relEquilibriumPos_triangleCenter_three (m t : ℝ) :
    relEquilibriumPos (triAngularVel m) triangleCenterConfig t 3 = 0 := by
  ext c; fin_cases c <;>
    simp [relEquilibriumPos_def, triangleCenterConfig_def, planarRot_apply]

/-- For every $m > 0$, the circular relative-equilibrium ansatz at angular velocity
`triAngularVel m` solves the inertial Hamilton equations. -/
theorem isInertialHamiltonSolution_triangleCenter {m : ℝ} (hm : 0 < m) :
    IsInertialHamiltonSolution (triangleCenterMasses m)
      (relEquilibriumPos (triAngularVel m) triangleCenterConfig)
      (relEquilibriumMom (triangleCenterMasses m) (triAngularVel m) triangleCenterConfig) :=
  (isInertialHamiltonSolution_relEquilibrium_iff (triangleCenterMasses_pos hm)
    (triAngularVel m) triangleCenterConfig).mpr (isOmegaCentralConfig_triangleCenter hm)

/-- For every $m > 0$, the constant configuration `fun _ ↦ triangleCenterConfig` solves the
second-order rotating equations of motion at angular velocity `triAngularVel m`. -/
theorem isRotatingSecondOrderSolution_triangleCenter {m : ℝ} (hm : 0 < m) :
    IsRotatingSecondOrderSolution (triangleCenterMasses m) (triAngularVel m)
      (fun _ ↦ triangleCenterConfig) := by
  refine (exists_isRotatingHamiltonSolution_iff_secondOrder (triangleCenterMasses_pos hm)
    (triAngularVel m) (fun _ ↦ triangleCenterConfig)).mp ?_
  refine ⟨fun _ i ↦ (-triangleCenterMasses m i * triAngularVel m) •
      planarJLin (triangleCenterConfig i), ?_⟩
  exact (isRotatingHamiltonSolution_const_iff (triangleCenterMasses_pos hm)
    (triAngularVel m) triangleCenterConfig _).mpr
    ⟨isOmegaCentralConfig_triangleCenter hm, fun _ ↦ rfl⟩

/-- For every $m > 0$, the rest point `(triangleCenterVec, 0)` is an equilibrium of the
sixteen-dimensional rotating-frame phase vector field `rotatingPhaseField4`. -/
theorem rotatingPhaseField4_triangleCenter_eq_zero {m : ℝ} (hm : 0 < m) :
    rotatingPhaseField4 (triangleCenterMasses m) (triAngularVel m)
      (Fin.append triangleCenterVec (0 : Fin 8 → ℝ)) = 0 := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig triangleCenterVec) := by
    rw [← triangleCenterConfig_def]; exact isCollisionFree_triangleCenterConfig
  have hgrad : gradVec (potentialVec4 (triangleCenterMasses m)) triangleCenterVec =
      -(Real.sqrt 3 / 3 + m) • (fun idx ↦ massVec8 (triangleCenterMasses m) idx *
        triangleCenterVec idx) := by
    ext idx
    rw [gradVec_potentialVec4_apply _ hcf idx, Pi.smul_apply, smul_eq_mul,
      explicitPotentialGrad4_apply, Fin.sum_univ_four]
    fin_cases idx
    all_goals simp [div_eq_mul_inv, pairDist4_tc_10, pairDist4_tc_20, pairDist4_tc_21,
      pairDist4_tc_30, pairDist4_tc_31, pairDist4_tc_32, cube_sqrt3, inv_sqrt3]
    all_goals ring_nf
  rw [rotatingPhaseField4_append, hgrad]
  have hsq : triAngularVel m ^ 2 = Real.sqrt 3 / 3 + m :=
    sq_triAngularVel (by linarith [sqrt3_pos])
  ext i
  refine Fin.addCases (m := 8) (n := 8) (fun k ↦ ?_) (fun k ↦ ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right, Pi.zero_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_zero, smul_zero, zero_add, smul_eq_mul,
      invMassDiag8_mulVec_apply, hsq]
    fin_cases k
    all_goals simp
    all_goals field_simp [hm.ne']
    all_goals ring

/-! ### 2. Fréchet Hessian $H_3(m)$ of $U$ at $z_0$ and 16D linearization -/

/-- Explicit $8 \times 8$ real symmetric Hessian matrix $H_3(m)$ of the Newtonian potential $U$
at the triangle plus center configuration $z_0$. -/
noncomputable def H3 (m : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of
    ![![5 * Real.sqrt 3 / 18 + 2 * m, 0, -5 * Real.sqrt 3 / 36, 1 / 4,
        -5 * Real.sqrt 3 / 36, -1 / 4, -2 * m, 0],
      ![0, -Real.sqrt 3 / 18 - m, 1 / 4, Real.sqrt 3 / 36, -1 / 4, Real.sqrt 3 / 36, 0, m],
      ![-5 * Real.sqrt 3 / 36, 1 / 4, Real.sqrt 3 / 36 - m / 4, -1 / 4 - 3 * Real.sqrt 3 * m / 4,
        Real.sqrt 3 / 9, 0, m / 4, 3 * Real.sqrt 3 * m / 4],
      ![1 / 4, Real.sqrt 3 / 36, -1 / 4 - 3 * Real.sqrt 3 * m / 4,
        7 * Real.sqrt 3 / 36 + 5 * m / 4, 0, -2 * Real.sqrt 3 / 9,
        3 * Real.sqrt 3 * m / 4, -5 * m / 4],
      ![-5 * Real.sqrt 3 / 36, -1 / 4, Real.sqrt 3 / 9, 0, Real.sqrt 3 / 36 - m / 4,
        1 / 4 + 3 * Real.sqrt 3 * m / 4, m / 4, -3 * Real.sqrt 3 * m / 4],
      ![-1 / 4, Real.sqrt 3 / 36, 0, -2 * Real.sqrt 3 / 9, 1 / 4 + 3 * Real.sqrt 3 * m / 4,
        7 * Real.sqrt 3 / 36 + 5 * m / 4, -3 * Real.sqrt 3 * m / 4, -5 * m / 4],
      ![-2 * m, 0, m / 4, 3 * Real.sqrt 3 * m / 4, m / 4, -3 * Real.sqrt 3 * m / 4,
        3 * m / 2, 0],
      ![0, m, 3 * Real.sqrt 3 * m / 4, -5 * m / 4, -3 * Real.sqrt 3 * m / 4, -5 * m / 4, 0,
        3 * m / 2]]

/-- Definitional equality for `H3`. -/
lemma H3_def (m : ℝ) : H3 m = Matrix.of
    ![![5 * Real.sqrt 3 / 18 + 2 * m, 0, -5 * Real.sqrt 3 / 36, 1 / 4,
        -5 * Real.sqrt 3 / 36, -1 / 4, -2 * m, 0],
      ![0, -Real.sqrt 3 / 18 - m, 1 / 4, Real.sqrt 3 / 36, -1 / 4, Real.sqrt 3 / 36, 0, m],
      ![-5 * Real.sqrt 3 / 36, 1 / 4, Real.sqrt 3 / 36 - m / 4, -1 / 4 - 3 * Real.sqrt 3 * m / 4,
        Real.sqrt 3 / 9, 0, m / 4, 3 * Real.sqrt 3 * m / 4],
      ![1 / 4, Real.sqrt 3 / 36, -1 / 4 - 3 * Real.sqrt 3 * m / 4,
        7 * Real.sqrt 3 / 36 + 5 * m / 4, 0, -2 * Real.sqrt 3 / 9,
        3 * Real.sqrt 3 * m / 4, -5 * m / 4],
      ![-5 * Real.sqrt 3 / 36, -1 / 4, Real.sqrt 3 / 9, 0, Real.sqrt 3 / 36 - m / 4,
        1 / 4 + 3 * Real.sqrt 3 * m / 4, m / 4, -3 * Real.sqrt 3 * m / 4],
      ![-1 / 4, Real.sqrt 3 / 36, 0, -2 * Real.sqrt 3 / 9, 1 / 4 + 3 * Real.sqrt 3 * m / 4,
        7 * Real.sqrt 3 / 36 + 5 * m / 4, -3 * Real.sqrt 3 * m / 4, -5 * m / 4],
      ![-2 * m, 0, m / 4, 3 * Real.sqrt 3 * m / 4, m / 4, -3 * Real.sqrt 3 * m / 4,
        3 * m / 2, 0],
      ![0, m, 3 * Real.sqrt 3 * m / 4, -5 * m / 4, -3 * Real.sqrt 3 * m / 4, -5 * m / 4, 0,
        3 * m / 2]] := by rfl

/-- The matrix `H3 m` is symmetric for every $m \in \mathbb{R}$. -/
theorem H3_isSymm (m : ℝ) : (H3 m).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H3_def]

private lemma explicitPotentialHessian4_tc_rows02 (m : ℝ) (i j : Fin 8)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) (hle : i ≤ j) :
    explicitPotentialHessian4 (triangleCenterMasses m) triangleCenterVec i j = H3 m i j := by
  rcases hi with rfl | rfl | rfl <;> fin_cases j
  all_goals try (exfalso; revert hle; decide)
  all_goals simp [explicitPotentialHessian4_apply, Fin.sum_univ_four,
    potentialHessianPairTerm4_def, H3_def, div_eq_mul_inv, pairDist4_tc_10,
    cube_sqrt3, fifth_sqrt3, inv_sqrt3]
  all_goals ring_nf
  all_goals repeat first | rw [cube_sqrt3] | rw [sq_sqrt3]
  all_goals first | ring | (left; trivial)

private lemma explicitPotentialHessian4_tc_rows37 (m : ℝ) (i j : Fin 8)
    (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) (hle : i ≤ j) :
    explicitPotentialHessian4 (triangleCenterMasses m) triangleCenterVec i j = H3 m i j := by
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> fin_cases j
  all_goals try (exfalso; revert hle; decide)
  all_goals simp [explicitPotentialHessian4_apply, Fin.sum_univ_four,
    potentialHessianPairTerm4_def, H3_def, div_eq_mul_inv, pairDist4_tc_10, pairDist4_tc_20,
    pairDist4_tc_21, pairDist4_tc_30, pairDist4_tc_31, pairDist4_tc_32,
    cube_sqrt3, fifth_sqrt3, inv_sqrt3]
  all_goals ring_nf
  all_goals repeat first | rw [cube_sqrt3] | rw [sq_sqrt3]
  all_goals first | ring | (left; trivial)

/-- For every $m \in \mathbb{R}$, the genuine Fréchet Hessian matrix of `potentialVec4` at
`triangleCenterVec` equals `H3 m`. -/
theorem hessianMatrix_potentialVec4_triangleCenter (m : ℝ) :
    hessianMatrix (potentialVec4 (triangleCenterMasses m)) triangleCenterVec = H3 m := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig triangleCenterVec) := by
    rw [← triangleCenterConfig_def]; exact isCollisionFree_triangleCenterConfig
  rw [hessianMatrix_potentialVec4_eq (triangleCenterMasses m) hcf]
  have hentry : ∀ a b : Fin 8, a ≤ b →
      explicitPotentialHessian4 (triangleCenterMasses m) triangleCenterVec a b = H3 m a b := by
    intro a b hab
    fin_cases a
    · exact explicitPotentialHessian4_tc_rows02 m 0 b (Or.inl rfl) hab
    · exact explicitPotentialHessian4_tc_rows02 m 1 b (Or.inr (Or.inl rfl)) hab
    · exact explicitPotentialHessian4_tc_rows02 m 2 b (Or.inr (Or.inr rfl)) hab
    · exact explicitPotentialHessian4_tc_rows37 m 3 b (Or.inl rfl) hab
    · exact explicitPotentialHessian4_tc_rows37 m 4 b (Or.inr (Or.inl rfl)) hab
    · exact explicitPotentialHessian4_tc_rows37 m 5 b (Or.inr (Or.inr (Or.inl rfl))) hab
    · exact explicitPotentialHessian4_tc_rows37 m 6 b (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hab
    · exact explicitPotentialHessian4_tc_rows37 m 7 b (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hab
  ext i j
  rcases le_total i j with hij | hji
  · exact hentry i j hij
  · rw [(explicitPotentialHessian4_isSymm (triangleCenterMasses m) triangleCenterVec).apply j i,
      (H3_isSymm m).apply j i]
    exact hentry j i hji

/-- Exact $16 \times 16$ Fréchet Jacobian identity for `rotatingPhaseField4` at the rest point
`(triangleCenterVec, 0)`. -/
theorem fderiv_rotatingPhaseField4_triangleCenter (m : ℝ) :
    (Matrix.of fun i j ↦
        fderiv ℝ (rotatingPhaseField4 (triangleCenterMasses m) (triAngularVel m))
          (Fin.append triangleCenterVec (0 : Fin 8 → ℝ)) (Pi.single j 1) i) =
      linearizedRotatingMatrix16 (triangleCenterMasses m) (triAngularVel m) (H3 m) := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig triangleCenterVec) := by
    rw [← triangleCenterConfig_def]; exact isCollisionFree_triangleCenterConfig
  rw [fderiv_rotatingPhaseField4_eq_linearizedRotatingMatrix16 (triangleCenterMasses m)
    (triAngularVel m) hcf, hessianMatrix_potentialVec4_triangleCenter]

/-! ### 3. $S_3$-equivariance, trace system, shifted determinant, and spectrum of $H_3(m)$ -/

private def H3Z0 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 0 10) (z 0 0) (z 0 (-5)) (z 9 0) (z 0 (-5)) (z (-9) 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 (-2)) (z 9 0) (z 0 1) (z (-9) 0) (z 0 1) (z 0 0) (z 0 0))
    (zRow8 (z 0 (-5)) (z 9 0) (z 0 1) (z (-9) 0) (z 0 4) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 9 0) (z 0 1) (z (-9) 0) (z 0 7) (z 0 0) (z 0 (-8)) (z 0 0) (z 0 0))
    (zRow8 (z 0 (-5)) (z (-9) 0) (z 0 4) (z 0 0) (z 0 1) (z 9 0) (z 0 0) (z 0 0))
    (zRow8 (z (-9) 0) (z 0 1) (z 0 0) (z 0 (-8)) (z 9 0) (z 0 7) (z 0 0) (z 0 0))
    (fun _ ↦ z 0 0) (fun _ ↦ z 0 0)

private def H3Z1 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 8 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-8) 0) (z 0 0))
    (zRow8 (z 0 0) (z (-4) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 4 0))
    (zRow8 (z 0 0) (z 0 0) (z (-1) 0) (z 0 (-3)) (z 0 0) (z 0 0) (z 1 0) (z 0 3))
    (zRow8 (z 0 0) (z 0 0) (z 0 (-3)) (z 5 0) (z 0 0) (z 0 0) (z 0 3) (z (-5) 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 3) (z 1 0) (z 0 (-3)))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 3) (z 5 0) (z 0 (-3)) (z (-5) 0))
    (zRow8 (z (-8) 0) (z 0 0) (z 1 0) (z 0 3) (z 1 0) (z 0 (-3)) (z 6 0) (z 0 0))
    (zRow8 (z 0 0) (z 4 0) (z 0 3) (z (-5) 0) (z 0 (-3)) (z (-5) 0) (z 0 0) (z 6 0))

private lemma H3_eq_zSqrt3_poly (m : ℝ) :
    H3 m = (1 / 36 : ℝ) • zMatToReal8 H3Z0 + (m / 4 : ℝ) • zMatToReal8 H3Z1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H3_def, H3Z0, H3Z1, z, zMat8, zRow8, zMatToReal8, zToReal] <;> ring

private def s3RZ8 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 (-1)) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 1) (z (-1) 0) (z 0 0) (z 0 0))
    (zRow8 (z (-1) 0) (z 0 (-1)) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 1) (z (-1) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z (-1) 0) (z 0 (-1)) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 1) (z (-1) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 (-1)))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 1) (z (-1) 0))

private def s3TZ8 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 1 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z (-1) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 1 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 1 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 1 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0))

private lemma triS3RealRep_s3R_z :
    (triS3RealRep s3R).1 = (1 / 2 : ℝ) • zMatToReal8 s3RZ8 := by
  rw [triS3RealRep_s3R]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s3RZ8, z, zMat8, zRow8, zMatToReal8, zToReal, s3BarR_val] <;> ring

private lemma triS3RealRep_s3T_z :
    (triS3RealRep s3T).1 = zMatToReal8 s3TZ8 := by
  rw [triS3RealRep_s3T]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s3TZ8, z, zMat8, zRow8, zMatToReal8, zToReal, s3BarT_val]

private lemma comm_H3_s3T (m : ℝ) :
    H3 m * (triS3RealRep s3T).1 = (triS3RealRep s3T).1 * H3 m := by
  have c0 : zMatMul8 H3Z0 s3TZ8 = zMatMul8 s3TZ8 H3Z0 := zMat8_ext_decide rfl
  have c1 : zMatMul8 H3Z1 s3TZ8 = zMatMul8 s3TZ8 H3Z1 := zMat8_ext_decide rfl
  rw [H3_eq_zSqrt3_poly, triS3RealRep_s3T_z]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← zMatToReal8_mul, c0, c1]

private lemma comm_H3_s3R (m : ℝ) :
    H3 m * (triS3RealRep s3R).1 = (triS3RealRep s3R).1 * H3 m := by
  have c0 : zMatMul8 H3Z0 s3RZ8 = zMatMul8 s3RZ8 H3Z0 := zMat8_ext_decide rfl
  have c1 : zMatMul8 H3Z1 s3RZ8 = zMatMul8 s3RZ8 H3Z1 := zMat8_ext_decide rfl
  rw [H3_eq_zSqrt3_poly, triS3RealRep_s3R_z]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← zMatToReal8_mul, c0, c1]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma s3_elem_cases (A : Equiv.Perm (Fin 3)) :
    A = s3I ∨ A = s3R ∨ A = s3R ^ 2 ∨ A = s3T ∨ A = s3T * s3R ∨ A = s3T * s3R ^ 2 := by
  have hmem : A ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))) := Finset.mem_univ A
  rw [s3_univ_eq] at hmem; simpa using hmem

/-- The potential Hessian `H3 m` commutes with `(triS3RealRep A).1` for every $m \in \mathbb{R}$
and every $A \in S_3$. -/
theorem H3_comm_triS3RealRep (m : ℝ) (A : Equiv.Perm (Fin 3)) :
    H3 m * (triS3RealRep A).1 = (triS3RealRep A).1 * H3 m := by
  have hmul : ∀ X Y : Equiv.Perm (Fin 3),
      H3 m * (triS3RealRep X).1 = (triS3RealRep X).1 * H3 m →
      H3 m * (triS3RealRep Y).1 = (triS3RealRep Y).1 * H3 m →
      H3 m * (triS3RealRep (X * Y)).1 = (triS3RealRep (X * Y)).1 * H3 m := by
    intro X Y hX hY
    have hm : (triS3RealRep (X * Y)).1 = (triS3RealRep X).1 * (triS3RealRep Y).1 := by simp
    rw [hm, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc]
  rcases s3_elem_cases A with rfl | rfl | rfl | rfl | rfl | rfl
  · change H3 m * (triS3RealRep 1).1 = (triS3RealRep 1).1 * H3 m; simp
  · exact comm_H3_s3R m
  · rw [sq]; exact hmul s3R s3R (comm_H3_s3R m) (comm_H3_s3R m)
  · exact comm_H3_s3T m
  · exact hmul s3T s3R (comm_H3_s3T m) (comm_H3_s3R m)
  · rw [sq]
    exact hmul s3T (s3R * s3R) (comm_H3_s3T m) (hmul s3R s3R (comm_H3_s3R m) (comm_H3_s3R m))

/-- First eigenvalue $\lambda_1(m) = \frac{2\sqrt{3}}{3} + 2 m$ of $H_3(m)$. -/
noncomputable def triPotEig1 (m : ℝ) : ℝ := 2 * Real.sqrt 3 / 3 + 2 * m
/-- Definitional equality for `triPotEig1`. -/
lemma triPotEig1_def (m : ℝ) : triPotEig1 m = 2 * Real.sqrt 3 / 3 + 2 * m := by rfl

/-- Second eigenvalue $\lambda_2(m) = -\frac{\sqrt{3}}{3} - m$ of $H_3(m)$. -/
noncomputable def triPotEig2 (m : ℝ) : ℝ := -Real.sqrt 3 / 3 - m
/-- Definitional equality for `triPotEig2`. -/
lemma triPotEig2_def (m : ℝ) : triPotEig2 m = -Real.sqrt 3 / 3 - m := by rfl

/-- Zero translation eigenvalue $\lambda_3 = 0$ of $H_3(m)$. -/
def triPotEig3 : ℝ := 0
/-- Definitional equality for `triPotEig3`. -/
lemma triPotEig3_def : triPotEig3 = 0 := by rfl

/-- Discriminant $3 - 18 \sqrt{3} m + 1377 m^2$ appearing in $\lambda_4, \lambda_5$ of
$H_3(m)$. -/
noncomputable def triPotDiscr (m : ℝ) : ℝ := 3 - 18 * Real.sqrt 3 * m + 1377 * m ^ 2
/-- Definitional equality for `triPotDiscr`. -/
lemma triPotDiscr_def (m : ℝ) : triPotDiscr m = 3 - 18 * Real.sqrt 3 * m + 1377 * m ^ 2 := by rfl

/-- Strict positivity $0 < 3 - 18 \sqrt{3} m + 1377 m^2$ for every real $m$. -/
theorem triPotDiscr_pos (m : ℝ) : 0 < triPotDiscr m := by
  have heq : 3 * (1 - 3 * Real.sqrt 3 * m) ^ 2 + 1296 * m ^ 2 = triPotDiscr m := by
    rw [triPotDiscr_def]; ring_nf; rw [sq_sqrt3]; ring
  rw [← heq]
  by_cases hm : m = 0
  · subst hm; norm_num
  · have hm2 : 0 < 1296 * m ^ 2 := by positivity
    have h1 : 0 ≤ 3 * (1 - 3 * Real.sqrt 3 * m) ^ 2 := by positivity
    linarith

/-- Fourth eigenvalue $\lambda_4(m) = \frac{\sqrt{3}}{12} + \frac{5 m}{4} +
\frac{\sqrt{3 - 18\sqrt{3} m + 1377 m^2}}{12}$ of $H_3(m)$. -/
noncomputable def triPotEig4 (m : ℝ) : ℝ :=
  Real.sqrt 3 / 12 + 5 * m / 4 + Real.sqrt (triPotDiscr m) / 12
/-- Definitional equality for `triPotEig4`. -/
lemma triPotEig4_def (m : ℝ) :
    triPotEig4 m = Real.sqrt 3 / 12 + 5 * m / 4 + Real.sqrt (triPotDiscr m) / 12 := by rfl

/-- Fifth eigenvalue $\lambda_5(m) = \frac{\sqrt{3}}{12} + \frac{5 m}{4} -
\frac{\sqrt{3 - 18\sqrt{3} m + 1377 m^2}}{12}$ of $H_3(m)$. -/
noncomputable def triPotEig5 (m : ℝ) : ℝ :=
  Real.sqrt 3 / 12 + 5 * m / 4 - Real.sqrt (triPotDiscr m) / 12
/-- Definitional equality for `triPotEig5`. -/
lemma triPotEig5_def (m : ℝ) :
    triPotEig5 m = Real.sqrt 3 / 12 + 5 * m / 4 - Real.sqrt (triPotDiscr m) / 12 := by rfl

/-- Sum identity $\lambda_4(m) + \lambda_5(m) = \frac{\sqrt{3}}{6} + \frac{5 m}{2}$. -/
theorem triPotEig4_add_triPotEig5 (m : ℝ) :
    triPotEig4 m + triPotEig5 m = Real.sqrt 3 / 6 + 5 * m / 2 := by
  rw [triPotEig4_def, triPotEig5_def]; ring

/-- Product identity $\lambda_4(m) \lambda_5(m) = \frac{\sqrt{3} m}{3} - 8 m^2$. -/
theorem triPotEig4_mul_triPotEig5 (m : ℝ) :
    triPotEig4 m * triPotEig5 m = Real.sqrt 3 * m / 3 - 8 * m ^ 2 := by
  rw [triPotEig4_def, triPotEig5_def]
  have hsq : Real.sqrt (triPotDiscr m) ^ 2 = triPotDiscr m := Real.sq_sqrt (triPotDiscr_pos m).le
  ring_nf; rw [hsq, triPotDiscr_def, sq_sqrt3]; ring

/-- Trace identity $\mathrm{Tr}(H_3(m)) = \frac{2\sqrt{3}}{3} + 6 m$. -/
theorem trace_H3 (m : ℝ) : Matrix.trace (H3 m) = 2 * Real.sqrt 3 / 3 + 6 * m := by
  simp [Matrix.trace, Fin.sum_univ_eight, H3_def]; ring

/-- Trace identity $\mathrm{Tr}(H_3(m) \mathscr{D}(R)) = \frac{\sqrt{3}}{6} - \frac{3 m}{2}$. -/
theorem trace_H3_mul_s3R (m : ℝ) :
    Matrix.trace (H3 m * (triS3RealRep s3R).1) = Real.sqrt 3 / 6 - 3 * m / 2 := by
  rw [Matrix.trace, Fin.sum_univ_eight, triS3RealRep_s3R]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  simp [H3_def, s3BarR_val]; ring_nf

/-- Trace identity $\mathrm{Tr}(H_3(m) \mathscr{D}(T)) = \sqrt{3} + 3 m$. -/
theorem trace_H3_mul_s3T (m : ℝ) :
    Matrix.trace (H3 m * (triS3RealRep s3T).1) = Real.sqrt 3 + 3 * m := by
  rw [Matrix.trace, Fin.sum_univ_eight, triS3RealRep_s3T]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  simp [H3_def, s3BarT_val]; ring

/-- General character trace equation $\mathrm{Tr}(H_3(m) \mathscr{D}(A)) = \lambda_1(m) \chi_1(A) +
\lambda_2(m) \chi_2(A) + (\lambda_3 + \lambda_4(m) + \lambda_5(m)) \chi_3(A)$ for every
$m \in \mathbb{R}$ and $A \in S_3$. -/
theorem trace_H3_mul_triS3RealRep_eq (m : ℝ) (A : Equiv.Perm (Fin 3)) :
    ((Matrix.trace (H3 m * (triS3RealRep A).1) : ℝ) : ℂ) =
      (triPotEig1 m : ℂ) * matCharacter s3Irrep1 A +
        (triPotEig2 m : ℂ) * matCharacter s3Irrep2 A +
        (triPotEig3 : ℂ) * matCharacter s3Irrep3 A +
        (triPotEig4 m : ℂ) * matCharacter s3Irrep3 A +
        (triPotEig5 m : ℂ) * matCharacter s3Irrep3 A := by
  have hconj_tr : ∀ B X : Equiv.Perm (Fin 3),
      Matrix.trace (H3 m * (triS3RealRep (B * X * B⁻¹)).1) =
        Matrix.trace (H3 m * (triS3RealRep X).1) := fun B X ↦ by
    have hm : (triS3RealRep (B * X * B⁻¹)).1 =
        (triS3RealRep B).1 * (triS3RealRep X).1 * ((triS3RealRep B)⁻¹).1 := by
      rw [map_mul, map_mul, map_inv]; rfl
    have heq : H3 m * ((triS3RealRep B).1 * (triS3RealRep X).1 * ((triS3RealRep B)⁻¹).1) =
        (triS3RealRep B).1 * (H3 m * (triS3RealRep X).1) * ((triS3RealRep B)⁻¹).1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, H3_comm_triS3RealRep m B]
      simp only [Matrix.mul_assoc]
    rw [hm, heq, trace_conj_eq]
  have hR2_conj : s3R ^ 2 = s3T * s3R * s3T⁻¹ := by decide
  have hTR_conj : s3T * s3R = s3R * s3T * s3R⁻¹ := by decide
  have hTR2_conj : s3T * s3R ^ 2 = (s3R ^ 2) * s3T * (s3R ^ 2)⁻¹ := by decide
  obtain ⟨c1I, c1R, c1R2, c1T, c1TR, c1TR2⟩ := s3_charTable_irrep1
  obtain ⟨c2I, c2R, c2R2, c2T, c2TR, c2TR2⟩ := s3_charTable_irrep2
  obtain ⟨c3I, c3R, c3R2, c3T, c3TR, c3TR2⟩ := s3_charTable_irrep3
  have hs345 : (triPotEig3 : ℂ) + triPotEig4 m + triPotEig5 m =
      ((Real.sqrt 3 / 6 + 5 * m / 2 : ℝ) : ℂ) := by
    have hR : triPotEig3 + triPotEig4 m + triPotEig5 m = Real.sqrt 3 / 6 + 5 * m / 2 := by
      rw [triPotEig3_def, zero_add, triPotEig4_add_triPotEig5]
    exact_mod_cast hR
  have hrhs : ∀ u v w : ℂ,
      (triPotEig1 m : ℂ) * u + (triPotEig2 m : ℂ) * v +
        (triPotEig3 : ℂ) * w + (triPotEig4 m : ℂ) * w + (triPotEig5 m : ℂ) * w =
      (triPotEig1 m : ℂ) * u + (triPotEig2 m : ℂ) * v +
        ((Real.sqrt 3 / 6 + 5 * m / 2 : ℝ) : ℂ) * w := fun u v w ↦ by
    linear_combination w * hs345
  rw [hrhs]
  rcases s3_elem_cases A with rfl | rfl | rfl | rfl | rfl | rfl
  · have hI : (triS3RealRep s3I).1 = 1 := by change (triS3RealRep 1).1 = 1; simp
    rw [hI, Matrix.mul_one, trace_H3, c1I, c2I, c3I, triPotEig1_def, triPotEig2_def]
    push_cast; ring
  · rw [trace_H3_mul_s3R, c1R, c2R, c3R, triPotEig1_def, triPotEig2_def]; push_cast; ring
  · rw [c1R2, c2R2, c3R2, hR2_conj, hconj_tr s3T s3R, trace_H3_mul_s3R,
      triPotEig1_def, triPotEig2_def]; push_cast; ring
  · rw [trace_H3_mul_s3T, c1T, c2T, c3T, triPotEig1_def, triPotEig2_def]; push_cast; ring
  · rw [c1TR, c2TR, c3TR, hTR_conj, hconj_tr s3R s3T, trace_H3_mul_s3T,
      triPotEig1_def, triPotEig2_def]; push_cast; ring
  · rw [c1TR2, c2TR2, c3TR2, hTR2_conj, hconj_tr (s3R ^ 2) s3T, trace_H3_mul_s3T,
      triPotEig1_def, triPotEig2_def]; push_cast; ring

/-- Solving the three $S_3$ trace equations uniquely determines $\lambda_1$, $\lambda_2$, and
$\lambda_3 + \lambda_4 + \lambda_5$. -/
theorem solve_trace_equations_H3 (m : ℝ) {lam1 lam2 lam3 lam4 lam5 : ℝ}
    (hI : lam1 + lam2 + 2 * (lam3 + lam4 + lam5) = Matrix.trace (H3 m))
    (hR : lam1 + lam2 - (lam3 + lam4 + lam5) = Matrix.trace (H3 m * (triS3RealRep s3R).1))
    (hT : lam1 - lam2 = Matrix.trace (H3 m * (triS3RealRep s3T).1)) :
    lam1 = triPotEig1 m ∧ lam2 = triPotEig2 m ∧
      lam3 + lam4 + lam5 = Real.sqrt 3 / 6 + 5 * m / 2 := by
  rw [trace_H3] at hI; rw [trace_H3_mul_s3R] at hR; rw [trace_H3_mul_s3T] at hT
  rw [triPotEig1_def, triPotEig2_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Uniform planar translation invariance of `potentialVec4`: adding `(a, b)` to every particle
leaves `potentialVec4` unchanged. -/
theorem potentialVec4_add_uniform_trans (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (a b : ℝ) :
    potentialVec4 m
        (z + (a • ![1, 0, 1, 0, 1, 0, 1, 0] + b • ![0, 1, 0, 1, 0, 1, 0, 1])) =
      potentialVec4 m z := by
  rw [potentialVec4_eq_six_terms, potentialVec4_eq_six_terms]
  have hd : ∀ p q : Fin 4,
      pairDist4 (z + (a • ![1, 0, 1, 0, 1, 0, 1, 0] + b • ![0, 1, 0, 1, 0, 1, 0, 1])) p q =
        pairDist4 z p q := by
    intro p q
    rw [pairDist4_def, pairDist4_def]
    fin_cases p <;> fin_cases q <;> simp
  rw [hd 0 1, hd 0 2, hd 0 3, hd 1 2, hd 1 3, hd 2 3]

/-- Uniform $x$- and $y$-translation vectors belong to $\ker(H_3(m))$ for every
$m \in \mathbb{R}$. -/
theorem uniform_trans_mem_ker_H3 (m : ℝ) :
    (![1, 0, 1, 0, 1, 0, 1, 0] : Fin 8 → ℝ) ∈ LinearMap.ker (H3 m).mulVecLin ∧
      (![0, 1, 0, 1, 0, 1, 0, 1] : Fin 8 → ℝ) ∈ LinearMap.ker (H3 m).mulVecLin := by
  constructor <;>
    (rw [LinearMap.mem_ker]; change H3 m *ᵥ _ = 0; ext i; fin_cases i <;>
      simp [H3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring)

/-- Reduced $3 \times 3$ real symmetric block $M_{3,\mathrm{pot}}(m)$ arising on the
$\mathscr{D}_3$-isotypic component of $H_3(m)$. -/
noncomputable def triPotReducedM3 (m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![m / 2, 3 * m / 2, -Real.sqrt 3 * m / 2],
      ![3 * m / 2, Real.sqrt 3 / 6 + m / 2, -3 * Real.sqrt 3 * m / 2],
      ![-Real.sqrt 3 * m / 2, -3 * Real.sqrt 3 * m / 2, 3 * m / 2]]

/-- Definitional equality for `triPotReducedM3`. -/
lemma triPotReducedM3_def (m : ℝ) :
    triPotReducedM3 m = Matrix.of
      ![![m / 2, 3 * m / 2, -Real.sqrt 3 * m / 2],
        ![3 * m / 2, Real.sqrt 3 / 6 + m / 2, -3 * Real.sqrt 3 * m / 2],
        ![-Real.sqrt 3 * m / 2, -3 * Real.sqrt 3 * m / 2, 3 * m / 2]] := by rfl

private def triSymBasisZ : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 2 0) (z 0 0) (z 2 0) (z 2 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 2 0) (z 0 0) (z 0 0) (z 0 0) (z 2 0) (z (-2) 0) (z 0 0))
    (zRow8 (z (-1) 0) (z 0 (-1)) (z 2 0) (z (-1) 0) (z 0 0) (z 0 0) (z 0 (-1)) (z 0 0))
    (zRow8 (z 0 1) (z (-1) 0) (z 0 0) (z 0 (-1)) (z 0 0) (z 2 0) (z 1 0) (z 0 0))
    (zRow8 (z (-1) 0) (z 0 1) (z 2 0) (z (-1) 0) (z 0 0) (z 0 0) (z 0 1) (z 0 0))
    (zRow8 (z 0 (-1)) (z (-1) 0) (z 0 0) (z 0 1) (z 0 0) (z 2 0) (z 1 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 2) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 2))

private lemma triSymBasis_eq_zSqrt3 :
    triSymBasis = ((1 / 2 : ℝ) * (Real.sqrt 3)⁻¹) • zMatToReal8 triSymBasisZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [triSymBasis_def, triSymBasisZ, z, zMat8, zRow8, zMatToReal8, zToReal, inv_sqrt3] <;>
    ring_nf <;> (repeat rw [sq_sqrt3]) <;> ring

private def SH3SZ0 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 0 288) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 (-144)) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (fun _ ↦ z 0 0)
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 72) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (fun _ ↦ z 0 0) (fun _ ↦ z 0 0)
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 72) (z 0 0))
    (fun _ ↦ z 0 0)

private def SH3SZ1 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 96 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z (-48) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 24 0) (z 72 0) (z 0 (-24)) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 72 0) (z 24 0) (z 0 (-72)) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 (-24)) (z 0 (-72)) (z 72 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 24 0) (z 72 0) (z 0 (-24)))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 72 0) (z 24 0) (z 0 (-72)))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 (-24)) (z 0 (-72)) (z 72 0))

private lemma e26s0 : (finSumFinEquiv (m := 2) (n := 6)).symm 0 = Sum.inl 0 := by decide
private lemma e26s1 : (finSumFinEquiv (m := 2) (n := 6)).symm 1 = Sum.inl 1 := by decide
private lemma e26s2 : (finSumFinEquiv (m := 2) (n := 6)).symm 2 = Sum.inr 0 := by decide
private lemma e26s3 : (finSumFinEquiv (m := 2) (n := 6)).symm 3 = Sum.inr 1 := by decide
private lemma e26s4 : (finSumFinEquiv (m := 2) (n := 6)).symm 4 = Sum.inr 2 := by decide
private lemma e26s5 : (finSumFinEquiv (m := 2) (n := 6)).symm 5 = Sum.inr 3 := by decide
private lemma e26s6 : (finSumFinEquiv (m := 2) (n := 6)).symm 6 = Sum.inr 4 := by decide
private lemma e26s7 : (finSumFinEquiv (m := 2) (n := 6)).symm 7 = Sum.inr 5 := by decide
private lemma e33s0 : (finSumFinEquiv (m := 3) (n := 3)).symm 0 = Sum.inl 0 := by decide
private lemma e33s1 : (finSumFinEquiv (m := 3) (n := 3)).symm 1 = Sum.inl 1 := by decide
private lemma e33s2 : (finSumFinEquiv (m := 3) (n := 3)).symm 2 = Sum.inl 2 := by decide
private lemma e33s3 : (finSumFinEquiv (m := 3) (n := 3)).symm 3 = Sum.inr 0 := by decide
private lemma e33s4 : (finSumFinEquiv (m := 3) (n := 3)).symm 4 = Sum.inr 1 := by decide
private lemma e33s5 : (finSumFinEquiv (m := 3) (n := 3)).symm 5 = Sum.inr 2 := by decide

/-- Conjugating `H3 m` by `triSymBasis` block-diagonalizes `H3 m` into
$\mathrm{diag}(\lambda_1(m), \lambda_2(m))$ and two copies of `triPotReducedM3 m`. -/
theorem triSymBasis_conj_H3 (m : ℝ) :
    triSymBasisᵀ * H3 m * triSymBasis =
      Matrix.reindex (finSumFinEquiv (m := 2) (n := 6)) (finSumFinEquiv (m := 2) (n := 6))
        (Matrix.fromBlocks (Matrix.diagonal ![triPotEig1 m, triPotEig2 m]) 0 0
          (Matrix.reindex (finSumFinEquiv (m := 3) (n := 3)) (finSumFinEquiv (m := 3) (n := 3))
            (Matrix.fromBlocks (triPotReducedM3 m) 0 0 (triPotReducedM3 m)))) := by
  have hb0 : zMatMul8 (zMatMul8 triSymBasisZᵀ H3Z0) triSymBasisZ = SH3SZ0 := zMat8_ext_decide rfl
  have hb1 : zMatMul8 (zMatMul8 triSymBasisZᵀ H3Z1) triSymBasisZ = SH3SZ1 := zMat8_ext_decide rfl
  have hLHS : triSymBasisᵀ * H3 m * triSymBasis =
      (1 / 432 : ℝ) • zMatToReal8 SH3SZ0 + (m / 48 : ℝ) • zMatToReal8 SH3SZ1 := by
    rw [triSymBasis_eq_zSqrt3, H3_eq_zSqrt3_poly]
    simp only [Matrix.transpose_smul, zMatToReal8_transpose, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.add_mul, ← zMatToReal8_mul, hb0, hb1]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, inv_sqrt3]
    ring_nf; rw [sq_sqrt3]; ring
  rw [hLHS]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SH3SZ0, SH3SZ1, z, zMat8, zRow8, zMatToReal8, zToReal, triPotEig1_def, triPotEig2_def,
      triPotReducedM3_def, e26s0, e26s1, e26s2, e26s3, e26s4, e26s5, e26s6, e26s7,
      e33s0, e33s1, e33s2, e33s3, e33s4, e33s5] <;> ring

/-- Exact identity $(\lambda_4(m) + 1)(\lambda_5(m) + 1) = \frac{3}{18}(2\sqrt{3} m - 48 m^2 +
\sqrt{3} + 15 m + 6)$ for every real $m$. -/
theorem triPotEig4_add_one_mul_triPotEig5_add_one (m : ℝ) :
    (triPotEig4 m + 1) * (triPotEig5 m + 1) =
      (3 / 18 : ℝ) * (2 * Real.sqrt 3 * m - 48 * m ^ 2 + Real.sqrt 3 + 15 * m + 6) := by
  have hsum := triPotEig4_add_triPotEig5 m
  have hprod := triPotEig4_mul_triPotEig5 m
  linear_combination hprod + hsum

/-- Characteristic polynomial of the $3 \times 3$ block `triPotReducedM3 m`. -/
theorem charpoly_triPotReducedM3 (m : ℝ) :
    (triPotReducedM3 m).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (triPotEig4 m)) *
        (Polynomial.X - Polynomial.C (triPotEig5 m)) := by
  have hsum := triPotEig4_add_triPotEig5 m
  have hprod := triPotEig4_mul_triPotEig5 m
  set M := triPotReducedM3 m
  have hc1 : M 0 0 + M 1 1 + M 2 2 = triPotEig4 m + triPotEig5 m := by
    rw [hsum]; simp [M, triPotReducedM3_def]; ring
  have hc2 : M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
      M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1 = triPotEig4 m * triPotEig5 m := by
    rw [hprod]; simp [M, triPotReducedM3_def]; ring_nf; rw [sq_sqrt3]; ring
  have hc3 : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 1 0 * (M 0 1 * M 2 2 - M 0 2 * M 2 1) +
      M 2 0 * (M 0 1 * M 1 2 - M 0 2 * M 1 1) = 0 := by
    simp [M, triPotReducedM3_def]; ring_nf; simp only [sq_sqrt3, cube_sqrt3]; ring
  have hcp : M.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (M 0 0 + M 1 1 + M 2 2) * Polynomial.X ^ 2 +
        Polynomial.C (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
          M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1) * Polynomial.X -
        Polynomial.C (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
          M 1 0 * (M 0 1 * M 2 2 - M 0 2 * M 2 1) +
          M 2 0 * (M 0 1 * M 1 2 - M 0 2 * M 1 1)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
      Matrix.charmatrix_apply_ne, map_add, map_sub, map_mul]
    ring
  rw [hcp, hc1, hc2, hc3]; simp only [map_add, map_mul, map_zero]; ring

/-- Exact characteristic polynomial factorization of $H_3(m)$ over $\mathbb{R}$. -/
theorem charpoly_H3 (m : ℝ) :
    (H3 m).charpoly =
      (Polynomial.X - Polynomial.C (triPotEig1 m)) *
        (Polynomial.X - Polynomial.C (triPotEig2 m)) *
        Polynomial.X ^ 2 *
        (Polynomial.X - Polynomial.C (triPotEig4 m)) ^ 2 *
        (Polynomial.X - Polynomial.C (triPotEig5 m)) ^ 2 := by
  have hconj : (triSymBasisᵀ * H3 m * triSymBasis).charpoly = (H3 m).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, triSymBasis_mul_transpose_self,
      Matrix.one_mul]
  rw [← hconj, triSymBasis_conj_H3, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal, Fin.prod_univ_two,
    charpoly_triPotReducedM3]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Shifted determinant formula $\det(H_3(m) + I_8) = (\lambda_1(m) + 1)(\lambda_2(m) + 1)
\bigl((\lambda_4(m) + 1)(\lambda_5(m) + 1)\bigr)^2$. -/
theorem det_H3_add_one (m : ℝ) :
    (H3 m + 1).det =
      (triPotEig1 m + 1) * (triPotEig2 m + 1) *
        ((triPotEig4 m + 1) * (triPotEig5 m + 1)) ^ 2 := by
  have h1 : ((H3 m).charpoly).eval (-1) =
      (triPotEig1 m + 1) * (triPotEig2 m + 1) *
        ((triPotEig4 m + 1) * (triPotEig5 m + 1)) ^ 2 := by
    rw [charpoly_H3]; simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]; ring
  have h2 : ((H3 m).charpoly).eval (-1) = (H3 m + 1).det := by
    rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar (Fin 8) (-1 : ℝ) - H3 m = -(H3 m + 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.scalar_apply]; ring
      · simp [Matrix.scalar_apply, hij]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
    norm_num
  linarith

end Papers.arxiv_2106_06346
