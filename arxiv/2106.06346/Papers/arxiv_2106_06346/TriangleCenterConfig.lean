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

public import Mathlib.Algebra.Polynomial.RingDivision
public import Papers.arxiv_2106_06346.Preliminaries
public import Papers.arxiv_2106_06346.PotentialHessian
public import Papers.arxiv_2106_06346.CharacterTables
public import Papers.arxiv_2106_06346.EquivariantSpectral

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# The Center + Equilateral Triangle Four-Body Central Configuration

This module formalizes the center plus equilateral triangle planar four-body central configuration,
its $S_3$-equivariant Hessian reduction, its characteristic cubic, and Palmore's degeneracy theorem
from Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body problem via group representations*
(`arXiv:2106.06346`), in Lean under standard Lean axioms.

## Main declarations

- `triangleCenterMasses`, `triangleCenterVec`, `triangleCenterConfig`: mass vector $(1, 1, 1, m)$,
  vector $z_0 \in \mathbb{R}^8$, and planar configuration with $I = 3/2$, $U = \sqrt{3} + 3 m$,
  multiplier $-(\sqrt{3}/3 + m)$, and vanishing Fréchet gradients of $\sqrt{I}\, U$ and
  $\sqrt{2 I}\, U$.
- `H2`, `hessianMatrix_sqrtTwoInertia_triangleCenter`: explicit $8 \times 8$ symmetric matrix
  $H_2(m)$ equal to the Fréchet Hessian of $\sqrt{2 I}\, U$ at $z_0$.
- `triS3RealRep`, `triS3Rep`: degree-$8$ real and complex representations $\mathscr{D}$ of $S_3$,
  character values $(8, -1, 0)$, multiplicities $(1, 1, 3)$, and equivalence
  $\mathscr{D} \sim \mathscr{D}_1 \oplus \mathscr{D}_2 \oplus 3\mathscr{D}_3$.
- `H2_comm_triS3RealRep`, `triSymBasis`, `triReducedM3`, `triSymBasis_conj_H2`: $S_3$-invariance of
  $H_2(m)$, orthogonal basis `triSymBasis`, and block-diagonal reduction via `triReducedM3 m`.
- `triF1`, `triF2`, `triF3`, `triCubic`, `charpoly_H2`, `exists_real_eigenvalues_H2`: trace
  equations, cubic coefficients, $(H_2(m)).\mathrm{charpoly} = X^2 (\mathrm{triCubic}\, m)^2$, and
  real eigenvalues $\lambda_3, \lambda_4, \lambda_5$ with $\sqrt{a_6} = |f_3(m)|$.
- `IsDegenerateCentralConfigHessian`, `palmoreMass`, `isDegenerate_H2_iff`: degeneracy via root
  multiplicity $> 2$ (equivalently $\dim \ker H > 2$) and Palmore's critical mass $m^*$.

## Source correspondence

From `main_rev.tex` (`arXiv:2106.06346`, §3.3, lines 842–1070):
- Configuration $z_0$, $I$, $U$, critical point (lines 842–865): `triangleCenterConfig`,
  `inertiaVec4_triangleCenter`, `potentialVec4_triangleCenter`,
  `isPlanarCentralConfigWith_triangleCenter`, `fderiv_scaledPotential_triangleCenter`.
- Hessian $H_2(m)$ (lines 864–876): `H2`, `hessianMatrix_sqrtTwoInertia_triangleCenter`.
- $S_3$ action, Table 5, decomposition (lines 877–970): `triS3RealRep`, `triS3Rep`,
  `charInner_triS3Rep_s3IrrepFamily`, `matCharacter_triS3Rep_eq`, `triS3Rep_equiv_multiSum`.
- Trace equations (`\label{character}`) and cubic $f_1, f_2, f_3$ (lines 971–1050):
  `H2_comm_triS3RealRep`, `triSymBasis_conj_H2`, `trace_H2_mul_triS3RealRep_eq`,
  `charpoly_triReducedM3`, `charpoly_H2`, `exists_real_eigenvalues_H2`.
- Palmore's mass $m^*$ (lines 1059–1069): `IsDegenerateCentralConfigHessian`, `palmoreMass`,
  `triF3_eq_zero_iff`, `isDegenerate_H2_iff`, `rootMultiplicity_zero_charpoly_H2_palmoreMass`.

## Formalization notes

In §3.3 of `arXiv:2106.06346` (`main_rev.tex`):
1. Line 873, entry $(6, 8)$ of $H_2$ prints $-\frac{5\sqrt{3}}{4}$, omitting $m$ (`H2Displayed`).
2. Line 1024 writes $\lambda_3 \lambda_4 \lambda_5 = \sqrt{a_6}$; in general $\sqrt{a_6} =
   |f_3(m)|$, with $f_3(1) = 6 - 6\sqrt{3} < 0$ (`triF3_one_ne_sqrt_coeff_two`).
3. Line 1044 writes $\lambda_1, \lambda_2, \lambda_3$ for the cubic roots instead of
   $\lambda_3, \lambda_4, \lambda_5$ (`eval_zero_triCubic_one_ne_zero`).
4. Lines 1064–1065: at $m = m^*$, the squared factor $(\mathrm{triCubic}\, m^*)^2$ gives
   $H_2(m^*)$ zero-eigenvalue multiplicity $4$ (`rootMultiplicity_zero_charpoly_H2_palmoreMass`).
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators InnerProductSpace Matrix Polynomial

/-! ### Algebraic and $\mathbb{Z}[\sqrt{3}]$ matrix helpers -/

private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma mul_self_sqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)
@[simp] private lemma cube_sqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  linear_combination Real.sqrt 3 * sq_sqrt3
@[simp] private lemma fourth_sqrt3 : Real.sqrt 3 ^ 4 = 9 := by
  linear_combination (Real.sqrt 3 ^ 2 + 3) * sq_sqrt3
@[simp] private lemma fifth_sqrt3 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
  linear_combination Real.sqrt 3 * fourth_sqrt3
@[simp] private lemma inv_sqrt3 : (Real.sqrt 3)⁻¹ = Real.sqrt 3 * (1 / 3) :=
  mul_left_cancel₀ sqrt3_ne_zero <| by
    rw [mul_inv_cancel₀ sqrt3_ne_zero, ← mul_assoc, mul_self_sqrt3]; norm_num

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

/-! ### Equilateral triangle + center configuration and critical-point properties -/

/-- Mass vector $(1, 1, 1, m)$ for three unit-mass vertex particles and a central fourth particle
of mass $m$. -/
def triangleCenterMasses (m : ℝ) : Fin 4 → ℝ := ![1, 1, 1, m]
/-- Definitional equality for `triangleCenterMasses`. -/
lemma triangleCenterMasses_def (m : ℝ) : triangleCenterMasses m = ![1, 1, 1, m] := by rfl
/-- Mass of vertex particle $0$. -/
@[simp, grind =] lemma triangleCenterMasses_zero (m : ℝ) : triangleCenterMasses m 0 = 1 := by rfl
/-- Mass of vertex particle $1$. -/
@[simp, grind =] lemma triangleCenterMasses_one (m : ℝ) : triangleCenterMasses m 1 = 1 := by rfl
/-- Mass of vertex particle $2$. -/
@[simp, grind =] lemma triangleCenterMasses_two (m : ℝ) : triangleCenterMasses m 2 = 1 := by rfl
/-- Mass of the central particle $3$. -/
@[simp, grind =] lemma triangleCenterMasses_three (m : ℝ) : triangleCenterMasses m 3 = m := by rfl

/-- Strict positivity of all four particle masses whenever $0 < m$. -/
lemma triangleCenterMasses_pos {m : ℝ} (hm : 0 < m) (i : Fin 4) :
    0 < triangleCenterMasses m i := by fin_cases i <;> simp [hm]

/-- Flattened eight-component vector
$z_0 = (1, 0, -1/2, \sqrt{3}/2, -1/2, -\sqrt{3}/2, 0, 0) \in \mathbb{R}^8$ describing the
equilateral triangle plus center configuration. -/
noncomputable def triangleCenterVec : Fin 8 → ℝ :=
  ![1, 0, -1 / 2, Real.sqrt 3 / 2, -1 / 2, -Real.sqrt 3 / 2, 0, 0]
/-- Definitional equality for `triangleCenterVec`. -/
lemma triangleCenterVec_def :
    triangleCenterVec = ![1, 0, -1 / 2, Real.sqrt 3 / 2, -1 / 2, -Real.sqrt 3 / 2, 0, 0] := by rfl

/-- Coordinate $0$ of `triangleCenterVec`. -/
@[simp, grind =] lemma triangleCenterVec_zero : triangleCenterVec 0 = 1 := by rfl
/-- Coordinate $1$ of `triangleCenterVec`. -/
@[simp, grind =] lemma triangleCenterVec_one : triangleCenterVec 1 = 0 := by rfl
/-- Coordinate $2$ of `triangleCenterVec`. -/
@[simp, grind =] lemma triangleCenterVec_two : triangleCenterVec 2 = -1 / 2 := by rfl
/-- Coordinate $3$ of `triangleCenterVec`. -/
@[simp, grind =] lemma triangleCenterVec_three : triangleCenterVec 3 = Real.sqrt 3 / 2 := by rfl
/-- Coordinate $4$ of `triangleCenterVec`. -/
@[simp, grind =] lemma triangleCenterVec_four : triangleCenterVec 4 = -1 / 2 := by rfl
/-- Coordinate $5$ of `triangleCenterVec`. -/
@[simp, grind =] lemma triangleCenterVec_five : triangleCenterVec 5 = -Real.sqrt 3 / 2 := by rfl
/-- Coordinate $6$ of `triangleCenterVec`. -/
@[simp, grind =] lemma triangleCenterVec_six : triangleCenterVec 6 = 0 := by rfl
/-- Coordinate $7$ of `triangleCenterVec`. -/
@[simp, grind =] lemma triangleCenterVec_seven : triangleCenterVec 7 = 0 := by rfl

/-- Planar four-body configuration corresponding to `triangleCenterVec`. -/
noncomputable def triangleCenterConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  vec8EquivConfig triangleCenterVec
/-- Definitional equality for `triangleCenterConfig`. -/
lemma triangleCenterConfig_def :
    triangleCenterConfig = vec8EquivConfig triangleCenterVec := by rfl

/-- Side length `pairDist4 triangleCenterVec 0 1 = √3` between outer vertices $0$ and $1$. -/
@[simp] theorem pairDist4_tc_01 : pairDist4 triangleCenterVec 0 1 = Real.sqrt 3 := by
  rw [pairDist4_def]; simp; congr 1; linear_combination (1 / 4 : ℝ) * sq_sqrt3
/-- Side length `pairDist4 triangleCenterVec 0 2 = √3` between outer vertices $0$ and $2$. -/
@[simp] theorem pairDist4_tc_02 : pairDist4 triangleCenterVec 0 2 = Real.sqrt 3 := by
  rw [pairDist4_def]; simp; congr 1; linear_combination (1 / 4 : ℝ) * sq_sqrt3
/-- Side length `pairDist4 triangleCenterVec 1 2 = √3` between outer vertices $1$ and $2$. -/
@[simp] theorem pairDist4_tc_12 : pairDist4 triangleCenterVec 1 2 = Real.sqrt 3 := by
  rw [pairDist4_def]; simp; congr 1; linear_combination sq_sqrt3
/-- Distance `pairDist4 triangleCenterVec 0 3 = 1` from outer vertex $0$ to center $3$. -/
@[simp] theorem pairDist4_tc_03 : pairDist4 triangleCenterVec 0 3 = 1 := by
  rw [pairDist4_def]; simp
/-- Distance `pairDist4 triangleCenterVec 1 3 = 1` from outer vertex $1$ to center $3$. -/
@[simp] theorem pairDist4_tc_13 : pairDist4 triangleCenterVec 1 3 = 1 := by
  rw [pairDist4_def]; simp; linear_combination (1 / 4 : ℝ) * sq_sqrt3
/-- Distance `pairDist4 triangleCenterVec 2 3 = 1` from outer vertex $2$ to center $3$. -/
@[simp] theorem pairDist4_tc_23 : pairDist4 triangleCenterVec 2 3 = 1 := by
  rw [pairDist4_def]; simp; linear_combination (1 / 4 : ℝ) * sq_sqrt3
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

/-- The equilateral triangle plus center configuration `triangleCenterConfig` is collision-free. -/
theorem isCollisionFree_triangleCenterConfig : Dynamics.IsCollisionFree triangleCenterConfig := by
  rw [Dynamics.isCollisionFree_iff]
  intro a b hab heq
  have hnorm : pairDist4 triangleCenterVec a b = 0 := by
    rw [← norm_vec8EquivConfig_sub, ← triangleCenterConfig_def, heq, sub_self, norm_zero]
  fin_cases a <;> fin_cases b
  all_goals try exact hab rfl
  all_goals simp [pairDist4_tc_10, pairDist4_tc_20, pairDist4_tc_21, pairDist4_tc_30,
    pairDist4_tc_31, pairDist4_tc_32] at hnorm

private lemma massNormSq_triangleCenter (m : ℝ) :
    Dynamics.massNormSq (triangleCenterMasses m) (vec8EquivConfig triangleCenterVec) = 3 := by
  rw [massNormSq_vec8EquivConfig_eq_four_terms]; simp; linear_combination (1 / 2 : ℝ) * sq_sqrt3

private lemma massNormSq_triangleCenter_pos (m : ℝ) :
    0 < Dynamics.massNormSq (triangleCenterMasses m) (vec8EquivConfig triangleCenterVec) := by
  rw [massNormSq_triangleCenter]; norm_num

/-- For every $m \in \mathbb{R}$, `inertiaVec4` at `triangleCenterVec` equals $3 / 2$. -/
theorem inertiaVec4_triangleCenter (m : ℝ) :
    inertiaVec4 (triangleCenterMasses m) triangleCenterVec = 3 / 2 := by
  rw [inertiaVec4_def, massNormSq_triangleCenter]; norm_num

/-- For every $m \in \mathbb{R}$, `momentOfInertia` of `triangleCenterConfig` equals $3 / 2$. -/
theorem momentOfInertia_triangleCenter (m : ℝ) :
    momentOfInertia (triangleCenterMasses m) triangleCenterConfig = 3 / 2 := by
  rw [momentOfInertia_eq_half_massNormSq, triangleCenterConfig_def, massNormSq_triangleCenter]
  norm_num

/-- For every $m \in \mathbb{R}$, `potentialVec4` at `triangleCenterVec` equals
$\sqrt{3} + 3 m$. -/
theorem potentialVec4_triangleCenter (m : ℝ) :
    potentialVec4 (triangleCenterMasses m) triangleCenterVec = Real.sqrt 3 + 3 * m := by
  rw [potentialVec4_eq_six_terms]
  simp only [triangleCenterMasses_zero, triangleCenterMasses_one, triangleCenterMasses_two,
    triangleCenterMasses_three, pairDist4_tc_01, pairDist4_tc_02, pairDist4_tc_03,
    pairDist4_tc_12, pairDist4_tc_13, pairDist4_tc_23, div_eq_mul_inv, inv_sqrt3]; ring

/-- For every $m \in \mathbb{R}$, `Dynamics.newtonianPotential` at `triangleCenterConfig` equals
$\sqrt{3} + 3 m$. -/
theorem newtonianPotential_triangleCenter (m : ℝ) :
    Dynamics.newtonianPotential (triangleCenterMasses m) triangleCenterConfig =
      Real.sqrt 3 + 3 * m := by
  rw [triangleCenterConfig_def, ← potentialVec4_def, potentialVec4_triangleCenter]

private lemma explicitPotentialGrad4_triangleCenter (m : ℝ) (idx : Fin 8) :
    explicitPotentialGrad4 (triangleCenterMasses m) triangleCenterVec idx =
      -(Real.sqrt 3 / 3 + m) * massVec8 (triangleCenterMasses m) idx * triangleCenterVec idx := by
  rw [explicitPotentialGrad4_apply, Fin.sum_univ_four]; fin_cases idx <;>
    simp [div_eq_mul_inv, pairDist4_tc_10, pairDist4_tc_20, pairDist4_tc_21,
      pairDist4_tc_30, pairDist4_tc_31, pairDist4_tc_32] <;> ring

/-- For every $m \in \mathbb{R}$, the coordinate Fréchet gradient of
`sqrtTwoInertiaPotentialVec4` ($\sqrt{2 I}\, U$) vanishes at `triangleCenterVec`. -/
theorem gradVec_sqrtTwoInertiaPotentialVec4_triangleCenter (m : ℝ) :
    gradVec (sqrtTwoInertiaPotentialVec4 (triangleCenterMasses m)) triangleCenterVec = 0 := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig triangleCenterVec) := by
    rw [← triangleCenterConfig_def]; exact isCollisionFree_triangleCenterConfig
  ext idx
  rw [Pi.zero_apply,
    gradVec_sqrtTwoInertiaPotentialVec4 (triangleCenterMasses m) hcf
      (massNormSq_triangleCenter_pos m) idx]
  dsimp only
  rw [massNormSq_triangleCenter, potentialVec4_triangleCenter,
    explicitPotentialGrad4_triangleCenter, div_eq_mul_inv, inv_sqrt3]
  ring

/-- For every $m \in \mathbb{R}$, the coordinate Fréchet gradient of `scaledPotentialVec4`
($\sqrt{I}\, U$) vanishes at `triangleCenterVec`. -/
theorem gradVec_scaledPotentialVec4_triangleCenter (m : ℝ) :
    gradVec (scaledPotentialVec4 (triangleCenterMasses m)) triangleCenterVec = 0 :=
  (gradVec_scaledPotentialVec4_eq_zero_iff (triangleCenterMasses m) triangleCenterVec).mpr
    (gradVec_sqrtTwoInertiaPotentialVec4_triangleCenter m)

/-- For every $m > 0$, `triangleCenterConfig` is a planar central configuration with multiplier
$\lambda = -(\sqrt{3} / 3 + m)$. -/
theorem isPlanarCentralConfigWith_triangleCenter {m : ℝ} (hm : 0 < m) :
    IsPlanarCentralConfigWith (triangleCenterMasses m) triangleCenterConfig
      (-(Real.sqrt 3 / 3 + m)) := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig triangleCenterVec) := by
    rw [← triangleCenterConfig_def]; exact isCollisionFree_triangleCenterConfig
  rw [isPlanarCentralConfigWith_iff_newtonianGrad (triangleCenterMasses_pos hm)]
  refine ⟨isCollisionFree_triangleCenterConfig, ?_⟩
  set w := Dynamics.newtonianGrad (triangleCenterMasses m) triangleCenterConfig -
    (-(Real.sqrt 3 / 3 + m)) • triangleCenterConfig
  have hw_inner : ∀ v : Fin 8 → ℝ,
      Dynamics.massInner (triangleCenterMasses m) w (vec8EquivConfig v) = 0 := by
    intro v
    rw [Dynamics.massInner_sub_left, Dynamics.massInner_smul_left]
    have hf := (hasFDerivAt_potentialVec4 (triangleCenterMasses m) hcf).fderiv
    have happ : fderiv ℝ (potentialVec4 (triangleCenterMasses m)) triangleCenterVec v =
        Dynamics.massInner (triangleCenterMasses m)
          (Dynamics.newtonianGrad (triangleCenterMasses m) triangleCenterConfig)
          (vec8EquivConfig v) := by
      rw [hf, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Dynamics.massInnerSL_apply, ← triangleCenterConfig_def]
    rw [← happ, fderiv_apply_eq_sum_gradVec]
    have hRHS : Dynamics.massInner (triangleCenterMasses m) triangleCenterConfig
        (vec8EquivConfig v) =
        ∑ i : Fin 8, massVec8 (triangleCenterMasses m) i * triangleCenterVec i * v i := by
      rw [triangleCenterConfig_def, Dynamics.massInner_def, Fin.sum_univ_four, Fin.sum_univ_eight]
      simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [hRHS, Finset.mul_sum]
    have hsum : (∑ i : Fin 8,
        gradVec (potentialVec4 (triangleCenterMasses m)) triangleCenterVec i * v i) =
        ∑ i : Fin 8, -(Real.sqrt 3 / 3 + m) *
          (massVec8 (triangleCenterMasses m) i * triangleCenterVec i * v i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gradVec_potentialVec4_apply (triangleCenterMasses m) hcf i,
        explicitPotentialGrad4_triangleCenter]; ring
    rw [hsum]; ring
  have hw0 : Dynamics.massNormSq (triangleCenterMasses m) w = 0 := by
    rw [Dynamics.massNormSq_def]
    have heq : w = vec8EquivConfig (vec8EquivConfig.symm w) :=
      (vec8EquivConfig.apply_symm_apply w).symm
    nth_rw 2 [heq]
    exact hw_inner (vec8EquivConfig.symm w)
  exact sub_eq_zero.mp ((Dynamics.massNormSq_eq_zero_iff (triangleCenterMasses_pos hm)).mp hw0)

/-- For every $m > 0$, `triangleCenterConfig` is a planar central configuration. -/
theorem isPlanarCentralConfig_triangleCenter {m : ℝ} (hm : 0 < m) :
    IsPlanarCentralConfig (triangleCenterMasses m) triangleCenterConfig :=
  isPlanarCentralConfig_iff.mpr
    ⟨-(Real.sqrt 3 / 3 + m), isPlanarCentralConfigWith_triangleCenter hm⟩

/-- For every $m > 0$, the Fréchet derivative of `scaledPotential` ($\sqrt{I}\, U$) vanishes at
`triangleCenterConfig`. -/
theorem fderiv_scaledPotential_triangleCenter {m : ℝ} (hm : 0 < m) :
    fderiv ℝ (scaledPotential (triangleCenterMasses m)) triangleCenterConfig = 0 :=
  (fderiv_scaledPotential_eq_zero_iff (by decide) (triangleCenterMasses_pos hm)
    isCollisionFree_triangleCenterConfig).mpr (isPlanarCentralConfig_triangleCenter hm)

/-- For every $m > 0$, the Fréchet derivative of `sqrtTwoInertiaPotential` ($\sqrt{2 I}\, U$)
vanishes at `triangleCenterConfig`. -/
theorem fderiv_sqrtTwoInertiaPotential_triangleCenter {m : ℝ} (hm : 0 < m) :
    fderiv ℝ (sqrtTwoInertiaPotential (triangleCenterMasses m)) triangleCenterConfig = 0 :=
  (fderiv_sqrtTwoInertiaPotential_eq_zero_iff (by decide) (triangleCenterMasses_pos hm)
    isCollisionFree_triangleCenterConfig).mpr (isPlanarCentralConfig_triangleCenter hm)

/-! ### Genuine Fréchet Hessian $H_2(m)$ of $\sqrt{2 I}\, U$ at `triangleCenterVec` -/

/-- The true $8 \times 8$ real symmetric Hessian matrix $H_2(m)$ of $\sqrt{2 I}\, U$ at $z_0$,
with symmetric $(5, 7)$ entry $-5 \sqrt{3} m / 4$. -/
noncomputable def H2 (m : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of
    ![![5 / 6 + 2 * Real.sqrt 3 * m, 0, 1 / 12 + Real.sqrt 3 * m / 2,
        -Real.sqrt 3 / 4 - 3 * m / 2, 1 / 12 + Real.sqrt 3 * m / 2,
        Real.sqrt 3 / 4 + 3 * m / 2, -2 * Real.sqrt 3 * m, 0],
      ![0, 5 / 6, Real.sqrt 3 / 4, 1 / 12, -Real.sqrt 3 / 4, 1 / 12, 0, Real.sqrt 3 * m],
      ![1 / 12 + Real.sqrt 3 * m / 2, Real.sqrt 3 / 4, 5 / 6 + Real.sqrt 3 * m / 2,
        -3 * m / 2, 1 / 12 - Real.sqrt 3 * m / 4, -Real.sqrt 3 / 4 - 3 * m / 4,
        Real.sqrt 3 * m / 4, 9 * m / 4],
      ![-Real.sqrt 3 / 4 - 3 * m / 2, 1 / 12, -3 * m / 2,
        5 / 6 + 3 * Real.sqrt 3 * m / 2, Real.sqrt 3 / 4 + 3 * m / 4,
        1 / 12 + 3 * Real.sqrt 3 * m / 4, 9 * m / 4, -5 * Real.sqrt 3 * m / 4],
      ![1 / 12 + Real.sqrt 3 * m / 2, -Real.sqrt 3 / 4, 1 / 12 - Real.sqrt 3 * m / 4,
        Real.sqrt 3 / 4 + 3 * m / 4, 5 / 6 + Real.sqrt 3 * m / 2, 3 * m / 2,
        Real.sqrt 3 * m / 4, -9 * m / 4],
      ![Real.sqrt 3 / 4 + 3 * m / 2, 1 / 12, -Real.sqrt 3 / 4 - 3 * m / 4,
        1 / 12 + 3 * Real.sqrt 3 * m / 4, 3 * m / 2, 5 / 6 + 3 * Real.sqrt 3 * m / 2,
        -9 * m / 4, -5 * Real.sqrt 3 * m / 4],
      ![-2 * Real.sqrt 3 * m, 0, Real.sqrt 3 * m / 4, 9 * m / 4, Real.sqrt 3 * m / 4,
        -9 * m / 4, Real.sqrt 3 * (2 * m ^ 2 + 3 * m) / 2 + m, 0],
      ![0, Real.sqrt 3 * m, 9 * m / 4, -5 * Real.sqrt 3 * m / 4, -9 * m / 4,
        -5 * Real.sqrt 3 * m / 4, 0, Real.sqrt 3 * (2 * m ^ 2 + 3 * m) / 2 + m]]

/-- Definitional equality for `H2`. -/
lemma H2_def (m : ℝ) : H2 m = Matrix.of
    ![![5 / 6 + 2 * Real.sqrt 3 * m, 0, 1 / 12 + Real.sqrt 3 * m / 2,
        -Real.sqrt 3 / 4 - 3 * m / 2, 1 / 12 + Real.sqrt 3 * m / 2,
        Real.sqrt 3 / 4 + 3 * m / 2, -2 * Real.sqrt 3 * m, 0],
      ![0, 5 / 6, Real.sqrt 3 / 4, 1 / 12, -Real.sqrt 3 / 4, 1 / 12, 0, Real.sqrt 3 * m],
      ![1 / 12 + Real.sqrt 3 * m / 2, Real.sqrt 3 / 4, 5 / 6 + Real.sqrt 3 * m / 2, -3 * m / 2,
        1 / 12 - Real.sqrt 3 * m / 4, -Real.sqrt 3 / 4 - 3 * m / 4, Real.sqrt 3 * m / 4, 9 * m / 4],
      ![-Real.sqrt 3 / 4 - 3 * m / 2, 1 / 12, -3 * m / 2, 5 / 6 + 3 * Real.sqrt 3 * m / 2,
        Real.sqrt 3 / 4 + 3 * m / 4, 1 / 12 + 3 * Real.sqrt 3 * m / 4, 9 * m / 4,
        -5 * Real.sqrt 3 * m / 4],
      ![1 / 12 + Real.sqrt 3 * m / 2, -Real.sqrt 3 / 4, 1 / 12 - Real.sqrt 3 * m / 4,
        Real.sqrt 3 / 4 + 3 * m / 4, 5 / 6 + Real.sqrt 3 * m / 2, 3 * m / 2,
        Real.sqrt 3 * m / 4, -9 * m / 4],
      ![Real.sqrt 3 / 4 + 3 * m / 2, 1 / 12, -Real.sqrt 3 / 4 - 3 * m / 4,
        1 / 12 + 3 * Real.sqrt 3 * m / 4, 3 * m / 2, 5 / 6 + 3 * Real.sqrt 3 * m / 2,
        -9 * m / 4, -5 * Real.sqrt 3 * m / 4],
      ![-2 * Real.sqrt 3 * m, 0, Real.sqrt 3 * m / 4, 9 * m / 4, Real.sqrt 3 * m / 4, -9 * m / 4,
        Real.sqrt 3 * (2 * m ^ 2 + 3 * m) / 2 + m, 0],
      ![0, Real.sqrt 3 * m, 9 * m / 4, -5 * Real.sqrt 3 * m / 4, -9 * m / 4,
        -5 * Real.sqrt 3 * m / 4, 0, Real.sqrt 3 * (2 * m ^ 2 + 3 * m) / 2 + m]] := by rfl

/-- The matrix `H2 m` is symmetric for every $m \in \mathbb{R}$. -/
theorem H2_isSymm (m : ℝ) : (H2 m).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H2_def]

private noncomputable def hessFormulaEntry (m : ℝ) (i j : Fin 8) : ℝ :=
  (Real.sqrt 3 + 3 * m) *
      ((if i = j then massVec8 (triangleCenterMasses m) i else 0) / Real.sqrt 3 -
        3 * (massVec8 (triangleCenterMasses m) i * triangleCenterVec i) *
          (massVec8 (triangleCenterMasses m) j * triangleCenterVec j) / Real.sqrt 3 ^ 3) +
    Real.sqrt 3 * explicitPotentialHessian4 (triangleCenterMasses m) triangleCenterVec i j

private lemma hessFormulaEntry_rows02 (m : ℝ) (i j : Fin 8)
    (hi : i = 0 ∨ i = 1 ∨ i = 2) (hle : i ≤ j) : hessFormulaEntry m i j = H2 m i j := by
  rcases hi with rfl | rfl | rfl <;> fin_cases j
  all_goals try (exfalso; revert hle; decide)
  all_goals simp [hessFormulaEntry, explicitPotentialHessian4_apply, Fin.sum_univ_four,
    potentialHessianPairTerm4_def, H2_def, div_eq_mul_inv, pairDist4_tc_10]
  all_goals ring_nf
  all_goals ((repeat rw [sq_sqrt3]); (repeat rw [cube_sqrt3]); (repeat rw [fourth_sqrt3]); ring)

private lemma hessFormulaEntry_rows37 (m : ℝ) (i j : Fin 8)
    (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) (hle : i ≤ j) :
    hessFormulaEntry m i j = H2 m i j := by
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> fin_cases j
  all_goals try (exfalso; revert hle; decide)
  all_goals simp [hessFormulaEntry, explicitPotentialHessian4_apply, Fin.sum_univ_four,
    potentialHessianPairTerm4_def, H2_def, div_eq_mul_inv, pairDist4_tc_10, pairDist4_tc_20,
    pairDist4_tc_21, pairDist4_tc_30, pairDist4_tc_31, pairDist4_tc_32]
  all_goals ring_nf
  all_goals ((repeat rw [sq_sqrt3]); (repeat rw [cube_sqrt3]); (repeat rw [fourth_sqrt3]); ring)

/-- For every $m \in \mathbb{R}$, the genuine Fréchet Hessian matrix of
`sqrtTwoInertiaPotentialVec4` ($\sqrt{2 I}\, U$) at `triangleCenterVec` equals `H2 m`. -/
theorem hessianMatrix_sqrtTwoInertia_triangleCenter (m : ℝ) :
    hessianMatrix (sqrtTwoInertiaPotentialVec4 (triangleCenterMasses m)) triangleCenterVec =
      H2 m := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig triangleCenterVec) := by
    rw [← triangleCenterConfig_def]; exact isCollisionFree_triangleCenterConfig
  have hentry : ∀ a b : Fin 8, a ≤ b →
      hessianMatrix (sqrtTwoInertiaPotentialVec4 (triangleCenterMasses m)) triangleCenterVec a b =
        H2 m a b := by
    intro a b hab
    rw [hessianMatrix_sqrtTwoInertiaPotentialVec4_of_gradVec_eq_zero (triangleCenterMasses m) hcf
      (massNormSq_triangleCenter_pos m) (gradVec_sqrtTwoInertiaPotentialVec4_triangleCenter m) a b]
    dsimp only
    rw [massNormSq_triangleCenter, potentialVec4_triangleCenter]
    change hessFormulaEntry m a b = H2 m a b
    fin_cases a
    · exact hessFormulaEntry_rows02 m 0 b (Or.inl rfl) hab
    · exact hessFormulaEntry_rows02 m 1 b (Or.inr (Or.inl rfl)) hab
    · exact hessFormulaEntry_rows02 m 2 b (Or.inr (Or.inr rfl)) hab
    · exact hessFormulaEntry_rows37 m 3 b (Or.inl rfl) hab
    · exact hessFormulaEntry_rows37 m 4 b (Or.inr (Or.inl rfl)) hab
    · exact hessFormulaEntry_rows37 m 5 b (Or.inr (Or.inr (Or.inl rfl))) hab
    · exact hessFormulaEntry_rows37 m 6 b (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hab
    · exact hessFormulaEntry_rows37 m 7 b (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hab
  ext i j
  rcases le_total i j with hij | hji
  · exact hentry i j hij
  · rw [(hessianMatrix_sqrtTwoInertiaPotentialVec4_isSymm (triangleCenterMasses m) hcf
      (massNormSq_triangleCenter_pos m)).apply j i, (H2_isSymm m).apply j i]
    exact hentry j i hji

/-! ### $S_3$ symmetry action $\mathscr{D}$ on $\mathbb{R}^8$ and character decomposition -/

/-- Assemble an $8 \times 8$ real matrix from a $4 \times 4$ grid of $2 \times 2$ particle blocks
indexed via `bodyOfIdx` and `coordOfIdx`. -/
def block2x2Matrix4 (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ B (bodyOfIdx i) (bodyOfIdx j) (coordOfIdx i) (coordOfIdx j)

/-- Definitional equality for `block2x2Matrix4`. -/
lemma block2x2Matrix4_def (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) :
    block2x2Matrix4 B =
      Matrix.of fun i j ↦ B (bodyOfIdx i) (bodyOfIdx j) (coordOfIdx i) (coordOfIdx j) := by rfl

/-- Entrywise evaluation of `block2x2Matrix4`. -/
@[simp, grind =]
lemma block2x2Matrix4_apply (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 8) :
    block2x2Matrix4 B i j = B (bodyOfIdx i) (bodyOfIdx j) (coordOfIdx i) (coordOfIdx j) := by rfl

/-- Extracting the $(a, b)$ particle $2 \times 2$ submatrix of `block2x2Matrix4 B` recovers
`B a b`. -/
@[simp, grind =]
lemma block2x2Matrix4_submatrix_flatIdx (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (a b : Fin 4) :
    (block2x2Matrix4 B).submatrix (flatIdx a) (flatIdx b) = B a b := by
  ext c d; simp [Matrix.submatrix_apply]

private def s3ExtPermMat4 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b ↦
    if ha : a.1 < 3 then
      if hb : b.1 < 3 then (s3PermRep σ).1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
    else if b.1 < 3 then 0 else 1

private lemma s3ExtPermMat4_one : s3ExtPermMat4 1 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [s3ExtPermMat4]

private lemma s3ExtPermMat4_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3ExtPermMat4 (σ * τ) = s3ExtPermMat4 σ * s3ExtPermMat4 τ := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [s3ExtPermMat4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

private def kron42 (P : Matrix (Fin 4) (Fin 4) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ P (bodyOfIdx i) (bodyOfIdx j) * C (coordOfIdx i) (coordOfIdx j)

private lemma kron42_one : kron42 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kron42]

private lemma kron42_mul (P₁ P₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    kron42 (P₁ * P₂) (C₁ * C₂) = kron42 P₁ C₁ * kron42 P₂ C₂ := by
  ext i j
  simp only [kron42, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    Fin.sum_univ_eight, bodyOfIdx_zero, bodyOfIdx_one, bodyOfIdx_two, bodyOfIdx_three,
    bodyOfIdx_four, bodyOfIdx_five, bodyOfIdx_six, bodyOfIdx_seven,
    coordOfIdx_zero, coordOfIdx_one, coordOfIdx_two, coordOfIdx_three,
    coordOfIdx_four, coordOfIdx_five, coordOfIdx_six, coordOfIdx_seven]; ring

private lemma trace_kron42 (P : Matrix (Fin 4) (Fin 4) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (kron42 P C) = Matrix.trace P * Matrix.trace C := by
  simp only [kron42, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
    Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_two,
    bodyOfIdx_zero, bodyOfIdx_one, bodyOfIdx_two, bodyOfIdx_three,
    bodyOfIdx_four, bodyOfIdx_five, bodyOfIdx_six, bodyOfIdx_seven,
    coordOfIdx_zero, coordOfIdx_one, coordOfIdx_two, coordOfIdx_three,
    coordOfIdx_four, coordOfIdx_five, coordOfIdx_six, coordOfIdx_seven]; ring

private noncomputable def triS3Mat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 8) (Fin 8) ℝ :=
  kron42 (s3ExtPermMat4 σ) (s3RealIrrep3 σ).1

private lemma triS3Mat_one : triS3Mat 1 = 1 := by
  have h3 : (s3RealIrrep3 1).1 = 1 := by simp
  rw [triS3Mat, s3ExtPermMat4_one, h3, kron42_one]

private lemma triS3Mat_mul (σ τ : Equiv.Perm (Fin 3)) :
    triS3Mat (σ * τ) = triS3Mat σ * triS3Mat τ := by
  have h3 : (s3RealIrrep3 (σ * τ)).1 = (s3RealIrrep3 σ).1 * (s3RealIrrep3 τ).1 := by simp
  rw [triS3Mat, s3ExtPermMat4_mul, h3, kron42_mul]; rfl

/-- The degree-$8$ real matrix representation $\mathscr{D}$ of $S_3$ on $\mathbb{R}^8$ permuting
the three equilateral-triangle vertices while keeping the fourth center particle at index $3$ and
transforming each particle's planar coordinates by $\mathscr{D}_3$. -/
noncomputable def triS3RealRep : RealMatRep (Equiv.Perm (Fin 3)) 8 where
  toFun σ :=
    ⟨triS3Mat σ, triS3Mat σ⁻¹,
      by rw [← triS3Mat_mul, mul_inv_cancel, triS3Mat_one],
      by rw [← triS3Mat_mul, inv_mul_cancel, triS3Mat_one]⟩
  map_one' := Units.ext triS3Mat_one
  map_mul' σ τ := Units.ext (triS3Mat_mul σ τ)

/-- Particle-block formula for `(triS3RealRep σ).1` via `flatIdx`. -/
lemma triS3RealRep_submatrix_flatIdx (σ : Equiv.Perm (Fin 3)) (a b : Fin 4) :
    ((triS3RealRep σ).1).submatrix (flatIdx a) (flatIdx b) =
      (if ha : a.1 < 3 then
        if hb : b.1 < 3 then (s3PermRep σ).1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
      else if b.1 < 3 then 0 else 1) • (s3RealIrrep3 σ).1 := by
  ext c d; change triS3Mat σ (flatIdx a c) (flatIdx b d) = _
  simp [triS3Mat, kron42, s3ExtPermMat4]

/-- Complexified degree-$8$ matrix representation $\mathscr{D}$ of $S_3$ obtained from
`triS3RealRep`. -/
noncomputable def triS3Rep : MatRep (Equiv.Perm (Fin 3)) 8 := triS3RealRep.toComplex
/-- Definitional equality for `triS3Rep`. -/
lemma triS3Rep_def : triS3Rep = triS3RealRep.toComplex := by rfl

private lemma triS3RealRep_s3I : (triS3RealRep s3I).1 = 1 := by
  change (triS3RealRep 1).1 = 1; simp
private lemma s3MatR_val : s3MatR = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := rfl
private lemma s3MatT_val : s3MatT = !![1, 0, 0; 0, 0, 1; 0, 1, 0] := rfl
private lemma s3BarR_val :
    s3BarR = !![-1 / 2, -Real.sqrt 3 / 2; Real.sqrt 3 / 2, -1 / 2] := rfl
private lemma s3BarT_val : s3BarT = !![1, 0; 0, -1] := rfl

/-- Explicit $4 \times 4$ block-matrix formula for `(triS3RealRep s3R).1` with `s3BarR` in blocks
`(0, 2)`, `(1, 0)`, `(2, 1)`, and `(3, 3)` and zeros elsewhere. -/
theorem triS3RealRep_s3R :
    (triS3RealRep s3R).1 =
      block2x2Matrix4
        ![![0, 0, s3BarR, 0], ![s3BarR, 0, 0, 0], ![0, s3BarR, 0, 0], ![0, 0, 0, s3BarR]] := by
  obtain ⟨_, _, hmR, _, _, _⟩ := s3PermRep_matrices
  obtain ⟨_, _, hbR, _, _, _⟩ := s3RealIrrep3_matrices
  ext i j; change triS3Mat s3R i j = _
  simp only [triS3Mat, kron42, s3ExtPermMat4, hmR, hbR, block2x2Matrix4_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [s3MatR_val]

/-- Explicit $4 \times 4$ block-matrix formula for `(triS3RealRep s3T).1` with `s3BarT` in blocks
`(0, 0)`, `(1, 2)`, `(2, 1)`, and `(3, 3)` and zeros elsewhere. -/
theorem triS3RealRep_s3T :
    (triS3RealRep s3T).1 =
      block2x2Matrix4
        ![![s3BarT, 0, 0, 0], ![0, 0, s3BarT, 0], ![0, s3BarT, 0, 0], ![0, 0, 0, s3BarT]] := by
  obtain ⟨_, hmT, _, _, _, _⟩ := s3PermRep_matrices
  obtain ⟨_, hbT, _, _, _, _⟩ := s3RealIrrep3_matrices
  ext i j; change triS3Mat s3T i j = _
  simp only [triS3Mat, kron42, s3ExtPermMat4, hmT, hbT, block2x2Matrix4_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [s3MatT_val]

private lemma s3_elem_cases (A : Equiv.Perm (Fin 3)) :
    A = s3I ∨ A = s3R ∨ A = s3R ^ 2 ∨ A = s3T ∨ A = s3T * s3R ∨ A = s3T * s3R ^ 2 := by
  have hmem : A ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))) := Finset.mem_univ A
  rw [s3_univ_eq] at hmem; simpa using hmem

/-- Every element $A \in S_3$ fixes `triangleCenterVec`. -/
theorem triS3RealRep_mulVec_triangleCenterVec (A : Equiv.Perm (Fin 3)) :
    (triS3RealRep A).1 *ᵥ triangleCenterVec = triangleCenterVec := by
  have hR : (triS3RealRep s3R).1 *ᵥ triangleCenterVec = triangleCenterVec := by
    rw [triS3RealRep_s3R]; ext i; fin_cases i
    all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, s3BarR_val]
    all_goals nlinarith [sq_sqrt3]
  have hT : (triS3RealRep s3T).1 *ᵥ triangleCenterVec = triangleCenterVec := by
    rw [triS3RealRep_s3T]; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, s3BarT_val] <;> ring
  have hmul : ∀ X Y : Equiv.Perm (Fin 3),
      (triS3RealRep X).1 *ᵥ triangleCenterVec = triangleCenterVec →
      (triS3RealRep Y).1 *ᵥ triangleCenterVec = triangleCenterVec →
      (triS3RealRep (X * Y)).1 *ᵥ triangleCenterVec = triangleCenterVec := by
    intro X Y hX hY
    have hm : (triS3RealRep (X * Y)).1 = (triS3RealRep X).1 * (triS3RealRep Y).1 := by simp
    rw [hm, ← Matrix.mulVec_mulVec, hY, hX]
  rcases s3_elem_cases A with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [triS3RealRep_s3I, Matrix.one_mulVec]
  · exact hR
  · rw [sq]; exact hmul s3R s3R hR hR
  · exact hT
  · exact hmul s3T s3R hT hR
  · rw [sq]; exact hmul s3T (s3R * s3R) hT (hmul s3R s3R hR hR)

/-! ### Compiled-source discrepancy counterexample for the displayed $(6, 8)$ entry of $H_2$ -/

/-- Variant of `H2 m` in which entry `(5, 7)` (1-indexed `(6, 8)`) is replaced by the
$m$-independent constant `-5 * Real.sqrt 3 / 4` instead of `-5 * Real.sqrt 3 * m / 4`. -/
noncomputable def H2Displayed (m : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i = 5 ∧ j = 7 then -5 * Real.sqrt 3 / 4 else H2 m i j
/-- Definitional equality for `H2Displayed`. -/
lemma H2Displayed_def (m : ℝ) :
    H2Displayed m =
      Matrix.of fun i j ↦ if i = 5 ∧ j = 7 then -5 * Real.sqrt 3 / 4 else H2 m i j := by rfl

/-- At the positive mass $m = 2$, the Fréchet Hessian of $\sqrt{2 I}\, U$ at `triangleCenterVec`
does not equal `H2Displayed 2`. -/
theorem hessianMatrix_sqrtTwoInertia_triangleCenter_ne_H2Displayed :
    hessianMatrix (sqrtTwoInertiaPotentialVec4 (triangleCenterMasses 2)) triangleCenterVec ≠
      H2Displayed 2 := by
  rw [hessianMatrix_sqrtTwoInertia_triangleCenter]; intro h
  have h57 := congrArg (fun M ↦ M 5 7) h
  simp [H2_def, H2Displayed_def] at h57

/-- At the positive mass $m = 2$, `H2Displayed 2` is not symmetric. -/
theorem not_isSymm_H2Displayed_two : ¬ (H2Displayed 2).IsSymm := by
  intro hsymm
  have h57 : H2Displayed 2 7 5 = H2Displayed 2 5 7 := hsymm.apply 5 7
  simp [H2Displayed_def, H2_def] at h57

/-- At the positive mass $m = 2$, `H2Displayed 2` fails to commute with `(triS3RealRep s3T).1`. -/
theorem H2Displayed_two_mul_s3T_ne :
    H2Displayed 2 * (triS3RealRep s3T).1 ≠ (triS3RealRep s3T).1 * H2Displayed 2 := by
  intro hcomm
  have h57 := congrArg (fun M ↦ M 5 7) hcomm
  rw [triS3RealRep_s3T] at h57
  simp [Matrix.mul_apply, Fin.sum_univ_eight, H2Displayed_def, H2_def, s3BarT_val] at h57

/-! ### Character values and irreducible decomposition of `triS3Rep` -/

private lemma trace_triS3RealRep (A : Equiv.Perm (Fin 3)) :
    Matrix.trace (triS3RealRep A).1 =
      (Matrix.trace (s3PermRep A).1 + 1) * Matrix.trace (s3RealIrrep3 A).1 := by
  change Matrix.trace (kron42 (s3ExtPermMat4 A) (s3RealIrrep3 A).1) = _
  rw [trace_kron42]; congr 1
  simp [s3ExtPermMat4, Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_three]

/-- The character of `triS3Rep` at $I \in S_3$ equals $8$. -/
theorem matCharacter_triS3Rep_s3I : matCharacter triS3Rep s3I = 8 := by
  rw [triS3Rep_def, matCharacter_toComplex, trace_triS3RealRep,
    s3PermRep_matrices.1, s3RealIrrep3_matrices.1]
  simp only [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diag_apply]
  change (((1 + 1 + 1 + 1) * (1 + 1) : ℝ) : ℂ) = 8; norm_num

/-- The character of `triS3Rep` at $R \in S_3$ equals $-1$. -/
theorem matCharacter_triS3Rep_s3R : matCharacter triS3Rep s3R = -1 := by
  rw [triS3Rep_def, matCharacter_toComplex, trace_triS3RealRep,
    s3PermRep_matrices.2.2.1, s3RealIrrep3_matrices.2.2.1]
  simp only [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diag_apply]
  change (((0 + 0 + 0 + 1) * (-1 / 2 + -1 / 2) : ℝ) : ℂ) = -1; norm_num

/-- The character of `triS3Rep` at $R^2 \in S_3$ equals $-1$. -/
theorem matCharacter_triS3Rep_s3R_sq : matCharacter triS3Rep (s3R ^ 2) = -1 := by
  rw [triS3Rep_def, matCharacter_toComplex, trace_triS3RealRep,
    s3PermRep_matrices.2.2.2.1, s3RealIrrep3_matrices.2.2.2.1]
  simp only [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diag_apply]
  change (((0 + 0 + 0 + 1) * (-1 / 2 + -1 / 2) : ℝ) : ℂ) = -1; norm_num

/-- The character of `triS3Rep` at $T \in S_3$ equals $0$. -/
theorem matCharacter_triS3Rep_s3T : matCharacter triS3Rep s3T = 0 := by
  rw [triS3Rep_def, matCharacter_toComplex, trace_triS3RealRep,
    s3PermRep_matrices.2.1, s3RealIrrep3_matrices.2.1]
  simp only [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diag_apply]
  change (((1 + 0 + 0 + 1) * (1 + -1) : ℝ) : ℂ) = 0; norm_num

/-- The character of `triS3Rep` at $T R \in S_3$ equals $0$. -/
theorem matCharacter_triS3Rep_s3TR : matCharacter triS3Rep (s3T * s3R) = 0 := by
  rw [triS3Rep_def, matCharacter_toComplex, trace_triS3RealRep,
    s3PermRep_matrices.2.2.2.2.1, s3RealIrrep3_matrices.2.2.2.2.1]
  simp only [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diag_apply]
  change (((0 + 1 + 0 + 1) * (-1 / 2 + 1 / 2) : ℝ) : ℂ) = 0; norm_num

/-- The character of `triS3Rep` at $T R^2 \in S_3$ equals $0$. -/
theorem matCharacter_triS3Rep_s3TR_sq : matCharacter triS3Rep (s3T * s3R ^ 2) = 0 := by
  rw [triS3Rep_def, matCharacter_toComplex, trace_triS3RealRep,
    s3PermRep_matrices.2.2.2.2.2, s3RealIrrep3_matrices.2.2.2.2.2]
  simp only [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diag_apply]
  change (((0 + 0 + 1 + 1) * (-1 / 2 + 1 / 2) : ℝ) : ℂ) = 0; norm_num

/-- Character decomposition $\chi = \chi_1 + \chi_2 + 3 \chi_3$ of `triS3Rep`. -/
theorem matCharacter_triS3Rep_eq :
    matCharacter triS3Rep =
      matCharacter s3Irrep1 + matCharacter s3Irrep2 + 3 • matCharacter s3Irrep3 := by
  obtain ⟨c1I, c1R, c1R2, c1T, c1TR, c1TR2⟩ := s3_charTable_irrep1
  obtain ⟨c2I, c2R, c2R2, c2T, c2TR, c2TR2⟩ := s3_charTable_irrep2
  obtain ⟨c3I, c3R, c3R2, c3T, c3TR, c3TR2⟩ := s3_charTable_irrep3
  ext A; simp only [Pi.add_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  rcases s3_elem_cases A with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [matCharacter_triS3Rep_s3I, c1I, c2I, c3I]; norm_num
  · rw [matCharacter_triS3Rep_s3R, c1R, c2R, c3R]; norm_num
  · rw [matCharacter_triS3Rep_s3R_sq, c1R2, c2R2, c3R2]; norm_num
  · rw [matCharacter_triS3Rep_s3T, c1T, c2T, c3T]; norm_num
  · rw [matCharacter_triS3Rep_s3TR, c1TR, c2TR, c3TR]; norm_num
  · rw [matCharacter_triS3Rep_s3TR_sq, c1TR2, c2TR2, c3TR2]; norm_num

/-- Multiplicity pairings $(\chi, \chi_i) = (1, 1, 3)_i$ of `triS3Rep` against the three
irreducible characters of $S_3$. -/
theorem charInner_triS3Rep_s3IrrepFamily (i : Fin 3) :
    charInner (matCharacter triS3Rep) (matCharacter (s3IrrepFamily i)) = ![1, 1, 3] i := by
  have hnodup : ([s3I, s3R, s3R ^ 2, s3T, s3T * s3R, s3T * s3R ^ 2] :
      List (Equiv.Perm (Fin 3))).Nodup := by decide
  have hfinset : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      ([s3I, s3R, s3R ^ 2, s3T, s3T * s3R, s3T * s3R ^ 2] :
        List (Equiv.Perm (Fin 3))).toFinset := by ext x; simp [s3_univ_eq]
  have hsum : ∀ {d : ℕ} (D : MatRep (Equiv.Perm (Fin 3)) d),
      charInner (matCharacter triS3Rep) (matCharacter D) =
        (1 / 6 : ℂ) * (8 * matCharacter D s3I - matCharacter D s3R -
          matCharacter D (s3R ^ 2)) := fun D ↦ by
    rw [charInner_apply, card_s3, hfinset, List.sum_toFinset _ hnodup]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      matCharacter_triS3Rep_s3I, matCharacter_triS3Rep_s3R, matCharacter_triS3Rep_s3R_sq,
      matCharacter_triS3Rep_s3T, matCharacter_triS3Rep_s3TR, matCharacter_triS3Rep_s3TR_sq]
    norm_num; ring
  obtain ⟨c1I, c1R, c1R2, _, _, _⟩ := s3_charTable_irrep1
  obtain ⟨c2I, c2R, c2R2, _, _, _⟩ := s3_charTable_irrep2
  obtain ⟨c3I, c3R, c3R2, _, _, _⟩ := s3_charTable_irrep3
  fin_cases i
  · change charInner _ (matCharacter s3Irrep1) = 1; rw [hsum, c1I, c1R, c1R2]; norm_num
  · change charInner _ (matCharacter s3Irrep2) = 1; rw [hsum, c2I, c2R, c2R2]; norm_num
  · change charInner _ (matCharacter s3Irrep3) = 3; rw [hsum, c3I, c3R, c3R2]; norm_num

/-- Complex representation equivalence $\mathscr{D} \sim \mathscr{D}_1 \oplus \mathscr{D}_2 \oplus
3\mathscr{D}_3$ for `triS3Rep`. -/
theorem triS3Rep_equiv_multiSum :
    MatRepEquivHet triS3Rep (matRepMultiSum ![1, 1, 3] s3IrrepFamily) := by
  apply matRepEquivHet_of_matCharacter_eq; ext A
  rw [matCharacter_multiSum, Fin.sum_univ_three, matCharacter_triS3Rep_eq]
  change (matCharacter s3Irrep1 + matCharacter s3Irrep2 + 3 • matCharacter s3Irrep3) A =
    ((1 : ℕ) : ℂ) * matCharacter s3Irrep1 A + ((1 : ℕ) : ℂ) * matCharacter s3Irrep2 A +
      ((3 : ℕ) : ℂ) * matCharacter s3Irrep3 A
  simp [nsmul_eq_mul]

/-! ### $S_3$-invariance of $H_2(m)$, orthogonal basis `triSymBasis`, and $3 \times 3$ reduction -/

private def z (a b : ℤ) : (Zsqrtd 3) := ⟨a, b⟩

private def H2Z0 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 10 0) (z 0 0) (z 1 0) (z 0 (-3)) (z 1 0) (z 0 3) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 10 0) (z 0 3) (z 1 0) (z 0 (-3)) (z 1 0) (z 0 0) (z 0 0))
    (zRow8 (z 1 0) (z 0 3) (z 10 0) (z 0 0) (z 1 0) (z 0 (-3)) (z 0 0) (z 0 0))
    (zRow8 (z 0 (-3)) (z 1 0) (z 0 0) (z 10 0) (z 0 3) (z 1 0) (z 0 0) (z 0 0))
    (zRow8 (z 1 0) (z 0 (-3)) (z 1 0) (z 0 3) (z 10 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 3) (z 1 0) (z 0 (-3)) (z 1 0) (z 0 0) (z 10 0) (z 0 0) (z 0 0))
    (fun _ ↦ z 0 0) (fun _ ↦ z 0 0)

private def H2Z1 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 0 24) (z 0 0) (z 0 6) (z (-18) 0) (z 0 6) (z 18 0) (z 0 (-24)) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 12))
    (zRow8 (z 0 6) (z 0 0) (z 0 6) (z (-18) 0) (z 0 (-3)) (z (-9) 0) (z 0 3) (z 27 0))
    (zRow8 (z (-18) 0) (z 0 0) (z (-18) 0) (z 0 18) (z 9 0) (z 0 9) (z 27 0) (z 0 (-15)))
    (zRow8 (z 0 6) (z 0 0) (z 0 (-3)) (z 9 0) (z 0 6) (z 18 0) (z 0 3) (z (-27) 0))
    (zRow8 (z 18 0) (z 0 0) (z (-9) 0) (z 0 9) (z 18 0) (z 0 18) (z (-27) 0) (z 0 (-15)))
    (zRow8 (z 0 (-24)) (z 0 0) (z 0 3) (z 27 0) (z 0 3) (z (-27) 0) (z 12 18) (z 0 0))
    (zRow8 (z 0 0) (z 0 12) (z 27 0) (z 0 (-15)) (z (-27) 0) (z 0 (-15)) (z 0 0) (z 12 18))

private def H2Z2 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  Matrix.of fun i j ↦ if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then z 0 12 else z 0 0

private lemma H2_eq_zSqrt3_poly (m : ℝ) :
    H2 m = (1 / 12 : ℝ) •
      (zMatToReal8 H2Z0 + m • zMatToReal8 H2Z1 + (m ^ 2) • zMatToReal8 H2Z2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H2_def, H2Z0, H2Z1, H2Z2, z, zMat8, zRow8, zMatToReal8, zToReal] <;> ring

private def s3RZ8 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 (-1)) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 1) (z (-1) 0) (z 0 0) (z 0 0))
    (zRow8 (z (-1) 0) (z 0 (-1)) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 1) (z (-1) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z (-1) 0) (z 0 (-1)) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 1) (z (-1) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 (-1)))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 1) (z (-1) 0))

private lemma triS3RealRep_s3R_eq_zSqrt3 :
    (triS3RealRep s3R).1 = (1 / 2 : ℝ) • zMatToReal8 s3RZ8 := by
  rw [triS3RealRep_s3R]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s3RZ8, z, zMat8, zRow8, zMatToReal8, zToReal, s3BarR_val] <;> ring

private def s3TZ8 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (zRow8 (z 1 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z (-1) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 1 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 1 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z (-1) 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 1 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-1) 0))

private lemma triS3RealRep_s3T_eq_zSqrt3 :
    (triS3RealRep s3T).1 = zMatToReal8 s3TZ8 := by
  rw [triS3RealRep_s3T]; ext i j
  fin_cases i <;> fin_cases j <;> simp [s3TZ8, z, zMat8, zRow8, zMatToReal8, zToReal, s3BarT_val]

private abbrev zm := zMatMul8
private lemma c0T : zm H2Z0 s3TZ8 = zm s3TZ8 H2Z0 := zMat8_ext_decide rfl
private lemma c1T : zm H2Z1 s3TZ8 = zm s3TZ8 H2Z1 := zMat8_ext_decide rfl
private lemma c2T : zm H2Z2 s3TZ8 = zm s3TZ8 H2Z2 := zMat8_ext_decide rfl
private lemma c0R : zm H2Z0 s3RZ8 = zm s3RZ8 H2Z0 := zMat8_ext_decide rfl
private lemma c1R : zm H2Z1 s3RZ8 = zm s3RZ8 H2Z1 := zMat8_ext_decide rfl
private lemma c2R : zm H2Z2 s3RZ8 = zm s3RZ8 H2Z2 := zMat8_ext_decide rfl

private lemma comm_H2_s3T (m : ℝ) :
    H2 m * (triS3RealRep s3T).1 = (triS3RealRep s3T).1 * H2 m := by
  rw [H2_eq_zSqrt3_poly, triS3RealRep_s3T_eq_zSqrt3]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    ← zMatToReal8_mul, c0T, c1T, c2T]

private lemma comm_H2_s3R (m : ℝ) :
    H2 m * (triS3RealRep s3R).1 = (triS3RealRep s3R).1 * H2 m := by
  rw [H2_eq_zSqrt3_poly, triS3RealRep_s3R_eq_zSqrt3]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    ← zMatToReal8_mul, c0R, c1R, c2R]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- The Hessian matrix `H2 m` commutes with `(triS3RealRep A).1` for every $m \in \mathbb{R}$ and
every $A \in S_3$. -/
theorem H2_comm_triS3RealRep (m : ℝ) (A : Equiv.Perm (Fin 3)) :
    H2 m * (triS3RealRep A).1 = (triS3RealRep A).1 * H2 m := by
  have hmul : ∀ X Y : Equiv.Perm (Fin 3),
      H2 m * (triS3RealRep X).1 = (triS3RealRep X).1 * H2 m →
      H2 m * (triS3RealRep Y).1 = (triS3RealRep Y).1 * H2 m →
      H2 m * (triS3RealRep (X * Y)).1 = (triS3RealRep (X * Y)).1 * H2 m := by
    intro X Y hX hY
    have hm : (triS3RealRep (X * Y)).1 = (triS3RealRep X).1 * (triS3RealRep Y).1 := by simp
    rw [hm, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc]
  rcases s3_elem_cases A with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [triS3RealRep_s3I, Matrix.mul_one, Matrix.one_mul]
  · exact comm_H2_s3R m
  · rw [sq]; exact hmul s3R s3R (comm_H2_s3R m) (comm_H2_s3R m)
  · exact comm_H2_s3T m
  · exact hmul s3T s3R (comm_H2_s3T m) (comm_H2_s3R m)
  · rw [sq]
    exact hmul s3T (s3R * s3R) (comm_H2_s3T m) (hmul s3R s3R (comm_H2_s3R m) (comm_H2_s3R m))

/-- Mass-independent $8 \times 8$ real orthogonal symmetry-adapted basis `triSymBasis` decomposing
$\mathbb{R}^8$ into the $\mathscr{D}_1$ dilation mode (column $0$), the $\mathscr{D}_2$ rotation
mode (column $1$), and two dual $3$-dimensional invariant subspaces (columns $2, 3, 4$ and
$5, 6, 7$) carrying $3\mathscr{D}_3$. -/
noncomputable def triSymBasis : Matrix (Fin 8) (Fin 8) ℝ :=
  (Matrix.of
    ![(Real.sqrt 3)⁻¹ • ![1, 0, -1 / 2, Real.sqrt 3 / 2, -1 / 2, -Real.sqrt 3 / 2, 0, 0],
      (Real.sqrt 3)⁻¹ • ![0, 1, -Real.sqrt 3 / 2, -1 / 2, Real.sqrt 3 / 2, -1 / 2, 0, 0],
      (Real.sqrt 3)⁻¹ • ![1, 0, 1, 0, 1, 0, 0, 0],
      (Real.sqrt 3)⁻¹ • ![1, 0, -1 / 2, -Real.sqrt 3 / 2, -1 / 2, Real.sqrt 3 / 2, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0],
      (Real.sqrt 3)⁻¹ • ![0, 1, 0, 1, 0, 1, 0, 0],
      (Real.sqrt 3)⁻¹ • ![0, -1, -Real.sqrt 3 / 2, 1 / 2, Real.sqrt 3 / 2, 1 / 2, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1]])ᵀ

/-- Definitional equality for `triSymBasis`. -/
lemma triSymBasis_def :
    triSymBasis =
      (Matrix.of
        ![(Real.sqrt 3)⁻¹ • ![1, 0, -1 / 2, Real.sqrt 3 / 2, -1 / 2, -Real.sqrt 3 / 2, 0, 0],
          (Real.sqrt 3)⁻¹ • ![0, 1, -Real.sqrt 3 / 2, -1 / 2, Real.sqrt 3 / 2, -1 / 2, 0, 0],
          (Real.sqrt 3)⁻¹ • ![1, 0, 1, 0, 1, 0, 0, 0],
          (Real.sqrt 3)⁻¹ • ![1, 0, -1 / 2, -Real.sqrt 3 / 2, -1 / 2, Real.sqrt 3 / 2, 0, 0],
          ![0, 0, 0, 0, 0, 0, 1, 0],
          (Real.sqrt 3)⁻¹ • ![0, 1, 0, 1, 0, 1, 0, 0],
          (Real.sqrt 3)⁻¹ • ![0, -1, -Real.sqrt 3 / 2, 1 / 2, Real.sqrt 3 / 2, 1 / 2, 0, 0],
          ![0, 0, 0, 0, 0, 0, 0, 1]])ᵀ := by rfl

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
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp [triSymBasis_def, triSymBasisZ, z, zMat8, zRow8, zMatToReal8, zToReal]
  all_goals nlinarith [sq_sqrt3]

/-- Orthonormality of the columns of `triSymBasis`: `triSymBasisᵀ * triSymBasis = 1`. -/
theorem triSymBasis_transpose_mul_self : triSymBasisᵀ * triSymBasis = 1 := by
  have hz : zMatMul8 triSymBasisZᵀ triSymBasisZ =
      Matrix.of (fun i j ↦ if i = j then z 12 0 else z 0 0) := zMat8_ext_decide rfl
  rw [triSymBasis_eq_zSqrt3, Matrix.transpose_smul, zMatToReal8_transpose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zMatToReal8_mul, hz]
  have hc : (1 / 2 : ℝ) * (Real.sqrt 3)⁻¹ * ((1 / 2 : ℝ) * (Real.sqrt 3)⁻¹) = 1 / 12 := by
    rw [inv_sqrt3]; nlinarith [sq_sqrt3]
  rw [hc]; ext i j
  by_cases hij : i = j <;> simp [hij, z, zMatToReal8, zToReal, Matrix.one_apply]

/-- Orthonormality of the rows of `triSymBasis`: `triSymBasis * triSymBasisᵀ = 1`. -/
theorem triSymBasis_mul_transpose_self : triSymBasis * triSymBasisᵀ = 1 :=
  mul_eq_one_comm.mp triSymBasis_transpose_mul_self

/-- Reduced $3 \times 3$ real symmetric block $M_3(m)$ governing $\lambda_3, \lambda_4, \lambda_5$
of $H_2(m)$ on the $\mathscr{D}_3$-isotypic component. -/
noncomputable def triReducedM3 (m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 + 3 * Real.sqrt 3 * m / 2, 3 * Real.sqrt 3 * m / 2, -3 * m / 2],
      ![3 * Real.sqrt 3 * m / 2, 3 / 2 + 3 * Real.sqrt 3 * m / 2, -9 * m / 2],
      ![-3 * m / 2, -9 * m / 2, Real.sqrt 3 * (2 * m ^ 2 + 3 * m) / 2 + m]]

/-- Definitional equality for `triReducedM3`. -/
lemma triReducedM3_def (m : ℝ) :
    triReducedM3 m =
      Matrix.of
        ![![1 + 3 * Real.sqrt 3 * m / 2, 3 * Real.sqrt 3 * m / 2, -3 * m / 2],
          ![3 * Real.sqrt 3 * m / 2, 3 / 2 + 3 * Real.sqrt 3 * m / 2, -9 * m / 2],
          ![-3 * m / 2, -9 * m / 2, Real.sqrt 3 * (2 * m ^ 2 + 3 * m) / 2 + m]] := by rfl

/-- Symmetry of `triReducedM3 m` for every $m \in \mathbb{R}$. -/
theorem triReducedM3_isSymm (m : ℝ) : (triReducedM3 m).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [triReducedM3_def]

/-- Hermitianness of `triReducedM3 m` over $\mathbb{R}$ for every $m \in \mathbb{R}$. -/
theorem triReducedM3_isHermitian (m : ℝ) : (triReducedM3 m).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (triReducedM3_isSymm m)

private def M8Z0 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  Matrix.of fun i j ↦
    if (i = 2 ∧ j = 2) ∨ (i = 5 ∧ j = 5) then z 144 0
    else if (i = 3 ∧ j = 3) ∨ (i = 6 ∧ j = 6) then z 216 0 else z 0 0

private def M8Z1 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  zMat8 (fun _ ↦ z 0 0) (fun _ ↦ z 0 0)
    (zRow8 (z 0 0) (z 0 0) (z 0 216) (z 0 216) (z (-216) 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 216) (z 0 216) (z (-648) 0) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z (-216) 0) (z (-648) 0) (z 144 216) (z 0 0) (z 0 0) (z 0 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 216) (z 0 216) (z (-216) 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 216) (z 0 216) (z (-648) 0))
    (zRow8 (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z 0 0) (z (-216) 0) (z (-648) 0) (z 144 216))

private def M8Z2 : Matrix (Fin 8) (Fin 8) (Zsqrtd 3) :=
  Matrix.of fun i j ↦ if (i = 4 ∧ j = 4) ∨ (i = 7 ∧ j = 7) then z 0 144 else z 0 0

@[simp] private lemma e26s0 : (finSumFinEquiv (m := 2) (n := 6)).symm 0 = Sum.inl 0 := by decide
@[simp] private lemma e26s1 : (finSumFinEquiv (m := 2) (n := 6)).symm 1 = Sum.inl 1 := by decide
@[simp] private lemma e26s2 : (finSumFinEquiv (m := 2) (n := 6)).symm 2 = Sum.inr 0 := by decide
@[simp] private lemma e26s3 : (finSumFinEquiv (m := 2) (n := 6)).symm 3 = Sum.inr 1 := by decide
@[simp] private lemma e26s4 : (finSumFinEquiv (m := 2) (n := 6)).symm 4 = Sum.inr 2 := by decide
@[simp] private lemma e26s5 : (finSumFinEquiv (m := 2) (n := 6)).symm 5 = Sum.inr 3 := by decide
@[simp] private lemma e26s6 : (finSumFinEquiv (m := 2) (n := 6)).symm 6 = Sum.inr 4 := by decide
@[simp] private lemma e26s7 : (finSumFinEquiv (m := 2) (n := 6)).symm 7 = Sum.inr 5 := by decide
@[simp] private lemma e33s0 : (finSumFinEquiv (m := 3) (n := 3)).symm 0 = Sum.inl 0 := by decide
@[simp] private lemma e33s1 : (finSumFinEquiv (m := 3) (n := 3)).symm 1 = Sum.inl 1 := by decide
@[simp] private lemma e33s2 : (finSumFinEquiv (m := 3) (n := 3)).symm 2 = Sum.inl 2 := by decide
@[simp] private lemma e33s3 : (finSumFinEquiv (m := 3) (n := 3)).symm 3 = Sum.inr 0 := by decide
@[simp] private lemma e33s4 : (finSumFinEquiv (m := 3) (n := 3)).symm 4 = Sum.inr 1 := by decide
@[simp] private lemma e33s5 : (finSumFinEquiv (m := 3) (n := 3)).symm 5 = Sum.inr 2 := by decide

/-- Conjugating `H2 m` by `triSymBasis` block-diagonalizes `H2 m` into a $2 \times 2$ zero block
and two identical copies of `triReducedM3 m`. -/
theorem triSymBasis_conj_H2 (m : ℝ) :
    triSymBasisᵀ * H2 m * triSymBasis =
      Matrix.reindex (finSumFinEquiv (m := 2) (n := 6)) (finSumFinEquiv (m := 2) (n := 6))
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
          (Matrix.reindex (finSumFinEquiv (m := 3) (n := 3)) (finSumFinEquiv (m := 3) (n := 3))
            (Matrix.fromBlocks (triReducedM3 m) 0 0 (triReducedM3 m)))) := by
  have hb0 : zMatMul8 (zMatMul8 triSymBasisZᵀ H2Z0) triSymBasisZ = M8Z0 := zMat8_ext_decide rfl
  have hb1 : zMatMul8 (zMatMul8 triSymBasisZᵀ H2Z1) triSymBasisZ = M8Z1 := zMat8_ext_decide rfl
  have hb2 : zMatMul8 (zMatMul8 triSymBasisZᵀ H2Z2) triSymBasisZ = M8Z2 := zMat8_ext_decide rfl
  have hLHS : triSymBasisᵀ * H2 m * triSymBasis =
      (1 / 144 : ℝ) •
        (zMatToReal8 M8Z0 + m • zMatToReal8 M8Z1 + (m ^ 2) • zMatToReal8 M8Z2) := by
    rw [triSymBasis_eq_zSqrt3, H2_eq_zSqrt3_poly]
    simp only [Matrix.transpose_smul, zMatToReal8_transpose, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.add_mul, ← zMatToReal8_mul, hb0, hb1, hb2]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, inv_sqrt3]
    ring_nf; rw [sq_sqrt3]; ring
  rw [hLHS]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M8Z0, M8Z1, M8Z2, z, zMat8, zRow8, zMatToReal8, zToReal, triReducedM3_def] <;> ring

/-! ### Trace formulas, characteristic cubic, and real eigenvalue splitting -/

/-- Explicit trace formula $\mathrm{Tr}(H_2(m)) = 2 \sqrt{3} m^2 + (9 \sqrt{3} + 2) m + 5$. -/
theorem trace_H2 (m : ℝ) :
    Matrix.trace (H2 m) = 2 * Real.sqrt 3 * m ^ 2 + (9 * Real.sqrt 3 + 2) * m + 5 := by
  simp [Matrix.trace, Fin.sum_univ_eight, H2_def]; ring

/-- Explicit trace formula
$\mathrm{Tr}(H_2(m) \mathscr{D}(R)) = -\frac{1}{2} (2 \sqrt{3} m^2 + (9 \sqrt{3} + 2) m + 5)$. -/
theorem trace_H2_mul_s3R (m : ℝ) :
    Matrix.trace (H2 m * (triS3RealRep s3R).1) =
      -(1 / 2) * (2 * Real.sqrt 3 * m ^ 2 + (9 * Real.sqrt 3 + 2) * m + 5) := by
  rw [Matrix.trace, Fin.sum_univ_eight, triS3RealRep_s3R]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  simp [H2_def, s3BarR_val]
  ring_nf; repeat rw [sq_sqrt3]; ring

/-- Explicit trace formula $\mathrm{Tr}(H_2(m) \mathscr{D}(T)) = 0$. -/
theorem trace_H2_mul_s3T (m : ℝ) :
    Matrix.trace (H2 m * (triS3RealRep s3T).1) = 0 := by
  rw [Matrix.trace, Fin.sum_univ_eight, triS3RealRep_s3T]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_eight]
  simp [H2_def, s3BarT_val]; ring

/-- First elementary symmetric polynomial $f_1(m) = \frac{1}{2}(2\sqrt{3} m^2 + (9\sqrt{3} + 2) m +
5)$ of the three $\mathscr{D}_3$-block eigenvalues of $H_2(m)$. -/
noncomputable def triF1 (m : ℝ) : ℝ :=
  (1 / 2) * (2 * Real.sqrt 3 * m ^ 2 + (9 * Real.sqrt 3 + 2) * m + 5)
/-- Definitional equality for `triF1`. -/
lemma triF1_def (m : ℝ) :
    triF1 m = (1 / 2) * (2 * Real.sqrt 3 * m ^ 2 + (9 * Real.sqrt 3 + 2) * m + 5) := by rfl

/-- Second elementary symmetric polynomial
$f_2(m) = \frac{1}{2}(18 m^3 - 18 m^2 + 11 \sqrt{3} m^2 + 15 \sqrt{3} m + 5 m + 3)$ of the three
$\mathscr{D}_3$-block eigenvalues of $H_2(m)$. -/
noncomputable def triF2 (m : ℝ) : ℝ :=
  (1 / 2) * (18 * m ^ 3 - 18 * m ^ 2 + 11 * Real.sqrt 3 * m ^ 2 + 15 * Real.sqrt 3 * m + 5 * m + 3)
/-- Definitional equality for `triF2`. -/
lemma triF2_def (m : ℝ) :
    triF2 m = (1 / 2) *
      (18 * m ^ 3 - 18 * m ^ 2 + 11 * Real.sqrt 3 * m ^ 2 + 15 * Real.sqrt 3 * m + 5 * m + 3) := by
  rfl

/-- Third elementary symmetric polynomial (determinant)
$f_3(m) = -\frac{27\sqrt{3} m^3}{2} + \frac{21\sqrt{3} m^2}{4} - \frac{27 m^2}{4} + \frac{3 m}{2} +
\frac{9\sqrt{3} m}{4} + \frac{45 m^3}{4}$ of `triReducedM3 m`. -/
noncomputable def triF3 (m : ℝ) : ℝ :=
  -27 * Real.sqrt 3 * m ^ 3 / 2 + 21 * Real.sqrt 3 * m ^ 2 / 4 - 27 * m ^ 2 / 4 +
    3 * m / 2 + 9 * Real.sqrt 3 * m / 4 + 45 * m ^ 3 / 4
/-- Definitional equality for `triF3`. -/
lemma triF3_def (m : ℝ) :
    triF3 m =
      -27 * Real.sqrt 3 * m ^ 3 / 2 + 21 * Real.sqrt 3 * m ^ 2 / 4 - 27 * m ^ 2 / 4 +
        3 * m / 2 + 9 * Real.sqrt 3 * m / 4 + 45 * m ^ 3 / 4 := by rfl

/-- Monic cubic polynomial $X^3 - f_1(m) X^2 + f_2(m) X - f_3(m)$. -/
noncomputable def triCubic (m : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 3 - Polynomial.C (triF1 m) * Polynomial.X ^ 2 +
    Polynomial.C (triF2 m) * Polynomial.X - Polynomial.C (triF3 m)
/-- Definitional equality for `triCubic`. -/
lemma triCubic_def (m : ℝ) :
    triCubic m =
      Polynomial.X ^ 3 - Polynomial.C (triF1 m) * Polynomial.X ^ 2 +
        Polynomial.C (triF2 m) * Polynomial.X - Polynomial.C (triF3 m) := by rfl

/-- The characteristic polynomial of `triReducedM3 m` equals `triCubic m`. -/
theorem charpoly_triReducedM3 (m : ℝ) : (triReducedM3 m).charpoly = triCubic m := by
  set M := triReducedM3 m
  have hs10 : M 1 0 = M 0 1 := (triReducedM3_isSymm m).apply 0 1
  have hs20 : M 2 0 = M 0 2 := (triReducedM3_isSymm m).apply 0 2
  have hs21 : M 2 1 = M 1 2 := (triReducedM3_isSymm m).apply 1 2
  have hc1 : M 0 0 + M 1 1 + M 2 2 = triF1 m := by
    simp [M, triReducedM3_def, triF1_def]; ring
  have hc2 : M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
      M 0 1 * M 0 1 - M 0 2 * M 0 2 - M 1 2 * M 1 2 = triF2 m := by
    simp [M, triReducedM3_def, triF2_def]; ring_nf; rw [sq_sqrt3]; ring
  have hc3 : M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2 -
      M 0 0 * M 1 2 * M 1 2 - M 1 1 * M 0 2 * M 0 2 - M 2 2 * M 0 1 * M 0 1 = triF3 m := by
    simp [M, triReducedM3_def, triF3_def]; ring_nf; rw [sq_sqrt3]; ring
  rw [Matrix.charpoly, Matrix.det_fin_three, triCubic_def]
  simp only [Matrix.charmatrix_apply_eq, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.charmatrix_apply_ne, hs10, hs20, hs21, ← hc1, ← hc2, ← hc3,
    map_add, map_sub, map_mul, map_ofNat]
  ring

/-- The characteristic polynomial of `H2 m` factors as $X^2 (\mathrm{triCubic}\, m)^2$. -/
theorem charpoly_H2 (m : ℝ) :
    (H2 m).charpoly = Polynomial.X ^ 2 * (triCubic m) ^ 2 := by
  have hconj : (triSymBasisᵀ * H2 m * triSymBasis).charpoly = (H2 m).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, triSymBasis_mul_transpose_self,
      Matrix.one_mul]
  rw [← hconj, triSymBasis_conj_H2, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_triReducedM3]
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = Polynomial.X ^ 2 := by
    have hd : (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ (0 : ℝ)) := by
      ext i j; simp [Matrix.diagonal_apply]
    rw [hd, Matrix.charpoly_diagonal]; simp [sq]
  rw [h0]; ring

private lemma charpoly_H2_expanded (m : ℝ) :
    (H2 m).charpoly = Polynomial.X ^ 8 - Polynomial.C (2 * triF1 m) * Polynomial.X ^ 7 +
      Polynomial.C ((triF1 m) ^ 2 + 2 * triF2 m) * Polynomial.X ^ 6 -
      Polynomial.C (2 * triF1 m * triF2 m + 2 * triF3 m) * Polynomial.X ^ 5 +
      Polynomial.C ((triF2 m) ^ 2 + 2 * triF1 m * triF3 m) * Polynomial.X ^ 4 -
      Polynomial.C (2 * triF2 m * triF3 m) * Polynomial.X ^ 3 +
      Polynomial.C ((triF3 m) ^ 2) * Polynomial.X ^ 2 := by
  rw [charpoly_H2, triCubic_def]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring

/-- Coefficient $a_2$ (of $\lambda^6$) in $(H_2(m)).\mathrm{charpoly}$ equals
$f_1(m)^2 + 2 f_2(m)$. -/
theorem charpoly_H2_coeff_six (m : ℝ) :
    ((H2 m).charpoly).coeff 6 = (triF1 m) ^ 2 + 2 * triF2 m := by
  rw [charpoly_H2_expanded]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]; norm_num

/-- Recovery of $f_2(m)$ from $f_1(m)$ and the $\lambda^6$-coefficient $a_2$. -/
theorem triF2_eq_half_coeff_six_sub_sq (m : ℝ) :
    triF2 m = (1 / 2) * (((H2 m).charpoly).coeff 6 - (triF1 m) ^ 2) := by
  rw [charpoly_H2_coeff_six]; ring

/-- Coefficient $a_6$ (of $\lambda^2$) in $(H_2(m)).\mathrm{charpoly}$ equals $f_3(m)^2$. -/
theorem charpoly_H2_coeff_two (m : ℝ) : ((H2 m).charpoly).coeff 2 = (triF3 m) ^ 2 := by
  rw [charpoly_H2_expanded]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]; norm_num

/-- For every $m \in \mathbb{R}$, $\sqrt{a_6} = \sqrt{((H_2(m)).\mathrm{charpoly}).\mathrm{coeff}\,
2} = |f_3(m)|$. -/
theorem sqrt_charpoly_H2_coeff_two (m : ℝ) :
    Real.sqrt (((H2 m).charpoly).coeff 2) = |triF3 m| := by
  rw [charpoly_H2_coeff_two, Real.sqrt_sq_eq_abs]

/-- First real eigenvalue $\lambda_3(m)$ of `triReducedM3 m`. -/
noncomputable def triEigenval3 (m : ℝ) : ℝ := (triReducedM3_isHermitian m).eigenvalues 0
/-- Definitional equality for `triEigenval3`. -/
lemma triEigenval3_def (m : ℝ) :
    triEigenval3 m = (triReducedM3_isHermitian m).eigenvalues 0 := by rfl
/-- Second real eigenvalue $\lambda_4(m)$ of `triReducedM3 m`. -/
noncomputable def triEigenval4 (m : ℝ) : ℝ := (triReducedM3_isHermitian m).eigenvalues 1
/-- Definitional equality for `triEigenval4`. -/
lemma triEigenval4_def (m : ℝ) :
    triEigenval4 m = (triReducedM3_isHermitian m).eigenvalues 1 := by rfl
/-- Third real eigenvalue $\lambda_5(m)$ of `triReducedM3 m`. -/
noncomputable def triEigenval5 (m : ℝ) : ℝ := (triReducedM3_isHermitian m).eigenvalues 2
/-- Definitional equality for `triEigenval5`. -/
lemma triEigenval5_def (m : ℝ) :
    triEigenval5 m = (triReducedM3_isHermitian m).eigenvalues 2 := by rfl

/-- Complete real linear factorization of `triCubic m` over $\mathbb{R}$. -/
theorem triCubic_eq_prod_eigenvals (m : ℝ) :
    triCubic m = (Polynomial.X - Polynomial.C (triEigenval3 m)) *
      (Polynomial.X - Polynomial.C (triEigenval4 m)) *
      (Polynomial.X - Polynomial.C (triEigenval5 m)) := by
  rw [← charpoly_triReducedM3, (triReducedM3_isHermitian m).charpoly_eq, Fin.prod_univ_three]; rfl

/-- Complete real linear factorization of `(H2 m).charpoly`. -/
theorem charpoly_H2_eq_prod_eigenvals (m : ℝ) :
    (H2 m).charpoly = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (triEigenval3 m)) ^ 2 *
      (Polynomial.X - Polynomial.C (triEigenval4 m)) ^ 2 *
      (Polynomial.X - Polynomial.C (triEigenval5 m)) ^ 2 := by
  rw [charpoly_H2, triCubic_eq_prod_eigenvals]; ring

private lemma prod_eigenvals_expanded (m : ℝ) :
    (Polynomial.X - Polynomial.C (triEigenval3 m)) *
        (Polynomial.X - Polynomial.C (triEigenval4 m)) *
        (Polynomial.X - Polynomial.C (triEigenval5 m)) =
      Polynomial.X ^ 3 -
        Polynomial.C (triEigenval3 m + triEigenval4 m + triEigenval5 m) * Polynomial.X ^ 2 +
        Polynomial.C (triEigenval3 m * triEigenval4 m + triEigenval3 m * triEigenval5 m +
          triEigenval4 m * triEigenval5 m) * Polynomial.X -
        Polynomial.C (triEigenval3 m * triEigenval4 m * triEigenval5 m) := by
  simp only [map_add, map_mul]; ring

/-- Vieta's sum formula $\lambda_3(m) + \lambda_4(m) + \lambda_5(m) = f_1(m)$. -/
theorem triEigenval_sum (m : ℝ) :
    triEigenval3 m + triEigenval4 m + triEigenval5 m = triF1 m := by
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) (triCubic_eq_prod_eigenvals m)
  rw [triCubic_def, prod_eigenvals_expanded] at hc
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc; norm_num at hc; linarith

/-- Vieta's pairwise-product formula $\lambda_3 \lambda_4 + \lambda_3 \lambda_5 +
\lambda_4 \lambda_5 = f_2(m)$. -/
theorem triEigenval_pair_sum (m : ℝ) :
    triEigenval3 m * triEigenval4 m + triEigenval3 m * triEigenval5 m +
      triEigenval4 m * triEigenval5 m = triF2 m := by
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) (triCubic_eq_prod_eigenvals m)
  rw [triCubic_def, prod_eigenvals_expanded] at hc
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc; norm_num at hc; linarith

/-- Vieta's product formula $\lambda_3(m) \lambda_4(m) \lambda_5(m) = f_3(m)$. -/
theorem triEigenval_prod (m : ℝ) :
    triEigenval3 m * triEigenval4 m * triEigenval5 m = triF3 m := by
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) (triCubic_eq_prod_eigenvals m)
  rw [triCubic_def, prod_eigenvals_expanded] at hc
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc; norm_num at hc; linarith

/-- Trace-character equation $\mathrm{Tr}(H_2(m) \mathscr{D}(A)) = \lambda_1 \chi_1(A) +
\lambda_2 \chi_2(A) + \lambda_3 \chi_3(A) + \lambda_4 \chi_3(A) + \lambda_5 \chi_3(A)$ for every
$m \in \mathbb{R}$ and $A \in S_3$, with $\lambda_1 = \lambda_2 = 0$. -/
theorem trace_H2_mul_triS3RealRep_eq (m : ℝ) (A : Equiv.Perm (Fin 3)) :
    ((Matrix.trace (H2 m * (triS3RealRep A).1) : ℝ) : ℂ) =
      (0 : ℂ) * matCharacter s3Irrep1 A + (0 : ℂ) * matCharacter s3Irrep2 A +
        (triEigenval3 m : ℂ) * matCharacter s3Irrep3 A +
        (triEigenval4 m : ℂ) * matCharacter s3Irrep3 A +
        (triEigenval5 m : ℂ) * matCharacter s3Irrep3 A := by
  have hconj_tr : ∀ B X : Equiv.Perm (Fin 3),
      Matrix.trace (H2 m * (triS3RealRep (B * X * B⁻¹)).1) =
        Matrix.trace (H2 m * (triS3RealRep X).1) := fun B X ↦ by
    have hm : (triS3RealRep (B * X * B⁻¹)).1 =
        (triS3RealRep B).1 * (triS3RealRep X).1 * ((triS3RealRep B)⁻¹).1 := by
      rw [map_mul, map_mul, map_inv]; rfl
    have heq : H2 m * ((triS3RealRep B).1 * (triS3RealRep X).1 * ((triS3RealRep B)⁻¹).1) =
        (triS3RealRep B).1 * (H2 m * (triS3RealRep X).1) * ((triS3RealRep B)⁻¹).1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, H2_comm_triS3RealRep m B]
      simp only [Matrix.mul_assoc]
    rw [hm, heq, trace_conj_eq]
  have hR2_conj : s3R ^ 2 = s3T * s3R * s3T⁻¹ := by decide
  have hTR_conj : s3T * s3R = s3R * s3T * s3R⁻¹ := by decide
  have hTR2_conj : s3T * s3R ^ 2 = (s3R ^ 2) * s3T * (s3R ^ 2)⁻¹ := by decide
  obtain ⟨c3I, c3R, c3R2, c3T, c3TR, c3TR2⟩ := s3_charTable_irrep3
  have hrhs : ∀ w : ℂ, (0 : ℂ) * matCharacter s3Irrep1 A + (0 : ℂ) * matCharacter s3Irrep2 A +
      (triEigenval3 m : ℂ) * w + (triEigenval4 m : ℂ) * w + (triEigenval5 m : ℂ) * w =
      (triF1 m : ℂ) * w := fun w ↦ by
    have hs : (triEigenval3 m : ℂ) + triEigenval4 m + triEigenval5 m = (triF1 m : ℂ) := by
      exact_mod_cast triEigenval_sum m
    linear_combination w * hs
  rw [hrhs]
  rcases s3_elem_cases A with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [triS3RealRep_s3I, Matrix.mul_one, trace_H2, c3I, triF1_def]; push_cast; ring
  · rw [trace_H2_mul_s3R, c3R, triF1_def]; push_cast; ring
  · rw [c3R2, hR2_conj, hconj_tr s3T s3R, trace_H2_mul_s3R, triF1_def]; push_cast; ring
  · rw [trace_H2_mul_s3T, c3T]; simp
  · rw [c3TR, hTR_conj, hconj_tr s3R s3T, trace_H2_mul_s3T]; simp
  · rw [c3TR2, hTR2_conj, hconj_tr (s3R ^ 2) s3T, trace_H2_mul_s3T]; simp

/-- Solving the three trace equations at $A = I, R, T$ uniquely determines $\lambda_1 = 0$,
$\lambda_2 = 0$, and $\lambda_3 + \lambda_4 + \lambda_5 = f_1(m)$. -/
theorem solve_trace_equations_H2 (m : ℝ) {lam1 lam2 lam3 lam4 lam5 : ℝ}
    (hI : lam1 + lam2 + 2 * (lam3 + lam4 + lam5) = Matrix.trace (H2 m))
    (hR : lam1 + lam2 - (lam3 + lam4 + lam5) = Matrix.trace (H2 m * (triS3RealRep s3R).1))
    (hT : lam1 - lam2 = Matrix.trace (H2 m * (triS3RealRep s3T).1)) :
    lam1 = 0 ∧ lam2 = 0 ∧ lam3 + lam4 + lam5 = triF1 m := by
  rw [trace_H2] at hI; rw [trace_H2_mul_s3R] at hR; rw [trace_H2_mul_s3T] at hT
  rw [triF1_def]; refine ⟨by linarith, by linarith, by linarith⟩

/-- Existential summary of the real spectral factorization and Vieta identities of `H2 m`. -/
theorem exists_real_eigenvalues_H2 (m : ℝ) :
    ∃ lam3 lam4 lam5 : ℝ,
      (H2 m).charpoly.IsRoot lam3 ∧ (H2 m).charpoly.IsRoot lam4 ∧ (H2 m).charpoly.IsRoot lam5 ∧
      triCubic m = (Polynomial.X - Polynomial.C lam3) * (Polynomial.X - Polynomial.C lam4) *
        (Polynomial.X - Polynomial.C lam5) ∧
      (H2 m).charpoly = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C lam3) ^ 2 *
        (Polynomial.X - Polynomial.C lam4) ^ 2 * (Polynomial.X - Polynomial.C lam5) ^ 2 ∧
      lam3 + lam4 + lam5 = triF1 m ∧
      lam3 * lam4 + lam3 * lam5 + lam4 * lam5 = triF2 m ∧
      lam3 * lam4 * lam5 = triF3 m ∧
      Real.sqrt (((H2 m).charpoly).coeff 2) = |triF3 m| := by
  refine ⟨triEigenval3 m, triEigenval4 m, triEigenval5 m, ?_, ?_, ?_,
    triCubic_eq_prod_eigenvals m, charpoly_H2_eq_prod_eigenvals m, triEigenval_sum m,
    triEigenval_pair_sum m, triEigenval_prod m, sqrt_charpoly_H2_coeff_two m⟩ <;>
    (rw [Polynomial.IsRoot.def, charpoly_H2_eq_prod_eigenvals]; simp)

/-! ### Compiled-source discrepancy counterexamples at $m = 1$ for $\sqrt{a_6}$ and cubic roots -/

/-- At the positive mass $m = 1$, $f_3(1) = 6 - 6 \sqrt{3}$. -/
theorem triF3_one : triF3 1 = 6 - 6 * Real.sqrt 3 := by rw [triF3_def]; ring

/-- At the positive mass $m = 1$, $f_3(1) < 0$. -/
theorem triF3_one_neg : triF3 1 < 0 := by
  rw [triF3_one]
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- At $m = 1$, $\lambda_3 \lambda_4 \lambda_5 = f_3(1)$ does not equal
$\sqrt{a_6} = \sqrt{((H_2(1)).\mathrm{charpoly}).\mathrm{coeff}\, 2}$. -/
theorem triF3_one_ne_sqrt_coeff_two :
    triF3 1 ≠ Real.sqrt (((H2 1).charpoly).coeff 2) := by
  intro h
  have hnonneg : 0 ≤ Real.sqrt (((H2 1).charpoly).coeff 2) := Real.sqrt_nonneg _
  linarith [triF3_one_neg]

/-- At $m = 1$, $\lambda_1 = 0$ is not a root of `triCubic 1` (confirming that the roots of
`triCubic m` are $\lambda_3, \lambda_4, \lambda_5$ rather than
$\lambda_1, \lambda_2, \lambda_3$). -/
theorem eval_zero_triCubic_one_ne_zero : Polynomial.eval 0 (triCubic 1) ≠ 0 := by
  have hev : Polynomial.eval 0 (triCubic 1) = -triF3 1 := by rw [triCubic_def]; simp
  rw [hev, neg_ne_zero]
  exact triF3_one_neg.ne

/-! ### Palmore's degeneracy theorem for the triangle + center configuration -/

/-- An $8 \times 8$ planar central-configuration Hessian matrix $H$ is degenerate when $0$ has
algebraic multiplicity strictly greater than $2$ in $H.\mathrm{charpoly}$. -/
def IsDegenerateCentralConfigHessian (H : Matrix (Fin 8) (Fin 8) ℝ) : Prop :=
  2 < H.charpoly.rootMultiplicity 0
/-- Definitional equality for `IsDegenerateCentralConfigHessian`. -/
lemma isDegenerateCentralConfigHessian_def (H : Matrix (Fin 8) (Fin 8) ℝ) :
    IsDegenerateCentralConfigHessian H = (2 < H.charpoly.rootMultiplicity 0) := by rfl

/-- Unfolding equivalence for `IsDegenerateCentralConfigHessian`. -/
@[simp, grind =]
lemma isDegenerateCentralConfigHessian_iff (H : Matrix (Fin 8) (Fin 8) ℝ) :
    IsDegenerateCentralConfigHessian H ↔ 2 < H.charpoly.rootMultiplicity 0 := by rfl

/-- For any symmetric $8 \times 8$ real matrix $H$, the algebraic multiplicity of $0$ in
$H.\mathrm{charpoly}$ equals $\dim_{\mathbb{R}}(\ker H)$. -/
theorem rootMultiplicity_zero_eq_finrank_ker {H : Matrix (Fin 8) (Fin 8) ℝ} (hH : H.IsSymm) :
    H.charpoly.rootMultiplicity 0 = Module.finrank ℝ (LinearMap.ker H.mulVecLin) := by
  classical
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  have hcount : H.charpoly.rootMultiplicity 0 = H.charpoly.roots.count 0 :=
    (Polynomial.count_roots H.charpoly).symm
  rw [hcount, hHerm.roots_charpoly_eq_eigenvalues]
  have hmap : Multiset.count (0 : ℝ)
      (Multiset.map (RCLike.ofReal ∘ hHerm.eigenvalues) Finset.univ.val) =
      Fintype.card {i : Fin 8 // hHerm.eigenvalues i = 0} := by
    change Multiset.count (0 : ℝ) (Multiset.map hHerm.eigenvalues Finset.univ.val) = _
    rw [Multiset.count_map, Fintype.card_subtype]
    simp only [eq_comm]; rfl
  rw [hmap]
  have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrank : Module.finrank ℝ (LinearMap.range H.mulVecLin) =
      Fintype.card {i : Fin 8 // ¬ hHerm.eigenvalues i = 0} := by
    rw [← Matrix.rank, hHerm.rank_eq_card_non_zero_eigs]
  have hcompl := Fintype.card_subtype_compl (fun i : Fin 8 ↦ hHerm.eigenvalues i = 0)
  have hle : Fintype.card {i : Fin 8 // hHerm.eigenvalues i = 0} ≤ 8 := by
    simpa using Fintype.card_subtype_le (fun i : Fin 8 ↦ hHerm.eigenvalues i = 0)
  simp only [Fintype.card_fin] at hcompl
  omega

/-- For any symmetric $8 \times 8$ real matrix $H$, `IsDegenerateCentralConfigHessian H` holds if
and only if $\dim_{\mathbb{R}}(\ker H) > 2$. -/
theorem isDegenerateCentralConfigHessian_iff_finrank_ker {H : Matrix (Fin 8) (Fin 8) ℝ}
    (hH : H.IsSymm) :
    IsDegenerateCentralConfigHessian H ↔ 2 < Module.finrank ℝ (LinearMap.ker H.mulVecLin) := by
  rw [isDegenerateCentralConfigHessian_iff, rootMultiplicity_zero_eq_finrank_ker hH]

/-- Palmore's critical center mass $m^* = \frac{2\sqrt{3} + 9}{18\sqrt{3} - 15}$ at which the
center plus equilateral triangle central configuration becomes degenerate. -/
noncomputable def palmoreMass : ℝ := (2 * Real.sqrt 3 + 9) / (18 * Real.sqrt 3 - 15)
/-- Definitional equality for `palmoreMass`. -/
lemma palmoreMass_def : palmoreMass = (2 * Real.sqrt 3 + 9) / (18 * Real.sqrt 3 - 15) := by rfl

private lemma palmore_denom_pos : 0 < 18 * Real.sqrt 3 - 15 := by
  have hsq : (15 : ℝ) ^ 2 < (18 * Real.sqrt 3) ^ 2 := by rw [mul_pow, sq_sqrt3]; norm_num
  nlinarith [sqrt3_pos]

/-- Strict positivity $0 < m^*$ of `palmoreMass`. -/
theorem palmoreMass_pos : 0 < palmoreMass := by
  rw [palmoreMass_def]; exact div_pos (by linarith [sqrt3_pos]) palmore_denom_pos

private lemma triF3_factorization (m : ℝ) :
    triF3 m = -(1 / 4) * m * ((18 * Real.sqrt 3 - 15) * m - (2 * Real.sqrt 3 + 9)) *
      (3 * m + Real.sqrt 3) := by
  rw [triF3_def]; ring_nf; rw [sq_sqrt3]; ring

/-- Complete root characterization of $f_3(m)$ over $\mathbb{R}$: $f_3(m) = 0$ if and only if
$m = 0$, $m = \text{palmoreMass}$, or $m = -\sqrt{3} / 3$. -/
theorem triF3_eq_zero_iff (m : ℝ) :
    triF3 m = 0 ↔ m = 0 ∨ m = palmoreMass ∨ m = -Real.sqrt 3 / 3 := by
  rw [triF3_factorization]
  have hd : 18 * Real.sqrt 3 - 15 ≠ 0 := palmore_denom_pos.ne'
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp h with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rcases mul_eq_zero.mp h1 with hneg | hm0
        · norm_num at hneg
        · exact Or.inl hm0
      · right; left; rw [palmoreMass_def, eq_div_iff hd]; linarith
    · right; right; linarith
  · rintro (rfl | rfl | rfl)
    · ring
    · rw [palmoreMass_def, mul_div_cancel₀ _ hd]; ring
    · ring

private lemma triF2_pos_of_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 < triF2 m := by
  have h11 : (18 : ℝ) < 11 * Real.sqrt 3 := by
    have hsq : (18 : ℝ) ^ 2 < (11 * Real.sqrt 3) ^ 2 := by rw [mul_pow, sq_sqrt3]; norm_num
    nlinarith [sqrt3_pos]
  have hm2 : 0 ≤ (11 * Real.sqrt 3 - 18) * m ^ 2 := mul_nonneg (by linarith) (sq_nonneg m)
  have hm3 : 0 ≤ 18 * m ^ 3 := by positivity
  have hm1 : 0 ≤ (15 * Real.sqrt 3 + 5) * m := mul_nonneg (by linarith [sqrt3_pos]) hm
  rw [triF2_def]; linarith

private lemma triCubic_monic (m : ℝ) : (triCubic m).Monic := by
  rw [← charpoly_triReducedM3]; exact Matrix.charpoly_monic (triReducedM3 m)

private lemma triCubic_ne_zero (m : ℝ) : triCubic m ≠ 0 := (triCubic_monic m).ne_zero

private lemma rootMultiplicity_zero_charpoly_H2_eq (m : ℝ) :
    ((H2 m).charpoly).rootMultiplicity 0 = 2 * (triCubic m).rootMultiplicity 0 + 2 := by
  have hcp : (H2 m).charpoly =
      ((triCubic m) * (triCubic m)) * (Polynomial.X - Polynomial.C 0) ^ 2 := by
    rw [charpoly_H2, Polynomial.C_0, sub_zero, sq]; ring
  have hnz : (triCubic m) * (triCubic m) ≠ 0 :=
    mul_ne_zero (triCubic_ne_zero m) (triCubic_ne_zero m)
  rw [hcp, Polynomial.rootMultiplicity_mul_X_sub_C_pow hnz,
    Polynomial.rootMultiplicity_mul hnz]; omega

/-- **Palmore's Degeneracy Theorem**: for any positive center mass $m > 0$, `H2 m` is degenerate if
and only if $m = \text{palmoreMass}$. -/
theorem isDegenerate_H2_iff {m : ℝ} (hm : 0 < m) :
    IsDegenerateCentralConfigHessian (H2 m) ↔ m = palmoreMass := by
  rw [isDegenerateCentralConfigHessian_iff, rootMultiplicity_zero_charpoly_H2_eq]
  have hpos_iff : 2 < 2 * (triCubic m).rootMultiplicity 0 + 2 ↔
      0 < (triCubic m).rootMultiplicity 0 := by omega
  have heval : Polynomial.eval 0 (triCubic m) = -triF3 m := by rw [triCubic_def]; simp
  rw [hpos_iff, Polynomial.rootMultiplicity_pos (triCubic_ne_zero m), Polynomial.IsRoot.def,
    heval, neg_eq_zero, triF3_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl h)⟩
  rcases h with rfl | h | rfl
  · exact absurd rfl hm.ne'
  · exact h
  · linarith [sqrt3_pos]

/-- At Palmore's critical mass $m^* = \text{palmoreMass}$, $0$ is a simple root (multiplicity $1$)
of `triCubic palmoreMass`. -/
theorem rootMultiplicity_zero_triCubic_palmoreMass :
    (triCubic palmoreMass).rootMultiplicity 0 = 1 := by
  have hf3 : triF3 palmoreMass = 0 :=
    (triF3_eq_zero_iff palmoreMass).mpr (Or.inr (Or.inl rfl))
  set q : Polynomial ℝ :=
    Polynomial.X ^ 2 - Polynomial.C (triF1 palmoreMass) * Polynomial.X +
      Polynomial.C (triF2 palmoreMass)
  have hcub : triCubic palmoreMass = q * (Polynomial.X - Polynomial.C 0) ^ 1 := by
    rw [triCubic_def, hf3]; dsimp only [q]; simp only [map_zero, sub_zero, pow_one]; ring
  have hq_ev : Polynomial.eval 0 q = triF2 palmoreMass := by dsimp only [q]; simp
  have hq_not_root : ¬ Polynomial.IsRoot q 0 := by
    rw [Polynomial.IsRoot.def, hq_ev]
    exact (triF2_pos_of_nonneg palmoreMass_pos.le).ne'
  have hq_nz : q ≠ 0 := fun h0 ↦ hq_not_root (by rw [h0]; simp)
  rw [hcub, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq_nz,
    Polynomial.rootMultiplicity_eq_zero hq_not_root, zero_add]

/-- At `palmoreMass`, `(H2 palmoreMass).charpoly` has root multiplicity $4$ at $0$. -/
theorem rootMultiplicity_zero_charpoly_H2_palmoreMass :
    ((H2 palmoreMass).charpoly).rootMultiplicity 0 = 4 := by
  rw [rootMultiplicity_zero_charpoly_H2_eq, rootMultiplicity_zero_triCubic_palmoreMass]

/-- At `palmoreMass`, the root multiplicity of $0$ in `(H2 palmoreMass).charpoly` is $4 \ne 3$. -/
theorem rootMultiplicity_zero_charpoly_H2_palmoreMass_ne_three :
    ((H2 palmoreMass).charpoly).rootMultiplicity 0 ≠ 3 := by
  rw [rootMultiplicity_zero_charpoly_H2_palmoreMass]; decide

/-- At `palmoreMass`, $\dim_{\mathbb{R}}(\ker H_2(m^*)) = 4$. -/
theorem finrank_ker_H2_palmoreMass :
    Module.finrank ℝ (LinearMap.ker (H2 palmoreMass).mulVecLin) = 4 := by
  rw [← rootMultiplicity_zero_eq_finrank_ker (H2_isSymm palmoreMass),
    rootMultiplicity_zero_charpoly_H2_palmoreMass]

end Papers.arxiv_2106_06346
