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

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Equal-Mass Square Central Configuration and Its $D_4$ Hessian Spectrum

This module formalizes the equal-mass planar square central configuration and the representation-
theoretic determination of its scaled-potential Hessian spectrum from Zhihong Xia and Tingjie Zhou,
*Symmetry in $n$-body problem via group representations* (`arXiv:2106.06346`, §3.2), in Lean
under standard Lean axioms.

## Main declarations

- `squareMasses`, `squareVec`, `squareConfig`: equal unit masses $m = (1, 1, 1, 1)$ and the planar
  square configuration $z_0 = (2, 0, 0, 2, -2, 0, 0, -2) \in \mathbb{R}^8$, proved collision-free
  and verified to satisfy `IsPlanarCentralConfigWith` with multiplier $-(\sqrt{2}/16 + 1/32)$ as
  well as vanishing Fréchet gradients of $\sqrt{I}\,U$ and $\sqrt{2I}\,U$.
- `H1`, `hessianMatrix_sqrtTwoInertia_square`: the explicit $8 \times 8$ real symmetric matrix $H_1$
  and the proof that `hessianMatrix (sqrtTwoInertiaPotentialVec4 squareMasses) squareVec = H1`.
- `rotPiHalf`, `rotPi`, `reflF`, `reflG`, `squareD4RealRep`, `squareD4Rep`: the $2 \times 2$
  rotation/reflection blocks, the degree-$8$ orthogonal representation $\mathscr{D}$ of $D_4$, its
  block-matrix evaluations on $a, a^2, r, ar$, character table $\chi = (8, 0, 0, 0, 0)$, and
  irreducible decomposition $\mathscr{D} \sim \mathscr{D}_1 \oplus \mathscr{D}_2 \oplus
  \mathscr{D}_3 \oplus \mathscr{D}_4 \oplus 2\mathscr{D}_5$.
- `H1_comm_squareD4RealRep`, `squareSymBasis`, `squareSymBasis_conj_H1`,
  `squareSymBasis_conj_squareD4RealRep`: $D_4$-equivariance of $H_1$ and the orthogonal $8 \times 8$
  symmetry-adapted eigenbasis simultaneously diagonalizing $H_1$ and block-diagonalizing
  $\mathscr{D}$.
- `trace_H1_mul_squareD4RealRep`, `det_H1_add_one`, `charpoly_H1`,
  `rootMultiplicity_zero_charpoly_H1`, `ker_H1_mulVecLin`, `finrank_ker_H1_mulVecLin`: equivariant
  trace equations, determinant identity, characteristic polynomial, root multiplicity $2$ at $0$,
  and two-dimensional zero-mode kernel spanned by `squareVec` and `blockJ8 *ᵥ squareVec`.

## Source correspondence

From `main_rev.tex` (`arXiv:2106.06346`, §3.2, lines 579–841):
- Square configuration, criticality, and Hessian $H_1$ (lines 580–611): `squareMasses`, `squareVec`,
  `squareConfig`, `isPlanarCentralConfigWith_square`, `H1`, `hessianMatrix_sqrtTwoInertia_square`.
- $D_4$ representation $\mathscr{D}$, Table 4 (`\label{tab:my_label4}`), and decomposition
  (lines 613–756): `squareD4RealRep`, `squareD4Rep`, `squareD4Rep_charTable`,
  `charInner_squareD4Rep_d4IrrepFamily`, `matCharacter_squareD4Rep_decomp`,
  `squareD4Rep_equiv_multiSum`.
- $D_4$-invariance of $H_1$, trace formula (`\label{trace d4}`), determinant, spectrum, and kernel
  (lines 757–841): `H1_comm_squareD4RealRep`, `squareSymBasis`, `trace_H1_mul_squareD4RealRep`,
  `square_trace_linear_system_iff`, `det_H1_add_one`, `charpoly_H1`, `ker_H1_mulVecLin`.
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators InnerProductSpace Matrix Polynomial

/-! ### Equal-mass planar square configuration and central-configuration criticality -/

/-- Equal unit masses $m = (1, 1, 1, 1)$ for the planar four-body square problem. -/
def squareMasses : Fin 4 → ℝ := fun _ ↦ 1

/-- Definitional unfolding lemma for `squareMasses`. -/
theorem squareMasses_def : squareMasses = fun _ ↦ 1 := by rfl

/-- Each particle in `squareMasses` has unit mass $1$. -/
@[simp, grind =]
theorem squareMasses_apply (i : Fin 4) : squareMasses i = 1 := by rfl

private lemma squareMasses_pos (i : Fin 4) : 0 < squareMasses i := by simp

/-- Every entry of the flattened eight-component mass vector for `squareMasses` equals $1$. -/
@[simp, grind =]
theorem massVec8_squareMasses (idx : Fin 8) : massVec8 squareMasses idx = 1 := by
  fin_cases idx <;> simp

/-- Flattened coordinate vector $z_0 = (2, 0, 0, 2, -2, 0, 0, -2) \in \mathbb{R}^8$ of the planar
square configuration centered at the origin. -/
def squareVec : Fin 8 → ℝ := ![2, 0, 0, 2, -2, 0, 0, -2]

/-- Definitional unfolding lemma for `squareVec`. -/
theorem squareVec_def : squareVec = ![2, 0, 0, 2, -2, 0, 0, -2] := by rfl

/-- Planar four-body configuration $q_0 = ((2, 0), (0, 2), (-2, 0), (0, -2))$ corresponding to
`squareVec` under `vec8EquivConfig`. -/
noncomputable def squareConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  vec8EquivConfig squareVec

/-- Definitional unfolding lemma for `squareConfig`. -/
theorem squareConfig_def : squareConfig = vec8EquivConfig squareVec := by rfl

@[simp] private lemma squareVec_0 : squareVec 0 = 2 := rfl
@[simp] private lemma squareVec_1 : squareVec 1 = 0 := rfl
@[simp] private lemma squareVec_2 : squareVec 2 = 0 := rfl
@[simp] private lemma squareVec_3 : squareVec 3 = 2 := rfl
@[simp] private lemma squareVec_4 : squareVec 4 = -2 := rfl
@[simp] private lemma squareVec_5 : squareVec 5 = 0 := rfl
@[simp] private lemma squareVec_6 : squareVec 6 = 0 := rfl
@[simp] private lemma squareVec_7 : squareVec 7 = -2 := rfl

/-- Applying `vec8EquivConfig.symm` to `squareConfig` recovers `squareVec`. -/
@[simp, grind =]
theorem vec8EquivConfig_symm_squareConfig : vec8EquivConfig.symm squareConfig = squareVec := by
  rw [squareConfig_def, ContinuousLinearEquiv.symm_apply_apply]

private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq zero_le_two]

private lemma sqrt_sixteen_eq : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

@[simp] private lemma inv_two_sqrt_two_pow_three :
    ((2 * Real.sqrt 2) ^ 3)⁻¹ = Real.sqrt 2 / 32 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  apply inv_eq_of_mul_eq_one_right
  linear_combination ((Real.sqrt 2 ^ 2 + 2) / 4) * hs2

@[simp] private lemma inv_two_sqrt_two_pow_five :
    ((2 * Real.sqrt 2) ^ 5)⁻¹ = Real.sqrt 2 / 256 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  apply inv_eq_of_mul_eq_one_right
  linear_combination ((Real.sqrt 2 ^ 4 + 2 * Real.sqrt 2 ^ 2 + 4) / 8) * hs2

private lemma inv_two_sqrt_two : (2 * Real.sqrt 2)⁻¹ = Real.sqrt 2 / 4 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  apply inv_eq_of_mul_eq_one_right
  linear_combination (1 / 2 : ℝ) * hs2

/-- Side length `pairDist4 squareVec 0 1 = 2 * √2` between adjacent vertices $0$ and $1$. -/
@[simp] theorem pairDist4_squareVec_01 : pairDist4 squareVec 0 1 = 2 * Real.sqrt 2 := by
  rw [pairDist4_def, squareVec_def, ← sqrt_eight_eq]; congr 1; norm_num

/-- Diagonal length `pairDist4 squareVec 0 2 = 4` between opposite vertices $0$ and $2$. -/
@[simp] theorem pairDist4_squareVec_02 : pairDist4 squareVec 0 2 = 4 := by
  rw [pairDist4_def, squareVec_def, ← sqrt_sixteen_eq]; congr 1; norm_num

/-- Side length `pairDist4 squareVec 0 3 = 2 * √2` between adjacent vertices $0$ and $3$. -/
@[simp] theorem pairDist4_squareVec_03 : pairDist4 squareVec 0 3 = 2 * Real.sqrt 2 := by
  rw [pairDist4_def, squareVec_def, ← sqrt_eight_eq]; congr 1; norm_num

/-- Side length `pairDist4 squareVec 1 2 = 2 * √2` between adjacent vertices $1$ and $2$. -/
@[simp] theorem pairDist4_squareVec_12 : pairDist4 squareVec 1 2 = 2 * Real.sqrt 2 := by
  rw [pairDist4_def, squareVec_def, ← sqrt_eight_eq]; congr 1; norm_num

/-- Diagonal length `pairDist4 squareVec 1 3 = 4` between opposite vertices $1$ and $3$. -/
@[simp] theorem pairDist4_squareVec_13 : pairDist4 squareVec 1 3 = 4 := by
  rw [pairDist4_def, squareVec_def, ← sqrt_sixteen_eq]; congr 1; norm_num

/-- Side length `pairDist4 squareVec 2 3 = 2 * √2` between adjacent vertices $2$ and $3$. -/
@[simp] theorem pairDist4_squareVec_23 : pairDist4 squareVec 2 3 = 2 * Real.sqrt 2 := by
  rw [pairDist4_def, squareVec_def, ← sqrt_eight_eq]; congr 1; norm_num

private lemma pairDist4_squareVec_10 : pairDist4 squareVec 1 0 = 2 * Real.sqrt 2 := by
  rw [pairDist4_comm, pairDist4_squareVec_01]
private lemma pairDist4_squareVec_20 : pairDist4 squareVec 2 0 = 4 := by
  rw [pairDist4_comm, pairDist4_squareVec_02]
private lemma pairDist4_squareVec_30 : pairDist4 squareVec 3 0 = 2 * Real.sqrt 2 := by
  rw [pairDist4_comm, pairDist4_squareVec_03]
private lemma pairDist4_squareVec_21 : pairDist4 squareVec 2 1 = 2 * Real.sqrt 2 := by
  rw [pairDist4_comm, pairDist4_squareVec_12]
private lemma pairDist4_squareVec_31 : pairDist4 squareVec 3 1 = 4 := by
  rw [pairDist4_comm, pairDist4_squareVec_13]
private lemma pairDist4_squareVec_32 : pairDist4 squareVec 3 2 = 2 * Real.sqrt 2 := by
  rw [pairDist4_comm, pairDist4_squareVec_23]

/-- The planar square configuration `squareConfig` is collision-free. -/
theorem isCollisionFree_squareConfig : Dynamics.IsCollisionFree squareConfig := by
  rw [Dynamics.isCollisionFree_iff]
  intro a b hab heq
  have hnorm : ‖squareConfig a - squareConfig b‖ = 0 := by simp [heq]
  rw [squareConfig_def, norm_vec8EquivConfig_sub] at hnorm
  have hpos : 0 < pairDist4 squareVec a b := by
    fin_cases a <;> fin_cases b
    all_goals try exact (hab rfl).elim
    all_goals simp [pairDist4_squareVec_10, pairDist4_squareVec_20, pairDist4_squareVec_30,
      pairDist4_squareVec_21, pairDist4_squareVec_31, pairDist4_squareVec_32]
  linarith

private lemma massNormSq_square :
    Dynamics.massNormSq squareMasses (vec8EquivConfig squareVec) = 16 := by
  rw [massNormSq_vec8EquivConfig_eq_four_terms, squareVec_def]; norm_num

private lemma massNormSq_square_pos :
    0 < Dynamics.massNormSq squareMasses (vec8EquivConfig squareVec) := by
  rw [massNormSq_square]; norm_num

private lemma sqrt_massNormSq_square :
    Real.sqrt (Dynamics.massNormSq squareMasses (vec8EquivConfig squareVec)) = 4 := by
  rw [massNormSq_square, sqrt_sixteen_eq]

/-- The moment of inertia of the equal-mass square configuration `squareVec` equals $8$. -/
theorem inertiaVec4_square : inertiaVec4 squareMasses squareVec = 8 := by
  rw [inertiaVec4_def, massNormSq_square]; norm_num

/-- The planar `momentOfInertia` of `squareConfig` with `squareMasses` equals $8$. -/
theorem momentOfInertia_squareConfig : momentOfInertia squareMasses squareConfig = 8 := by
  rw [momentOfInertia_eq_half_massNormSq, squareConfig_def, massNormSq_square]; norm_num

/-- The Newtonian potential of the equal-mass square configuration `squareVec` equals
$\sqrt{2} + 1/2$. -/
theorem potentialVec4_square :
    potentialVec4 squareMasses squareVec = Real.sqrt 2 + 1 / 2 := by
  rw [potentialVec4_eq_six_terms]
  simp only [pairDist4_squareVec_01, pairDist4_squareVec_02, pairDist4_squareVec_03,
    pairDist4_squareVec_12, pairDist4_squareVec_13, pairDist4_squareVec_23,
    squareMasses_apply, mul_one, div_eq_mul_inv, inv_two_sqrt_two]
  ring

/-- The Newtonian potential `Dynamics.newtonianPotential` of `squareConfig` equals
$\sqrt{2} + 1/2$. -/
theorem newtonianPotential_squareConfig :
    Dynamics.newtonianPotential squareMasses squareConfig = Real.sqrt 2 + 1 / 2 := by
  rw [squareConfig_def, ← potentialVec4_def, potentialVec4_square]

/-- The equal-mass planar square configuration `squareConfig` is a central configuration with exact
multiplier $\lambda = -(\sqrt{2}/16 + 1/32)$. -/
theorem isPlanarCentralConfigWith_square :
    IsPlanarCentralConfigWith squareMasses squareConfig (-(Real.sqrt 2 / 16 + 1 / 32)) := by
  rw [isPlanarCentralConfigWith_iff]
  refine ⟨isCollisionFree_squareConfig, fun i ↦ ?_⟩
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_four]
  simp_rw [squareConfig_def, norm_vec8EquivConfig_sub, div_eq_mul_inv]
  fin_cases i <;> (ext c; (fin_cases c <;> simp [pairDist4_squareVec_10, pairDist4_squareVec_20,
    pairDist4_squareVec_30, pairDist4_squareVec_21, pairDist4_squareVec_31,
    pairDist4_squareVec_32]); ring)

/-- The equal-mass planar square configuration `squareConfig` is a planar central configuration. -/
theorem isPlanarCentralConfig_square : IsPlanarCentralConfig squareMasses squareConfig :=
  isPlanarCentralConfig_iff.mpr ⟨_, isPlanarCentralConfigWith_square⟩

/-- The Fréchet derivative of `scaledPotential squareMasses` ($\sqrt{I}\,U$) vanishes at
`squareConfig`. -/
theorem fderiv_scaledPotential_square :
    fderiv ℝ (scaledPotential squareMasses) squareConfig = 0 :=
  (fderiv_scaledPotential_eq_zero_iff (by norm_num) squareMasses_pos
    isCollisionFree_squareConfig).mpr isPlanarCentralConfig_square

/-- The Fréchet derivative of `sqrtTwoInertiaPotential squareMasses` ($\sqrt{2I}\,U$) vanishes at
`squareConfig`. -/
theorem fderiv_sqrtTwoInertiaPotential_square :
    fderiv ℝ (sqrtTwoInertiaPotential squareMasses) squareConfig = 0 :=
  (fderiv_sqrtTwoInertiaPotential_eq_zero_iff (by norm_num) squareMasses_pos
    isCollisionFree_squareConfig).mpr isPlanarCentralConfig_square

private lemma scaledPotentialVec4_eq_comp (m : Fin 4 → ℝ) :
    scaledPotentialVec4 m = fun z ↦ scaledPotential m (vec8EquivConfig z) := by
  ext z
  rw [scaledPotentialVec4_def, inertiaVec4_def, potentialVec4_def, scaledPotential_def,
    momentOfInertia_eq_half_massNormSq]

/-- The coordinate Fréchet gradient of `scaledPotentialVec4 squareMasses` ($\sqrt{I}\,U$) vanishes
at `squareVec`. -/
theorem gradVec_scaledPotentialVec4_square :
    gradVec (scaledPotentialVec4 squareMasses) squareVec = 0 := by
  rw [← fderiv_eq_zero_iff_gradVec_eq_zero, scaledPotentialVec4_eq_comp]
  have hd : DifferentiableAt ℝ (scaledPotential squareMasses) (vec8EquivConfig squareVec) := by
    rw [← squareConfig_def]
    exact (hasFDerivAt_scaledPotential (by norm_num) squareMasses_pos
      isCollisionFree_squareConfig).differentiableAt
  have hcomp : HasFDerivAt (fun z ↦ scaledPotential squareMasses (vec8EquivConfig z))
      ((fderiv ℝ (scaledPotential squareMasses) squareConfig).comp
        vec8EquivConfig.toContinuousLinearMap) squareVec := by
    rw [squareConfig_def]
    exact hd.hasFDerivAt.comp squareVec vec8EquivConfig.hasFDerivAt
  rw [hcomp.fderiv, fderiv_scaledPotential_square, ContinuousLinearMap.zero_comp]

/-- The coordinate Fréchet gradient of `sqrtTwoInertiaPotentialVec4 squareMasses` ($\sqrt{2I}\,U$)
vanishes at `squareVec`. -/
theorem gradVec_sqrtTwoInertiaPotentialVec4_square :
    gradVec (sqrtTwoInertiaPotentialVec4 squareMasses) squareVec = 0 :=
  (gradVec_scaledPotentialVec4_eq_zero_iff squareMasses squareVec).mp
    gradVec_scaledPotentialVec4_square

/-! ### Explicit Hessian matrix $H_1$ of $\sqrt{2I}\,U$ at $z_0$ -/

/-- Explicit $8 \times 8$ real Hessian matrix $H_1$ of $\sqrt{2I}\,U$ evaluated at the equal-mass
square configuration $z_0 = (2, 0, 0, 2, -2, 0, 0, -2)$. -/
noncomputable def H1 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of
    ![![3 * Real.sqrt 2 / 16 + 5 / 32, 0, -Real.sqrt 2 / 16, -3 / 32,
        3 * Real.sqrt 2 / 16 - 1 / 32, 0, -Real.sqrt 2 / 16, 3 / 32],
      ![0, 3 * Real.sqrt 2 / 8 + 1 / 16, 3 * Real.sqrt 2 / 16, -Real.sqrt 2 / 16,
        0, 1 / 16, -3 * Real.sqrt 2 / 16, -Real.sqrt 2 / 16],
      ![-Real.sqrt 2 / 16, 3 * Real.sqrt 2 / 16, 3 * Real.sqrt 2 / 8 + 1 / 16, 0,
        -Real.sqrt 2 / 16, -3 * Real.sqrt 2 / 16, 1 / 16, 0],
      ![-3 / 32, -Real.sqrt 2 / 16, 0, 3 * Real.sqrt 2 / 16 + 5 / 32,
        3 / 32, -Real.sqrt 2 / 16, 0, 3 * Real.sqrt 2 / 16 - 1 / 32],
      ![3 * Real.sqrt 2 / 16 - 1 / 32, 0, -Real.sqrt 2 / 16, 3 / 32,
        3 * Real.sqrt 2 / 16 + 5 / 32, 0, -Real.sqrt 2 / 16, -3 / 32],
      ![0, 1 / 16, -3 * Real.sqrt 2 / 16, -Real.sqrt 2 / 16,
        0, 3 * Real.sqrt 2 / 8 + 1 / 16, 3 * Real.sqrt 2 / 16, -Real.sqrt 2 / 16],
      ![-Real.sqrt 2 / 16, -3 * Real.sqrt 2 / 16, 1 / 16, 0,
        -Real.sqrt 2 / 16, 3 * Real.sqrt 2 / 16, 3 * Real.sqrt 2 / 8 + 1 / 16, 0],
      ![3 / 32, -Real.sqrt 2 / 16, 0, 3 * Real.sqrt 2 / 16 - 1 / 32,
        -3 / 32, -Real.sqrt 2 / 16, 0, 3 * Real.sqrt 2 / 16 + 5 / 32]]

/-- Definitional unfolding lemma for `H1`. -/
theorem H1_def :
    H1 =
      Matrix.of
        ![![3 * Real.sqrt 2 / 16 + 5 / 32, 0, -Real.sqrt 2 / 16, -3 / 32,
            3 * Real.sqrt 2 / 16 - 1 / 32, 0, -Real.sqrt 2 / 16, 3 / 32],
          ![0, 3 * Real.sqrt 2 / 8 + 1 / 16, 3 * Real.sqrt 2 / 16, -Real.sqrt 2 / 16,
            0, 1 / 16, -3 * Real.sqrt 2 / 16, -Real.sqrt 2 / 16],
          ![-Real.sqrt 2 / 16, 3 * Real.sqrt 2 / 16, 3 * Real.sqrt 2 / 8 + 1 / 16, 0,
            -Real.sqrt 2 / 16, -3 * Real.sqrt 2 / 16, 1 / 16, 0],
          ![-3 / 32, -Real.sqrt 2 / 16, 0, 3 * Real.sqrt 2 / 16 + 5 / 32,
            3 / 32, -Real.sqrt 2 / 16, 0, 3 * Real.sqrt 2 / 16 - 1 / 32],
          ![3 * Real.sqrt 2 / 16 - 1 / 32, 0, -Real.sqrt 2 / 16, 3 / 32,
            3 * Real.sqrt 2 / 16 + 5 / 32, 0, -Real.sqrt 2 / 16, -3 / 32],
          ![0, 1 / 16, -3 * Real.sqrt 2 / 16, -Real.sqrt 2 / 16,
            0, 3 * Real.sqrt 2 / 8 + 1 / 16, 3 * Real.sqrt 2 / 16, -Real.sqrt 2 / 16],
          ![-Real.sqrt 2 / 16, -3 * Real.sqrt 2 / 16, 1 / 16, 0,
            -Real.sqrt 2 / 16, 3 * Real.sqrt 2 / 16, 3 * Real.sqrt 2 / 8 + 1 / 16, 0],
          ![3 / 32, -Real.sqrt 2 / 16, 0, 3 * Real.sqrt 2 / 16 - 1 / 32,
            -3 / 32, -Real.sqrt 2 / 16, 0, 3 * Real.sqrt 2 / 16 + 5 / 32]] := by rfl

/-- The matrix `H1` is symmetric (`H1ᵀ = H1`). -/
theorem H1_isSymm : H1.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H1_def]

/-- The genuine Fréchet Hessian matrix `hessianMatrix (sqrtTwoInertiaPotentialVec4 squareMasses)` at
`squareVec` equals `H1`. -/
theorem hessianMatrix_sqrtTwoInertia_square :
    hessianMatrix (sqrtTwoInertiaPotentialVec4 squareMasses) squareVec = H1 := by
  have hcf : Dynamics.IsCollisionFree (vec8EquivConfig squareVec) := by
    rw [← squareConfig_def]; exact isCollisionFree_squareConfig
  ext i j
  rw [hessianMatrix_sqrtTwoInertiaPotentialVec4_of_gradVec_eq_zero squareMasses hcf
    massNormSq_square_pos gradVec_sqrtTwoInertiaPotentialVec4_square i j]
  dsimp only
  rw [sqrt_massNormSq_square, potentialVec4_square, explicitPotentialHessian4_apply]
  simp_rw [Fin.sum_univ_four, potentialHessianPairTerm4_def]
  fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv, H1_def, pairDist4_squareVec_10,
    pairDist4_squareVec_20, pairDist4_squareVec_30, pairDist4_squareVec_21,
    pairDist4_squareVec_31, pairDist4_squareVec_32] <;> ring

/-! ### $D_4$ symmetry representation $\mathscr{D}$ on $\mathbb{R}^8$ and character decomposition -/

/-- Counterclockwise rotation matrix $R(\pi/2) = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def rotPiHalf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional unfolding lemma for `rotPiHalf`. -/
theorem rotPiHalf_def : rotPiHalf = Matrix.of ![![0, -1], ![1, 0]] := by rfl

/-- Half-turn rotation matrix $R(\pi) = \begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def rotPi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, -1]]

/-- Definitional unfolding lemma for `rotPi`. -/
theorem rotPi_def : rotPi = Matrix.of ![![-1, 0], ![0, -1]] := by rfl

/-- Vertical-axis reflection matrix $F = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$. -/
def reflF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]

/-- Definitional unfolding lemma for `reflF`. -/
theorem reflF_def : reflF = Matrix.of ![![-1, 0], ![0, 1]] := by rfl

/-- Anti-diagonal reflection matrix
$G = R(\pi/2) F = \begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$. -/
def reflG : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![-1, 0]]

/-- Definitional unfolding lemma for `reflG`. -/
theorem reflG_def : reflG = Matrix.of ![![0, -1], ![-1, 0]] := by rfl

/-- Matrix factorization $G = R(\pi/2) F$. -/
theorem reflG_eq_rotPiHalf_mul_reflF : reflG = rotPiHalf * reflF := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [reflG_def, rotPiHalf_def, reflF_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Assemble a $4 \times 4$ matrix of $2 \times 2$ blocks into an $8 \times 8$ real matrix indexed
by particle blocks (`bodyOfIdx`) and planar coordinates (`coordOfIdx`). -/
def block4x4To8 (B : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℝ)) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ B (bodyOfIdx i) (bodyOfIdx j) (coordOfIdx i) (coordOfIdx j)

/-- Definitional unfolding lemma for `block4x4To8`. -/
theorem block4x4To8_def (B : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℝ)) :
    block4x4To8 B =
      Matrix.of fun i j ↦ B (bodyOfIdx i) (bodyOfIdx j) (coordOfIdx i) (coordOfIdx j) := by rfl

/-- Entrywise evaluation of `block4x4To8`. -/
@[simp, grind =]
theorem block4x4To8_apply (B : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℝ))
    (i j : Fin 8) :
    block4x4To8 B i j = B (bodyOfIdx i) (bodyOfIdx j) (coordOfIdx i) (coordOfIdx j) := by rfl

private def permRot : Equiv.Perm (Fin 4) :=
  { toFun := ![1, 2, 3, 0]
    invFun := ![3, 0, 1, 2]
    left_inv := by intro x; fin_cases x <;> rfl
    right_inv := by intro x; fin_cases x <;> rfl }

private def permRefl : Equiv.Perm (Fin 4) := Equiv.swap 0 2

private def squarePermFun : DihedralGroup 4 → Equiv.Perm (Fin 4)
  | DihedralGroup.r i => permRot ^ i.val
  | DihedralGroup.sr i => permRefl * permRot ^ i.val

/-- Action of $D_4$ permuting the four vertices of the square: $a$ cycles $0 \mapsto 1 \mapsto 2
\mapsto 3 \mapsto 0$ and $r$ swaps vertices $0$ and $2$. -/
def squareParticlePerm : DihedralGroup 4 →* Equiv.Perm (Fin 4) where
  toFun := squarePermFun
  map_one' := by decide
  map_mul' g h := by revert g h; decide

private def squareD4Mat (A : DihedralGroup 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if bodyOfIdx j = (squareParticlePerm A)⁻¹ (bodyOfIdx i) then
      (d4RealIrrep5 A).1 (coordOfIdx i) (coordOfIdx j)
    else 0

private lemma squareD4Mat_one : squareD4Mat 1 = 1 := by
  ext i j
  have h1 : (squareParticlePerm 1)⁻¹ = 1 := by rw [map_one, inv_one]
  have hd : (d4RealIrrep5 1).1 = 1 := by rw [map_one, Units.val_one]
  simp only [squareD4Mat, Matrix.of_apply, h1, hd, Equiv.Perm.coe_one, id_eq, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma squareD4Mat_mul (A B : DihedralGroup 4) :
    squareD4Mat (A * B) = squareD4Mat A * squareD4Mat B := by
  have hp : (squareParticlePerm (A * B))⁻¹ =
      (squareParticlePerm B)⁻¹ * (squareParticlePerm A)⁻¹ := by
    rw [map_mul, mul_inv_rev]
  have hd : (d4RealIrrep5 (A * B)).1 = (d4RealIrrep5 A).1 * (d4RealIrrep5 B).1 := by
    rw [map_mul, Units.val_mul]
  ext i j
  simp only [squareD4Mat, Matrix.of_apply, Matrix.mul_apply, hp, hd, Equiv.Perm.coe_mul,
    Function.comp_apply, Fin.sum_univ_eight]
  generalize (d4RealIrrep5 A).1 = MA
  generalize (d4RealIrrep5 B).1 = MB
  generalize (squareParticlePerm A)⁻¹ (bodyOfIdx i) = k₀
  generalize (squareParticlePerm B)⁻¹ = pB
  fin_cases k₀ <;> simp [Fin.sum_univ_two] <;> split_ifs <;> ring

/-- Degree-$8$ real matrix representation $\mathscr{D}$ of $D_4$ acting on flattened four-body
planar coordinates $\mathbb{R}^8$ by rotating/reflecting each particle via `d4RealIrrep5` and
permuting the four square vertices via `squareParticlePerm`. -/
def squareD4RealRep : RealMatRep (DihedralGroup 4) 8 where
  toFun A :=
    ⟨squareD4Mat A, squareD4Mat A⁻¹,
      by rw [← squareD4Mat_mul, mul_inv_cancel, squareD4Mat_one],
      by rw [← squareD4Mat_mul, inv_mul_cancel, squareD4Mat_one]⟩
  map_one' := Units.ext squareD4Mat_one
  map_mul' A B := Units.ext (squareD4Mat_mul A B)

/-- Entrywise formula for `(squareD4RealRep A).1`. -/
theorem squareD4RealRep_apply_entry (A : DihedralGroup 4) (i j : Fin 8) :
    (squareD4RealRep A).1 i j =
      if bodyOfIdx j = (squareParticlePerm A)⁻¹ (bodyOfIdx i) then
        (d4RealIrrep5 A).1 (coordOfIdx i) (coordOfIdx j)
      else 0 := by rfl

/-- Complexified degree-$8$ matrix representation $\mathscr{D}$ of $D_4$ on $\mathbb{C}^8$. -/
noncomputable def squareD4Rep : MatRep (DihedralGroup 4) 8 :=
  squareD4RealRep.toComplex

/-- Definitional unfolding lemma for `squareD4Rep`. -/
theorem squareD4Rep_def : squareD4Rep = squareD4RealRep.toComplex := by rfl

private lemma d4e_eq_one : d4e = 1 := rfl

private lemma d4_cases (A : DihedralGroup 4) :
    A = d4e ∨ A = d4a ∨ A = d4a ^ 2 ∨ A = d4a ^ 3 ∨
      A = d4r ∨ A = d4a * d4r ∨ A = d4a ^ 2 * d4r ∨ A = d4a ^ 3 * d4r := by
  have hmem : A ∈ (Finset.univ : Finset (DihedralGroup 4)) := Finset.mem_univ A
  rw [d4_univ_eq] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma d4_gen_ind {P : DihedralGroup 4 → Prop} (he : P d4e) (ha : P d4a) (hr : P d4r)
    (hmul : ∀ g h, P g → P h → P (g * h)) (A : DihedralGroup 4) : P A := by
  rcases d4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ha
  · rw [sq]; exact hmul _ _ ha ha
  · rw [pow_succ, sq]; exact hmul _ _ (hmul _ _ ha ha) ha
  · exact hr
  · exact hmul _ _ ha hr
  · rw [sq]; exact hmul _ _ (hmul _ _ ha ha) hr
  · rw [pow_succ, sq]; exact hmul _ _ (hmul _ _ (hmul _ _ ha ha) ha) hr

private lemma d4RealIrrep5_d4e : (d4RealIrrep5 d4e).1 = 1 := by
  rw [d4e_eq_one, map_one, Units.val_one]

private lemma d4RealIrrep5_d4a_eq_rotPiHalf : (d4RealIrrep5 d4a).1 = rotPiHalf := by
  rw [d4RealIrrep5_d4a, rotPiHalf_def]

private lemma d4RealIrrep5_d4r_eq_reflF : (d4RealIrrep5 d4r).1 = reflF := by
  rw [d4RealIrrep5_d4r, reflF_def]

private lemma d4RealIrrep5_d4a_sq_eq_rotPi : (d4RealIrrep5 (d4a ^ 2)).1 = rotPi := by
  rw [sq, map_mul, Units.val_mul, d4RealIrrep5_d4a_eq_rotPiHalf]
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [rotPiHalf_def, rotPi_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma d4RealIrrep5_d4a_mul_d4r_eq_reflG : (d4RealIrrep5 (d4a * d4r)).1 = reflG := by
  rw [map_mul, Units.val_mul, d4RealIrrep5_d4a_eq_rotPiHalf, d4RealIrrep5_d4r_eq_reflF,
    reflG_eq_rotPiHalf_mul_reflF]

/-- Explicit block-matrix form of $\mathscr{D}(a)$ for the $\pi/2$ rotation generator
$a \in D_4$. -/
theorem squareD4RealRep_d4a :
    (squareD4RealRep d4a).1 =
      block4x4To8 (Matrix.of ![![0, 0, 0, rotPiHalf], ![rotPiHalf, 0, 0, 0],
        ![0, rotPiHalf, 0, 0], ![0, 0, rotPiHalf, 0]]) := by
  have hp : ∀ k : Fin 4, (squareParticlePerm d4a)⁻¹ k = ![3, 0, 1, 2] k := by decide
  ext i j
  rw [squareD4RealRep_apply_entry, hp, d4RealIrrep5_d4a_eq_rotPiHalf, block4x4To8_apply]
  fin_cases i <;> fin_cases j <;> simp [rotPiHalf_def]

/-- Explicit block-matrix form of $\mathscr{D}(a^2)$ for the $\pi$ rotation $a^2 \in D_4$. -/
theorem squareD4RealRep_d4a_sq :
    (squareD4RealRep (d4a ^ 2)).1 =
      block4x4To8 (Matrix.of ![![0, 0, rotPi, 0], ![0, 0, 0, rotPi],
        ![rotPi, 0, 0, 0], ![0, rotPi, 0, 0]]) := by
  have hp : ∀ k : Fin 4, (squareParticlePerm (d4a ^ 2))⁻¹ k = ![2, 3, 0, 1] k := by decide
  ext i j
  rw [squareD4RealRep_apply_entry, hp, d4RealIrrep5_d4a_sq_eq_rotPi, block4x4To8_apply]
  fin_cases i <;> fin_cases j <;> simp [rotPi_def]

/-- Explicit block-matrix form of $\mathscr{D}(r)$ for the reflection generator $r \in D_4$. -/
theorem squareD4RealRep_d4r :
    (squareD4RealRep d4r).1 =
      block4x4To8 (Matrix.of ![![0, 0, reflF, 0], ![0, reflF, 0, 0],
        ![reflF, 0, 0, 0], ![0, 0, 0, reflF]]) := by
  have hp : ∀ k : Fin 4, (squareParticlePerm d4r)⁻¹ k = ![2, 1, 0, 3] k := by decide
  ext i j
  rw [squareD4RealRep_apply_entry, hp, d4RealIrrep5_d4r_eq_reflF, block4x4To8_apply]
  fin_cases i <;> fin_cases j <;> simp [reflF_def]

/-- Explicit block-matrix form of $\mathscr{D}(ar)$ for $ar \in D_4$. -/
theorem squareD4RealRep_d4a_mul_d4r :
    (squareD4RealRep (d4a * d4r)).1 =
      block4x4To8 (Matrix.of ![![0, 0, 0, reflG], ![0, 0, reflG, 0],
        ![0, reflG, 0, 0], ![reflG, 0, 0, 0]]) := by
  have hp : ∀ k : Fin 4, (squareParticlePerm (d4a * d4r))⁻¹ k = ![3, 2, 1, 0] k := by decide
  ext i j
  rw [squareD4RealRep_apply_entry, hp, d4RealIrrep5_d4a_mul_d4r_eq_reflG, block4x4To8_apply]
  fin_cases i <;> fin_cases j <;> simp [reflG_def]

/-- Every matrix `(squareD4RealRep A).1` is orthogonal:
$\mathscr{D}(A)^{\mathsf{T}} \mathscr{D}(A) = I_8$. -/
theorem squareD4RealRep_transpose_mul_self (A : DihedralGroup 4) :
    (squareD4RealRep A).1ᵀ * (squareD4RealRep A).1 = 1 := by
  refine d4_gen_ind (P := fun B ↦ (squareD4RealRep B).1ᵀ * (squareD4RealRep B).1 = 1)
    ?_ ?_ ?_ ?_ A
  · rw [d4e_eq_one, map_one, Units.val_one, Matrix.transpose_one, Matrix.mul_one]
  · rw [squareD4RealRep_d4a]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [block4x4To8_apply, rotPiHalf_def, Matrix.mul_apply, Fin.sum_univ_eight]
  · rw [squareD4RealRep_d4r]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [block4x4To8_apply, reflF_def, Matrix.mul_apply, Fin.sum_univ_eight]
  · intro g h hg hh
    rw [map_mul, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (squareD4RealRep g).1, hg, Matrix.one_mul, hh]

/-- Right orthogonality identity $\mathscr{D}(A) \mathscr{D}(A)^{\mathsf{T}} = I_8$. -/
theorem squareD4RealRep_mul_transpose_self (A : DihedralGroup 4) :
    (squareD4RealRep A).1 * (squareD4RealRep A).1ᵀ = 1 :=
  mul_eq_one_comm.mpr (squareD4RealRep_transpose_mul_self A)

/-- Defining generator relations $\mathscr{D}(a)^4 = I_8$, $\mathscr{D}(r)^2 = I_8$, and
$(\mathscr{D}(r) \mathscr{D}(a))^2 = I_8$ for `squareD4RealRep`. -/
theorem squareD4RealRep_generator_relations :
    (squareD4RealRep d4a).1 ^ 4 = 1 ∧
      (squareD4RealRep d4r).1 ^ 2 = 1 ∧
      ((squareD4RealRep d4r).1 * (squareD4RealRep d4a).1) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← map_pow, d4a_pow_four, d4e_eq_one, map_one, Units.val_one]
  · rw [← Units.val_pow_eq_pow_val, ← map_pow, d4r_sq, d4e_eq_one, map_one, Units.val_one]
  · rw [← Units.val_mul, ← map_mul, ← Units.val_pow_eq_pow_val, ← map_pow, d4r_mul_d4a_sq,
      d4e_eq_one, map_one, Units.val_one]

/-- Every symmetry matrix `(squareD4RealRep A).1` fixes the square configuration vector
`squareVec` (since the planar $D_4$ action permutes the four vertices according to
`squareParticlePerm A`). -/
theorem squareD4RealRep_fixes_squareVec (A : DihedralGroup 4) :
    (squareD4RealRep A).1 *ᵥ squareVec = squareVec := by
  refine d4_gen_ind (P := fun B ↦ (squareD4RealRep B).1 *ᵥ squareVec = squareVec)
    ?_ ?_ ?_ ?_ A
  · rw [d4e_eq_one, map_one, Units.val_one, Matrix.one_mulVec]
  · rw [squareD4RealRep_d4a]
    ext i; fin_cases i <;>
      simp [block4x4To8_apply, rotPiHalf_def, squareVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
  · rw [squareD4RealRep_d4r]
    ext i; fin_cases i <;>
      simp [block4x4To8_apply, reflF_def, squareVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
  · intro g h hg hh; rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hh, hg]

private lemma matCharacter_d4RealIrrep5_toComplex :
    matCharacter d4RealIrrep5.toComplex = matCharacter d4Irrep5 := by
  ext A
  obtain ⟨c51, c52, c53, c54, c55, c56, c57, c58⟩ := d4_charTable_irrep5
  rw [matCharacter_toComplex]
  have ha3 : (d4RealIrrep5 (d4a ^ 3)).1 = rotPi * rotPiHalf := by
    rw [pow_succ, d4RealIrrep5.map_mul, Units.val_mul, d4RealIrrep5_d4a_sq_eq_rotPi,
      d4RealIrrep5_d4a_eq_rotPiHalf]
  have ha2r : (d4RealIrrep5 (d4a ^ 2 * d4r)).1 = rotPi * reflF := by
    rw [d4RealIrrep5.map_mul, Units.val_mul, d4RealIrrep5_d4a_sq_eq_rotPi,
      d4RealIrrep5_d4r_eq_reflF]
  have ha3r : (d4RealIrrep5 (d4a ^ 3 * d4r)).1 = rotPi * rotPiHalf * reflF := by
    rw [d4RealIrrep5.map_mul, Units.val_mul, ha3, d4RealIrrep5_d4r_eq_reflF]
  rcases d4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [c51, d4RealIrrep5_d4e]; simp
  · rw [c52, d4RealIrrep5_d4a_eq_rotPiHalf]; simp [rotPiHalf_def]
  · rw [c54, d4RealIrrep5_d4a_sq_eq_rotPi]; simp [rotPi_def]; norm_num
  · rw [c53, ha3]; simp [rotPi_def, rotPiHalf_def]
  · rw [c55, d4RealIrrep5_d4r_eq_reflF]; simp [reflF_def]
  · rw [c57, d4RealIrrep5_d4a_mul_d4r_eq_reflG]; simp [reflG_def]
  · rw [c56, ha2r]; simp [rotPi_def, reflF_def]
  · rw [c58, ha3r]; simp [rotPi_def, rotPiHalf_def, reflF_def]

private lemma trace_squareD4RealRep_eq_fixed_mul (A : DihedralGroup 4) :
    Matrix.trace (squareD4RealRep A).1 =
      (∑ k : Fin 4, if k = (squareParticlePerm A)⁻¹ k then (1 : ℝ) else 0) *
        Matrix.trace (d4RealIrrep5 A).1 := by
  set M := (d4RealIrrep5 A).1
  rw [Matrix.trace, Fin.sum_univ_eight, Fin.sum_univ_four, Matrix.trace_fin_two]
  simp only [Matrix.diag_apply, squareD4RealRep_apply_entry,
    bodyOfIdx_zero, bodyOfIdx_one, bodyOfIdx_two, bodyOfIdx_three, bodyOfIdx_four,
    bodyOfIdx_five, bodyOfIdx_six, bodyOfIdx_seven,
    coordOfIdx_zero, coordOfIdx_one, coordOfIdx_two, coordOfIdx_three, coordOfIdx_four,
    coordOfIdx_five, coordOfIdx_six, coordOfIdx_seven]
  ring_nf
  split_ifs <;> ring

private lemma matCharacter_squareD4Rep_eq_zero_of_no_fixed {A : DihedralGroup 4}
    (hfix : ∀ k : Fin 4, k ≠ (squareParticlePerm A)⁻¹ k) :
    matCharacter squareD4Rep A = 0 := by
  rw [squareD4Rep_def, matCharacter_toComplex, trace_squareD4RealRep_eq_fixed_mul]
  have hsum : (∑ k : Fin 4, if k = (squareParticlePerm A)⁻¹ k then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hfix k)
  rw [hsum, zero_mul, Complex.ofReal_zero]

/-- Character value $\chi(e) = 8$ of `squareD4Rep` at the identity $e \in D_4$. -/
theorem matCharacter_squareD4Rep_d4e : matCharacter squareD4Rep d4e = 8 := by
  rw [d4e_eq_one, matCharacter_one]; norm_num

/-- Character value $\chi(a) = 0$ of `squareD4Rep` at $a \in D_4$. -/
theorem matCharacter_squareD4Rep_d4a : matCharacter squareD4Rep d4a = 0 :=
  matCharacter_squareD4Rep_eq_zero_of_no_fixed (by decide)

/-- Character value $\chi(a^3) = 0$ of `squareD4Rep` at $a^3 \in D_4$. -/
theorem matCharacter_squareD4Rep_d4a_cube : matCharacter squareD4Rep (d4a ^ 3) = 0 :=
  matCharacter_squareD4Rep_eq_zero_of_no_fixed (by decide)

/-- Character value $\chi(a^2) = 0$ of `squareD4Rep` at $a^2 \in D_4$. -/
theorem matCharacter_squareD4Rep_d4a_sq : matCharacter squareD4Rep (d4a ^ 2) = 0 :=
  matCharacter_squareD4Rep_eq_zero_of_no_fixed (by decide)

/-- Character value $\chi(r) = 0$ of `squareD4Rep` at $r \in D_4$. -/
theorem matCharacter_squareD4Rep_d4r : matCharacter squareD4Rep d4r = 0 := by
  rw [squareD4Rep_def, matCharacter_toComplex, trace_squareD4RealRep_eq_fixed_mul,
    Complex.ofReal_mul, ← matCharacter_toComplex, matCharacter_d4RealIrrep5_toComplex,
    d4_charTable_irrep5.2.2.2.2.1, mul_zero]

/-- Character value $\chi(a^2 r) = 0$ of `squareD4Rep` at $a^2 r \in D_4$. -/
theorem matCharacter_squareD4Rep_d4a_sq_mul_d4r :
    matCharacter squareD4Rep (d4a ^ 2 * d4r) = 0 := by
  rw [squareD4Rep_def, matCharacter_toComplex, trace_squareD4RealRep_eq_fixed_mul,
    Complex.ofReal_mul, ← matCharacter_toComplex, matCharacter_d4RealIrrep5_toComplex,
    d4_charTable_irrep5.2.2.2.2.2.1, mul_zero]

/-- Character value $\chi(ar) = 0$ of `squareD4Rep` at $ar \in D_4$. -/
theorem matCharacter_squareD4Rep_d4a_mul_d4r :
    matCharacter squareD4Rep (d4a * d4r) = 0 :=
  matCharacter_squareD4Rep_eq_zero_of_no_fixed (by decide)

/-- Character value $\chi(a^3 r) = 0$ of `squareD4Rep` at $a^3 r \in D_4$. -/
theorem matCharacter_squareD4Rep_d4a_cube_mul_d4r :
    matCharacter squareD4Rep (d4a ^ 3 * d4r) = 0 :=
  matCharacter_squareD4Rep_eq_zero_of_no_fixed (by decide)

/-- Complete evaluation of the character $\chi$ of `squareD4Rep` across all eight elements of
$D_4$: $\chi(e) = 8$ and $\chi(A) = 0$ for $A \ne e$. -/
theorem squareD4Rep_charTable :
    matCharacter squareD4Rep d4e = 8 ∧
      matCharacter squareD4Rep d4a = 0 ∧
      matCharacter squareD4Rep (d4a ^ 3) = 0 ∧
      matCharacter squareD4Rep (d4a ^ 2) = 0 ∧
      matCharacter squareD4Rep d4r = 0 ∧
      matCharacter squareD4Rep (d4a ^ 2 * d4r) = 0 ∧
      matCharacter squareD4Rep (d4a * d4r) = 0 ∧
      matCharacter squareD4Rep (d4a ^ 3 * d4r) = 0 :=
  ⟨matCharacter_squareD4Rep_d4e, matCharacter_squareD4Rep_d4a, matCharacter_squareD4Rep_d4a_cube,
    matCharacter_squareD4Rep_d4a_sq, matCharacter_squareD4Rep_d4r,
    matCharacter_squareD4Rep_d4a_sq_mul_d4r, matCharacter_squareD4Rep_d4a_mul_d4r,
    matCharacter_squareD4Rep_d4a_cube_mul_d4r⟩

/-- Character inner-product multiplicities $(\chi, \chi_i) = (1, 1, 1, 1, 2)_i$ of `squareD4Rep`
against the five irreducible characters of $D_4$. -/
theorem charInner_squareD4Rep_d4IrrepFamily (i : Fin 5) :
    charInner (matCharacter squareD4Rep) (matCharacter (d4IrrepFamily i)) =
      ![1, 1, 1, 1, 2] i := by
  rw [charInner_apply, card_d4]
  have hnodup :
      ([d4e, d4a, d4a ^ 2, d4a ^ 3, d4r, d4a * d4r, d4a ^ 2 * d4r, d4a ^ 3 * d4r] :
        List (DihedralGroup 4)).Nodup := by decide
  have hfinset :
      (Finset.univ : Finset (DihedralGroup 4)) =
        ([d4e, d4a, d4a ^ 2, d4a ^ 3, d4r, d4a * d4r, d4a ^ 2 * d4r, d4a ^ 3 * d4r] :
          List (DihedralGroup 4)).toFinset := by
    ext x; simp [d4_univ_eq]
  rw [hfinset, List.sum_toFinset _ hnodup]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := squareD4Rep_charTable
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    s1, s2, s3, s4, s5, s6, s7, s8, star_zero, zero_mul, Nat.cast_ofNat]
  fin_cases i
  · change (8 : ℂ)⁻¹ * (star (8 : ℂ) * matCharacter d4Irrep1 d4e) = 1
    rw [d4_charTable_irrep1.1]; norm_num
  · change (8 : ℂ)⁻¹ * (star (8 : ℂ) * matCharacter d4Irrep2 d4e) = 1
    rw [d4_charTable_irrep2.1]; norm_num
  · change (8 : ℂ)⁻¹ * (star (8 : ℂ) * matCharacter d4Irrep3 d4e) = 1
    rw [d4_charTable_irrep3.1]; norm_num
  · change (8 : ℂ)⁻¹ * (star (8 : ℂ) * matCharacter d4Irrep4 d4e) = 1
    rw [d4_charTable_irrep4.1]; norm_num
  · change (8 : ℂ)⁻¹ * (star (8 : ℂ) * matCharacter d4Irrep5 d4e) = 2
    rw [d4_charTable_irrep5.1]; norm_num

/-- Character decomposition $\chi = \chi_1 + \chi_2 + \chi_3 + \chi_4 + 2 \chi_5$ for the $D_4$
action `squareD4Rep` on $\mathbb{C}^8$. -/
theorem matCharacter_squareD4Rep_decomp :
    matCharacter squareD4Rep =
      matCharacter d4Irrep1 + matCharacter d4Irrep2 + matCharacter d4Irrep3 +
        matCharacter d4Irrep4 + 2 • matCharacter d4Irrep5 := by
  ext A
  simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := squareD4Rep_charTable
  obtain ⟨c11, c12, c13, c14, c15, c16, c17, c18⟩ := d4_charTable_irrep1
  obtain ⟨c21, c22, c23, c24, c25, c26, c27, c28⟩ := d4_charTable_irrep2
  obtain ⟨c31, c32, c33, c34, c35, c36, c37, c38⟩ := d4_charTable_irrep3
  obtain ⟨c41, c42, c43, c44, c45, c46, c47, c48⟩ := d4_charTable_irrep4
  obtain ⟨c51, c52, c53, c54, c55, c56, c57, c58⟩ := d4_charTable_irrep5
  rcases d4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [s1, c11, c21, c31, c41, c51]; norm_num
  · rw [s2, c12, c22, c32, c42, c52]; norm_num
  · rw [s4, c14, c24, c34, c44, c54]; norm_num
  · rw [s3, c13, c23, c33, c43, c53]; norm_num
  · rw [s5, c15, c25, c35, c45, c55]; norm_num
  · rw [s7, c17, c27, c37, c47, c57]; norm_num
  · rw [s6, c16, c26, c36, c46, c56]; norm_num
  · rw [s8, c18, c28, c38, c48, c58]; norm_num

/-- Irreducible representation decomposition
$\mathscr{D} \sim \mathscr{D}_1 \oplus \mathscr{D}_2 \oplus \mathscr{D}_3 \oplus \mathscr{D}_4
\oplus 2 \mathscr{D}_5$ of `squareD4Rep`. -/
theorem squareD4Rep_equiv_multiSum :
    MatRepEquivHet squareD4Rep (matRepMultiSum ![1, 1, 1, 1, 2] d4IrrepFamily) := by
  apply matRepEquivHet_of_matCharacter_eq
  rw [matCharacter_squareD4Rep_decomp]
  ext A
  rw [matCharacter_multiSum, Fin.sum_univ_five]
  simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  change matCharacter d4Irrep1 A + matCharacter d4Irrep2 A + matCharacter d4Irrep3 A +
      matCharacter d4Irrep4 A + 2 * matCharacter d4Irrep5 A =
    1 * matCharacter d4Irrep1 A + 1 * matCharacter d4Irrep2 A +
      1 * matCharacter d4Irrep3 A + 1 * matCharacter d4Irrep4 A +
      2 * matCharacter d4Irrep5 A
  ring

/-! ### Symmetry-adapted orthogonal eigenbasis, $D_4$-invariance of $H_1$, and spectrum -/

/-- Explicit $8 \times 8$ orthogonal symmetry-adapted eigenbasis matrix `squareSymBasis` whose
columns (scaled by $1/2$) span the irreducible $D_4$-subspaces $\mathscr{D}_1$, $\mathscr{D}_2$,
$\mathscr{D}_3$, $\mathscr{D}_4$, and two copies of $\mathscr{D}_5$, simultaneously diagonalizing
`H1`. -/
noncomputable def squareSymBasis : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 2 : ℝ) •
    (Matrix.of
      ![![1, 0, 0, 1, -1, 0, 0, -1], ![0, 1, -1, 0, 0, -1, 1, 0],
        ![1, 0, 0, -1, -1, 0, 0, 1], ![0, 1, 1, 0, 0, -1, -1, 0],
        ![1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1],
        ![1, 0, -1, 0, 1, 0, -1, 0], ![0, -1, 0, 1, 0, -1, 0, 1]])ᵀ

/-- Definitional unfolding lemma for `squareSymBasis`. -/
theorem squareSymBasis_def :
    squareSymBasis =
      (1 / 2 : ℝ) •
        (Matrix.of
          ![![1, 0, 0, 1, -1, 0, 0, -1], ![0, 1, -1, 0, 0, -1, 1, 0],
            ![1, 0, 0, -1, -1, 0, 0, 1], ![0, 1, 1, 0, 0, -1, -1, 0],
            ![1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1],
            ![1, 0, -1, 0, 1, 0, -1, 0], ![0, -1, 0, 1, 0, -1, 0, 1]])ᵀ := by rfl

/-- Left orthogonality identity `squareSymBasisᵀ * squareSymBasis = 1`. -/
theorem squareSymBasis_transpose_mul_self : squareSymBasisᵀ * squareSymBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [squareSymBasis_def, Matrix.mul_apply, Fin.sum_univ_eight, Function.swap] <;> norm_num

/-- Right orthogonality identity `squareSymBasis * squareSymBasisᵀ = 1`. -/
theorem squareSymBasis_mul_transpose_self : squareSymBasis * squareSymBasisᵀ = 1 :=
  mul_eq_one_comm.mpr squareSymBasis_transpose_mul_self

private noncomputable def squareSymBasisGL : Matrix.GeneralLinearGroup (Fin 8) ℝ :=
  ⟨squareSymBasisᵀ, squareSymBasis, squareSymBasis_transpose_mul_self,
    squareSymBasis_mul_transpose_self⟩

/-- Ordered eight-tuple of diagonalized eigenvalues
$(0, 0, \frac{3}{8}, \frac{3\sqrt{2}}{4}, \frac{\sqrt{2}}{4} + \frac{1}{8},
\frac{\sqrt{2}}{4} + \frac{1}{8}, \frac{\sqrt{2}}{2} + \frac{1}{8},
\frac{\sqrt{2}}{2} + \frac{1}{8})$ of `H1` in the basis `squareSymBasis`. -/
noncomputable def squareH1DiagVec : Fin 8 → ℝ :=
  ![0, 0, 3 / 8, 3 * Real.sqrt 2 / 4,
    Real.sqrt 2 / 4 + 1 / 8, Real.sqrt 2 / 4 + 1 / 8,
    Real.sqrt 2 / 2 + 1 / 8, Real.sqrt 2 / 2 + 1 / 8]

/-- Definitional unfolding lemma for `squareH1DiagVec`. -/
theorem squareH1DiagVec_def :
    squareH1DiagVec =
      ![0, 0, 3 / 8, 3 * Real.sqrt 2 / 4,
        Real.sqrt 2 / 4 + 1 / 8, Real.sqrt 2 / 4 + 1 / 8,
        Real.sqrt 2 / 2 + 1 / 8, Real.sqrt 2 / 2 + 1 / 8] := by rfl

private lemma H1_mul_squareSymBasis :
    H1 * squareSymBasis = squareSymBasis * Matrix.diagonal squareH1DiagVec := by
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [H1_def, squareSymBasis_def, squareH1DiagVec_def, Matrix.mul_apply, Fin.sum_univ_eight,
      Function.swap] <;>
    ring

/-- Conjugation by `squareSymBasis` diagonalizes `H1` into
`Matrix.diagonal ![0, 0, 3/8, 3 * √2 / 4, √2 / 4 + 1/8, √2 / 4 + 1/8, √2 / 2 + 1/8, √2 / 2 + 1/8]`.
-/
theorem squareSymBasis_conj_H1 :
    squareSymBasisᵀ * H1 * squareSymBasis =
      Matrix.diagonal
        ![0, 0, 3 / 8, 3 * Real.sqrt 2 / 4,
          Real.sqrt 2 / 4 + 1 / 8, Real.sqrt 2 / 4 + 1 / 8,
          Real.sqrt 2 / 2 + 1 / 8, Real.sqrt 2 / 2 + 1 / 8] := by
  rw [Matrix.mul_assoc, H1_mul_squareSymBasis, ← Matrix.mul_assoc,
    squareSymBasis_transpose_mul_self, Matrix.one_mul, squareH1DiagVec_def]

/-- Block-degree vector `![1, 1, 1, 1, 2, 2]` of the six irreducible blocks in $\mathscr{D}'(A)$. -/
@[expose] def squareBlockDeg : Fin 6 → ℕ := ![1, 1, 1, 1, 2, 2]

/-- The block degrees `![1, 1, 1, 1, 2, 2]` sum to $8$. -/
theorem sum_squareBlockDeg : ∑ i : Fin 6, squareBlockDeg i = 8 := by decide

/-- Indexed family $(\mathscr{D}_1, \mathscr{D}_2, \mathscr{D}_3, \mathscr{D}_4, \mathscr{D}_5,
\mathscr{D}_5)$ of complex irreducible blocks appearing in $\mathscr{D}'(A)$. -/
noncomputable def squareBlockComplexFamily :
    ∀ i : Fin 6, MatRep (DihedralGroup 4) (squareBlockDeg i)
  | 0 => d4Irrep1
  | 1 => d4Irrep2
  | 2 => d4Irrep3
  | 3 => d4Irrep4
  | 4 => d4RealIrrep5.toComplex
  | 5 => d4RealIrrep5.toComplex

/-- Real $8 \times 8$ block-diagonal matrix
$\mathrm{diag}(\mathscr{D}_1(A), \mathscr{D}_2(A), \mathscr{D}_3(A), \mathscr{D}_4(A),
\mathscr{D}_5(A), \mathscr{D}_5(A))$ obtained by conjugating `(squareD4RealRep A).1` by
`squareSymBasis`. -/
noncomputable def squareD4BlockDiagReal (A : DihedralGroup 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (matCharacter d4Irrep1 A).re
    else if i = 1 ∧ j = 1 then (matCharacter d4Irrep2 A).re
    else if i = 2 ∧ j = 2 then (matCharacter d4Irrep3 A).re
    else if i = 3 ∧ j = 3 then (matCharacter d4Irrep4 A).re
    else if bodyOfIdx i = 2 ∧ bodyOfIdx j = 2 then
      (d4RealIrrep5 A).1 (coordOfIdx i) (coordOfIdx j)
    else if bodyOfIdx i = 3 ∧ bodyOfIdx j = 3 then
      (d4RealIrrep5 A).1 (coordOfIdx i) (coordOfIdx j)
    else 0

/-- Definitional unfolding lemma for `squareD4BlockDiagReal`. -/
theorem squareD4BlockDiagReal_def (A : DihedralGroup 4) :
    squareD4BlockDiagReal A =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (matCharacter d4Irrep1 A).re
        else if i = 1 ∧ j = 1 then (matCharacter d4Irrep2 A).re
        else if i = 2 ∧ j = 2 then (matCharacter d4Irrep3 A).re
        else if i = 3 ∧ j = 3 then (matCharacter d4Irrep4 A).re
        else if bodyOfIdx i = 2 ∧ bodyOfIdx j = 2 then
          (d4RealIrrep5 A).1 (coordOfIdx i) (coordOfIdx j)
        else if bodyOfIdx i = 3 ∧ bodyOfIdx j = 3 then
          (d4RealIrrep5 A).1 (coordOfIdx i) (coordOfIdx j)
        else 0 := by rfl

private lemma ofReal_re_eq_self {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext
  · simp
  · simpa using hz.symm

private lemma matCharacter_d4Irrep_im_zero (A : DihedralGroup 4) :
    (matCharacter d4Irrep1 A).im = 0 ∧
      (matCharacter d4Irrep2 A).im = 0 ∧
      (matCharacter d4Irrep3 A).im = 0 ∧
      (matCharacter d4Irrep4 A).im = 0 := by
  obtain ⟨c11, c12, c13, c14, c15, c16, c17, c18⟩ := d4_charTable_irrep1
  obtain ⟨c21, c22, c23, c24, c25, c26, c27, c28⟩ := d4_charTable_irrep2
  obtain ⟨c31, c32, c33, c34, c35, c36, c37, c38⟩ := d4_charTable_irrep3
  obtain ⟨c41, c42, c43, c44, c45, c46, c47, c48⟩ := d4_charTable_irrep4
  rcases d4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [c11, c21, c31, c41]; simp
  · rw [c12, c22, c32, c42]; simp
  · rw [c14, c24, c34, c44]; simp
  · rw [c13, c23, c33, c43]; simp
  · rw [c15, c25, c35, c45]; simp
  · rw [c17, c27, c37, c47]; simp
  · rw [c16, c26, c36, c46]; simp
  · rw [c18, c28, c38, c48]; simp

/-- Scalar extension of `squareD4BlockDiagReal A` to $\mathbb{C}$ coincides with the reindexed
`Matrix.blockDiagonal'` of $(\mathscr{D}_1(A), \mathscr{D}_2(A), \mathscr{D}_3(A),
\mathscr{D}_4(A), \mathscr{D}_5(A), \mathscr{D}_5(A))$. -/
theorem squareD4BlockDiagReal_map_complex (A : DihedralGroup 4) :
    (squareD4BlockDiagReal A).map Complex.ofRealHom =
      Matrix.reindex
        (sigmaFinEquiv squareBlockDeg |>.trans (finCongr sum_squareBlockDeg))
        (sigmaFinEquiv squareBlockDeg |>.trans (finCongr sum_squareBlockDeg))
        (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k A).1) := by
  obtain ⟨him1, him2, him3, him4⟩ := matCharacter_d4Irrep_im_zero A
  have hre1 : ((matCharacter d4Irrep1 A).re : ℂ) = (d4Irrep1 A).1 0 0 := by
    rw [ofReal_re_eq_self him1, matCharacter_apply, Matrix.trace_fin_one]
  have hre2 : ((matCharacter d4Irrep2 A).re : ℂ) = (d4Irrep2 A).1 0 0 := by
    rw [ofReal_re_eq_self him2, matCharacter_apply, Matrix.trace_fin_one]
  have hre3 : ((matCharacter d4Irrep3 A).re : ℂ) = (d4Irrep3 A).1 0 0 := by
    rw [ofReal_re_eq_self him3, matCharacter_apply, Matrix.trace_fin_one]
  have hre4 : ((matCharacter d4Irrep4 A).re : ℂ) = (d4Irrep4 A).1 0 0 := by
    rw [ofReal_re_eq_self him4, matCharacter_apply, Matrix.trace_fin_one]
  let e := (sigmaFinEquiv squareBlockDeg).trans (finCongr sum_squareBlockDeg)
  have he : ∀ k : Fin 8, e.symm k =
      match k with
      | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨1, ⟨0, by decide⟩⟩
      | 2 => ⟨2, ⟨0, by decide⟩⟩ | 3 => ⟨3, ⟨0, by decide⟩⟩
      | 4 => ⟨4, ⟨0, by decide⟩⟩ | 5 => ⟨4, ⟨1, by decide⟩⟩
      | 6 => ⟨5, ⟨0, by decide⟩⟩ | 7 => ⟨5, ⟨1, by decide⟩⟩ := by decide
  ext i j
  change ((squareD4BlockDiagReal A i j : ℝ) : ℂ) =
    Matrix.blockDiagonal' (fun k ↦ (squareBlockComplexFamily k A).1) (e.symm i) (e.symm j)
  rw [squareD4BlockDiagReal_def, Matrix.of_apply, he i, he j]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      bodyOfIdx_zero, bodyOfIdx_one, bodyOfIdx_two, bodyOfIdx_three, bodyOfIdx_four,
      bodyOfIdx_five, bodyOfIdx_six, bodyOfIdx_seven,
      coordOfIdx_four, coordOfIdx_five, coordOfIdx_six, coordOfIdx_seven,
      and_self, and_false, false_and, ↓reduceIte, Complex.ofReal_zero,
      hre1, hre2, hre3, hre4] <;>
    simp [Matrix.blockDiagonal'_apply, squareBlockComplexFamily, squareBlockDeg]
  all_goals rfl

private lemma squareD4BlockDiagReal_mul (A B : DihedralGroup 4) :
    squareD4BlockDiagReal (A * B) = squareD4BlockDiagReal A * squareD4BlockDiagReal B := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (squareD4BlockDiagReal (A * B)).map Complex.ofRealHom =
    (squareD4BlockDiagReal A * squareD4BlockDiagReal B).map Complex.ofRealHom
  have hmap_mul :
      (squareD4BlockDiagReal A * squareD4BlockDiagReal B).map Complex.ofRealHom =
        (squareD4BlockDiagReal A).map Complex.ofRealHom *
          (squareD4BlockDiagReal B).map Complex.ofRealHom := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmap_mul, squareD4BlockDiagReal_map_complex, squareD4BlockDiagReal_map_complex,
    squareD4BlockDiagReal_map_complex]
  let e := (sigmaFinEquiv squareBlockDeg).trans (finCongr sum_squareBlockDeg)
  have hmul :
      (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k (A * B)).1) =
        (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k A).1) *
          (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k B).1) := by
    rw [← Matrix.blockDiagonal'_mul]; congr 1; ext k r c; rw [map_mul, Units.val_mul]
  change Matrix.reindex e e (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k (A * B)).1) =
    Matrix.reindex e e (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k A).1) *
      Matrix.reindex e e (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k B).1)
  rw [hmul]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  exact e.symm.sum_comp fun x ↦
    (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k A).1) (e.symm i) x *
      (Matrix.blockDiagonal' fun k ↦ (squareBlockComplexFamily k B).1) x (e.symm j)

private lemma squareD4BlockDiagReal_eq_of (A : DihedralGroup 4) (x1 x2 x3 x4 : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : (matCharacter d4Irrep1 A).re = x1) (h2 : (matCharacter d4Irrep2 A).re = x2)
    (h3 : (matCharacter d4Irrep3 A).re = x3) (h4 : (matCharacter d4Irrep4 A).re = x4)
    (h5 : (d4RealIrrep5 A).1 = M) :
    squareD4BlockDiagReal A =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then x1 else if i = 1 ∧ j = 1 then x2
        else if i = 2 ∧ j = 2 then x3 else if i = 3 ∧ j = 3 then x4
        else if bodyOfIdx i = 2 ∧ bodyOfIdx j = 2 then M (coordOfIdx i) (coordOfIdx j)
        else if bodyOfIdx i = 3 ∧ bodyOfIdx j = 3 then M (coordOfIdx i) (coordOfIdx j)
        else 0 := by
  ext i j; rw [squareD4BlockDiagReal_def, Matrix.of_apply, Matrix.of_apply, h1, h2, h3, h4, h5]

private lemma conj_squareSymBasis_mul (M N : Matrix (Fin 8) (Fin 8) ℝ) :
    squareSymBasisᵀ * (M * N) * squareSymBasis =
      (squareSymBasisᵀ * M * squareSymBasis) * (squareSymBasisᵀ * N * squareSymBasis) := by
  calc
    squareSymBasisᵀ * (M * N) * squareSymBasis
        = squareSymBasisᵀ * M * (squareSymBasis * squareSymBasisᵀ) * N * squareSymBasis := by
          rw [squareSymBasis_mul_transpose_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (squareSymBasisᵀ * M * squareSymBasis) * (squareSymBasisᵀ * N * squareSymBasis) := by
          simp only [Matrix.mul_assoc]

/-- Conjugation by `squareSymBasis` transforms `(squareD4RealRep A).1` into the block-diagonal
matrix `squareD4BlockDiagReal A = diag(D₁(A), D₂(A), D₃(A), D₄(A), D₅(A), D₅(A))` for every
$A \in D_4$. -/
theorem squareSymBasis_conj_squareD4RealRep (A : DihedralGroup 4) :
    squareSymBasisᵀ * (squareD4RealRep A).1 * squareSymBasis = squareD4BlockDiagReal A := by
  refine d4_gen_ind
    (P := fun B ↦ squareSymBasisᵀ * (squareD4RealRep B).1 * squareSymBasis =
      squareD4BlockDiagReal B) ?_ ?_ ?_ ?_ A
  · have he1 : (squareD4RealRep d4e).1 = 1 := by rw [d4e_eq_one, map_one, Units.val_one]
    rw [he1, Matrix.mul_one, squareSymBasis_transpose_mul_self,
      squareD4BlockDiagReal_eq_of d4e 1 1 1 1 1
        (by rw [d4_charTable_irrep1.1]; simp) (by rw [d4_charTable_irrep2.1]; simp)
        (by rw [d4_charTable_irrep3.1]; simp) (by rw [d4_charTable_irrep4.1]; simp)
        d4RealIrrep5_d4e]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hmul : (squareD4RealRep d4a).1 * squareSymBasis =
        squareSymBasis * squareD4BlockDiagReal d4a := by
      rw [squareD4RealRep_d4a,
        squareD4BlockDiagReal_eq_of d4a 1 1 (-1) (-1) rotPiHalf
          (by rw [d4_charTable_irrep1.2.1]; simp) (by rw [d4_charTable_irrep2.2.1]; simp)
          (by rw [d4_charTable_irrep3.2.1]; simp) (by rw [d4_charTable_irrep4.2.1]; simp)
          d4RealIrrep5_d4a_eq_rotPiHalf]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [squareSymBasis_def, block4x4To8_apply, rotPiHalf_def, Matrix.mul_apply,
          Fin.sum_univ_eight, Function.swap]
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, squareSymBasis_transpose_mul_self,
      Matrix.one_mul]
  · have hmul : (squareD4RealRep d4r).1 * squareSymBasis =
        squareSymBasis * squareD4BlockDiagReal d4r := by
      rw [squareD4RealRep_d4r,
        squareD4BlockDiagReal_eq_of d4r 1 (-1) 1 (-1) reflF
          (by rw [d4_charTable_irrep1.2.2.2.2.1]; simp)
          (by rw [d4_charTable_irrep2.2.2.2.2.1]; simp)
          (by rw [d4_charTable_irrep3.2.2.2.2.1]; simp)
          (by rw [d4_charTable_irrep4.2.2.2.2.1]; simp) d4RealIrrep5_d4r_eq_reflF]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [squareSymBasis_def, block4x4To8_apply, reflF_def, Matrix.mul_apply,
          Fin.sum_univ_eight, Function.swap]
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, squareSymBasis_transpose_mul_self,
      Matrix.one_mul]
  · intro g h hg hh
    rw [squareD4BlockDiagReal_mul, ← hg, ← hh, map_mul, Units.val_mul, conj_squareSymBasis_mul]

private lemma diag_comm_squareD4BlockDiagReal (lam1 lam2 lam3 lam4 lam5 lam6 : ℝ)
    (A : DihedralGroup 4) :
    squareD4BlockDiagReal A * Matrix.diagonal ![lam1, lam2, lam3, lam4, lam5, lam5, lam6, lam6] =
      Matrix.diagonal ![lam1, lam2, lam3, lam4, lam5, lam5, lam6, lam6] *
        squareD4BlockDiagReal A := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [squareD4BlockDiagReal_def, mul_comm]

private lemma conj_squareSymBasis_injective {M N : Matrix (Fin 8) (Fin 8) ℝ}
    (h : squareSymBasisᵀ * M * squareSymBasis = squareSymBasisᵀ * N * squareSymBasis) : M = N := by
  calc
    M = squareSymBasis * (squareSymBasisᵀ * M * squareSymBasis) * squareSymBasisᵀ := by
      simp only [← Matrix.mul_assoc, squareSymBasis_mul_transpose_self, Matrix.one_mul]
      rw [Matrix.mul_assoc, squareSymBasis_mul_transpose_self, Matrix.mul_one]
    _ = squareSymBasis * (squareSymBasisᵀ * N * squareSymBasis) * squareSymBasisᵀ := by rw [h]
    _ = N := by
      simp only [← Matrix.mul_assoc, squareSymBasis_mul_transpose_self, Matrix.one_mul]
      rw [Matrix.mul_assoc, squareSymBasis_mul_transpose_self, Matrix.mul_one]

/-- $D_4$-invariance of the Hessian matrix $H_1$: $\mathscr{D}(A) H_1 = H_1 \mathscr{D}(A)$ for
every $A \in D_4$. -/
theorem H1_comm_squareD4RealRep (A : DihedralGroup 4) :
    (squareD4RealRep A).1 * H1 = H1 * (squareD4RealRep A).1 := by
  apply conj_squareSymBasis_injective
  rw [conj_squareSymBasis_mul, conj_squareSymBasis_mul, squareSymBasis_conj_squareD4RealRep,
    squareSymBasis_conj_H1]
  exact diag_comm_squareD4BlockDiagReal
    0 0 (3 / 8) (3 * Real.sqrt 2 / 4) (Real.sqrt 2 / 4 + 1 / 8) (Real.sqrt 2 / 2 + 1 / 8) A

/-! ### Equivariant trace equations, linear system, determinant, and complete spectrum -/

/-- General equivariant trace identity on the square's $D_4$-adapted basis: if an $8 \times 8$ real
matrix $H$ is diagonalized by `squareSymBasis` to
$\mathrm{diag}(\lambda_1, \lambda_2, \lambda_3, \lambda_4, \lambda_5, \lambda_5, \lambda_6,
\lambda_6)$, then
$\mathrm{Tr}(H \mathscr{D}(A)) = \lambda_1 \chi_1(A) + \lambda_2 \chi_2(A) + \lambda_3 \chi_3(A) +
\lambda_4 \chi_4(A) + \lambda_5 \chi_5(A) + \lambda_6 \chi_5(A)$ for every $A \in D_4$. -/
theorem trace_mul_squareD4RealRep_of_conj_diagonal
    (H : Matrix (Fin 8) (Fin 8) ℝ) (lam1 lam2 lam3 lam4 lam5 lam6 : ℝ)
    (hH : squareSymBasisᵀ * H * squareSymBasis =
      Matrix.diagonal ![lam1, lam2, lam3, lam4, lam5, lam5, lam6, lam6])
    (A : DihedralGroup 4) :
    ((Matrix.trace (H * (squareD4RealRep A).1) : ℝ) : ℂ) =
      (lam1 : ℂ) * matCharacter d4Irrep1 A +
        (lam2 : ℂ) * matCharacter d4Irrep2 A +
        (lam3 : ℂ) * matCharacter d4Irrep3 A +
        (lam4 : ℂ) * matCharacter d4Irrep4 A +
        (lam5 : ℂ) * matCharacter d4Irrep5 A +
        (lam6 : ℂ) * matCharacter d4Irrep5 A := by
  have htr : Matrix.trace (H * (squareD4RealRep A).1) =
      Matrix.trace ((squareSymBasisᵀ * H * squareSymBasis) *
        (squareSymBasisᵀ * (squareD4RealRep A).1 * squareSymBasis)) := by
    rw [← conj_squareSymBasis_mul]
    exact (trace_conj_eq squareSymBasisGL (H * (squareD4RealRep A).1)).symm
  rw [htr, hH, squareSymBasis_conj_squareD4RealRep]
  obtain ⟨him1, him2, him3, him4⟩ := matCharacter_d4Irrep_im_zero A
  have hre1 := ofReal_re_eq_self him1
  have hre2 := ofReal_re_eq_self him2
  have hre3 := ofReal_re_eq_self him3
  have hre4 := ofReal_re_eq_self him4
  set M5 := (d4RealIrrep5 A).1
  have h5 : ((M5 0 0 + M5 1 1 : ℝ) : ℂ) = matCharacter d4Irrep5 A := by
    rw [← matCharacter_d4RealIrrep5_toComplex, matCharacter_toComplex, Matrix.trace_fin_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_eight,
    squareD4BlockDiagReal_def, Matrix.of_apply,
    bodyOfIdx_four, bodyOfIdx_five, bodyOfIdx_six, bodyOfIdx_seven,
    coordOfIdx_four, coordOfIdx_five, coordOfIdx_six, coordOfIdx_seven,
    Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  simp only [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    Complex.ofReal_add, Complex.ofReal_mul, hre1, hre2, hre3, hre4]
  calc
    (lam1 : ℂ) * matCharacter d4Irrep1 A + (lam2 : ℂ) * matCharacter d4Irrep2 A +
        (lam3 : ℂ) * matCharacter d4Irrep3 A + (lam4 : ℂ) * matCharacter d4Irrep4 A +
        (lam5 : ℂ) * (M5 0 0 : ℂ) + (lam5 : ℂ) * (M5 1 1 : ℂ) +
        (lam6 : ℂ) * (M5 0 0 : ℂ) + (lam6 : ℂ) * (M5 1 1 : ℂ)
        = (lam1 : ℂ) * matCharacter d4Irrep1 A + (lam2 : ℂ) * matCharacter d4Irrep2 A +
            (lam3 : ℂ) * matCharacter d4Irrep3 A + (lam4 : ℂ) * matCharacter d4Irrep4 A +
            (lam5 : ℂ) * ((M5 0 0 + M5 1 1 : ℝ) : ℂ) +
            (lam6 : ℂ) * ((M5 0 0 + M5 1 1 : ℝ) : ℂ) := by
          push_cast; ring
    _ = _ := by rw [h5]

/-- Equivariant trace decomposition of $\mathrm{Tr}(H_1 \mathscr{D}(A))$ as a linear combination of
the irreducible $D_4$-characters $\chi_1, \dots, \chi_5$ weighted by the eigenvalues of $H_1$. -/
theorem trace_H1_mul_squareD4RealRep (A : DihedralGroup 4) :
    ((Matrix.trace (H1 * (squareD4RealRep A).1) : ℝ) : ℂ) =
      (0 : ℂ) * matCharacter d4Irrep1 A +
        (0 : ℂ) * matCharacter d4Irrep2 A +
        ((3 / 8 : ℝ) : ℂ) * matCharacter d4Irrep3 A +
        ((3 * Real.sqrt 2 / 4 : ℝ) : ℂ) * matCharacter d4Irrep4 A +
        ((Real.sqrt 2 / 4 + 1 / 8 : ℝ) : ℂ) * matCharacter d4Irrep5 A +
        ((Real.sqrt 2 / 2 + 1 / 8 : ℝ) : ℂ) * matCharacter d4Irrep5 A :=
  trace_mul_squareD4RealRep_of_conj_diagonal H1 0 0 (3 / 8) (3 * Real.sqrt 2 / 4)
    (Real.sqrt 2 / 4 + 1 / 8) (Real.sqrt 2 / 2 + 1 / 8) squareSymBasis_conj_H1 A

/-- Explicit trace $\mathrm{Tr}(H_1 \mathscr{D}(e)) = \frac{9\sqrt{2}}{4} + \frac{7}{8}$. -/
theorem trace_H1_mul_d4e :
    Matrix.trace (H1 * (squareD4RealRep d4e).1) = 9 * Real.sqrt 2 / 4 + 7 / 8 := by
  apply Complex.ofReal_injective
  rw [trace_H1_mul_squareD4RealRep d4e, d4_charTable_irrep1.1, d4_charTable_irrep2.1,
    d4_charTable_irrep3.1, d4_charTable_irrep4.1, d4_charTable_irrep5.1]
  push_cast; ring

/-- Explicit trace $\mathrm{Tr}(H_1) = \frac{9\sqrt{2}}{4} + \frac{7}{8}$ at the identity element of
$D_4$. -/
theorem trace_H1 : Matrix.trace H1 = 9 * Real.sqrt 2 / 4 + 7 / 8 := by
  have h := trace_H1_mul_d4e
  rwa [d4e_eq_one, map_one, Units.val_one, Matrix.mul_one] at h

/-- Explicit trace $\mathrm{Tr}(H_1 \mathscr{D}(a)) = -\frac{3}{8} - \frac{3\sqrt{2}}{4}$. -/
theorem trace_H1_mul_d4a :
    Matrix.trace (H1 * (squareD4RealRep d4a).1) = -3 / 8 - 3 * Real.sqrt 2 / 4 := by
  apply Complex.ofReal_injective
  rw [trace_H1_mul_squareD4RealRep d4a, d4_charTable_irrep1.2.1, d4_charTable_irrep2.2.1,
    d4_charTable_irrep3.2.1, d4_charTable_irrep4.2.1, d4_charTable_irrep5.2.1]
  push_cast; ring

/-- Explicit trace $\mathrm{Tr}(H_1 \mathscr{D}(a^2)) = -\frac{1}{8} - \frac{3\sqrt{2}}{4}$. -/
theorem trace_H1_mul_d4a_sq :
    Matrix.trace (H1 * (squareD4RealRep (d4a ^ 2)).1) = -1 / 8 - 3 * Real.sqrt 2 / 4 := by
  apply Complex.ofReal_injective
  rw [trace_H1_mul_squareD4RealRep (d4a ^ 2), d4_charTable_irrep1.2.2.2.1,
    d4_charTable_irrep2.2.2.2.1, d4_charTable_irrep3.2.2.2.1, d4_charTable_irrep4.2.2.2.1,
    d4_charTable_irrep5.2.2.2.1]
  push_cast; ring

/-- Explicit trace $\mathrm{Tr}(H_1 \mathscr{D}(r)) = \frac{3}{8} - \frac{3\sqrt{2}}{4}$. -/
theorem trace_H1_mul_d4r :
    Matrix.trace (H1 * (squareD4RealRep d4r).1) = 3 / 8 - 3 * Real.sqrt 2 / 4 := by
  apply Complex.ofReal_injective
  rw [trace_H1_mul_squareD4RealRep d4r, d4_charTable_irrep1.2.2.2.2.1,
    d4_charTable_irrep2.2.2.2.2.1, d4_charTable_irrep3.2.2.2.2.1, d4_charTable_irrep4.2.2.2.2.1,
    d4_charTable_irrep5.2.2.2.2.1]
  push_cast; ring

/-- Explicit trace $\mathrm{Tr}(H_1 \mathscr{D}(ar)) = -\frac{3}{8} + \frac{3\sqrt{2}}{4}$. -/
theorem trace_H1_mul_d4a_mul_d4r :
    Matrix.trace (H1 * (squareD4RealRep (d4a * d4r)).1) = -3 / 8 + 3 * Real.sqrt 2 / 4 := by
  apply Complex.ofReal_injective
  rw [trace_H1_mul_squareD4RealRep (d4a * d4r), d4_charTable_irrep1.2.2.2.2.2.2.1,
    d4_charTable_irrep2.2.2.2.2.2.2.1, d4_charTable_irrep3.2.2.2.2.2.2.1,
    d4_charTable_irrep4.2.2.2.2.2.2.1, d4_charTable_irrep5.2.2.2.2.2.2.1]
  push_cast; ring

/-- Algebraic solution of the five-equation $D_4$ trace system for the six eigenvalue parameters
$\lambda_1, \dots, \lambda_6$: the five conjugacy-class trace equations hold if and only if
$\lambda_1 = 0$, $\lambda_2 = 0$, $\lambda_3 = \frac{3}{8}$, $\lambda_4 = \frac{3\sqrt{2}}{4}$, and
$\lambda_5 + \lambda_6 = \frac{3\sqrt{2}}{4} + \frac{1}{4}$. -/
theorem square_trace_linear_system_iff (lam1 lam2 lam3 lam4 lam5 lam6 : ℝ) :
    (lam1 + lam2 + lam3 + lam4 + 2 * (lam5 + lam6) = 9 * Real.sqrt 2 / 4 + 7 / 8 ∧
      lam1 + lam2 - lam3 - lam4 = -3 / 8 - 3 * Real.sqrt 2 / 4 ∧
      lam1 + lam2 + lam3 + lam4 - 2 * (lam5 + lam6) = -1 / 8 - 3 * Real.sqrt 2 / 4 ∧
      lam1 - lam2 + lam3 - lam4 = 3 / 8 - 3 * Real.sqrt 2 / 4 ∧
      lam1 - lam2 - lam3 + lam4 = -3 / 8 + 3 * Real.sqrt 2 / 4) ↔
      (lam1 = 0 ∧ lam2 = 0 ∧ lam3 = 3 / 8 ∧ lam4 = 3 * Real.sqrt 2 / 4 ∧
        lam5 + lam6 = 3 * Real.sqrt 2 / 4 + 1 / 4) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, h56⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Product formula $(\lambda_5 + 1)(\lambda_6 + 1) = \frac{97}{64} + \frac{27\sqrt{2}}{32}$ for the
two double eigenvalues $\lambda_5 = \frac{\sqrt{2}}{4} + \frac{1}{8}$ and
$\lambda_6 = \frac{\sqrt{2}}{2} + \frac{1}{8}$ of `H1`. -/
theorem square_eigenvalue_prod_add_one :
    (Real.sqrt 2 / 4 + 1 / 8 + 1) * (Real.sqrt 2 / 2 + 1 / 8 + 1) =
      97 / 64 + 27 * Real.sqrt 2 / 32 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  linear_combination (1 / 8 : ℝ) * hs2

/-- Exact determinant evaluation $\det(H_1 + I_8) = \frac{340505}{32768} +
\frac{963897\sqrt{2}}{131072}$. -/
theorem det_H1_add_one :
    Matrix.det (H1 + 1) = 340505 / 32768 + 963897 * Real.sqrt 2 / 131072 := by
  have hconj : squareSymBasisGL.1 * (H1 + 1) * (squareSymBasisGL⁻¹).1 =
      Matrix.diagonal (fun i ↦ squareH1DiagVec i + 1) := by
    change squareSymBasisᵀ * (H1 + 1) * squareSymBasis = _
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, squareSymBasis_transpose_mul_self,
      squareSymBasis_conj_H1, ← squareH1DiagVec_def, ← Matrix.diagonal_one, ← Matrix.diagonal_add]
  rw [← det_conj_eq squareSymBasisGL (H1 + 1), hconj, Matrix.det_diagonal, Fin.prod_univ_eight]
  simp only [squareH1DiagVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  simp only [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hs2
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * hs2
  have hs5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hs4
  ring_nf
  rw [hs5, hs4, hs3, hs2]
  ring

/-- Determinant factorization
$\frac{11}{8}\left(\frac{3\sqrt{2}}{4} + 1\right)(\lambda_5 + 1)^2 (\lambda_6 + 1)^2 =
\det(H_1 + I_8)$ relating $\lambda_5, \lambda_6$ to $\det(H_1 + I_8)$. -/
theorem det_H1_add_one_factorization :
    (11 / 8 : ℝ) * (3 * Real.sqrt 2 / 4 + 1) *
        (Real.sqrt 2 / 4 + 1 / 8 + 1) ^ 2 * (Real.sqrt 2 / 2 + 1 / 8 + 1) ^ 2 =
      Matrix.det (H1 + 1) := by
  rw [det_H1_add_one]
  have hp : (Real.sqrt 2 / 4 + 1 / 8 + 1) ^ 2 * (Real.sqrt 2 / 2 + 1 / 8 + 1) ^ 2 =
      (97 / 64 + 27 * Real.sqrt 2 / 32) ^ 2 := by
    rw [← mul_pow, square_eigenvalue_prod_add_one]
  rw [mul_assoc ((11 / 8 : ℝ) * (3 * Real.sqrt 2 / 4 + 1)), hp]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hs2
  ring_nf
  rw [hs3, hs2]
  ring

/-- Quadratic resolution of $\lambda_5$ and $\lambda_6$ from their sum
$\lambda_5 + \lambda_6 = \frac{3\sqrt{2}}{4} + \frac{1}{4}$ and shifted product
$(\lambda_5 + 1)(\lambda_6 + 1) = \frac{97}{64} + \frac{27\sqrt{2}}{32}$. -/
theorem square_eigenvalue_sum_prod_iff (lam5 lam6 : ℝ) :
    (lam5 + lam6 = 3 * Real.sqrt 2 / 4 + 1 / 4 ∧
        (lam5 + 1) * (lam6 + 1) = 97 / 64 + 27 * Real.sqrt 2 / 32) ↔
      (lam5 = Real.sqrt 2 / 4 + 1 / 8 ∧ lam6 = Real.sqrt 2 / 2 + 1 / 8) ∨
        (lam5 = Real.sqrt 2 / 2 + 1 / 8 ∧ lam6 = Real.sqrt 2 / 4 + 1 / 8) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  constructor
  · rintro ⟨hsum, hprod⟩
    have hquad : (lam5 - (Real.sqrt 2 / 4 + 1 / 8)) * (lam5 - (Real.sqrt 2 / 2 + 1 / 8)) = 0 := by
      have hl6 : lam6 = 3 * Real.sqrt 2 / 4 + 1 / 4 - lam5 := by linarith
      rw [hl6] at hprod
      linear_combination -hprod + (1 / 8 : ℝ) * hs2
    rcases mul_eq_zero.mp hquad with h5 | h5
    · left; exact ⟨sub_eq_zero.mp h5, by linarith [sub_eq_zero.mp h5]⟩
    · right; exact ⟨sub_eq_zero.mp h5, by linarith [sub_eq_zero.mp h5]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by ring, square_eigenvalue_prod_add_one⟩
    · exact ⟨by ring, by rw [mul_comm]; exact square_eigenvalue_prod_add_one⟩

/-- Exact characteristic polynomial of $H_1$:
$\chi_{H_1}(X) = X^2 (X - \frac{3}{8}) (X - \frac{3\sqrt{2}}{4})
(X - (\frac{\sqrt{2}}{4} + \frac{1}{8}))^2 (X - (\frac{\sqrt{2}}{2} + \frac{1}{8}))^2$. -/
theorem charpoly_H1 :
    H1.charpoly =
      Polynomial.X ^ 2 *
        (Polynomial.X - Polynomial.C (3 / 8)) *
        (Polynomial.X - Polynomial.C (3 * Real.sqrt 2 / 4)) *
        (Polynomial.X - Polynomial.C (Real.sqrt 2 / 4 + 1 / 8)) ^ 2 *
        (Polynomial.X - Polynomial.C (Real.sqrt 2 / 2 + 1 / 8)) ^ 2 := by
  have hconj : squareSymBasisGL.1 * H1 * (squareSymBasisGL⁻¹).1 =
      Matrix.diagonal squareH1DiagVec := by
    rw [squareH1DiagVec_def]; exact squareSymBasis_conj_H1
  rw [← charpoly_conj_eq squareSymBasisGL H1, hconj, Matrix.charpoly_diagonal, Fin.prod_univ_eight]
  simp only [squareH1DiagVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  simp only [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, map_zero, sub_zero]
  ring

/-- The eigenvalue $0$ of `H1` has algebraic multiplicity $2$ as a root of `H1.charpoly`. -/
theorem rootMultiplicity_zero_charpoly_H1 : H1.charpoly.rootMultiplicity 0 = 2 := by
  set q : ℝ[X] :=
    (Polynomial.X - Polynomial.C (3 / 8)) *
      (Polynomial.X - Polynomial.C (3 * Real.sqrt 2 / 4)) *
      (Polynomial.X - Polynomial.C (Real.sqrt 2 / 4 + 1 / 8)) ^ 2 *
      (Polynomial.X - Polynomial.C (Real.sqrt 2 / 2 + 1 / 8)) ^ 2
  have hcp : H1.charpoly = (Polynomial.X - Polynomial.C 0) ^ 2 * q := by
    rw [charpoly_H1, map_zero, sub_zero]; ring
  have hq0 : ¬ Polynomial.IsRoot q 0 := by
    rw [Polynomial.IsRoot.def]
    simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity))
      (neg_ne_zero.mpr (by positivity))) (pow_ne_zero 2 (neg_ne_zero.mpr (by positivity))))
      (pow_ne_zero 2 (neg_ne_zero.mpr (by positivity)))
  have hq_ne : q ≠ 0 := fun h ↦ hq0 (by simp [h])
  have hx_ne : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 0)
  rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero hx_ne hq_ne),
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hq0, add_zero]

/-! ### Zero-mode kernel of $H_1$ and scaling/rotation invariance of $\sqrt{I}\,U$ -/

private lemma blockJ8_mulVec_squareVec :
    blockJ8 *ᵥ squareVec = ![0, -2, 2, 0, 0, 2, -2, 0] := by
  ext i; fin_cases i
  · exact (blockJ8_mulVec_even squareVec 0).trans (by simp [squareVec_def])
  · exact (blockJ8_mulVec_odd squareVec 0).trans (by simp [squareVec_def])
  · exact (blockJ8_mulVec_even squareVec 1).trans (by simp [squareVec_def])
  · exact (blockJ8_mulVec_odd squareVec 1).trans (by simp [squareVec_def])
  · exact (blockJ8_mulVec_even squareVec 2).trans (by simp [squareVec_def])
  · exact (blockJ8_mulVec_odd squareVec 2).trans (by simp [squareVec_def])
  · exact (blockJ8_mulVec_even squareVec 3).trans (by simp [squareVec_def])
  · exact (blockJ8_mulVec_odd squareVec 3).trans (by simp [squareVec_def])

private lemma squareSymBasis_col0_eq :
    (fun i ↦ squareSymBasis i 0) = (1 / 4 : ℝ) • squareVec := by
  ext i; fin_cases i <;> simp [squareSymBasis_def, squareVec_def, Function.swap] <;> ring

private lemma squareSymBasis_col1_eq :
    (fun i ↦ squareSymBasis i 1) = -(1 / 4 : ℝ) • (blockJ8 *ᵥ squareVec) := by
  rw [blockJ8_mulVec_squareVec]; ext i; fin_cases i <;>
    simp [squareSymBasis_def, Function.swap] <;> ring

private lemma H1_mulVec_squareSymBasis_col {k : Fin 8} (hk : squareH1DiagVec k = 0) :
    H1 *ᵥ (fun i ↦ squareSymBasis i k) = 0 := by
  ext i
  have h := congrArg (fun M ↦ M i k) H1_mul_squareSymBasis
  rw [Matrix.mul_diagonal, hk, mul_zero] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- Linear independence of the scaling mode `squareVec` and the infinitesimal rotation mode
`blockJ8 *ᵥ squareVec` in $\mathbb{R}^8$. -/
theorem linearIndependent_square_zero_modes :
    LinearIndependent ℝ ![squareVec, blockJ8 *ᵥ squareVec] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  rw [blockJ8_mulVec_squareVec, squareVec_def] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  intro k; fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- The kernel `LinearMap.ker H1.mulVecLin` of `H1` is spanned by the radial scaling vector
`squareVec` ($z_0$) and the infinitesimal planar rotation vector `blockJ8 *ᵥ squareVec`
($J_4 z_0$). -/
theorem ker_H1_mulVecLin :
    LinearMap.ker H1.mulVecLin = Submodule.span ℝ {squareVec, blockJ8 *ᵥ squareVec} := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    set c : Fin 8 → ℝ := squareSymBasisᵀ *ᵥ w
    have hw_rep : w = squareSymBasis *ᵥ c := by
      simp only [c, Matrix.mulVec_mulVec, squareSymBasis_mul_transpose_self, Matrix.one_mulVec]
    have hdiag : Matrix.diagonal squareH1DiagVec *ᵥ c = 0 := by
      have h1 : (squareSymBasisᵀ * H1 * squareSymBasis) *ᵥ c = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw_rep, hw,
          Matrix.mulVec_zero]
      rwa [squareSymBasis_conj_H1, ← squareH1DiagVec_def] at h1
    have hc_zero : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → c k = 0 := fun k hk0 hk1 ↦ by
      have hk := congrFun hdiag k
      rw [Matrix.mulVec_diagonal, Pi.zero_apply] at hk
      have hd_pos : 0 < squareH1DiagVec k := by
        fin_cases k
        · exact (hk0 rfl).elim
        · exact (hk1 rfl).elim
        · change (0 : ℝ) < 3 / 8; positivity
        · change (0 : ℝ) < 3 * Real.sqrt 2 / 4; positivity
        · change (0 : ℝ) < Real.sqrt 2 / 4 + 1 / 8; positivity
        · change (0 : ℝ) < Real.sqrt 2 / 4 + 1 / 8; positivity
        · change (0 : ℝ) < Real.sqrt 2 / 2 + 1 / 8; positivity
        · change (0 : ℝ) < Real.sqrt 2 / 2 + 1 / 8; positivity
      exact (mul_eq_zero.mp hk).resolve_left hd_pos.ne'
    have hcol : w = c 0 • (fun i ↦ squareSymBasis i 0) +
        c 1 • (fun i ↦ squareSymBasis i 1) := by
      ext i; rw [hw_rep]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
        hc_zero 2 (by decide) (by decide), hc_zero 3 (by decide) (by decide),
        hc_zero 4 (by decide) (by decide), hc_zero 5 (by decide) (by decide),
        hc_zero 6 (by decide) (by decide), hc_zero 7 (by decide) (by decide),
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcol, squareSymBasis_col0_eq, squareSymBasis_col1_eq, smul_smul, smul_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rcases hw with rfl | rfl
    · have hv0 : squareVec = (4 : ℝ) • (fun i ↦ squareSymBasis i 0) := by
        rw [squareSymBasis_col0_eq, smul_smul]; norm_num
      rw [hv0, Matrix.mulVec_smul, H1_mulVec_squareSymBasis_col rfl, smul_zero]
    · have hv1 : blockJ8 *ᵥ squareVec = (-4 : ℝ) • (fun i ↦ squareSymBasis i 1) := by
        rw [squareSymBasis_col1_eq, smul_smul]; norm_num
      rw [hv1, Matrix.mulVec_smul, H1_mulVec_squareSymBasis_col rfl, smul_zero]

/-- The kernel `LinearMap.ker H1.mulVecLin` of `H1` has dimension $2$. -/
theorem finrank_ker_H1_mulVecLin : Module.finrank ℝ (LinearMap.ker H1.mulVecLin) = 2 := by
  have hrange : Set.range ![squareVec, blockJ8 *ᵥ squareVec] =
      {squareVec, blockJ8 *ᵥ squareVec} := by
    ext x; simp; tauto
  rw [ker_H1_mulVecLin, ← hrange, finrank_span_eq_card linearIndependent_square_zero_modes,
    Fintype.card_fin]

/-- Positive homogeneous scaling invariance of `scaledPotentialVec4`: for every $c > 0$,
$(\sqrt{I}\,U)(c z) = (\sqrt{I}\,U)(z)$. -/
theorem scaledPotentialVec4_smul_pos {c : ℝ} (hc : 0 < c) (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    scaledPotentialVec4 m (c • z) = scaledPotentialVec4 m z := by
  have hin : inertiaVec4 m (c • z) = c ^ 2 * inertiaVec4 m z := by
    rw [inertiaVec4_eq_four_terms, inertiaVec4_eq_four_terms]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hpd : ∀ a b : Fin 4, pairDist4 (c • z) a b = c * pairDist4 z a b := fun a b ↦ by
    rw [pairDist4_def, pairDist4_def]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpull :
        (c * z (flatIdx a 0) - c * z (flatIdx b 0)) ^ 2 +
            (c * z (flatIdx a 1) - c * z (flatIdx b 1)) ^ 2 =
          c ^ 2 * ((z (flatIdx a 0) - z (flatIdx b 0)) ^ 2 +
            (z (flatIdx a 1) - z (flatIdx b 1)) ^ 2) := by ring
    rw [hpull, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  have hpot : potentialVec4 m (c • z) = c⁻¹ * potentialVec4 m z := by
    rw [potentialVec4_eq_six_terms, potentialVec4_eq_six_terms]
    simp only [hpd, div_eq_mul_inv, mul_inv]; ring
  rw [scaledPotentialVec4_def, scaledPotentialVec4_def, hin, hpot, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hc.le]
  field_simp [hc.ne']

/-- Planar rotation invariance of `scaledPotential`: rotating all four particles by angle $\theta$
preserves $\sqrt{I}\,U$. -/
theorem scaledPotential_planarRot (θ : ℝ) (m : Fin 4 → ℝ)
    (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    scaledPotential m (fun i ↦ planarRot θ (q i)) = scaledPotential m q := by
  have hI : momentOfInertia m (fun i ↦ planarRot θ (q i)) = momentOfInertia m q := by
    rw [momentOfInertia_def, momentOfInertia_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(planarRot θ).norm_map]
  have hU : Dynamics.newtonianPotential m (fun i ↦ planarRot θ (q i)) =
      Dynamics.newtonianPotential m q := by
    change Dynamics.newtonianPotential m ((planarRot θ).toLinearIsometry ∘ q) = _
    exact Dynamics.newtonianPotential_comp_linearIsometry (planarRot θ).toLinearIsometry m q
  rw [scaledPotential_def, scaledPotential_def, hI, hU]

end Papers.arxiv_2106_06346
