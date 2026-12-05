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
public import Papers.arxiv_2106_06346.TriangleCenterConfig
public import Papers.arxiv_2106_06346.TriangleCenterStabilityHessian

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Decoupled $4 \times 4$ Stability Blocks for the Triangle + Center Relative Equilibrium

This module formalizes the $J_4$-invariant eigenvector pairing, reduced second-order equations
(`\label{character2}`), and decoupled $4 \times 4$ first-order blocks $B_1(m), B_2(m)$ of the
equilateral triangle plus center relative equilibrium from Zhihong Xia and Tingjie Zhou,
*Symmetry in $n$-body problem via group representations* (`arXiv:2106.06346`, §4.1), in Lean under
standard Lean axioms.

## Main declarations

- `triModeV1`..`triModeV4`, `triModes_orthonormal`, `H3_and_blockJ8_on_triModes`,
  `invMassDiag8_mul_H3_on_triModes`: $J_4$-invariant eigenvector pairs of $H_3(m)$ and their
  mass-weighted actions.
- `triL1`, `triL2`, `triB1`, `triB2`, `triB1_secondOrder_iff`, `triB2_secondOrder_iff`:
  reduced second-order equations (`\label{character2}`) and equivalent $4 \times 4$ first-order
  systems $B_1(m), B_2(m)$.
- `charpoly_triB1_complex`, `charpoly_triB1_complex_pos`, `charpoly_triB2_complex`,
  `charpoly_triB2_complex_pos`: exact complex characteristic polynomials of $B_1(m)$ and $B_2(m)$.

## Source correspondence

From `main_rev.tex` (`arXiv:2106.06346`, §4.1, lines 1191–1235):
- $J_4$-pairing on $(v_1, v_2)$ and $(v_3, v_4)$, reduced second-order systems
  (`\label{character2}`), and characteristic polynomials of $B_1(m), B_2(m)$: `triModeV1`..`V4`,
  `triL1`, `triL2`, `triB1`, `triB2`, `triB1_secondOrder_iff`, `triB2_secondOrder_iff`,
  `charpoly_triB1_complex`, `charpoly_triB2_complex`.
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators InnerProductSpace Matrix Polynomial

/-! ### Private square-root and block-Schur helpers -/

private lemma sqrt3_pos' : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt3_ne_zero' : Real.sqrt 3 ≠ 0 := sqrt3_pos'.ne'
private lemma sq_sqrt3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma mul_self_sqrt3' : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)
private lemma inv_sqrt3' : (Real.sqrt 3)⁻¹ = Real.sqrt 3 * (1 / 3) :=
  mul_left_cancel₀ sqrt3_ne_zero' <| by
    rw [mul_inv_cancel₀ sqrt3_ne_zero', ← mul_assoc, mul_self_sqrt3']; norm_num
private lemma cube_sqrt3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  linear_combination Real.sqrt 3 * sq_sqrt3'
private lemma fourth_sqrt3' : Real.sqrt 3 ^ 4 = 9 := by
  linear_combination (Real.sqrt 3 ^ 2 + 3) * sq_sqrt3'

private lemma e22_symm_eq (k : Fin 4) :
    (finSumFinEquiv (m := 2) (n := 2)).symm k =
      if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩ := by
  fin_cases k <;> rfl

private lemma charpoly_fromBlocks_zero_one {k : ℕ} (A D : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charpoly =
      ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ[X]) -
        (Polynomial.X : ℝ[X]) • D.map Polynomial.C - A.map Polynomial.C).det := by
  rw [Matrix.charpoly]
  let E1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ[X] :=
    Matrix.fromBlocks 1 0 ((Polynomial.X : ℝ[X]) • 1) 1
  let E2 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ[X] :=
    Matrix.fromBlocks 1 1 0 1 * Matrix.fromBlocks 1 0 (-1) 1 * Matrix.fromBlocks 1 1 0 1
  have hE1 : E1.det = 1 := by
    dsimp only [E1]; rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have hE2 : E2.det = 1 := by
    dsimp only [E2]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
    simp
  have hE2_eq : E2 = Matrix.fromBlocks 0 1 (-1) 0 := by
    dsimp only [E2]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hcm : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charmatrix =
      Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • 1) (-1) (-A.map Polynomial.C)
        ((Polynomial.X : ℝ[X]) • 1 - D.map Polynomial.C) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;>
      simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply, sub_eq_add_neg]
  have hprod : E2 * (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charmatrix * E1 =
      Matrix.fromBlocks
        ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ[X]) -
          (Polynomial.X : ℝ[X]) • D.map Polynomial.C - A.map Polynomial.C)
        ((Polynomial.X : ℝ[X]) • 1 - D.map Polynomial.C) 0 1 := by
    rw [hcm, hE2_eq]
    dsimp only [E1]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    apply Matrix.ext
    rintro (i | i) (j | j) <;>
      simp [pow_two, Matrix.one_apply, sub_eq_add_neg]; ring
  calc
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charmatrix.det
        = (E2 * (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 A D).charmatrix * E1).det := by
          rw [Matrix.det_mul, Matrix.det_mul, hE2, hE1, one_mul, mul_one]
    _ = (Matrix.fromBlocks
          ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ[X]) -
            (Polynomial.X : ℝ[X]) • D.map Polynomial.C - A.map Polynomial.C)
          ((Polynomial.X : ℝ[X]) • 1 - D.map Polynomial.C) 0 1).det := by rw [hprod]
    _ = ((Polynomial.X : ℝ[X]) ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ[X]) -
          (Polynomial.X : ℝ[X]) • D.map Polynomial.C - A.map Polynomial.C).det := by
          rw [Matrix.det_fromBlocks_zero₂₁]; simp

/-! ### 1. $J_4$ pairing and reduced $4 \times 4$ systems $B_1, B_2$ -/

/-- First orthonormal eigenvector $v_1$ of $H_3(m)$ (radial $\mathscr{D}_1$ dilation mode), with
eigenvalue $\lambda_1(m)$. -/
noncomputable def triModeV1 : Fin 8 → ℝ :=
  (Real.sqrt 3)⁻¹ • ![1, 0, -1 / 2, Real.sqrt 3 / 2, -1 / 2, -Real.sqrt 3 / 2, 0, 0]
/-- Definitional equality for `triModeV1`. -/
lemma triModeV1_def :
    triModeV1 =
      (Real.sqrt 3)⁻¹ • ![1, 0, -1 / 2, Real.sqrt 3 / 2, -1 / 2, -Real.sqrt 3 / 2, 0, 0] := by rfl

/-- Second orthonormal eigenvector $v_2 = -J_4 v_1$ of $H_3(m)$ (planar $\mathscr{D}_2$ rotation
mode), with eigenvalue $\lambda_2(m)$. -/
noncomputable def triModeV2 : Fin 8 → ℝ := -blockJ8 *ᵥ triModeV1
/-- Definitional equality for `triModeV2`. -/
lemma triModeV2_def : triModeV2 = -blockJ8 *ᵥ triModeV1 := by rfl

/-- Explicit coordinates of `triModeV2`. -/
lemma triModeV2_eq :
    triModeV2 =
      (Real.sqrt 3)⁻¹ • ![0, 1, -Real.sqrt 3 / 2, -1 / 2, Real.sqrt 3 / 2, -1 / 2, 0, 0] := by
  rw [triModeV2_def, triModeV1_def]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, blockJ8_def] <;> ring

/-- Third orthonormal eigenvector $v_3 = \frac{1}{2}(1, 0, 1, 0, 1, 0, 1, 0)$ of $H_3(m)$ (uniform
$x$-translation), with eigenvalue $\lambda_3 = 0$. -/
noncomputable def triModeV3 : Fin 8 → ℝ := (1 / 2 : ℝ) • ![1, 0, 1, 0, 1, 0, 1, 0]
/-- Definitional equality for `triModeV3`. -/
lemma triModeV3_def : triModeV3 = (1 / 2 : ℝ) • ![1, 0, 1, 0, 1, 0, 1, 0] := by rfl

/-- Fourth orthonormal eigenvector $v_4 = -J_4 v_3 = \frac{1}{2}(0, 1, 0, 1, 0, 1, 0, 1)$ of
$H_3(m)$ (uniform $y$-translation), with eigenvalue $\lambda_3 = 0$. -/
noncomputable def triModeV4 : Fin 8 → ℝ := -blockJ8 *ᵥ triModeV3
/-- Definitional equality for `triModeV4`. -/
lemma triModeV4_def : triModeV4 = -blockJ8 *ᵥ triModeV3 := by rfl

/-- Explicit coordinates of `triModeV4`. -/
lemma triModeV4_eq :
    triModeV4 = (1 / 2 : ℝ) • ![0, 1, 0, 1, 0, 1, 0, 1] := by
  rw [triModeV4_def, triModeV3_def]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, blockJ8_def]

/-- Orthonormality of the four modes `triModeV1`, `triModeV2`, `triModeV3`, `triModeV4`. -/
theorem triModes_orthonormal :
    dotProduct triModeV1 triModeV1 = 1 ∧ dotProduct triModeV2 triModeV2 = 1 ∧
      dotProduct triModeV3 triModeV3 = 1 ∧ dotProduct triModeV4 triModeV4 = 1 ∧
      dotProduct triModeV1 triModeV2 = 0 ∧ dotProduct triModeV1 triModeV3 = 0 ∧
      dotProduct triModeV1 triModeV4 = 0 ∧ dotProduct triModeV2 triModeV3 = 0 ∧
      dotProduct triModeV2 triModeV4 = 0 ∧ dotProduct triModeV3 triModeV4 = 0 := by
  simp_rw [dotProduct, Fin.sum_univ_eight, triModeV1_def, triModeV2_eq, triModeV3_def, triModeV4_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Pi.smul_apply, smul_eq_mul, inv_sqrt3', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals ring_nf
  all_goals repeat first | rw [fourth_sqrt3'] | rw [sq_sqrt3']
  all_goals ring

private lemma H3_mulVec_triModeV1 (m : ℝ) :
    H3 m *ᵥ triModeV1 = triPotEig1 m • triModeV1 := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [H3_def, triModeV1_def, triPotEig1_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_eight, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, inv_sqrt3',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals ring_nf
  all_goals repeat first | rw [cube_sqrt3'] | rw [sq_sqrt3']
  all_goals ring

private lemma H3_mulVec_triModeV2 (m : ℝ) :
    H3 m *ᵥ triModeV2 = triPotEig2 m • triModeV2 := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [H3_def, triModeV2_eq, triPotEig2_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_eight, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, inv_sqrt3',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals ring_nf
  all_goals repeat first | rw [cube_sqrt3'] | rw [sq_sqrt3']
  all_goals ring

/-- Eigenvalue and $J_4$-pairing identities on `(triModeV1, triModeV2)` and
`(triModeV3, triModeV4)`. -/
theorem H3_and_blockJ8_on_triModes (m : ℝ) :
    H3 m *ᵥ triModeV1 = triPotEig1 m • triModeV1 ∧
      H3 m *ᵥ triModeV2 = triPotEig2 m • triModeV2 ∧
      H3 m *ᵥ triModeV3 = 0 ∧
      H3 m *ᵥ triModeV4 = 0 ∧
      blockJ8 *ᵥ triModeV1 = -triModeV2 ∧
      blockJ8 *ᵥ triModeV2 = triModeV1 ∧
      blockJ8 *ᵥ triModeV3 = -triModeV4 ∧
      blockJ8 *ᵥ triModeV4 = triModeV3 := by
  refine ⟨H3_mulVec_triModeV1 m, H3_mulVec_triModeV2 m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [H3_def, triModeV3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
  · ext i; fin_cases i <;>
      simp [H3_def, triModeV4_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
  · rw [triModeV2_def, Matrix.neg_mulVec, neg_neg]
  · rw [triModeV2_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      blockJ8_mul_blockJ8, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  · rw [triModeV4_def, Matrix.neg_mulVec, neg_neg]
  · rw [triModeV4_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      blockJ8_mul_blockJ8, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]

/-- Mass-weighted action `invMassDiag8 (triangleCenterMasses m) * H3 m` on `triModeV1..V4`. -/
theorem invMassDiag8_mul_H3_on_triModes (m : ℝ) :
    (invMassDiag8 (triangleCenterMasses m) * H3 m) *ᵥ triModeV1 = triPotEig1 m • triModeV1 ∧
      (invMassDiag8 (triangleCenterMasses m) * H3 m) *ᵥ triModeV2 = triPotEig2 m • triModeV2 ∧
      (invMassDiag8 (triangleCenterMasses m) * H3 m) *ᵥ triModeV3 = 0 ∧
      (invMassDiag8 (triangleCenterMasses m) * H3 m) *ᵥ triModeV4 = 0 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := H3_and_blockJ8_on_triModes m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul]
    ext i; fin_cases i <;> simp [triModeV1_def]
  · rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul]
    ext i; fin_cases i <;> simp [triModeV2_eq]
  · rw [← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, h4, Matrix.mulVec_zero]

/-- Reduced $2 \times 2$ Hessian block $L_1(m) = \mathrm{diag}(\lambda_1(m), \lambda_2(m))$ on
$\mathrm{span}(v_1, v_2)$. -/
noncomputable def triL1 (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![triPotEig1 m, triPotEig2 m]
/-- Definitional equality for `triL1`. -/
lemma triL1_def (m : ℝ) : triL1 m = Matrix.diagonal ![triPotEig1 m, triPotEig2 m] := by rfl

/-- Reduced $2 \times 2$ Hessian block $L_2 = \mathrm{diag}(\lambda_3, \lambda_3) = 0$ on
$\mathrm{span}(v_3, v_4)$. -/
def triL2 : Matrix (Fin 2) (Fin 2) ℝ := 0
/-- Definitional equality for `triL2`. -/
lemma triL2_def : triL2 = 0 := by rfl

private noncomputable def triBlock4OfL (m : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks 0 1 ((triAngularVel m) ^ 2 • 1 + L) ((2 * triAngularVel m) • planarJ))

/-- First $4 \times 4$ first-order stability matrix $B_1(m)$ associated with `triL1 m` and unit
vertex mass $m_1 = 1$. -/
noncomputable def triB1 (m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := triBlock4OfL m (triL1 m)
/-- Definitional equality for `triB1`. -/
lemma triB1_def (m : ℝ) :
    triB1 m = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks 0 1
        ((triAngularVel m) ^ 2 • 1 + triL1 m) ((2 * triAngularVel m) • planarJ)) := by rfl

/-- Second $4 \times 4$ first-order stability matrix $B_2(m)$ associated with $L_2 = 0$. -/
noncomputable def triB2 (m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := triBlock4OfL m triL2
/-- Definitional equality for `triB2`. -/
lemma triB2_def (m : ℝ) :
    triB2 m = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks 0 1
        ((triAngularVel m) ^ 2 • 1 + triL2) ((2 * triAngularVel m) • planarJ)) := by rfl

private lemma triBlock4OfL_secondOrder_iff (m : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ)
    (y : ℝ → Fin 2 → ℝ) :
    (∀ t : ℝ, DifferentiableAt ℝ y t ∧
        HasDerivAt (deriv y)
          ((2 * triAngularVel m) • (planarJ *ᵥ deriv y t) +
            ((triAngularVel m) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + L) *ᵥ y t) t) ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ Fin.append (y s) (deriv y s))
        (triBlock4OfL m L *ᵥ Fin.append (y t) (deriv y t)) t := by
  have happ0 : ∀ u v : Fin 2 → ℝ, Fin.append u v 0 = u 0 := fun u v ↦ Fin.append_left u v 0
  have happ1 : ∀ u v : Fin 2 → ℝ, Fin.append u v 1 = u 1 := fun u v ↦ Fin.append_left u v 1
  have happ2 : ∀ u v : Fin 2 → ℝ, Fin.append u v 2 = v 0 := fun u v ↦ Fin.append_right u v 0
  have happ3 : ∀ u v : Fin 2 → ℝ, Fin.append u v 3 = v 1 := fun u v ↦ Fin.append_right u v 1
  have hrhs : ∀ t : ℝ, triBlock4OfL m L *ᵥ Fin.append (y t) (deriv y t) =
      Fin.append (deriv y t)
        ((2 * triAngularVel m) • (planarJ *ᵥ deriv y t) +
          ((triAngularVel m) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + L) *ᵥ y t) := by
    intro t; ext k
    refine Fin.addCases (m := 2) (n := 2) (fun r ↦ ?_) (fun r ↦ ?_) k
    · rw [Fin.append_left]
      simp only [triBlock4OfL, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.reindex_apply, Matrix.submatrix_apply, e22_symm_eq]
      fin_cases r <;> simp [happ0, happ1, happ2, happ3]
    · rw [Fin.append_right]
      simp only [triBlock4OfL, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.reindex_apply,
        Matrix.submatrix_apply, e22_symm_eq, planarJ_def, Matrix.of_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
      fin_cases r <;> simp [Fin.sum_univ_two, happ0, happ1, happ2, happ3] <;> ring
  constructor
  · intro hy t
    obtain ⟨hy1, hy2⟩ := hy t
    rw [hrhs t, hasDerivAt_pi]
    intro k
    refine Fin.addCases (m := 2) (n := 2) (fun r ↦ ?_) (fun r ↦ ?_) k
    · simp only [Fin.append_left]
      exact (hasDerivAt_pi.mp hy1.hasDerivAt r).congr_deriv rfl
    · simp only [Fin.append_right]
      exact hasDerivAt_pi.mp hy2 r
  · intro hz t
    have hpi := hasDerivAt_pi.mp (hz t)
    have hrhs_t := hrhs t
    have hy1 : HasDerivAt y (deriv y t) t := by
      rw [hasDerivAt_pi]
      intro r
      have h0 := hpi (Fin.castAdd 2 r)
      have hval : (triBlock4OfL m L *ᵥ Fin.append (y t) (deriv y t)) (Fin.castAdd 2 r) =
          deriv y t r := by
        rw [hrhs_t, Fin.append_left]
      rw [hval] at h0
      have hfn : (fun s ↦ Fin.append (y s) (deriv y s) (Fin.castAdd 2 r)) = fun s ↦ y s r :=
        funext fun s ↦ Fin.append_left (y s) (deriv y s) r
      rwa [hfn] at h0
    refine ⟨hy1.differentiableAt, ?_⟩
    rw [hasDerivAt_pi]
    intro r
    have h0 := hpi (Fin.natAdd 2 r)
    have hval : (triBlock4OfL m L *ᵥ Fin.append (y t) (deriv y t)) (Fin.natAdd 2 r) =
        ((2 * triAngularVel m) • (planarJ *ᵥ deriv y t) +
          ((triAngularVel m) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + L) *ᵥ y t) r := by
      rw [hrhs_t, Fin.append_right]
    rw [hval] at h0
    have hfn : (fun s ↦ Fin.append (y s) (deriv y s) (Fin.natAdd 2 r)) =
        fun s ↦ deriv y s r :=
      funext fun s ↦ Fin.append_right (y s) (deriv y s) r
    rwa [hfn] at h0

/-- Equivalence between the second-order reduced ODE for $L_1(m)$ and the first-order
$4 \times 4$ linear system $\dot{z} = B_1(m) z$. -/
theorem triB1_secondOrder_iff (m : ℝ) (y : ℝ → Fin 2 → ℝ) :
    (∀ t : ℝ, DifferentiableAt ℝ y t ∧
        HasDerivAt (deriv y)
          ((2 * triAngularVel m) • (planarJ *ᵥ deriv y t) +
            ((triAngularVel m) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + triL1 m) *ᵥ y t) t) ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ Fin.append (y s) (deriv y s))
        (triB1 m *ᵥ Fin.append (y t) (deriv y t)) t :=
  triBlock4OfL_secondOrder_iff m (triL1 m) y

/-- Equivalence between the second-order reduced ODE for $L_2 = 0$ and the first-order
$4 \times 4$ linear system $\dot{z} = B_2(m) z$. -/
theorem triB2_secondOrder_iff (m : ℝ) (y : ℝ → Fin 2 → ℝ) :
    (∀ t : ℝ, DifferentiableAt ℝ y t ∧
        HasDerivAt (deriv y)
          ((2 * triAngularVel m) • (planarJ *ᵥ deriv y t) +
            ((triAngularVel m) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + triL2) *ᵥ y t) t) ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ Fin.append (y s) (deriv y s))
        (triB2 m *ᵥ Fin.append (y t) (deriv y t)) t :=
  triBlock4OfL_secondOrder_iff m triL2 y

private lemma charpoly_triB1_real {m : ℝ} (hm : 0 ≤ Real.sqrt 3 / 3 + m) :
    (triB1 m).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 3 / 3 + m)) := by
  have hsq : triAngularVel m ^ 2 = Real.sqrt 3 / 3 + m := sq_triAngularVel hm
  rw [triB1_def, Matrix.charpoly_reindex, charpoly_fromBlocks_zero_one, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    Matrix.add_apply, triL1_def, triPotEig1_def, triPotEig2_def, planarJ_def, Matrix.of_apply,
    Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul,
    mul_one, mul_zero, zero_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
    div_eq_mul_inv, map_add, map_neg, map_sub, map_mul, map_zero, map_one, map_ofNat]
  ring_nf
  rw [← Polynomial.C_pow, hsq]
  simp only [div_eq_mul_inv, map_add, map_mul, map_one]
  ring

private lemma charpoly_triB2_real {m : ℝ} (hm : 0 ≤ Real.sqrt 3 / 3 + m) :
    (triB2 m).charpoly = (Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 3 / 3 + m)) ^ 2 := by
  have hsq : triAngularVel m ^ 2 = Real.sqrt 3 / 3 + m := sq_triAngularVel hm
  rw [triB2_def, Matrix.charpoly_reindex, charpoly_fromBlocks_zero_one, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    triL2_def, planarJ_def, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, add_zero, smul_eq_mul, mul_one, mul_zero,
    zero_sub, Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv,
    map_add, map_neg, map_mul, map_zero, map_one, map_ofNat]
  ring_nf
  rw [← Polynomial.C_pow, hsq]
  simp only [div_eq_mul_inv, map_add, map_mul, map_one]
  ring

private lemma sq_sqrt_three_sqrt3_add_nine_div_three {m : ℝ} (hm : 0 ≤ Real.sqrt 3 / 3 + m) :
    (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3) ^ 2 = Real.sqrt 3 / 3 + m := by
  have hnn : 0 ≤ 3 * Real.sqrt 3 + 9 * m := by linarith
  have hsq : Real.sqrt (3 * Real.sqrt 3 + 9 * m) ^ 2 = 3 * Real.sqrt 3 + 9 * m :=
    Real.sq_sqrt hnn
  linear_combination (1 / 9 : ℝ) * hsq

/-- Complex characteristic polynomial of `triB1 m` yielding eigenvalues
$0, 0, \pm \frac{\sqrt{3\sqrt{3} + 9 m}}{3} i$ for $0 < \sqrt{3}/3 + m$. -/
theorem charpoly_triB1_complex {m : ℝ} (hm : 0 < Real.sqrt 3 / 3 + m) :
    ((triB1 m).map Complex.ofRealHom).charpoly =
      Polynomial.X ^ 2 *
        (Polynomial.X - Polynomial.C (Complex.I * (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3))) *
        (Polynomial.X -
          Polynomial.C (-(Complex.I * (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3)))) := by
  rw [Matrix.charpoly_map, charpoly_triB1_real hm.le]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]
  change Polynomial.X ^ 2 * (Polynomial.X ^ 2 + Polynomial.C ((Real.sqrt 3 / 3 + m : ℝ) : ℂ)) = _
  have hr2R : (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3) ^ 2 = Real.sqrt 3 / 3 + m :=
    sq_sqrt_three_sqrt3_add_nine_div_three hm.le
  set r : ℂ := ((Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3 : ℝ) : ℂ)
  have hr2 : r ^ 2 = ((Real.sqrt 3 / 3 + m : ℝ) : ℂ) := by
    dsimp [r]; exact_mod_cast hr2R
  have hfac : Polynomial.X ^ 2 + Polynomial.C ((Real.sqrt 3 / 3 + m : ℝ) : ℂ) =
      (Polynomial.X - Polynomial.C (Complex.I * r)) *
        (Polynomial.X - Polynomial.C (-(Complex.I * r))) := by
    have hI2 : (Complex.I * r) ^ 2 = -((Real.sqrt 3 / 3 + m : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, hr2]; ring
    have h1 : (Polynomial.X - Polynomial.C (Complex.I * r)) *
        (Polynomial.X - Polynomial.C (-(Complex.I * r))) =
        Polynomial.X ^ 2 - Polynomial.C ((Complex.I * r) ^ 2) := by
      simp only [map_neg, map_pow]; ring
    rw [h1, hI2, map_neg, sub_neg_eq_add]
  rw [hfac, ← mul_assoc]
  dsimp [r]
  push_cast
  rfl

/-- Specialized complex characteristic polynomial of `triB1 m` for $m > 0$. -/
theorem charpoly_triB1_complex_pos {m : ℝ} (hm : 0 < m) :
    ((triB1 m).map Complex.ofRealHom).charpoly =
      Polynomial.X ^ 2 *
        (Polynomial.X - Polynomial.C (Complex.I * (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3))) *
        (Polynomial.X -
          Polynomial.C (-(Complex.I * (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3)))) :=
  charpoly_triB1_complex (by linarith [sqrt3_pos'])

/-- Complex characteristic polynomial of `triB2 m` yielding double eigenvalues
$\pm \frac{\sqrt{3\sqrt{3} + 9 m}}{3} i$ for $0 < \sqrt{3}/3 + m$. -/
theorem charpoly_triB2_complex {m : ℝ} (hm : 0 < Real.sqrt 3 / 3 + m) :
    ((triB2 m).map Complex.ofRealHom).charpoly =
      (Polynomial.X - Polynomial.C (-(Complex.I * (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3)))) ^ 2 *
        (Polynomial.X -
          Polynomial.C (Complex.I * (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3))) ^ 2 := by
  rw [Matrix.charpoly_map, charpoly_triB2_real hm.le]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  change (Polynomial.X ^ 2 + Polynomial.C ((Real.sqrt 3 / 3 + m : ℝ) : ℂ)) ^ 2 = _
  have hr2R : (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3) ^ 2 = Real.sqrt 3 / 3 + m :=
    sq_sqrt_three_sqrt3_add_nine_div_three hm.le
  set r : ℂ := ((Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3 : ℝ) : ℂ)
  have hr2 : r ^ 2 = ((Real.sqrt 3 / 3 + m : ℝ) : ℂ) := by
    dsimp [r]; exact_mod_cast hr2R
  have hfac : Polynomial.X ^ 2 + Polynomial.C ((Real.sqrt 3 / 3 + m : ℝ) : ℂ) =
      (Polynomial.X - Polynomial.C (-(Complex.I * r))) *
        (Polynomial.X - Polynomial.C (Complex.I * r)) := by
    have hI2 : (Complex.I * r) ^ 2 = -((Real.sqrt 3 / 3 + m : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, hr2]; ring
    have h1 : (Polynomial.X - Polynomial.C (-(Complex.I * r))) *
        (Polynomial.X - Polynomial.C (Complex.I * r)) =
        Polynomial.X ^ 2 - Polynomial.C ((Complex.I * r) ^ 2) := by
      simp only [map_neg, map_pow]; ring
    rw [h1, hI2, map_neg, sub_neg_eq_add]
  rw [hfac, mul_pow]
  dsimp [r]
  push_cast
  rfl

/-- Specialized complex characteristic polynomial of `triB2 m` for $m > 0$. -/
theorem charpoly_triB2_complex_pos {m : ℝ} (hm : 0 < m) :
    ((triB2 m).map Complex.ofRealHom).charpoly =
      (Polynomial.X - Polynomial.C (-(Complex.I * (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3)))) ^ 2 *
        (Polynomial.X - Polynomial.C (Complex.I * (Real.sqrt (3 * Real.sqrt 3 + 9 * m) / 3))) ^ 2 :=
  charpoly_triB2_complex (by linarith [sqrt3_pos'])

end Papers.arxiv_2106_06346
