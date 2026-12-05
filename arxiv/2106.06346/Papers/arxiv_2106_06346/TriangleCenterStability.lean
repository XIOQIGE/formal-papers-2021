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
public import Papers.arxiv_2106_06346.TriangleCenterStabilityBlocks

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Complementary $8 \times 8$ Reduction and Full $16 \times 16$ Block Factorization

This module completes the local linear stability analysis of the equilateral triangle plus
center relative equilibrium from Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body problem via
group representations* (`arXiv:2106.06346`, §4.1), in Lean under standard Lean axioms, building on
`Papers.«arxiv-2106.06346».TriangleCenterStabilityBlocks`.

## Main declarations

- `triModeU2`, `triD3ComplSubspace`, `exists_eigenspace_triPotEig4_blockJ8_not_mem`,
  `eigenspace_triPotEig4_sup_triPotEig5_blockJ8`,
  `invMassDiag8_mul_H3_u2_not_mem_eigenspace_sup`: $J_4$-mixing between the $\lambda_4$ and
  $\lambda_5$ eigenspaces, $J_4$-invariance of the unweighted 4D eigenspace sum outside the
  coincidence loci, and the $m = 2$ counterexample showing non-invariance under $M^{-1} H_3(m)$.
- `triStabBasis8`, `triStabBasis8Inv`, `triStabBasis8_mul_inv`, `triMassPotReduced4`,
  `triReducedB8`, `triStabBasis16`, `triStabBasis16Inv`,
  `triStabBasis16_conj_linearizedRotatingMatrix16`,
  `charpoly_linearizedRotatingMatrix16_triangleCenter`: the sharp $16 \times 16$ block reduction
  of `linearizedRotatingMatrix16` valid for every $m > 0$.

## Source correspondence

From `main_rev.tex` (`arXiv:2106.06346`, §4.1, lines 1236–1242):
- $J_4$-mixing on the $\lambda_4, \lambda_5$ eigenspaces and $8 \times 8$ complementary system:
  `exists_eigenspace_triPotEig4_blockJ8_not_mem`, `eigenspace_triPotEig4_sup_triPotEig5_blockJ8`,
  `invMassDiag8_mul_H3_u2_not_mem_eigenspace_sup`, `triStabBasis8`, `triReducedB8`,
  `triStabBasis16_conj_linearizedRotatingMatrix16`,
  `charpoly_linearizedRotatingMatrix16_triangleCenter`.

## Formalization notes

In §4.1 of `arXiv:2106.06346` (`main_rev.tex`, lines 1236–1241), the text writes that the
4-dimensional Euclidean sum of the $\lambda_4$ and $\lambda_5$ eigenspaces of $H_3(m)$ determines a
decoupled $8 \times 8$ first-order linear system. Because the rotating second-order equation
involves $M^{-1} H_3(m)$ where $M = \mathrm{diag}(1,1,1,1,1,1,m,m)$, for $m \ne 1$ the unweighted
$H_3(m)$-eigenspace sum is not invariant under $M^{-1} H_3(m)$ (counterexample at $m = 2$ in
`invMassDiag8_mul_H3_u2_not_mem_eigenspace_sup`); the genuinely $M^{-1} H_3(m)$- and
$J_4$-invariant complementary $4$-dimensional subspace is the mass-weighted zero-momentum-center
$\mathscr{D}_3$ subspace spanned by the last four columns of `triStabBasis8 m`, giving the exact
$16 \times 16$ block decomposition `charpoly_linearizedRotatingMatrix16_triangleCenter` for every
$m > 0$.
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators InnerProductSpace Matrix Polynomial

/-! ### Private square-root and index-equivalence helpers -/

private lemma sqrt3_pos'' : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt3_ne_zero'' : Real.sqrt 3 ≠ 0 := sqrt3_pos''.ne'
private lemma sq_sqrt3'' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma mul_self_sqrt3'' : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)
private lemma inv_sqrt3'' : (Real.sqrt 3)⁻¹ = Real.sqrt 3 * (1 / 3) :=
  mul_left_cancel₀ sqrt3_ne_zero'' <| by
    rw [mul_inv_cancel₀ sqrt3_ne_zero'', ← mul_assoc, mul_self_sqrt3'']; norm_num
private lemma cube_sqrt3'' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  linear_combination Real.sqrt 3 * sq_sqrt3''
private lemma fourth_sqrt3'' : Real.sqrt 3 ^ 4 = 9 := by
  linear_combination (Real.sqrt 3 ^ 2 + 3) * sq_sqrt3''

private lemma e22_symm_eq' (k : Fin 4) :
    (finSumFinEquiv (m := 2) (n := 2)).symm k =
      if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩ := by
  fin_cases k <;> rfl

private lemma e44_symm_eq' (k : Fin 8) :
    (finSumFinEquiv (m := 4) (n := 4)).symm k =
      if h : k.1 < 4 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 4, by omega⟩ := by
  fin_cases k <;> rfl

private lemma reindex_mul_reindex {α l m n p q r : Type*}
    [Fintype m] [Fintype q] [AddCommMonoid α] [Mul α]
    (e₁ : l ≃ p) (e₂ : m ≃ q) (e₃ : n ≃ r)
    (M : Matrix l m α) (N : Matrix m n α) :
    Matrix.reindex e₁ e₂ M * Matrix.reindex e₂ e₃ N = Matrix.reindex e₁ e₃ (M * N) := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-! ### 2. $J_4$-mixing on $\lambda_4, \lambda_5$, mass-weighting counterexample, and 16D block
reduction -/

/-- The unit vector $u_2 = \frac{1}{\sqrt{3}}(1, 0, -1/2, -\sqrt{3}/2, -1/2, \sqrt{3}/2, 0, 0)$
orthogonal to `triModeV1..V4`. -/
noncomputable def triModeU2 : Fin 8 → ℝ :=
  (Real.sqrt 3)⁻¹ • ![1, 0, -1 / 2, -Real.sqrt 3 / 2, -1 / 2, Real.sqrt 3 / 2, 0, 0]
/-- Definitional equality for `triModeU2`. -/
lemma triModeU2_def :
    triModeU2 =
      (Real.sqrt 3)⁻¹ • ![1, 0, -1 / 2, -Real.sqrt 3 / 2, -1 / 2, Real.sqrt 3 / 2, 0, 0] := by rfl

private noncomputable def negJ8TriModeU2 : Fin 8 → ℝ := -blockJ8 *ᵥ triModeU2

private lemma negJ8TriModeU2_eq :
    negJ8TriModeU2 =
      (Real.sqrt 3)⁻¹ • ![0, 1, Real.sqrt 3 / 2, -1 / 2, -Real.sqrt 3 / 2, -1 / 2, 0, 0] := by
  rw [negJ8TriModeU2, triModeU2_def]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, blockJ8_def] <;> ring

private noncomputable def triModeW1 : Fin 8 → ℝ := ![1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / 2, 0]
private noncomputable def triModeW2 : Fin 8 → ℝ := ![0, 1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / 2]

private lemma H3_mulVec_uw (m a b : ℝ) :
    H3 m *ᵥ (a • triModeU2 + b • triModeW1) =
      (a * (Real.sqrt 3 / 6 + m / 2) + b * (3 * Real.sqrt 3 * m)) • triModeU2 +
        (a * (Real.sqrt 3 * m) + b * (2 * m)) • triModeW1 := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [H3_def, triModeU2_def, triModeW1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_eight, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, inv_sqrt3'',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals ring_nf
  all_goals repeat first | rw [cube_sqrt3''] | rw [sq_sqrt3'']
  all_goals ring

private lemma H3_mulVec_triModeU2 (m : ℝ) :
    H3 m *ᵥ triModeU2 =
      (Real.sqrt 3 / 6 + m / 2) • triModeU2 + (Real.sqrt 3 * m) • triModeW1 := by
  simpa using H3_mulVec_uw m 1 0

private lemma H3_mulVec_triModeW1 (m : ℝ) :
    H3 m *ᵥ triModeW1 = (3 * Real.sqrt 3 * m) • triModeU2 + (2 * m) • triModeW1 := by
  simpa using H3_mulVec_uw m 0 1

private lemma H3_mulVec_vw (m a b : ℝ) :
    H3 m *ᵥ (a • negJ8TriModeU2 + b • triModeW2) =
      (a * (Real.sqrt 3 / 6 + m / 2) - b * (3 * Real.sqrt 3 * m)) • negJ8TriModeU2 +
        (-a * (Real.sqrt 3 * m) + b * (2 * m)) • triModeW2 := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [H3_def, negJ8TriModeU2_eq, triModeW2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_eight, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, inv_sqrt3'',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals ring_nf
  all_goals repeat first | rw [cube_sqrt3''] | rw [sq_sqrt3'']
  all_goals ring

private lemma H3_mulVec_neg_J8_triModeU2 (m : ℝ) :
    H3 m *ᵥ (-blockJ8 *ᵥ triModeU2) =
      (Real.sqrt 3 / 6 + m / 2) • (-blockJ8 *ᵥ triModeU2) - (Real.sqrt 3 * m) • triModeW2 := by
  change H3 m *ᵥ negJ8TriModeU2 =
    (Real.sqrt 3 / 6 + m / 2) • negJ8TriModeU2 - (Real.sqrt 3 * m) • triModeW2
  simpa [sub_eq_add_neg, neg_smul] using H3_mulVec_vw m 1 0

private lemma H3_mulVec_triModeW2 (m : ℝ) :
    H3 m *ᵥ triModeW2 = -(3 * Real.sqrt 3 * m) • (-blockJ8 *ᵥ triModeU2) + (2 * m) • triModeW2 := by
  change H3 m *ᵥ triModeW2 = -(3 * Real.sqrt 3 * m) • negJ8TriModeU2 + (2 * m) • triModeW2
  simpa [neg_smul] using H3_mulVec_vw m 0 1

private lemma eig_quad_all (m : ℝ) :
    ((triPotEig4 m - (Real.sqrt 3 / 6 + m / 2)) * (triPotEig4 m - 2 * m) = 9 * m ^ 2) ∧
      ((triPotEig5 m - (Real.sqrt 3 / 6 + m / 2)) * (triPotEig5 m - 2 * m) = 9 * m ^ 2) := by
  have hsum := triPotEig4_add_triPotEig5 m
  have hprod := triPotEig4_mul_triPotEig5 m
  refine ⟨?_, ?_⟩
  · have h4 : triPotEig4 m ^ 2 - (Real.sqrt 3 / 6 + 5 * m / 2) * triPotEig4 m +
        (Real.sqrt 3 * m / 3 - 8 * m ^ 2) = 0 := by
      linear_combination triPotEig4 m * hsum - hprod
    linear_combination h4
  · have h5 : triPotEig5 m ^ 2 - (Real.sqrt 3 / 6 + 5 * m / 2) * triPotEig5 m +
        (Real.sqrt 3 * m / 3 - 8 * m ^ 2) = 0 := by
      linear_combination triPotEig5 m * hsum - hprod
    linear_combination h5

private lemma triPotEig4_eigvec (m : ℝ) :
    (3 * Real.sqrt 3 * m) • triModeU2 + (triPotEig4 m - (Real.sqrt 3 / 6 + m / 2)) • triModeW1 ∈
      Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) := by
  rw [Module.End.mem_eigenspace_iff]
  change H3 m *ᵥ _ = triPotEig4 m • _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    H3_mulVec_triModeU2, H3_mulVec_triModeW1]
  have hq := (eig_quad_all m).1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hB : (3 * Real.sqrt 3 * m) * (Real.sqrt 3 * m) +
      (triPotEig4 m - (Real.sqrt 3 / 6 + m / 2)) * (2 * m) =
      triPotEig4 m * (triPotEig4 m - (Real.sqrt 3 / 6 + m / 2)) := by
    have h9 : (3 * Real.sqrt 3 * m) * (Real.sqrt 3 * m) = 9 * m ^ 2 := by
      ring_nf; rw [sq_sqrt3'']; ring
    rw [h9]; linear_combination -hq
  linear_combination triModeW1 i * hB

/-- For every $m > 0$, `blockJ8` maps a $\lambda_4$-eigenvector of $H_3(m)$ outside the
$\lambda_4$-eigenspace, showing that $J_4$ mixes the $\lambda_4$ and $\lambda_5$ eigenspaces. -/
theorem exists_eigenspace_triPotEig4_blockJ8_not_mem {m : ℝ} (hm : 0 < m) :
    ∃ v ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m),
      blockJ8 *ᵥ v ∉ Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) := by
  let v := (3 * Real.sqrt 3 * m) • triModeU2 +
    (triPotEig4 m - (Real.sqrt 3 / 6 + m / 2)) • triModeW1
  refine ⟨v, triPotEig4_eigvec m, fun hv ↦ ?_⟩
  rw [Module.End.mem_eigenspace_iff] at hv
  change H3 m *ᵥ (blockJ8 *ᵥ v) = triPotEig4 m • (blockJ8 *ᵥ v) at hv
  have hJu2 : blockJ8 *ᵥ triModeU2 = -(-blockJ8 *ᵥ triModeU2) := by
    rw [Matrix.neg_mulVec, neg_neg]
  have hJw1 : blockJ8 *ᵥ triModeW1 = -triModeW2 := by
    ext i; fin_cases i <;> simp [blockJ8_def, triModeW1, triModeW2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight]
  have hJv : blockJ8 *ᵥ v =
      -(3 * Real.sqrt 3 * m) • (-blockJ8 *ᵥ triModeU2) -
        (triPotEig4 m - (Real.sqrt 3 / 6 + m / 2)) • triModeW2 := by
    dsimp only [v]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hJu2, hJw1]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  rw [hJv, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    H3_mulVec_neg_J8_triModeU2, H3_mulVec_triModeW2] at hv
  have hcoord := congrFun hv 7
  have hu7 : (-blockJ8 *ᵥ triModeU2) 7 = 0 := by
    change negJ8TriModeU2 7 = 0; simp [negJ8TriModeU2_eq]
  have hw7 : triModeW2 7 = -3 / 2 := by simp [triModeW2]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu7, hw7, mul_zero,
    zero_sub] at hcoord
  have h9 : (3 * Real.sqrt 3 * m) * (Real.sqrt 3 * m) = 9 * m ^ 2 := by
    ring_nf; rw [sq_sqrt3'']; ring
  have hq := (eig_quad_all m).1
  have h18 : 18 * m ^ 2 = 0 := by
    linear_combination (-2 / 3 : ℝ) * hcoord - hq - h9
  nlinarith [sq_pos_of_pos hm]

/-- Four-dimensional Euclidean subspace $\mathrm{span}(u_2, -J_4 u_2, w_1, w_2)$ orthogonal to
the $\mathscr{D}_1 \oplus \mathscr{D}_2$ modes and translations, matching the $\lambda_4(m)$ and
$\lambda_5(m)$ eigenspace sum outside the eigenvalue coincidence loci. -/
noncomputable def triD3ComplSubspace : Submodule ℝ (Fin 8 → ℝ) :=
  Submodule.span ℝ
    {triModeU2, -blockJ8 *ᵥ triModeU2,
      (![1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / 2, 0] : Fin 8 → ℝ),
      ![0, 1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / 2]}

private lemma triD3ComplSubspace_eq_span :
    triD3ComplSubspace =
      Submodule.span ℝ {triModeU2, -blockJ8 *ᵥ triModeU2, triModeW1, triModeW2} := rfl

private lemma ortho_v14_u2w12 :
    dotProduct triModeV1 triModeU2 = 0 ∧ dotProduct triModeV1 (-blockJ8 *ᵥ triModeU2) = 0 ∧
      dotProduct triModeV1 triModeW1 = 0 ∧ dotProduct triModeV1 triModeW2 = 0 ∧
      dotProduct triModeV2 triModeU2 = 0 ∧ dotProduct triModeV2 (-blockJ8 *ᵥ triModeU2) = 0 ∧
      dotProduct triModeV2 triModeW1 = 0 ∧ dotProduct triModeV2 triModeW2 = 0 ∧
      dotProduct triModeV3 triModeU2 = 0 ∧ dotProduct triModeV3 (-blockJ8 *ᵥ triModeU2) = 0 ∧
      dotProduct triModeV3 triModeW1 = 0 ∧ dotProduct triModeV3 triModeW2 = 0 ∧
      dotProduct triModeV4 triModeU2 = 0 ∧ dotProduct triModeV4 (-blockJ8 *ᵥ triModeU2) = 0 ∧
      dotProduct triModeV4 triModeW1 = 0 ∧ dotProduct triModeV4 triModeW2 = 0 := by
  change dotProduct triModeV1 triModeU2 = 0 ∧ dotProduct triModeV1 negJ8TriModeU2 = 0 ∧
      dotProduct triModeV1 triModeW1 = 0 ∧ dotProduct triModeV1 triModeW2 = 0 ∧
      dotProduct triModeV2 triModeU2 = 0 ∧ dotProduct triModeV2 negJ8TriModeU2 = 0 ∧
      dotProduct triModeV2 triModeW1 = 0 ∧ dotProduct triModeV2 triModeW2 = 0 ∧
      dotProduct triModeV3 triModeU2 = 0 ∧ dotProduct triModeV3 negJ8TriModeU2 = 0 ∧
      dotProduct triModeV3 triModeW1 = 0 ∧ dotProduct triModeV3 triModeW2 = 0 ∧
      dotProduct triModeV4 triModeU2 = 0 ∧ dotProduct triModeV4 negJ8TriModeU2 = 0 ∧
      dotProduct triModeV4 triModeW1 = 0 ∧ dotProduct triModeV4 triModeW2 = 0
  simp_rw [dotProduct, Fin.sum_univ_eight, triModeV1_def, triModeV2_eq,
    triModeV3_def, triModeV4_eq, triModeU2_def, negJ8TriModeU2_eq, triModeW1, triModeW2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Pi.smul_apply, smul_eq_mul, inv_sqrt3'', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  all_goals ring_nf
  all_goals repeat first | rw [fourth_sqrt3''] | rw [sq_sqrt3'']
  all_goals ring

private lemma triD3Compl_decomp_lo (v : Fin 8 → ℝ) (k : Fin 8)
    (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) :
    v k = (dotProduct v triModeV1 • triModeV1 + dotProduct v triModeV2 • triModeV2 +
      dotProduct v triModeV3 • triModeV3 + dotProduct v triModeV4 • triModeV4 +
      dotProduct v triModeU2 • triModeU2 +
      dotProduct v negJ8TriModeU2 • negJ8TriModeU2 +
      ((1 / 3 : ℝ) * dotProduct v triModeW1) • triModeW1 +
      ((1 / 3 : ℝ) * dotProduct v triModeW2) • triModeW2) k := by
  rcases hk with rfl | rfl | rfl | rfl
  all_goals simp only [dotProduct, Fin.sum_univ_eight, triModeV1_def, triModeV2_eq, triModeV3_def,
    triModeV4_eq, triModeU2_def, negJ8TriModeU2_eq, triModeW1, triModeW2, inv_sqrt3'',
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  all_goals ring_nf
  all_goals repeat first | rw [fourth_sqrt3''] | rw [sq_sqrt3'']
  all_goals ring

private lemma triD3Compl_decomp_hi (v : Fin 8 → ℝ) (k : Fin 8)
    (hk : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) :
    v k = (dotProduct v triModeV1 • triModeV1 + dotProduct v triModeV2 • triModeV2 +
      dotProduct v triModeV3 • triModeV3 + dotProduct v triModeV4 • triModeV4 +
      dotProduct v triModeU2 • triModeU2 +
      dotProduct v negJ8TriModeU2 • negJ8TriModeU2 +
      ((1 / 3 : ℝ) * dotProduct v triModeW1) • triModeW1 +
      ((1 / 3 : ℝ) * dotProduct v triModeW2) • triModeW2) k := by
  rcases hk with rfl | rfl | rfl | rfl
  all_goals simp only [dotProduct, Fin.sum_univ_eight, triModeV1_def, triModeV2_eq, triModeV3_def,
    triModeV4_eq, triModeU2_def, negJ8TriModeU2_eq, triModeW1, triModeW2, inv_sqrt3'',
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  all_goals ring_nf
  all_goals repeat first | rw [fourth_sqrt3''] | rw [sq_sqrt3'']
  all_goals ring

private lemma triD3Compl_decomp (v : Fin 8 → ℝ) :
    v = dotProduct v triModeV1 • triModeV1 + dotProduct v triModeV2 • triModeV2 +
      dotProduct v triModeV3 • triModeV3 + dotProduct v triModeV4 • triModeV4 +
      dotProduct v triModeU2 • triModeU2 +
      dotProduct v (-blockJ8 *ᵥ triModeU2) • (-blockJ8 *ᵥ triModeU2) +
      ((1 / 3 : ℝ) * dotProduct v triModeW1) • triModeW1 +
      ((1 / 3 : ℝ) * dotProduct v triModeW2) • triModeW2 := by
  change v = dotProduct v triModeV1 • triModeV1 + dotProduct v triModeV2 • triModeV2 +
      dotProduct v triModeV3 • triModeV3 + dotProduct v triModeV4 • triModeV4 +
      dotProduct v triModeU2 • triModeU2 +
      dotProduct v negJ8TriModeU2 • negJ8TriModeU2 +
      ((1 / 3 : ℝ) * dotProduct v triModeW1) • triModeW1 +
      ((1 / 3 : ℝ) * dotProduct v triModeW2) • triModeW2
  ext i
  by_cases hi : i.1 < 4
  · have hk : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp at hi ⊢
    exact triD3Compl_decomp_lo v i hk
  · have hk : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by fin_cases i <;> simp at hi ⊢
    exact triD3Compl_decomp_hi v i hk

private lemma dotProduct_H3_symm (m : ℝ) (u v : Fin 8 → ℝ) :
    dotProduct (H3 m *ᵥ u) v = dotProduct u (H3 m *ᵥ v) := by
  conv_rhs => rw [← (H3_isSymm m).eq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma eig_ortho_of_ne {m lam mu : ℝ} {v w : Fin 8 → ℝ}
    (hv : H3 m *ᵥ v = lam • v) (hw : H3 m *ᵥ w = mu • w) (hne : lam ≠ mu) :
    dotProduct v w = 0 := by
  have hdot : lam * dotProduct v w = mu * dotProduct v w := by
    calc
      lam * dotProduct v w = dotProduct (lam • v) w := by rw [smul_dotProduct, smul_eq_mul]
      _ = dotProduct (H3 m *ᵥ v) w := by rw [hv]
      _ = dotProduct v (H3 m *ᵥ w) := dotProduct_H3_symm m v w
      _ = mu * dotProduct v w := by rw [hw, dotProduct_smul, smul_eq_mul]
  have hsub : (lam - mu) * dotProduct v w = 0 := by linear_combination hdot
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma eigenspace_sup_eq_triD3Compl {m : ℝ} (h14 : triPotEig1 m ≠ triPotEig4 m)
    (h15 : triPotEig1 m ≠ triPotEig5 m) (h24 : triPotEig2 m ≠ triPotEig4 m)
    (h25 : triPotEig2 m ≠ triPotEig5 m) (h04 : (0 : ℝ) ≠ triPotEig4 m)
    (h05 : (0 : ℝ) ≠ triPotEig5 m) :
    Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) ⊔
        Module.End.eigenspace (H3 m).mulVecLin (triPotEig5 m) =
      triD3ComplSubspace := by
  rw [triD3ComplSubspace_eq_span]
  obtain ⟨hv1, hv2, hv3, hv4, _⟩ := H3_and_blockJ8_on_triModes m
  have hv3' : H3 m *ᵥ triModeV3 = (0 : ℝ) • triModeV3 := by simpa using hv3
  have hv4' : H3 m *ᵥ triModeV4 = (0 : ℝ) • triModeV4 := by simpa using hv4
  apply le_antisymm
  · refine sup_le ?_ ?_ <;> intro v hv
    all_goals
      rw [Module.End.mem_eigenspace_iff] at hv
      have hd1 := eig_ortho_of_ne hv hv1 (by first | exact h14.symm | exact h15.symm)
      have hd2 := eig_ortho_of_ne hv hv2 (by first | exact h24.symm | exact h25.symm)
      have hd3 := eig_ortho_of_ne hv hv3' (by first | exact h04.symm | exact h05.symm)
      have hd4 := eig_ortho_of_ne hv hv4' (by first | exact h04.symm | exact h05.symm)
      rw [triD3Compl_decomp v, hd1, hd2, hd3, hd4]
      simp only [zero_smul, add_zero, zero_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · have h_mem_u2 : ∀ (x y : Fin 8 → ℝ),
        (H3 m *ᵥ x = (Real.sqrt 3 / 6 + m / 2) • x + (Real.sqrt 3 * m) • y) →
        (H3 m *ᵥ y = (3 * Real.sqrt 3 * m) • x + (2 * m) • y) →
        x ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) ⊔
            Module.End.eigenspace (H3 m).mulVecLin (triPotEig5 m) ∧
          y ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) ⊔
            Module.End.eigenspace (H3 m).mulVecLin (triPotEig5 m) := by
      intro x y hHx hHy
      have hd' : triPotEig4 m - triPotEig5 m ≠ 0 := sub_ne_zero.mpr (by
        rw [triPotEig4_def, triPotEig5_def]
        have hs := Real.sqrt_pos.mpr (triPotDiscr_pos m)
        linarith)
      have hquad := eig_quad_all m
      have h4 : ∀ c a b : ℝ,
          (a * (Real.sqrt 3 / 6 + m / 2) + b * (3 * Real.sqrt 3 * m) = c * a) →
          (a * (Real.sqrt 3 * m) + b * (2 * m) = c * b) →
          a • x + b • y ∈ Module.End.eigenspace (H3 m).mulVecLin c := by
        intro c a b ha hb
        rw [Module.End.mem_eigenspace_iff]
        change H3 m *ᵥ (a • x + b • y) = c • (a • x + b • y)
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hHx, hHy]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination x i * ha + y i * hb
      have h9sq : (3 * Real.sqrt 3 * m) * (Real.sqrt 3 * m) = 9 * m ^ 2 := by
        ring_nf; rw [sq_sqrt3'']; ring
      let e4x := (triPotEig4 m - 2 * m) • x + (Real.sqrt 3 * m) • y
      let e5x := (triPotEig5 m - 2 * m) • x + (Real.sqrt 3 * m) • y
      have he4x : e4x ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) :=
        h4 (triPotEig4 m) (triPotEig4 m - 2 * m) (Real.sqrt 3 * m)
          (by
            rw [mul_comm (Real.sqrt 3 * m) (3 * Real.sqrt 3 * m), h9sq]
            linear_combination -hquad.1)
          (by ring)
      have he5x : e5x ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig5 m) :=
        h4 (triPotEig5 m) (triPotEig5 m - 2 * m) (Real.sqrt 3 * m)
          (by
            rw [mul_comm (Real.sqrt 3 * m) (3 * Real.sqrt 3 * m), h9sq]
            linear_combination -hquad.2)
          (by ring)
      let e4y := (3 * Real.sqrt 3 * m) • x + (triPotEig4 m - (Real.sqrt 3 / 6 + m / 2)) • y
      let e5y := (3 * Real.sqrt 3 * m) • x + (triPotEig5 m - (Real.sqrt 3 / 6 + m / 2)) • y
      have he4y : e4y ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) :=
        h4 (triPotEig4 m) (3 * Real.sqrt 3 * m) (triPotEig4 m - (Real.sqrt 3 / 6 + m / 2))
          (by ring) (by rw [h9sq]; linear_combination -hquad.1)
      have he5y : e5y ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig5 m) :=
        h4 (triPotEig5 m) (3 * Real.sqrt 3 * m) (triPotEig5 m - (Real.sqrt 3 / 6 + m / 2))
          (by ring) (by rw [h9sq]; linear_combination -hquad.2)
      have hx_eq : x = (triPotEig4 m - triPotEig5 m)⁻¹ • (e4x - e5x) := by
        dsimp only [e4x, e5x]; ext i
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hd']; ring
      have hy_eq : y = (triPotEig4 m - triPotEig5 m)⁻¹ • (e4y - e5y) := by
        dsimp only [e4y, e5y]; ext i
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hd']; ring
      refine ⟨?_, ?_⟩
      · rw [hx_eq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.mem_sup_left he4x) (Submodule.mem_sup_right he5x))
      · rw [hy_eq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.mem_sup_left he4y) (Submodule.mem_sup_right he5y))
    have hp1 := h_mem_u2 triModeU2 triModeW1 (H3_mulVec_triModeU2 m) (H3_mulVec_triModeW1 m)
    have hp2 := h_mem_u2 (-blockJ8 *ᵥ triModeU2) (-triModeW2)
      (by rw [H3_mulVec_neg_J8_triModeU2]; ext i; simp [smul_neg, sub_eq_add_neg])
      (by rw [Matrix.mulVec_neg, H3_mulVec_triModeW2]; ext i; simp; ring)
    refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl | rfl | rfl)
    · exact hp1.1
    · exact hp2.1
    · exact hp1.2
    · have := Submodule.neg_mem _ hp2.2; rwa [neg_neg] at this

private lemma triD3ComplSubspace_blockJ8 {v : Fin 8 → ℝ} (hv : v ∈ triD3ComplSubspace) :
    blockJ8 *ᵥ v ∈ triD3ComplSubspace := by
  rw [triD3ComplSubspace_eq_span] at hv ⊢
  have hJu2 : blockJ8 *ᵥ triModeU2 = -(-blockJ8 *ᵥ triModeU2) := by
    rw [Matrix.neg_mulVec, neg_neg]
  have hJJu2 : blockJ8 *ᵥ (-blockJ8 *ᵥ triModeU2) = triModeU2 := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, blockJ8_mul_blockJ8,
      Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  have hJw1 : blockJ8 *ᵥ triModeW1 = -triModeW2 := by
    ext i; fin_cases i <;> simp [blockJ8_def, triModeW1, triModeW2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight]
  have hJw2 : blockJ8 *ᵥ triModeW2 = triModeW1 := by
    ext i; fin_cases i <;> simp [blockJ8_def, triModeW1, triModeW2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hJu2]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · rw [hJJu2]; exact Submodule.subset_span (by simp)
    · rw [hJw1]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · rw [hJw2]; exact Submodule.subset_span (by simp)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ ihx

private lemma eig_distinct_of_polys {m : ℝ}
    (hm : m ≠ Real.sqrt 3 / 24) (hm0 : m ≠ 0)
    (h145 : 1 + Real.sqrt 3 * m - 9 * m ^ 2 ≠ 0)
    (h245 : 1 + 4 * Real.sqrt 3 * m - 9 * m ^ 2 ≠ 0) :
    triPotEig1 m ≠ triPotEig4 m ∧ triPotEig1 m ≠ triPotEig5 m ∧
      triPotEig2 m ≠ triPotEig4 m ∧ triPotEig2 m ≠ triPotEig5 m ∧
      (0 : ℝ) ≠ triPotEig4 m ∧ (0 : ℝ) ≠ triPotEig5 m := by
  have hsum := triPotEig4_add_triPotEig5 m
  have hprod := triPotEig4_mul_triPotEig5 m
  have hQ : ∀ x : ℝ, (x = triPotEig4 m ∨ x = triPotEig5 m) →
      x ^ 2 - (Real.sqrt 3 / 6 + 5 * m / 2) * x + (Real.sqrt 3 * m / 3 - 8 * m ^ 2) = 0 := by
    rintro x (rfl | rfl)
    · linear_combination triPotEig4 m * hsum - hprod
    · linear_combination triPotEig5 m * hsum - hprod
  have h1 : triPotEig1 m ≠ triPotEig4 m ∧ triPotEig1 m ≠ triPotEig5 m := by
    have hp : (triPotEig1 m) ^ 2 - (Real.sqrt 3 / 6 + 5 * m / 2) * (triPotEig1 m) +
        (Real.sqrt 3 * m / 3 - 8 * m ^ 2) = 1 + Real.sqrt 3 * m - 9 * m ^ 2 := by
      rw [triPotEig1_def]; ring_nf; rw [sq_sqrt3'']; ring
    exact ⟨fun h ↦ h145 (hp ▸ hQ _ (Or.inl h)), fun h ↦ h145 (hp ▸ hQ _ (Or.inr h))⟩
  have h2 : triPotEig2 m ≠ triPotEig4 m ∧ triPotEig2 m ≠ triPotEig5 m := by
    have hp : 2 * ((triPotEig2 m) ^ 2 - (Real.sqrt 3 / 6 + 5 * m / 2) * (triPotEig2 m) +
        (Real.sqrt 3 * m / 3 - 8 * m ^ 2)) = 1 + 4 * Real.sqrt 3 * m - 9 * m ^ 2 := by
      rw [triPotEig2_def]; ring_nf; rw [sq_sqrt3'']; ring
    exact ⟨fun h ↦ h245 (by rw [← hp, hQ _ (Or.inl h), mul_zero]),
      fun h ↦ h245 (by rw [← hp, hQ _ (Or.inr h), mul_zero])⟩
  have h0 : (0 : ℝ) ≠ triPotEig4 m ∧ (0 : ℝ) ≠ triPotEig5 m := by
    have hne : Real.sqrt 3 * m / 3 - 8 * m ^ 2 ≠ 0 := by
      have hf : Real.sqrt 3 * m / 3 - 8 * m ^ 2 = 8 * m * (Real.sqrt 3 / 24 - m) := by ring
      rw [hf]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hm0) (sub_ne_zero.mpr hm.symm)
    exact ⟨fun h ↦ hne (by simpa using hQ 0 (Or.inl h)),
      fun h ↦ hne (by simpa using hQ 0 (Or.inr h))⟩
  exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2⟩

/-- Whenever $\lambda_4(m), \lambda_5(m)$ are disjoint from $\{0, \lambda_1(m), \lambda_2(m)\}$
(i.e. $m \notin \{0, \sqrt{3}/24\}$ and $1 + \sqrt{3} m - 9 m^2 \ne 0$,
$1 + 4\sqrt{3} m - 9 m^2 \ne 0$), the $4$-dimensional Euclidean sum of the $\lambda_4$ and
$\lambda_5$ eigenspaces of $H_3(m)$ equals `triD3ComplSubspace` and is invariant under
`blockJ8`. -/
theorem eigenspace_triPotEig4_sup_triPotEig5_blockJ8 {m : ℝ}
    (hm : m ≠ Real.sqrt 3 / 24) (hm0 : m ≠ 0)
    (h145 : 1 + Real.sqrt 3 * m - 9 * m ^ 2 ≠ 0)
    (h245 : 1 + 4 * Real.sqrt 3 * m - 9 * m ^ 2 ≠ 0) :
    (Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) ⊔
        Module.End.eigenspace (H3 m).mulVecLin (triPotEig5 m) = triD3ComplSubspace) ∧
      ∀ v ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) ⊔
          Module.End.eigenspace (H3 m).mulVecLin (triPotEig5 m),
        blockJ8 *ᵥ v ∈ Module.End.eigenspace (H3 m).mulVecLin (triPotEig4 m) ⊔
          Module.End.eigenspace (H3 m).mulVecLin (triPotEig5 m) := by
  obtain ⟨h14, h15, h24, h25, h04, h05⟩ := eig_distinct_of_polys hm hm0 h145 h245
  have heq := eigenspace_sup_eq_triD3Compl h14 h15 h24 h25 h04 h05
  refine ⟨heq, fun v hv ↦ ?_⟩
  rw [heq] at hv ⊢
  exact triD3ComplSubspace_blockJ8 hv

/-- Compiled-source discrepancy counterexample at $m = 2$: `triModeU2` lies in the unweighted
4-dimensional Euclidean sum of the $\lambda_4(2)$ and $\lambda_5(2)$ eigenspaces of `H3 2`
(orthogonal to `triModeV1..V4`), yet `(invMassDiag8 (triangleCenterMasses 2) * H3 2) *ᵥ triModeU2`
is not orthogonal to `triModeV3` and hence does not lie in that unweighted $H_3$-eigenspace
sum. -/
theorem invMassDiag8_mul_H3_u2_not_mem_eigenspace_sup :
    triModeU2 ∈
        Module.End.eigenspace (H3 2).mulVecLin (triPotEig4 2) ⊔
          Module.End.eigenspace (H3 2).mulVecLin (triPotEig5 2) ∧
      dotProduct ((invMassDiag8 (triangleCenterMasses 2) * H3 2) *ᵥ triModeU2) triModeV3 ≠ 0 ∧
      (invMassDiag8 (triangleCenterMasses 2) * H3 2) *ᵥ triModeU2 ∉
        Module.End.eigenspace (H3 2).mulVecLin (triPotEig4 2) ⊔
          Module.End.eigenspace (H3 2).mulVecLin (triPotEig5 2) := by
  have hs_lt : Real.sqrt 3 < 2 := by nlinarith [sq_sqrt3'', sqrt3_pos'']
  have hm2 : (2 : ℝ) ≠ Real.sqrt 3 / 24 := by linarith
  have h145 : 1 + Real.sqrt 3 * (2 : ℝ) - 9 * (2 : ℝ) ^ 2 ≠ 0 := by linarith
  have h245 : 1 + 4 * Real.sqrt 3 * (2 : ℝ) - 9 * (2 : ℝ) ^ 2 ≠ 0 := by linarith
  obtain ⟨h14, h15, h24, h25, h04, h05⟩ := eig_distinct_of_polys hm2 (by norm_num) h145 h245
  have heq := eigenspace_sup_eq_triD3Compl h14 h15 h24 h25 h04 h05
  have hu2 : triModeU2 ∈ Module.End.eigenspace (H3 2).mulVecLin (triPotEig4 2) ⊔
      Module.End.eigenspace (H3 2).mulVecLin (triPotEig5 2) := by
    rw [heq]; exact Submodule.subset_span (by simp)
  have hdot : dotProduct ((invMassDiag8 (triangleCenterMasses 2) * H3 2) *ᵥ triModeU2)
      triModeV3 = 3 * Real.sqrt 3 / 4 := by
    rw [← Matrix.mulVec_mulVec, H3_mulVec_triModeU2]
    have hmw1 : invMassDiag8 (triangleCenterMasses 2) *ᵥ triModeW1 =
        ![1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / 4, 0] := by
      ext i; fin_cases i <;> simp [triModeW1]; ring
    have hmu2 : invMassDiag8 (triangleCenterMasses 2) *ᵥ triModeU2 = triModeU2 := by
      ext i; fin_cases i <;> simp [triModeU2_def]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hmu2, hmw1,
      add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hdot_w : dotProduct (![1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / 4, 0] : Fin 8 → ℝ) triModeV3 =
        3 / 8 := by
      simp [dotProduct, Fin.sum_univ_eight, triModeV3_def]; norm_num
    have hu2v3 : dotProduct triModeU2 triModeV3 = 0 := by
      rw [dotProduct_comm]; exact ortho_v14_u2w12.2.2.2.2.2.2.2.2.1
    rw [hu2v3, hdot_w]; ring
  have hne : dotProduct ((invMassDiag8 (triangleCenterMasses 2) * H3 2) *ᵥ triModeU2)
      triModeV3 ≠ 0 := by
    rw [hdot]; exact div_ne_zero (mul_ne_zero (by norm_num) sqrt3_ne_zero'') (by norm_num)
  have hperp : ∀ w ∈ triD3ComplSubspace, dotProduct w triModeV3 = 0 := by
    intro w hw
    rw [triD3ComplSubspace_eq_span] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · rw [dotProduct_comm]; exact ortho_v14_u2w12.2.2.2.2.2.2.2.2.1
      · rw [dotProduct_comm]; exact ortho_v14_u2w12.2.2.2.2.2.2.2.2.2.1
      · rw [dotProduct_comm]; exact ortho_v14_u2w12.2.2.2.2.2.2.2.2.2.2.1
      · rw [dotProduct_comm]; exact ortho_v14_u2w12.2.2.2.2.2.2.2.2.2.2.2.1
    | zero => exact zero_dotProduct triModeV3
    | add x y _ _ ihx ihy => rw [add_dotProduct, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [smul_dotProduct, smul_eq_mul, ihx, mul_zero]
  refine ⟨hu2, hne, fun hmem ↦ hne ?_⟩
  rw [heq] at hmem
  exact hperp _ hmem

/-- Sharp $8 \times 8$ change-of-basis matrix `triStabBasis8 m` whose columns are
`triModeV1`, `triModeV2`, `triModeV3`, `triModeV4`, `triModeU2`, `-blockJ8 *ᵥ triModeU2`,
`![m, 0, m, 0, m, 0, -3, 0]`, and `![0, m, 0, m, 0, m, 0, -3]`. -/
noncomputable def triStabBasis8 (m : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (Matrix.of
    ![triModeV1, triModeV2, triModeV3, triModeV4, triModeU2, -blockJ8 *ᵥ triModeU2,
      ![m, 0, m, 0, m, 0, -3, 0], ![0, m, 0, m, 0, m, 0, -3]])ᵀ

/-- Definitional equality for `triStabBasis8`. -/
lemma triStabBasis8_def (m : ℝ) :
    triStabBasis8 m = (Matrix.of
      ![triModeV1, triModeV2, triModeV3, triModeV4, triModeU2, -blockJ8 *ᵥ triModeU2,
        ![m, 0, m, 0, m, 0, -3, 0], ![0, m, 0, m, 0, m, 0, -3]])ᵀ := by rfl

/-- Explicit inverse `triStabBasis8Inv m` of `triStabBasis8 m` for $m \ne -3$. -/
noncomputable def triStabBasis8Inv (m : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (m + 3)⁻¹ • Matrix.of
    ![(m + 3) • triModeV1,
      (m + 3) • triModeV2,
      ![2, 0, 2, 0, 2, 0, 2 * m, 0],
      ![0, 2, 0, 2, 0, 2, 0, 2 * m],
      (m + 3) • triModeU2,
      (m + 3) • (-blockJ8 *ᵥ triModeU2),
      ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0, -1, 0],
      ![0, 1 / 3, 0, 1 / 3, 0, 1 / 3, 0, -1]]

private lemma triStabBasis8_col (m : ℝ) (k : Fin 8) :
    triStabBasis8 m *ᵥ Pi.single k 1 =
      ![triModeV1, triModeV2, triModeV3, triModeV4, triModeU2, negJ8TriModeU2,
        ![m, 0, m, 0, m, 0, -3, 0], ![0, m, 0, m, 0, m, 0, -3]] k := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [triStabBasis8_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, negJ8TriModeU2]

private lemma triStabBasis8_col4 (m : ℝ) : triStabBasis8 m *ᵥ Pi.single 4 1 = triModeU2 := by
  rw [triStabBasis8_col]; rfl
private lemma triStabBasis8_col5 (m : ℝ) : triStabBasis8 m *ᵥ Pi.single 5 1 = negJ8TriModeU2 := by
  rw [triStabBasis8_col]; rfl
private lemma triStabBasis8_col6 (m : ℝ) :
    triStabBasis8 m *ᵥ Pi.single 6 1 = ![m, 0, m, 0, m, 0, -3, 0] := by
  rw [triStabBasis8_col]; rfl
private lemma triStabBasis8_col7 (m : ℝ) :
    triStabBasis8 m *ᵥ Pi.single 7 1 = ![0, m, 0, m, 0, m, 0, -3] := by
  rw [triStabBasis8_col]; rfl

private noncomputable def triBasisInvRow (m : ℝ) : Fin 8 → (Fin 8 → ℝ)
  | 0 => (m + 3) • triModeV1
  | 1 => (m + 3) • triModeV2
  | 2 => ![2, 0, 2, 0, 2, 0, 2 * m, 0]
  | 3 => ![0, 2, 0, 2, 0, 2, 0, 2 * m]
  | 4 => (m + 3) • triModeU2
  | 5 => (m + 3) • negJ8TriModeU2
  | 6 => ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0, -1, 0]
  | 7 => ![0, 1 / 3, 0, 1 / 3, 0, 1 / 3, 0, -1]

private noncomputable def triBasisCol (m : ℝ) : Fin 8 → (Fin 8 → ℝ)
  | 0 => triModeV1
  | 1 => triModeV2
  | 2 => triModeV3
  | 3 => triModeV4
  | 4 => triModeU2
  | 5 => negJ8TriModeU2
  | 6 => ![m, 0, m, 0, m, 0, -3, 0]
  | 7 => ![0, m, 0, m, 0, m, 0, -3]

private lemma hdot_row_aux (m : ℝ) (r : Fin 8)
    (h : ∀ j : Fin 8, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) →
      dotProduct (triBasisInvRow m r) (triBasisCol m j) = if r = j then m + 3 else 0)
    (j : Fin 8) :
    dotProduct (triBasisInvRow m r) (triBasisCol m j) = if r = j then m + 3 else 0 :=
  h j (by fin_cases j <;> simp)

private lemma hdot_rows03 (m : ℝ) (r : Fin 8) (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3)
    (j : Fin 8) :
    dotProduct (triBasisInvRow m r) (triBasisCol m j) = if r = j then m + 3 else 0 :=
  hdot_row_aux m r (fun j hj ↦ by
    rcases hr with rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [triBasisInvRow, triBasisCol, dotProduct, Fin.sum_univ_eight,
      triModeV1_def, triModeV2_eq, triModeV3_def, triModeV4_eq, triModeU2_def, negJ8TriModeU2_eq,
      inv_sqrt3'', Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    all_goals ring_nf
    all_goals repeat first | rw [fourth_sqrt3''] | rw [sq_sqrt3'']
    all_goals ring) j

private lemma hdot_rows47 (m : ℝ) (r : Fin 8) (hr : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7)
    (j : Fin 8) :
    dotProduct (triBasisInvRow m r) (triBasisCol m j) = if r = j then m + 3 else 0 :=
  hdot_row_aux m r (fun j hj ↦ by
    rcases hr with rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [triBasisInvRow, triBasisCol, dotProduct, Fin.sum_univ_eight,
      triModeV1_def, triModeV2_eq, triModeV3_def, triModeV4_eq, triModeU2_def, negJ8TriModeU2_eq,
      inv_sqrt3'', Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    all_goals ring_nf
    all_goals repeat first | rw [fourth_sqrt3''] | rw [sq_sqrt3'']
    all_goals ring) j

private lemma triStabBasis8Inv_mulVec_single_check {m : ℝ} (hm : m + 3 ≠ 0) :
    triStabBasis8Inv m * triStabBasis8 m = 1 := by
  ext i j
  have hmul : (triStabBasis8Inv m * triStabBasis8 m) i j =
      (m + 3)⁻¹ * dotProduct (triBasisInvRow m i) (triBasisCol m j) := by
    have hrow : ∀ a : Fin 8,
        (![(m + 3) • triModeV1, (m + 3) • triModeV2, ![2, 0, 2, 0, 2, 0, 2 * m, 0],
          ![0, 2, 0, 2, 0, 2, 0, 2 * m], (m + 3) • triModeU2, (m + 3) • negJ8TriModeU2,
          ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0, -1, 0], ![0, 1 / 3, 0, 1 / 3, 0, 1 / 3, 0, -1]] a) =
        triBasisInvRow m a := fun a ↦ by fin_cases a <;> rfl
    have hcol : ∀ b : Fin 8,
        (![triModeV1, triModeV2, triModeV3, triModeV4, triModeU2, negJ8TriModeU2,
          ![m, 0, m, 0, m, 0, -3, 0], ![0, m, 0, m, 0, m, 0, -3]] b) =
        triBasisCol m b := fun b ↦ by fin_cases b <;> rfl
    rw [← hrow i, ← hcol j]
    simp only [triStabBasis8Inv, triStabBasis8_def, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.transpose_apply, smul_eq_mul, dotProduct]
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
    rfl
  rw [hmul]
  have hdot : dotProduct (triBasisInvRow m i) (triBasisCol m j) = if i = j then m + 3 else 0 := by
    by_cases hi : i.1 < 4
    · exact hdot_rows03 m i (by fin_cases i <;> simp at hi ⊢) j
    · exact hdot_rows47 m i (by fin_cases i <;> simp at hi ⊢) j
  rw [hdot]
  split_ifs with hij
  · simp [Matrix.one_apply, hij, inv_mul_cancel₀ hm]
  · simp [hij]

/-- Exact left and right inverse identities `triStabBasis8Inv m * triStabBasis8 m = 1` and
`triStabBasis8 m * triStabBasis8Inv m = 1` whenever $m + 3 \ne 0$ (in particular for all
$m > 0$). -/
theorem triStabBasis8_mul_inv {m : ℝ} (hm : m + 3 ≠ 0) :
    triStabBasis8Inv m * triStabBasis8 m = 1 ∧ triStabBasis8 m * triStabBasis8Inv m = 1 :=
  ⟨triStabBasis8Inv_mulVec_single_check hm,
    mul_eq_one_comm.mp (triStabBasis8Inv_mulVec_single_check hm)⟩

/-- Reduced $4 \times 4$ mass-weighted Hessian block `triMassPotReduced4 m` on the
$4$-dimensional zero-momentum-center $\mathscr{D}_3$ subspace spanned by the last four columns
of `triStabBasis8 m`. -/
noncomputable def triMassPotReduced4 (m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![Real.sqrt 3 / 6 + m / 2, 0, 3 * Real.sqrt 3 * m * (m + 3) / 2, 0],
      ![0, Real.sqrt 3 / 6 + m / 2, 0, -3 * Real.sqrt 3 * m * (m + 3) / 2],
      ![Real.sqrt 3 / 2, 0, (m + 3) / 2, 0],
      ![0, -Real.sqrt 3 / 2, 0, (m + 3) / 2]]

/-- Definitional equality for `triMassPotReduced4`. -/
lemma triMassPotReduced4_def (m : ℝ) :
    triMassPotReduced4 m = Matrix.of
      ![![Real.sqrt 3 / 6 + m / 2, 0, 3 * Real.sqrt 3 * m * (m + 3) / 2, 0],
        ![0, Real.sqrt 3 / 6 + m / 2, 0, -3 * Real.sqrt 3 * m * (m + 3) / 2],
        ![Real.sqrt 3 / 2, 0, (m + 3) / 2, 0],
        ![0, -Real.sqrt 3 / 2, 0, (m + 3) / 2]] := by rfl

/-- Explicit $8 \times 8$ first-order matrix `triReducedB8 m` on the $4$-dimensional
zero-momentum-center $\mathscr{D}_3$ phase-space block. -/
noncomputable def triReducedB8 (m : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℝ) 1
      ((triAngularVel m) ^ 2 • 1 + triMassPotReduced4 m)
      ((2 * triAngularVel m) •
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks planarJ 0 0 planarJ)))

/-- Definitional equality for `triReducedB8`. -/
lemma triReducedB8_def (m : ℝ) :
    triReducedB8 m = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℝ) 1
        ((triAngularVel m) ^ 2 • 1 + triMassPotReduced4 m)
        ((2 * triAngularVel m) •
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks planarJ 0 0 planarJ))) := by rfl

private noncomputable def triReducedDiag8 (m : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.reindex (finSumFinEquiv (m := 4) (n := 4)) (finSumFinEquiv (m := 4) (n := 4))
    (Matrix.fromBlocks
      (Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2))
        (Matrix.fromBlocks (triL1 m) 0 0 triL2))
      0 0 (triMassPotReduced4 m))

private lemma triReducedDiag8_mulVec_single (m : ℝ) (j : Fin 8) :
    triReducedDiag8 m *ᵥ Pi.single j 1 =
      ![triPotEig1 m • Pi.single 0 1,
        triPotEig2 m • Pi.single 1 1,
        0,
        0,
        (Real.sqrt 3 / 6 + m / 2) • Pi.single 4 1 + (Real.sqrt 3 / 2) • Pi.single 6 1,
        (Real.sqrt 3 / 6 + m / 2) • Pi.single 5 1 + (-Real.sqrt 3 / 2) • Pi.single 7 1,
        (3 * Real.sqrt 3 * m * (m + 3) / 2) • Pi.single 4 1 + ((m + 3) / 2) • Pi.single 6 1,
        (-3 * Real.sqrt 3 * m * (m + 3) / 2) • Pi.single 5 1 +
          ((m + 3) / 2) • Pi.single 7 1] j := by
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [triReducedDiag8, triL1_def, triL2_def, triMassPotReduced4_def, Matrix.mulVec_single,
      Matrix.reindex_apply, Matrix.submatrix_apply, e44_symm_eq', e22_symm_eq']

private lemma blockJ8_mulVec_single (k : Fin 8) :
    blockJ8 *ᵥ Pi.single k 1 =
      ![-Pi.single 1 1, Pi.single 0 1, -Pi.single 3 1, Pi.single 2 1,
        -Pi.single 5 1, Pi.single 4 1, -Pi.single 7 1, Pi.single 6 1] k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [blockJ8_def, Matrix.mulVec_single]

private lemma blockJ8_conj_triStabBasis8 {m : ℝ} (hm : m + 3 ≠ 0) :
    triStabBasis8Inv m * blockJ8 * triStabBasis8 m = blockJ8 := by
  have hmul : blockJ8 * triStabBasis8 m = triStabBasis8 m * blockJ8 := by
    have hcol : ∀ j : Fin 8,
        (blockJ8 * triStabBasis8 m) *ᵥ Pi.single j 1 =
          (triStabBasis8 m * blockJ8) *ᵥ Pi.single j 1 := by
      intro j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, triStabBasis8_col, blockJ8_mulVec_single]
      obtain ⟨_, _, _, _, hJv1, hJv2, hJv3, hJv4⟩ := H3_and_blockJ8_on_triModes m
      have hJu2 : blockJ8 *ᵥ triModeU2 = -negJ8TriModeU2 := by
        rw [negJ8TriModeU2, Matrix.neg_mulVec, neg_neg]
      have hJnegU2 : blockJ8 *ᵥ negJ8TriModeU2 = triModeU2 := by
        rw [negJ8TriModeU2, Matrix.mulVec_mulVec, Matrix.mul_neg, blockJ8_mul_blockJ8, neg_neg,
          Matrix.one_mulVec]
      fin_cases j
      · change blockJ8 *ᵥ triModeV1 = triStabBasis8 m *ᵥ (-Pi.single 1 1)
        rw [Matrix.mulVec_neg, triStabBasis8_col]; exact hJv1
      · change blockJ8 *ᵥ triModeV2 = triStabBasis8 m *ᵥ Pi.single 0 1
        rw [triStabBasis8_col]; exact hJv2
      · change blockJ8 *ᵥ triModeV3 = triStabBasis8 m *ᵥ (-Pi.single 3 1)
        rw [Matrix.mulVec_neg, triStabBasis8_col]; exact hJv3
      · change blockJ8 *ᵥ triModeV4 = triStabBasis8 m *ᵥ Pi.single 2 1
        rw [triStabBasis8_col]; exact hJv4
      · change blockJ8 *ᵥ triModeU2 = triStabBasis8 m *ᵥ (-Pi.single 5 1)
        rw [Matrix.mulVec_neg, triStabBasis8_col]; exact hJu2
      · change blockJ8 *ᵥ negJ8TriModeU2 = triStabBasis8 m *ᵥ Pi.single 4 1
        rw [triStabBasis8_col]; exact hJnegU2
      · change blockJ8 *ᵥ ![m, 0, m, 0, m, 0, -3, 0] = triStabBasis8 m *ᵥ (-Pi.single 7 1)
        rw [Matrix.mulVec_neg, triStabBasis8_col]
        change blockJ8 *ᵥ ![m, 0, m, 0, m, 0, -3, 0] = -![0, m, 0, m, 0, m, 0, -3]
        ext i; fin_cases i <;> simp [blockJ8_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
      · change blockJ8 *ᵥ ![0, m, 0, m, 0, m, 0, -3] = triStabBasis8 m *ᵥ Pi.single 6 1
        rw [triStabBasis8_col]
        change blockJ8 *ᵥ ![0, m, 0, m, 0, m, 0, -3] = ![m, 0, m, 0, m, 0, -3, 0]
        ext i; fin_cases i <;> simp [blockJ8_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    ext i j
    have hij := congrArg (fun v ↦ v i) (hcol j)
    simpa [Matrix.mulVec_single] using hij
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, (triStabBasis8_mul_inv hm).1, Matrix.one_mul]

private lemma invMass_H3_col4_eq {m : ℝ} (hm : m ≠ 0) :
    invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ triModeU2) =
      (Real.sqrt 3 / 6 + m / 2) • triModeU2 +
        (Real.sqrt 3 / 2) • ![m, 0, m, 0, m, 0, -3, 0] := by
  rw [H3_mulVec_triModeU2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hmu2 : invMassDiag8 (triangleCenterMasses m) *ᵥ triModeU2 = triModeU2 := by
    ext i; fin_cases i <;> simp [triModeU2_def]
  have hmw1 : invMassDiag8 (triangleCenterMasses m) *ᵥ triModeW1 =
      ![1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / (2 * m), 0] := by
    ext i; fin_cases i <;> simp [triModeW1]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hmu2, hmw1]
  have hlo : ∀ k : Fin 8, (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) →
      ((Real.sqrt 3 / 6 + m / 2) • triModeU2 +
        (Real.sqrt 3 * m) • ![1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / (2 * m), 0]) k =
      ((Real.sqrt 3 / 6 + m / 2) • triModeU2 +
        (Real.sqrt 3 / 2) • ![m, 0, m, 0, m, 0, -3, 0]) k := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    all_goals simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.isValue]
    all_goals field_simp [hm]
    all_goals ring_nf
  have hhi : ∀ k : Fin 8, (k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) →
      ((Real.sqrt 3 / 6 + m / 2) • triModeU2 +
        (Real.sqrt 3 * m) • ![1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / (2 * m), 0]) k =
      ((Real.sqrt 3 / 6 + m / 2) • triModeU2 +
        (Real.sqrt 3 / 2) • ![m, 0, m, 0, m, 0, -3, 0]) k := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    all_goals simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.isValue]
    all_goals field_simp [hm]
    all_goals ring_nf
  ext i
  by_cases hi : i.1 < 4
  · exact hlo i (by fin_cases i <;> simp at hi ⊢)
  · exact hhi i (by fin_cases i <;> simp at hi ⊢)

private lemma invMass_H3_col5_eq {m : ℝ} (hm : m ≠ 0) :
    invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ negJ8TriModeU2) =
      (Real.sqrt 3 / 6 + m / 2) • negJ8TriModeU2 +
        (-Real.sqrt 3 / 2) • ![0, m, 0, m, 0, m, 0, -3] := by
  have hmu2' : H3 m *ᵥ negJ8TriModeU2 =
      (Real.sqrt 3 / 6 + m / 2) • negJ8TriModeU2 - (Real.sqrt 3 * m) • triModeW2 :=
    H3_mulVec_neg_J8_triModeU2 m
  rw [hmu2', Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hmu2 : invMassDiag8 (triangleCenterMasses m) *ᵥ negJ8TriModeU2 = negJ8TriModeU2 := by
    ext i; fin_cases i <;> simp [negJ8TriModeU2_eq]
  have hmw2 : invMassDiag8 (triangleCenterMasses m) *ᵥ triModeW2 =
      ![0, 1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / (2 * m)] := by
    ext i; fin_cases i <;> simp [triModeW2]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hmu2, hmw2]
  have hlo : ∀ k : Fin 8, (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) →
      ((Real.sqrt 3 / 6 + m / 2) • negJ8TriModeU2 -
        (Real.sqrt 3 * m) • ![0, 1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / (2 * m)]) k =
      ((Real.sqrt 3 / 6 + m / 2) • negJ8TriModeU2 +
        (-Real.sqrt 3 / 2) • ![0, m, 0, m, 0, m, 0, -3]) k := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    all_goals simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val, Fin.isValue]
    all_goals field_simp [hm]
    all_goals ring_nf
  have hhi : ∀ k : Fin 8, (k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) →
      ((Real.sqrt 3 / 6 + m / 2) • negJ8TriModeU2 -
        (Real.sqrt 3 * m) • ![0, 1 / 2, 0, 1 / 2, 0, 1 / 2, 0, -3 / (2 * m)]) k =
      ((Real.sqrt 3 / 6 + m / 2) • negJ8TriModeU2 +
        (-Real.sqrt 3 / 2) • ![0, m, 0, m, 0, m, 0, -3]) k := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    all_goals simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val, Fin.isValue]
    all_goals field_simp [hm]
    all_goals ring_nf
  ext i
  by_cases hi : i.1 < 4
  · exact hlo i (by fin_cases i <;> simp at hi ⊢)
  · exact hhi i (by fin_cases i <;> simp at hi ⊢)

private lemma invMass_H3_col6_eq {m : ℝ} (hm : m ≠ 0) :
    invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ ![m, 0, m, 0, m, 0, -3, 0]) =
      (3 * Real.sqrt 3 * m * (m + 3) / 2) • triModeU2 +
        ((m + 3) / 2) • ![m, 0, m, 0, m, 0, -3, 0] := by
  have hw7 : H3 m *ᵥ ![m, 0, m, 0, m, 0, -3, 0] =
      ![6 * m + 2 * m ^ 2, 0, -3 * m / 4 - m ^ 2 / 4,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        -3 * m / 4 - m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        -9 * m / 2 - 3 * m ^ 2 / 2, 0] := by
    ext i; fin_cases i <;>
      simp [H3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
  have hinv7 : invMassDiag8 (triangleCenterMasses m) *ᵥ
      ![6 * m + 2 * m ^ 2, 0, -3 * m / 4 - m ^ 2 / 4,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        -3 * m / 4 - m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        -9 * m / 2 - 3 * m ^ 2 / 2, 0] =
      ![6 * m + 2 * m ^ 2, 0, -3 * m / 4 - m ^ 2 / 4,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        -3 * m / 4 - m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        (-9 * m / 2 - 3 * m ^ 2 / 2) / m, 0] := by
    ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  rw [hw7, hinv7]
  have hlo : ∀ k : Fin 8, (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) →
      (![6 * m + 2 * m ^ 2, 0, -3 * m / 4 - m ^ 2 / 4,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        -3 * m / 4 - m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        (-9 * m / 2 - 3 * m ^ 2 / 2) / m, 0] : Fin 8 → ℝ) k =
      ((3 * Real.sqrt 3 * m * (m + 3) / 2) • triModeU2 +
        ((m + 3) / 2) • ![m, 0, m, 0, m, 0, -3, 0]) k := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    all_goals simp only [triModeU2_def, inv_sqrt3'', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    all_goals field_simp [hm]
    all_goals ring_nf
    all_goals repeat first | rw [cube_sqrt3''] | rw [sq_sqrt3'']
    all_goals ring
  have hhi : ∀ k : Fin 8, (k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) →
      (![6 * m + 2 * m ^ 2, 0, -3 * m / 4 - m ^ 2 / 4,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        -3 * m / 4 - m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        (-9 * m / 2 - 3 * m ^ 2 / 2) / m, 0] : Fin 8 → ℝ) k =
      ((3 * Real.sqrt 3 * m * (m + 3) / 2) • triModeU2 +
        ((m + 3) / 2) • ![m, 0, m, 0, m, 0, -3, 0]) k := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    all_goals simp only [triModeU2_def, inv_sqrt3'', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val, Fin.isValue]
    all_goals field_simp [hm]
    all_goals ring_nf
    all_goals repeat first | rw [cube_sqrt3''] | rw [sq_sqrt3'']
    all_goals ring
  ext i
  by_cases hi : i.1 < 4
  · exact hlo i (by fin_cases i <;> simp at hi ⊢)
  · exact hhi i (by fin_cases i <;> simp at hi ⊢)

private lemma invMass_H3_col7_eq {m : ℝ} (hm : m ≠ 0) :
    invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ ![0, m, 0, m, 0, m, 0, -3]) =
      (-3 * Real.sqrt 3 * m * (m + 3) / 2) • negJ8TriModeU2 +
        ((m + 3) / 2) • ![0, m, 0, m, 0, m, 0, -3] := by
  have hw8 : H3 m *ᵥ ![0, m, 0, m, 0, m, 0, -3] =
      ![0, -3 * m - m ^ 2,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        0, -9 * m / 2 - 3 * m ^ 2 / 2] := by
    ext i; fin_cases i <;>
      simp [H3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
  have hinv8 : invMassDiag8 (triangleCenterMasses m) *ᵥ
      ![0, -3 * m - m ^ 2,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        0, -9 * m / 2 - 3 * m ^ 2 / 2] =
      ![0, -3 * m - m ^ 2,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        0, (-9 * m / 2 - 3 * m ^ 2 / 2) / m] := by
    ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  rw [hw8, hinv8]
  have hlo : ∀ k : Fin 8, (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) →
      (![0, -3 * m - m ^ 2,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        0, (-9 * m / 2 - 3 * m ^ 2 / 2) / m] : Fin 8 → ℝ) k =
      ((-3 * Real.sqrt 3 * m * (m + 3) / 2) • negJ8TriModeU2 +
        ((m + 3) / 2) • ![0, m, 0, m, 0, m, 0, -3]) k := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    all_goals simp only [negJ8TriModeU2_eq, inv_sqrt3'', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    all_goals field_simp [hm]
    all_goals ring_nf
    all_goals repeat first | rw [cube_sqrt3''] | rw [sq_sqrt3'']
    all_goals ring
  have hhi : ∀ k : Fin 8, (k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) →
      (![0, -3 * m - m ^ 2,
        -9 * Real.sqrt 3 * m / 4 - 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        9 * Real.sqrt 3 * m / 4 + 3 * Real.sqrt 3 * m ^ 2 / 4,
        15 * m / 4 + 5 * m ^ 2 / 4,
        0, (-9 * m / 2 - 3 * m ^ 2 / 2) / m] : Fin 8 → ℝ) k =
      ((-3 * Real.sqrt 3 * m * (m + 3) / 2) • negJ8TriModeU2 +
        ((m + 3) / 2) • ![0, m, 0, m, 0, m, 0, -3]) k := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    all_goals simp only [negJ8TriModeU2_eq, inv_sqrt3'', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val, Fin.isValue]
    all_goals field_simp [hm]
    all_goals ring_nf
    all_goals repeat first | rw [cube_sqrt3''] | rw [sq_sqrt3'']
    all_goals ring
  ext i
  by_cases hi : i.1 < 4
  · exact hlo i (by fin_cases i <;> simp at hi ⊢)
  · exact hhi i (by fin_cases i <;> simp at hi ⊢)

private lemma invMassDiag8_H3_mul_triStabBasis8 {m : ℝ} (hm : m ≠ 0) :
    invMassDiag8 (triangleCenterMasses m) * H3 m * triStabBasis8 m =
      triStabBasis8 m * triReducedDiag8 m := by
  have hL : ∀ j : Fin 8,
      (invMassDiag8 (triangleCenterMasses m) * H3 m * triStabBasis8 m) *ᵥ Pi.single j 1 =
        (triStabBasis8 m * triReducedDiag8 m) *ᵥ Pi.single j 1 := by
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      triStabBasis8_col, triReducedDiag8_mulVec_single]
    obtain ⟨hv1, hv2, hv3, hv4, _⟩ := H3_and_blockJ8_on_triModes m
    fin_cases j
    · change invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ triModeV1) =
        triStabBasis8 m *ᵥ (triPotEig1 m • Pi.single 0 1)
      rw [hv1, Matrix.mulVec_smul, Matrix.mulVec_smul, triStabBasis8_col]
      congr 1; ext i; fin_cases i <;> simp [triModeV1_def]
    · change invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ triModeV2) =
        triStabBasis8 m *ᵥ (triPotEig2 m • Pi.single 1 1)
      rw [hv2, Matrix.mulVec_smul, Matrix.mulVec_smul, triStabBasis8_col]
      congr 1; ext i; fin_cases i <;> simp [triModeV2_eq]
    · change invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ triModeV3) =
        triStabBasis8 m *ᵥ 0
      rw [hv3, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · change invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ triModeV4) =
        triStabBasis8 m *ᵥ 0
      rw [hv4, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · change invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ triModeU2) =
        triStabBasis8 m *ᵥ
          ((Real.sqrt 3 / 6 + m / 2) • Pi.single 4 1 + (Real.sqrt 3 / 2) • Pi.single 6 1)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        triStabBasis8_col4, triStabBasis8_col6]
      exact invMass_H3_col4_eq hm
    · change invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ negJ8TriModeU2) =
        triStabBasis8 m *ᵥ
          ((Real.sqrt 3 / 6 + m / 2) • Pi.single 5 1 + (-Real.sqrt 3 / 2) • Pi.single 7 1)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        triStabBasis8_col5, triStabBasis8_col7]
      exact invMass_H3_col5_eq hm
    · change invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ ![m, 0, m, 0, m, 0, -3, 0]) =
        triStabBasis8 m *ᵥ
          ((3 * Real.sqrt 3 * m * (m + 3) / 2) • Pi.single 4 1 + ((m + 3) / 2) • Pi.single 6 1)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        triStabBasis8_col4, triStabBasis8_col6]
      exact invMass_H3_col6_eq hm
    · change invMassDiag8 (triangleCenterMasses m) *ᵥ (H3 m *ᵥ ![0, m, 0, m, 0, m, 0, -3]) =
        triStabBasis8 m *ᵥ
          ((-3 * Real.sqrt 3 * m * (m + 3) / 2) • Pi.single 5 1 + ((m + 3) / 2) • Pi.single 7 1)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        triStabBasis8_col5, triStabBasis8_col7]
      exact invMass_H3_col7_eq hm
  ext i j
  have hij := congrArg (fun v ↦ v i) (hL j)
  simpa [Matrix.mulVec_single] using hij

private def perm16Equiv : Equiv.Perm (Fin 16) :=
  { toFun := fun j ↦ ![0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15] j
    invFun := fun i ↦ ![0, 1, 4, 5, 8, 9, 10, 11, 2, 3, 6, 7, 12, 13, 14, 15] i
    left_inv := fun j ↦ by fin_cases j <;> rfl
    right_inv := fun i ↦ by fin_cases i <;> rfl }

/-- Invertible $16 \times 16$ change-of-basis matrix lifting `triStabBasis8 m` and reordering
coordinates into the $4 \oplus 4 \oplus 8$ block decomposition `(B₁, B₂, triReducedB8)`. -/
noncomputable def triStabBasis16 (m : ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (triStabBasis8 m) 0 0 (triStabBasis8 m)) *
    Matrix.of (fun i j ↦ if i = perm16Equiv j then 1 else 0)

/-- Inverse of `triStabBasis16 m` for $m + 3 \ne 0$. -/
noncomputable def triStabBasis16Inv (m : ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of (fun i j ↦ if perm16Equiv i = j then 1 else 0) *
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (triStabBasis8Inv m) 0 0 (triStabBasis8Inv m))

private lemma triStabBasis16_mul_inv {m : ℝ} (hm : m + 3 ≠ 0) :
    triStabBasis16Inv m * triStabBasis16 m = 1 := by
  have h8 := (triStabBasis8_mul_inv hm).1
  set P := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (triStabBasis8 m) 0 0 (triStabBasis8 m))
  set Q := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (triStabBasis8Inv m) 0 0 (triStabBasis8Inv m))
  have hQP : Q * P = 1 := by
    rw [reindex_mul_reindex, Matrix.fromBlocks_multiply, h8]
    simp
  set R : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of (fun i j ↦ if i = perm16Equiv j then 1 else 0)
  set S : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of (fun i j ↦ if perm16Equiv i = j then 1 else 0)
  have hSR : S * R = 1 := by
    ext i j; simp only [S, R, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (perm16Equiv i)]
    · simp [perm16Equiv.injective.eq_iff]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  change S * Q * (P * R) = 1
  rw [Matrix.mul_assoc S Q, ← Matrix.mul_assoc Q P R, hQP, Matrix.one_mul, hSR]

private def e8Split : Fin 8 ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin 4 :=
  (finSumFinEquiv (m := 4) (n := 4)).symm.trans
    ((finSumFinEquiv (m := 2) (n := 2)).symm.sumCongr (Equiv.refl (Fin 4)))

private lemma triReducedDiag8_e8Split (m : ℝ) (a b : Fin 8) :
    triReducedDiag8 m a b =
      match e8Split a, e8Split b with
      | Sum.inl (Sum.inl x), Sum.inl (Sum.inl y) => triL1 m x y
      | Sum.inl (Sum.inr x), Sum.inl (Sum.inr y) => triL2 x y
      | Sum.inr x, Sum.inr y => triMassPotReduced4 m x y
      | _, _ => 0 := by
  have he8 : ∀ k : Fin 8, (finSumFinEquiv (m := 4) (n := 4)).symm k =
      match e8Split k with
      | Sum.inl (Sum.inl x) => Sum.inl (finSumFinEquiv (m := 2) (n := 2) (Sum.inl x))
      | Sum.inl (Sum.inr x) => Sum.inl (finSumFinEquiv (m := 2) (n := 2) (Sum.inr x))
      | Sum.inr x => Sum.inr x := fun k ↦ by fin_cases k <;> rfl
  simp only [triReducedDiag8, Matrix.reindex_apply, Matrix.submatrix_apply, he8]
  rcases e8Split a with (x | x) | x <;> rcases e8Split b with (y | y) | y <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]

private lemma blockJ8_e8Split (a b : Fin 8) :
    blockJ8 a b =
      match e8Split a, e8Split b with
      | Sum.inl (Sum.inl x), Sum.inl (Sum.inl y) => planarJ x y
      | Sum.inl (Sum.inr x), Sum.inl (Sum.inr y) => planarJ x y
      | Sum.inr x, Sum.inr y =>
          Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2))
            (Matrix.fromBlocks planarJ 0 0 planarJ) x y
      | _, _ => 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [e8Split, blockJ8_def, planarJ_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      e44_symm_eq', e22_symm_eq', Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private def perm16BlockEquiv :
    Fin 16 ≃ (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ⊕ (Fin 4 ⊕ Fin 4) :=
  (finSumFinEquiv (m := 8) (n := 8)).symm.trans
    ((((finSumFinEquiv (m := 4) (n := 4)).symm.trans
        ((finSumFinEquiv (m := 2) (n := 2)).symm.sumCongr
          (finSumFinEquiv (m := 2) (n := 2)).symm)).sumCongr
      (finSumFinEquiv (m := 4) (n := 4)).symm).trans (Equiv.sumAssoc _ _ _))

private def perm16InvBlock :
    (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ⊕ (Fin 4 ⊕ Fin 4) → Fin 16
  | Sum.inl x =>
      finSumFinEquiv (m := 8) (n := 8)
        (Sum.inl (finSumFinEquiv (m := 4) (n := 4)
          (Sum.inl (finSumFinEquiv (m := 2) (n := 2) x))))
  | Sum.inr (Sum.inl x) =>
      finSumFinEquiv (m := 8) (n := 8)
        (Sum.inl (finSumFinEquiv (m := 4) (n := 4)
          (Sum.inr (finSumFinEquiv (m := 2) (n := 2) x))))
  | Sum.inr (Sum.inr x) =>
      finSumFinEquiv (m := 8) (n := 8)
        (Sum.inr (finSumFinEquiv (m := 4) (n := 4) x))

private lemma perm16InvBlock_perm16BlockEquiv (k : Fin 16) :
    perm16InvBlock (perm16BlockEquiv k) = k := by
  fin_cases k <;> rfl

private def src16BlockEquiv :
    Fin 16 ≃ ((Fin 2 ⊕ Fin 2) ⊕ Fin 4) ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 4) :=
  (finSumFinEquiv (m := 8) (n := 8)).symm.trans (e8Split.sumCongr e8Split)

private lemma perm16_equiv_comm (i : Fin 16) :
    src16BlockEquiv (perm16Equiv i) =
      match perm16BlockEquiv i with
      | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl (Sum.inl a))
      | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl (Sum.inl a))
      | Sum.inr (Sum.inl (Sum.inl a)) => Sum.inl (Sum.inl (Sum.inr a))
      | Sum.inr (Sum.inl (Sum.inr a)) => Sum.inr (Sum.inl (Sum.inr a))
      | Sum.inr (Sum.inr (Sum.inl a)) => Sum.inl (Sum.inr a)
      | Sum.inr (Sum.inr (Sum.inr a)) => Sum.inr (Sum.inr a) := by
  fin_cases i <;> rfl

/-- Sharp repaired $16 \times 16$ block reduction for every $m > 0$: conjugating
`linearizedRotatingMatrix16 (triangleCenterMasses m) (triAngularVel m) (H3 m)` by
`triStabBasis16 m` yields the block-diagonal sum of `triB1 m`, `triB2 m`, and `triReducedB8 m`. -/
theorem triStabBasis16_conj_linearizedRotatingMatrix16 {m : ℝ} (hm : 0 < m) :
    triStabBasis16Inv m *
        linearizedRotatingMatrix16 (triangleCenterMasses m) (triAngularVel m) (H3 m) *
        triStabBasis16 m =
      Matrix.reindex (finSumFinEquiv (m := 8) (n := 8)) (finSumFinEquiv (m := 8) (n := 8))
        (Matrix.fromBlocks
          (Matrix.reindex (finSumFinEquiv (m := 4) (n := 4)) (finSumFinEquiv (m := 4) (n := 4))
            (Matrix.fromBlocks (triB1 m) 0 0 (triB2 m)))
          0 0 (triReducedB8 m)) := by
  have hm3 : m + 3 ≠ 0 := by linarith
  have hmid :
      Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (triStabBasis8Inv m) 0 0 (triStabBasis8Inv m)) *
        linearizedRotatingMatrix16 (triangleCenterMasses m) (triAngularVel m) (H3 m) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (triStabBasis8 m) 0 0 (triStabBasis8 m)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 1 ((triAngularVel m) ^ 2 • 1 + triReducedDiag8 m)
          ((2 * triAngularVel m) • blockJ8)) := by
    rw [linearizedRotatingMatrix16_def, reindex_mul_reindex, reindex_mul_reindex]
    congr 1
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
      (triStabBasis8_mul_inv hm3).1]
    congr 1
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        (triStabBasis8_mul_inv hm3).1, Matrix.mul_assoc,
        invMassDiag8_H3_mul_triStabBasis8 hm.ne', ← Matrix.mul_assoc,
        (triStabBasis8_mul_inv hm3).1, Matrix.one_mul]
    · rw [Matrix.mul_smul, Matrix.smul_mul, blockJ8_conj_triStabBasis8 hm3]
  set R : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of (fun i j ↦ if i = perm16Equiv j then 1 else 0)
  set S : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of (fun i j ↦ if perm16Equiv i = j then 1 else 0)
  have hconj : triStabBasis16Inv m *
      linearizedRotatingMatrix16 (triangleCenterMasses m) (triAngularVel m) (H3 m) *
      triStabBasis16 m =
      S * Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 1 ((triAngularVel m) ^ 2 • 1 + triReducedDiag8 m)
          ((2 * triAngularVel m) • blockJ8)) * R := by
    change (S * _) * _ * (_ * R) = _
    rw [← hmid]
    simp only [Matrix.mul_assoc]
  rw [hconj]
  have hSR : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, ∀ i j : Fin 16,
      (S * M * R) i j = M (perm16Equiv i) (perm16Equiv j) := fun M i j ↦ by
    simp only [S, R, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (perm16Equiv j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (perm16Equiv i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hL : ∀ u v : Fin 16,
      (Matrix.reindex (finSumFinEquiv (m := 8) (n := 8)) (finSumFinEquiv (m := 8) (n := 8))
        (Matrix.fromBlocks (0 : Matrix (Fin 8) (Fin 8) ℝ) 1
          ((triAngularVel m) ^ 2 • 1 + triReducedDiag8 m)
          ((2 * triAngularVel m) • blockJ8))) u v =
      match src16BlockEquiv u, src16BlockEquiv v with
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inl (Sum.inl (Sum.inl a)), Sum.inr (Sum.inl (Sum.inl b)) => if a = b then 1 else 0
      | Sum.inl (Sum.inl (Sum.inr a)), Sum.inr (Sum.inl (Sum.inr b)) => if a = b then 1 else 0
      | Sum.inl (Sum.inr a), Sum.inr (Sum.inr b) => if a = b then 1 else 0
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr (Sum.inl (Sum.inl a)), Sum.inl (Sum.inl (Sum.inl b)) =>
          (if a = b then triAngularVel m ^ 2 else 0) + triL1 m a b
      | Sum.inr (Sum.inl (Sum.inr a)), Sum.inl (Sum.inl (Sum.inr b)) =>
          (if a = b then triAngularVel m ^ 2 else 0) + triL2 a b
      | Sum.inr (Sum.inr a), Sum.inl (Sum.inr b) =>
          (if a = b then triAngularVel m ^ 2 else 0) + triMassPotReduced4 m a b
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr (Sum.inl (Sum.inl a)), Sum.inr (Sum.inl (Sum.inl b)) =>
          2 * triAngularVel m * planarJ a b
      | Sum.inr (Sum.inl (Sum.inr a)), Sum.inr (Sum.inl (Sum.inr b)) =>
          2 * triAngularVel m * planarJ a b
      | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) =>
          2 * triAngularVel m *
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks planarJ 0 0 planarJ) a b
      | Sum.inr _, Sum.inr _ => 0 := by
    intro u v
    simp only [src16BlockEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm u with u8 | u8 <;>
      rcases (finSumFinEquiv (m := 8) (n := 8)).symm v with v8 | v8
    · simp [Matrix.fromBlocks_apply₁₁]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Sum.map_inl, Sum.map_inr,
        ← e8Split.injective.eq_iff]
      rcases e8Split u8 with (x | x) | x <;> rcases e8Split v8 with (y | y) | y <;> simp
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Sum.map_inr, Sum.map_inl, triReducedDiag8_e8Split, ← e8Split.injective.eq_iff]
      rcases e8Split u8 with (x | x) | x <;> rcases e8Split v8 with (y | y) | y <;> simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Sum.map_inr,
        blockJ8_e8Split]
      rcases e8Split u8 with (x | x) | x <;> rcases e8Split v8 with (y | y) | y <;> simp
  have hR : ∀ i j : Fin 16,
      (Matrix.reindex (finSumFinEquiv (m := 8) (n := 8)) (finSumFinEquiv (m := 8) (n := 8))
        (Matrix.fromBlocks
          (Matrix.reindex (finSumFinEquiv (m := 4) (n := 4)) (finSumFinEquiv (m := 4) (n := 4))
            (Matrix.fromBlocks (triB1 m) 0 0 (triB2 m)))
          0 0 (triReducedB8 m))) i j =
      match perm16BlockEquiv i, perm16BlockEquiv j with
      | Sum.inl (Sum.inl a), Sum.inl (Sum.inr b) => if a = b then 1 else 0
      | Sum.inl (Sum.inr a), Sum.inl (Sum.inl b) =>
          (if a = b then triAngularVel m ^ 2 else 0) + triL1 m a b
      | Sum.inl (Sum.inr a), Sum.inl (Sum.inr b) => 2 * triAngularVel m * planarJ a b
      | Sum.inr (Sum.inl (Sum.inl a)), Sum.inr (Sum.inl (Sum.inr b)) => if a = b then 1 else 0
      | Sum.inr (Sum.inl (Sum.inr a)), Sum.inr (Sum.inl (Sum.inl b)) =>
          (if a = b then triAngularVel m ^ 2 else 0) + triL2 a b
      | Sum.inr (Sum.inl (Sum.inr a)), Sum.inr (Sum.inl (Sum.inr b)) =>
          2 * triAngularVel m * planarJ a b
      | Sum.inr (Sum.inr (Sum.inl a)), Sum.inr (Sum.inr (Sum.inr b)) => if a = b then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr a)), Sum.inr (Sum.inr (Sum.inl b)) =>
          (if a = b then triAngularVel m ^ 2 else 0) + triMassPotReduced4 m a b
      | Sum.inr (Sum.inr (Sum.inr a)), Sum.inr (Sum.inr (Sum.inr b)) =>
          2 * triAngularVel m *
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks planarJ 0 0 planarJ) a b
      | _, _ => 0 := by
    intro i j
    conv_lhs => rw [← perm16InvBlock_perm16BlockEquiv i, ← perm16InvBlock_perm16BlockEquiv j]
    rcases perm16BlockEquiv i with (a | a) | ((a | a) | (a | a)) <;>
      rcases perm16BlockEquiv j with (b | b) | ((b | b) | (b | b)) <;>
      simp [perm16InvBlock, triB1_def, triB2_def, triReducedB8_def, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  apply Matrix.ext
  intro i j
  rw [hSR, hL, hR, perm16_equiv_comm i, perm16_equiv_comm j]
  rcases perm16BlockEquiv i with (a | a) | ((a | a) | (a | a)) <;>
    rcases perm16BlockEquiv j with (b | b) | ((b | b) | (b | b)) <;> rfl

/-- Exact $16 \times 16$ characteristic polynomial factorization for every $m > 0$:
$(\mathrm{linearizedRotatingMatrix16}\, m\, \omega(m)\, H_3(m)).\mathrm{charpoly} =
B_1(m).\mathrm{charpoly} \cdot B_2(m).\mathrm{charpoly} \cdot
\mathrm{triReducedB8}(m).\mathrm{charpoly}$. -/
theorem charpoly_linearizedRotatingMatrix16_triangleCenter {m : ℝ} (hm : 0 < m) :
    (linearizedRotatingMatrix16 (triangleCenterMasses m) (triAngularVel m) (H3 m)).charpoly =
      (triB1 m).charpoly * (triB2 m).charpoly * (triReducedB8 m).charpoly := by
  have hm3 : m + 3 ≠ 0 := by linarith
  have hconj :
      (triStabBasis16Inv m *
        linearizedRotatingMatrix16 (triangleCenterMasses m) (triAngularVel m) (H3 m) *
        triStabBasis16 m).charpoly =
      (linearizedRotatingMatrix16 (triangleCenterMasses m) (triAngularVel m) (H3 m)).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp (triStabBasis16_mul_inv hm3), Matrix.one_mul]
  rw [← hconj, triStabBasis16_conj_linearizedRotatingMatrix16 hm, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

end Papers.arxiv_2106_06346
