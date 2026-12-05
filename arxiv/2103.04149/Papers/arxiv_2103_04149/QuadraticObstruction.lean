module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Higham, Matthew C. Lettington,
   Karl Michael Schmidt, "Integer matrix factorisations, superalgebras and the quadratic form
   obstruction", arXiv:2103.04149, https://arxiv.org/abs/2103.04149, DOI:
   https://doi.org/10.1016/j.laa.2021.03.028. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2103_04149.SVDecomposition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer Matrix Factorisations and the Quadratic Form Obstruction

This module formalizes the `S + V` decomposition identities for matrix products `M = N^T N` and
`M = N^2`, the resulting integer quadratic form obstructions and their non-sufficiency, the reduced
quadratic matrix equations for `N_0` together with the positive-definite middle-factor square root,
signed permutation matrices, the three pairwise `O_4(ℤ)`-inequivalent rational Wilson factor
representatives `Z, Z', Z''`, and the complete classification of integer factorisations of the
Wilson matrix under standard Lean axioms. The paper's Mathematica numerical search counts of
`1728` integer solutions to the Wilson weight quadratic form and `576` rational factorisations in
`(1 / 16) ℤ^{4 × 4}` are not re-executed in Lean.

## Main declarations

* `Papers.arxiv_2103_04149.matrixWeight_transpose_mul_self`,
  `Papers.arxiv_2103_04149.svRowVec_transpose_mul_self`,
  `Papers.arxiv_2103_04149.svColVec_transpose_mul_self`,
  `Papers.arxiv_2103_04149.svPartV_transpose_mul_self`,
  `Papers.arxiv_2103_04149.svPartSZero_transpose_mul_self`,
  `Papers.arxiv_2103_04149.sv_decomposition_of_eq_transpose_mul_self`: `S + V` decomposition of
  `M = N^T N`.
* `Papers.arxiv_2103_04149.matrixWeight_sq`, `Papers.arxiv_2103_04149.svRowVec_sq`,
  `Papers.arxiv_2103_04149.svColVec_sq`, `Papers.arxiv_2103_04149.svPartV_sq`,
  `Papers.arxiv_2103_04149.svPartSZero_sq`, `Papers.arxiv_2103_04149.sv_decomposition_of_eq_sq`:
  repaired `S + V` decomposition of `M = N^2`, together with counterexamples on `Z^2` to the
  unedited `V`-component formulas.
* `Papers.arxiv_2103_04149.quadratic_obstruction_of_eq_transpose_mul_self`,
  `Papers.arxiv_2103_04149.quadratic_obstruction_of_eq_sq`,
  `Papers.arxiv_2103_04149.exists_posDef_int_matrix_quadratic_sol_not_factorizable`: integer
  quadratic form obstructions for `M = N^T N` and `M = N^2`, and non-sufficiency on a symmetric
  positive-definite `2 × 2` integer matrix.
* `Papers.arxiv_2103_04149.svColVec_eq_of_transpose_mul_self`,
  `Papers.arxiv_2103_04149.quadratic_matrix_eq_svPartSZero`,
  `Papers.arxiv_2103_04149.completed_square_matrix_eq_svPartSZero`,
  `Papers.arxiv_2103_04149.posDef_vecMulVec_add_smul_one`,
  `Papers.arxiv_2103_04149.midSqrtMatrix`, `Papers.arxiv_2103_04149.midSqrtInvMatrix`:
  elimination of `b`, quadratic and completed-square matrix equations for `N_0`, and explicit
  symmetric square root and inverse of `a a^T + n w_N^2 I_n`.
* `Papers.arxiv_2103_04149.wilsonQuadForm`, `Papers.arxiv_2103_04149.IsSignedPermMatrix`,
  `Papers.arxiv_2103_04149.wilsonFactorZPrime`,
  `Papers.arxiv_2103_04149.wilsonFactorZDoublePrime`,
  `Papers.arxiv_2103_04149.wilson_int_factorization_iff_exists_signedPermMatrix`: Wilson weight
  quadratic form, signed permutation characterization of integer orthogonal matrices, the three
  pairwise `O_4(ℤ)`-inequivalent rational factor representatives `Z, Z', Z''`, and classification
  of all integer factors of the Wilson matrix.

## Source correspondence

* Section 3 (``, ``, ``, ``):
  `matrixWeight_transpose_mul_self`, `svRowVec_transpose_mul_self`, `svColVec_transpose_mul_self`,
  `svPartV_transpose_mul_self`, `svPartSZero_transpose_mul_self`,
  `sv_decomposition_of_eq_transpose_mul_self`, `matrixWeight_sq`, `svRowVec_sq`, `svColVec_sq`,
  `svPartV_sq`, `svPartSZero_sq`, `sv_decomposition_of_eq_sq`.
* Section 3 (`` and Section 1 non-sufficiency remark):
  `quadratic_obstruction_of_eq_transpose_mul_self`, `quadratic_obstruction_of_eq_sq`,
  `exists_posDef_int_matrix_quadratic_sol_not_factorizable`.
* Section 3 (``, ``, and Remark 1):
  `svColVec_eq_of_transpose_mul_self`, `quadratic_matrix_eq_svPartSZero`,
  `completed_square_matrix_eq_svPartSZero`, `posDef_vecMulVec_add_smul_one`, `midSqrtMatrix`,
  `midSqrtInvMatrix`.
* Section 3 Example (``, ``):
  `wilsonQuadForm_eq_952_of_transpose_mul_self`, `wilsonQuadForm_sol_Z`,
  `wilsonQuadForm_sol_ZPrime`, `wilsonQuadForm_sol_ZDoublePrime`,
  `isSignedPermMatrix_iff_transpose_mul_self_eq_one`,
  `exists_signedPermMatrix_mul_eq_of_det_eq_one`, `wilsonFactorZPrime_transpose_mul_self`,
  `wilsonFactorZDoublePrime_transpose_mul_self`,
  `not_exists_int_orth_mul_wilsonFactorZ_eq_ZPrime`,
  `not_exists_int_orth_mul_wilsonFactorZ_eq_ZDoublePrime`,
  `not_exists_int_orth_mul_ZPrime_eq_ZDoublePrime`,
  `wilson_int_factorization_iff_exists_signedPermMatrix`.

## Formalization Notes

* In Section 3 (``(ii)), the `V`-part vectors of `M = N^2` are printed as
  `y = N_0^T a + n (wt N) a` and `z = N_0^T b + (wt N) b`, whereas the proof just below computes
  `N_0 N_V = N_0 a 1_n^T` and `E_n N_V = n 1_n b^T`, giving `y = N_0 a + n (wt N) a` (without
  transpose on `N_0`) and `z = N_0^T b + n (wt N) b` (with factor `n`). Both unedited formulas fail
  for `N = Z` (`wilsonFactorZ_sq_svRowVec_ne_transposed`, `wilsonFactorZ_sq_svColVec_ne_unscaled`,
  `wilsonFactorZ_sq_svPartV_ne_unedited`).
* In Section 3 (`` and Remark 1), completing the square in ``
  requires `N_0 = L + (a^T a + n w_N^2)^{-1} a y^T` and
  `L^T (a a^T + n w_N^2 I_n) L = n w_N^2 (M_0 - (a^T a + n w_N^2)^{-1} y y^T)`
  (`completed_square_matrix_eq_svPartSZero`), rather than the opposite signs printed in
  `` (`wilson_qform4a_unedited_signs_ne`). Remark 1 also requires `a ≠ 0` and
  `w_N ≠ 0` for positive definiteness and invertibility (`posDef_vecMulVec_add_smul_one`), and has a
  typographical `w_N)N^2` for `w_N^2` in `A^{-1}`.
-/

public section

namespace Papers.arxiv_2103_04149

open scoped Matrix

/-! ### Decomposition of `M = N^T N` and `M = N^2` -/

section ProductDecompositionField
variable {K : Type*} {n : ℕ} [Field K] [CharZero K]

private theorem transpose_mul_self_sv_expand (N : Matrix (Fin n) (Fin n) K) :
    let y := (svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svColVec N
    Nᵀ * N = (Matrix.vecMulVec y (onesVec n K) + Matrix.vecMulVec (onesVec n K) y) +
      ((svPartSZero N)ᵀ * svPartSZero N + (n : K) • Matrix.vecMulVec (svColVec N) (svColVec N)) +
      (svRowVec N ⬝ᵥ svRowVec N + (n : K) * matrixWeight N ^ 2) • onesMatrix n K := by
  intro y
  let a := svRowVec N; let b := svColVec N; let N₀ := svPartSZero N; let w := matrixWeight N
  have ha : a ∈ onesOrtho K n := svRowVec_mem_onesOrtho N
  have hb : b ∈ onesOrtho K n := svColVec_mem_onesOrtho N
  have hN₀ : HasConstantSumWith N₀ 0 := hasConstantSumWith_svPartSZero_zero N
  have hNV_T : (svPartV N)ᵀ =
      Matrix.vecMulVec b (onesVec n K) + Matrix.vecMulVec (onesVec n K) a := by
    rw [svPartV_def, transpose_vecMulVec_onesVec_add]
  have h1 : (svPartV N)ᵀ * svPartV N =
      (a ⬝ᵥ a) • onesMatrix n K + (n : K) • Matrix.vecMulVec b b := by
    rw [hNV_T, svPartV_def, vecMulVec_onesVec_add_mul_vecMulVec_onesVec_add ha ha]
  have h2 : (svPartV N)ᵀ * N₀ = Matrix.vecMulVec (onesVec n K) (N₀ᵀ *ᵥ a) := by
    rw [hNV_T, vecMulVec_onesVec_add_mul_of_hasConstantSumWith hN₀, mul_zero, zero_smul, zero_add]
  have h3 : N₀ᵀ * svPartV N = Matrix.vecMulVec (N₀ᵀ *ᵥ a) (onesVec n K) := by
    rw [svPartV_def, mul_vecMulVec_onesVec_add_of_hasConstantSumWith hN₀.transpose, mul_zero,
      zero_smul, add_zero]
  have h4 : (svPartV N)ᵀ * onesMatrix n K = (n : K) • Matrix.vecMulVec b (onesVec n K) := by
    rw [hNV_T, vecMulVec_onesVec_add_mul_of_hasConstantSumWith (hasConstantSumWith_onesMatrix n K),
      mul_one, transpose_onesMatrix, onesMatrix_mulVec_of_mem_onesOrtho ha, Matrix.vecMulVec_zero,
      add_zero]
  have h5 : onesMatrix n K * svPartV N = (n : K) • Matrix.vecMulVec (onesVec n K) b := by
    rw [svPartV_def,
      mul_vecMulVec_onesVec_add_of_hasConstantSumWith (hasConstantSumWith_onesMatrix n K),
      mul_one, onesMatrix_mulVec_of_mem_onesOrtho ha, Matrix.zero_vecMulVec, zero_add]
  have h6 : N₀ᵀ * onesMatrix n K = 0 := by
    rw [svPartSZero_transpose]; exact svPartSZero_mul_onesMatrix Nᵀ
  have h7 : onesMatrix n K * N₀ = 0 := onesMatrix_mul_svPartSZero N
  have hN_eq : N = svPartV N + N₀ + w • onesMatrix n K :=
    eq_svPartV_add_svPartSZero_add_matrixWeight N
  have hNT_eq : Nᵀ = (svPartV N)ᵀ + N₀ᵀ + w • onesMatrix n K := by
    conv_lhs => rw [hN_eq]; simp [Matrix.transpose_add, Matrix.transpose_smul]
  calc
    Nᵀ * N = ((svPartV N)ᵀ + N₀ᵀ + w • onesMatrix n K) *
        (svPartV N + N₀ + w • onesMatrix n K) := congrArg₂ (· * ·) hNT_eq hN_eq
    _ = (svPartV N)ᵀ * svPartV N + (svPartV N)ᵀ * N₀ + w • ((svPartV N)ᵀ * onesMatrix n K) +
        (N₀ᵀ * svPartV N + N₀ᵀ * N₀ + w • (N₀ᵀ * onesMatrix n K)) +
        (w • (onesMatrix n K * svPartV N) + w • (onesMatrix n K * N₀) +
          (w * w) • (onesMatrix n K * onesMatrix n K)) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
    _ = (Matrix.vecMulVec y (onesVec n K) + Matrix.vecMulVec (onesVec n K) y) +
        (N₀ᵀ * N₀ + (n : K) • Matrix.vecMulVec b b) +
        (a ⬝ᵥ a + (n : K) * w ^ 2) • onesMatrix n K := by
      rw [h1, h2, h3, h4, h5, h6, h7, onesMatrix_mul_onesMatrix]
      simp only [y, a, b, N₀, w, smul_zero, add_zero, Matrix.add_vecMulVec, Matrix.vecMulVec_add,
        Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, add_smul, smul_smul]
      rw [show matrixWeight N * (n : K) = (n : K) * matrixWeight N from mul_comm _ _,
        show (matrixWeight N * matrixWeight N) * (n : K) = (n : K) * matrixWeight N ^ 2 by ring]
      abel

private theorem transpose_mul_self_sv_all (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svRowVec (Nᵀ * N) = (svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svColVec N ∧
    svColVec (Nᵀ * N) = (svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svColVec N ∧
    svPartSZero (Nᵀ * N) = (svPartSZero N)ᵀ * svPartSZero N +
      (n : K) • Matrix.vecMulVec (svColVec N) (svColVec N) ∧
    matrixWeight (Nᵀ * N) = svRowVec N ⬝ᵥ svRowVec N + (n : K) * matrixWeight N ^ 2 := by
  have ha : svRowVec N ∈ onesOrtho K n := svRowVec_mem_onesOrtho N
  have hb : svColVec N ∈ onesOrtho K n := svColVec_mem_onesOrtho N
  have hN₀ : HasConstantSumWith (svPartSZero N) 0 := hasConstantSumWith_svPartSZero_zero N
  have hy : (svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svColVec N ∈
      onesOrtho K n :=
    (onesOrtho K n).add_mem (hN₀.transpose.mulVec_mem_onesOrtho ha)
      ((onesOrtho K n).smul_mem _ hb)
  have hM₀_sum : HasConstantSumWith
      ((svPartSZero N)ᵀ * svPartSZero N +
        (n : K) • Matrix.vecMulVec (svColVec N) (svColVec N)) 0 := by
    simpa using (hN₀.transpose.mul hN₀).add
      ((hasConstantSumWith_vecMulVec_of_mem_onesOrtho hb hb).smul (n : K))
  have huniq := sv_decomposition_vec_unique hn hy hy
    (mem_typeSSubspace_iff.mpr (isTypeS_iff.mpr ⟨0, hM₀_sum⟩))
    (hM₀_sum.matrixWeight_eq hn) (transpose_mul_self_sv_expand N)
  exact ⟨huniq.1.symm, huniq.2.1.symm, huniq.2.2.1.symm, huniq.2.2.2.symm⟩

/-- Matrix weight formula for `N^T N`: `wt (N^T N) = a ⬝ᵥ a + n (wt N)^2`. -/
theorem matrixWeight_transpose_mul_self (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    matrixWeight (Nᵀ * N) = svRowVec N ⬝ᵥ svRowVec N + (n : K) * matrixWeight N ^ 2 :=
  (transpose_mul_self_sv_all hn N).2.2.2

/-- Row-deviation vector of `N^T N`: `a_{N^T N} = N_0^T a_N + n (wt N) b_N`. -/
theorem svRowVec_transpose_mul_self (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svRowVec (Nᵀ * N) =
      (svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svColVec N :=
  (transpose_mul_self_sv_all hn N).1

/-- Column-deviation vector of `N^T N`: `b_{N^T N} = N_0^T a_N + n (wt N) b_N`. -/
theorem svColVec_transpose_mul_self (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svColVec (Nᵀ * N) =
      (svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svColVec N :=
  (transpose_mul_self_sv_all hn N).2.1

/-- Type `V` part of `N^T N`: `(N^T N)_V = y 1_n^T + 1_n y^T` with
`y = N_0^T a_N + n (wt N) b_N`. -/
theorem svPartV_transpose_mul_self (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svPartV (Nᵀ * N) =
      Matrix.vecMulVec ((svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svColVec N)
        (onesVec n K) +
      Matrix.vecMulVec (onesVec n K)
        ((svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svColVec N) := by
  rw [svPartV_def, svRowVec_transpose_mul_self hn, svColVec_transpose_mul_self hn]

/-- Weight-zero type `S` part of `N^T N`: `(N^T N)_0 = N_0^T N_0 + n b_N b_N^T`. -/
theorem svPartSZero_transpose_mul_self (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svPartSZero (Nᵀ * N) =
      (svPartSZero N)ᵀ * svPartSZero N + (n : K) • Matrix.vecMulVec (svColVec N) (svColVec N) :=
  (transpose_mul_self_sv_all hn N).2.2.1

private theorem sq_sv_expand (N : Matrix (Fin n) (Fin n) K) :
    let y := svPartSZero N *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svRowVec N
    let z := (svPartSZero N)ᵀ *ᵥ svColVec N + ((n : K) * matrixWeight N) • svColVec N
    N ^ 2 = (Matrix.vecMulVec y (onesVec n K) + Matrix.vecMulVec (onesVec n K) z) +
      (svPartSZero N ^ 2 + (n : K) • Matrix.vecMulVec (svRowVec N) (svColVec N)) +
      (svColVec N ⬝ᵥ svRowVec N + (n : K) * matrixWeight N ^ 2) • onesMatrix n K := by
  intro y z
  let a := svRowVec N; let b := svColVec N; let N₀ := svPartSZero N; let w := matrixWeight N
  have ha : a ∈ onesOrtho K n := svRowVec_mem_onesOrtho N
  have hb : b ∈ onesOrtho K n := svColVec_mem_onesOrtho N
  have hN₀ : HasConstantSumWith N₀ 0 := hasConstantSumWith_svPartSZero_zero N
  have h1 : svPartV N * svPartV N =
      (b ⬝ᵥ a) • onesMatrix n K + (n : K) • Matrix.vecMulVec a b := by
    rw [svPartV_def, vecMulVec_onesVec_add_mul_vecMulVec_onesVec_add hb ha]
  have h2 : svPartV N * N₀ = Matrix.vecMulVec (onesVec n K) (N₀ᵀ *ᵥ b) := by
    rw [svPartV_def, vecMulVec_onesVec_add_mul_of_hasConstantSumWith hN₀, mul_zero, zero_smul,
      zero_add]
  have h3 : N₀ * svPartV N = Matrix.vecMulVec (N₀ *ᵥ a) (onesVec n K) := by
    rw [svPartV_def, mul_vecMulVec_onesVec_add_of_hasConstantSumWith hN₀, mul_zero, zero_smul,
      add_zero]
  have h4 : svPartV N * onesMatrix n K = (n : K) • Matrix.vecMulVec a (onesVec n K) := by
    rw [svPartV_def,
      vecMulVec_onesVec_add_mul_of_hasConstantSumWith (hasConstantSumWith_onesMatrix n K),
      mul_one, transpose_onesMatrix, onesMatrix_mulVec_of_mem_onesOrtho hb, Matrix.vecMulVec_zero,
      add_zero]
  have h5 : onesMatrix n K * svPartV N = (n : K) • Matrix.vecMulVec (onesVec n K) b := by
    rw [svPartV_def,
      mul_vecMulVec_onesVec_add_of_hasConstantSumWith (hasConstantSumWith_onesMatrix n K),
      mul_one, onesMatrix_mulVec_of_mem_onesOrtho ha, Matrix.zero_vecMulVec, zero_add]
  have h6 : N₀ * onesMatrix n K = 0 := svPartSZero_mul_onesMatrix N
  have h7 : onesMatrix n K * N₀ = 0 := onesMatrix_mul_svPartSZero N
  have hN_eq : N = svPartV N + N₀ + w • onesMatrix n K :=
    eq_svPartV_add_svPartSZero_add_matrixWeight N
  calc
    N ^ 2 = (svPartV N + N₀ + w • onesMatrix n K) *
        (svPartV N + N₀ + w • onesMatrix n K) := by rw [sq]; exact congrArg₂ (· * ·) hN_eq hN_eq
    _ = svPartV N * svPartV N + svPartV N * N₀ + w • (svPartV N * onesMatrix n K) +
        (N₀ * svPartV N + N₀ * N₀ + w • (N₀ * onesMatrix n K)) +
        (w • (onesMatrix n K * svPartV N) + w • (onesMatrix n K * N₀) +
          (w * w) • (onesMatrix n K * onesMatrix n K)) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
    _ = (Matrix.vecMulVec y (onesVec n K) + Matrix.vecMulVec (onesVec n K) z) +
        (N₀ ^ 2 + (n : K) • Matrix.vecMulVec a b) +
        (b ⬝ᵥ a + (n : K) * w ^ 2) • onesMatrix n K := by
      rw [h1, h2, h3, h4, h5, h6, h7, onesMatrix_mul_onesMatrix, ← sq N₀]
      simp only [y, z, a, b, N₀, w, smul_zero, add_zero, Matrix.add_vecMulVec, Matrix.vecMulVec_add,
        Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, add_smul, smul_smul]
      rw [show matrixWeight N * (n : K) = (n : K) * matrixWeight N from mul_comm _ _,
        show (matrixWeight N * matrixWeight N) * (n : K) = (n : K) * matrixWeight N ^ 2 by ring]
      abel

private theorem sq_sv_all (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svRowVec (N ^ 2) = svPartSZero N *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svRowVec N ∧
    svColVec (N ^ 2) = (svPartSZero N)ᵀ *ᵥ svColVec N + ((n : K) * matrixWeight N) • svColVec N ∧
    svPartSZero (N ^ 2) = svPartSZero N ^ 2 +
      (n : K) • Matrix.vecMulVec (svRowVec N) (svColVec N) ∧
    matrixWeight (N ^ 2) = svColVec N ⬝ᵥ svRowVec N + (n : K) * matrixWeight N ^ 2 := by
  have ha : svRowVec N ∈ onesOrtho K n := svRowVec_mem_onesOrtho N
  have hb : svColVec N ∈ onesOrtho K n := svColVec_mem_onesOrtho N
  have hN₀ : HasConstantSumWith (svPartSZero N) 0 := hasConstantSumWith_svPartSZero_zero N
  have hy : svPartSZero N *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svRowVec N ∈
      onesOrtho K n :=
    (onesOrtho K n).add_mem (hN₀.mulVec_mem_onesOrtho ha) ((onesOrtho K n).smul_mem _ ha)
  have hz : (svPartSZero N)ᵀ *ᵥ svColVec N + ((n : K) * matrixWeight N) • svColVec N ∈
      onesOrtho K n :=
    (onesOrtho K n).add_mem (hN₀.transpose.mulVec_mem_onesOrtho hb)
      ((onesOrtho K n).smul_mem _ hb)
  have hM₀_sum : HasConstantSumWith
      (svPartSZero N ^ 2 + (n : K) • Matrix.vecMulVec (svRowVec N) (svColVec N)) 0 := by
    rw [sq]
    simpa using (hN₀.mul hN₀).add
      ((hasConstantSumWith_vecMulVec_of_mem_onesOrtho ha hb).smul (n : K))
  have huniq := sv_decomposition_vec_unique hn hy hz
    (mem_typeSSubspace_iff.mpr (isTypeS_iff.mpr ⟨0, hM₀_sum⟩))
    (hM₀_sum.matrixWeight_eq hn) (sq_sv_expand N)
  exact ⟨huniq.1.symm, huniq.2.1.symm, huniq.2.2.1.symm, huniq.2.2.2.symm⟩

/-- Matrix weight formula for `N^2`: `wt (N^2) = b ⬝ᵥ a + n (wt N)^2`. -/
theorem matrixWeight_sq (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    matrixWeight (N ^ 2) = svColVec N ⬝ᵥ svRowVec N + (n : K) * matrixWeight N ^ 2 :=
  (sq_sv_all hn N).2.2.2

/-- Repaired row-deviation vector of `N^2`: `a_{N^2} = N_0 a_N + n (wt N) a_N` (without transpose
on `N_0`). -/
theorem svRowVec_sq (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svRowVec (N ^ 2) = svPartSZero N *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svRowVec N :=
  (sq_sv_all hn N).1

/-- Repaired column-deviation vector of `N^2`: `b_{N^2} = N_0^T b_N + n (wt N) b_N` (with factor
`n`). -/
theorem svColVec_sq (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svColVec (N ^ 2) = (svPartSZero N)ᵀ *ᵥ svColVec N + ((n : K) * matrixWeight N) • svColVec N :=
  (sq_sv_all hn N).2.1

/-- Repaired type `V` part of `N^2`: `(N^2)_V = y 1_n^T + 1_n z^T` with
`y = N_0 a_N + n (wt N) a_N` and `z = N_0^T b_N + n (wt N) b_N`. -/
theorem svPartV_sq (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svPartV (N ^ 2) =
      Matrix.vecMulVec (svPartSZero N *ᵥ svRowVec N + ((n : K) * matrixWeight N) • svRowVec N)
        (onesVec n K) +
      Matrix.vecMulVec (onesVec n K)
        ((svPartSZero N)ᵀ *ᵥ svColVec N + ((n : K) * matrixWeight N) • svColVec N) := by
  rw [svPartV_def, svRowVec_sq hn, svColVec_sq hn]

/-- Weight-zero type `S` part of `N^2`: `(N^2)_0 = N_0^2 + n a_N b_N^T`. -/
theorem svPartSZero_sq (hn : 0 < n) (N : Matrix (Fin n) (Fin n) K) :
    svPartSZero (N ^ 2) =
      svPartSZero N ^ 2 + (n : K) • Matrix.vecMulVec (svRowVec N) (svColVec N) :=
  (sq_sv_all hn N).2.2.1

end ProductDecompositionField

/-- Real `S + V` decomposition identities for a matrix product `M = N^T N`. -/
theorem sv_decomposition_of_eq_transpose_mul_self {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M = Nᵀ * N) :
    matrixWeight M = svRowVec N ⬝ᵥ svRowVec N + (n : ℝ) * matrixWeight N ^ 2 ∧
      svPartV M =
        Matrix.vecMulVec
          ((svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : ℝ) * matrixWeight N) • svColVec N)
          (onesVec n ℝ) +
        Matrix.vecMulVec (onesVec n ℝ)
          ((svPartSZero N)ᵀ *ᵥ svRowVec N + ((n : ℝ) * matrixWeight N) • svColVec N) ∧
      svPartSZero M =
        (svPartSZero N)ᵀ * svPartSZero N + (n : ℝ) • Matrix.vecMulVec (svColVec N) (svColVec N) :=
  hM ▸ ⟨matrixWeight_transpose_mul_self hn N, svPartV_transpose_mul_self hn N,
    svPartSZero_transpose_mul_self hn N⟩

/-- Repaired real `S + V` decomposition identities for a matrix square `M = N^2`. -/
theorem sv_decomposition_of_eq_sq {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M = N ^ 2) :
    matrixWeight M = svColVec N ⬝ᵥ svRowVec N + (n : ℝ) * matrixWeight N ^ 2 ∧
      svPartV M =
        Matrix.vecMulVec
          (svPartSZero N *ᵥ svRowVec N + ((n : ℝ) * matrixWeight N) • svRowVec N)
          (onesVec n ℝ) +
        Matrix.vecMulVec (onesVec n ℝ)
          ((svPartSZero N)ᵀ *ᵥ svColVec N + ((n : ℝ) * matrixWeight N) • svColVec N) ∧
      svPartSZero M =
        svPartSZero N ^ 2 + (n : ℝ) • Matrix.vecMulVec (svRowVec N) (svColVec N) :=
  hM ▸ ⟨matrixWeight_sq hn N, svPartV_sq hn N, svPartSZero_sq hn N⟩

private theorem sixteen_smul_svPartSZero_wilsonFactorZ_entry (i j : Fin 4) :
    svPartSZero (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) i j =
      ((16 : ℝ)⁻¹) * (Matrix.of ![![(3 : ℝ), 15, -9, -9], ![3, -1, 7, -9],
        ![-5, -9, -1, 15], ![-1, -5, 3, 3]]) i j := by
  have h := congrFun (congrFun sixteen_smul_svPartSZero_wilsonFactorZ i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h; linarith
private theorem svRowVec_wilsonFactorZ_eq :
    svRowVec (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) = (16 : ℝ)⁻¹ • ![(17 : ℝ), 1, -7, -11] := by
  rw [← sixteen_smul_svRowVec_wilsonFactorZ, inv_smul_smul₀ (by norm_num)]
private theorem svColVec_wilsonFactorZ_eq :
    svColVec (wilsonFactorZ.map (Int.cast : ℤ → ℝ)) = (16 : ℝ)⁻¹ • ![(-7 : ℝ), -3, 5, 5] := by
  rw [← sixteen_smul_svColVec_wilsonFactorZ, inv_smul_smul₀ (by norm_num)]

/-- Counterexample on `Z_ℝ = wilsonFactorZ` (`n = 4`) confirming that the transposed formula
`N_0^T a + 4 (wt N) a` does not equal `svRowVec (Z_ℝ^2)`. -/
theorem wilsonFactorZ_sq_svRowVec_ne_transposed :
    let Z_ℝ := wilsonFactorZ.map (Int.cast : ℤ → ℝ)
    (svPartSZero Z_ℝ)ᵀ *ᵥ svRowVec Z_ℝ + ((4 : ℝ) * matrixWeight Z_ℝ) • svRowVec Z_ℝ ≠
      svRowVec (Z_ℝ ^ 2) := by
  intro Z_ℝ h; rw [svRowVec_sq (by decide : 0 < 4) Z_ℝ] at h
  have h0 := congrFun h 0
  simp only [Z_ℝ, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_four, svRowVec_wilsonFactorZ_eq,
    sixteen_smul_svPartSZero_wilsonFactorZ_entry] at h0
  norm_num [Matrix.of_apply] at h0

/-- Counterexample on `Z_ℝ = wilsonFactorZ` (`n = 4`) confirming that the unscaled formula
`N_0^T b + (wt N) b` (missing the factor `n = 4`) does not equal `svColVec (Z_ℝ^2)`. -/
theorem wilsonFactorZ_sq_svColVec_ne_unscaled :
    let Z_ℝ := wilsonFactorZ.map (Int.cast : ℤ → ℝ)
    (svPartSZero Z_ℝ)ᵀ *ᵥ svColVec Z_ℝ + matrixWeight Z_ℝ • svColVec Z_ℝ ≠
      svColVec (Z_ℝ ^ 2) := by
  intro Z_ℝ h; rw [svColVec_sq (by decide : 0 < 4) Z_ℝ] at h
  have h0 := congrFun h 0
  simp only [Z_ℝ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, matrixWeight_wilsonFactorZ_real,
    svColVec_wilsonFactorZ_eq] at h0
  norm_num at h0

/-- Counterexample on `Z_ℝ = wilsonFactorZ` (`n = 4`) confirming that combining the unedited
vectors `y_unedited` and `z_unedited` does not yield `svPartV (Z_ℝ^2)`. -/
theorem wilsonFactorZ_sq_svPartV_ne_unedited :
    let Z_ℝ := wilsonFactorZ.map (Int.cast : ℤ → ℝ)
    let y_unedited :=
      (svPartSZero Z_ℝ)ᵀ *ᵥ svRowVec Z_ℝ + ((4 : ℝ) * matrixWeight Z_ℝ) • svRowVec Z_ℝ
    let z_unedited := (svPartSZero Z_ℝ)ᵀ *ᵥ svColVec Z_ℝ + matrixWeight Z_ℝ • svColVec Z_ℝ
    Matrix.vecMulVec y_unedited (onesVec 4 ℝ) + Matrix.vecMulVec (onesVec 4 ℝ) z_unedited ≠
      svPartV (Z_ℝ ^ 2) := by
  intro Z_ℝ y_unedited z_unedited h; rw [svPartV_sq (by decide : 0 < 4) Z_ℝ] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [y_unedited, z_unedited, Z_ℝ, Matrix.add_apply, Matrix.vecMulVec_apply, onesVec_apply,
    mul_one, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_four, matrixWeight_wilsonFactorZ_real,
    svRowVec_wilsonFactorZ_eq, svColVec_wilsonFactorZ_eq,
    sixteen_smul_svPartSZero_wilsonFactorZ_entry] at h00
  norm_num [Matrix.of_apply] at h00

/-! ### Quadratic form obstructions to integer matrix factorisation -/

/-- Direct real identity scaling `wt M = a_N ⬝ᵥ a_N + n (wt N)^2` by `n^4` when `M = N^T N`. -/
theorem n_pow_four_mul_matrixWeight_of_eq_transpose_mul_self {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M = Nᵀ * N) :
    (n : ℝ) ^ 4 * matrixWeight M =
      (n : ℝ) * ((n : ℝ) ^ 2 * matrixWeight N) ^ 2 +
        ∑ j : Fin n, ((n : ℝ) ^ 2 * svRowVec N j) ^ 2 := by
  subst hM; rw [matrixWeight_transpose_mul_self hn N, dotProduct]
  simp only [mul_add, Finset.mul_sum]
  have hsum : ∑ j : Fin n, (n : ℝ) ^ 4 * (svRowVec N j * svRowVec N j) =
      ∑ j : Fin n, ((n : ℝ) ^ 2 * svRowVec N j) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Direct real identity scaling `wt M = b_N ⬝ᵥ a_N + n (wt N)^2` by `n^4` when `M = N^2`. -/
theorem n_pow_four_mul_matrixWeight_of_eq_sq {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M = N ^ 2) :
    (n : ℝ) ^ 4 * matrixWeight M =
      (n : ℝ) * ((n : ℝ) ^ 2 * matrixWeight N) ^ 2 +
        ∑ j : Fin n, ((n : ℝ) ^ 2 * svRowVec N j) * ((n : ℝ) ^ 2 * svColVec N j) := by
  subst hM; rw [matrixWeight_sq hn N, dotProduct]
  simp only [mul_add, Finset.mul_sum]
  have hsum : ∑ j : Fin n, (n : ℝ) ^ 4 * (svColVec N j * svRowVec N j) =
      ∑ j : Fin n, ((n : ℝ) ^ 2 * svRowVec N j) * ((n : ℝ) ^ 2 * svColVec N j) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private theorem nsq_mul_matrixWeight_map_intCast {K : Type*} {n : ℕ} [Field K] [CharZero K]
    (hn : 0 < n) (N : Matrix (Fin n) (Fin n) ℤ) :
    (n : K) ^ 2 * matrixWeight (N.map (Int.cast : ℤ → K)) =
      (∑ i : Fin n, ∑ j : Fin n, N i j : ℤ) := by
  rw [matrixWeight_def, mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))]; simp
private theorem map_intCast_transpose_mul_self {R : Type*} {n : ℕ} [CommRing R]
    (N : Matrix (Fin n) (Fin n) ℤ) :
    (Nᵀ * N).map (Int.cast : ℤ → R) =
      (N.map (Int.cast : ℤ → R))ᵀ * N.map (Int.cast : ℤ → R) := by
  ext i j; simp [Matrix.mul_apply]
private theorem map_intCast_sq {R : Type*} {n : ℕ} [CommRing R]
    (N : Matrix (Fin n) (Fin n) ℤ) :
    (N ^ 2).map (Int.cast : ℤ → R) = (N.map (Int.cast : ℤ → R)) ^ 2 := by
  ext i j; simp [sq, Matrix.mul_apply]

private theorem int_sv_components_of_int_matrix {n : ℕ} (hn : 0 < n)
    (N : Matrix (Fin n) (Fin n) ℤ) :
    let N_ℝ := N.map (Int.cast : ℤ → ℝ)
    ∃ (w : ℤ) (a b : Fin n → ℤ),
      (n : ℝ) ^ 2 * matrixWeight N_ℝ = w ∧
      (∀ j : Fin n, (n : ℝ) ^ 2 * svRowVec N_ℝ j = a j) ∧
      (∀ j : Fin n, (n : ℝ) ^ 2 * svColVec N_ℝ j = b j) ∧
      ∑ j : Fin n, a j = 0 ∧ ∑ j : Fin n, b j = 0 := by
  intro N_ℝ
  let w : ℤ := ∑ i : Fin n, ∑ j : Fin n, N i j
  let a : Fin n → ℤ := fun i ↦ (n : ℤ) * (∑ j : Fin n, N i j) - w
  let b : Fin n → ℤ := fun j ↦ (n : ℤ) * (∑ i : Fin n, N i j) - w
  have ha : ∀ j : Fin n, (n : ℝ) ^ 2 * svRowVec N_ℝ j = a j := nsq_mul_svRowVec_map_intCast N
  have hb : ∀ j : Fin n, (n : ℝ) ^ 2 * svColVec N_ℝ j = b j := nsq_mul_svColVec_map_intCast N
  have hsum_zero : ∀ (v : Fin n → ℤ) (u : Fin n → ℝ),
      (∀ j, (n : ℝ) ^ 2 * u j = v j) → u ∈ onesOrtho ℝ n → ∑ j : Fin n, v j = 0 := by
    intro v u huv hu
    have h0 : ((∑ j : Fin n, v j : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum]; simp_rw [← huv, ← Finset.mul_sum,
        mem_onesOrtho_iff_sum_eq_zero.mp hu, mul_zero]
    exact Int.cast_eq_zero.mp h0
  exact ⟨w, a, b, nsq_mul_matrixWeight_map_intCast hn N, ha, hb,
    hsum_zero a (svRowVec N_ℝ) ha (svRowVec_mem_onesOrtho N_ℝ),
    hsum_zero b (svColVec N_ℝ) hb (svColVec_mem_onesOrtho N_ℝ)⟩

/-- Quadratic form obstruction for `M = N^T N` over `ℤ`: for any integer factor `N` with
`M = N^T N`, `n^2 wt N` and `n^2 a_j`, `n^2 b_j` are integers summing to zero and satisfying
`n^4 wt M = n (n^2 wt N)^2 + ∑_j (n^2 a_j)^2`. -/
theorem quadratic_obstruction_of_eq_transpose_mul_self {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℤ} (hMN : M = Nᵀ * N) :
    let M_ℝ := M.map (Int.cast : ℤ → ℝ)
    let N_ℝ := N.map (Int.cast : ℤ → ℝ)
    ∃ (w : ℤ) (a b : Fin n → ℤ),
      (n : ℝ) ^ 2 * matrixWeight N_ℝ = w ∧
      (∀ j : Fin n, (n : ℝ) ^ 2 * svRowVec N_ℝ j = a j) ∧
      (∀ j : Fin n, (n : ℝ) ^ 2 * svColVec N_ℝ j = b j) ∧
      ∑ j : Fin n, a j = 0 ∧ ∑ j : Fin n, b j = 0 ∧
      (n : ℝ) ^ 4 * matrixWeight M_ℝ = ((n : ℤ) * w ^ 2 + ∑ j : Fin n, (a j) ^ 2 : ℤ) := by
  intro M_ℝ N_ℝ
  obtain ⟨w, a, b, hw, ha, hb, ha0, hb0⟩ := int_sv_components_of_int_matrix hn N
  refine ⟨w, a, b, hw, ha, hb, ha0, hb0, ?_⟩
  have hM_ℝ : M_ℝ = N_ℝᵀ * N_ℝ := by simp [M_ℝ, N_ℝ, hMN, map_intCast_transpose_mul_self]
  rw [n_pow_four_mul_matrixWeight_of_eq_transpose_mul_self hn hM_ℝ]
  dsimp [N_ℝ]; rw [hw]; simp_rw [ha]; push_cast; rfl

/-- Existential form of the integer quadratic form obstruction for `M = N^T N`. -/
theorem exists_quadratic_obstruction_of_exists_transpose_mul_self {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : ∃ N : Matrix (Fin n) (Fin n) ℤ, M = Nᵀ * N) :
    ∃ (w : ℤ) (a b : Fin n → ℤ),
      ∑ j : Fin n, a j = 0 ∧ ∑ j : Fin n, b j = 0 ∧
      (n : ℝ) ^ 4 * matrixWeight (M.map (Int.cast : ℤ → ℝ)) =
        ((n : ℤ) * w ^ 2 + ∑ j : Fin n, (a j) ^ 2 : ℤ) := by
  obtain ⟨N, hMN⟩ := hM
  obtain ⟨w, a, b, _, _, _, ha0, hb0, hq⟩ := quadratic_obstruction_of_eq_transpose_mul_self hn hMN
  exact ⟨w, a, b, ha0, hb0, hq⟩

/-- Quadratic form obstruction for `M = N^2` over `ℤ`: for any integer factor `N` with `M = N^2`,
`n^2 wt N` and `n^2 a_j`, `n^2 b_j` are integers summing to zero and satisfying
`n^4 wt M = n (n^2 wt N)^2 + ∑_j (n^2 a_j) (n^2 b_j)`. -/
theorem quadratic_obstruction_of_eq_sq {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℤ} (hMN : M = N ^ 2) :
    let M_ℝ := M.map (Int.cast : ℤ → ℝ)
    let N_ℝ := N.map (Int.cast : ℤ → ℝ)
    ∃ (w : ℤ) (a b : Fin n → ℤ),
      (n : ℝ) ^ 2 * matrixWeight N_ℝ = w ∧
      (∀ j : Fin n, (n : ℝ) ^ 2 * svRowVec N_ℝ j = a j) ∧
      (∀ j : Fin n, (n : ℝ) ^ 2 * svColVec N_ℝ j = b j) ∧
      ∑ j : Fin n, a j = 0 ∧ ∑ j : Fin n, b j = 0 ∧
      (n : ℝ) ^ 4 * matrixWeight M_ℝ = ((n : ℤ) * w ^ 2 + ∑ j : Fin n, a j * b j : ℤ) := by
  intro M_ℝ N_ℝ
  obtain ⟨w, a, b, hw, ha, hb, ha0, hb0⟩ := int_sv_components_of_int_matrix hn N
  refine ⟨w, a, b, hw, ha, hb, ha0, hb0, ?_⟩
  have hM_ℝ : M_ℝ = N_ℝ ^ 2 := by simp [M_ℝ, N_ℝ, hMN, map_intCast_sq]
  rw [n_pow_four_mul_matrixWeight_of_eq_sq hn hM_ℝ]
  dsimp [N_ℝ]; rw [hw]; simp_rw [ha, hb]; push_cast; rfl

/-- Non-sufficiency of the quadratic form obstruction: there exists a symmetric positive-definite
`2 × 2` integer matrix `M` (`![![4, -1], ![-1, 3]]`, with entry sum `5` and `det M = 11`) admitting
an integer solution `w = 3`, `a = ![1, -1]` (`a_0 + a_1 = 0`) to `2^4 wt M = 2 w^2 + ∑_j a_j^2`,
yet admitting no integer factorisation `M = N^T N` because `det M` is not an integer square. -/
theorem exists_posDef_int_matrix_quadratic_sol_not_factorizable :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.IsSymm ∧
      (M.map (Int.cast : ℤ → ℝ)).PosDef ∧
      (∃ (w : ℤ) (a : Fin 2 → ℤ),
        ∑ j : Fin 2, a j = 0 ∧
        (2 : ℝ) ^ 4 * matrixWeight (M.map (Int.cast : ℤ → ℝ)) =
          ((2 : ℤ) * w ^ 2 + ∑ j : Fin 2, (a j) ^ 2 : ℤ)) ∧
      ¬ ∃ N : Matrix (Fin 2) (Fin 2) ℤ, M = Nᵀ * N := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![(4 : ℤ), -1], ![-1, 3]]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    · change 0 < x ⬝ᵥ ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x)
      have hquad : x ⬝ᵥ ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) =
          3 * (x 0) ^ 2 + (x 0 - x 1) ^ 2 + 2 * (x 1) ^ 2 := by
        simp only [M, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.map_apply,
          Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
        ring
      rw [hquad]
      by_contra hle; push Not at hle
      have s1 := sq_nonneg (x 0); have s2 := sq_nonneg (x 0 - x 1); have s3 := sq_nonneg (x 1)
      have hx0 : x 0 = 0 := by nlinarith
      have hx1 : x 1 = 0 := by nlinarith
      exact hx (funext fun i ↦ by fin_cases i <;> dsimp <;> linarith)
  · refine ⟨3, ![1, -1], by decide, ?_⟩
    norm_num [M, matrixWeight_def, Fin.sum_univ_two]
  · rintro ⟨N, hMN⟩
    have hdet : M.det = (N.det) ^ 2 := by
      rw [hMN, Matrix.det_mul, Matrix.det_transpose, sq]
    have hMdet : M.det = 11 := by decide
    rw [hMdet] at hdet
    have hle : N.det ≤ 3 := by nlinarith
    have hge : -3 ≤ N.det := by nlinarith
    have hcases : N.det = -3 ∨ N.det = -2 ∨ N.det = -1 ∨ N.det = 0 ∨
        N.det = 1 ∨ N.det = 2 ∨ N.det = 3 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> simp [h] at hdet

/-! ### Reduced quadratic matrix equations for `N_0` and middle-factor square root -/

/-- Elimination of `b = svColVec N` from `M = N^T N` when `wt N ≠ 0`:
`b = (1 / (n wt N)) (y - N_0^T a)`. -/
theorem svColVec_eq_of_transpose_mul_self {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M = Nᵀ * N) (hw : matrixWeight N ≠ 0) :
    svColVec N =
      (1 / ((n : ℝ) * matrixWeight N)) • (svRowVec M - (svPartSZero N)ᵀ *ᵥ svRowVec N) := by
  have hnw : (n : ℝ) * matrixWeight N ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hw
  have hy : svRowVec M - (svPartSZero N)ᵀ *ᵥ svRowVec N =
      ((n : ℝ) * matrixWeight N) • svColVec N := by
    rw [hM, svRowVec_transpose_mul_self hn N, add_sub_cancel_left]
  rw [hy, smul_smul, one_div_mul_cancel hnw, one_smul]

private theorem vecMulVec_mulVec_eq {n : ℕ} (a b u : Fin n → ℝ) :
    Matrix.vecMulVec a b *ᵥ u = (b ⬝ᵥ u) • a := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem vecMulVec_mul_vecMulVec_eq {n : ℕ} (a b c d : Fin n → ℝ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem mul_vecMulVec_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    M * Matrix.vecMulVec a b = Matrix.vecMulVec (M *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem vecMulVec_mul_eq {n : ℕ} (a b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vecMulVec a b * M = Matrix.vecMulVec a (Mᵀ *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.transpose_apply,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reduced quadratic matrix equation for `N_0 = svPartSZero N` when `M = N^T N`:
`N_0^T (a a^T + n w_N^2 I_n) N_0 - (N_0^T a) y^T - y (N_0^T a)^T = n w_N^2 M_0 - y y^T`. -/
theorem quadratic_matrix_eq_svPartSZero {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M = Nᵀ * N) :
    let a := svRowVec N
    let y := svRowVec M
    let N₀ := svPartSZero N
    let M₀ := svPartSZero M
    let w_N := matrixWeight N
    N₀ᵀ * (Matrix.vecMulVec a a + ((n : ℝ) * w_N ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) * N₀ -
        Matrix.vecMulVec (N₀ᵀ *ᵥ a) y - Matrix.vecMulVec y (N₀ᵀ *ᵥ a) =
      ((n : ℝ) * w_N ^ 2) • M₀ - Matrix.vecMulVec y y := by
  intro a y N₀ M₀ w_N
  have hy : y = N₀ᵀ *ᵥ a + ((n : ℝ) * w_N) • svColVec N := by
    dsimp [y, N₀, a, w_N]; rw [hM, svRowVec_transpose_mul_self hn N]
  have hM₀ : M₀ = N₀ᵀ * N₀ + (n : ℝ) • Matrix.vecMulVec (svColVec N) (svColVec N) := by
    dsimp [M₀, N₀]; rw [hM, svPartSZero_transpose_mul_self hn N]
  have hN₀a : N₀ᵀ * Matrix.vecMulVec a a * N₀ = Matrix.vecMulVec (N₀ᵀ *ᵥ a) (N₀ᵀ *ᵥ a) := by
    rw [mul_vecMulVec_eq, vecMulVec_mul_eq]
  ext i j
  have hterm := congrFun (congrFun hN₀a i) j
  have hyi := congrFun hy i
  have hyj := congrFun hy j
  have hM₀ij := congrFun (congrFun hM₀ i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply] at hterm hyi hyj hM₀ij ⊢
  rw [hterm, hyi, hyj, hM₀ij]
  ring

private theorem dotProduct_self_add_n_mul_sq_pos {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    {w_N : ℝ} (hw : w_N ≠ 0) : 0 < a ⬝ᵥ a + (n : ℝ) * w_N ^ 2 := by
  have ha0 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (a i)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hwpos : 0 < w_N ^ 2 := sq_pos_of_ne_zero hw
  nlinarith

private theorem mid_mul_rank_one_identities {n : ℕ} (a y : Fin n → ℝ) {c : ℝ}
    (hD : a ⬝ᵥ a + c ≠ 0) :
    let D := a ⬝ᵥ a + c
    let A_mid := Matrix.vecMulVec a a + c • (1 : Matrix (Fin n) (Fin n) ℝ)
    let K := D⁻¹ • Matrix.vecMulVec a y
    A_mid * K = Matrix.vecMulVec a y ∧
      Kᵀ * A_mid = Matrix.vecMulVec y a ∧
      Kᵀ * A_mid * K = (D⁻¹ * (a ⬝ᵥ a)) • Matrix.vecMulVec y y := by
  intro D A_mid K
  have hA_a : A_mid *ᵥ a = D • a := by
    simp only [A_mid, D, Matrix.add_mulVec, vecMulVec_mulVec_eq, Matrix.smul_mulVec,
      Matrix.one_mulVec, add_smul]
  have hAK : A_mid * K = Matrix.vecMulVec a y := by
    dsimp [K]
    rw [Matrix.mul_smul, mul_vecMulVec_eq, hA_a, Matrix.smul_vecMulVec, smul_smul,
      inv_mul_cancel₀ hD, one_smul]
  have hKA : Kᵀ * A_mid = Matrix.vecMulVec y a := by
    have hsymm : A_midᵀ = A_mid := by
      simp [A_mid, Matrix.transpose_add, Matrix.transpose_vecMulVec, Matrix.transpose_smul]
    rw [← Matrix.transpose_transpose (Kᵀ * A_mid), Matrix.transpose_mul,
      Matrix.transpose_transpose, hsymm, hAK, Matrix.transpose_vecMulVec]
  refine ⟨hAK, hKA, ?_⟩
  rw [hKA]; dsimp [K]; rw [Matrix.mul_smul, vecMulVec_mul_vecMulVec_eq, smul_smul]

/-- Repaired completed-square matrix equation for `L = N_0 - D^{-1} a y^T` (with
`D = a ⬝ᵥ a + n w_N^2`) when `M = N^T N` and `w_N ≠ 0`:
`L^T (a a^T + n w_N^2 I_n) L = n w_N^2 (M_0 - D^{-1} y y^T)`. -/
theorem completed_square_matrix_eq_svPartSZero {n : ℕ} (hn : 0 < n)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M = Nᵀ * N) (hw : matrixWeight N ≠ 0) :
    let a := svRowVec N; let y := svRowVec M
    let N₀ := svPartSZero N; let M₀ := svPartSZero M; let w_N := matrixWeight N
    let D := a ⬝ᵥ a + (n : ℝ) * w_N ^ 2
    let L := N₀ - D⁻¹ • Matrix.vecMulVec a y
    Lᵀ * (Matrix.vecMulVec a a + ((n : ℝ) * w_N ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) * L =
      ((n : ℝ) * w_N ^ 2) • (M₀ - D⁻¹ • Matrix.vecMulVec y y) := by
  intro a y N₀ M₀ w_N D L
  have hD : D ≠ 0 := (dotProduct_self_add_n_mul_sq_pos hn a hw).ne'
  obtain ⟨hAK, hKA, hKAK⟩ := mid_mul_rank_one_identities a y hD
  let A_mid := Matrix.vecMulVec a a + ((n : ℝ) * w_N ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let K := D⁻¹ • Matrix.vecMulVec a y
  have hL_exp : Lᵀ * A_mid * L =
      (N₀ᵀ * A_mid * N₀ - Matrix.vecMulVec (N₀ᵀ *ᵥ a) y - Matrix.vecMulVec y (N₀ᵀ *ᵥ a)) +
        (D⁻¹ * (a ⬝ᵥ a)) • Matrix.vecMulVec y y := by
    calc
      Lᵀ * A_mid * L = (N₀ᵀ * A_mid - Kᵀ * A_mid) * (N₀ - K) := by
        change (N₀ - K)ᵀ * A_mid * (N₀ - K) = _; rw [Matrix.transpose_sub, Matrix.sub_mul]
      _ = N₀ᵀ * A_mid * N₀ - N₀ᵀ * (A_mid * K) - (Kᵀ * A_mid) * N₀ + Kᵀ * A_mid * K := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc N₀ᵀ A_mid K]; abel
      _ = (N₀ᵀ * A_mid * N₀ - Matrix.vecMulVec (N₀ᵀ *ᵥ a) y - Matrix.vecMulVec y (N₀ᵀ *ᵥ a)) +
          (D⁻¹ * (a ⬝ᵥ a)) • Matrix.vecMulVec y y := by
        rw [hKAK, hAK, hKA, mul_vecMulVec_eq, vecMulVec_mul_eq]
  rw [hL_exp, quadratic_matrix_eq_svPartSZero hn hM]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  have hscalar : D⁻¹ * (a ⬝ᵥ a) - 1 = -(((n : ℝ) * w_N ^ 2) * D⁻¹) := by
    have hD_def : a ⬝ᵥ a = D - (n : ℝ) * w_N ^ 2 := by dsimp [D]; ring
    rw [hD_def]; field_simp [hD]; ring
  calc
    (n : ℝ) * w_N ^ 2 * M₀ i j - y i * y j + D⁻¹ * (a ⬝ᵥ a) * (y i * y j) =
        (n : ℝ) * w_N ^ 2 * M₀ i j + (D⁻¹ * (a ⬝ᵥ a) - 1) * (y i * y j) := by ring
    _ = (n : ℝ) * w_N ^ 2 * (M₀ i j - D⁻¹ * (y i * y j)) := by rw [hscalar]; ring

/-- Counterexample on the Wilson factorization `W = Z^T Z` confirming that the unedited signs
`L_unedited = N_0 + D^{-1} a y^T` and `n w_N^2 (M_0 + D^{-1} y y^T)` do not satisfy the
completed-square identity. -/
theorem wilson_qform4a_unedited_signs_ne :
    let M := wilsonMatrix.map (Int.cast : ℤ → ℝ); let N := wilsonFactorZ.map (Int.cast : ℤ → ℝ)
    let a := svRowVec N; let y := svRowVec M
    let N₀ := svPartSZero N; let M₀ := svPartSZero M; let w_N := matrixWeight N
    let D := a ⬝ᵥ a + (4 : ℝ) * w_N ^ 2
    let L_unedited := N₀ + D⁻¹ • Matrix.vecMulVec a y
    L_uneditedᵀ * (Matrix.vecMulVec a a + ((4 : ℝ) * w_N ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
        L_unedited ≠
      ((4 : ℝ) * w_N ^ 2) • (M₀ + D⁻¹ • Matrix.vecMulVec y y) := by
  intro M N a y N₀ M₀ w_N D L_unedited h
  have hMN : M = Nᵀ * N := by
    simpa [M, N, map_intCast_transpose_mul_self] using
      congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) wilsonFactorZ_transpose_mul_self.symm
  have hw : w_N ≠ 0 := by rw [show w_N = 19 / 16 from matrixWeight_wilsonFactorZ_real]; norm_num
  have hD : D ≠ 0 := (dotProduct_self_add_n_mul_sq_pos (by decide : 0 < 4) a hw).ne'
  obtain ⟨hAK, hKA, hKAK⟩ := mid_mul_rank_one_identities a y hD
  let A_mid := Matrix.vecMulVec a a + ((4 : ℝ) * w_N ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  let K := D⁻¹ • Matrix.vecMulVec a y
  have hL_exp : L_uneditedᵀ * A_mid * L_unedited =
      (N₀ᵀ * A_mid * N₀ - Matrix.vecMulVec (N₀ᵀ *ᵥ a) y - Matrix.vecMulVec y (N₀ᵀ *ᵥ a)) +
        (2 : ℝ) • (Matrix.vecMulVec (N₀ᵀ *ᵥ a) y + Matrix.vecMulVec y (N₀ᵀ *ᵥ a)) +
        (D⁻¹ * (a ⬝ᵥ a)) • Matrix.vecMulVec y y := by
    calc
      L_uneditedᵀ * A_mid * L_unedited = (N₀ᵀ * A_mid + Kᵀ * A_mid) * (N₀ + K) := by
        change (N₀ + K)ᵀ * A_mid * (N₀ + K) = _; rw [Matrix.transpose_add, Matrix.add_mul]
      _ = N₀ᵀ * A_mid * N₀ + N₀ᵀ * (A_mid * K) + (Kᵀ * A_mid) * N₀ + Kᵀ * A_mid * K := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc N₀ᵀ A_mid K]; abel
      _ = (N₀ᵀ * A_mid * N₀ - Matrix.vecMulVec (N₀ᵀ *ᵥ a) y - Matrix.vecMulVec y (N₀ᵀ *ᵥ a)) +
          (2 : ℝ) • (Matrix.vecMulVec (N₀ᵀ *ᵥ a) y + Matrix.vecMulVec y (N₀ᵀ *ᵥ a)) +
          (D⁻¹ * (a ⬝ᵥ a)) • Matrix.vecMulVec y y := by
        rw [hKAK, hAK, hKA, mul_vecMulVec_eq, vecMulVec_mul_eq, two_smul]; abel
  have hq : N₀ᵀ * A_mid * N₀ - Matrix.vecMulVec (N₀ᵀ *ᵥ a) y - Matrix.vecMulVec y (N₀ᵀ *ᵥ a) =
      ((4 : ℝ) * w_N ^ 2) • M₀ - Matrix.vecMulVec y y := by
    simpa [A_mid, N₀, M₀, a, y, w_N] using quadratic_matrix_eq_svPartSZero (by decide : 0 < 4) hMN
  change L_uneditedᵀ * A_mid * L_unedited = _ at h
  rw [hL_exp, hq] at h
  have h00 := congrFun (congrFun h 0) 0
  have hy_eq : y = (16 : ℝ)⁻¹ • ![(-27 : ℝ), 9, 13, 5] := by
    dsimp [y, M]; rw [← sixteen_smul_svRowVec_wilsonMatrix, inv_smul_smul₀ (by norm_num)]
  have hD_M : D = matrixWeight M := by
    simpa [D, a, w_N, ← hMN] using (matrixWeight_transpose_mul_self (by decide : 0 < 4) N).symm
  have hD_val : D = 119 / 16 := hD_M.trans matrixWeight_wilsonMatrix_real
  have hw_val : w_N = 19 / 16 := matrixWeight_wilsonFactorZ_real
  have ha_val : a ⬝ᵥ a = D - (4 : ℝ) * w_N ^ 2 := by dsimp [D]; ring
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply] at h00
  have hu0 : (N₀ᵀ *ᵥ a) 0 = 25 / 64 := by
    dsimp [N₀, a, N]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four,
      svRowVec_wilsonFactorZ_eq, sixteen_smul_svPartSZero_wilsonFactorZ_entry]
    norm_num [Matrix.of_apply]
  have hy0 : y 0 = -27 / 16 := by rw [hy_eq]; norm_num
  rw [ha_val, hD_val, hw_val, hu0, hy0] at h00
  linarith

private theorem dotProduct_self_pos_of_ne_zero {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) :
    0 < a ⬝ᵥ a := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, a i ≠ 0 := Function.ne_iff.mp ha
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (a j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Symmetric positive definiteness of `a a^T + n w_N^2 I_n` when `0 < n` and `w_N ≠ 0`. -/
theorem posDef_vecMulVec_add_smul_one {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    {w_N : ℝ} (hw : w_N ≠ 0) :
    (Matrix.vecMulVec a a + ((n : ℝ) * w_N ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_add,
      Matrix.transpose_vecMulVec, Matrix.transpose_smul, Matrix.transpose_one]
  · change 0 < x ⬝ᵥ ((Matrix.vecMulVec a a + ((n : ℝ) * w_N ^ 2) • 1) *ᵥ x)
    rw [Matrix.add_mulVec, vecMulVec_mulVec_eq, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm x a]
    have h1 : 0 ≤ (a ⬝ᵥ x) * (a ⬝ᵥ x) := mul_self_nonneg (a ⬝ᵥ x)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hwpos : 0 < w_N ^ 2 := sq_pos_of_ne_zero hw
    have hxpos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
    have hprod : 0 < (n : ℝ) * w_N ^ 2 * (x ⬝ᵥ x) := mul_pos (mul_pos hnpos hwpos) hxpos
    linarith

/-- Explicit symmetric matrix square root
`A = √(n w_N^2) I_n + ((√(a^T a + n w_N^2) - √(n w_N^2)) / (a^T a)) a a^T` of
`a a^T + n w_N^2 I_n`. -/
noncomputable def midSqrtMatrix (n : ℕ) (a : Fin n → ℝ) (w_N : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Real.sqrt ((n : ℝ) * w_N ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2) - Real.sqrt ((n : ℝ) * w_N ^ 2)) / (a ⬝ᵥ a)) •
      Matrix.vecMulVec a a

/-- Definitional unfolding of `midSqrtMatrix`. -/
theorem midSqrtMatrix_def (n : ℕ) (a : Fin n → ℝ) (w_N : ℝ) :
    midSqrtMatrix n a w_N =
      Real.sqrt ((n : ℝ) * w_N ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2) - Real.sqrt ((n : ℝ) * w_N ^ 2)) / (a ⬝ᵥ a)) •
          Matrix.vecMulVec a a := by rfl

/-- Entrywise evaluation of `midSqrtMatrix n a w_N` at `(i, j)`. -/
@[simp, grind =] theorem midSqrtMatrix_apply (n : ℕ) (a : Fin n → ℝ) (w_N : ℝ) (i j : Fin n) :
    midSqrtMatrix n a w_N i j =
      Real.sqrt ((n : ℝ) * w_N ^ 2) * (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        ((Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2) - Real.sqrt ((n : ℝ) * w_N ^ 2)) / (a ⬝ᵥ a)) *
          (a i * a j) := by simp [midSqrtMatrix_def, Matrix.vecMulVec_apply]

/-- Explicit inverse
`A^{-1} = (1 / √(n w_N^2)) I_n + (1 / (a^T a)) (1 / √(a^T a + n w_N^2) - 1 / √(n w_N^2)) a a^T`
of `midSqrtMatrix n a w_N`. -/
noncomputable def midSqrtInvMatrix (n : ℕ) (a : Fin n → ℝ) (w_N : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt ((n : ℝ) * w_N ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((1 / (a ⬝ᵥ a)) *
      (1 / Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2) - 1 / Real.sqrt ((n : ℝ) * w_N ^ 2))) •
      Matrix.vecMulVec a a

/-- Definitional unfolding of `midSqrtInvMatrix`. -/
theorem midSqrtInvMatrix_def (n : ℕ) (a : Fin n → ℝ) (w_N : ℝ) :
    midSqrtInvMatrix n a w_N =
      (1 / Real.sqrt ((n : ℝ) * w_N ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((1 / (a ⬝ᵥ a)) *
          (1 / Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2) - 1 / Real.sqrt ((n : ℝ) * w_N ^ 2))) •
          Matrix.vecMulVec a a := by rfl

/-- Entrywise evaluation of `midSqrtInvMatrix n a w_N` at `(i, j)`. -/
@[simp, grind =] theorem midSqrtInvMatrix_apply (n : ℕ) (a : Fin n → ℝ) (w_N : ℝ) (i j : Fin n) :
    midSqrtInvMatrix n a w_N i j =
      (1 / Real.sqrt ((n : ℝ) * w_N ^ 2)) * (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        ((1 / (a ⬝ᵥ a)) *
          (1 / Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2) - 1 / Real.sqrt ((n : ℝ) * w_N ^ 2))) *
          (a i * a j) := by simp [midSqrtInvMatrix_def, Matrix.vecMulVec_apply]

private theorem smul_one_add_vecMulVec_mul {n : ℕ} (a : Fin n → ℝ) (c₁ c₂ d₁ d₂ : ℝ) :
    (c₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + c₂ • Matrix.vecMulVec a a) *
        (d₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + d₂ • Matrix.vecMulVec a a) =
      (c₁ * d₁) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (c₁ * d₂ + c₂ * d₁ + c₂ * d₂ * (a ⬝ᵥ a)) • Matrix.vecMulVec a a := by
  rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec_eq,
    smul_smul, smul_smul, add_assoc, ← add_smul, ← add_smul]
  congr 2; ring

/-- The middle-factor square root matrix `midSqrtMatrix n a w_N` is symmetric. -/
theorem midSqrtMatrix_isSymm (n : ℕ) (a : Fin n → ℝ) (w_N : ℝ) :
    (midSqrtMatrix n a w_N).IsSymm := by
  rw [Matrix.IsSymm, midSqrtMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- Square-root factorization `A^T A = a a^T + n w_N^2 I_n` for `A = midSqrtMatrix n a w_N`. -/
theorem midSqrtMatrix_transpose_mul_self {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) (w_N : ℝ) :
    (midSqrtMatrix n a w_N)ᵀ * midSqrtMatrix n a w_N =
      Matrix.vecMulVec a a + ((n : ℝ) * w_N ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hq : a ⬝ᵥ a ≠ 0 := (dotProduct_self_pos_of_ne_zero ha).ne'
  have hs0_nonneg : 0 ≤ (n : ℝ) * w_N ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg w_N)
  have hs1_nonneg : 0 ≤ a ⬝ᵥ a + (n : ℝ) * w_N ^ 2 :=
    add_nonneg (dotProduct_self_pos_of_ne_zero ha).le hs0_nonneg
  rw [(midSqrtMatrix_isSymm n a w_N).eq, midSqrtMatrix_def, smul_one_add_vecMulVec_mul]
  set s₀ := Real.sqrt ((n : ℝ) * w_N ^ 2); set s₁ := Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2)
  have h1 : s₀ * s₀ = (n : ℝ) * w_N ^ 2 := Real.mul_self_sqrt hs0_nonneg
  have hsq1 : s₁ ^ 2 = a ⬝ᵥ a + (n : ℝ) * w_N ^ 2 := Real.sq_sqrt hs1_nonneg
  have hsq0 : s₀ ^ 2 = (n : ℝ) * w_N ^ 2 := Real.sq_sqrt hs0_nonneg
  have hnum : 2 * s₀ * (s₁ - s₀) + (s₁ - s₀) ^ 2 = a ⬝ᵥ a := by
    calc 2 * s₀ * (s₁ - s₀) + (s₁ - s₀) ^ 2 = s₁ ^ 2 - s₀ ^ 2 := by ring
      _ = a ⬝ᵥ a := by rw [hsq1, hsq0]; ring
  have h2 : s₀ * ((s₁ - s₀) / (a ⬝ᵥ a)) + ((s₁ - s₀) / (a ⬝ᵥ a)) * s₀ +
      ((s₁ - s₀) / (a ⬝ᵥ a)) * ((s₁ - s₀) / (a ⬝ᵥ a)) * (a ⬝ᵥ a) = 1 := by
    calc s₀ * ((s₁ - s₀) / (a ⬝ᵥ a)) + ((s₁ - s₀) / (a ⬝ᵥ a)) * s₀ +
          ((s₁ - s₀) / (a ⬝ᵥ a)) * ((s₁ - s₀) / (a ⬝ᵥ a)) * (a ⬝ᵥ a) =
        (2 * s₀ * (s₁ - s₀) + (s₁ - s₀) ^ 2) / (a ⬝ᵥ a) := by field_simp [hq]; ring
      _ = 1 := by rw [hnum, div_self hq]
  rw [h1, h2, one_smul, add_comm]

/-- Right-inverse identity `midSqrtMatrix n a w_N * midSqrtInvMatrix n a w_N = 1` when `0 < n`,
`a ≠ 0`, and `w_N ≠ 0`. -/
theorem midSqrtMatrix_mul_midSqrtInvMatrix {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : a ≠ 0)
    {w_N : ℝ} (hw : w_N ≠ 0) :
    midSqrtMatrix n a w_N * midSqrtInvMatrix n a w_N = 1 := by
  have hq : a ⬝ᵥ a ≠ 0 := (dotProduct_self_pos_of_ne_zero ha).ne'
  have hs0_pos : 0 < (n : ℝ) * w_N ^ 2 := mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_ne_zero hw)
  have hs1_pos : 0 < a ⬝ᵥ a + (n : ℝ) * w_N ^ 2 := dotProduct_self_add_n_mul_sq_pos hn a hw
  have hs0 : Real.sqrt ((n : ℝ) * w_N ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs0_pos).ne'
  have hs1 : Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs1_pos).ne'
  rw [midSqrtMatrix_def, midSqrtInvMatrix_def, smul_one_add_vecMulVec_mul]
  set s₀ := Real.sqrt ((n : ℝ) * w_N ^ 2); set s₁ := Real.sqrt (a ⬝ᵥ a + (n : ℝ) * w_N ^ 2)
  have h1 : s₀ * (1 / s₀) = 1 := mul_one_div_cancel hs0
  have h2 : s₀ * ((1 / (a ⬝ᵥ a)) * (1 / s₁ - 1 / s₀)) + ((s₁ - s₀) / (a ⬝ᵥ a)) * (1 / s₀) +
      ((s₁ - s₀) / (a ⬝ᵥ a)) * ((1 / (a ⬝ᵥ a)) * (1 / s₁ - 1 / s₀)) * (a ⬝ᵥ a) = 0 := by
    field_simp [hq, hs0, hs1]; ring
  rw [h1, h2, one_smul, zero_smul, add_zero]

/-- Left-inverse identity `midSqrtInvMatrix n a w_N * midSqrtMatrix n a w_N = 1` when `0 < n`,
`a ≠ 0`, and `w_N ≠ 0`. -/
theorem midSqrtInvMatrix_mul_midSqrtMatrix {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} (ha : a ≠ 0)
    {w_N : ℝ} (hw : w_N ≠ 0) :
    midSqrtInvMatrix n a w_N * midSqrtMatrix n a w_N = 1 :=
  mul_eq_one_comm.mp (midSqrtMatrix_mul_midSqrtInvMatrix hn ha hw)

/-! ### Signed permutation matrices and classification of Wilson matrix factorisations -/

/-- Weight-obstruction quadratic form
`2 w^2 + x_1^2 + x_1 x_2 + x_1 x_3 + x_2^2 + x_2 x_3 + x_3^2` associated with factorisations
`N^T N = W` of the Wilson matrix. -/
def wilsonQuadForm (w x₁ x₂ x₃ : ℤ) : ℤ :=
  2 * w ^ 2 + x₁ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ ^ 2 + x₂ * x₃ + x₃ ^ 2

/-- Definitional unfolding of `wilsonQuadForm`. -/
theorem wilsonQuadForm_def (w x₁ x₂ x₃ : ℤ) :
    wilsonQuadForm w x₁ x₂ x₃ =
      2 * w ^ 2 + x₁ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ ^ 2 + x₂ * x₃ + x₃ ^ 2 := by rfl

/-- Evaluation of `wilsonQuadForm w x₁ x₂ x₃`. -/
@[simp, grind =] theorem wilsonQuadForm_apply (w x₁ x₂ x₃ : ℤ) :
    wilsonQuadForm w x₁ x₂ x₃ =
      2 * w ^ 2 + x₁ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ ^ 2 + x₂ * x₃ + x₃ ^ 2 := by rfl

/-- Every integer factorisation `N^T N = wilsonMatrix` produces an integer solution of
`wilsonQuadForm w (x 0) (x 1) (x 2) = 952` via `w = ∑_{i, j} N_{i, j}` and
`x_i = 4 (∑_j N_{i, j}) - w`. -/
theorem wilsonQuadForm_eq_952_of_transpose_mul_self {N : Matrix (Fin 4) (Fin 4) ℤ}
    (hN : Nᵀ * N = wilsonMatrix) :
    let w : ℤ := ∑ i : Fin 4, ∑ j : Fin 4, N i j
    let x : Fin 4 → ℤ := fun i ↦ 4 * (∑ j : Fin 4, N i j) - w
    wilsonQuadForm w (x 0) (x 1) (x 2) = 952 := by
  intro w x
  let W_ℝ := wilsonMatrix.map (Int.cast : ℤ → ℝ)
  let N_ℝ := N.map (Int.cast : ℤ → ℝ)
  have hWN : W_ℝ = N_ℝᵀ * N_ℝ := by
    simpa [W_ℝ, N_ℝ, map_intCast_transpose_mul_self] using
      congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) hN.symm
  have hw : (4 : ℝ) ^ 2 * matrixWeight N_ℝ = w := nsq_mul_matrixWeight_map_intCast (by decide) N
  have hx : ∀ j : Fin 4, (4 : ℝ) ^ 2 * svRowVec N_ℝ j = x j := by
    intro j; simpa [N_ℝ, x, w] using nsq_mul_svRowVec_map_intCast (K := ℝ) N j
  have hx_sum : x 0 + x 1 + x 2 + x 3 = 0 := by
    simp only [x, w, Fin.sum_univ_four]; ring
  have hwt_real : (4 : ℝ) ^ 4 * matrixWeight W_ℝ = 1904 := by
    rw [show matrixWeight W_ℝ = 119 / 16 from matrixWeight_wilsonMatrix_real]; norm_num
  have hquad_real := n_pow_four_mul_matrixWeight_of_eq_transpose_mul_self (by decide : 0 < 4) hWN
  simp only [Nat.cast_ofNat] at hw hx hquad_real
  rw [hwt_real, hw] at hquad_real
  simp_rw [hx, Fin.sum_univ_four] at hquad_real
  have hquad_int : 4 * w ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = 1904 := by
    exact_mod_cast (by linarith :
      (4 : ℝ) * (w : ℝ) ^ 2 + (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2 =
        1904)
  have hx3 : x 3 = -(x 0 + x 1 + x 2) := by omega
  rw [hx3] at hquad_int
  have htwo : 2 * wilsonQuadForm w (x 0) (x 1) (x 2) = 1904 := by
    rw [wilsonQuadForm_def]; linarith [show 4 * w ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 +
      (-(x 0 + x 1 + x 2)) ^ 2 = 2 * (2 * w ^ 2 + (x 0) ^ 2 + x 0 * x 1 + x 0 * x 2 +
        (x 1) ^ 2 + x 1 * x 2 + (x 2) ^ 2) by ring]
  omega

/-- The tuple `(w, x₁, x₂, x₃) = (19, 17, 1, -7)` associated with the Wilson factor `Z` satisfies
`wilsonQuadForm 19 17 1 (-7) = 952`. -/
theorem wilsonQuadForm_sol_Z : wilsonQuadForm 19 17 1 (-7) = 952 := by decide

/-- The tuple `(w, x₁, x₂, x₃) = (18, -8, 20, -12)` associated with the rational Wilson factor `Z'`
satisfies `wilsonQuadForm 18 (-8) 20 (-12) = 952`. -/
theorem wilsonQuadForm_sol_ZPrime : wilsonQuadForm 18 (-8) 20 (-12) = 952 := by decide

/-- The tuple `(w, x₁, x₂, x₃) = (19, 11, 7, -1)` associated with the rational Wilson factor `Z''`
satisfies `wilsonQuadForm 19 11 7 (-1) = 952`. -/
theorem wilsonQuadForm_sol_ZDoublePrime : wilsonQuadForm 19 11 7 (-1) = 952 := by decide

/-- An `n × n` integer matrix `U` is a signed permutation matrix if each row and each column has a
unique nonzero entry and every entry lies in `{0, 1, -1}`. -/
def IsSignedPermMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i : Fin n, ∃! j : Fin n, U i j ≠ 0) ∧
    (∀ j : Fin n, ∃! i : Fin n, U i j ≠ 0) ∧
    ∀ i j : Fin n, U i j = 0 ∨ U i j = 1 ∨ U i j = -1

/-- Definitional unfolding of `IsSignedPermMatrix`. -/
theorem isSignedPermMatrix_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    IsSignedPermMatrix U =
      ((∀ i : Fin n, ∃! j : Fin n, U i j ≠ 0) ∧ (∀ j : Fin n, ∃! i : Fin n, U i j ≠ 0) ∧
        ∀ i j : Fin n, U i j = 0 ∨ U i j = 1 ∨ U i j = -1) := by rfl

/-- Characterization of `IsSignedPermMatrix U` by unique nonzero row and column entries in
`{0, 1, -1}`. -/
@[simp, grind =] theorem isSignedPermMatrix_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} :
    IsSignedPermMatrix U ↔
      (∀ i : Fin n, ∃! j : Fin n, U i j ≠ 0) ∧ (∀ j : Fin n, ∃! i : Fin n, U i j ≠ 0) ∧
        ∀ i j : Fin n, U i j = 0 ∨ U i j = 1 ∨ U i j = -1 := by rfl

private theorem unique_nz_and_pm_one_of_sum_sq_eq_one {n : ℕ} {v : Fin n → ℤ}
    (h : ∑ i : Fin n, (v i) ^ 2 = 1) :
    (∃! i : Fin n, v i ≠ 0) ∧ ∀ i : Fin n, v i = 0 ∨ v i = 1 ∨ v i = -1 := by
  have hle_one : ∀ i : Fin n, (v i) ^ 2 ≤ 1 := fun i ↦
    h ▸ Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
  have hentry : ∀ i : Fin n, v i = 0 ∨ v i = 1 ∨ v i = -1 := fun i ↦ by
    have hi := hle_one i; have h1 : v i ≤ 1 := by nlinarith
    have h2 : -1 ≤ v i := by nlinarith
    omega
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at h
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨⟨i₀, hi₀, fun i hi ↦ ?_⟩, hentry⟩
  by_contra hne
  have hi₀_sq : 1 ≤ (v i₀) ^ 2 := by
    rcases hentry i₀ with h0 | h1 | hm1 <;> [exact (hi₀ h0).elim; simp [h1]; simp [hm1]]
  have hi_sq : 1 ≤ (v i) ^ 2 := by
    rcases hentry i with h0 | h1 | hm1 <;> [exact (hi h0).elim; simp [h1]; simp [hm1]]
  have htwo :=
    Finset.add_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i) (Finset.mem_univ i₀) hne
  linarith

/-- Characterization of integer orthogonal matrices: `U` is a signed permutation matrix if and only
if `U^T U = 1`. -/
theorem isSignedPermMatrix_iff_transpose_mul_self_eq_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} :
    IsSignedPermMatrix U ↔ Uᵀ * U = 1 := by
  constructor
  · rintro ⟨hrow, hcol, hentry⟩
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      obtain ⟨i₀, hi₀_ne, hi₀_uniq⟩ := hcol j
      rw [Finset.sum_eq_single i₀]
      · rcases hentry i₀ j with h0 | h1 | hm1 <;> [exact (hi₀_ne h0).elim; simp [h1]; simp [hm1]]
      · intro i _ hi_ne
        have hzero : U i j = 0 := by by_contra hnz; exact hi_ne (hi₀_uniq i hnz)
        simp [hzero]
      · intro habs; exact (habs (Finset.mem_univ i₀)).elim
    · rw [ite_eq_right hjk]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      obtain ⟨c, _, hc_uniq⟩ := hrow i
      by_cases hij : U i j = 0
      · simp [hij]
      · have hik : U i k = 0 := by
          by_contra hik_nz; exact hjk ((hc_uniq j hij).trans (hc_uniq k hik_nz).symm)
        simp [hik]
  · intro hUTU
    have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
    have hcol_all : ∀ j : Fin n,
        (∃! i : Fin n, U i j ≠ 0) ∧ ∀ i : Fin n, U i j = 0 ∨ U i j = 1 ∨ U i j = -1 := fun j ↦ by
      have hjj := congrFun (congrFun hUTU j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        ← sq] at hjj
      exact unique_nz_and_pm_one_of_sum_sq_eq_one hjj
    have hrow_all : ∀ i : Fin n, ∃! j : Fin n, U i j ≠ 0 := fun i ↦ by
      have hii := congrFun (congrFun hUUT i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
        ← sq] at hii
      exact (unique_nz_and_pm_one_of_sum_sq_eq_one hii).1
    exact ⟨hrow_all, fun j ↦ (hcol_all j).1, fun i j ↦ (hcol_all j).2 i⟩

/-- Any two integer factorisations `N^T N = M` and `N'^T N' = M` of a unimodular matrix `det M = 1`
differ by left multiplication by a signed permutation matrix `U`. -/
theorem exists_signedPermMatrix_mul_eq_of_det_eq_one {n : ℕ}
    {M N N' : Matrix (Fin n) (Fin n) ℤ} (hdet : M.det = 1) (hN : Nᵀ * N = M)
    (hN' : N'ᵀ * N' = M) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, Uᵀ * U = 1 ∧ IsSignedPermMatrix U ∧ N' = U * N := by
  have hNdet : Nᵀ.det * N.det = 1 := by rw [← Matrix.det_mul, hN, hdet]
  have hunit : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨N.det, Nᵀ.det, mul_comm Nᵀ.det N.det ▸ hNdet, hNdet⟩, rfl⟩
  obtain ⟨u, hu⟩ := hunit
  let Ninv : Matrix (Fin n) (Fin n) ℤ := ↑u⁻¹
  have hNNinv : N * Ninv = 1 := by dsimp [Ninv]; rw [← hu, Units.mul_inv]
  have hNinvN : Ninv * N = 1 := by dsimp [Ninv]; rw [← hu, Units.inv_mul]
  let U : Matrix (Fin n) (Fin n) ℤ := N' * Ninv
  have hUN : N' = U * N := by dsimp [U]; rw [Matrix.mul_assoc, hNinvN, Matrix.mul_one]
  have hinvT : Ninvᵀ * Nᵀ = 1 := by rw [← Matrix.transpose_mul, hNNinv, Matrix.transpose_one]
  have hUTU : Uᵀ * U = 1 := by
    dsimp [U]
    calc
      (N' * Ninv)ᵀ * (N' * Ninv) = Ninvᵀ * ((N'ᵀ * N') * Ninv) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Ninvᵀ * Nᵀ) * (N * Ninv) := by
        rw [hN', ← hN]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinvT, hNNinv, Matrix.mul_one]
  exact ⟨U, hUTU, isSignedPermMatrix_iff_transpose_mul_self_eq_one.mpr hUTU, hUN⟩

/-- Second rational factor representative `Z'` satisfying `Z'^T Z' = W`
(`(w, x) = (18, -8, 20, -12)`). -/
def wilsonFactorZPrime : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![![1 / 2, 1, 0, 1], ![3 / 2, 2, 3, 3], ![1 / 2, 1, 0, 0], ![3 / 2, 2, 1, 0]]

/-- Definitional unfolding of `wilsonFactorZPrime`. -/
theorem wilsonFactorZPrime_def :
    wilsonFactorZPrime =
      Matrix.of ![![1 / 2, 1, 0, 1], ![3 / 2, 2, 3, 3], ![1 / 2, 1, 0, 0], ![3 / 2, 2, 1, 0]] := by
  rfl

/-- Third rational factor representative `Z''` satisfying `Z''^T Z'' = W`
(`(w, x) = (19, 11, 7, -1)`). -/
def wilsonFactorZDoublePrime : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![![3 / 2, 2, 2, 2], ![3 / 2, 2, 2, 1], ![1 / 2, 1, 1, 2], ![-1 / 2, -1, 1, 1]]

/-- Definitional unfolding of `wilsonFactorZDoublePrime`. -/
theorem wilsonFactorZDoublePrime_def :
    wilsonFactorZDoublePrime = Matrix.of
      ![![3 / 2, 2, 2, 2], ![3 / 2, 2, 2, 1], ![1 / 2, 1, 1, 2], ![-1 / 2, -1, 1, 1]] := by
  rfl

/-- Rational Cholesky-type factorisation `Z'^T Z' = W`. -/
theorem wilsonFactorZPrime_transpose_mul_self :
    wilsonFactorZPrimeᵀ * wilsonFactorZPrime = wilsonMatrix.map (Int.cast : ℤ → ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [wilsonFactorZPrime_def, wilsonMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- Rational Cholesky-type factorisation `Z''^T Z'' = W`. -/
theorem wilsonFactorZDoublePrime_transpose_mul_self :
    wilsonFactorZDoublePrimeᵀ * wilsonFactorZDoublePrime = wilsonMatrix.map (Int.cast : ℤ → ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [wilsonFactorZDoublePrime_def, wilsonMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- Scaled matrix weight `16 * matrixWeight wilsonFactorZPrime = 18` of the rational Wilson factor
`Z'`. -/
theorem sixteen_mul_matrixWeight_wilsonFactorZPrime :
    (16 : ℚ) * matrixWeight wilsonFactorZPrime = 18 := by
  norm_num [matrixWeight_def, wilsonFactorZPrime_def, Fin.sum_univ_four]

/-- Scaled row-deviation vector `16 • svRowVec wilsonFactorZPrime = ![-8, 20, -12, 0]` of `Z'`. -/
theorem sixteen_smul_svRowVec_wilsonFactorZPrime :
    (16 : ℚ) • svRowVec wilsonFactorZPrime = ![-8, 20, -12, 0] := by
  ext i; simp only [Pi.smul_apply, svRowVec_apply, matrixWeight_def]
  fin_cases i <;> norm_num [wilsonFactorZPrime_def, Fin.sum_univ_four]

/-- Scaled matrix weight `16 * matrixWeight wilsonFactorZDoublePrime = 19` of the rational Wilson
factor `Z''`. -/
theorem sixteen_mul_matrixWeight_wilsonFactorZDoublePrime :
    (16 : ℚ) * matrixWeight wilsonFactorZDoublePrime = 19 := by
  norm_num [matrixWeight_def, wilsonFactorZDoublePrime_def, Fin.sum_univ_four]

/-- Scaled row-deviation vector `16 • svRowVec wilsonFactorZDoublePrime = ![11, 7, -1, -17]` of
`Z''`. -/
theorem sixteen_smul_svRowVec_wilsonFactorZDoublePrime :
    (16 : ℚ) • svRowVec wilsonFactorZDoublePrime = ![11, 7, -1, -17] := by
  ext i; simp only [Pi.smul_apply, svRowVec_apply, matrixWeight_def]
  fin_cases i <;> norm_num [wilsonFactorZDoublePrime_def, Fin.sum_univ_four]

/-- Non-integrality of `wilsonFactorZPrime`. -/
theorem not_exists_int_matrix_eq_wilsonFactorZPrime :
    ¬ ∃ N : Matrix (Fin 4) (Fin 4) ℤ, N.map (Int.cast : ℤ → ℚ) = wilsonFactorZPrime := by
  rintro ⟨N, hN⟩
  have h00 := congrFun (congrFun hN 0) 0
  simp only [Matrix.map_apply, wilsonFactorZPrime_def, Matrix.of_apply,
    Matrix.cons_val_zero] at h00
  have h2 : ((2 * N 0 0 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
  have hz : 2 * N 0 0 = 1 := Int.cast_inj.mp h2
  omega

/-- Non-integrality of `wilsonFactorZDoublePrime`. -/
theorem not_exists_int_matrix_eq_wilsonFactorZDoublePrime :
    ¬ ∃ N : Matrix (Fin 4) (Fin 4) ℤ, N.map (Int.cast : ℤ → ℚ) = wilsonFactorZDoublePrime := by
  rintro ⟨N, hN⟩
  have h00 := congrFun (congrFun hN 0) 0
  simp only [Matrix.map_apply, wilsonFactorZDoublePrime_def, Matrix.of_apply,
    Matrix.cons_val_zero] at h00
  have h2 : ((2 * N 0 0 : ℤ) : ℚ) = ((3 : ℤ) : ℚ) := by push_cast; linarith
  have hz : 2 * N 0 0 = 3 := Int.cast_inj.mp h2
  omega

private theorem exists_row_dotProduct_eq_of_transpose_mul_self_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : Uᵀ * U = 1) (A : Matrix (Fin n) (Fin n) ℚ)
    (i : Fin n) :
    ∃ k : Fin n,
      (U.map (Int.cast : ℤ → ℚ) * A) i ⬝ᵥ (U.map (Int.cast : ℤ → ℚ) * A) i = A k ⬝ᵥ A k := by
  obtain ⟨hrow, _, hentry⟩ := isSignedPermMatrix_iff_transpose_mul_self_eq_one.mpr hU
  obtain ⟨k, hk_ne, hk_uniq⟩ := hrow i
  refine ⟨k, ?_⟩
  have hrow_eq : (U.map (Int.cast : ℤ → ℚ) * A) i = (U i k : ℚ) • A k := by
    ext j
    simp only [Matrix.mul_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · intro m _ hm
      have hz : U i m = 0 := by by_contra hnz; exact hm (hk_uniq m hnz)
      simp [hz]
    · intro habs; exact (habs (Finset.mem_univ k)).elim
  have hsq : (U i k : ℚ) * (U i k : ℚ) = 1 := by
    rcases hentry i k with h0 | h1 | hm1 <;> [exact (hk_ne h0).elim; simp [h1]; simp [hm1]]
  rw [hrow_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq,
    one_mul]

/-- Inequivalence of `Z` and `Z'` modulo left multiplication by integer orthogonal matrices. -/
theorem not_exists_int_orth_mul_wilsonFactorZ_eq_ZPrime :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ,
      Uᵀ * U = 1 ∧
        wilsonFactorZPrime = U.map (Int.cast : ℤ → ℚ) * wilsonFactorZ.map (Int.cast : ℤ → ℚ) := by
  rintro ⟨U, hU, hEq⟩
  obtain ⟨k, hk⟩ := exists_row_dotProduct_eq_of_transpose_mul_self_eq_one hU
    (wilsonFactorZ.map (Int.cast : ℤ → ℚ)) 0
  rw [← hEq] at hk
  fin_cases k <;>
    norm_num [wilsonFactorZPrime_def, wilsonFactorZ_def, dotProduct, Fin.sum_univ_four] at hk

/-- Inequivalence of `Z` and `Z''` modulo left multiplication by integer orthogonal matrices. -/
theorem not_exists_int_orth_mul_wilsonFactorZ_eq_ZDoublePrime :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ,
      Uᵀ * U = 1 ∧
        wilsonFactorZDoublePrime =
          U.map (Int.cast : ℤ → ℚ) * wilsonFactorZ.map (Int.cast : ℤ → ℚ) := by
  rintro ⟨U, hU, hEq⟩
  obtain ⟨k, hk⟩ := exists_row_dotProduct_eq_of_transpose_mul_self_eq_one hU
    (wilsonFactorZ.map (Int.cast : ℤ → ℚ)) 3
  rw [← hEq] at hk
  fin_cases k <;>
    norm_num [wilsonFactorZDoublePrime_def, wilsonFactorZ_def, dotProduct, Fin.sum_univ_four] at hk

/-- Inequivalence of `Z'` and `Z''` modulo left multiplication by integer orthogonal matrices:
row `3` of `Z''` has squared Euclidean norm `13 / 4`, which does not appear among the squared row
norms `{9 / 4, 93 / 4, 5 / 4, 29 / 4}` of `Z'`. -/
theorem not_exists_int_orth_mul_ZPrime_eq_ZDoublePrime :
    ¬ ∃ U : Matrix (Fin 4) (Fin 4) ℤ,
      Uᵀ * U = 1 ∧ wilsonFactorZDoublePrime = U.map (Int.cast : ℤ → ℚ) * wilsonFactorZPrime := by
  rintro ⟨U, hU, hEq⟩
  obtain ⟨k, hk⟩ :=
    exists_row_dotProduct_eq_of_transpose_mul_self_eq_one hU wilsonFactorZPrime 3
  rw [← hEq] at hk
  fin_cases k <;>
    norm_num [wilsonFactorZDoublePrime_def, wilsonFactorZPrime_def, dotProduct,
      Fin.sum_univ_four] at hk

/-- Complete classification of integer factorisations of the Wilson matrix: an integer matrix `N`
satisfies `N^T N = wilsonMatrix` if and only if `N = U * wilsonFactorZ` for some signed permutation
matrix `U`. -/
theorem wilson_int_factorization_iff_exists_signedPermMatrix (N : Matrix (Fin 4) (Fin 4) ℤ) :
    Nᵀ * N = wilsonMatrix ↔
      ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsSignedPermMatrix U ∧ N = U * wilsonFactorZ := by
  constructor
  · intro hN
    obtain ⟨U, _, hU, hUN⟩ := exists_signedPermMatrix_mul_eq_of_det_eq_one det_wilsonMatrix
      wilsonFactorZ_transpose_mul_self hN
    exact ⟨U, hU, hUN⟩
  · rintro ⟨U, hU, rfl⟩
    have hUTU : Uᵀ * U = 1 := isSignedPermMatrix_iff_transpose_mul_self_eq_one.mp hU
    calc
      (U * wilsonFactorZ)ᵀ * (U * wilsonFactorZ) =
          wilsonFactorZᵀ * ((Uᵀ * U) * wilsonFactorZ) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = wilsonMatrix := by rw [hUTU, Matrix.one_mul, wilsonFactorZ_transpose_mul_self]

end Papers.arxiv_2103_04149
