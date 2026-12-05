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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2103_04149.SVDecomposition

import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Determinants, Decompositions, and Adjugates

This module formalizes determinant formulas in terms of the `S + V` matrix decomposition and the
classical adjugate matrix, explicit adjugate and determinant evaluations for the type-`S` parts of
the `4 × 4` Wilson matrix, and the characterization of weightless type-`S` matrices via scalar
multiples of the all-ones matrix `E_n` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_04149.det_add_vecMulVec_eq_det_add_dotProduct_adjugate`,
  `Papers.arxiv_2103_04149.det_add_vecMulVec_complex`: rank-one matrix determinant identity
  `det(M + u v^T) = det(M) + v^T adj(M) u` over any commutative ring and over `ℂ`.
* `Papers.arxiv_2103_04149.det_add_smul_onesMatrix_of_mem_typeSSubspace_weight_zero`,
  `Papers.arxiv_2103_04149.det_add_smul_onesMatrix_complex`,
  `Papers.arxiv_2103_04149.det_svPartS`, `Papers.arxiv_2103_04149.det_svPartS_complex`:
  constant-sum matrix determinant identities
  `det M = w_M (1_n^T adj(M_0) 1_n) = n^2 (wt M) (wt adj(M_0))`.
* `Papers.arxiv_2103_04149.det_eq_sv_adjugate_formula_of_decomp`,
  `Papers.arxiv_2103_04149.det_eq_sv_adjugate_formula`,
  `Papers.arxiv_2103_04149.det_eq_sv_adjugate_formula_of_decomp_complex`,
  `Papers.arxiv_2103_04149.det_eq_sv_adjugate_formula_complex`: determinant expansion of a
  general matrix `M` via adjugates of `M_0 - a b^T` and `M_0 - a b^T + (wt M - 1) E_n`.
* `Papers.arxiv_2103_04149.eight_smul_svPartS_wilsonMatrix`,
  `Papers.arxiv_2103_04149.svPartS_wilsonMatrix_eq`,
  `Papers.arxiv_2103_04149.adjugate_svPartSZero_wilsonMatrix`,
  `Papers.arxiv_2103_04149.matrixWeight_adjugate_svPartSZero_wilsonMatrix`,
  `Papers.arxiv_2103_04149.det_svPartS_wilsonMatrix`: explicit evaluation of `W_S`, `adj(W_0)`,
  `wt(adj(W_0)) = 3 / 8`, and `det(W_S) = 357 / 8` for the Wilson matrix.
* `Papers.arxiv_2103_04149.exists_adjugate_eq_smul_onesMatrix_of_weight_zero`,
  `Papers.arxiv_2103_04149.exists_adjugate_eq_smul_onesMatrix_of_weight_zero_complex`,
  `Papers.arxiv_2103_04149.adjugate_eq_matrixWeight_smul_onesMatrix_of_weight_zero`,
  `mem_typeSSubspace_weight_zero_rank_of_adjugate_eq_smul_onesMatrix`,
  `mem_typeSSubspace_weight_zero_rank_of_adjugate_eq_smul_onesMatrix_complex`,
  `Papers.arxiv_2103_04149.fin_one_adjugate_eq_onesMatrix_counterexample`: characterization of
  weightless type-`S` matrices via `adj M = w E_n` and sharpness of `2 ≤ n` in the converse.

## Source correspondence

* Section 4 (``, ``):
  `det_add_vecMulVec_eq_det_add_dotProduct_adjugate`, `det_add_vecMulVec_complex`.
* Section 4 (``): `det_add_smul_onesMatrix_of_mem_typeSSubspace_weight_zero`,
  `det_add_smul_onesMatrix_complex`, `det_svPartS`, `det_svPartS_complex`.
* Section 4 Remark 2: `det_eq_sv_adjugate_formula_of_decomp`, `det_eq_sv_adjugate_formula`,
  `det_eq_sv_adjugate_formula_of_decomp_complex`, `det_eq_sv_adjugate_formula_complex`.
* Section 4 Wilson matrix example: `eight_smul_svPartS_wilsonMatrix`, `svPartS_wilsonMatrix_eq`,
  `adjugate_svPartSZero_wilsonMatrix`, `matrixWeight_adjugate_svPartSZero_wilsonMatrix`,
  `det_svPartS_wilsonMatrix`.
* Section 4 Theorem 4.1: `adjugate_eq_zero_smul_onesMatrix_of_rank_add_two_le`,
  `exists_adjugate_eq_smul_onesMatrix_of_weight_zero`,
  `exists_adjugate_eq_smul_onesMatrix_of_weight_zero_complex`,
  `adjugate_eq_matrixWeight_smul_onesMatrix_of_weight_zero`,
  `mem_typeSSubspace_weight_zero_rank_of_adjugate_eq_smul_onesMatrix`,
  `mem_typeSSubspace_weight_zero_rank_of_adjugate_eq_smul_onesMatrix_complex`,
  `fin_one_adjugate_eq_onesMatrix_counterexample`.

## Formalization Notes

* In Section 4, Theorem 4.1(b) omits the dimension hypothesis `n ≥ 2` (although its proof indexes
  over `k ∈ {1, …, n - 1}`). When `n = 1`, every `1 × 1` matrix has adjugate `1 = 1 • E_1`; in
  particular, `M = 1` satisfies `adj M = 1 • E_1` with `w = 1 ≠ 0`, whereas `wt M = 1 ≠ 0` and
  `rank M = 1 ≠ 0` (`fin_one_adjugate_eq_onesMatrix_counterexample`). Part (b) holds for all
  `n ≥ 2` (`mem_typeSSubspace_weight_zero_rank_of_adjugate_eq_smul_onesMatrix`).
-/

public section

namespace Papers.arxiv_2103_04149

open scoped Matrix

/-! ### Rank-one matrix determinant lemma -/

/-- Over any commutative ring `R`, perturbing an `n × n` matrix `M` by the rank-one outer product
`u v^T` shifts its determinant by `v ⬝ᵥ (M.adjugate *ᵥ u)`. -/
theorem det_add_vecMulVec_eq_det_add_dotProduct_adjugate {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    (M + Matrix.vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  have h1 : (1 : Matrix Unit Unit R) = Matrix.of fun _ _ ↦ 1 := by
    ext ⟨⟩ ⟨⟩
    rfl
  have hprod :
      M - Matrix.replicateCol Unit u * Matrix.replicateRow Unit (-v) =
        M + Matrix.vecMulVec u v := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc
    (M + Matrix.vecMulVec u v).det
        = (Matrix.fromBlocks M (Matrix.replicateCol Unit u)
            (Matrix.replicateRow Unit (-v)) (1 : Matrix Unit Unit R)).det := by
          rw [Matrix.det_fromBlocks_one₂₂, hprod]
    _ = M.det * 1 - (-v) ⬝ᵥ (M.adjugate *ᵥ u) := by
          rw [h1, Matrix.det_fromBlocks_border]
    _ = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
          rw [mul_one, neg_dotProduct, sub_neg_eq_add]

/-- Complex rank-one matrix determinant identity `det(M + u v^T) = det(M) + v^T adj(M) u`. -/
theorem det_add_vecMulVec_complex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    (M + Matrix.vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) :=
  det_add_vecMulVec_eq_det_add_dotProduct_adjugate M u v

/-! ### Constant-sum matrix determinant lemma -/

private theorem det_eq_zero_of_mulVec_onesVec_eq_zero {K : Type*} {n : ℕ} [Field K] (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) K} (hmul : M *ᵥ onesVec n K = 0) :
    M.det = 0 := by
  have h0 : (M.adjugate * M) *ᵥ onesVec n K = 0 := by
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero] at h0
  exact h0.resolve_right (onesVec_ne_zero hn K)

/-- Constant-sum matrix determinant identity over a characteristic-zero field `K`: if `M₀ ∈ S_n`
has weight `0` (`0 < n`) and `M = M₀ + w_M • E_n`, then
`det M = w_M (1_n^T adj(M₀) 1_n) = n^2 (wt M) (wt adj(M₀))`. -/
theorem det_add_smul_onesMatrix_of_mem_typeSSubspace_weight_zero {K : Type*} {n : ℕ}
    [Field K] [CharZero K] (hn : 0 < n) {M₀ : Matrix (Fin n) (Fin n) K}
    (hM₀ : M₀ ∈ typeSSubspace K n) (hw₀ : matrixWeight M₀ = 0) (w_M : K)
    {M : Matrix (Fin n) (Fin n) K} (hM : M = M₀ + w_M • onesMatrix n K) :
    M.det = w_M * (onesVec n K ⬝ᵥ (M₀.adjugate *ᵥ onesVec n K)) ∧
      M.det = (n : K) ^ 2 * matrixWeight M * matrixWeight M₀.adjugate := by
  have hcs₀ : HasConstantSumWith M₀ 0 := by
    have h := hasConstantSumWith_matrixWeight_of_mem_typeSSubspace hn hM₀
    rwa [hw₀] at h
  have hmul₀ : M₀ *ᵥ onesVec n K = 0 := by
    simpa using hcs₀.mulVec_onesVec
  have hdet₀ : M₀.det = 0 := det_eq_zero_of_mulVec_onesVec_eq_zero hn hmul₀
  have hM_vec : M = M₀ + Matrix.vecMulVec (onesVec n K) (w_M • onesVec n K) := by
    rw [hM, ← vecMulVec_onesVec, Matrix.vecMulVec_smul]
  have hdet1 : M.det = w_M * (onesVec n K ⬝ᵥ (M₀.adjugate *ᵥ onesVec n K)) := by
    rw [hM_vec, det_add_vecMulVec_eq_det_add_dotProduct_adjugate, hdet₀, zero_add,
      smul_dotProduct, smul_eq_mul]
  have hwtM : matrixWeight M = w_M := by
    rw [hM, matrixWeight_add, hw₀, zero_add, matrixWeight_smul, matrixWeight_onesMatrix hn,
      mul_one]
  refine ⟨hdet1, ?_⟩
  rw [hdet1, ← hwtM, onesVec_dotProduct_mulVec_onesVec_eq_sq_mul_matrixWeight]
  ring

/-- Complex specialization of the constant-sum matrix determinant identity: for `0 < n`,
`M₀ ∈ S_n` with `wt M₀ = 0`, and `M = M₀ + w_M • E_n`,
`det M = w_M (1_n^T adj(M₀) 1_n) = n^2 (wt M) (wt adj(M₀))`. -/
theorem det_add_smul_onesMatrix_complex {n : ℕ} (hn : 0 < n) {M₀ : Matrix (Fin n) (Fin n) ℂ}
    (hM₀ : M₀ ∈ typeSSubspace ℂ n) (hw₀ : matrixWeight M₀ = 0) (w_M : ℂ)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M = M₀ + w_M • onesMatrix n ℂ) :
    M.det = w_M * (onesVec n ℂ ⬝ᵥ (M₀.adjugate *ᵥ onesVec n ℂ)) ∧
      M.det = (n : ℂ) ^ 2 * matrixWeight M * matrixWeight M₀.adjugate :=
  det_add_smul_onesMatrix_of_mem_typeSSubspace_weight_zero hn hM₀ hw₀ w_M hM

/-- For `0 < n` over a characteristic-zero field `K`, the determinant of the type-`S` part `M_S`
equals `n^2 (wt M) (wt adj(M_0))`. -/
theorem det_svPartS {K : Type*} {n : ℕ} [Field K] [CharZero K] (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) K) :
    (svPartS M).det = (n : K) ^ 2 * matrixWeight M * matrixWeight (svPartSZero M).adjugate := by
  have h := (det_add_smul_onesMatrix_of_mem_typeSSubspace_weight_zero hn
    (svPartSZero_mem_typeSSubspace M) (matrixWeight_svPartSZero M) (matrixWeight M)
    (svPartS_eq_svPartSZero_add M)).2
  rwa [matrixWeight_svPartS] at h

/-- Complex specialization of `det_svPartS`: `(svPartS M).det = n^2 (wt M) (wt adj(M_0))` for
`0 < n`. -/
theorem det_svPartS_complex {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    (svPartS M).det = (n : ℂ) ^ 2 * matrixWeight M * matrixWeight (svPartSZero M).adjugate :=
  det_svPartS hn M

/-! ### Determinant formula via the full `S + V` decomposition -/

/-- Over a characteristic-zero field `K` with `0 < n`, if
`M = a 1_n^T + 1_n b^T + M₀ + (wt M) E_n` with `a, b ∈ {1_n}^⊥` and `M₀ ∈ S_n` of weight `0`,
then `det M` expands in terms of the adjugates of `M₀ - a b^T` and
`M₀ - a b^T + (wt M - 1) E_n`. -/
theorem det_eq_sv_adjugate_formula_of_decomp {K : Type*} {n : ℕ} [Field K] [CharZero K]
    (hn : 0 < n) {M M₀ : Matrix (Fin n) (Fin n) K} {a b : Fin n → K}
    (ha : a ∈ onesOrtho K n) (hb : b ∈ onesOrtho K n)
    (hM₀ : M₀ ∈ typeSSubspace K n) (hw₀ : matrixWeight M₀ = 0)
    (hM : M = Matrix.vecMulVec a (onesVec n K) + Matrix.vecMulVec (onesVec n K) b +
      M₀ + matrixWeight M • onesMatrix n K) :
    M.det =
      (matrixWeight M - 1) *
          (onesVec n K ⬝ᵥ ((M₀ - Matrix.vecMulVec a b).adjugate *ᵥ onesVec n K)) +
        (b + onesVec n K) ⬝ᵥ
          ((M₀ - Matrix.vecMulVec a b + (matrixWeight M - 1) • onesMatrix n K).adjugate *ᵥ
            (a + onesVec n K)) := by
  let N₀ : Matrix (Fin n) (Fin n) K := M₀ - Matrix.vecMulVec a b
  let A : Matrix (Fin n) (Fin n) K := N₀ + (matrixWeight M - 1) • onesMatrix n K
  have hM_eq : M = A + Matrix.vecMulVec (a + onesVec n K) (b + onesVec n K) := by
    ext i j
    rw [hM]
    simp only [A, N₀, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, onesVec_apply, onesMatrix_apply, smul_eq_mul]
    ring
  have hcs₀ : HasConstantSumWith M₀ 0 := by
    have h := hasConstantSumWith_matrixWeight_of_mem_typeSSubspace hn hM₀
    rwa [hw₀] at h
  have hcsN₀ : HasConstantSumWith N₀ 0 := by
    simpa [N₀] using hcs₀.sub (hasConstantSumWith_vecMulVec_of_mem_onesOrtho ha hb)
  have hN₀_mem : N₀ ∈ typeSSubspace K n := mem_typeSSubspace_iff.mpr (isTypeS_iff.mpr ⟨0, hcsN₀⟩)
  have hN₀_wt : matrixWeight N₀ = 0 := hcsN₀.matrixWeight_eq hn
  have hdetA :
      A.det = (matrixWeight M - 1) * (onesVec n K ⬝ᵥ (N₀.adjugate *ᵥ onesVec n K)) :=
    (det_add_smul_onesMatrix_of_mem_typeSSubspace_weight_zero hn hN₀_mem hN₀_wt
      (matrixWeight M - 1) rfl).1
  rw [congrArg Matrix.det hM_eq, det_add_vecMulVec_eq_det_add_dotProduct_adjugate, hdetA]

/-- Determinant of a general `n × n` matrix `M` (`0 < n`) over a characteristic-zero field `K`
in terms of its canonical `S + V` components `a = svRowVec M`, `b = svColVec M`, and
`M_0 = svPartSZero M`. -/
theorem det_eq_sv_adjugate_formula {K : Type*} {n : ℕ} [Field K] [CharZero K]
    (hn : 0 < n) (M : Matrix (Fin n) (Fin n) K) :
    M.det =
      (matrixWeight M - 1) *
          (onesVec n K ⬝ᵥ
            ((svPartSZero M - Matrix.vecMulVec (svRowVec M) (svColVec M)).adjugate *ᵥ
              onesVec n K)) +
        (svColVec M + onesVec n K) ⬝ᵥ
          ((svPartSZero M - Matrix.vecMulVec (svRowVec M) (svColVec M) +
              (matrixWeight M - 1) • onesMatrix n K).adjugate *ᵥ
            (svRowVec M + onesVec n K)) := by
  refine det_eq_sv_adjugate_formula_of_decomp hn (svRowVec_mem_onesOrtho M)
    (svColVec_mem_onesOrtho M) (svPartSZero_mem_typeSSubspace M) (matrixWeight_svPartSZero M) ?_
  rw [← svPartV_def]
  exact eq_svPartV_add_svPartSZero_add_matrixWeight M

/-- Complex specialization of `det_eq_sv_adjugate_formula_of_decomp`. -/
theorem det_eq_sv_adjugate_formula_of_decomp_complex {n : ℕ} (hn : 0 < n)
    {M M₀ : Matrix (Fin n) (Fin n) ℂ} {a b : Fin n → ℂ}
    (ha : a ∈ onesOrtho ℂ n) (hb : b ∈ onesOrtho ℂ n)
    (hM₀ : M₀ ∈ typeSSubspace ℂ n) (hw₀ : matrixWeight M₀ = 0)
    (hM : M = Matrix.vecMulVec a (onesVec n ℂ) + Matrix.vecMulVec (onesVec n ℂ) b +
      M₀ + matrixWeight M • onesMatrix n ℂ) :
    M.det =
      (matrixWeight M - 1) *
          (onesVec n ℂ ⬝ᵥ ((M₀ - Matrix.vecMulVec a b).adjugate *ᵥ onesVec n ℂ)) +
        (b + onesVec n ℂ) ⬝ᵥ
          ((M₀ - Matrix.vecMulVec a b + (matrixWeight M - 1) • onesMatrix n ℂ).adjugate *ᵥ
            (a + onesVec n ℂ)) :=
  det_eq_sv_adjugate_formula_of_decomp hn ha hb hM₀ hw₀ hM

/-- Complex specialization of `det_eq_sv_adjugate_formula` in terms of `svRowVec M`, `svColVec M`,
and `svPartSZero M`. -/
theorem det_eq_sv_adjugate_formula_complex {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    M.det =
      (matrixWeight M - 1) *
          (onesVec n ℂ ⬝ᵥ
            ((svPartSZero M - Matrix.vecMulVec (svRowVec M) (svColVec M)).adjugate *ᵥ
              onesVec n ℂ)) +
        (svColVec M + onesVec n ℂ) ⬝ᵥ
          ((svPartSZero M - Matrix.vecMulVec (svRowVec M) (svColVec M) +
              (matrixWeight M - 1) • onesMatrix n ℂ).adjugate *ᵥ
            (svRowVec M + onesVec n ℂ)) :=
  det_eq_sv_adjugate_formula hn M

/-! ### Wilson matrix example: `W_S`, `adj(W_0)`, and `det(W_S)` -/

/-- Explicit evaluation of `8 W_S` for the real `4 × 4` Wilson matrix `W`. -/
theorem eight_smul_svPartS_wilsonMatrix :
    (8 : ℝ) • svPartS (wilsonMatrix.map (Int.cast : ℤ → ℝ)) =
      Matrix.of ![![67, 65, 55, 51], ![65, 71, 53, 49],
        ![55, 53, 67, 63], ![51, 49, 63, 75]] := by
  have h16 := sixteen_smul_svPartSZero_wilsonMatrix
  ext i j
  rw [Matrix.smul_apply, svPartS_eq_svPartSZero_add, Matrix.add_apply, Matrix.smul_apply,
    matrixWeight_wilsonMatrix_real, onesMatrix_apply]
  have hij := congrFun (congrFun h16 i) j
  rw [Matrix.smul_apply, smul_eq_mul] at hij
  simp only [smul_eq_mul]
  have hlin :
      8 * (svPartSZero (wilsonMatrix.map (Int.cast : ℤ → ℝ)) i j + 119 / 16 * 1) =
        (16 * svPartSZero (wilsonMatrix.map (Int.cast : ℤ → ℝ)) i j + 119) / 2 := by
    ring
  rw [hlin, hij]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Decomposition `W_S = W_0 + (119 / 16) E_4` of the type-`S` part of the Wilson matrix. -/
theorem svPartS_wilsonMatrix_eq :
    svPartS (wilsonMatrix.map (Int.cast : ℤ → ℝ)) =
      (1 / 16 : ℝ) •
          Matrix.of ![![15, 11, -9, -17], ![11, 23, -13, -21],
            ![-9, -13, 15, 7], ![-17, -21, 7, 31]] +
        (119 / 16 : ℝ) • onesMatrix 4 ℝ := by
  rw [svPartS_eq_svPartSZero_add, matrixWeight_wilsonMatrix_real,
    ← sixteen_smul_svPartSZero_wilsonMatrix, smul_smul]
  norm_num

private def wilsonSZeroInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![15, 11, -9, -17], ![11, 23, -13, -21], ![-9, -13, 15, 7], ![-17, -21, 7, 31]]

private theorem adjugate_wilsonSZeroInt :
    wilsonSZeroInt.adjugate = Matrix.of fun _ _ ↦ (1536 : ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit adjugate `adj(W_0) = (3 / 8) E_4` of the weightless type-`S` part `W_0` of the
Wilson matrix. -/
theorem adjugate_svPartSZero_wilsonMatrix :
    (svPartSZero (wilsonMatrix.map (Int.cast : ℤ → ℝ))).adjugate =
      (3 / 8 : ℝ) • onesMatrix 4 ℝ := by
  have hcast :
      Matrix.of ![![(15 : ℝ), 11, -9, -17], ![11, 23, -13, -21],
          ![-9, -13, 15, 7], ![-17, -21, 7, 31]] =
        (Int.castRingHom ℝ).mapMatrix wilsonSZeroInt := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wilsonSZeroInt]
  have hW0 :
      svPartSZero (wilsonMatrix.map (Int.cast : ℤ → ℝ)) =
        (1 / 16 : ℝ) • ((Int.castRingHom ℝ).mapMatrix wilsonSZeroInt) := by
    rw [← hcast, ← sixteen_smul_svPartSZero_wilsonMatrix, smul_smul]
    norm_num
  rw [hW0, Matrix.adjugate_smul, ← RingHom.map_adjugate, adjugate_wilsonSZeroInt]
  ext i j
  simp only [Fintype.card_fin, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, eq_intCast, Int.cast_ofNat, onesMatrix_apply, smul_eq_mul]
  norm_num

/-- The weight of `adj(W_0)` for the Wilson matrix equals `3 / 8`. -/
theorem matrixWeight_adjugate_svPartSZero_wilsonMatrix :
    matrixWeight (svPartSZero (wilsonMatrix.map (Int.cast : ℤ → ℝ))).adjugate = 3 / 8 := by
  rw [adjugate_svPartSZero_wilsonMatrix, matrixWeight_smul, matrixWeight_onesMatrix (by decide),
    mul_one]

/-- Determinant `det(W_S) = 357 / 8` of the type-`S` part of the Wilson matrix, obtained via the
constant-sum determinant formula `16 * (119 / 16) * (3 / 8) = 357 / 8`. -/
theorem det_svPartS_wilsonMatrix :
    (svPartS (wilsonMatrix.map (Int.cast : ℤ → ℝ))).det = 357 / 8 := by
  rw [det_svPartS (by decide), matrixWeight_wilsonMatrix_real,
    matrixWeight_adjugate_svPartSZero_wilsonMatrix]
  norm_num

/-! ### Characterization of weightless type-`S` matrices via adjugates -/

/-- Any `n × n` matrix over a field `K` of rank at most `n - 2` (`M.rank + 2 ≤ n`) has adjugate
`0 = 0 • E_n`. -/
theorem adjugate_eq_zero_smul_onesMatrix_of_rank_add_two_le {K : Type*} {n : ℕ} [Field K]
    {M : Matrix (Fin n) (Fin n) K} (hrank : M.rank + 2 ≤ n) :
    M.adjugate = (0 : K) • onesMatrix n K := by
  rw [zero_smul]
  exact Matrix.adjugate_eq_zero_of_rank_add_two_le (by simpa using hrank)

private theorem eq_smul_onesVec_of_mulVec_eq_zero_of_corank_one {K : Type*} {n : ℕ} [Field K]
    (hn : 0 < n) {A : Matrix (Fin n) (Fin n) K} (hA : A.rank + 1 = Fintype.card (Fin n))
    (hones : A *ᵥ onesVec n K = 0) {u : Fin n → K} (hu : A *ᵥ u = 0) :
    ∃ c : K, u = c • onesVec n K := by
  have hbal := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hbal
  have hker_dim : Module.finrank K (LinearMap.ker A.mulVecLin) = 1 := by omega
  let e : LinearMap.ker A.mulVecLin := ⟨onesVec n K, hones⟩
  have he_ne : e ≠ 0 := fun h0 ↦ onesVec_ne_zero hn K (congrArg Subtype.val h0)
  have hspan_top : Submodule.span K ({e} : Set (LinearMap.ker A.mulVecLin)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton he_ne).trans hker_dim.symm)
  have hu_mem :
      (⟨u, hu⟩ : LinearMap.ker A.mulVecLin) ∈
        Submodule.span K ({e} : Set (LinearMap.ker A.mulVecLin)) := by
    rw [hspan_top]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Every weightless type-`S` matrix `M ∈ S_n` (`wt M = 0`) over a characteristic-zero field `K`
has adjugate equal to a scalar multiple `w • E_n` of the all-ones matrix. -/
theorem exists_adjugate_eq_smul_onesMatrix_of_weight_zero {K : Type*} {n : ℕ}
    [Field K] [CharZero K] {M : Matrix (Fin n) (Fin n) K}
    (hS : M ∈ typeSSubspace K n) (hw : matrixWeight M = 0) :
    ∃ w : K, M.adjugate = w • onesMatrix n K := by
  rcases n with _ | m
  · exact ⟨0, by simp⟩
  · rcases m with _ | k
    · refine ⟨1, ?_⟩
      rw [Matrix.adjugate_fin_one, one_smul]
      ext i j
      fin_cases i
      fin_cases j
      simp
    · have hn : 0 < k + 2 := by omega
      have hcs : HasConstantSumWith M 0 := by
        have h := hasConstantSumWith_matrixWeight_of_mem_typeSSubspace hn hS
        rwa [hw] at h
      have hmul : M *ᵥ onesVec (k + 2) K = 0 := by simpa using hcs.mulVec_onesVec
      have hmulT : Mᵀ *ᵥ onesVec (k + 2) K = 0 := by simpa using hcs.transpose_mulVec_onesVec
      have hdet : M.det = 0 := det_eq_zero_of_mulVec_onesVec_eq_zero hn hmul
      by_cases hadj : M.adjugate = 0
      · exact ⟨0, by rw [hadj, zero_smul]⟩
      · have hcorank1 : M.rank + 1 = Fintype.card (Fin (k + 2)) :=
          Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mpr ⟨hdet, hadj⟩
        have hcorank1T : Mᵀ.rank + 1 = Fintype.card (Fin (k + 2)) := by
          rwa [Matrix.rank_transpose]
        obtain ⟨u, v, -, -, hu_ker, hv_ker, huv⟩ :=
          Matrix.exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card hcorank1
        obtain ⟨c₁, rfl⟩ :=
          eq_smul_onesVec_of_mulVec_eq_zero_of_corank_one hn hcorank1 hmul hu_ker
        obtain ⟨c₂, rfl⟩ :=
          eq_smul_onesVec_of_mulVec_eq_zero_of_corank_one hn hcorank1T hmulT hv_ker
        refine ⟨c₁ * c₂, ?_⟩
        rw [huv, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, vecMulVec_onesVec]

/-- Complex specialization: if `M ∈ S_n` has weight `0`, then `adj M = w • E_n` for some
`w : ℂ`. -/
theorem exists_adjugate_eq_smul_onesMatrix_of_weight_zero_complex {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hS : M ∈ typeSSubspace ℂ n) (hw : matrixWeight M = 0) :
    ∃ w : ℂ, M.adjugate = w • onesMatrix n ℂ :=
  exists_adjugate_eq_smul_onesMatrix_of_weight_zero hS hw

/-- Explicit scalar form for `0 < n`: if `M ∈ S_n` has weight `0`, then
`M.adjugate = (matrixWeight M.adjugate) • E_n`. -/
theorem adjugate_eq_matrixWeight_smul_onesMatrix_of_weight_zero {K : Type*} {n : ℕ}
    [Field K] [CharZero K] (hn : 0 < n) {M : Matrix (Fin n) (Fin n) K}
    (hS : M ∈ typeSSubspace K n) (hw : matrixWeight M = 0) :
    M.adjugate = matrixWeight M.adjugate • onesMatrix n K := by
  obtain ⟨w, hadj⟩ := exists_adjugate_eq_smul_onesMatrix_of_weight_zero hS hw
  have hwt : matrixWeight M.adjugate = w := by
    rw [hadj, matrixWeight_smul, matrixWeight_onesMatrix hn, mul_one]
  rw [hwt, hadj]

/-- Converse characterization of weightless type-`S` matrices for `2 ≤ n` over a
characteristic-zero field `K`: if `M.adjugate = w • E_n` with `w ≠ 0`, then `M ∈ S_n`,
`matrixWeight M = 0`, and `M.rank = n - 1`. -/
theorem mem_typeSSubspace_weight_zero_rank_of_adjugate_eq_smul_onesMatrix
    {K : Type*} {n : ℕ} [Field K] [CharZero K] (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) K} {w : K} (hw : w ≠ 0)
    (hadj : M.adjugate = w • onesMatrix n K) :
    M ∈ typeSSubspace K n ∧ matrixWeight M = 0 ∧ M.rank = n - 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    norm_num [i₀, i₁] at hv
  have hdet_adj : M.adjugate.det = 0 := by
    rw [hadj]
    exact Matrix.det_zero_of_row_eq hi (by ext j; simp)
  rw [Matrix.det_adjugate] at hdet_adj
  have hdet : M.det = 0 := eq_zero_of_pow_eq_zero hdet_adj
  have hadj_ne : M.adjugate ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun (h0.symm.trans hadj) i₀) i₀
    simp at h00
    exact hw h00.symm
  have hcorank1 : M.rank + 1 = Fintype.card (Fin n) :=
    Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mpr ⟨hdet, hadj_ne⟩
  have hrank : M.rank = n - 1 := by
    rw [Fintype.card_fin] at hcorank1
    omega
  have hones_single : (w • onesMatrix n K) *ᵥ Pi.single i₀ (1 : K) = w • onesVec n K := by
    ext j
    simp
  have hmul : M *ᵥ onesVec n K = 0 := by
    have h1 : (M * M.adjugate) *ᵥ Pi.single i₀ (1 : K) = 0 := by
      rw [Matrix.mul_adjugate, hdet, zero_smul, Matrix.zero_mulVec]
    rw [hadj, ← Matrix.mulVec_mulVec, hones_single, Matrix.mulVec_smul, smul_eq_zero] at h1
    exact h1.resolve_left hw
  have hmulT : Mᵀ *ᵥ onesVec n K = 0 := by
    have h1 : (Mᵀ * Mᵀ.adjugate) *ᵥ Pi.single i₀ (1 : K) = 0 := by
      rw [Matrix.mul_adjugate, Matrix.det_transpose, hdet, zero_smul, Matrix.zero_mulVec]
    have hadjT : Mᵀ.adjugate = w • onesMatrix n K := by
      rw [← Matrix.adjugate_transpose, hadj, Matrix.transpose_smul, transpose_onesMatrix]
    rw [hadjT, ← Matrix.mulVec_mulVec, hones_single, Matrix.mulVec_smul, smul_eq_zero] at h1
    exact h1.resolve_left hw
  have hcs : HasConstantSumWith M 0 := by
    rw [hasConstantSumWith_iff]
    intro i
    have hr := congrFun hmul i
    have hc := congrFun hmulT i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, onesVec_apply, mul_one,
      Pi.zero_apply] at hr hc
    simp [hr, hc]
  exact ⟨mem_typeSSubspace_iff.mpr (isTypeS_iff.mpr ⟨0, hcs⟩), hcs.matrixWeight_eq (by omega),
    hrank⟩

/-- Complex specialization: for `2 ≤ n`, if `M.adjugate = w • E_n` with `w ≠ 0`, then
`M ∈ S_n`, `matrixWeight M = 0`, and `M.rank = n - 1`. -/
theorem mem_typeSSubspace_weight_zero_rank_of_adjugate_eq_smul_onesMatrix_complex
    {n : ℕ} (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℂ} {w : ℂ} (hw : w ≠ 0)
    (hadj : M.adjugate = w • onesMatrix n ℂ) :
    M ∈ typeSSubspace ℂ n ∧ matrixWeight M = 0 ∧ M.rank = n - 1 :=
  mem_typeSSubspace_weight_zero_rank_of_adjugate_eq_smul_onesMatrix hn hw hadj

/-- Sharpness of `2 ≤ n` in the converse adjugate characterization: at `n = 1`, the identity
matrix `M = 1 : Matrix (Fin 1) (Fin 1) ℂ` satisfies `M.adjugate = 1 • E_1` with `1 ≠ 0`, whereas
`matrixWeight M = 1 ≠ 0` and `M.rank = 1 ≠ 1 - 1`. -/
theorem fin_one_adjugate_eq_onesMatrix_counterexample :
    (1 : Matrix (Fin 1) (Fin 1) ℂ).adjugate = (1 : ℂ) • onesMatrix 1 ℂ ∧
      (1 : ℂ) ≠ 0 ∧
      matrixWeight (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 ∧
      matrixWeight (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ 0 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).rank = 1 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).rank ≠ 1 - 1 := by
  have hadj : (1 : Matrix (Fin 1) (Fin 1) ℂ).adjugate = (1 : ℂ) • onesMatrix 1 ℂ := by
    rw [Matrix.adjugate_one, one_smul]
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hwt : matrixWeight (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    rw [matrixWeight_def]
    simp
  have hrk : (1 : Matrix (Fin 1) (Fin 1) ℂ).rank = 1 := by
    rw [Matrix.rank_one, Fintype.card_fin]
  exact ⟨hadj, one_ne_zero, hwt, hwt ▸ one_ne_zero, hrk, by omega⟩

end Papers.arxiv_2103_04149
