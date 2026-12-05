module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjie Lu, "A sparse approximate inverse
   for triangular matrices based on Jacobi iteration", arXiv:2106.12836v2,
   https://arxiv.org/abs/2106.12836. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12836.ThresholdDropping
public import Papers.arxiv_2106_12836.PatternDropping

/-!
# Dropping Strategies for Sparse Approximate Inverses of Triangular Matrices

Umbrella module and concrete `Fin 3` witnesses for Section 3 ("Dropping strategies") and related
structural properties from Sections 4.1 and 4.3 of Zhongjie Lu, *A sparse approximate inverse for
triangular matrices based on Jacobi iteration* (`arXiv:2106.12836v2`, updated `2021-11-18`;
initial `v1` submitted `2021-06-24`), under standard Lean axioms.

The core dropping theory is split into two focused modules re-exported here:
1. `Papers.arxiv_2106_12836.ThresholdDropping`: threshold-based dropping (`dropThreshold`,
   `saitThr`), preservation of triangularity/invertibility/full rank for `τ < 1`, collapse for
   `τ > 1`, and reduction to `jacobiApproxInv` / `T⁻¹` for `τ ≤ 0`.
2. `Papers.arxiv_2106_12836.PatternDropping`: pattern-based dropping (`saitPatSet`,
   `saitPatCore`, `saitPat`), uniform `nnz` bounds, triangularity/full rank, `p = 0`/`p = 1`
   identities, exact inversion for `Fintype.card ι ≤ p + 1`, and structural walk-closure patterns
   (`walkPattern`).

## Main declarations

* `witness_saitThr_fin_three`, `witness_saitPat_fin_three`,
  `witness_supportPattern_pow_ne_saitPatSet_fin_three`.

## Source correspondence

Corresponds to `SAIT.tex`, Section 3 (Algorithms 2–3, lines 409–488), Section 4.1
(lines 672–720), and Section 4.3 (lines 812–820); see `ThresholdDropping`,
`PatternDropping`, and `README.md` (`## Formalization Notes`) for the exact support-pattern
cancellation analysis.
-/

public section

namespace Papers.arxiv_2106_12836

open Finset Function
open scoped Matrix

/-! ### Concrete `Fin 3` witnesses and support-cancellation counterexamples over `ℝ` -/

section Witnesses

/-- Concrete `Fin 3` witness over `ℝ` for `saitThr`: on `T = [[5, -1, 2], [0, 5, -1], [0, 0, 5]]`,
threshold `τ = 1 / 4 < 1` drops entries (`nnz = 4 < 6 = T⁻¹.nnz`) while keeping
`saitThr T (1 / 4) 2` upper triangular, invertible, full-rank, and equal to `(T i i)⁻¹` on the
diagonal; `τ = 0` recovers `T⁻¹` exactly; and `τ = 3 / 2 > 1` collapses `saitThr T (3 / 2) 1 = 0`
with rank `0`. -/
theorem witness_saitThr_fin_three :
    let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![5, -1, 2], ![0, 5, -1], ![0, 0, 5]]
    T.IsUpperTriangular ∧ (∀ i : Fin 3, T i i ≠ 0) ∧
      (saitThr T (1 / 4) 2).IsUpperTriangular ∧ IsUnit (saitThr T (1 / 4) 2) ∧
      (saitThr T (1 / 4) 2).rank = 3 ∧
      (∀ i : Fin 3, saitThr T (1 / 4) 2 i i = (T i i)⁻¹) ∧
      saitThr T (1 / 4) 2 ≠ T⁻¹ ∧ (saitThr T (1 / 4) 2).nnz = 4 ∧ T⁻¹.nnz = 6 ∧
      saitThr T 0 2 = T⁻¹ ∧
      saitThr T (3 / 2) 1 = 0 ∧ ¬ IsUnit (saitThr T (3 / 2) 1) ∧
      (saitThr T (3 / 2) 1).rank = 0 := by
  dsimp only
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![5, -1, 2], ![0, 5, -1], ![0, 0, 5]]
  have hupper : T.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp at hji <;> norm_num [T]
  have htri : IsTriangular T := IsUpperTriangular.isTriangular hupper
  have hdiag : ∀ i : Fin 3, T i i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [T]
  have hthr_upper : (saitThr T (1 / 4) 2).IsUpperTriangular :=
    saitThr_isUpperTriangular (by norm_num) hupper hdiag 2
  have hthr_unit : IsUnit (saitThr T (1 / 4) 2) :=
    isUnit_saitThr (by norm_num) htri hdiag 2
  have hthr_rank : (saitThr T (1 / 4) 2).rank = 3 := by
    simpa [Fintype.card_fin] using rank_saitThr (by norm_num) htri hdiag 2
  have hthr_diag : ∀ i : Fin 3, saitThr T (1 / 4) 2 i i = (T i i)⁻¹ :=
    saitThr_diag (by norm_num) htri hdiag 2
  have hinv_eq : T⁻¹ = jacobiApproxInv T 3 := by
    simpa [Fintype.card_fin] using inv_eq_jacobiApproxInv htri hdiag
  have hzero_inv : saitThr T 0 2 = T⁻¹ :=
    saitThr_zero_eq_inv htri hdiag (by simp)
  have hcore1 : saitBasicCore (jacobiIterMatrix T) (dropThreshold (1 / 4)) 1 =
      Matrix.of ![![1, 0, -2 / 5], ![0, 1, 0], ![0, 0, 1]] := by
    ext i j
    rw [saitBasicCore_succ, saitBasicCore_zero, Matrix.mul_one, dropThreshold_apply,
      Matrix.add_apply, jacobiIterMatrix_apply hdiag]
    fin_cases i <;> fin_cases j <;> norm_num [T]
  have hthr2_eq : saitThr T (1 / 4) 2 =
      Matrix.of ![![1 / 5, 0, -2 / 25], ![0, 1 / 5, 0], ![0, 0, 1 / 5]] := by
    ext i j
    rw [saitThr_succ, hcore1, diagPart_inv_eq_diagonal hdiag, Matrix.mul_diagonal,
      dropThreshold_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [jacobiIterMatrix_apply hdiag]
    fin_cases i <;> fin_cases j <;> norm_num [T]
  have hinv_explicit : T⁻¹ =
      Matrix.of ![![1 / 5, 1 / 25, -9 / 125], ![0, 1 / 5, 1 / 25], ![0, 0, 1 / 5]] := by
    rw [hinv_eq, jacobiApproxInv_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, sq, diagPart_inv_eq_diagonal hdiag]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp only [jacobiIterMatrix_apply hdiag]
    fin_cases i <;> fin_cases j <;> norm_num [T]
  have hthr_ne : saitThr T (1 / 4) 2 ≠ T⁻¹ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hthr2_eq, hinv_explicit] at h01
    norm_num at h01
  have hthr_nnz : (saitThr T (1 / 4) 2).nnz = 4 := by
    have hsupp : (saitThr T (1 / 4) 2).supportPattern =
        {(0, 0), (0, 2), (1, 1), (2, 2)} := by
      ext ⟨i, j⟩
      rw [Matrix.mem_supportPattern_iff, hthr2_eq]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [Matrix.nnz_def, hsupp]
    simp [Set.ncard_insert_of_notMem]
  have hinv_nnz : T⁻¹.nnz = 6 := by
    have hsupp : T⁻¹.supportPattern =
        {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)} := by
      ext ⟨i, j⟩
      rw [Matrix.mem_supportPattern_iff, hinv_explicit]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [Matrix.nnz_def, hsupp]
    simp [Set.ncard_insert_of_notMem]
  have hcollapse : saitThr T (3 / 2) 1 = 0 := by
    ext i j
    rw [saitThr_succ, saitBasicCore_zero, Matrix.mul_one, diagPart_inv_eq_diagonal hdiag,
      Matrix.mul_diagonal, dropThreshold_apply, Matrix.add_apply, jacobiIterMatrix_apply hdiag]
    fin_cases i <;> fin_cases j <;> norm_num [T]
  have hnot_unit : ¬ IsUnit (saitThr T (3 / 2) 1) := by
    rw [hcollapse]
    exact not_isUnit_zero
  have hrank0 : (saitThr T (3 / 2) 1).rank = 0 := by
    rw [hcollapse, Matrix.rank_zero]
  exact ⟨hupper, hdiag, hthr_upper, hthr_unit, hthr_rank, hthr_diag, hthr_ne, hthr_nnz,
    hinv_nnz, hzero_inv, hcollapse, hnot_unit, hrank0⟩

/-- Concrete `Fin 3` witness over `ℝ` for `saitPat`: on the bidiagonal upper-triangular matrix
`U = [[2, -1, 0], [0, 2, -1], [0, 0, 2]]`, `p = 0, 1, 2` produce three strictly distinct
sparsity patterns (`nnz` equal to `3`, `5`, `6`), matching `walkPattern U.supportPattern p` and
recovering `U.diagPart⁻¹` at `p = 0`, `U.supportPattern` at `p = 1`, and `U⁻¹` at `p = 2`, while
preserving full rank `3` at every level. -/
theorem witness_saitPat_fin_three :
    let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, 0], ![0, 2, -1], ![0, 0, 2]]
    U.IsUpperTriangular ∧ (∀ i : Fin 3, 0 < U i i) ∧ (∀ i j : Fin 3, i ≠ j → U i j ≤ 0) ∧
      (∀ p : ℕ, saitPatSet U p = walkPattern U.supportPattern p) ∧
      saitPat U 0 1 = U.diagPart⁻¹ ∧ (saitPat U 0 1).nnz = 3 ∧
      saitPat U 1 1 ∈ Matrix.sparsitySubmodule ℝ U.supportPattern ∧
      (saitPat U 1 1).nnz = 5 ∧ IsUnit (saitPat U 1 1) ∧ (saitPat U 1 1).rank = 3 ∧
      saitPat U 1 1 ≠ U⁻¹ ∧ saitPat U 2 1 = U⁻¹ ∧ (saitPat U 2 1).nnz = 6 ∧
      saitPat U 0 1 ≠ saitPat U 1 1 ∧ saitPat U 1 1 ≠ saitPat U 2 1 := by
  dsimp only
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, 0], ![0, 2, -1], ![0, 0, 2]]
  have hupper : U.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp at hji <;> norm_num [U]
  have htri : IsTriangular U := IsUpperTriangular.isTriangular hupper
  have hpos : ∀ i : Fin 3, 0 < U i i := fun i ↦ by
    fin_cases i <;> norm_num [U]
  have hdiag : ∀ i : Fin 3, U i i ≠ 0 := fun i ↦ (hpos i).ne'
  have hoff : ∀ i j : Fin 3, i ≠ j → U i j ≤ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [U]
  have hwalk : ∀ p : ℕ, saitPatSet U p = walkPattern U.supportPattern p :=
    fun p ↦ saitPatSet_eq_walkPattern_of_nonneg hpos hoff p
  have hpat0 : saitPat U 0 1 = U.diagPart⁻¹ := saitPat_zero_eq hdiag 1
  have hnnz0 : (saitPat U 0 1).nnz = 3 := by
    rw [nnz_saitPat_eq_of_nonneg hpos hoff 0 1, saitPatSet_zero]
    have hcard : (Matrix.diagSparsity (Fin 3)).ncard = 3 := by
      have hset : Matrix.diagSparsity (Fin 3) = {(0, 0), (1, 1), (2, 2)} := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp
      rw [hset]
      simp [Set.ncard_insert_of_notMem]
    exact hcard
  have hmem1 : saitPat U 1 1 ∈ Matrix.sparsitySubmodule ℝ U.supportPattern :=
    saitPat_one_mem_sparsitySubmodule hdiag 1
  have hnnz1 : (saitPat U 1 1).nnz = 5 := by
    rw [nnz_saitPat_eq_of_nonneg hpos hoff 1 1, saitPatSet_one hdiag]
    have hsupp : U.supportPattern = {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)} := by
      ext ⟨i, j⟩
      rw [Matrix.mem_supportPattern_iff]
      fin_cases i <;> fin_cases j <;> norm_num [U]
    rw [hsupp]
    simp [Set.ncard_insert_of_notMem]
  have hunit1 : IsUnit (saitPat U 1 1) := isUnit_saitPat htri hdiag 1 1
  have hrank1 : (saitPat U 1 1).rank = 3 := by
    simpa [Fintype.card_fin] using rank_saitPat htri hdiag 1 1
  have hpat2 : saitPat U 2 1 = U⁻¹ := saitPat_eq_inv_of_card_le htri hdiag (by simp) 1
  have hnnz2 : (saitPat U 2 1).nnz = 6 := by
    rw [nnz_saitPat_eq_of_nonneg hpos hoff 2 1, saitPatSet_def]
    have hsupp : (saitBasicCore (jacobiIterMatrix U) id 2).supportPattern =
        {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)} := by
      ext ⟨i, j⟩
      rw [Matrix.mem_supportPattern_iff, saitBasicCore_id_two, Matrix.add_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.one_apply, jacobiIterMatrix_apply hdiag]
      fin_cases i <;> fin_cases j <;> norm_num [U]
    rw [hsupp]
    simp [Set.ncard_insert_of_notMem]
  have hne12 : saitPat U 1 1 ≠ U⁻¹ := by
    intro heq
    have hnnz_eq := congrArg Matrix.nnz heq
    rw [← hpat2, hnnz1, hnnz2] at hnnz_eq
    omega
  have hne01 : saitPat U 0 1 ≠ saitPat U 1 1 := by
    intro heq
    have hnnz_eq := congrArg Matrix.nnz heq
    rw [hnnz0, hnnz1] at hnnz_eq
    omega
  have hne12' : saitPat U 1 1 ≠ saitPat U 2 1 := by
    rw [hpat2]
    exact hne12
  exact ⟨hupper, hpos, hoff, hwalk, hpat0, hnnz0, hmem1, hnnz1, hunit1, hrank1, hne12, hpat2,
    hnnz2, hne01, hne12'⟩

/-- Concrete `Fin 3` support-cancellation counterexamples over `ℝ` refuting literal equality
between `(T ^ p).supportPattern` and `(jacobiApproxInv T (p + 1)).supportPattern` (`saitPatSet T
p`): on upper-unitriangular `C₁ = [[1, 1, 1], [0, 1, 1], [0, 0, 1]]`, `(0, 2)` survives in `C₁ ^ 2`
while cancelling in `M₃`; conversely, on upper-unitriangular
`C₂ = [[1, -1, -1/2], [0, 1, -1], [0, 0, 1]]`, `(0, 2)` cancels in `C₂ ^ 2` while surviving in
`M₃`. -/
theorem witness_supportPattern_pow_ne_saitPatSet_fin_three :
    let C₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![0, 1, 1], ![0, 0, 1]]
    let C₂ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, -1, -1 / 2], ![0, 1, -1], ![0, 0, 1]]
    C₁.IsUpperUnitriangular ∧ C₂.IsUpperUnitriangular ∧
      (0, 2) ∈ (C₁ ^ 2).supportPattern ∧ (0, 2) ∉ saitPatSet C₁ 2 ∧
      (C₁ ^ 2).supportPattern ≠ saitPatSet C₁ 2 ∧
      (C₁ ^ 2).supportPattern ≠ (jacobiApproxInv C₁ 3).supportPattern ∧
      (0, 2) ∉ (C₂ ^ 2).supportPattern ∧ (0, 2) ∈ saitPatSet C₂ 2 ∧
      (C₂ ^ 2).supportPattern ≠ saitPatSet C₂ 2 ∧
      (C₂ ^ 2).supportPattern ≠ (jacobiApproxInv C₂ 3).supportPattern := by
  dsimp only
  let C₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![0, 1, 1], ![0, 0, 1]]
  let C₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, -1, -1 / 2], ![0, 1, -1], ![0, 0, 1]]
  have hC₁_u : C₁.IsUpperUnitriangular := by
    refine (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hji <;> norm_num [C₁]
    · fin_cases i <;> norm_num [C₁]
  have hC₂_u : C₂.IsUpperUnitriangular := by
    refine (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hji <;> norm_num [C₂]
    · fin_cases i <;> norm_num [C₂]
  have hdiag₁ : ∀ i : Fin 3, C₁ i i ≠ 0 := fun i ↦ by rw [hC₁_u.apply_diag i]; exact one_ne_zero
  have hdiag₂ : ∀ i : Fin 3, C₂ i i ≠ 0 := fun i ↦ by rw [hC₂_u.apply_diag i]; exact one_ne_zero
  have hC₁_pow : (0, 2) ∈ (C₁ ^ 2).supportPattern := by
    rw [Matrix.mem_supportPattern_iff, sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [C₁]
  have hC₁_pat : (0, 2) ∉ saitPatSet C₁ 2 := by
    rw [mem_saitPatSet_iff, not_not, saitBasicCore_id_two, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.add_apply, Matrix.one_apply, jacobiIterMatrix_apply hdiag₁]
    norm_num [C₁]
  have hC₁_ne : (C₁ ^ 2).supportPattern ≠ saitPatSet C₁ 2 := fun h ↦ hC₁_pat (h ▸ hC₁_pow)
  have hC₁_ne' : (C₁ ^ 2).supportPattern ≠ (jacobiApproxInv C₁ 3).supportPattern := by
    rw [supportPattern_jacobiApproxInv_succ_eq_saitPatSet hdiag₁ 2]
    exact hC₁_ne
  have hC₂_pow : (0, 2) ∉ (C₂ ^ 2).supportPattern := by
    rw [Matrix.mem_supportPattern_iff, not_not, sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [C₂]
  have hC₂_pat : (0, 2) ∈ saitPatSet C₂ 2 := by
    rw [mem_saitPatSet_iff, saitBasicCore_id_two, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp only [Matrix.add_apply, Matrix.one_apply, jacobiIterMatrix_apply hdiag₂]
    norm_num [C₂]
  have hC₂_ne : (C₂ ^ 2).supportPattern ≠ saitPatSet C₂ 2 := fun h ↦ hC₂_pow (h.symm ▸ hC₂_pat)
  have hC₂_ne' : (C₂ ^ 2).supportPattern ≠ (jacobiApproxInv C₂ 3).supportPattern := by
    rw [supportPattern_jacobiApproxInv_succ_eq_saitPatSet hdiag₂ 2]
    exact hC₂_ne
  exact ⟨hC₁_u, hC₂_u, hC₁_pow, hC₁_pat, hC₁_ne, hC₁_ne', hC₂_pow, hC₂_pat, hC₂_ne, hC₂_ne'⟩

end Witnesses

end Papers.arxiv_2106_12836
