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

public import Papers.arxiv_2106_12836.TriangularJacobi

/-!
# Jacobi Iteration, Finite-Series Inverse, and Basic SAIT Witnesses

Formalization of Sections 1–2 of Zhongjie Lu, *A sparse approximate inverse for triangular matrices
based on Jacobi iteration* (`arXiv:2106.12836v2`, updated `2021-11-18`; initial `v1` submitted
`2021-06-24`), under standard Lean axioms.

Recalls triangular predicates, forward/backward substitution (`mulVec_eq_iff_forwardSubst`,
`mulVec_eq_iff_backwardSubst`), Jacobi splitting (`jacobiIterMatrix`, `jacobiStep`), finite
Neumann series inversion (`jacobiApproxInv`, `inv_eq_jacobiApproxInv`), and the Horner / Qin Jiushao
basic SAIT recurrence (`saitStep`, `saitBasicCore`, `saitBasic`) via
`Papers.arxiv_2106_12836.TriangularJacobi`, adds sum-of-products identities
(`jacobiApproxInv_eq_sum_mul`, `jacobiStep_iterate_zero_eq_sum_mulVec`), and records concrete
`Fin 3` over `ℚ` witnesses (`witness_upper_fin_three`, `witness_lower_fin_three`,
`witness_saitBasic_drop_fin_three`, `witness_subst_fin_three`).
-/

public section

namespace Papers.arxiv_2106_12836

open Finset Function
open scoped Matrix

/-! ### Sum-of-products identities (`SAIT.tex`, Section 2, line 280) -/

section SumFormulas

/-- Sum-of-products expansion `jacobiApproxInv T k = ∑ i ∈ range k, T₀ ^ i * D⁻¹`
(`SAIT.tex`, Section 2, line 280). -/
theorem jacobiApproxInv_eq_sum_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (T : Matrix ι ι R) (k : ℕ) :
    jacobiApproxInv T k = ∑ i ∈ Finset.range k, (jacobiIterMatrix T) ^ i * T.diagPart⁻¹ := by
  rw [jacobiApproxInv_def, Finset.sum_mul]

/-- Sum-of-products vector iteration `(jacobiStep T b)^[k] 0 = (∑ i ∈ range k, T₀ ^ i * D⁻¹) *ᵥ b`
(`SAIT.tex`, Section 2, line 272). -/
theorem jacobiStep_iterate_zero_eq_sum_mulVec {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (T : Matrix ι ι K) (b : ι → K) (k : ℕ) :
    (jacobiStep T b)^[k] 0 =
      (∑ i ∈ Finset.range k, (jacobiIterMatrix T) ^ i * T.diagPart⁻¹) *ᵥ b := by
  rw [jacobiStep_iterate_zero, jacobiApproxInv_eq_sum_mul]

end SumFormulas

/-! ### Concrete non-vacuity witnesses on `Fin 3` over `ℚ` -/

section Witnesses

/-- Concrete non-diagonal upper-triangular witness on `Fin 3` over `ℚ`:
`T = Matrix.of ![![2, -1, 3], ![0, 3, -2], ![0, 0, 4]]` is upper triangular, non-diagonal,
invertible, has nilpotent `jacobiIterMatrix T` of exact index `3`, satisfies
`T⁻¹ = jacobiApproxInv T 3` and `saitBasic T id 2 = T⁻¹`, and is not yet inverted at `m = 1`. -/
theorem witness_upper_fin_three :
    let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 3], ![0, 3, -2], ![0, 0, 4]]
    T ≠ T.diagPart ∧ T.IsUpperTriangular ∧ IsTriangular T ∧ IsUnit T ∧
      (jacobiIterMatrix T) ^ 2 ≠ 0 ∧ (jacobiIterMatrix T) ^ 3 = 0 ∧
      T⁻¹ = jacobiApproxInv T 3 ∧ saitBasic T id 2 = T⁻¹ ∧ saitBasic T id 1 ≠ T⁻¹ := by
  dsimp only
  let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 3], ![0, 3, -2], ![0, 0, 4]]
  have hne_diag : T ≠ T.diagPart := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [T] at h01
  have hupper : T.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp at hji <;> norm_num [T]
  have htri : IsTriangular T := IsUpperTriangular.isTriangular hupper
  have hdiag : ∀ i : Fin 3, T i i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [T]
  have hunit : IsUnit T := isUnit_of_isTriangular htri hdiag
  have hpow3 : (jacobiIterMatrix T) ^ 3 = 0 := by
    simpa [Fintype.card_fin] using jacobiIterMatrix_pow_card_eq_zero htri hdiag
  have hpow2 : (jacobiIterMatrix T) ^ 2 ≠ 0 := fun h ↦ by
    have h02 := congrFun (congrFun h 0) 2
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three] at h02
    simp only [jacobiIterMatrix_apply hdiag] at h02
    norm_num [T] at h02
  have hinv3 : T⁻¹ = jacobiApproxInv T 3 := by
    simpa [Fintype.card_fin] using inv_eq_jacobiApproxInv htri hdiag
  have hsait2 : saitBasic T id 2 = T⁻¹ :=
    saitBasic_id_eq_inv htri hdiag (by simp)
  have hsait1 : saitBasic T id 1 ≠ T⁻¹ := fun h ↦ by
    have heq : jacobiApproxInv T 2 = jacobiApproxInv T 3 :=
      (saitBasic_id_eq_jacobiApproxInv T 1).symm.trans (h.trans hinv3)
    have hdiff : (jacobiIterMatrix T) ^ 2 * T.diagPart⁻¹ = 0 := by
      have hsucc := jacobiApproxInv_succ T 2
      rw [← heq] at hsucc
      have h0 : jacobiApproxInv T 2 + 0 =
          jacobiApproxInv T 2 + (jacobiIterMatrix T) ^ 2 * T.diagPart⁻¹ := by
        simpa using hsucc
      exact (add_left_cancel h0).symm
    have h02 := congrFun (congrFun hdiff 0) 2
    rw [Matrix.mul_apply, Fin.sum_univ_three, sq] at h02
    simp only [Matrix.mul_apply, Fin.sum_univ_three, jacobiIterMatrix_apply hdiag,
      diagPart_inv_eq_diagonal hdiag, Matrix.diagonal_apply] at h02
    norm_num [T] at h02
  exact ⟨hne_diag, hupper, htri, hunit, hpow2, hpow3, hinv3, hsait2, hsait1⟩

/-- Concrete non-diagonal lower-triangular witness on `Fin 3` over `ℚ`:
`T = Matrix.of ![![2, 0, 0], ![4, -1, 0], ![-2, 3, 5]]` is lower triangular (and not upper
triangular), invertible, has nilpotent `jacobiIterMatrix T` of exact index `3`, satisfies
`T⁻¹ = jacobiApproxInv T 3` and `saitBasic T id 2 = T⁻¹`, and is not yet inverted at `m = 1`. -/
theorem witness_lower_fin_three :
    let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, 0, 0], ![4, -1, 0], ![-2, 3, 5]]
    ¬ T.IsUpperTriangular ∧ T.IsLowerTriangular ∧ IsTriangular T ∧ IsUnit T ∧
      (jacobiIterMatrix T) ^ 2 ≠ 0 ∧ (jacobiIterMatrix T) ^ 3 = 0 ∧
      T⁻¹ = jacobiApproxInv T 3 ∧ saitBasic T id 2 = T⁻¹ ∧ saitBasic T id 1 ≠ T⁻¹ := by
  dsimp only
  let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, 0, 0], ![4, -1, 0], ![-2, 3, 5]]
  have hnot_upper : ¬ T.IsUpperTriangular := fun h ↦ by
    have h10 := h (by decide : (0 : Fin 3) < 1)
    norm_num [T] at h10
  have hlower : T.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp at hij' <;> norm_num [T]
  have htri : IsTriangular T := IsLowerTriangular.isTriangular hlower
  have hdiag : ∀ i : Fin 3, T i i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [T]
  have hunit : IsUnit T := isUnit_of_isTriangular htri hdiag
  have hpow3 : (jacobiIterMatrix T) ^ 3 = 0 := by
    simpa [Fintype.card_fin] using jacobiIterMatrix_pow_card_eq_zero htri hdiag
  have hpow2 : (jacobiIterMatrix T) ^ 2 ≠ 0 := fun h ↦ by
    have h20 := congrFun (congrFun h 2) 0
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three] at h20
    simp only [jacobiIterMatrix_apply hdiag] at h20
    norm_num [T] at h20
  have hinv3 : T⁻¹ = jacobiApproxInv T 3 := by
    simpa [Fintype.card_fin] using inv_eq_jacobiApproxInv htri hdiag
  have hsait2 : saitBasic T id 2 = T⁻¹ :=
    saitBasic_id_eq_inv htri hdiag (by simp)
  have hsait1 : saitBasic T id 1 ≠ T⁻¹ := fun h ↦ by
    have heq : jacobiApproxInv T 2 = jacobiApproxInv T 3 :=
      (saitBasic_id_eq_jacobiApproxInv T 1).symm.trans (h.trans hinv3)
    have hdiff : (jacobiIterMatrix T) ^ 2 * T.diagPart⁻¹ = 0 := by
      have hsucc := jacobiApproxInv_succ T 2
      rw [← heq] at hsucc
      have h0 : jacobiApproxInv T 2 + 0 =
          jacobiApproxInv T 2 + (jacobiIterMatrix T) ^ 2 * T.diagPart⁻¹ := by
        simpa using hsucc
      exact (add_left_cancel h0).symm
    have h20 := congrFun (congrFun hdiff 2) 0
    rw [Matrix.mul_apply, Fin.sum_univ_three, sq] at h20
    simp only [Matrix.mul_apply, Fin.sum_univ_three, jacobiIterMatrix_apply hdiag,
      diagPart_inv_eq_diagonal hdiag, Matrix.diagonal_apply] at h20
    norm_num [T] at h20
  exact ⟨hnot_upper, hlower, htri, hunit, hpow2, hpow3, hinv3, hsait2, hsait1⟩

/-- Concrete dropping witness on `Fin 3` over `ℚ`: threshold dropping `M ↦ Matrix.of fun i j ↦
if |M i j| < 4 / 5 then 0 else M i j` preserves `IsUpperUnitriangular`, keeps
`saitBasic T drop 2` upper triangular, invertible, and equal to `(T i i)⁻¹` on the diagonal,
while genuinely dropping entries compared with `T⁻¹`. -/
theorem witness_saitBasic_drop_fin_three :
    let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 3], ![0, 3, -2], ![0, 0, 4]]
    let drop : Matrix (Fin 3) (Fin 3) ℚ → Matrix (Fin 3) (Fin 3) ℚ :=
      fun M ↦ Matrix.of fun i j ↦ if |M i j| < 4 / 5 then 0 else M i j
    (saitBasic T drop 2).IsUpperTriangular ∧ IsUnit (saitBasic T drop 2) ∧
      (∀ i : Fin 3, saitBasic T drop 2 i i = (T i i)⁻¹) ∧
      saitBasic T drop 2 ≠ T⁻¹ := by
  dsimp only
  let T : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 3], ![0, 3, -2], ![0, 0, 4]]
  let drop : Matrix (Fin 3) (Fin 3) ℚ → Matrix (Fin 3) (Fin 3) ℚ :=
    fun M ↦ Matrix.of fun i j ↦ if |M i j| < 4 / 5 then 0 else M i j
  have hupper : T.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp at hji <;> norm_num [T]
  have hdiag : ∀ i : Fin 3, T i i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [T]
  have hdropU : ∀ M : Matrix (Fin 3) (Fin 3) ℚ,
      M.IsUpperUnitriangular → (drop M).IsUpperUnitriangular := by
    intro M hM
    refine (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · simp [drop, hM.isUpperTriangular hji]
    · simp [drop, hM.apply_diag i]; norm_num
  have hsait_tri := saitBasic_isUpperTriangular hupper hdiag hdropU 2
  have hsait_unit := isUnit_saitBasic_of_isUpperTriangular hupper hdiag hdropU 2
  have hsait_diag := saitBasic_diag_of_isUpperTriangular hupper hdiag hdropU 2
  have hne : saitBasic T drop 2 ≠ T⁻¹ := by
    rw [← saitBasic_id_eq_inv
      (IsUpperTriangular.isTriangular hupper) hdiag (m := 2) (by simp)]
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [saitBasic_def, saitBasicCore_succ, saitBasicCore_zero,
      Matrix.mul_one, diagPart_inv_eq_diagonal hdiag, Matrix.mul_diagonal, drop, Matrix.of_apply,
      id_eq] at h01
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply,
      jacobiIterMatrix_apply hdiag] at h01
    norm_num [T] at h01
  exact ⟨hsait_tri, hsait_unit, hsait_diag, hne⟩

/-- Concrete non-diagonal forward and backward substitution witness on `Fin 3` over `ℚ`,
exercising `mulVec_eq_iff_forwardSubst` and `mulVec_eq_iff_backwardSubst`. -/
theorem witness_subst_fin_three :
    let L : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, 0, 0], ![4, -1, 0], ![-2, 3, 5]]
    let U : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 3], ![0, 3, -2], ![0, 0, 4]]
    let bL : Fin 3 → ℚ := ![2, 2, -1]
    let xL : Fin 3 → ℚ := ![1, 2, -1]
    let bU : Fin 3 → ℚ := ![1, 8, -4]
    let xU : Fin 3 → ℚ := ![3, 2, -1]
    L ≠ L.diagPart ∧ U ≠ U.diagPart ∧
      (∀ i : Fin 3, xL i =
        (L i i)⁻¹ * (bL i - ∑ k ∈ Finset.univ.filter (· < i), L i k * xL k)) ∧
      (∀ i : Fin 3, xU i =
        (U i i)⁻¹ * (bU i - ∑ k ∈ Finset.univ.filter (i < ·), U i k * xU k)) ∧
      L *ᵥ xL = bL ∧ U *ᵥ xU = bU := by
  dsimp only
  let L : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, 0, 0], ![4, -1, 0], ![-2, 3, 5]]
  let U : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 3], ![0, 3, -2], ![0, 0, 4]]
  let bL : Fin 3 → ℚ := ![2, 2, -1]
  let xL : Fin 3 → ℚ := ![1, 2, -1]
  let bU : Fin 3 → ℚ := ![1, 8, -4]
  let xU : Fin 3 → ℚ := ![3, 2, -1]
  have hLne : L ≠ L.diagPart := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0
    norm_num [L] at h10
  have hUne : U ≠ U.diagPart := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [U] at h01
  have hL : L.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp at hij' <;> norm_num [L]
  have hU : U.IsUpperTriangular := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp at hji <;> norm_num [U]
  have hLdiag : ∀ i : Fin 3, L i i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [L]
  have hUdiag : ∀ i : Fin 3, U i i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [U]
  have hLsub : ∀ i : Fin 3,
      xL i = (L i i)⁻¹ * (bL i - ∑ k ∈ Finset.univ.filter (· < i), L i k * xL k) := by
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_three]
    fin_cases i <;> simp [L, bL, xL] <;> norm_num
  have hUsub : ∀ i : Fin 3,
      xU i = (U i i)⁻¹ * (bU i - ∑ k ∈ Finset.univ.filter (i < ·), U i k * xU k) := by
    intro i
    rw [Finset.sum_filter, Fin.sum_univ_three]
    fin_cases i <;> simp [U, bU, xU] <;> norm_num
  exact ⟨hLne, hUne, hLsub, hUsub,
    (mulVec_eq_iff_forwardSubst hL hLdiag bL xL).mpr hLsub,
    (mulVec_eq_iff_backwardSubst hU hUdiag bU xU).mpr hUsub⟩

end Witnesses

end Papers.arxiv_2106_12836
