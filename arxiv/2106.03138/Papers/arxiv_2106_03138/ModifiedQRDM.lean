module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Dessole, Fabio Marcuzzi, "Deviation
   Maximization for Rank-Revealing QR Factorizations", arXiv:2106.03138 (v1),
   https://arxiv.org/abs/2106.03138, DOI: https://doi.org/10.1007/s11075-022-01291-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03138.DeviationMaximization
public import Papers.arxiv_2106_03138.RankRevealingQR

import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Modified QR with Deviation Maximization, Early-Break Panel Reduction, and Fallback

For finite real rectangular matrices `A : Matrix (Fin m) (Fin n) ℝ`, this module formalizes
candidate column-norm conditioning guards, the early-break block Householder / compact WY partial
QR extension, the modified rank-revealing QR step (`QRDM2`) and multi-step driver for arbitrary
relaxed cosine thresholds, fallback switching to standard column pivoting (`QRP`) below a norm
tolerance, a rank-deficient coplanar early-break witness, and a boundary witness for the inner
loop guard under standard Lean axioms inside `namespace Papers.arxiv_2106_03138`.

## Main declarations

- `ne_zero_of_lt_maxColNorm`, `isUnit_colNormDiag_of_mem_dmCandidateFinset`,
  `abs_colNormInvDiag_apply_le`, `isUnit_colNormDiag_dmSubmatrix_of_lt_maxColNorm`.
- `PartialPivotedQR.blockBreakCount`, `PartialPivotedQR.add_blockBreakCount_le_rows_of_pos`,
  `PartialPivotedQR.blockBreakReflector`, `PartialPivotedQR.blockBreakUpperT`,
  `PartialPivotedQR.isUnit_blockBreakUpperT_of_pos`, `PartialPivotedQR.extendBlockBreak`,
  `PartialPivotedQR.norm_colVec_extendBlockBreak_R₂₂`,
  `PartialPivotedQR.isUnit_extendBlockBreak_R₁₁_of_pos`.
- `PartialPivotedQR.qrdm2Threshold`, `PartialPivotedQR.qrdm2PivotPerm`,
  `PartialPivotedQR.qrdm2AcceptedCount`, `PartialPivotedQR.qrdm2Step`,
  `PartialPivotedQR.qrdm2Step_spec`, `PartialPivotedQR.qrdm2StepCapped`,
  `PartialPivotedQR.qrdm2StepWithFallback`, `PartialPivotedQR.qrdm2StepWithFallback_spec`,
  `PartialPivotedQR.rank_eq_of_isUnit_of_R₂₂_eq_zero`, `qrdm2Run`, `qrdm2Run_spec`.
- `qrdm2CoplanarWitness`, `exists_qrdm2Step_early_break_isUnit`,
  `counterexample_alg4_strict_succ_guard`.

## Source correspondence

Anchored to Section 4 (`\label{sec_implementation_issues}`, lines 687–732) of Monica Dessole and
Fabio Marcuzzi, *Deviation Maximization for Rank-Revealing QR Factorizations*
(`arXiv:2106.03138v1`):

- Candidate column-norm guard, diagonal rescaling conditioning, and `QRP` fallback
  (`\label{eq:column_norm_bound_DM}`, lines 687–696): `ne_zero_of_lt_maxColNorm`,
  `isUnit_colNormDiag_of_mem_dmCandidateFinset`, `abs_colNormInvDiag_apply_le`,
  `PartialPivotedQR.qrdm2StepWithFallback`, `PartialPivotedQR.qrdm2StepWithFallback_spec`.
- Algorithm 4 (`\label{alg:QRDM_mod}`, lines 696–730): `PartialPivotedQR.blockBreakCount`,
  `PartialPivotedQR.extendBlockBreak`, `PartialPivotedQR.norm_colVec_extendBlockBreak_R₂₂`,
  `PartialPivotedQR.qrdm2Threshold`, `PartialPivotedQR.qrdm2Step`,
  `PartialPivotedQR.qrdm2Step_spec`, `qrdm2Run`, `qrdm2Run_spec`,
  `exists_qrdm2Step_early_break_isUnit`.
- Transposition swap-chain permutations (line 731):
  `PartialPivotedQR.exists_swap_list_qrdm2PivotPerm`.

## Formalization Notes

- **Algorithm 4 line 7 inner-loop break guard (`\label{alg:modified_houseQR_check}`, line 711 vs.
  lines 726–727)**: Line 711 writes `if l + 1 < k_s and ‖[A]_{n_s+l+1:m, n_s+l+1}‖ < ε_s then
  break` for 1-based `l = 1, …, k_s`. At `l = k_s - 1`, `l + 1 = k_s` violates `l + 1 < k_s`,
  skipping the norm check on column `k_s` (`counterexample_alg4_strict_succ_guard`).
  Using `l < k_s` (`l + 1 ≤ k_s` in 1-based indexing, encoded by `panelBreakCount`) matches lines
  726–727 and ensures every accepted diagonal entry has modulus at least `ε_s`.
-/

public section

namespace Papers.arxiv_2106_03138

open Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Candidate Norm-Guard and Diagonal-Scaling Conditioning -/

section CandidateNormGuard

/-- If `0 ≤ ε_tol < maxColNorm M` and `0 < τ`, then `M ≠ 0` and `0 < τ * maxColNorm M`. -/
theorem ne_zero_of_lt_maxColNorm {m' n' : ℕ} {M : Matrix (Fin m') (Fin n') ℝ}
    {ε_tol τ : ℝ} (hε : 0 ≤ ε_tol) (hM : ε_tol < maxColNorm M) (hτ : 0 < τ) :
    M ≠ 0 ∧ 0 < τ * maxColNorm M := by
  have hpos : 0 < maxColNorm M := lt_of_le_of_lt hε hM
  exact ⟨fun h0 ↦ hpos.ne' (by simp [h0]), mul_pos hτ hpos⟩

/-- Under `0 ≤ ε_tol < maxColNorm M` and `0 < τ`, any candidate submatrix `M.submatrix id sel`
(`∀ p, sel p ∈ dmCandidateFinset M τ`) has nonsingular `colNormDiag` with inverse
`colNormInvDiag`. -/
theorem isUnit_colNormDiag_of_mem_dmCandidateFinset {m' n' : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix (Fin m') (Fin n') ℝ} {ε_tol τ : ℝ}
    (hε : 0 ≤ ε_tol) (hM : ε_tol < maxColNorm M) (hτ : 0 < τ) (sel : ι ↪ Fin n')
    (hsel : ∀ p, sel p ∈ dmCandidateFinset M τ) :
    IsUnit (colNormDiag (M.submatrix id sel)) ∧
      (colNormDiag (M.submatrix id sel))⁻¹ = colNormInvDiag (M.submatrix id sel) := by
  have hτM : 0 < τ * maxColNorm M := (ne_zero_of_lt_maxColNorm hε hM hτ).2
  have hcol : ∀ p : ι, colVec (M.submatrix id sel) p ≠ 0 := fun p ↦ by
    rw [colVec_submatrix_id]
    exact norm_ne_zero_iff.mp (hτM.trans_le (mem_dmCandidateFinset.mp (hsel p))).ne'
  exact ⟨isUnit_colNormDiag hcol, inv_colNormDiag_eq_colNormInvDiag hcol⟩

/-- When `0 < ε_tol < maxColNorm M` and `0 < τ`, every diagonal entry of
`(colNormDiag (M.submatrix id sel))⁻¹` on `dmCandidateFinset M τ` has magnitude at most
`(τ * maxColNorm M)⁻¹ < (τ * ε_tol)⁻¹`. -/
theorem abs_colNormInvDiag_apply_le {m' n' : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix (Fin m') (Fin n') ℝ} {ε_tol τ : ℝ} (hε : 0 < ε_tol)
    (hM : ε_tol < maxColNorm M) (hτ : 0 < τ) (sel : ι ↪ Fin n')
    (hsel : ∀ p, sel p ∈ dmCandidateFinset M τ) (p : ι) :
    |(colNormDiag (M.submatrix id sel))⁻¹ p p| ≤ (τ * maxColNorm M)⁻¹ ∧
      (τ * maxColNorm M)⁻¹ < (τ * ε_tol)⁻¹ := by
  rw [(isUnit_colNormDiag_of_mem_dmCandidateFinset hε.le hM hτ sel hsel).2, colNormInvDiag_apply,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, colVec_submatrix_id, abs_inv, abs_norm]
  have hτ_tol : 0 < τ * ε_tol := mul_pos hτ hε
  have hτ_lt : τ * ε_tol < τ * maxColNorm M := mul_lt_mul_of_pos_left hM hτ
  exact ⟨inv_anti₀ (hτ_tol.trans hτ_lt) (mem_dmCandidateFinset.mp (hsel p)),
    inv_strictAnti₀ hτ_tol hτ_lt⟩

/-- Specialization of candidate diagonal-scaling bounds to `dmSubmatrix M hn' τ δ`. -/
theorem isUnit_colNormDiag_dmSubmatrix_of_lt_maxColNorm {m' n' : ℕ}
    {M : Matrix (Fin m') (Fin n') ℝ} (hn' : 0 < n') {ε_tol τ : ℝ} (hε : 0 < ε_tol)
    (hM : ε_tol < maxColNorm M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) :
    IsUnit (colNormDiag (dmSubmatrix M hn' τ δ)) ∧
      ∀ p : Fin (dmCount M hn' τ δ),
        |(colNormDiag (dmSubmatrix M hn' τ δ))⁻¹ p p| < (τ * ε_tol)⁻¹ := by
  have hsel : ∀ p, dmSelectionEmb M hn' τ δ p ∈ dmCandidateFinset M τ := fun p ↦ by
    rw [dmSelectionEmb_apply]
    exact dmSelectedList_subset_dmCandidateFinset hn' hτ1 δ (List.getElem_mem _)
  rw [dmSubmatrix_def]
  refine ⟨(isUnit_colNormDiag_of_mem_dmCandidateFinset hε.le hM hτ0 _ hsel).1, fun p ↦ ?_⟩
  obtain ⟨hle, hlt⟩ := abs_colNormInvDiag_apply_le hε hM hτ0 _ hsel p
  exact hle.trans_lt hlt

end CandidateNormGuard

/-! ### 2. Early-Break Block QR Extension -/

section EarlyBreakExtension

private def finSplitEquiv' {s m : ℕ} (hsm : s ≤ m) : Fin s ⊕ Fin (m - s) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsm))

private def liftTrailingPerm' {s n : ℕ} (hsn : s ≤ n) (σ : Equiv.Perm (Fin (n - s))) :
    Equiv.Perm (Fin n) :=
  (finSplitEquiv' hsn).symm.trans (((Equiv.refl (Fin s)).sumCongr σ).trans (finSplitEquiv' hsn))

private def liftTrailingOrthogonal' {s m : ℕ} (hsm : s ≤ m)
    (U : Matrix (Fin (m - s)) (Fin (m - s)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 U).submatrix
    (finSplitEquiv' hsm).symm (finSplitEquiv' hsm).symm

private lemma liftTrailingOrthogonal'_mem {s m : ℕ} (hsm : s ≤ m)
    {U : Matrix (Fin (m - s)) (Fin (m - s)) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin (m - s)) ℝ) :
    liftTrailingOrthogonal' hsm U ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff']
  have hfb : (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 U)ᵀ *
      fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 U = 1 := by
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [(mem_orthogonalGroup_iff' _ _).mp hU, fromBlocks_one]
  rw [liftTrailingOrthogonal', transpose_submatrix, submatrix_mul_equiv, hfb, submatrix_one_equiv]

private lemma isUnit_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M : Matrix α α ℝ} (e : β ≃ α) (hM : IsUnit M) :
    IsUnit (M.submatrix e e) := by
  rw [(M.submatrix e e).isUnit_iff_isUnit_det, det_submatrix_equiv_self]
  exact M.isUnit_iff_isUnit_det.mp hM

private lemma partialQRMatrix_eq_submatrix' {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (R₁₁ : Matrix (Fin s) (Fin s) ℝ) (R₁₂ : Matrix (Fin s) (Fin (n - s)) ℝ)
    (R₂₂ : Matrix (Fin (m - s)) (Fin (n - s)) ℝ) :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ =
      (fromBlocks R₁₁ R₁₂ 0 R₂₂).submatrix (finSplitEquiv' hsm).symm (finSplitEquiv' hsn).symm :=
  partialQRMatrix_def hsm hsn R₁₁ R₁₂ R₂₂

private lemma partialQRMatrix_mul_liftTrailingPerm' {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (R₁₁ : Matrix (Fin s) (Fin s) ℝ) (R₁₂ : Matrix (Fin s) (Fin (n - s)) ℝ)
    (R₂₂ : Matrix (Fin (m - s)) (Fin (n - s)) ℝ) (σ : Equiv.Perm (Fin (n - s))) :
    partialQRMatrix hsm hsn R₁₁ R₁₂ R₂₂ * colPermMatrix (liftTrailingPerm' hsn σ) =
      partialQRMatrix hsm hsn R₁₁ (R₁₂ * colPermMatrix σ) (R₂₂ * colPermMatrix σ) := by
  have hperm : colPermMatrix (liftTrailingPerm' hsn σ) =
      (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0 0 (colPermMatrix σ)).submatrix
        (finSplitEquiv' hsn).symm (finSplitEquiv' hsn).symm := by
    ext i j; obtain ⟨x, rfl⟩ := (finSplitEquiv' hsn).surjective i
    obtain ⟨y, rfl⟩ := (finSplitEquiv' hsn).surjective j
    simp only [colPermMatrix_apply, submatrix_apply, Equiv.symm_apply_apply, liftTrailingPerm',
      Equiv.trans_apply, (finSplitEquiv' hsn).injective.eq_iff]
    rcases x with a | a <;> rcases y with b | b <;> simp [Matrix.one_apply, colPermMatrix_apply]
  rw [partialQRMatrix_eq_submatrix', partialQRMatrix_eq_submatrix', hperm, submatrix_mul_equiv,
    fromBlocks_multiply]; simp

private lemma liftTrailingOrthogonal'_mul_partialQRMatrix {m n s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n)
    (U : Matrix (Fin (m - s)) (Fin (m - s)) ℝ) (X : Matrix (Fin s) (Fin s) ℝ)
    (Y : Matrix (Fin s) (Fin (n - s)) ℝ) (Z : Matrix (Fin (m - s)) (Fin (n - s)) ℝ) :
    liftTrailingOrthogonal' hsm U * partialQRMatrix hsm hsn X Y Z =
      partialQRMatrix hsm hsn X Y (U * Z) := by
  rw [liftTrailingOrthogonal', partialQRMatrix_eq_submatrix', partialQRMatrix_eq_submatrix',
    submatrix_mul_equiv, fromBlocks_multiply]; simp

private lemma isUpperTriangular_fromBlocks_submatrix' {s l : ℕ}
    {R₁₁ : Matrix (Fin s) (Fin s) ℝ} {B : Matrix (Fin s) (Fin l) ℝ} {T : Matrix (Fin l) (Fin l) ℝ}
    (hR : R₁₁.IsUpperTriangular) (hT : T.IsUpperTriangular) :
    ((fromBlocks R₁₁ B 0 T).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).IsUpperTriangular := by
  intro i j hij; change j < i at hij
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · exact hR (by
      change b < a; simp only [Fin.lt_def, finSumFinEquiv_apply_left, Fin.val_castAdd] at hij ⊢
      exact hij)
  · exfalso; simp only [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd] at hij; omega
  · rfl
  · exact hT (by
      change b < a; simp only [Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hij ⊢
      omega)

private lemma finSumFinEquiv_symm_lt' (s l : ℕ) {i : Fin (s + l)} (hi : (i : ℕ) < s) :
    finSumFinEquiv.symm i = Sum.inl ⟨i, hi⟩ :=
  finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)

private lemma finSumFinEquiv_symm_ge' (s l : ℕ) {i : Fin (s + l)} (hi : s ≤ (i : ℕ)) :
    finSumFinEquiv.symm i = Sum.inr ⟨(i : ℕ) - s, by omega⟩ :=
  finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply]; ext; simp; omega)

namespace PartialPivotedQR
variable {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : ns ≤ m} {hsn : ns ≤ n}
  (P : PartialPivotedQR A ns hsm hsn) {k : ℕ} (hsn' : ns + k ≤ n)
  (σ : Equiv.Perm (Fin (n - ns))) (ε : ℝ)

/-- Accepted Householder step count `panelBreakCount (P.blockPanel hsn' σ) ε` before break. -/
noncomputable abbrev blockBreakCount : ℕ := panelBreakCount (P.blockPanel hsn' σ) ε

theorem blockBreakCount_def :
    P.blockBreakCount hsn' σ ε = panelBreakCount (P.blockPanel hsn' σ) ε := by rfl

theorem blockBreakCount_le_panel : P.blockBreakCount hsn' σ ε ≤ k :=
  panelBreakCount_le (P.blockPanel hsn' σ) ε

theorem add_blockBreakCount_le_cols : ns + P.blockBreakCount hsn' σ ε ≤ n := by
  have hk := P.blockBreakCount_le_panel hsn' σ ε; omega

/-- When `0 < ε`, `ns + P.blockBreakCount hsn' σ ε ≤ m` holds unconditionally. -/
theorem add_blockBreakCount_le_rows_of_pos {ε : ℝ} (hε : 0 < ε) :
    ns + P.blockBreakCount hsn' σ ε ≤ m := by
  rw [blockBreakCount_def]
  have hm := panelBreakCount_le_rows_of_pos (P.blockPanel hsn' σ) hε; omega

/-- Orthogonal compact WY reflector formed from the accepted Householder vectors. -/
noncomputable def blockBreakReflector : Matrix (Fin (m - ns)) (Fin (m - ns)) ℝ :=
  compactWYMatrix (panelBreakVecs (P.blockPanel hsn' σ) ε)

theorem blockBreakReflector_def :
    P.blockBreakReflector hsn' σ ε =
      compactWYMatrix (panelBreakVecs (P.blockPanel hsn' σ) ε) := by rfl

theorem blockBreakReflector_mem_orthogonalGroup :
    P.blockBreakReflector hsn' σ ε ∈ Matrix.orthogonalGroup (Fin (m - ns)) ℝ := by
  rw [blockBreakReflector_def]; exact compactWYMatrix_mem_orthogonalGroup _

/-- Compact WY update identity `(P.blockBreakReflector hsn' σ ε)ᵀ * B = B - Y * Wᵀ * Yᵀ B`. -/
theorem blockBreakReflector_transpose_mul {col : Type*} (B : Matrix (Fin (m - ns)) col ℝ) :
    (P.blockBreakReflector hsn' σ ε)ᵀ * B =
      B - compactWYY (panelBreakVecs (P.blockPanel hsn' σ) ε) *
        (compactWYW (panelBreakVecs (P.blockPanel hsn' σ) ε))ᵀ *
        ((compactWYY (panelBreakVecs (P.blockPanel hsn' σ) ε))ᵀ * B) := by
  rw [blockBreakReflector_def, compactWYMatrix_transpose_mul]

/-- Leading `ns × blockBreakCount` sub-block of `P.R₁₂ * colPermMatrix σ`. -/
noncomputable def blockBreakTopLead : Matrix (Fin ns) (Fin (P.blockBreakCount hsn' σ ε)) ℝ :=
  (P.R₁₂ * colPermMatrix σ).submatrix id
    (Fin.castLE (by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega))

theorem blockBreakTopLead_def :
    P.blockBreakTopLead hsn' σ ε = (P.R₁₂ * colPermMatrix σ).submatrix id
      (Fin.castLE (by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega)) := by rfl

@[simp, grind =] theorem blockBreakTopLead_apply (i : Fin ns)
    (j : Fin (P.blockBreakCount hsn' σ ε)) :
    P.blockBreakTopLead hsn' σ ε i j =
      P.R₁₂ i (σ ⟨j, by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩) := by
  rw [blockBreakTopLead_def, submatrix_apply, id_eq, mul_colPermMatrix_apply]; rfl

/-- Remaining `ns × (n - (ns + blockBreakCount))` sub-block of `P.R₁₂ * colPermMatrix σ`. -/
noncomputable def blockBreakTopTrail :
    Matrix (Fin ns) (Fin (n - (ns + P.blockBreakCount hsn' σ ε))) ℝ :=
  (P.R₁₂ * colPermMatrix σ).submatrix id
    (fun j : Fin (n - (ns + P.blockBreakCount hsn' σ ε)) ↦
      ⟨P.blockBreakCount hsn' σ ε + j, by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩)

theorem blockBreakTopTrail_def :
    P.blockBreakTopTrail hsn' σ ε = (P.R₁₂ * colPermMatrix σ).submatrix id
      (fun j : Fin (n - (ns + P.blockBreakCount hsn' σ ε)) ↦
        ⟨P.blockBreakCount hsn' σ ε + j,
          by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩) := by rfl

@[simp, grind =] theorem blockBreakTopTrail_apply (i : Fin ns)
    (j : Fin (n - (ns + P.blockBreakCount hsn' σ ε))) :
    P.blockBreakTopTrail hsn' σ ε i j =
      P.R₁₂ i (σ ⟨P.blockBreakCount hsn' σ ε + j,
        by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩) := by
  rw [blockBreakTopTrail_def, submatrix_apply, id_eq, mul_colPermMatrix_apply]

/-- Top-left `l × l` block (`l = P.blockBreakCount hsn' σ ε`) of the reflected trailing matrix. -/
noncomputable def blockBreakUpperT (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    Matrix (Fin (P.blockBreakCount hsn' σ ε)) (Fin (P.blockBreakCount hsn' σ ε)) ℝ :=
  ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)).submatrix
    (Fin.castLE (by omega))
    (Fin.castLE (by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega))

theorem blockBreakUpperT_def (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    P.blockBreakUpperT hsn' σ ε hlm =
      ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)).submatrix
        (Fin.castLE (by omega))
        (Fin.castLE (by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega)) := by rfl

@[simp, grind =] theorem blockBreakUpperT_apply (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m)
    (i j : Fin (P.blockBreakCount hsn' σ ε)) :
    P.blockBreakUpperT hsn' σ ε hlm i j =
      ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ))
        ⟨i, by omega⟩ ⟨j, by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩ := by rfl

/-- Top `l × (n - (ns + l))` trailing block of the reflected trailing matrix when `ns + l ≤ m`. -/
noncomputable def blockBreakUpperTrail (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    Matrix (Fin (P.blockBreakCount hsn' σ ε)) (Fin (n - (ns + P.blockBreakCount hsn' σ ε))) ℝ :=
  ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)).submatrix
    (Fin.castLE (by omega)) (fun j : Fin (n - (ns + P.blockBreakCount hsn' σ ε)) ↦
      ⟨P.blockBreakCount hsn' σ ε + j, by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩)

theorem blockBreakUpperTrail_def (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    P.blockBreakUpperTrail hsn' σ ε hlm =
      ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)).submatrix
        (Fin.castLE (by omega)) (fun j : Fin (n - (ns + P.blockBreakCount hsn' σ ε)) ↦
          ⟨P.blockBreakCount hsn' σ ε + j,
            by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩) := by rfl

@[simp, grind =] theorem blockBreakUpperTrail_apply (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m)
    (i : Fin (P.blockBreakCount hsn' σ ε)) (j : Fin (n - (ns + P.blockBreakCount hsn' σ ε))) :
    P.blockBreakUpperTrail hsn' σ ε hlm i j =
      ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)) ⟨i, by omega⟩
        ⟨P.blockBreakCount hsn' σ ε + j,
          by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩ := by rfl

private lemma blockBreakReflector_transpose_mul_R₂₂_castLE (i : Fin (m - ns))
    (j : Fin (P.blockBreakCount hsn' σ ε)) :
    ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)) i
        ⟨j, by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩ =
      ((compactWYMatrix (panelBreakVecs (P.blockPanel hsn' σ) ε))ᵀ * P.blockPanel hsn' σ) i
        (Fin.castLE (panelBreakCount_le (P.blockPanel hsn' σ) ε) j) := by
  rw [blockBreakReflector_def, Matrix.mul_apply, Matrix.mul_apply]; rfl

theorem isUpperTriangular_blockBreakUpperT (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    (P.blockBreakUpperT hsn' σ ε hlm).IsUpperTriangular := fun i j hji ↦ by
  rw [blockBreakUpperT_apply, P.blockBreakReflector_transpose_mul_R₂₂_castLE]
  exact compactWYMatrix_panelBreakVecs_transpose_mul_eq_zero_of_lt (P.blockPanel hsn' σ) ε
    ⟨i, by omega⟩ j hji

theorem le_abs_blockBreakUpperT_diag (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m)
    (p : Fin (P.blockBreakCount hsn' σ ε)) :
    ε ≤ |P.blockBreakUpperT hsn' σ ε hlm p p| := by
  rw [blockBreakUpperT_apply, P.blockBreakReflector_transpose_mul_R₂₂_castLE]
  exact le_abs_compactWYMatrix_panelBreakVecs_diag_of_le (P.blockPanel hsn' σ)
    (by rw [← blockBreakCount_def]; omega) p

theorem isUnit_blockBreakUpperT_of_pos {ε : ℝ} (hε : 0 < ε)
    (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    IsUnit (P.blockBreakUpperT hsn' σ ε hlm) := by
  rw [(P.blockBreakUpperT hsn' σ ε hlm).isUnit_iff_isUnit_det,
    det_of_isUpperTriangular (P.isUpperTriangular_blockBreakUpperT hsn' σ ε hlm),
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
    abs_ne_zero.mp (hε.trans_le (P.le_abs_blockBreakUpperT_diag hsn' σ ε hlm p)).ne'

private lemma partialQRMatrix_extendBlockBreak_eq (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    partialQRMatrix hlm (P.add_blockBreakCount_le_cols hsn' σ ε)
        ((fromBlocks P.R₁₁ (P.blockBreakTopLead hsn' σ ε) 0
          (P.blockBreakUpperT hsn' σ ε hlm)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        ((fromRows (P.blockBreakTopTrail hsn' σ ε)
          (P.blockBreakUpperTrail hsn' σ ε hlm)).submatrix finSumFinEquiv.symm id)
        (((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)).submatrix
          (fun i : Fin (m - (ns + P.blockBreakCount hsn' σ ε)) ↦
            ⟨P.blockBreakCount hsn' σ ε + i, by omega⟩)
          (fun j : Fin (n - (ns + P.blockBreakCount hsn' σ ε)) ↦
            ⟨P.blockBreakCount hsn' σ ε + j,
              by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩)) =
      partialQRMatrix hsm hsn P.R₁₁ (P.R₁₂ * colPermMatrix σ)
        ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)) := by
  let l := P.blockBreakCount hsn' σ ε; have hln := P.add_blockBreakCount_le_cols hsn' σ ε
  ext i j; by_cases hi : (i : ℕ) < ns
  · by_cases hj : (j : ℕ) < ns
    · rw [partialQRMatrix_lt_lt hlm hln _ _ _ (by omega) (by omega),
        partialQRMatrix_lt_lt hsm hsn _ _ _ hi hj, submatrix_apply,
        finSumFinEquiv_symm_lt' ns l hi, finSumFinEquiv_symm_lt' ns l hj]; rfl
    · replace hj := Nat.le_of_not_lt hj; by_cases hjnl : (j : ℕ) < ns + l
      · rw [partialQRMatrix_lt_lt hlm hln _ _ _ (by omega) hjnl,
          partialQRMatrix_lt_ge hsm hsn _ _ _ hi hj, submatrix_apply,
          finSumFinEquiv_symm_lt' ns l hi, finSumFinEquiv_symm_ge' ns l hj]
        simp [blockBreakTopLead_apply]
      · replace hjnl := Nat.le_of_not_lt hjnl
        rw [partialQRMatrix_lt_ge hlm hln _ _ _ (by omega) hjnl,
          partialQRMatrix_lt_ge hsm hsn _ _ _ hi hj, submatrix_apply,
          finSumFinEquiv_symm_lt' ns l hi, id_eq, fromRows_apply_inl, blockBreakTopTrail_apply,
          mul_colPermMatrix_apply,
          show (⟨l + ((j : ℕ) - (ns + l)), by omega⟩ : Fin (n - ns)) = ⟨(j : ℕ) - ns, by omega⟩
            by ext; simp; omega]
  · replace hi := Nat.le_of_not_lt hi; by_cases hj : (j : ℕ) < ns
    · by_cases hinl : (i : ℕ) < ns + l
      · rw [partialQRMatrix_lt_lt hlm hln _ _ _ hinl (by omega),
          partialQRMatrix_ge_lt hsm hsn _ _ _ hi hj, submatrix_apply,
          finSumFinEquiv_symm_ge' ns l hi, finSumFinEquiv_symm_lt' ns l hj]; rfl
      · rw [partialQRMatrix_ge_lt hlm hln _ _ _ (Nat.le_of_not_lt hinl) (by omega),
          partialQRMatrix_ge_lt hsm hsn _ _ _ hi hj]
    · replace hj := Nat.le_of_not_lt hj; rw [partialQRMatrix_ge_ge hsm hsn _ _ _ hi hj]
      by_cases hinl : (i : ℕ) < ns + l <;> by_cases hjnl : (j : ℕ) < ns + l
      · rw [partialQRMatrix_lt_lt hlm hln _ _ _ hinl hjnl, submatrix_apply,
          finSumFinEquiv_symm_ge' ns l hi, finSumFinEquiv_symm_ge' ns l hj]
        simp [blockBreakUpperT_apply]
      · replace hjnl := Nat.le_of_not_lt hjnl
        rw [partialQRMatrix_lt_ge hlm hln _ _ _ hinl hjnl, submatrix_apply,
          finSumFinEquiv_symm_ge' ns l hi, id_eq, fromRows_apply_inr, blockBreakUpperTrail_apply,
          show (⟨l + ((j : ℕ) - (ns + l)), by omega⟩ : Fin (n - ns)) = ⟨(j : ℕ) - ns, by omega⟩
            by ext; simp; omega]
      · replace hinl := Nat.le_of_not_lt hinl
        rw [partialQRMatrix_ge_lt hlm hln _ _ _ hinl hjnl]
        have hj_lt : (j : ℕ) - ns < l := by omega
        have hpan := compactWYMatrix_panelBreakVecs_transpose_mul_eq_zero_of_lt
          (P.blockPanel hsn' σ) ε ⟨(i : ℕ) - ns, by omega⟩ ⟨(j : ℕ) - ns, hj_lt⟩ (by simp; omega)
        rw [← P.blockBreakReflector_transpose_mul_R₂₂_castLE hsn' σ ε ⟨(i : ℕ) - ns, by omega⟩
          ⟨(j : ℕ) - ns, hj_lt⟩] at hpan; exact hpan.symm
      · replace hinl := Nat.le_of_not_lt hinl; replace hjnl := Nat.le_of_not_lt hjnl
        rw [partialQRMatrix_ge_ge hlm hln _ _ _ hinl hjnl, submatrix_apply,
          show (⟨l + ((i : ℕ) - (ns + l)), by omega⟩ : Fin (m - ns)) = ⟨(i : ℕ) - ns, by omega⟩
            by ext; simp; omega,
          show (⟨l + ((j : ℕ) - (ns + l)), by omega⟩ : Fin (n - ns)) = ⟨(j : ℕ) - ns, by omega⟩
            by ext; simp; omega]

/-- **Early-break block QR extension**: advances `P` to `ns + P.blockBreakCount hsn' σ ε`,
retaining any `k - l` rejected panel columns at the leading positions of the updated `R₂₂`. -/
noncomputable def extendBlockBreak (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    PartialPivotedQR A (ns + P.blockBreakCount hsn' σ ε) hlm
      (P.add_blockBreakCount_le_cols hsn' σ ε) where
  perm := P.perm * liftTrailingPerm' hsn σ
  Q := P.Q * ⟨liftTrailingOrthogonal' hsm (P.blockBreakReflector hsn' σ ε),
    liftTrailingOrthogonal'_mem hsm (P.blockBreakReflector_mem_orthogonalGroup hsn' σ ε)⟩
  R₁₁ := (fromBlocks P.R₁₁ (P.blockBreakTopLead hsn' σ ε) 0
    (P.blockBreakUpperT hsn' σ ε hlm)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  R₁₂ := (fromRows (P.blockBreakTopTrail hsn' σ ε)
    (P.blockBreakUpperTrail hsn' σ ε hlm)).submatrix finSumFinEquiv.symm id
  R₂₂ := ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)).submatrix
    (fun i : Fin (m - (ns + P.blockBreakCount hsn' σ ε)) ↦
      ⟨P.blockBreakCount hsn' σ ε + i, by omega⟩)
    (fun j : Fin (n - (ns + P.blockBreakCount hsn' σ ε)) ↦
      ⟨P.blockBreakCount hsn' σ ε + j, by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩)
  isUpperTriangular_R₁₁ := isUpperTriangular_fromBlocks_submatrix' P.isUpperTriangular_R₁₁
    (P.isUpperTriangular_blockBreakUpperT hsn' σ ε hlm)
  eq_mul := by
    rw [colPermMatrix_mul, ← Matrix.mul_assoc, P.eq_mul, Matrix.mul_assoc,
      partialQRMatrix_mul_liftTrailingPerm', Submonoid.coe_mul, Matrix.mul_assoc,
      P.partialQRMatrix_extendBlockBreak_eq hsn' σ ε hlm,
      liftTrailingOrthogonal'_mul_partialQRMatrix, ← Matrix.mul_assoc,
      (mem_orthogonalGroup_iff _ _).mp (P.blockBreakReflector_mem_orthogonalGroup hsn' σ ε),
      Matrix.one_mul]

@[simp] theorem extendBlockBreak_R₁₁ (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    (P.extendBlockBreak hsn' σ ε hlm).R₁₁ =
      (fromBlocks P.R₁₁ (P.blockBreakTopLead hsn' σ ε) 0
        (P.blockBreakUpperT hsn' σ ε hlm)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rfl

@[simp] theorem extendBlockBreak_R₁₂ (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    (P.extendBlockBreak hsn' σ ε hlm).R₁₂ =
      (fromRows (P.blockBreakTopTrail hsn' σ ε)
        (P.blockBreakUpperTrail hsn' σ ε hlm)).submatrix finSumFinEquiv.symm id := by rfl

@[simp] theorem extendBlockBreak_R₂₂ (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    (P.extendBlockBreak hsn' σ ε hlm).R₂₂ =
      ((P.blockBreakReflector hsn' σ ε)ᵀ * (P.R₂₂ * colPermMatrix σ)).submatrix
        (fun i : Fin (m - (ns + P.blockBreakCount hsn' σ ε)) ↦
          ⟨P.blockBreakCount hsn' σ ε + i, by omega⟩)
        (fun j : Fin (n - (ns + P.blockBreakCount hsn' σ ε)) ↦
          ⟨P.blockBreakCount hsn' σ ε + j,
            by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩) := by rfl

@[simp] theorem extendBlockBreak_R₁₁_castAdd (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m)
    (i j : Fin ns) :
    (P.extendBlockBreak hsn' σ ε hlm).R₁₁ (Fin.castAdd (P.blockBreakCount hsn' σ ε) i)
      (Fin.castAdd (P.blockBreakCount hsn' σ ε) j) = P.R₁₁ i j := by
  rw [extendBlockBreak_R₁₁]; simp

@[simp] theorem extendBlockBreak_R₁₁_natAdd (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m)
    (p q : Fin (P.blockBreakCount hsn' σ ε)) :
    (P.extendBlockBreak hsn' σ ε hlm).R₁₁ (Fin.natAdd ns p) (Fin.natAdd ns q) =
      P.blockBreakUpperT hsn' σ ε hlm p q := by
  rw [extendBlockBreak_R₁₁]; simp

theorem le_abs_extendBlockBreak_R₁₁_diag (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m)
    (p : Fin (P.blockBreakCount hsn' σ ε)) :
    ε ≤ |(P.extendBlockBreak hsn' σ ε hlm).R₁₁ ⟨ns + p, by omega⟩ ⟨ns + p, by omega⟩| := by
  have heq : (⟨ns + p, by omega⟩ : Fin (ns + P.blockBreakCount hsn' σ ε)) = Fin.natAdd ns p := by
    ext; simp
  rw [heq, P.extendBlockBreak_R₁₁_natAdd hsn' σ ε hlm p p]
  exact P.le_abs_blockBreakUpperT_diag hsn' σ ε hlm p

/-- **Early-break partial column norm update**: trailing column norms update by subtracting the
`l` squared entries of `P.blockBreakUpperTrail`. -/
theorem norm_colVec_extendBlockBreak_R₂₂ (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m)
    (j : Fin (n - (ns + P.blockBreakCount hsn' σ ε))) :
    ‖colVec (P.extendBlockBreak hsn' σ ε hlm).R₂₂ j‖ =
      Real.sqrt (‖colVec P.R₂₂ (σ ⟨P.blockBreakCount hsn' σ ε + j,
        by have := P.add_blockBreakCount_le_cols hsn' σ ε; omega⟩)‖ ^ 2 -
        ∑ p : Fin (P.blockBreakCount hsn' σ ε),
          (P.blockBreakUpperTrail hsn' σ ε hlm p j) ^ 2) := by
  have hln := P.add_blockBreakCount_le_cols hsn' σ ε
  let Cbar : Matrix (Fin (m - ns)) (Fin (n - (ns + P.blockBreakCount hsn' σ ε))) ℝ :=
    (P.R₂₂ * colPermMatrix σ).submatrix id fun c ↦ ⟨P.blockBreakCount hsn' σ ε + c, by omega⟩
  let R₂₂_raw : Matrix (Fin ((m - ns) - P.blockBreakCount hsn' σ ε))
      (Fin (n - (ns + P.blockBreakCount hsn' σ ε))) ℝ :=
    ((P.blockBreakReflector hsn' σ ε)ᵀ * Cbar).submatrix
      (fun i ↦ ⟨P.blockBreakCount hsn' σ ε + i, by omega⟩) id
  have hT : P.blockBreakUpperTrail hsn' σ ε hlm =
      ((P.blockBreakReflector hsn' σ ε)ᵀ * Cbar).submatrix
        (Fin.castLE (by omega : P.blockBreakCount hsn' σ ε ≤ m - ns)) id := by
    ext p c
    rw [blockBreakUpperTrail_apply, submatrix_apply, id_eq, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hraw := norm_colVec_of_orthogonal_transpose_mul_split
    (P.blockBreakReflector_mem_orthogonalGroup hsn' σ ε)
    (by omega : P.blockBreakCount hsn' σ ε ≤ m - ns)
    (Tbar := P.blockBreakUpperTrail hsn' σ ε hlm) (R₂₂' := R₂₂_raw) hT rfl j
  have hcol_R : ‖colVec (P.extendBlockBreak hsn' σ ε hlm).R₂₂ j‖ = ‖colVec R₂₂_raw j‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_colVec_sq, norm_colVec_sq, extendBlockBreak_R₂₂]
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ ?_
      simp only [submatrix_apply, id_eq, R₂₂_raw, Cbar, finCongr_apply, Fin.val_cast]; congr 1)
  have hcol_C : ‖colVec Cbar j‖ =
      ‖colVec P.R₂₂ (σ ⟨P.blockBreakCount hsn' σ ε + j, by omega⟩)‖ := by
    congr 1; ext i; simp [Cbar]
  rw [hcol_R, hraw, hcol_C]

theorem maxColNorm_extendBlockBreak_R₂₂_le (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) :
    maxColNorm (P.extendBlockBreak hsn' σ ε hlm).R₂₂ ≤ maxColNorm P.R₂₂ := by
  refine (maxColNorm_le_iff (maxColNorm_nonneg P.R₂₂)).mpr fun j ↦ ?_
  rw [P.norm_colVec_extendBlockBreak_R₂₂ hsn' σ ε hlm j]
  have hsum : 0 ≤ ∑ p : Fin (P.blockBreakCount hsn' σ ε),
      (P.blockBreakUpperTrail hsn' σ ε hlm p j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (Real.sqrt_le_sqrt (by linarith)).trans
    ((Real.sqrt_sq (norm_nonneg _)).trans_le (norm_colVec_le_maxColNorm P.R₂₂ _))

theorem isUnit_extendBlockBreak_R₁₁_of_pos {ε : ℝ} (hε : 0 < ε)
    (hlm : ns + P.blockBreakCount hsn' σ ε ≤ m) (hR₁₁ : IsUnit P.R₁₁) :
    IsUnit (P.extendBlockBreak hsn' σ ε hlm).R₁₁ := by
  rw [extendBlockBreak_R₁₁]
  exact isUnit_submatrix_equiv finSumFinEquiv.symm
    (isUnit_fromBlocks_upper (P.blockBreakTopLead hsn' σ ε) hR₁₁
      (P.isUnit_blockBreakUpperT_of_pos hsn' σ hε hlm))

end PartialPivotedQR
end EarlyBreakExtension

/-! ### 3. Modified QR with Deviation Maximization, Fallback Step, and Multi-Step Driver -/

section ModifiedQRDM

/-- For any `τ δ : ℝ` and `kDM : ℕ`, `dmCountCapped M hn' τ δ kDM` never exceeds `n'`. -/
theorem dmCountCapped_le_cols {m' n' : ℕ} (M : Matrix (Fin m') (Fin n') ℝ) (hn' : 0 < n')
    (τ δ : ℝ) (kDM : ℕ) : dmCountCapped M hn' τ δ kDM ≤ n' := by
  simpa [dmCountCapped_def] using (nodup_dmSelectedListCapped M hn' τ δ kDM).length_le_card

namespace PartialPivotedQR
section SingleStep
variable {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : ns ≤ m} {hsn : ns ≤ n}
  (P : PartialPivotedQR A ns hsm hsn)

/-- Relative column-length check threshold `ε_s = τ * maxColNorm P.R₂₂` for `QRDM2`. -/
noncomputable def qrdm2Threshold (τ : ℝ) : ℝ := τ * maxColNorm P.R₂₂

theorem qrdm2Threshold_def (τ : ℝ) : P.qrdm2Threshold τ = τ * maxColNorm P.R₂₂ := by rfl

theorem qrdm2Threshold_pos (hR₂₂ : P.R₂₂ ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) :
    0 < P.qrdm2Threshold τ := by
  rw [qrdm2Threshold_def]
  exact mul_pos hτ0 (lt_of_le_of_ne (maxColNorm_nonneg P.R₂₂)
    (Ne.symm ((maxColNorm_eq_zero_iff (A := P.R₂₂)).not.mpr hR₂₂)))

theorem add_dmCount_le_cols (hns_lt : ns < n) (τ δ : ℝ) :
    ns + dmCount P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ ≤ n := by
  have := dmCount_le_cols P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ; omega

/-- Trailing column permutation moving the `dmCount` columns selected by `DM` to the front. -/
noncomputable def qrdm2PivotPerm (hns_lt : ns < n) (τ δ : ℝ) : Equiv.Perm (Fin (n - ns)) :=
  swapLeadingPerm (dmCount_le_cols P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ)
    (dmSelectionEmb P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ)

theorem qrdm2PivotPerm_def (hns_lt : ns < n) (τ δ : ℝ) :
    P.qrdm2PivotPerm hns_lt τ δ =
      swapLeadingPerm (dmCount_le_cols P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ)
        (dmSelectionEmb P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ) := by rfl

theorem exists_swap_list_qrdm2PivotPerm (hns_lt : ns < n) (τ δ : ℝ) :
    ∃ L : List (Fin (n - ns) × Fin (n - ns)),
      L.length ≤ dmCount P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ ∧
        P.qrdm2PivotPerm hns_lt τ δ = (L.map fun p ↦ Equiv.swap p.1 p.2).prod :=
  exists_swap_list_swapLeadingPerm _ _

theorem norm_colVec_qrdm2Panel_ge (hns_lt : ns < n) {τ : ℝ} (hτ1 : τ ≤ 1) (δ : ℝ)
    (p : Fin (dmCount P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ)) :
    P.qrdm2Threshold τ ≤
      ‖colVec (P.blockPanel (P.add_dmCount_le_cols hns_lt τ δ)
        (P.qrdm2PivotPerm hns_lt τ δ)) p‖ := by
  have hk_le := dmCount_le_cols P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ
  have hcol : colVec (P.blockPanel (P.add_dmCount_le_cols hns_lt τ δ)
      (P.qrdm2PivotPerm hns_lt τ δ)) p =
      colVec (dmSubmatrix P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ) p := by
    ext i; simp only [colVec_apply, submatrix_apply, id_eq, mul_colPermMatrix_apply,
      qrdm2PivotPerm_def, dmSubmatrix_apply]
    rw [show (Fin.castLE (by omega) p : Fin (n - ns)) = Fin.castLE hk_le p from rfl,
      swapLeadingPerm_castLE]
  rw [qrdm2Threshold_def, hcol]
  exact norm_colVec_dmSubmatrix_ge (Nat.sub_pos_of_lt hns_lt) hτ1 δ p

/-- Number of columns `l` accepted by the early-break check in one step of `QRDM2`. -/
noncomputable abbrev qrdm2AcceptedCount (hns_lt : ns < n) (τ δ : ℝ) : ℕ :=
  P.blockBreakCount (P.add_dmCount_le_cols hns_lt τ δ) (P.qrdm2PivotPerm hns_lt τ δ)
    (P.qrdm2Threshold τ)

theorem qrdm2AcceptedCount_def (hns_lt : ns < n) (τ δ : ℝ) :
    P.qrdm2AcceptedCount hns_lt τ δ =
      P.blockBreakCount (P.add_dmCount_le_cols hns_lt τ δ) (P.qrdm2PivotPerm hns_lt τ δ)
        (P.qrdm2Threshold τ) := by rfl

theorem qrdm2AcceptedCount_le_dmCount (hns_lt : ns < n) (τ δ : ℝ) :
    P.qrdm2AcceptedCount hns_lt τ δ ≤ dmCount P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ :=
  P.blockBreakCount_le_panel _ _ _

theorem add_qrdm2AcceptedCount_le_cols (hns_lt : ns < n) (τ δ : ℝ) :
    ns + P.qrdm2AcceptedCount hns_lt τ δ ≤ n := P.add_blockBreakCount_le_cols _ _ _

theorem add_qrdm2AcceptedCount_le_rows (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0)
    {τ : ℝ} (hτ0 : 0 < τ) (δ : ℝ) : ns + P.qrdm2AcceptedCount hns_lt τ δ ≤ m :=
  P.add_blockBreakCount_le_rows_of_pos _ _ (P.qrdm2Threshold_pos hR₂₂ hτ0)

/-- **Single step of Modified QR with Deviation Maximization (`QRDM2`)**: advances `P` from `ns`
to `ns + P.qrdm2AcceptedCount hns_lt τ δ` for `0 < τ` and arbitrary `δ : ℝ`. -/
noncomputable def qrdm2Step (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (δ : ℝ) :
    PartialPivotedQR A (ns + P.qrdm2AcceptedCount hns_lt τ δ)
      (P.add_qrdm2AcceptedCount_le_rows hns_lt hR₂₂ hτ0 δ)
      (P.add_qrdm2AcceptedCount_le_cols hns_lt τ δ) :=
  P.extendBlockBreak (P.add_dmCount_le_cols hns_lt τ δ) (P.qrdm2PivotPerm hns_lt τ δ)
    (P.qrdm2Threshold τ) (P.add_qrdm2AcceptedCount_le_rows hns_lt hR₂₂ hτ0 δ)

theorem qrdm2Step_def (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (δ : ℝ) :
    P.qrdm2Step hns_lt hR₂₂ hτ0 δ =
      P.extendBlockBreak (P.add_dmCount_le_cols hns_lt τ δ) (P.qrdm2PivotPerm hns_lt τ δ)
        (P.qrdm2Threshold τ) (P.add_qrdm2AcceptedCount_le_rows hns_lt hR₂₂ hτ0 δ) := by rfl

private lemma blockBreakSpec_of_initialPivot {k : ℕ} (hsn' : ns + k ≤ n)
    (sel : Fin k ↪ Fin (n - ns)) (hk : 1 ≤ k)
    (h0 : sel ⟨0, hk⟩ = dmInitialPivot P.R₂₂ (by omega))
    (hR₂₂ : P.R₂₂ ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let σ := swapLeadingPerm (by omega : k ≤ n - ns) sel
    let ε := P.qrdm2Threshold τ; let l := P.blockBreakCount hsn' σ ε
    let hlm := P.add_blockBreakCount_le_rows_of_pos hsn' σ (P.qrdm2Threshold_pos hR₂₂ hτ0)
    let P' := P.extendBlockBreak hsn' σ ε hlm
    (1 ≤ l ∧ l ≤ k ∧ ns + l ≤ min m n) ∧
      (∀ p : Fin l, P.qrdm2Threshold τ ≤ |P'.R₁₁ ⟨ns + p, by omega⟩ ⟨ns + p, by omega⟩|) ∧
      (IsUnit P.R₁₁ → IsUnit P'.R₁₁) ∧
      (l = k ∨ ∃ hl : l < k,
        ‖colVec P'.R₂₂ ⟨0, by omega⟩‖ < P.qrdm2Threshold τ ∧
          ‖colVec P'.R₂₂ ⟨0, by omega⟩‖ =
            ‖WithLp.toLp 2 (fun r : Fin ((m - ns) - l) ↦
              ((compactWYMatrix (panelBreakVecs (P.blockPanel hsn' σ) ε))ᵀ *
                P.blockPanel hsn' σ) ⟨l + r, by omega⟩ ⟨l, hl⟩)‖) := by
  intro σ ε l hlm P'
  have hε_pos : 0 < ε := P.qrdm2Threshold_pos hR₂₂ hτ0
  have hcol0_eq : WithLp.toLp 2 (fun i ↦ P.blockPanel hsn' σ i ⟨0, hk⟩) =
      colVec P.R₂₂ (dmInitialPivot P.R₂₂ (by omega)) := by
    ext i; simp only [submatrix_apply, id_eq, mul_colPermMatrix_apply, colVec_apply]
    rw [show (Fin.castLE (by omega) (⟨0, hk⟩ : Fin k) : Fin (n - ns)) =
      Fin.castLE (by omega : k ≤ n - ns) ⟨0, hk⟩ from rfl,
      swapLeadingPerm_castLE (by omega : k ≤ n - ns) sel ⟨0, hk⟩, h0]
  have hε_le : ε ≤ ‖WithLp.toLp 2 (fun i ↦ P.blockPanel hsn' σ i ⟨0, hk⟩)‖ := by
    dsimp only [ε]; rw [hcol0_eq, norm_colVec_dmInitialPivot, qrdm2Threshold_def]
    exact mul_le_of_le_one_left (maxColNorm_nonneg P.R₂₂) hτ1
  have hl_pos : 1 ≤ l := one_le_panelBreakCount (P.blockPanel hsn' σ) hk hε_le
  have hl_le : l ≤ k := P.blockBreakCount_le_panel hsn' σ ε
  have hln : ns + l ≤ n := P.add_blockBreakCount_le_cols hsn' σ ε
  refine ⟨⟨hl_pos, hl_le, Nat.le_min.mpr ⟨hlm, hln⟩⟩,
    P.le_abs_extendBlockBreak_R₁₁_diag hsn' σ ε hlm,
    P.isUnit_extendBlockBreak_R₁₁_of_pos hsn' σ hε_pos hlm, ?_⟩
  rcases eq_or_lt_of_le hl_le with heq | hlt
  · exact Or.inl heq
  · refine Or.inr ⟨hlt, ?_⟩
    have hnorm_eq : ‖colVec P'.R₂₂ ⟨0, by omega⟩‖ =
        ‖WithLp.toLp 2 (fun r : Fin ((m - ns) - l) ↦
          ((compactWYMatrix (panelBreakVecs (P.blockPanel hsn' σ) ε))ᵀ *
            P.blockPanel hsn' σ) ⟨l + r, by omega⟩ ⟨l, hlt⟩)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_colVec_sq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv (finCongr (by omega : m - (ns + l) = (m - ns) - l)) _ _ fun i ↦ ?_
      dsimp only [P']; rw [extendBlockBreak_R₂₂, submatrix_apply, blockBreakReflector_def]
      simp only [finCongr_apply, Fin.val_cast, Nat.add_zero, Real.norm_eq_abs, sq_abs]; congr 1
    exact ⟨hnorm_eq.trans_lt (subcol_norm_lt_of_panelBreakCount_lt (P.blockPanel hsn' σ) ε hlt),
      hnorm_eq⟩

/-- **Complete robustness theorem of `QRDM2`**: for `0 < τ ≤ 1`, `P.R₂₂ ≠ 0`, and arbitrary
`δ : ℝ`, `qrdm2Step` strictly advances `ns` (`1 ≤ l ≤ dmCount`, `ns + l ≤ min m n`), bounds every
new diagonal entry of `R₁₁` below by `τ * maxColNorm P.R₂₂`, preserves `IsUnit R₁₁`, and satisfies
the exact early-break dichotomy. -/
theorem qrdm2Step_spec (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) :
    let hn' := Nat.sub_pos_of_lt hns_lt; let k_s := dmCount P.R₂₂ hn' τ δ
    let l := P.qrdm2AcceptedCount hns_lt τ δ; let P' := P.qrdm2Step hns_lt hR₂₂ hτ0 δ
    (1 ≤ l ∧ l ≤ k_s ∧ ns + l ≤ min m n) ∧
      (∀ p : Fin l, P.qrdm2Threshold τ ≤ |P'.R₁₁ ⟨ns + p, by omega⟩ ⟨ns + p, by omega⟩|) ∧
      (IsUnit P.R₁₁ → IsUnit P'.R₁₁) ∧
      (l = k_s ∨ ∃ hl : l < k_s,
        ‖colVec P'.R₂₂ ⟨0, by have := P.add_dmCount_le_cols hns_lt τ δ; omega⟩‖ <
          P.qrdm2Threshold τ ∧
          ‖colVec P'.R₂₂ ⟨0, by have := P.add_dmCount_le_cols hns_lt τ δ; omega⟩‖ =
            ‖WithLp.toLp 2 (fun r : Fin ((m - ns) - l) ↦
              ((compactWYMatrix (panelBreakVecs
                (P.blockPanel (P.add_dmCount_le_cols hns_lt τ δ) (P.qrdm2PivotPerm hns_lt τ δ))
                (P.qrdm2Threshold τ)))ᵀ *
                P.blockPanel (P.add_dmCount_le_cols hns_lt τ δ) (P.qrdm2PivotPerm hns_lt τ δ))
                ⟨l + r, by omega⟩ ⟨l, hl⟩)‖) :=
  P.blockBreakSpec_of_initialPivot (P.add_dmCount_le_cols hns_lt τ δ)
    (dmSelectionEmb P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ)
    (dmCount_pos P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ)
    (dmSelectionEmb_zero P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ) hR₂₂ hτ0 hτ1

theorem add_dmCountCapped_le_cols (hns_lt : ns < n) (τ δ : ℝ) (kDM : ℕ) :
    ns + dmCountCapped P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ kDM ≤ n := by
  have := dmCountCapped_le_cols P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ kDM; omega

/-- Trailing swap-chain permutation for `k_DM`-capped `QRDM2`. -/
noncomputable def qrdm2PivotPermCapped (hns_lt : ns < n) (τ δ : ℝ) (kDM : ℕ) :
    Equiv.Perm (Fin (n - ns)) :=
  swapLeadingPerm (dmCountCapped_le_cols P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ kDM)
    (dmSelectionEmbCapped P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ kDM)

/-- Accepted step count for `k_DM`-capped `QRDM2`. -/
noncomputable abbrev qrdm2AcceptedCountCapped (hns_lt : ns < n) (τ δ : ℝ) (kDM : ℕ) : ℕ :=
  P.blockBreakCount (P.add_dmCountCapped_le_cols hns_lt τ δ kDM)
    (P.qrdm2PivotPermCapped hns_lt τ δ kDM) (P.qrdm2Threshold τ)

/-- Single step of `k_DM`-capped `QRDM2` for arbitrary `δ : ℝ` and `kDM : ℕ`. -/
noncomputable def qrdm2StepCapped (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0)
    {τ : ℝ} (hτ0 : 0 < τ) (δ : ℝ) (kDM : ℕ) :
    PartialPivotedQR A (ns + P.qrdm2AcceptedCountCapped hns_lt τ δ kDM)
      (P.add_blockBreakCount_le_rows_of_pos _ _ (P.qrdm2Threshold_pos hR₂₂ hτ0))
      (P.add_blockBreakCount_le_cols _ _ _) :=
  P.extendBlockBreak (P.add_dmCountCapped_le_cols hns_lt τ δ kDM)
    (P.qrdm2PivotPermCapped hns_lt τ δ kDM) (P.qrdm2Threshold τ)
    (P.add_blockBreakCount_le_rows_of_pos _ _ (P.qrdm2Threshold_pos hR₂₂ hτ0))

theorem qrdm2StepCapped_spec (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) (kDM : ℕ) :
    let hn' := Nat.sub_pos_of_lt hns_lt; let k_s := dmCountCapped P.R₂₂ hn' τ δ kDM
    let l := P.qrdm2AcceptedCountCapped hns_lt τ δ kDM
    let P' := P.qrdm2StepCapped hns_lt hR₂₂ hτ0 δ kDM
    (1 ≤ l ∧ l ≤ k_s ∧ ns + l ≤ min m n) ∧
      (∀ p : Fin l, P.qrdm2Threshold τ ≤ |P'.R₁₁ ⟨ns + p, by omega⟩ ⟨ns + p, by omega⟩|) ∧
      (IsUnit P.R₁₁ → IsUnit P'.R₁₁) ∧
      (l = k_s ∨ ∃ hl : l < k_s,
        ‖colVec P'.R₂₂ ⟨0, by have := P.add_dmCountCapped_le_cols hns_lt τ δ kDM; omega⟩‖ <
          P.qrdm2Threshold τ) := by
  obtain ⟨h1, h2, h3, h4⟩ := P.blockBreakSpec_of_initialPivot
    (P.add_dmCountCapped_le_cols hns_lt τ δ kDM)
    (dmSelectionEmbCapped P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ kDM)
    (dmCountCapped_pos P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ kDM)
    (dmSelectionEmbCapped_zero P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ kDM) hR₂₂ hτ0 hτ1
  exact ⟨h1, h2, h3, h4.imp_right fun ⟨hl, hlt, _⟩ ↦ ⟨hl, hlt⟩⟩

end SingleStep

section FallbackAndRank

private def castStep {m n s₁ s₂ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm₁ : s₁ ≤ m} {hsn₁ : s₁ ≤ n} (P : PartialPivotedQR A s₁ hsm₁ hsn₁)
    (hs : s₁ = s₂) (hsm₂ : s₂ ≤ m) (hsn₂ : s₂ ≤ n) : PartialPivotedQR A s₂ hsm₂ hsn₂ := by
  subst hs; exact P

@[simp] private lemma isUnit_castStep_R₁₁ {m n s₁ s₂ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm₁ : s₁ ≤ m} {hsn₁ : s₁ ≤ n} (P : PartialPivotedQR A s₁ hsm₁ hsn₁)
    (hs : s₁ = s₂) (hsm₂ : s₂ ≤ m) (hsn₂ : s₂ ≤ n) :
    IsUnit (P.castStep hs hsm₂ hsn₂).R₁₁ ↔ IsUnit P.R₁₁ := by subst hs; rfl

private lemma range_mul_colPermMatrix_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    LinearMap.range (A * colPermMatrix σ).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; refine ⟨(colPermMatrix σ).toEuclideanLin x, ?_⟩
    apply WithLp.ofLp_injective 2
    change A *ᵥ (colPermMatrix σ *ᵥ x.ofLp) = (A * colPermMatrix σ) *ᵥ x.ofLp; rw [mulVec_mulVec]
  · rintro _ ⟨x, rfl⟩; refine ⟨(colPermMatrix σ⁻¹).toEuclideanLin x, ?_⟩
    apply WithLp.ofLp_injective 2
    change (A * colPermMatrix σ) *ᵥ (colPermMatrix σ⁻¹ *ᵥ x.ofLp) = A *ᵥ x.ofLp
    rw [mulVec_mulVec, Matrix.mul_assoc, ← colPermMatrix_mul, mul_inv_cancel, colPermMatrix_one,
      Matrix.mul_one]

variable {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {hsm : ns ≤ m} {hsn : ns ≤ n}
  (P : PartialPivotedQR A ns hsm hsn)

private lemma add_one_le_rows_of_R₂₂_ne_zero (hR₂₂ : P.R₂₂ ≠ 0) : ns + 1 ≤ m := by
  by_contra hgt; exact hR₂₂ (Matrix.ext fun i _ ↦ Fin.elim0 (Fin.cast (by omega : m - ns = 0) i))

/-- Step increment of `qrdm2StepWithFallback`: `qrdm2AcceptedCount` above `ε_tol`, else `1`. -/
noncomputable abbrev qrdm2FallbackStepCount (hns_lt : ns < n) (τ δ ε_tol : ℝ) : ℕ :=
  if ε_tol < maxColNorm P.R₂₂ then P.qrdm2AcceptedCount hns_lt τ δ else 1

theorem qrdm2FallbackStepCount_def (hns_lt : ns < n) (τ δ ε_tol : ℝ) :
    P.qrdm2FallbackStepCount hns_lt τ δ ε_tol =
      if ε_tol < maxColNorm P.R₂₂ then P.qrdm2AcceptedCount hns_lt τ δ else 1 := by rfl

theorem add_qrdm2FallbackStepCount_le_rows (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0)
    {τ : ℝ} (hτ0 : 0 < τ) (δ ε_tol : ℝ) :
    ns + P.qrdm2FallbackStepCount hns_lt τ δ ε_tol ≤ m := by
  rw [qrdm2FallbackStepCount_def]; split_ifs
  · exact P.add_qrdm2AcceptedCount_le_rows hns_lt hR₂₂ hτ0 δ
  · exact P.add_one_le_rows_of_R₂₂_ne_zero hR₂₂

theorem add_qrdm2FallbackStepCount_le_cols (hns_lt : ns < n) (τ δ ε_tol : ℝ) :
    ns + P.qrdm2FallbackStepCount hns_lt τ δ ε_tol ≤ n := by
  rw [qrdm2FallbackStepCount_def]; split_ifs
  · exact P.add_qrdm2AcceptedCount_le_cols hns_lt τ δ
  · omega

/-- **Fallback-equipped `QRDM2` step**: runs `P.qrdm2Step` when `ε_tol < maxColNorm P.R₂₂` and
falls back to standard column pivoting `P.qrpStep` when `maxColNorm P.R₂₂ ≤ ε_tol`. -/
noncomputable def qrdm2StepWithFallback (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0)
    {τ : ℝ} (hτ0 : 0 < τ) (δ ε_tol : ℝ) :
    PartialPivotedQR A (ns + P.qrdm2FallbackStepCount hns_lt τ δ ε_tol)
      (P.add_qrdm2FallbackStepCount_le_rows hns_lt hR₂₂ hτ0 δ ε_tol)
      (P.add_qrdm2FallbackStepCount_le_cols hns_lt τ δ ε_tol) :=
  if h : ε_tol < maxColNorm P.R₂₂ then
    (P.qrdm2Step hns_lt hR₂₂ hτ0 δ).castStep
      (by rw [qrdm2FallbackStepCount_def, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]) _ _
  else
    (P.qrpStep (P.add_one_le_rows_of_R₂₂_ne_zero hR₂₂) hns_lt).castStep
      (by rw [qrdm2FallbackStepCount_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]) _ _

private lemma isUnit_qrpStep_R₁₁ (hsm' : ns + 1 ≤ m) (hsn' : ns + 1 ≤ n)
    (hR₂₂ : P.R₂₂ ≠ 0) (hR₁₁ : IsUnit P.R₁₁) : IsUnit (P.qrpStep hsm' hsn').R₁₁ := by
  have hmax : 0 < maxColNorm P.R₂₂ := lt_of_le_of_ne (maxColNorm_nonneg P.R₂₂)
    (Ne.symm ((maxColNorm_eq_zero_iff (A := P.R₂₂)).not.mpr hR₂₂))
  have hlast := P.abs_qrpStep_R₁₁_last hsm' hsn'
  rw [qrpStep_def, extendBlock_R₁₁] at hlast ⊢
  have hT0 : P.blockUpperT hsm' hsn' (P.qrpPivotPerm hsn') 0 0 ≠ 0 := by
    have heq : (⟨ns, by omega⟩ : Fin (ns + 1)) = Fin.natAdd ns (0 : Fin 1) := by ext; simp
    rw [heq] at hlast
    simp only [submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂] at hlast
    exact abs_ne_zero.mp (hlast ▸ hmax.ne')
  have hT : IsUnit (P.blockUpperT hsm' hsn' (P.qrpPivotPerm hsn')) := by
    rw [(P.blockUpperT hsm' hsn' (P.qrpPivotPerm hsn')).isUnit_iff_isUnit_det, det_fin_one]
    exact isUnit_iff_ne_zero.mpr hT0
  exact isUnit_submatrix_equiv finSumFinEquiv.symm (isUnit_fromBlocks_upper _ hR₁₁ hT)

/-- **Specification of `qrdm2StepWithFallback`**: advances `ns` by at least `1`, preserves
`IsUnit R₁₁`, guarantees nonsingular `colNormDiag` whenever `DM` runs, and falls back to `QRP`
whenever `maxColNorm P.R₂₂ ≤ ε_tol`. -/
theorem qrdm2StepWithFallback_spec (hns_lt : ns < n) (hR₂₂ : P.R₂₂ ≠ 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) {ε_tol : ℝ} (hε : 0 ≤ ε_tol) :
    1 ≤ P.qrdm2FallbackStepCount hns_lt τ δ ε_tol ∧
      (IsUnit P.R₁₁ → IsUnit (P.qrdm2StepWithFallback hns_lt hR₂₂ hτ0 δ ε_tol).R₁₁) ∧
      (ε_tol < maxColNorm P.R₂₂ →
        IsUnit (colNormDiag (dmSubmatrix P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ))) ∧
      (maxColNorm P.R₂₂ ≤ ε_tol → P.qrdm2FallbackStepCount hns_lt τ δ ε_tol = 1) := by
  obtain ⟨⟨hl1, -⟩, -, hUnit_dm, -⟩ := P.qrdm2Step_spec hns_lt hR₂₂ hτ0 hτ1 δ
  refine ⟨?_, ?_, fun hlt ↦ ?_, fun hle ↦ by
    rw [qrdm2FallbackStepCount_def, ite_eq_right_iff.mpr fun hc ↦ (hle.not_gt hc).elim]⟩
  · rw [qrdm2FallbackStepCount_def]; split_ifs <;> omega
  · intro hR₁₁; dsimp only [qrdm2StepWithFallback]; split_ifs with hlt
    · rw [isUnit_castStep_R₁₁]; exact hUnit_dm hR₁₁
    · rw [isUnit_castStep_R₁₁]; exact P.isUnit_qrpStep_R₁₁ _ hns_lt hR₂₂ hR₁₁
  · have hsel : ∀ p, dmSelectionEmb P.R₂₂ (Nat.sub_pos_of_lt hns_lt) τ δ p ∈
        dmCandidateFinset P.R₂₂ τ := fun p ↦ by
      rw [dmSelectionEmb_apply]
      exact dmSelectedList_subset_dmCandidateFinset _ hτ1 δ (List.getElem_mem _)
    rw [dmSubmatrix_def]; exact (isUnit_colNormDiag_of_mem_dmCandidateFinset hε hlt hτ0 _ hsel).1

private lemma range_Q₁_le_range (hR₁₁ : IsUnit P.R₁₁) :
    LinearMap.range P.Q₁.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin := by
  rw [← range_mul_colPermMatrix_eq A P.perm, P.range_Q₁_eq_range_leadingCols hR₁₁]
  rintro _ ⟨u, rfl⟩
  refine ⟨WithLp.toLp 2 (fun j : Fin n ↦ if hj : (j : ℕ) < ns then u ⟨j, hj⟩ else 0), ?_⟩
  ext i; simp only [toLpLin_apply, mulVec, dotProduct, submatrix_apply, id_eq, WithLp.ofLp_toLp]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hsn)))
    fun j _ hj_mem ↦ ?_).symm.trans ?_
  · have hj_ge : ns ≤ (j : ℕ) := by
      by_contra hlt
      exact hj_mem (Finset.mem_image.mpr ⟨⟨j, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [not_lt.mpr hj_ge]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hsn hab]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [q.isLt]

theorem le_rank_of_isUnit_R₁₁ (hR₁₁ : IsUnit P.R₁₁) : ns ≤ A.rank := by
  have hfin := Submodule.finrank_mono (P.range_Q₁_le_range hR₁₁)
  rwa [← P.Q₁.rank_eq_finrank_range_toEuclideanLin, P.isUnitaryCols_Q₁.rank_eq_card,
    Fintype.card_fin, ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hfin

/-- **Exact rank revelation**: if `IsUnit P.R₁₁` and `P.R₂₂ = 0`, then `A.rank = ns`. -/
theorem rank_eq_of_isUnit_of_R₂₂_eq_zero (hR₁₁ : IsUnit P.R₁₁) (hR₂₂ : P.R₂₂ = 0) :
    A.rank = ns := by
  let AP := A * colPermMatrix P.perm
  have hle : LinearMap.range A.toEuclideanLin ≤ LinearMap.range P.Q₁.toEuclideanLin := by
    rw [← range_mul_colPermMatrix_eq A P.perm]; rintro _ ⟨x, rfl⟩
    have hx_sum : AP.toEuclideanLin x = ∑ j : Fin n, x j • colVec AP j := by
      ext i; simp [toLpLin_apply, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hx_sum]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) < ns
    · have hlead : colVec AP j =
          colVec (AP.submatrix id (Fin.castLE hsn)) ⟨j, hj⟩ := by ext i; simp [colVec_apply]
      rw [hlead, P.submatrix_leadingCols_eq_Q₁_mul_R₁₁]
      refine LinearMap.mem_range.mpr
        ⟨P.R₁₁.toEuclideanLin (colVec (1 : Matrix (Fin ns) (Fin ns) ℝ) ⟨j, hj⟩), ?_⟩
      ext i; simp [toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply]
    · have hj_eq : j = ⟨ns + ((j : ℕ) - ns), by omega⟩ := by ext; simp; omega
      rw [hj_eq, P.colVec_add_eq_Q₁_add_Q₂ ⟨(j : ℕ) - ns, by omega⟩, hR₂₂]
      have hz : colVec (0 : Matrix (Fin (m - ns)) (Fin (n - ns)) ℝ)
          ⟨(j : ℕ) - ns, by omega⟩ = 0 := by ext i; simp
      rw [hz, map_zero, add_zero]; exact LinearMap.mem_range_self _ _
  have hfin := Submodule.finrank_mono hle
  rw [← P.Q₁.rank_eq_finrank_range_toEuclideanLin, P.isUnitaryCols_Q₁.rank_eq_card,
    Fintype.card_fin, ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hfin
  exact le_antisymm hfin (P.le_rank_of_isUnit_R₁₁ hR₁₁)

end FallbackAndRank

/-- Multi-step recursive loop for `QRDM2`, terminating when `ns = n` or `P.R₂₂ = 0`. -/
noncomputable def qrdm2Loop {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) :
    Σ s : Fin (min m n + 1), PartialPivotedQR A s.1
      ((Nat.le_of_lt_succ s.2).trans (Nat.min_le_left m n))
      ((Nat.le_of_lt_succ s.2).trans (Nat.min_le_right m n)) :=
  if hns : ns < n then
    if hR₂₂ : P.R₂₂ = 0 then ⟨⟨ns, Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hsm, hsn⟩)⟩, P⟩
    else
      have _hl : 1 ≤ P.qrdm2AcceptedCount hns τ δ := (P.qrdm2Step_spec hns hR₂₂ hτ0 hτ1 δ).1.1
      (P.qrdm2Step hns hR₂₂ hτ0 δ).qrdm2Loop hτ0 hτ1 δ
  else ⟨⟨ns, Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hsm, hsn⟩)⟩, P⟩
termination_by n - ns
decreasing_by have := P.add_qrdm2AcceptedCount_le_cols hns τ δ; omega

theorem qrdm2Loop_spec {m n ns : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {hsm : ns ≤ m} {hsn : ns ≤ n} (P : PartialPivotedQR A ns hsm hsn)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) (hR₁₁ : IsUnit P.R₁₁) :
    let out := P.qrdm2Loop hτ0 hτ1 δ
    ns ≤ out.1.1 ∧ IsUnit out.2.R₁₁ ∧ (out.1.1 = n ∨ out.2.R₂₂ = 0) ∧
      out.2.R₂₂ = 0 ∧ A.rank = out.1.1 := by
  suffices hrec : ∀ d : ℕ, ∀ {ns' : ℕ} {hsm' : ns' ≤ m} {hsn' : ns' ≤ n}
      (Q : PartialPivotedQR A ns' hsm' hsn'), n - ns' = d → IsUnit Q.R₁₁ →
      let out := Q.qrdm2Loop hτ0 hτ1 δ
      ns' ≤ out.1.1 ∧ IsUnit out.2.R₁₁ ∧ (out.1.1 = n ∨ out.2.R₂₂ = 0) ∧
        out.2.R₂₂ = 0 ∧ A.rank = out.1.1 from hrec (n - ns) P rfl hR₁₁
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ns' hsm' hsn' Q hd hQ_unit
    by_cases hns : ns' < n
    · by_cases hR₂₂ : Q.R₂₂ = 0
      · have hout : Q.qrdm2Loop hτ0 hτ1 δ =
            ⟨⟨ns', Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hsm', hsn'⟩)⟩, Q⟩ := by
          rw [qrdm2Loop]; simp [hns, hR₂₂]
        rw [hout]; exact ⟨le_rfl, hQ_unit, Or.inr hR₂₂, hR₂₂,
          Q.rank_eq_of_isUnit_of_R₂₂_eq_zero hQ_unit hR₂₂⟩
      · obtain ⟨⟨hl1, -⟩, -, hUnit', -⟩ := Q.qrdm2Step_spec hns hR₂₂ hτ0 hτ1 δ
        have hln := Q.add_qrdm2AcceptedCount_le_cols hns τ δ
        have hout : Q.qrdm2Loop hτ0 hτ1 δ =
            (Q.qrdm2Step hns hR₂₂ hτ0 δ).qrdm2Loop hτ0 hτ1 δ := by
          rw [qrdm2Loop]; simp [hns, hR₂₂]
        rw [hout]
        obtain ⟨hle, h1, h2, h3, h4⟩ := ih (n - (ns' + Q.qrdm2AcceptedCount hns τ δ)) (by omega)
          (Q.qrdm2Step hns hR₂₂ hτ0 δ) rfl (hUnit' hQ_unit)
        exact ⟨by omega, h1, h2, h3, h4⟩
    · have hns_eq : ns' = n := by omega
      have hout : Q.qrdm2Loop hτ0 hτ1 δ =
          ⟨⟨ns', Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hsm', hsn'⟩)⟩, Q⟩ := by
        rw [qrdm2Loop]; simp [hns]
      have hR₂₂_zero : Q.R₂₂ = 0 :=
        Matrix.ext fun _ j ↦ Fin.elim0 (Fin.cast (by omega : n - ns' = 0) j)
      rw [hout]; exact ⟨le_rfl, hQ_unit, Or.inl hns_eq, hR₂₂_zero,
        Q.rank_eq_of_isUnit_of_R₂₂_eq_zero hQ_unit hR₂₂_zero⟩

end PartialPivotedQR

/-- **Complete multi-step `QRDM2` driver**: runs `qrdm2Loop` from `PartialPivotedQR.init A`. -/
noncomputable def qrdm2Run {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) :
    Σ s : Fin (min m n + 1), PartialPivotedQR A s.1
      ((Nat.le_of_lt_succ s.2).trans (Nat.min_le_left m n))
      ((Nat.le_of_lt_succ s.2).trans (Nat.min_le_right m n)) :=
  (PartialPivotedQR.init A).qrdm2Loop hτ0 hτ1 δ

theorem qrdm2Run_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) :
    qrdm2Run A hτ0 hτ1 δ = (PartialPivotedQR.init A).qrdm2Loop hτ0 hτ1 δ := by rfl

/-- **Global termination and rank-revelation theorem of `QRDM2`**: for any real `A`, any
`0 < τ ≤ 1`, and **arbitrary** `δ : ℝ`, `qrdm2Run` terminates with nonsingular `R₁₁`,
`(s = n ∨ R₂₂ = 0)`, `R₂₂ = 0`, and exact rank `A.rank = s`. -/
theorem qrdm2Run_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (δ : ℝ) :
    let out := qrdm2Run A hτ0 hτ1 δ
    IsUnit out.2.R₁₁ ∧ (out.1.1 = n ∨ out.2.R₂₂ = 0) ∧ out.2.R₂₂ = 0 ∧ A.rank = out.1.1 := by
  have hinit : IsUnit (PartialPivotedQR.init A).R₁₁ := by
    have : IsEmpty (Fin 0) := Fin.isEmpty
    exact (PartialPivotedQR.init A).R₁₁.isUnit_iff_isUnit_det.mpr (by simp)
  obtain ⟨-, h1, h2, h3, h4⟩ := (PartialPivotedQR.init A).qrdm2Loop_spec hτ0 hτ1 δ hinit
  exact ⟨h1, h2, h3, h4⟩

end ModifiedQRDM

/-! ### 4. Rank-Deficient Early-Break Witness and Loop-Guard Boundary Witness -/

section Witnesses

/-- Concrete `3 × 3` rank-`2` matrix with three coplanar unit-norm columns in the plane. -/
noncomputable def qrdm2CoplanarWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 3 / 5], ![0, 1, 4 / 5], ![0, 0, 0]]

theorem qrdm2CoplanarWitness_def :
    qrdm2CoplanarWitness = Matrix.of ![![(1 : ℝ), 0, 3 / 5], ![0, 1, 4 / 5], ![0, 0, 0]] := by rfl

@[simp, grind =] theorem qrdm2CoplanarWitness_apply (i j : Fin 3) :
    qrdm2CoplanarWitness i j = ![![(1 : ℝ), 0, 3 / 5], ![0, 1, 4 / 5], ![0, 0, 0]] i j := by rfl

private lemma norm_colVec_qrdm2CoplanarWitness :
    ‖colVec qrdm2CoplanarWitness 0‖ = 1 ∧ ‖colVec qrdm2CoplanarWitness 1‖ = 1 ∧
      ‖colVec qrdm2CoplanarWitness 2‖ = 1 := by
  have hsq (j : Fin 3) (h : ∑ i : Fin 3, (qrdm2CoplanarWitness i j) ^ 2 = 1 ^ 2) :
      ‖colVec qrdm2CoplanarWitness j‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ((norm_colVec_sq qrdm2CoplanarWitness j).trans h)
  refine ⟨hsq 0 ?_, hsq 1 ?_, hsq 2 ?_⟩ <;> (rw [Fin.sum_univ_three]; norm_num)

private lemma rank_qrdm2CoplanarWitness_le_two : qrdm2CoplanarWitness.rank ≤ 2 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin qrdm2CoplanarWitness]
  let proj2 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i ↦ v (Fin.castLE (by decide) i), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective
      (proj2.comp (LinearMap.range qrdm2CoplanarWitness.toEuclideanLin).subtype) := by
    rintro ⟨u, x, rfl⟩ ⟨v, y, rfl⟩ huv; apply Subtype.ext; ext i
    have h01 (q : Fin 2) := congrFun huv q
    fin_cases i
    · exact h01 0
    · exact h01 1
    · simp [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_three]
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_fin_fun ℝ)

/-- **Intended-domain early-break robustness witness**: on `qrdm2CoplanarWitness` with
`τ = 9 / 10` and `δ = 9 / 10`, `DM` selects all `dmCount = 3` linearly dependent columns so
`blockUpperT` is singular (`¬ IsUnit`), whereas `qrdm2Step` breaks early (`1 ≤ l < 3`) and
preserves `IsUnit R₁₁`. -/
theorem exists_qrdm2Step_early_break_isUnit :
    let P₀ := PartialPivotedQR.init qrdm2CoplanarWitness; let τ : ℝ := 9 / 10; let δ : ℝ := 9 / 10
    have hR₂₂ : P₀.R₂₂ ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [P₀] at h00
    let k_s := dmCount P₀.R₂₂ (by decide) τ δ; let l := P₀.qrdm2AcceptedCount (by decide) τ δ
    let P₁ := P₀.qrdm2Step (by decide) hR₂₂ (by norm_num : (0 : ℝ) < τ) δ
    (0 < τ ∧ τ ≤ 1 ∧ 0 ≤ δ ∧ δ ≤ 1) ∧ k_s = 3 ∧
      (∀ hsm' : 0 + k_s ≤ 3,
        ¬ IsUnit (P₀.blockUpperT hsm' (P₀.add_dmCount_le_cols (by decide) τ δ)
          (P₀.qrdm2PivotPerm (by decide) τ δ))) ∧
      (1 ≤ l ∧ l < k_s) ∧ IsUnit P₁.R₁₁ ∧
      (∀ p : Fin l, (9 / 10 : ℝ) ≤ |P₁.R₁₁ ⟨0 + p, by omega⟩ ⟨0 + p, by omega⟩|) ∧
      ∃ hl : l < k_s,
        ‖colVec P₁.R₂₂ ⟨0, by have := P₀.add_dmCount_le_cols (by decide) τ δ; omega⟩‖ <
          9 / 10 := by
  intro P₀ τ δ hR₂₂ k_s l P₁
  have hR₂₂_eq : P₀.R₂₂ = qrdm2CoplanarWitness := by ext i j; simp [P₀]
  obtain ⟨h0, h1, h2⟩ := norm_colVec_qrdm2CoplanarWitness
  have hmax : maxColNorm qrdm2CoplanarWitness = 1 := le_antisymm
    ((maxColNorm_le_iff zero_le_one).mpr fun j ↦ by
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2] <;>
        norm_num)
    (h0 ▸ norm_colVec_le_maxColNorm qrdm2CoplanarWitness 0)
  have hpivot : dmInitialPivot qrdm2CoplanarWitness (by decide) = 0 :=
    le_antisymm (dmInitialPivot_le (h0.trans hmax.symm)) (Fin.zero_le _)
  have hpunct : dmPuncturedCandidateFinset qrdm2CoplanarWitness (by decide) τ = {1, 2} := by
    ext j; rw [mem_dmPuncturedCandidateFinset, hpivot, hmax]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, τ] <;>
      norm_num
  have hsort : (({1, 2} : Finset (Fin 3)).sort (· ≤ ·)) = [1, 2] := by
    rw [Finset.sort_insert (· ≤ ·) (by simp) (by decide), Finset.sort_singleton]
  have hc10 : cosineMatrix qrdm2CoplanarWitness 1 0 = 0 := by
    rw [cosineMatrix_apply, h1, h0, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hc20 : cosineMatrix qrdm2CoplanarWitness 2 0 = 3 / 5 := by
    rw [cosineMatrix_apply, h2, h0, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hc21 : cosineMatrix qrdm2CoplanarWitness 2 1 = 4 / 5 := by
    rw [cosineMatrix_apply, h2, h1, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hlist : dmSelectedList qrdm2CoplanarWitness (by decide) τ δ = [0, 1, 2] := by
    rw [dmSelectedList_def, hpunct, hsort, hpivot]
    have hs1 : ∀ j ∈ ([0] : List (Fin 3)), |cosineMatrix qrdm2CoplanarWitness 1 j| < δ :=
      fun j hj ↦ by rw [List.mem_singleton.mp hj, hc10]; norm_num [δ]
    have hs2 : ∀ j ∈ ([0, 1] : List (Fin 3)), |cosineMatrix qrdm2CoplanarWitness 2 j| < δ :=
      fun j hj ↦ (List.mem_cons.mp hj).elim (fun h ↦ by rw [h, hc20]; norm_num [δ])
        fun hj1 ↦ by rw [List.mem_singleton.mp hj1, hc21]; norm_num [δ]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hs1).elim]; simp only [List.cons_append, List.nil_append]
    exact ite_eq_left_iff.mpr fun h ↦ (h hs2).elim
  have hk_s : k_s = 3 := by change dmCount P₀.R₂₂ _ τ δ = 3; rw [hR₂₂_eq, dmCount_def, hlist]; rfl
  have hthresh : P₀.qrdm2Threshold τ = 9 / 10 := by
    rw [PartialPivotedQR.qrdm2Threshold_def, hR₂₂_eq, hmax]; norm_num [τ]
  have hinit_unit : IsUnit P₀.R₁₁ := by
    have : IsEmpty (Fin 0) := Fin.isEmpty
    exact P₀.R₁₁.isUnit_iff_isUnit_det.mpr (by simp [P₀])
  obtain ⟨⟨hl1, hl_le, -⟩, hdiag, hUnit_imp, hdich⟩ :=
    P₀.qrdm2Step_spec (by decide) hR₂₂ (by norm_num : (0 : ℝ) < τ) (by norm_num : τ ≤ 1) δ
  have hP₁_unit : IsUnit P₁.R₁₁ := hUnit_imp hinit_unit
  have hl_le_two : l ≤ 2 :=
    (Nat.zero_add l ▸ P₁.le_rank_of_isUnit_R₁₁ hP₁_unit).trans rank_qrdm2CoplanarWitness_le_two
  have hl_lt : l < k_s := by omega
  have hnot_unit : ∀ hsm' : 0 + k_s ≤ 3,
      ¬ IsUnit (P₀.blockUpperT hsm' (P₀.add_dmCount_le_cols (by decide) τ δ)
        (P₀.qrdm2PivotPerm (by decide) τ δ)) := fun hsm' hT_unit ↦ by
    let P_bad := P₀.extendBlock hsm' (P₀.add_dmCount_le_cols (by decide) τ δ)
      (P₀.qrdm2PivotPerm (by decide) τ δ)
    have hR₁₁_bad : IsUnit P_bad.R₁₁ := by
      rw [PartialPivotedQR.extendBlock_R₁₁]
      exact isUnit_submatrix_equiv finSumFinEquiv.symm
        (isUnit_fromBlocks_upper _ hinit_unit hT_unit)
    have hr := (Nat.zero_add k_s ▸ P_bad.le_rank_of_isUnit_R₁₁ hR₁₁_bad).trans
      rank_qrdm2CoplanarWitness_le_two
    omega
  obtain ⟨hl', hrej, -⟩ := hdich.resolve_left hl_lt.ne
  rw [hthresh] at hdiag hrej
  exact ⟨⟨by norm_num [τ], by norm_num [τ], by norm_num [δ], by norm_num [δ]⟩,
    hk_s, hnot_unit, ⟨hl1, hl_lt⟩, hP₁_unit, hdiag, ⟨hl', hrej⟩⟩

/-- **Boundary witness for the strict `l + 1 < k_s` pseudocode guard**: on `[[1, 1], [0, 0]]` with
`k_s = 2` and `ε = 1 / 2`, at 1-based `l = 1` the guard `1 + 1 < 2` is false, while `panelUpperT`
is singular (`¬ IsUnit`) and `panelBreakCount` breaks at `1 < 2` with trailing norm `< 1 / 2`. -/
theorem counterexample_alg4_strict_succ_guard :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    ¬ (1 + 1 < 2) ∧ ¬ IsUnit (panelUpperT C le_rfl) ∧ panelBreakCount C (1 / 2) = 1 ∧
      ∃ hl : panelBreakCount C (1 / 2) < 2,
        ‖WithLp.toLp 2 (fun r : Fin (2 - panelBreakCount C (1 / 2)) ↦
          ((compactWYMatrix (panelBreakVecs C (1 / 2)))ᵀ * C)
            ⟨panelBreakCount C (1 / 2) + r, by omega⟩ ⟨panelBreakCount C (1 / 2), hl⟩)‖ <
          1 / 2 := by
  intro C
  have hC_det : C.det = 0 := det_eq_zero_of_row_eq_zero 1 fun j ↦ by fin_cases j <;> rfl
  have hC_eq : C = compactWYMatrix (panelHouseholderVecs C) * panelUpperT C le_rfl := by
    simpa using eq_submatrix_compactWYMatrix_mul_panelUpperT C le_rfl
  have hQ_unit : IsUnit (compactWYMatrix (panelHouseholderVecs C)).det :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ zero_ne_one <| by
      have h1 : ((compactWYMatrix (panelHouseholderVecs C))ᵀ *
          compactWYMatrix (panelHouseholderVecs C)).det = 1 := by
        rw [(mem_orthogonalGroup_iff' _ _).mp (compactWYMatrix_mem_orthogonalGroup _), det_one]
      rwa [det_mul, h0, mul_zero] at h1
  have hT_not_unit : ¬ IsUnit (panelUpperT C le_rfl) := fun hTu ↦ by
    have hdet_mul := congrArg Matrix.det hC_eq; rw [hC_det, det_mul] at hdet_mul
    exact (hQ_unit.mul
      ((panelUpperT C le_rfl).isUnit_iff_isUnit_det.mp hTu)).ne_zero hdet_mul.symm
  have hcol0 : (1 / 2 : ℝ) ≤ ‖WithLp.toLp 2 (fun i : Fin 2 ↦ C i 0)‖ := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ C i 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [C]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ C i 0))]
  have hge1 : 1 ≤ panelBreakCount C (1 / 2) := one_le_panelBreakCount C (by decide) hcol0
  have hle2 : panelBreakCount C (1 / 2) ≤ 2 := panelBreakCount_le C (1 / 2)
  have hne2 : panelBreakCount C (1 / 2) ≠ 2 := fun h2 ↦ hT_not_unit <| by
    have hWY_eq : compactWYMatrix (panelBreakVecs C (1 / 2)) =
        compactWYMatrix (panelHouseholderVecs C) := by
      rw [compactWYMatrix_eq_householderListProd, compactWYMatrix_eq_householderListProd]
      refine congrArg List.prod (List.ext_getElem
        (by rw [List.length_ofFn, List.length_ofFn, h2]) fun r hr1 hr2 ↦ ?_)
      rw [List.getElem_ofFn, List.getElem_ofFn, panelBreakVecs_apply]; rfl
    rw [(panelUpperT C le_rfl).isUnit_iff_isUnit_det,
      det_of_isUpperTriangular (isUpperTriangular_panelUpperT C le_rfl), isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_
    let p' : Fin (panelBreakCount C (1 / 2)) := ⟨p, by omega⟩
    have hdiag := le_abs_compactWYMatrix_panelBreakVecs_diag C le_rfl (1 / 2) p'
    rw [hWY_eq] at hdiag
    have hp_eq : panelUpperT C le_rfl p p =
        ((compactWYMatrix (panelHouseholderVecs C))ᵀ * C)
          (Fin.castLE ((panelBreakCount_le C (1 / 2)).trans le_rfl) p')
          (Fin.castLE (panelBreakCount_le C (1 / 2)) p') := by rw [panelUpperT_apply]; rfl
    rw [hp_eq]; exact abs_ne_zero.mp (lt_of_lt_of_le (by norm_num) hdiag).ne'
  have hlt2 : panelBreakCount C (1 / 2) < 2 := by omega
  exact ⟨by omega, hT_not_unit, by omega,
    ⟨hlt2, subcol_norm_lt_of_panelBreakCount_lt C (1 / 2) hlt2⟩⟩

end Witnesses

end Papers.arxiv_2106_03138
