module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03338.MPCFormulation
public import Papers.arxiv_2109_03338.NullSpaceIPM
public import Papers.arxiv_2109_03338.SparseBasisAndCholesky
public import Papers.arxiv_2109_03338.SparseQR

/-!
# Sparse QR Feasibility Solve, Dual Reuse, and Case 1–2 Witnesses

Formalizes the downstream sparse QR algorithms and errata witnesses from Section 6
(``, lines 567–571) and `` (lines 342–346) of Kai Pfeiffer
and Ludovic Righetti (`arXiv:2109.03338`):

1. **Feasibility solve & dual-step reuse independent of $V = Q^\top D$**: `sparseQRFeasPoint`
   solving `mpcEqMat P *ᵥ x = bE` and `sparseQRDualStep` solving `IsDualRecoveryStep` using the
   projected normal step and `sparseNullBasis`.
2. **Case 1–2 mismatch counterexamples & repaired Case 1–3 positive witnesses**: concrete
   `MPCProblem 2 2 2 2` witnesses for printed Case 1 and Case 2 mismatches and repaired Cases 1–3
   using `sparseNullBasis` and `nullSpaceCoupling`.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- Feasibility & dual reuse: `sparseQRFeasPoint`, `sparseQRFeasPoint_apply_inl`,
  `sparseQRFeasPoint_apply_inr`, `mpcEqMat_mulVec_sparseQRFeasPoint`,
  `mpcEqMat_mulVec_sparseQRFeasPoint_eqVec`, `sparseQRDualStep`,
  `isDualRecoveryStep_sparseQRDualStep`,
  `isDualRecoveryStep_sparseQRDualStep_of_isProjectedNormalStep`.
- Witnesses & counterexamples: `witnessCase1Prob`, `witnessCase2Prob`, `witnessCase3Prob`,
  `posDef_witnessCase1StageWeightBlock`, `posDef_witnessCase2StageWeightBlock`,
  `posDef_witnessCase3StageWeightBlock`, `posDef_witnessCase1QTerm`, `posDef_witnessCase2QTerm`,
  `posDef_witnessCase3QTerm`, `isUnit_witnessCase1AXe`, `isUnit_witnessCase1BUe`,
  `isUnit_witnessCase2AXe`, `isUnit_witnessCase2BUe`, `isUnit_witnessCase3AXe`,
  `isUnit_witnessCase3BUe`, `erratum_case1_printed_qr_mismatch`,
  `erratum_case2_printed_qr_mismatch`, `witnessCase1_repaired_solves_eq_and_dual`,
  `witnessCase2_repaired_solves_eq_and_dual`, `witnessCase3_solves_eq_and_dual`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`), Section 6
(``, lines 567–571) and `` (lines 342–346):
- Lines 567–568 ($V = Q^\top D$ independence): `sparseQRFeasPoint`,
  `mpcEqMat_mulVec_sparseQRFeasPoint`, `mpcEqMat_mulVec_sparseQRFeasPoint_eqVec`.
- Lines 342–346, 570 (dual reuse): `sparseQRDualStep`, `isDualRecoveryStep_sparseQRDualStep`,
  `isDualRecoveryStep_sparseQRDualStep_of_isProjectedNormalStep`.
- Lines 513–551 (Case 1–2 sign and subscript counterexamples & repairs):
  `erratum_case1_printed_qr_mismatch`, `erratum_case2_printed_qr_mismatch`,
  `witnessCase1_repaired_solves_eq_and_dual`, `witnessCase2_repaired_solves_eq_and_dual`,
  `witnessCase3_solves_eq_and_dual`.

## Formalization Notes

In `mpcIntPt.tex` (`arXiv:2109.03338`), Section 6:
1. **Case 1 sign mismatch (lines 513–520)**: Printed $Q = \mathrm{diag}(Q_{\hat{u},e})$ and
   $R = \mathrm{diag}(R_{\hat{u},e})$ multiply to $\mathrm{diag}(+B_{\hat{u},e})$ rather than
   $\mathrm{diag}(-B_{\hat{u},e})$, solving $A_e x = -b_e \ne b_e$
   (`erratum_case1_printed_qr_mismatch`); repaired by `sparseQRCase1Q` (`-Q_{\hat{u},e}`).
2. **Case 2 sign and subscript mismatch (lines 524–551)**: Printed
   $Q = \mathrm{diag}(Q_{\hat{u},e}, Q_{x,e}, \dots)$ and $R$ with positive superdiagonal
   $(Q_{u,e}^\top, Q_{x,e}^\top, \dots)$ (also printing $Q_{u,e}^\top$ instead of
   $Q_{\hat{u},e}^\top$ at line 545) multiply to $+B_{\hat{u},e}$ and $+A_{x,e}$ on the diagonal
   and fail $A_e x = b_e$ (`erratum_case2_printed_qr_mismatch`); repaired by `sparseQRCase2Q` and
   `sparseQRCase2R`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_03338

/-! ### 1. Feasibility Solve and Dual Step Reuse Independent of `V = Qᵀ D` -/

section FeasibilityAndDualStep

private lemma unitaryGroup_mul_transpose_self {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.unitaryGroup α ℝ) : Q * Qᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hQ

private lemma unitaryGroup_transpose_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.unitaryGroup α ℝ) : Qᵀ * Q = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp hQ

private lemma neg_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.unitaryGroup α ℝ) : (-Q) ∈ Matrix.unitaryGroup α ℝ := by
  rw [Matrix.mem_unitaryGroup_iff] at hQ ⊢
  simpa [star_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hQ

private lemma isUnit_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.unitaryGroup α ℝ) : IsUnit Q :=
  ⟨⟨Q, star Q, Matrix.mem_unitaryGroup_iff.mp hQ, Matrix.mem_unitaryGroup_iff'.mp hQ⟩, rfl⟩

private lemma mpcEqMat_mulVec_comp_symm {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (z : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) → ℝ) :
    mpcEqMat P *ᵥ (z ∘ e.symm) = ((mpcEqMat P).submatrix id e) *ᵥ z := by
  ext r; rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine (Equiv.sum_comp e fun y ↦ mpcEqMat P r y * z (e.symm y)).symm.trans ?_; simp

/-- Initial equality-feasible primal point `x = (Sum.elim (R⁻¹ *ᵥ (Qᵀ *ᵥ bE)) 0) ∘ e.symm`,
computed solely from `(e, Q, R)` without forming `V = Qᵀ D`. -/
noncomputable def sparseQRFeasPoint {T nx nu : ℕ}
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ)
    (bE : Fin T × Fin nx → ℝ) : MPCVarIdx T nu nx → ℝ :=
  (Sum.elim (R⁻¹ *ᵥ (Qᵀ *ᵥ bE)) 0) ∘ e.symm

/-- Definitional unfolding of `sparseQRFeasPoint`. -/
theorem sparseQRFeasPoint_def {T nx nu : ℕ}
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ) (bE : Fin T × Fin nx → ℝ) :
    sparseQRFeasPoint e Q R bE = (Sum.elim (R⁻¹ *ᵥ (Qᵀ *ᵥ bE)) 0) ∘ e.symm := by rfl

@[simp, grind =] theorem sparseQRFeasPoint_apply_inl {T nx nu : ℕ}
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ) (bE : Fin T × Fin nx → ℝ)
    (idx : Fin T × Fin nx) :
    sparseQRFeasPoint e Q R bE (e (Sum.inl idx)) = (R⁻¹ *ᵥ (Qᵀ *ᵥ bE)) idx := by
  simp [sparseQRFeasPoint_def]

@[simp, grind =] theorem sparseQRFeasPoint_apply_inr {T nx nu : ℕ}
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ) (bE : Fin T × Fin nx → ℝ)
    (idx : Fin T × Fin nx) : sparseQRFeasPoint e Q R bE (e (Sum.inr idx)) = 0 := by
  simp [sparseQRFeasPoint_def]

/-- Whenever `eqMatLeftBlock P e = Q * R` with `Q` orthogonal and `R` invertible,
`sparseQRFeasPoint e Q R bE` satisfies `mpcEqMat P *ᵥ x = bE`, completely independent of
`eqMatRightBlock P e` and `V = Qᵀ D`. -/
theorem mpcEqMat_mulVec_sparseQRFeasPoint {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    {e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx}
    {Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ}
    (hLeft : eqMatLeftBlock P e = Q * R) (hQ : Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ)
    (hR : IsUnit R) (bE : Fin T × Fin nx → ℝ) :
    mpcEqMat P *ᵥ sparseQRFeasPoint e Q R bE = bE := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  rw [sparseQRFeasPoint_def, mpcEqMat_mulVec_comp_symm,
    ← fromCols_eqMatLeftBlock_eqMatRightBlock P e, Matrix.fromCols_mulVec_sumElim,
    Matrix.mulVec_zero, add_zero, hLeft, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one, Matrix.mulVec_mulVec,
    unitaryGroup_mul_transpose_self hQ, Matrix.one_mulVec]

/-- Specialization of `mpcEqMat_mulVec_sparseQRFeasPoint` to `mpcEqVec P x0`. -/
theorem mpcEqMat_mulVec_sparseQRFeasPoint_eqVec {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    {e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx}
    {Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ}
    (hLeft : eqMatLeftBlock P e = Q * R) (hQ : Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ)
    (hR : IsUnit R) (x0 : Fin nx → ℝ) :
    mpcEqMat P *ᵥ sparseQRFeasPoint e Q R (mpcEqVec P x0) = mpcEqVec P x0 :=
  mpcEqMat_mulVec_sparseQRFeasPoint P hLeft hQ hR (mpcEqVec P x0)

/-- Dual-multiplier recovery vector `dLamE = Q *ᵥ ((R⁻¹)ᵀ *ᵥ (fun idx ↦ rhs (e (Sum.inl idx))))`,
reusing the sparse QR factorization `(e, Q, R)` of `A_e` without forming `V = Qᵀ D`. -/
noncomputable def sparseQRDualStep {T nx nu : ℕ}
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ)
    (rhs : MPCVarIdx T nu nx → ℝ) : Fin T × Fin nx → ℝ :=
  Q *ᵥ ((R⁻¹)ᵀ *ᵥ fun idx ↦ rhs (e (Sum.inl idx)))

/-- Definitional unfolding of `sparseQRDualStep`. -/
theorem sparseQRDualStep_def {T nx nu : ℕ}
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ) (rhs : MPCVarIdx T nu nx → ℝ) :
    sparseQRDualStep e Q R rhs = Q *ᵥ ((R⁻¹)ᵀ *ᵥ fun idx ↦ rhs (e (Sum.inl idx))) := by rfl

private lemma eqMatLeftBlock_transpose_mulVec {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx)
    (v : Fin T × Fin nx → ℝ) (idx : Fin T × Fin nx) :
    ((eqMatLeftBlock P e)ᵀ *ᵥ v) idx = ((mpcEqMat P)ᵀ *ᵥ v) (e (Sum.inl idx)) := by
  simp [Matrix.mulVec, dotProduct, eqMatLeftBlock_apply]

/-- Whenever `eqMatLeftBlock P e = Q * R` with `Q` orthogonal and `R` invertible, and
`Φ *ᵥ dX - r1 ∈ LinearMap.range (mpcEqMat P)ᵀ.mulVecLin`, `sparseQRDualStep` solves
`IsDualRecoveryStep Φ (mpcEqMat P) r1 dX dLamE`, independent of `V = Qᵀ D`. -/
theorem isDualRecoveryStep_sparseQRDualStep {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    {e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx}
    {Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ}
    (hLeft : eqMatLeftBlock P e = Q * R) (hQ : Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ)
    (hR : IsUnit R)
    {Φ : Matrix (MPCVarIdx T nu nx) (MPCVarIdx T nu nx) ℝ}
    {r1 dX : MPCVarIdx T nu nx → ℝ}
    (hrhs : Φ *ᵥ dX - r1 ∈ LinearMap.range (mpcEqMat P)ᵀ.mulVecLin) :
    IsDualRecoveryStep Φ (mpcEqMat P) r1 dX (sparseQRDualStep e Q R (Φ *ᵥ dX - r1)) := by
  rw [isDualRecoveryStep_iff]
  obtain ⟨lamStar, hlamStar⟩ := hrhs
  change (mpcEqMat P)ᵀ *ᵥ lamStar = Φ *ᵥ dX - r1 at hlamStar
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hprod : Rᵀ * Qᵀ * Q * (R⁻¹)ᵀ = 1 := by
    rw [Matrix.mul_assoc Rᵀ Qᵀ Q, unitaryGroup_transpose_mul_self hQ, Matrix.mul_one,
      ← Matrix.transpose_mul, Matrix.nonsing_inv_mul R hRdet, Matrix.transpose_one]
  have hL_dLam : (eqMatLeftBlock P e)ᵀ *ᵥ sparseQRDualStep e Q R (Φ *ᵥ dX - r1) =
      fun idx ↦ (Φ *ᵥ dX - r1) (e (Sum.inl idx)) := by
    rw [sparseQRDualStep_def, hLeft, Matrix.transpose_mul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]
  have hL_star : (eqMatLeftBlock P e)ᵀ *ᵥ lamStar =
      fun idx ↦ (Φ *ᵥ dX - r1) (e (Sum.inl idx)) := by
    ext idx; rw [eqMatLeftBlock_transpose_mulVec, hlamStar]
  have hLT_det : IsUnit ((eqMatLeftBlock P e)ᵀ).det := by
    rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det, hLeft]
    exact (isUnit_of_mem_unitaryGroup hQ).mul hR
  have heq_lam : sparseQRDualStep e Q R (Φ *ᵥ dX - r1) = lamStar := by
    rw [← Matrix.one_mulVec (sparseQRDualStep e Q R (Φ *ᵥ dX - r1)),
      ← Matrix.nonsing_inv_mul _ hLT_det, ← Matrix.mulVec_mulVec, hL_dLam, ← hL_star,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLT_det, Matrix.one_mulVec]
  rw [heq_lam, hlamStar]

/-- Dual recovery via `sparseQRDualStep` from any solution `dZ` of `IsProjectedNormalStep Φ N r1 dZ`
with `LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat P).mulVecLin`. -/
theorem isDualRecoveryStep_sparseQRDualStep_of_isProjectedNormalStep {T nx nu mi : ℕ}
    {nz : Type*} [Fintype nz] (P : MPCProblem T nx nu mi)
    {e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx}
    {Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ}
    (hLeft : eqMatLeftBlock P e = Q * R) (hQ : Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ)
    (hR : IsUnit R)
    {Φ : Matrix (MPCVarIdx T nu nx) (MPCVarIdx T nu nx) ℝ}
    {N : Matrix (MPCVarIdx T nu nx) nz ℝ}
    (hRange : LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat P).mulVecLin)
    {r1 : MPCVarIdx T nu nx → ℝ} {dZ : nz → ℝ}
    (hp : IsProjectedNormalStep Φ N r1 dZ) :
    IsDualRecoveryStep Φ (mpcEqMat P) r1 (N *ᵥ dZ)
      (sparseQRDualStep e Q R (Φ *ᵥ (N *ᵥ dZ) - r1)) := by
  obtain ⟨lamStar, hlamStar⟩ := exists_isDualRecoveryStep_of_isProjectedNormalStep hRange hp
  rw [isDualRecoveryStep_iff] at hlamStar
  exact isDualRecoveryStep_sparseQRDualStep P hLeft hQ hR ⟨lamStar, hlamStar⟩

end FeasibilityAndDualStep

/-! ### 2. Case 1–2 Counterexamples and Positive Witnesses -/

section ErrataAndWitnesses

private lemma posDef_witnessStageWeightBlock :
    (Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have hsymm :
      (Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hexp :
      star v ⬝ᵥ (Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v =
        2 * v (Sum.inl 0) ^ 2 + 2 * v (Sum.inl 1) ^ 2 +
          v (Sum.inr 0) ^ 2 + v (Sum.inr 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  rw [hexp]
  have hne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 1) ≠ 0 ∨
      v (Sum.inr 0) ≠ 0 ∨ v (Sum.inr 1) ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hv; ext (i | i) <;> fin_cases i <;> tauto
  rcases hne with h | h | h | h <;> have hpos := sq_pos_of_ne_zero h <;>
    nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1)),
      sq_nonneg (v (Sum.inr 0)), sq_nonneg (v (Sum.inr 1))]

private lemma isUpperTriangular_diagonal_fin2 (d : Fin 2 → ℝ) :
    (Matrix.diagonal d).IsUpperTriangular := fun i j (hji : j < i) ↦ by simp [hji.ne']

private lemma approxCondRatio_diagonal_fin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    approxCondRatio (Matrix.diagonal ![a, b]) = max a b / min a b := by
  have hR : ∀ i : Fin 2, 0 < |(Matrix.diagonal ![a, b]) i i| := fun i ↦ by
    fin_cases i <;> [simpa using ha.ne'; simpa using hb.ne']
  rw [approxCondRatio_eq_div (by decide) hR]
  have h0 : |(Matrix.diagonal ![a, b]) 0 0| = a := by simp [abs_of_pos ha]
  have h1 : |(Matrix.diagonal ![a, b]) 1 1| = b := by simp [abs_of_pos hb]
  have hsup : (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      fun i : Fin 2 ↦ |(Matrix.diagonal ![a, b]) i i|) = max a b := by
    refine le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [abs_of_pos ha, abs_of_pos hb])
      (max_le ?_ ?_)
    · calc a = |(Matrix.diagonal ![a, b]) 0 0| := h0.symm
        _ ≤ _ := Finset.le_sup' (fun i ↦ |(Matrix.diagonal ![a, b]) i i|) (Finset.mem_univ 0)
    · calc b = |(Matrix.diagonal ![a, b]) 1 1| := h1.symm
        _ ≤ _ := Finset.le_sup' (fun i ↦ |(Matrix.diagonal ![a, b]) i i|) (Finset.mem_univ 1)
  have hinf : (Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      fun i : Fin 2 ↦ |(Matrix.diagonal ![a, b]) i i|) = min a b := by
    refine le_antisymm (le_min ?_ ?_)
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp [abs_of_pos ha, abs_of_pos hb])
    · calc _ ≤ |(Matrix.diagonal ![a, b]) 0 0| :=
          Finset.inf'_le (fun i ↦ |(Matrix.diagonal ![a, b]) i i|) (Finset.mem_univ 0)
        _ = a := h0
    · calc _ ≤ |(Matrix.diagonal ![a, b]) 1 1| :=
          Finset.inf'_le (fun i ↦ |(Matrix.diagonal ![a, b]) i i|) (Finset.mem_univ 1)
        _ = b := h1
  rw [hsup, hinf]

private lemma qr_unique_diagonal_fin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q r : Matrix (Fin 2) (Fin 2) ℝ}
    (hq : q ∈ Matrix.unitaryGroup (Fin 2) ℝ) (hr : r.IsUpperTriangular)
    (hpos : ∀ i, 0 < r i i) (hfac : Matrix.diagonal ![a, b] = q * r) :
    q = 1 ∧ r = Matrix.diagonal ![a, b] := by
  refine Matrix.thin_qr_unique (Matrix.IsUnitaryCols.of_mem_unitaryGroup hq) hr hpos hfac
    Matrix.isUnitaryCols_one (isUpperTriangular_diagonal_fin2 ![a, b]) ?_ (Matrix.one_mul _).symm
  intro i; fin_cases i <;> [simpa using ha; simpa using hb]

/-- Concrete `MPCProblem 2 2 2 2` Case 1 witness (`approxCondRatio R_ue = 2 < 10`). -/
noncomputable def witnessCase1Prob : MPCProblem 2 2 2 2 where
  aXe := 1; bUe := Matrix.diagonal ![1, 2]
  Q := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ); S := 0; U := 1; qTerm := 1
  q := ![1, 1]; r := ![1, 1]; qLinTerm := ![1, 1]; c := ![ ![1, 0], ![0, 1]]
  aXi := 1; bUi := 1; bXui := 0; bXuif := 0

/-- Concrete `MPCProblem 2 2 2 2` Case 2 witness (`approxCondRatio R_ue = 20 ≥ 10`,
`approxCondRatio R_xe = 1 < 10`). -/
noncomputable def witnessCase2Prob : MPCProblem 2 2 2 2 :=
  { witnessCase1Prob with bUe := Matrix.diagonal ![1, 20] }

/-- Concrete `MPCProblem 2 2 2 2` Case 3 witness (`approxCondRatio R_ue = 20 ≥ 10`,
`approxCondRatio R_xe = 20 ≥ 10`). -/
noncomputable def witnessCase3Prob : MPCProblem 2 2 2 2 :=
  { witnessCase2Prob with aXe := Matrix.diagonal ![1, 20] }

private lemma isUnit_diag2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (Matrix.diagonal ![a, b]) := by
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]; intro i; fin_cases i <;> simp [ha, hb]

/-- `witnessCase1Prob.stageWeightBlock` is positive definite. -/
theorem posDef_witnessCase1StageWeightBlock : witnessCase1Prob.stageWeightBlock.PosDef := by
  rw [MPCProblem.stageWeightBlock_def]; exact posDef_witnessStageWeightBlock
/-- `witnessCase2Prob.stageWeightBlock` is positive definite. -/
theorem posDef_witnessCase2StageWeightBlock : witnessCase2Prob.stageWeightBlock.PosDef := by
  rw [MPCProblem.stageWeightBlock_def]; exact posDef_witnessStageWeightBlock
/-- `witnessCase3Prob.stageWeightBlock` is positive definite. -/
theorem posDef_witnessCase3StageWeightBlock : witnessCase3Prob.stageWeightBlock.PosDef := by
  rw [MPCProblem.stageWeightBlock_def]; exact posDef_witnessStageWeightBlock
/-- `witnessCase1Prob.qTerm` is positive definite. -/
theorem posDef_witnessCase1QTerm : witnessCase1Prob.qTerm.PosDef := Matrix.PosDef.one
/-- `witnessCase2Prob.qTerm` is positive definite. -/
theorem posDef_witnessCase2QTerm : witnessCase2Prob.qTerm.PosDef := Matrix.PosDef.one
/-- `witnessCase3Prob.qTerm` is positive definite. -/
theorem posDef_witnessCase3QTerm : witnessCase3Prob.qTerm.PosDef := Matrix.PosDef.one
/-- `witnessCase1Prob.aXe` is invertible. -/
theorem isUnit_witnessCase1AXe : IsUnit witnessCase1Prob.aXe := isUnit_one
/-- `witnessCase1Prob.bUe` is invertible. -/
theorem isUnit_witnessCase1BUe : IsUnit witnessCase1Prob.bUe :=
  isUnit_diag2 one_ne_zero (by norm_num)
/-- `witnessCase2Prob.aXe` is invertible. -/
theorem isUnit_witnessCase2AXe : IsUnit witnessCase2Prob.aXe := isUnit_one
/-- `witnessCase2Prob.bUe` is invertible. -/
theorem isUnit_witnessCase2BUe : IsUnit witnessCase2Prob.bUe :=
  isUnit_diag2 one_ne_zero (by norm_num)
/-- `witnessCase3Prob.aXe` is invertible. -/
theorem isUnit_witnessCase3AXe : IsUnit witnessCase3Prob.aXe :=
  isUnit_diag2 one_ne_zero (by norm_num)
/-- `witnessCase3Prob.bUe` is invertible. -/
theorem isUnit_witnessCase3BUe : IsUnit witnessCase3Prob.bUe :=
  isUnit_diag2 one_ne_zero (by norm_num)

/-- On `witnessCase1Prob`, unnegated Case 1 factors `Q = diag(qUe)` and `R = diag(rUe)` fail
`Q * R = eqMatLeftBlock P (sparseQRPerm1Equiv 2 2)` and yield `-b_e ≠ b_e`. -/
theorem erratum_case1_printed_qr_mismatch
    {qUe rUe : Matrix (Fin 2) (Fin 2) ℝ}
    (hq : qUe ∈ Matrix.unitaryGroup (Fin 2) ℝ) (hr : rUe.IsUpperTriangular)
    (hpos : ∀ i, 0 < rUe i i) (hfac : witnessCase1Prob.bUe = qUe * rUe) :
    approxCondRatio rUe < qrCondThreshold ∧
      blockDiagMat (fun _ : Fin 2 ↦ qUe) * blockDiagMat (fun _ : Fin 2 ↦ rUe) ≠
        eqMatLeftBlock witnessCase1Prob (sparseQRPerm1Equiv 2 2) ∧
      mpcEqMat witnessCase1Prob *ᵥ
          sparseQRFeasPoint (sparseQRPerm1Equiv 2 2)
            (blockDiagMat fun _ : Fin 2 ↦ qUe)
            (blockDiagMat fun _ : Fin 2 ↦ rUe)
            (mpcEqVec witnessCase1Prob ![1, 0]) =
        -(mpcEqVec witnessCase1Prob ![1, 0]) ∧
      mpcEqMat witnessCase1Prob *ᵥ
          sparseQRFeasPoint (sparseQRPerm1Equiv 2 2)
            (blockDiagMat fun _ : Fin 2 ↦ qUe)
            (blockDiagMat fun _ : Fin 2 ↦ rUe)
            (mpcEqVec witnessCase1Prob ![1, 0]) ≠
        mpcEqVec witnessCase1Prob ![1, 0] := by
  rcases qr_unique_diagonal_fin2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    hq hr hpos hfac with ⟨rfl, rfl⟩
  have hcond : approxCondRatio (Matrix.diagonal ![1, 2]) < qrCondThreshold := by
    rw [approxCondRatio_diagonal_fin2 (by norm_num) (by norm_num), qrCondThreshold_def]; norm_num
  let Qp := blockDiagMat fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Rp := blockDiagMat fun _ : Fin 2 ↦ witnessCase1Prob.bUe
  have hmul : Qp * Rp ≠ eqMatLeftBlock witnessCase1Prob (sparseQRPerm1Equiv 2 2) := by
    intro h; have h0 := congrFun (congrFun h (0, 0)) (0, 0)
    rw [blockDiagMat_mul_blockDiagMat, eqMatLeftBlock_perm1] at h0
    simp [witnessCase1Prob] at h0; norm_num at h0
  have hneg : mpcEqMat witnessCase1Prob *ᵥ sparseQRFeasPoint (sparseQRPerm1Equiv 2 2) Qp Rp
      (mpcEqVec witnessCase1Prob ![1, 0]) = -(mpcEqVec witnessCase1Prob ![1, 0]) := by
    have hneg_left : eqMatLeftBlock witnessCase1Prob (sparseQRPerm1Equiv 2 2) = (-Qp) * Rp := by
      rw [eqMatLeftBlock_perm1, Matrix.neg_mul, blockDiagMat_mul_blockDiagMat]
      ext ⟨k, a⟩ ⟨j, b⟩; by_cases hkj : k = j <;> simp [hkj]
    have hQp_unit : (-Qp) ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℝ := neg_mem_unitaryGroup
      (blockDiagMat_mem_unitaryGroup fun _ : Fin 2 ↦ Submonoid.one_mem _)
    have hRp_unit : IsUnit Rp := by
      have hsup : Rp = blockSuperDiagMat (fun _ ↦ witnessCase1Prob.bUe) 0 := by
        ext ⟨k, a⟩ ⟨j, b⟩; by_cases hkj : k = j <;> simp [Rp, hkj]
      rw [hsup]; exact isUnit_blockSuperDiagMat_of_posDiag
        (fun _ ↦ isUpperTriangular_diagonal_fin2 ![1, 2])
        (fun _ i ↦ by fin_cases i <;> simp [witnessCase1Prob])
    have hsol := mpcEqMat_mulVec_sparseQRFeasPoint witnessCase1Prob hneg_left hQp_unit hRp_unit
      (mpcEqVec witnessCase1Prob ![1, 0])
    have hfeas_neg :
        sparseQRFeasPoint (sparseQRPerm1Equiv 2 2) Qp Rp (mpcEqVec witnessCase1Prob ![1, 0]) =
          -(sparseQRFeasPoint (sparseQRPerm1Equiv 2 2) (-Qp) Rp
            (mpcEqVec witnessCase1Prob ![1, 0])) := by
      ext y; obtain ⟨c | c, rfl⟩ := (sparseQRPerm1Equiv 2 2).surjective y <;>
        simp [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg]
    rw [hfeas_neg, Matrix.mulVec_neg, hsol]
  refine ⟨hcond, hmul, hneg, fun heq ↦ ?_⟩
  change mpcEqMat witnessCase1Prob *ᵥ sparseQRFeasPoint (sparseQRPerm1Equiv 2 2) Qp Rp
      (mpcEqVec witnessCase1Prob ![1, 0]) = mpcEqVec witnessCase1Prob ![1, 0] at heq
  rw [hneg] at heq; have h00 := congrFun heq (0, 0)
  simp [mpcEqVec_apply, witnessCase1Prob] at h00; norm_num at h00

/-- On `witnessCase2Prob`, unnegated Case 2 factors with `Q = diag(qUe, qXe)` and `R` having
positive superdiagonal `qUeᵀ` fail `Q * R = eqMatLeftBlock P (sparseQRPerm2Equiv 2 2)` and fail
`A_e *ᵥ x = b_e`. -/
theorem erratum_case2_printed_qr_mismatch
    {qUe rUe qXe rXe : Matrix (Fin 2) (Fin 2) ℝ}
    (hqu : qUe ∈ Matrix.unitaryGroup (Fin 2) ℝ) (hru : rUe.IsUpperTriangular)
    (hupos : ∀ i, 0 < rUe i i) (hbu : witnessCase2Prob.bUe = qUe * rUe)
    (hqx : qXe ∈ Matrix.unitaryGroup (Fin 2) ℝ) (hrx : rXe.IsUpperTriangular)
    (hxpos : ∀ i, 0 < rXe i i) (hax : witnessCase2Prob.aXe = qXe * rXe) :
    qrCondThreshold ≤ approxCondRatio rUe ∧ approxCondRatio rXe < qrCondThreshold ∧
      let Qp := blockDiagMat fun k : Fin 2 ↦ if k.1 = 0 then qUe else qXe
      let Rp := blockSuperDiagMat (fun k : Fin 2 ↦ if k.1 = 0 then rUe else rXe)
        (fun k : Fin 2 ↦ if k.1 = 0 then qUeᵀ else qXeᵀ)
      Qp * Rp ≠ eqMatLeftBlock witnessCase2Prob (sparseQRPerm2Equiv 2 2) ∧
      mpcEqMat witnessCase2Prob *ᵥ sparseQRFeasPoint (sparseQRPerm2Equiv 2 2) Qp Rp
          (mpcEqVec witnessCase2Prob ![1, 0]) ≠ mpcEqVec witnessCase2Prob ![1, 0] := by
  have hid : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rcases qr_unique_diagonal_fin2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 20)
    hqu hru hupos hbu with ⟨rfl, rfl⟩
  rcases qr_unique_diagonal_fin2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    hqx hrx hxpos (by rw [← hid]; exact hax) with ⟨rfl, hrx_eq⟩
  have hax_id : rXe = (1 : Matrix (Fin 2) (Fin 2) ℝ) := hrx_eq.trans hid.symm
  subst hax_id
  have hc1 : qrCondThreshold ≤ approxCondRatio (Matrix.diagonal ![1, 20]) := by
    rw [approxCondRatio_diagonal_fin2 (by norm_num) (by norm_num), qrCondThreshold_def]; norm_num
  have hc2 : approxCondRatio (1 : Matrix (Fin 2) (Fin 2) ℝ) < qrCondThreshold := by
    rw [approxCondRatio_one (by decide), qrCondThreshold_def]; norm_num
  refine ⟨hc1, hc2, fun h ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congrFun (congrFun h (0, 0)) (0, 0)
    rw [blockDiagMat_mul_blockSuperDiagMat, eqMatLeftBlock_perm2] at h0
    simp [witnessCase2Prob] at h0; norm_num at h0
  · let Qp := blockDiagMat fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Rp := blockSuperDiagMat (fun k : Fin 2 ↦ if k.1 = 0 then witnessCase2Prob.bUe else 1)
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    have hQp_eq : (blockDiagMat fun k : Fin 2 ↦
        if k.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else 1) = Qp := by
      ext ⟨k, a⟩ ⟨j, b⟩; simp [Qp]
    have hRp_eq : (blockSuperDiagMat (fun k : Fin 2 ↦
        if k.1 = 0 then Matrix.diagonal ![1, 20] else 1)
        (fun k : Fin 2 ↦ if k.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ else 1ᵀ)) = Rp := by
      ext ⟨k, a⟩ ⟨j, b⟩; by_cases hk : k.1 = 0 <;> simp [Rp, witnessCase2Prob, hk]
    rw [hQp_eq, hRp_eq] at heq
    have hRp_unit : IsUnit Rp := by
      refine isUnit_blockSuperDiagMat_of_posDiag (fun k ↦ ?_) (fun k i ↦ ?_)
      · by_cases hk : k.1 = 0
        · simp only [hk, ↓reduceIte]; exact isUpperTriangular_diagonal_fin2 _
        · simp only [hk, ↓reduceIte]; exact Matrix.blockTriangular_one
      · fin_cases k <;> fin_cases i <;> simp [witnessCase2Prob]
    have hRp_det : IsUnit Rp.det := (Matrix.isUnit_iff_isUnit_det _).mp hRp_unit
    have hQp_id : Qp = 1 := by
      ext ⟨k, a⟩ ⟨j, b⟩; by_cases hkj : k = j <;> simp [Qp, Matrix.one_apply, hkj]
    have hRp_mul_sol : Rp *ᵥ (Rp⁻¹ *ᵥ (Qpᵀ *ᵥ mpcEqVec witnessCase2Prob ![1, 0])) =
        mpcEqVec witnessCase2Prob ![1, 0] := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRp_det, Matrix.one_mulVec, hQp_id,
        Matrix.transpose_one, Matrix.one_mulVec]
    set z := Rp⁻¹ *ᵥ (Qpᵀ *ᵥ mpcEqVec witnessCase2Prob ![1, 0])
    have hz11 : z (1, 1) = 1 := by
      have hr11 := congrFun hRp_mul_sol (1, 1)
      have hrow : (Rp *ᵥ z) (1, 1) = z (1, 1) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Rp]
      rw [hrow] at hr11; simpa [mpcEqVec_apply, witnessCase2Prob, witnessCase1Prob] using hr11
    have h11 := congrFun heq (1, 1)
    rw [sparseQRFeasPoint_def, mpcEqMat_mulVec_comp_symm,
      ← fromCols_eqMatLeftBlock_eqMatRightBlock witnessCase2Prob (sparseQRPerm2Equiv 2 2),
      Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero] at h11
    have hleft11 : (eqMatLeftBlock witnessCase2Prob (sparseQRPerm2Equiv 2 2) *ᵥ z) (1, 1) =
        -z (1, 1) := by
      rw [eqMatLeftBlock_perm2, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_two]; simp [witnessCase2Prob, witnessCase1Prob]
    rw [hleft11, hz11] at h11
    simp [mpcEqVec_apply, witnessCase2Prob, witnessCase1Prob] at h11; norm_num at h11

private lemma positive_witness_dual_helper (P : MPCProblem 2 2 2 2)
    (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef) (hb : IsUnit P.bUe)
    {e : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ≃ MPCVarIdx 2 2 2}
    {Q R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (hLeft : eqMatLeftBlock P e = Q * R) (hQ : Q ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℝ)
    (hR : IsUnit R) (x0 : Fin 2 → ℝ) :
    mpcEqMat P *ᵥ sparseQRFeasPoint e Q R (mpcEqVec P x0) = mpcEqVec P x0 ∧
      ∃ (N : Matrix (MPCVarIdx 2 2 2) (Fin 2 × Fin 2) ℝ) (dZ : Fin 2 × Fin 2 → ℝ),
        LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat P).mulVecLin ∧
        let Φ := mpcHessian P; let r1 : MPCVarIdx 2 2 2 → ℝ := fun _ ↦ 1; let dX := N *ᵥ dZ
        IsProjectedNormalStep Φ N r1 dZ ∧ IsDualRecoveryStep Φ (mpcEqMat P) r1 dX
          (sparseQRDualStep e Q R (Φ *ᵥ dX - r1)) := by
  let C := nullSpaceCoupling P.aXe P.bUe P.bUe⁻¹
  let N := sparseNullBasis (T := 2) P.bUe C
  have hRange := ker_mpcEqMat_eq_range_sparseNullBasis_of_isUnit P hb
  have hPhiN : (Nᵀ * mpcHessian P * N).PosDef :=
    posDef_projectedPhi_of_posDef (posDef_mpcHessian hW hQf)
      (sparseNullBasis_mulVec_injective P.bUe C)
  obtain ⟨dZ, hdZ, _⟩ := existsUnique_projectedNormalStep hPhiN (fun _ ↦ 1)
  exact ⟨mpcEqMat_mulVec_sparseQRFeasPoint_eqVec P hLeft hQ hR x0, N, dZ, hRange, hdZ,
    isDualRecoveryStep_sparseQRDualStep_of_isProjectedNormalStep P hLeft hQ hR hRange hdZ⟩

/-- Positive witness for repaired Case 1 (`P₁`): solves `A_e x = b_e` and recovers the dual step
`IsDualRecoveryStep`. -/
theorem witnessCase1_repaired_solves_eq_and_dual :
    let qUe : Matrix (Fin 2) (Fin 2) ℝ := 1; let rUe := witnessCase1Prob.bUe
    let e := selectSparseQRPerm 2 2 rUe witnessCase1Prob.aXe
    let Q := sparseQRCase1Q 2 qUe; let R := sparseQRCase1R 2 rUe
    e = sparseQRPerm1Equiv 2 2 ∧
      mpcEqMat witnessCase1Prob *ᵥ sparseQRFeasPoint e Q R (mpcEqVec witnessCase1Prob ![1, 0]) =
        mpcEqVec witnessCase1Prob ![1, 0] ∧
      ∃ (N : Matrix (MPCVarIdx 2 2 2) (Fin 2 × Fin 2) ℝ) (dZ : Fin 2 × Fin 2 → ℝ),
        LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat witnessCase1Prob).mulVecLin ∧
        let Φ := mpcHessian witnessCase1Prob; let r1 : MPCVarIdx 2 2 2 → ℝ := fun _ ↦ 1
        let dX := N *ᵥ dZ
        IsProjectedNormalStep Φ N r1 dZ ∧ IsDualRecoveryStep Φ (mpcEqMat witnessCase1Prob)
            r1 dX (sparseQRDualStep e Q R (Φ *ᵥ dX - r1)) := by
  have hcond : approxCondRatio witnessCase1Prob.bUe < qrCondThreshold := by
    rw [witnessCase1Prob, approxCondRatio_diagonal_fin2 (by norm_num) (by norm_num),
      qrCondThreshold_def]; norm_num
  have he := selectSparseQRPerm_case1 2 2 (rXe := witnessCase1Prob.aXe) hcond
  have hQ := sparseQRCase1Q_mem_unitaryGroup 2
    (Submonoid.one_mem _ : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.unitaryGroup (Fin 2) ℝ)
  have hR := sparseQRCase1R_isUnit 2 (rUe := witnessCase1Prob.bUe)
    (isUpperTriangular_diagonal_fin2 _) (fun i ↦ by fin_cases i <;> simp [witnessCase1Prob])
  have hLeft : eqMatLeftBlock witnessCase1Prob (selectSparseQRPerm 2 2 witnessCase1Prob.bUe
      witnessCase1Prob.aXe) = sparseQRCase1Q 2 1 * sparseQRCase1R 2 witnessCase1Prob.bUe := by
    rw [he]; exact eqMatLeftBlock_perm1_eq_sparseQRCase1 witnessCase1Prob (Matrix.one_mul _).symm
  exact ⟨he, positive_witness_dual_helper witnessCase1Prob posDef_witnessCase1StageWeightBlock
    posDef_witnessCase1QTerm isUnit_witnessCase1BUe hLeft hQ hR ![1, 0]⟩

/-- Positive witness for repaired Case 2 (`P₂`): solves `A_e x = b_e` and recovers the dual step
`IsDualRecoveryStep`. -/
theorem witnessCase2_repaired_solves_eq_and_dual :
    let qUe : Matrix (Fin 2) (Fin 2) ℝ := 1; let rUe := witnessCase2Prob.bUe
    let qXe : Matrix (Fin 2) (Fin 2) ℝ := 1; let rXe := witnessCase2Prob.aXe
    let e := selectSparseQRPerm 2 2 rUe rXe
    let Q := sparseQRCase2Q 2 qUe qXe; let R := sparseQRCase2R 2 qUe rUe qXe rXe
    e = sparseQRPerm2Equiv 2 2 ∧
      mpcEqMat witnessCase2Prob *ᵥ sparseQRFeasPoint e Q R (mpcEqVec witnessCase2Prob ![1, 0]) =
        mpcEqVec witnessCase2Prob ![1, 0] ∧
      ∃ (N : Matrix (MPCVarIdx 2 2 2) (Fin 2 × Fin 2) ℝ) (dZ : Fin 2 × Fin 2 → ℝ),
        LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat witnessCase2Prob).mulVecLin ∧
        let Φ := mpcHessian witnessCase2Prob; let r1 : MPCVarIdx 2 2 2 → ℝ := fun _ ↦ 1
        let dX := N *ᵥ dZ
        IsProjectedNormalStep Φ N r1 dZ ∧ IsDualRecoveryStep Φ (mpcEqMat witnessCase2Prob)
            r1 dX (sparseQRDualStep e Q R (Φ *ᵥ dX - r1)) := by
  have hc1 : qrCondThreshold ≤ approxCondRatio witnessCase2Prob.bUe := by
    rw [witnessCase2Prob, approxCondRatio_diagonal_fin2 (by norm_num) (by norm_num),
      qrCondThreshold_def]; norm_num
  have hc2 : approxCondRatio witnessCase2Prob.aXe < qrCondThreshold := by
    rw [witnessCase2Prob, witnessCase1Prob, approxCondRatio_one (by decide), qrCondThreshold_def]
    norm_num
  have he := selectSparseQRPerm_case2 2 2 hc1 hc2
  have hQ := sparseQRCase2Q_mem_unitaryGroup 2
    (Submonoid.one_mem _ : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.unitaryGroup (Fin 2) ℝ)
    (Submonoid.one_mem _ : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.unitaryGroup (Fin 2) ℝ)
  have hR := sparseQRCase2R_isUnit 2 (qUe := 1) (qXe := 1) (rUe := witnessCase2Prob.bUe)
    (rXe := witnessCase2Prob.aXe) (isUpperTriangular_diagonal_fin2 _)
    (fun i ↦ by fin_cases i <;> simp [witnessCase2Prob]) Matrix.blockTriangular_one
    (fun i ↦ by simp [witnessCase2Prob, witnessCase1Prob])
  have hLeft : eqMatLeftBlock witnessCase2Prob (selectSparseQRPerm 2 2 witnessCase2Prob.bUe
      witnessCase2Prob.aXe) = sparseQRCase2Q 2 1 1 * sparseQRCase2R 2 1
      witnessCase2Prob.bUe 1 witnessCase2Prob.aXe := by
    rw [he]; exact eqMatLeftBlock_perm2_eq_sparseQRCase2 witnessCase2Prob
      (Submonoid.one_mem _) (Submonoid.one_mem _) (Matrix.one_mul _).symm (Matrix.one_mul _).symm
  exact ⟨he, positive_witness_dual_helper witnessCase2Prob posDef_witnessCase2StageWeightBlock
    posDef_witnessCase2QTerm isUnit_witnessCase2BUe hLeft hQ hR ![1, 0]⟩

/-- Positive witness for Case 3 (`P₃`): selects `sparseQRPerm3Equiv 2 2`, solves `A_e x = b_e`,
and recovers the dual step `IsDualRecoveryStep`. -/
theorem witnessCase3_solves_eq_and_dual :
    ∃ (e : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) ≃ MPCVarIdx 2 2 2)
      (Q R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      e = selectSparseQRPerm 2 2 witnessCase3Prob.bUe witnessCase3Prob.aXe ∧
      e = sparseQRPerm3Equiv 2 2 ∧ Q ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℝ ∧
      (R.reindex finProdFinEquiv finProdFinEquiv).IsUpperTriangular ∧ (∀ idx, 0 < R idx idx) ∧
      eqMatLeftBlock witnessCase3Prob e = Q * R ∧
      mpcEqMat witnessCase3Prob *ᵥ sparseQRFeasPoint e Q R (mpcEqVec witnessCase3Prob ![1, 0]) =
        mpcEqVec witnessCase3Prob ![1, 0] ∧
      ∃ (N : Matrix (MPCVarIdx 2 2 2) (Fin 2 × Fin 2) ℝ) (dZ : Fin 2 × Fin 2 → ℝ),
        LinearMap.range N.mulVecLin = LinearMap.ker (mpcEqMat witnessCase3Prob).mulVecLin ∧
        let Φ := mpcHessian witnessCase3Prob; let r1 : MPCVarIdx 2 2 2 → ℝ := fun _ ↦ 1
        let dX := N *ᵥ dZ
        IsProjectedNormalStep Φ N r1 dZ ∧ IsDualRecoveryStep Φ (mpcEqMat witnessCase3Prob)
            r1 dX (sparseQRDualStep e Q R (Φ *ᵥ dX - r1)) := by
  have hc1 : qrCondThreshold ≤ approxCondRatio witnessCase3Prob.bUe := by
    change qrCondThreshold ≤ approxCondRatio (Matrix.diagonal ![1, 20])
    rw [approxCondRatio_diagonal_fin2 (by norm_num) (by norm_num), qrCondThreshold_def]; norm_num
  have hc2 : qrCondThreshold ≤ approxCondRatio witnessCase3Prob.aXe := by
    rw [witnessCase3Prob, approxCondRatio_diagonal_fin2 (by norm_num) (by norm_num),
      qrCondThreshold_def]; norm_num
  have he := selectSparseQRPerm_case3 2 2 hc1 hc2
  obtain ⟨Q, R, hQ, _, hR_tri, hR_pos, hR_unit, hLeft⟩ := exists_sparseQRCase3 witnessCase3Prob
  have hsol := positive_witness_dual_helper witnessCase3Prob posDef_witnessCase3StageWeightBlock
    posDef_witnessCase3QTerm isUnit_witnessCase3BUe hLeft hQ hR_unit ![1, 0]
  exact ⟨sparseQRPerm3Equiv 2 2, Q, R, he.symm, rfl, hQ, hR_tri, hR_pos, hLeft, hsol.1, hsol.2⟩

end ErrataAndWitnesses

end Papers.arxiv_2109_03338
