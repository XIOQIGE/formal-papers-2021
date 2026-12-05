module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samah Karim, Edgar Solomonik, "Efficient
   Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy",
   arXiv:2104.12916, https://arxiv.org/abs/2104.12916, DOI: https://doi.org/10.1137/21m1416552.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.PreconditionedCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Papers.arxiv_2104_12916.InequalityReducedSystem

/-!
# Spectral Analysis and Exact PCG Termination for Preconditioned Reduced KKT Systems

Formalization of Section 4.2, Table 1, and Figure 1 (plus source-discrepancy counterexamples and a
sharp interior-point witness) of Samah Karim and Edgar Solomonik, *Efficient Preconditioners for
Interior Point Methods via a New Schur Complement-Based Strategy*, `arXiv:2104.12916`, *SIAM
Journal on Matrix Analysis and Applications* (2022), under standard Lean axioms.

## Main declarations

- Section 4.2 ranks: `rank_schurProjHessian_le_card`, `rank_schurProjHessian_eq_card`,
  `ker_sub_schurProjHessian_eq_range`, `finrank_ker_sub_schurProjHessian_eq_card`,
  `card_le_finrank_ker_sub_schurProjHessian`, `rank_sub_schurProjHessian_eq_dof`,
  `rank_sub_schurProjHessian_le_dof`.
- Perturbations: `ineqReducedMatrix_sub_lowDofPrecond_eq`,
  `ineqReducedMatrix_eq_highDofPrecond_sub`, `lowDofPerturbMatrix`,
  `posSemidef_lowDofPerturbMatrix`, `pcgPrecondMatrix_lowDofPrecond_eq_one_add`,
  `highDofPerturbMatrix`, `posSemidef_highDofPerturbMatrix`,
  `pcgPrecondMatrix_highDofPrecond_eq_one_sub`.
- Spectrum & PCG: `rank_lowDofPerturbMatrix_le_dof`, `rank_lowDofPerturbMatrix_eq_dof_of_injective`,
  `rank_highDofPerturbMatrix_le_card`, `rank_highDofPerturbMatrix_eq_card_of_injective`,
  `thm_lowDofPrecond_spectrum`, `thm_lowDofPrecond_spectrum_diagonal`,
  `thm_lowDofPrecond_unit_multiplicity_eq_of_injective`, `distinctEigenvalueCount_lowDofPrecond_le`,
  `natDegree_minpoly_leftPrecond_lowDofPrecond_le`, `cor_pcg_lowDofPrecond_converges`,
  `thm_highDofPrecond_spectrum`, `thm_highDofPrecond_spectrum_diagonal`,
  `thm_highDofPrecond_unit_multiplicity_eq_of_injective`,
  `distinctEigenvalueCount_highDofPrecond_le`, `natDegree_minpoly_leftPrecond_highDofPrecond_le`,
  `cor_pcg_highDofPrecond_converges`.
- Conditioning, Figure 1, Table 1 & witnesses: `spectralCond_lowDofPrecond_le`,
  `spectralCond_lowDofPrecond_eq_one_of_card_eq`, `spectralCond_highDofPrecond_eq_one_of_isEmpty`,
  `lowDof_cg_bound_le_violin_plot_bound`, `ipmConstraintPrecond_nonunit_eigenpair_iff_nullspace`,
  `ipmConstraintPrecond_nonunit_roots_le_dof`, `exists_thm_nonzero_diag_counterexample`,
  `exists_thm_rank_deficient_ineq_multiplicity_counterexample`,
  `exists_ipm_spectral_pcg_witness_fin3`.

## Source correspondence

- `spectral-analysis.tex`: ``, ``, ``,
  ``, ``, ``, ``, ``,
  ``, and one-sided preconditioning equivalence (line 221).
- `introduction.tex`: ``; `other-preconditioners.tex`: line 39;
  `results.tex`: ``.

## Formalization Notes

1. `spectral-analysis.tex` (``, line 92; ``, line 161) assumes only
   $d_i \ne 0$ for $D = \mathrm{diag}(d_1, \dots, d_{m_2})$, allowing indefinite $P_L = D$ and
   singular $P_H = D + C H^{-1} C^\top$ (`exists_thm_nonzero_diag_counterexample`); in IPM steps
   $D = V^{-1} S$ satisfies $d_i > 0$ (`D.PosDef`).
2. `spectral-analysis.tex` (``, line 106; ``, line 178) states unit
   eigenvalue multiplicity as an equality for arbitrary $C \in \mathbb{R}^{m_2 \times n}$; for
   general $C$ it is a lower bound (`exists_thm_rank_deficient_ineq_multiplicity_counterexample`),
   with equality under full column rank of $C$.
-/

public section

open Matrix Polynomial
open scoped BigOperators InnerProductSpace Matrix MatrixOrder ComplexOrder

namespace Papers.arxiv_2104_12916

private lemma isUnit_det_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : IsUnit (CFC.sqrt P).det := by
  have hdet : (CFC.sqrt P * CFC.sqrt P).det ≠ 0 := by
    rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    exact isUnit_iff_ne_zero.mp (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  exact (mul_ne_zero_iff.mp (by rwa [Matrix.det_mul] at hdet)).1.isUnit

private lemma cfc_sqrt_inv_mul_self_mul_cfc_sqrt_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : CFC.sqrt P⁻¹ * P * CFC.sqrt P⁻¹ = 1 := by
  rw [Matrix.cfc_sqrt_inv_eq_inv_cfc_sqrt hP]
  set S := CFC.sqrt P
  have hsq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hSdet : IsUnit S.det := isUnit_det_cfc_sqrt hP
  rw [← hsq, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul S hSdet, Matrix.one_mul,
    Matrix.mul_nonsing_inv S hSdet]

private lemma posSemidef_congr_inv_hessian {n m₂ : Type*} [Fintype n] [Finite m₂] [DecidableEq n]
    {H R : Matrix n n ℝ} (C : Matrix m₂ n ℝ) (hH : H.PosDef) (hR : R.PosSemidef) :
    (C * H⁻¹ * R * H⁻¹ * Cᵀ).PosSemidef := by
  have hrew : C * H⁻¹ * R * H⁻¹ * Cᵀ = (H⁻¹ * Cᵀ)ᴴ * R * (H⁻¹ * Cᵀ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hH.inv.isHermitian.isSymm.eq]; simp only [Matrix.mul_assoc]
  rw [hrew]; exact hR.conjTranspose_mul_mul_same (H⁻¹ * Cᵀ)

private lemma rank_cfc_sqrt_inv_congr_eq_of_injective {n m₂ : Type*} [Fintype n] [Fintype m₂]
    [DecidableEq n] [DecidableEq m₂] {H R : Matrix n n ℝ} {C : Matrix m₂ n ℝ}
    {P : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hP : P.PosDef) (hC : Function.Injective C.mulVec) :
    (CFC.sqrt P⁻¹ * (C * H⁻¹ * R * H⁻¹ * Cᵀ) * CFC.sqrt P⁻¹).rank = R.rank := by
  have hSdet := isUnit_det_cfc_sqrt hP.inv
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hSdet,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hSdet]
  have hrew : C * H⁻¹ * R * H⁻¹ * Cᵀ = (C * H⁻¹) * R * (C * H⁻¹)ᵀ := by
    rw [Matrix.transpose_mul, hH.inv.isHermitian.isSymm.eq]; simp only [Matrix.mul_assoc]
  have hinj : Function.Injective (C * H⁻¹).mulVec := fun u v huv ↦
    hH.inv.mulVec_injective (hC (by simpa only [Matrix.mulVec_mulVec] using huv))
  rw [hrew, Matrix.rank_mul_mul_transpose_eq_of_injective R hinj]

private lemma rank_neg_eq {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℝ) : (-Y).rank = Y.rank := by
  classical
  rw [show -Y = (-1 : Matrix ι ι ℝ) * Y by simp]
  exact Matrix.rank_mul_eq_right_of_isUnit_det (-1) Y
    ((-1 : Matrix ι ι ℝ).isUnit_iff_isUnit_det.mp isUnit_one.neg)

private lemma multiset_eigenvalues_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hB.eigenvalues Finset.univ.val := by subst hAB; rfl

private lemma spectralCond_congr_eq {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hAB : A = B) (hA : A.PosDef) (hB : B.PosDef) : hA.spectralCond = hB.spectralCond := by
  subst hAB; rfl

private lemma spectralCond_eq_one_of_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (h1 : M = 1) : hM.spectralCond = 1 := by
  let hz := Matrix.PosSemidef.zero (n := ι) (R := ℝ)
  have hle : hM.spectralCond ≤ 1 := by
    have h0 := hz.spectralCond_one_add_le
    rw [hz.maxEigenvalue_eq_l2_opNorm] at h0
    have hz0 : (0 : Matrix ι ι ℝ).toEuclideanLin.toContinuousLinearMap = 0 := by ext; simp
    rw [hz0, norm_zero] at h0
    rw [spectralCond_congr_eq (h1.trans (add_zero 1).symm) hM hz.posDef_one_add]; linarith
  exact le_antisymm hle hM.one_le_spectralCond

/-! ### 1. Schur-Projected Hessian Rank and Nullspace Lemmas -/

section SchurProjHessianRank
variable {n m₁ : Type*} [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]

/-- Rank upper bound `(Matrix.schurProjHessian H A).rank ≤ Fintype.card m₁` (``). -/
theorem rank_schurProjHessian_le_card (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) :
    (Matrix.schurProjHessian H A).rank ≤ Fintype.card m₁ := Matrix.rank_schurProjHessian_le H A

/-- Exact rank `(Matrix.schurProjHessian H A).rank = Fintype.card m₁` (``). -/
theorem rank_schurProjHessian_eq_card {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (Matrix.schurProjHessian H A).rank = Fintype.card m₁ := Matrix.rank_schurProjHessian_eq hH hA

/-- Exact nullspace `ker (H - schurProjHessian H A) = range (H⁻¹ * Aᵀ)` (``). -/
theorem ker_sub_schurProjHessian_eq_range {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    LinearMap.ker (H - Matrix.schurProjHessian H A).mulVecLin =
      LinearMap.range (H⁻¹ * Aᵀ).mulVecLin :=
  Matrix.ker_sub_schurProjHessian_eq_range_inv_mul_transpose hH hA

/-- Exact nullspace dimension `finrank = Fintype.card m₁` (``). -/
theorem finrank_ker_sub_schurProjHessian_eq_card {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    Module.finrank ℝ (LinearMap.ker (H - Matrix.schurProjHessian H A).mulVecLin) =
      Fintype.card m₁ := Matrix.finrank_ker_sub_schurProjHessian_eq hH hA

/-- Nullspace dimension lower bound `Fintype.card m₁ ≤ finrank` (``). -/
theorem card_le_finrank_ker_sub_schurProjHessian {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    Fintype.card m₁ ≤
      Module.finrank ℝ (LinearMap.ker (H - Matrix.schurProjHessian H A).mulVecLin) :=
  (finrank_ker_sub_schurProjHessian_eq_card hH hA).ge

/-- Exact rank `(H - schurProjHessian H A).rank = degreesOfFreedom n m₁` (``). -/
theorem rank_sub_schurProjHessian_eq_dof {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (H - Matrix.schurProjHessian H A).rank = degreesOfFreedom n m₁ := by
  rw [degreesOfFreedom_def]; exact Matrix.rank_sub_schurProjHessian_eq hH hA

/-- Rank bound `(H - schurProjHessian H A).rank ≤ degreesOfFreedom n m₁` (``). -/
theorem rank_sub_schurProjHessian_le_dof {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (H - Matrix.schurProjHessian H A).rank ≤ degreesOfFreedom n m₁ :=
  (rank_sub_schurProjHessian_eq_dof hH hA).le

end SchurProjHessianRank

/-! ### 2. Perturbation Matrices and Split-Preconditioned Identities -/

section PreconditionedIdentities
variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [DecidableEq n] [DecidableEq m₁]

/-- Defect `K_F - P_L = C * H⁻¹ * (H - schurProjHessian H A) * H⁻¹ * Cᵀ` (``). -/
theorem ineqReducedMatrix_sub_lowDofPrecond_eq {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) (hH : H.PosDef) (hA : A.HasFullRowRank) :
    ineqReducedMatrix H A C D - lowDofPrecond D =
      C * H⁻¹ * (H - Matrix.schurProjHessian H A) * H⁻¹ * Cᵀ := by
  rw [ineqReducedMatrix_eq_add_schurProj C D hH hA, lowDofPrecond_def, add_sub_cancel_left]

/-- Decomposition `K_F = P_H - C * H⁻¹ * schurProjHessian H A * H⁻¹ * Cᵀ` (``). -/
theorem ineqReducedMatrix_eq_highDofPrecond_sub {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) (hH : H.PosDef) (hA : A.HasFullRowRank) :
    ineqReducedMatrix H A C D =
      highDofPrecond H C D - C * H⁻¹ * Matrix.schurProjHessian H A * H⁻¹ * Cᵀ := by
  have hHinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H (H.isUnit_iff_isUnit_det.mp hH.isUnit)
  rw [ineqReducedMatrix_eq_add_schurProj C D hH hA, highDofPrecond_def, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc C H⁻¹ H, hHinv, Matrix.mul_one, add_sub_assoc]

/-- Low-d.o.f. split perturbation matrix `X` (``). -/
noncomputable def lowDofPerturbMatrix [Fintype m₂] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    Matrix m₂ m₂ ℝ :=
  CFC.sqrt (lowDofPrecond D)⁻¹ *
    (C * H⁻¹ * (H - Matrix.schurProjHessian H A) * H⁻¹ * Cᵀ) * CFC.sqrt (lowDofPrecond D)⁻¹

/-- Definitional unfolding of `lowDofPerturbMatrix`. -/
theorem lowDofPerturbMatrix_def [Fintype m₂] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    lowDofPerturbMatrix H A C D = CFC.sqrt (lowDofPrecond D)⁻¹ *
      (C * H⁻¹ * (H - Matrix.schurProjHessian H A) * H⁻¹ * Cᵀ) *
      CFC.sqrt (lowDofPrecond D)⁻¹ := by rfl

/-- `lowDofPerturbMatrix H A C D` is positive semidefinite for SPD `H, D` and full-row-rank `A`. -/
theorem posSemidef_lowDofPerturbMatrix [Fintype m₂] [DecidableEq m₂]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) :
    (lowDofPerturbMatrix H A C D).PosSemidef := by
  rw [lowDofPerturbMatrix_def, Matrix.cfc_sqrt_inv_eq_inv_cfc_sqrt (posDef_lowDofPrecond hD)]
  exact (posSemidef_congr_inv_hessian C hH
    (Matrix.posSemidef_sub_schurProjHessian hH hA)).inv_sqrt_conj (lowDofPrecond D)

/-- Split-preconditioned identity `P_L⁻¹/² K_F P_L⁻¹/² = 1 + X` (``). -/
theorem pcgPrecondMatrix_lowDofPrecond_eq_one_add [Fintype m₂] [DecidableEq m₂]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) :
    (ineqReducedMatrix H A C D).pcgPrecondMatrix (lowDofPrecond D)⁻¹ =
      1 + lowDofPerturbMatrix H A C D := by
  rw [Matrix.pcgPrecondMatrix_def, ineqReducedMatrix_eq_add_schurProj C D hH hA,
    lowDofPerturbMatrix_def, lowDofPrecond_def, Matrix.mul_add, Matrix.add_mul,
    cfc_sqrt_inv_mul_self_mul_cfc_sqrt_inv hD]

/-- High-d.o.f. split perturbation matrix `Y` (``). -/
noncomputable def highDofPerturbMatrix [Fintype m₂] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    Matrix m₂ m₂ ℝ :=
  CFC.sqrt (highDofPrecond H C D)⁻¹ *
    (C * H⁻¹ * Matrix.schurProjHessian H A * H⁻¹ * Cᵀ) * CFC.sqrt (highDofPrecond H C D)⁻¹

/-- Definitional unfolding of `highDofPerturbMatrix`. -/
theorem highDofPerturbMatrix_def [Fintype m₂] [DecidableEq m₂]
    (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    highDofPerturbMatrix H A C D = CFC.sqrt (highDofPrecond H C D)⁻¹ *
      (C * H⁻¹ * Matrix.schurProjHessian H A * H⁻¹ * Cᵀ) *
      CFC.sqrt (highDofPrecond H C D)⁻¹ := by rfl

/-- `highDofPerturbMatrix H A C D` is positive semidefinite for SPD `H, D` and full-row-rank `A`. -/
theorem posSemidef_highDofPerturbMatrix [Fintype m₂] [DecidableEq m₂]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) :
    (highDofPerturbMatrix H A C D).PosSemidef := by
  rw [highDofPerturbMatrix_def,
    Matrix.cfc_sqrt_inv_eq_inv_cfc_sqrt (posDef_highDofPrecond C hH hD)]
  exact (posSemidef_congr_inv_hessian C hH
    (Matrix.posSemidef_schurProjHessian hH hA)).inv_sqrt_conj (highDofPrecond H C D)

/-- Split-preconditioned identity `P_H⁻¹/² K_F P_H⁻¹/² = 1 - Y` (``). -/
theorem pcgPrecondMatrix_highDofPrecond_eq_one_sub [Fintype m₂] [DecidableEq m₂]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) :
    (ineqReducedMatrix H A C D).pcgPrecondMatrix (highDofPrecond H C D)⁻¹ =
      1 - highDofPerturbMatrix H A C D := by
  rw [Matrix.pcgPrecondMatrix_def, ineqReducedMatrix_eq_highDofPrecond_sub C D hH hA,
    Matrix.mul_sub, Matrix.sub_mul,
    cfc_sqrt_inv_mul_self_mul_cfc_sqrt_inv (posDef_highDofPrecond C hH hD),
    highDofPerturbMatrix_def]

end PreconditionedIdentities

/-! ### 3. Eigenvalue Clustering, PCG Convergence, Conditioning, Figure 1 & Table 1 -/

section SpectralAndPCGTermination
variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
  [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]

/-- Rank upper bound `(lowDofPerturbMatrix H A C D).rank ≤ degreesOfFreedom n m₁`. -/
theorem rank_lowDofPerturbMatrix_le_dof {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) (hH : H.PosDef) (hA : A.HasFullRowRank) :
    (lowDofPerturbMatrix H A C D).rank ≤ degreesOfFreedom n m₁ := by
  rw [lowDofPerturbMatrix_def]
  exact (((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _)))).trans (rank_sub_schurProjHessian_le_dof hH hA)

/-- Exact rank `(lowDofPerturbMatrix H A C D).rank = degreesOfFreedom n m₁` under injective `C`. -/
theorem rank_lowDofPerturbMatrix_eq_dof_of_injective
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) (hC : Function.Injective C.mulVec) :
    (lowDofPerturbMatrix H A C D).rank = degreesOfFreedom n m₁ := by
  rw [lowDofPerturbMatrix_def,
    rank_cfc_sqrt_inv_congr_eq_of_injective hH (posDef_lowDofPrecond hD) hC,
    rank_sub_schurProjHessian_eq_dof hH hA]

/-- Rank upper bound `(highDofPerturbMatrix H A C D).rank ≤ Fintype.card m₁`. -/
theorem rank_highDofPerturbMatrix_le_card (H : Matrix n n ℝ) (A : Matrix m₁ n ℝ)
    (C : Matrix m₂ n ℝ) (D : Matrix m₂ m₂ ℝ) :
    (highDofPerturbMatrix H A C D).rank ≤ Fintype.card m₁ := by
  rw [highDofPerturbMatrix_def]
  exact (((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _)))).trans (rank_schurProjHessian_le_card H A)

/-- Exact rank `(highDofPerturbMatrix H A C D).rank = Fintype.card m₁` under injective `C`. -/
theorem rank_highDofPerturbMatrix_eq_card_of_injective
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) (hC : Function.Injective C.mulVec) :
    (highDofPerturbMatrix H A C D).rank = Fintype.card m₁ := by
  rw [highDofPerturbMatrix_def,
    rank_cfc_sqrt_inv_congr_eq_of_injective hH (posDef_highDofPrecond C hH hD) hC,
    rank_schurProjHessian_eq_card hH hA]

/-- **Spectral clustering of `lowDofPrecond`** (``). -/
theorem thm_lowDofPrecond_spectrum {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_lowDofPrecond hD).inv
    let hX := (posSemidef_lowDofPerturbMatrix C hH hA hD).isHermitian
    Multiset.map hM.isHermitian.eigenvalues Finset.univ.val =
      Multiset.map (1 + ·) (Multiset.map hX.eigenvalues Finset.univ.val) ∧
    (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i ≠ 1).card ≤
      degreesOfFreedom n m₁ ∧
    Fintype.card m₂ - degreesOfFreedom n m₁ ≤
      (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i = 1).card := by
  intro hKF hM hX; have hMX := pcgPrecondMatrix_lowDofPrecond_eq_one_add C hH hA hD
  have hrank : ((ineqReducedMatrix H A C D).pcgPrecondMatrix (lowDofPrecond D)⁻¹ - 1).rank ≤
      degreesOfFreedom n m₁ := by
    rw [hMX, add_sub_cancel_left]; exact rank_lowDofPerturbMatrix_le_dof C D hH hA
  obtain ⟨hge, hle⟩ := hM.isHermitian.card_eigenvalues_eq_one_ge_of_rank_sub_one_le hrank
  exact ⟨(multiset_eigenvalues_congr hMX hM.isHermitian
    (Matrix.isHermitian_one.add hX)).trans hX.multiset_eigenvalues_one_add, hle, hge⟩

/-- Diagonal specialization of `thm_lowDofPrecond_spectrum` (``). -/
theorem thm_lowDofPrecond_spectrum_diagonal {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {d : m₂ → ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hd : ∀ i : m₂, 0 < d i) :
    let hD := Matrix.PosDef.diagonal hd; let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_lowDofPrecond hD).inv
    let hX := (posSemidef_lowDofPerturbMatrix C hH hA hD).isHermitian
    Multiset.map hM.isHermitian.eigenvalues Finset.univ.val =
      Multiset.map (1 + ·) (Multiset.map hX.eigenvalues Finset.univ.val) ∧
    (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i ≠ 1).card ≤
      degreesOfFreedom n m₁ ∧
    Fintype.card m₂ - degreesOfFreedom n m₁ ≤
      (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i = 1).card :=
  thm_lowDofPrecond_spectrum C hH hA (Matrix.PosDef.diagonal hd)

/-- Exact unit multiplicity for `lowDofPrecond` under injective `C` (``). -/
theorem thm_lowDofPrecond_unit_multiplicity_eq_of_injective
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) (hC : Function.Injective C.mulVec) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_lowDofPrecond hD).inv
    (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i = 1).card =
      Fintype.card m₂ - degreesOfFreedom n m₁ := by
  intro hKF hM; have h1 := hM.isHermitian.card_eigenvalues_eq_sub_rank_sub_smul 1
  simp only [RCLike.ofReal_one, one_smul] at h1
  rw [h1, pcgPrecondMatrix_lowDofPrecond_eq_one_add C hH hA hD, add_sub_cancel_left,
    rank_lowDofPerturbMatrix_eq_dof_of_injective hH hA hD hC]

/-- Distinct eigenvalue count of `P_L⁻¹/² K_F P_L⁻¹/²` is at most `n_d + 1` (``). -/
theorem distinctEigenvalueCount_lowDofPrecond_le {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hD : D.PosDef) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_lowDofPrecond hD).inv
    hM.isHermitian.distinctEigenvalueCount ≤ degreesOfFreedom n m₁ + 1 := by
  intro hKF hM; have hle := hM.isHermitian.distinctEigenvalueCount_le_rank_sub_smul_add_one 1
  simp only [RCLike.ofReal_one, one_smul] at hle
  have hrank : ((ineqReducedMatrix H A C D).pcgPrecondMatrix (lowDofPrecond D)⁻¹ - 1).rank ≤
      degreesOfFreedom n m₁ := by
    rw [pcgPrecondMatrix_lowDofPrecond_eq_one_add C hH hA hD, add_sub_cancel_left]
    exact rank_lowDofPerturbMatrix_le_dof C D hH hA
  exact hle.trans (Nat.add_le_add_right hrank 1)

/-- Minimal-polynomial degree `(minpoly ℝ (P_L⁻¹ * K_F)).natDegree ≤ n_d + 1` (``).
-/
theorem natDegree_minpoly_leftPrecond_lowDofPrecond_le {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hD : D.PosDef) :
    (minpoly ℝ ((lowDofPrecond D)⁻¹ * ineqReducedMatrix H A C D)).natDegree ≤
      degreesOfFreedom n m₁ + 1 := by
  have hM := Matrix.posDef_pcgPrecondMatrix (posDef_ineqReducedMatrix C hH hA hD)
    (posDef_lowDofPrecond hD).inv
  rw [Matrix.minpoly_leftPrecond_eq_pcgPrecondMatrix (posDef_lowDofPrecond hD),
    hM.isHermitian.natDegree_minpoly_eq_distinctEigenvalueCount]
  exact distinctEigenvalueCount_lowDofPrecond_le C hH hA hD

/-- **Exact PCG convergence for `lowDofPrecond`** in `≤ n_d + 1` steps (``). -/
theorem cor_pcg_lowDofPrecond_converges {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hD : D.PosDef) (b x₀ : EuclideanSpace ℝ m₂) {k : ℕ} (hk : degreesOfFreedom n m₁ + 1 ≤ k) :
    (ineqReducedMatrix H A C D).pcgIterate (lowDofPrecond D)⁻¹ b x₀ k =
      (ineqReducedMatrix H A C D)⁻¹.toEuclideanLin b :=
  Matrix.pcgIterate_eq_of_natDegree_minpoly_leftPrecond_le
    (posDef_ineqReducedMatrix C hH hA hD) (posDef_lowDofPrecond hD) b x₀
    ((natDegree_minpoly_leftPrecond_lowDofPrecond_le C hH hA hD).trans hk)

/-- **Spectral clustering of `highDofPrecond`** (``). -/
theorem thm_highDofPrecond_spectrum {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_highDofPrecond C hH hD).inv
    let hY := (posSemidef_highDofPerturbMatrix C hH hA hD).isHermitian
    Multiset.map hM.isHermitian.eigenvalues Finset.univ.val =
      Multiset.map (1 - ·) (Multiset.map hY.eigenvalues Finset.univ.val) ∧
    (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i ≠ 1).card ≤ Fintype.card m₁ ∧
    Fintype.card m₂ - Fintype.card m₁ ≤
      (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i = 1).card := by
  intro hKF hM hY; have hMY := pcgPrecondMatrix_highDofPrecond_eq_one_sub C hH hA hD
  have hrank : ((ineqReducedMatrix H A C D).pcgPrecondMatrix (highDofPrecond H C D)⁻¹ - 1).rank ≤
      Fintype.card m₁ := by
    rw [hMY, sub_right_comm, sub_self, zero_sub, rank_neg_eq]
    exact rank_highDofPerturbMatrix_le_card H A C D
  obtain ⟨hge, hle⟩ := hM.isHermitian.card_eigenvalues_eq_one_ge_of_rank_sub_one_le hrank
  exact ⟨(multiset_eigenvalues_congr hMY hM.isHermitian
    (Matrix.isHermitian_one.sub hY)).trans hY.multiset_eigenvalues_one_sub, hle, hge⟩

/-- Diagonal specialization of `thm_highDofPrecond_spectrum` (``). -/
theorem thm_highDofPrecond_spectrum_diagonal {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {d : m₂ → ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hd : ∀ i : m₂, 0 < d i) :
    let hD := Matrix.PosDef.diagonal hd; let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_highDofPrecond C hH hD).inv
    let hY := (posSemidef_highDofPerturbMatrix C hH hA hD).isHermitian
    Multiset.map hM.isHermitian.eigenvalues Finset.univ.val =
      Multiset.map (1 - ·) (Multiset.map hY.eigenvalues Finset.univ.val) ∧
    (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i ≠ 1).card ≤ Fintype.card m₁ ∧
    Fintype.card m₂ - Fintype.card m₁ ≤
      (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i = 1).card :=
  thm_highDofPrecond_spectrum C hH hA (Matrix.PosDef.diagonal hd)

/-- Exact unit multiplicity for `highDofPrecond` under injective `C` (``). -/
theorem thm_highDofPrecond_unit_multiplicity_eq_of_injective
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} {C : Matrix m₂ n ℝ} {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) (hC : Function.Injective C.mulVec) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_highDofPrecond C hH hD).inv
    (Finset.univ.filter fun i : m₂ ↦ hM.isHermitian.eigenvalues i = 1).card =
      Fintype.card m₂ - Fintype.card m₁ := by
  intro hKF hM; have h1 := hM.isHermitian.card_eigenvalues_eq_sub_rank_sub_smul 1
  simp only [RCLike.ofReal_one, one_smul] at h1
  rw [h1, pcgPrecondMatrix_highDofPrecond_eq_one_sub C hH hA hD, sub_right_comm, sub_self,
    zero_sub, rank_neg_eq, rank_highDofPerturbMatrix_eq_card_of_injective hH hA hD hC]

/-- Distinct eigenvalue count of `P_H⁻¹/² K_F P_H⁻¹/²` is at most `|m₁| + 1` (``). -/
theorem distinctEigenvalueCount_highDofPrecond_le {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hD : D.PosDef) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_highDofPrecond C hH hD).inv
    hM.isHermitian.distinctEigenvalueCount ≤ Fintype.card m₁ + 1 := by
  intro hKF hM; have hle := hM.isHermitian.distinctEigenvalueCount_le_rank_sub_smul_add_one 1
  simp only [RCLike.ofReal_one, one_smul] at hle
  have hrank : ((ineqReducedMatrix H A C D).pcgPrecondMatrix (highDofPrecond H C D)⁻¹ - 1).rank ≤
      Fintype.card m₁ := by
    rw [pcgPrecondMatrix_highDofPrecond_eq_one_sub C hH hA hD, sub_right_comm, sub_self,
      zero_sub, rank_neg_eq]
    exact rank_highDofPerturbMatrix_le_card H A C D
  exact hle.trans (Nat.add_le_add_right hrank 1)

/-- Minimal-polynomial degree `(minpoly ℝ (P_H⁻¹ * K_F)).natDegree ≤ |m₁| + 1` (``).
-/
theorem natDegree_minpoly_leftPrecond_highDofPrecond_le {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hD : D.PosDef) :
    (minpoly ℝ ((highDofPrecond H C D)⁻¹ * ineqReducedMatrix H A C D)).natDegree ≤
      Fintype.card m₁ + 1 := by
  have hM := Matrix.posDef_pcgPrecondMatrix (posDef_ineqReducedMatrix C hH hA hD)
    (posDef_highDofPrecond C hH hD).inv
  rw [Matrix.minpoly_leftPrecond_eq_pcgPrecondMatrix (posDef_highDofPrecond C hH hD),
    hM.isHermitian.natDegree_minpoly_eq_distinctEigenvalueCount]
  exact distinctEigenvalueCount_highDofPrecond_le C hH hA hD

/-- **Exact PCG convergence for `highDofPrecond`** in `≤ |m₁| + 1` steps (``). -/
theorem cor_pcg_highDofPrecond_converges {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hD : D.PosDef) (b x₀ : EuclideanSpace ℝ m₂) {k : ℕ} (hk : Fintype.card m₁ + 1 ≤ k) :
    (ineqReducedMatrix H A C D).pcgIterate (highDofPrecond H C D)⁻¹ b x₀ k =
      (ineqReducedMatrix H A C D)⁻¹.toEuclideanLin b :=
  Matrix.pcgIterate_eq_of_natDegree_minpoly_leftPrecond_le
    (posDef_ineqReducedMatrix C hH hA hD) (posDef_highDofPrecond C hH hD) b x₀
    ((natDegree_minpoly_leftPrecond_highDofPrecond_le C hH hA hD).trans hk)

/-- Spectral condition-number bound `κ₂(P_L⁻¹/² K_F P_L⁻¹/²) ≤ 1 + λ_max(X)` on `[Nonempty m₂]`. -/
theorem spectralCond_lowDofPrecond_le [Nonempty m₂] {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ}
    (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ} (hH : H.PosDef) (hA : A.HasFullRowRank)
    (hD : D.PosDef) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_lowDofPrecond hD).inv
    hM.spectralCond ≤
      1 + (posSemidef_lowDofPerturbMatrix C hH hA hD).isHermitian.isSymm.maxEigenvalue := by
  intro hKF hM; have hX := posSemidef_lowDofPerturbMatrix C hH hA hD
  rw [spectralCond_congr_eq (pcgPrecondMatrix_lowDofPrecond_eq_one_add C hH hA hD)
    hM hX.posDef_one_add]
  exact hX.spectralCond_one_add_le

/-- Optimal conditioning `κ₂(P_L⁻¹/² K_F P_L⁻¹/²) = 1` when `|m₁| = |n|`. -/
theorem spectralCond_lowDofPrecond_eq_one_of_card_eq [Nonempty m₂]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef)
    (hcard : Fintype.card m₁ = Fintype.card n) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_lowDofPrecond hD).inv
    hM.spectralCond = 1 := by
  intro hKF hM; refine spectralCond_eq_one_of_eq_one hM ?_
  rw [Matrix.pcgPrecondMatrix_def, ineqReducedMatrix_eq_lowDofPrecond_of_card_eq C D hH hA hcard]
  exact cfc_sqrt_inv_mul_self_mul_cfc_sqrt_inv (posDef_lowDofPrecond hD)

/-- Optimal conditioning `κ₂(P_H⁻¹/² K_F P_H⁻¹/²) = 1` when `[IsEmpty m₁]`. -/
theorem spectralCond_highDofPrecond_eq_one_of_isEmpty [IsEmpty m₁] [Nonempty m₂]
    {H : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ) {D : Matrix m₂ m₂ ℝ}
    (hH : H.PosDef) (hA : A.HasFullRowRank) (hD : D.PosDef) :
    let hKF := posDef_ineqReducedMatrix C hH hA hD
    let hM := Matrix.posDef_pcgPrecondMatrix hKF (posDef_highDofPrecond C hH hD).inv
    hM.spectralCond = 1 := by
  intro hKF hM; refine spectralCond_eq_one_of_eq_one hM ?_
  rw [Matrix.pcgPrecondMatrix_def, ineqReducedMatrix_eq_highDofPrecond_of_isEmpty A C D hH]
  exact cfc_sqrt_inv_mul_self_mul_cfc_sqrt_inv (posDef_highDofPrecond C hH hD)

omit [Fintype m₂] [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂] in
/-- Tightness of `n_d + 1` relative to the Figure 1 curve `min |n| (2 * n_d) + 1`
(``). -/
theorem lowDof_cg_bound_le_violin_plot_bound {A : Matrix m₁ n ℝ} (hA : A.HasFullRowRank) :
    degreesOfFreedom n m₁ + 1 ≤ min (Fintype.card n) (2 * degreesOfFreedom n m₁) + 1 := by
  have hsum : degreesOfFreedom n m₁ + Fintype.card m₁ = Fintype.card n := by
    rw [degreesOfFreedom_def]; exact Nat.sub_add_cancel (card_le_of_hasFullRowRank hA)
  exact Nat.add_le_add_right
    (le_min (Nat.le.intro hsum) (Nat.le_mul_of_pos_left _ two_pos)) 1

/-- Reduced nullspace generalized eigenproblem for non-unit eigenvalues of `P_CP`
(`other-preconditioners.tex:39`). -/
theorem ipmConstraintPrecond_nonunit_eigenpair_iff_nullspace {k : Type*} [Fintype k]
    (H : Matrix n n ℝ) {E : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) {Z : Matrix n k ℝ}
    (hP : IsUnit (ipmConstraintPrecond E A)) (hZ_inj : Function.Injective Z.mulVec)
    (hZ_range : LinearMap.range Z.mulVecLin = LinearMap.ker A.mulVecLin) {μ : ℝ} (hμ : μ ≠ 1) :
    (∃ v : n ⊕ m₁ → ℝ, v ≠ 0 ∧
      ((ipmConstraintPrecond E A)⁻¹ *
        Matrix.fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0) *ᵥ v = μ • v) ↔
      ∃ w : k → ℝ, w ≠ 0 ∧
        (Zᵀ * ipmAugPosBlock H C D * Z) *ᵥ w = μ • ((Zᵀ * E * Z) *ᵥ w) := by
  rw [ipmConstraintPrecond_def] at hP ⊢
  exact Matrix.constraintPrecond_nonunit_eigenpair_iff_nullspace_genEigenpair hP hZ_inj hZ_range hμ

/-- Table 1 (``, row 3) bound on non-unit characteristic roots of `P_CP`. -/
theorem ipmConstraintPrecond_nonunit_roots_le_dof
    (H : Matrix n n ℝ) {E : Matrix n n ℝ} {A : Matrix m₁ n ℝ} (C : Matrix m₂ n ℝ)
    (D : Matrix m₂ m₂ ℝ) (hP : IsUnit (ipmConstraintPrecond E A)) (hA : A.HasFullRowRank) :
    Fintype.card (n ⊕ m₁) -
      ((ipmConstraintPrecond E A)⁻¹ *
        Matrix.fromBlocks (ipmAugPosBlock H C D) Aᵀ A 0).charpoly.rootMultiplicity 1 ≤
      degreesOfFreedom n m₁ := by
  have hrm := two_mul_card_le_rootMultiplicity_one_ipmConstraintPrecond H C D hP hA
  have hle := card_le_of_hasFullRowRank hA
  rw [Fintype.card_sum, degreesOfFreedom_def]; omega

end SpectralAndPCGTermination

/-! ### 4. Source-Discrepancy Counterexamples and Sharp IPM Witness -/

section ErrataAndWitnesses

private def firstRowFin (p : ℕ) : Matrix (Fin 1) (Fin (p + 1)) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private lemma hasFullRowRank_firstRowFin {p : ℕ} : (firstRowFin p).HasFullRowRank :=
  Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0,
      by ext i; fin_cases i; simp [firstRowFin, mulVec, dotProduct]⟩

private lemma ipmDiagMatrix_ones_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ipmDiagMatrix (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
  rw [ipmDiagMatrix_eq_diagonal (fun _ ↦ one_ne_zero)]
  convert Matrix.diagonal_one with i; simp

private lemma inv_diagonal_fin3 {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (Matrix.diagonal ![a, b, c])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹, c⁻¹] :=
  Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb,
        mul_inv_cancel₀ hc]

private lemma schurProjHessian_diag_firstRowFin2 (d₁ d₂ : ℝ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    Matrix.schurProjHessian (Matrix.diagonal ![1, d₁, d₂]) (firstRowFin 2) =
      Matrix.diagonal ![1, 0, 0] := by
  have hAHA : firstRowFin 2 * (Matrix.diagonal ![1, d₁, d₂])⁻¹ * (firstRowFin 2)ᵀ = 1 := by
    rw [inv_diagonal_fin3 one_ne_zero hd₁ hd₂]
    ext i j; fin_cases i; fin_cases j; simp [firstRowFin, Matrix.mul_apply]
  rw [Matrix.schurProjHessian_def, hAHA, inv_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [firstRowFin, Matrix.mul_apply]

private lemma card_unit_eigs_pcg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : P.PosDef) :
    (Finset.univ.filter fun i : ι ↦
      (Matrix.posDef_pcgPrecondMatrix hA hP.inv).isHermitian.eigenvalues i = 1).card =
        Fintype.card ι - (A - P).rank := by
  have h1 := (Matrix.posDef_pcgPrecondMatrix hA
    hP.inv).isHermitian.card_eigenvalues_eq_sub_rank_sub_smul 1
  simp only [RCLike.ofReal_one, one_smul] at h1
  rw [h1, Matrix.rank_pcgPrecondMatrix_inv_sub_one_eq_rank_sub hP]

/-- Counterexample for `spectral-analysis.tex:92,161`: with `d = ![-1, 1]` (`∀ i, d i ≠ 0`),
`lowDofPrecond (diagonal d)` is not PSD and `highDofPrecond H C (diagonal d)` is singular. -/
theorem exists_thm_nonzero_diag_counterexample :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      H.PosDef ∧ A.HasFullRowRank ∧ (∀ i, d i ≠ 0) ∧
      ¬ (lowDofPrecond (Matrix.diagonal d)).PosSemidef ∧
      ¬ IsUnit (highDofPrecond H C (Matrix.diagonal d)) := by
  let d : Fin 2 → ℝ := ![-1, 1]
  refine ⟨1, firstRowFin 1, 1, d, Matrix.PosDef.one, hasFullRowRank_firstRowFin,
    fun i ↦ by fin_cases i <;> norm_num [d], ?_, ?_⟩
  · intro hpsd; have hnn := hpsd.dotProduct_mulVec_nonneg (![1, 0] : Fin 2 → ℝ)
    rw [lowDofPrecond_def] at hnn; simp [d, mulVec, dotProduct] at hnn; linarith
  · intro hunit
    have hzero : highDofPrecond (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.diagonal d) *ᵥ (![1, 0] : Fin 2 → ℝ) = 0 := by
      rw [highDofPrecond_one, inv_one]; ext i; fin_cases i <;> simp [d, mulVec, dotProduct]
    have hinj := Matrix.mulVec_injective_of_isUnit hunit (hzero.trans (Matrix.mulVec_zero _).symm)
    have h0 := congrFun hinj 0; norm_num at h0

/-- Counterexample for `spectral-analysis.tex:106,178`: on `Fin 3` / `Fin 1` / `Fin 3` IPM data
with nonzero rank-deficient `C = diagonal ![0, 1, 0]`, unit multiplicity is `2 > 1` for `P_L` and
`3 > 2` for `P_H`. -/
theorem exists_thm_rank_deficient_ineq_multiplicity_counterexample :
    ∃ (H : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 1) (Fin 3) ℝ)
      (C : Matrix (Fin 3) (Fin 3) ℝ) (s nu : Fin 3 → ℝ) (hH : H.PosDef) (hA : A.HasFullRowRank)
      (hs : ∀ i, 0 < s i) (hnu : ∀ i, 0 < nu i),
      let hD := posDef_ipmDiagMatrix hs hnu; let hKF := posDef_ineqReducedMatrix C hH hA hD
      let hML := Matrix.posDef_pcgPrecondMatrix hKF (posDef_lowDofPrecond hD).inv
      let hMH := Matrix.posDef_pcgPrecondMatrix hKF (posDef_highDofPrecond C hH hD).inv
      C ≠ 0 ∧
      Fintype.card (Fin 3) - degreesOfFreedom (Fin 3) (Fin 1) <
        (Finset.univ.filter fun i : Fin 3 ↦ hML.isHermitian.eigenvalues i = 1).card ∧
      Fintype.card (Fin 3) - Fintype.card (Fin 1) <
        (Finset.univ.filter fun i : Fin 3 ↦ hMH.isHermitian.eigenvalues i = 1).card := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := 1
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 0]
  let s : Fin 3 → ℝ := fun _ ↦ 1; let nu : Fin 3 → ℝ := fun _ ↦ 1
  have hH : H.PosDef := Matrix.PosDef.one
  have hA : (firstRowFin 2).HasFullRowRank := hasFullRowRank_firstRowFin
  have hs : ∀ i, 0 < s i := fun _ ↦ one_pos; have hnu : ∀ i, 0 < nu i := fun _ ↦ one_pos
  have hD : (ipmDiagMatrix s nu).PosDef := posDef_ipmDiagMatrix hs hnu
  have hC_ne : C ≠ 0 := fun h ↦ by have h11 := congrFun (congrFun h 1) 1; simp [C] at h11
  have hH_diag : H = Matrix.diagonal ![1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hschur : Matrix.schurProjHessian H (firstRowFin 2) = Matrix.diagonal ![1, 0, 0] := by
    rw [hH_diag]; exact schurProjHessian_diag_firstRowFin2 1 1 one_ne_zero one_ne_zero
  have hdiff_L : ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu) -
      lowDofPrecond (ipmDiagMatrix s nu) = Matrix.diagonal ![0, 1, 0] := by
    rw [ineqReducedMatrix_sub_lowDofPrecond_eq C _ hH hA, hschur, show H = 1 from rfl, inv_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_three]
  have hrank_L : (ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu) -
      lowDofPrecond (ipmDiagMatrix s nu)).rank = 1 := by
    rw [hdiff_L, Matrix.rank_diagonal, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) i ≠ 0) =
        {1} := by ext i; fin_cases i <;> simp
    rw [hfilt, Finset.card_singleton]
  have hdiff_H : ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu) -
      highDofPrecond H C (ipmDiagMatrix s nu) = 0 := by
    rw [ineqReducedMatrix_eq_highDofPrecond_sub C _ hH hA, hschur, show H = 1 from rfl, inv_one,
      sub_sub_cancel_left]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  refine ⟨H, firstRowFin 2, C, s, nu, hH, hA, hs, hnu, hC_ne, ?_, ?_⟩
  · rw [card_unit_eigs_pcg_eq (posDef_ineqReducedMatrix C hH hA hD) (posDef_lowDofPrecond hD),
      hrank_L, degreesOfFreedom_def]; simp
  · rw [card_unit_eigs_pcg_eq (posDef_ineqReducedMatrix C hH hA hD)
      (posDef_highDofPrecond C hH hD), hdiff_H, Matrix.rank_zero]; simp

/-- Joint intended-domain witness on `Fin 3` / `Fin 1` / `Fin 3` (`H = diagonal ![1, 2, 4]`,
`A = [1, 0, 0]`, `C = 1`, `s = 1`, `nu = 1`, `b = (1, 1, 1)`): full-column-rank `C` gives exact
unit multiplicities `1` (`P_L`) and `2` (`P_H`), strict PCG inexactness at steps `2` and `1`, and
exact PCG convergence at steps `3` (`n_d + 1`) and `2` (`|m₁| + 1`). -/
theorem exists_ipm_spectral_pcg_witness_fin3 :
    ∃ (H : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 1) (Fin 3) ℝ)
      (C : Matrix (Fin 3) (Fin 3) ℝ) (s nu : Fin 3 → ℝ) (b : EuclideanSpace ℝ (Fin 3))
      (hH : H.PosDef) (hA : A.HasFullRowRank) (hs : ∀ i, 0 < s i) (hnu : ∀ i, 0 < nu i),
      let D := ipmDiagMatrix s nu; let KF := ineqReducedMatrix H A C D
      let hD := posDef_ipmDiagMatrix hs hnu; let hKF := posDef_ineqReducedMatrix C hH hA hD
      let hML := Matrix.posDef_pcgPrecondMatrix hKF (posDef_lowDofPrecond hD).inv
      let hMH := Matrix.posDef_pcgPrecondMatrix hKF (posDef_highDofPrecond C hH hD).inv
      Function.Injective C.mulVec ∧
      (Finset.univ.filter fun i : Fin 3 ↦ hML.isHermitian.eigenvalues i = 1).card = 1 ∧
      (Finset.univ.filter fun i : Fin 3 ↦ hMH.isHermitian.eigenvalues i = 1).card = 2 ∧
      KF.pcgIterate (lowDofPrecond D)⁻¹ b 0 2 ≠ KF⁻¹.toEuclideanLin b ∧
      KF.pcgIterate (lowDofPrecond D)⁻¹ b 0 3 = KF⁻¹.toEuclideanLin b ∧
      KF.pcgIterate (highDofPrecond H C D)⁻¹ b 0 1 ≠ KF⁻¹.toEuclideanLin b ∧
      KF.pcgIterate (highDofPrecond H C D)⁻¹ b 0 2 = KF⁻¹.toEuclideanLin b := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 4]
  let C : Matrix (Fin 3) (Fin 3) ℝ := 1
  let s : Fin 3 → ℝ := fun _ ↦ 1; let nu : Fin 3 → ℝ := fun _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA : (firstRowFin 2).HasFullRowRank := hasFullRowRank_firstRowFin
  have hs : ∀ i, 0 < s i := fun _ ↦ one_pos; have hnu : ∀ i, 0 < nu i := fun _ ↦ one_pos
  have hD : (ipmDiagMatrix s nu).PosDef := posDef_ipmDiagMatrix hs hnu
  have hC : Function.Injective C.mulVec := fun u v huv ↦ by simpa [C] using huv
  have hD_eq : ipmDiagMatrix s nu = 1 := ipmDiagMatrix_ones_eq_one
  have hHinv' : H⁻¹ = Matrix.diagonal ![(1 : ℝ)⁻¹, (2 : ℝ)⁻¹, (4 : ℝ)⁻¹] :=
    inv_diagonal_fin3 one_ne_zero two_ne_zero (by norm_num)
  have hschur : Matrix.schurProjHessian H (firstRowFin 2) = Matrix.diagonal ![1, 0, 0] :=
    schurProjHessian_diag_firstRowFin2 2 4 two_ne_zero (by norm_num)
  have hKF_eq : ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu) =
      Matrix.diagonal ![1, (3 / 2 : ℝ), 5 / 4] := by
    rw [ineqReducedMatrix_eq_add_schurProj C _ hH hA, hD_eq, hHinv', hschur]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, C] <;> norm_num
  have hKFinv : (ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu))⁻¹ =
      Matrix.diagonal ![1⁻¹, (3 / 2 : ℝ)⁻¹, (5 / 4 : ℝ)⁻¹] := by
    rw [hKF_eq]; exact inv_diagonal_fin3 one_ne_zero (by norm_num) (by norm_num)
  have hPHinv : (highDofPrecond H C (ipmDiagMatrix s nu))⁻¹ =
      Matrix.diagonal ![(2 : ℝ)⁻¹, (3 / 2 : ℝ)⁻¹, (5 / 4 : ℝ)⁻¹] := by
    have hPH : highDofPrecond H C (ipmDiagMatrix s nu) =
        Matrix.diagonal ![2, (3 / 2 : ℝ), 5 / 4] := by
      rw [show C = 1 from rfl, highDofPrecond_one, hD_eq, hHinv']
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hPH]; exact inv_diagonal_fin3 two_ne_zero (by norm_num) (by norm_num)
  have hPL_ne2 : (ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu)).pcgIterate
      (lowDofPrecond (ipmDiagMatrix s nu))⁻¹ b 0 2 ≠
        (ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu))⁻¹.toEuclideanLin b := by
    intro heq
    have hmem := Matrix.pcgIterate_sub_mem_krylovSubspace_leftPrecond
      (posDef_ineqReducedMatrix C hH hA hD) (posDef_lowDofPrecond hD) b 0 2
    rw [heq, sub_zero, map_zero, sub_zero, Module.End.krylovSubspace_def] at hmem
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -1, 2]
    have horth : ⟪u,
        (ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu))⁻¹.toEuclideanLin b⟫_ℝ = 0 := by
      refine Submodule.span_induction (p := fun x _ ↦ ⟪u, x⟫_ℝ = 0) ?_
        (inner_zero_right u) (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun r _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hmem
      rintro y ⟨j, hj, rfl⟩; rw [Set.mem_Iio] at hj
      have hPL1 : (lowDofPrecond (ipmDiagMatrix s nu))⁻¹ = 1 := by
        rw [lowDofPrecond_def, hD_eq, inv_one]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [hPL1, hKF_eq, u, b, toEuclideanLin, mulVec_diagonal,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;> norm_num
    rw [hKFinv] at horth
    simp [u, b, toEuclideanLin, mulVec_diagonal, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three] at horth; norm_num at horth
  have hPH_ne1 : (ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu)).pcgIterate
      (highDofPrecond H C (ipmDiagMatrix s nu))⁻¹ b 0 1 ≠
        (ineqReducedMatrix H (firstRowFin 2) C (ipmDiagMatrix s nu))⁻¹.toEuclideanLin b := by
    intro heq
    have hmem := Matrix.pcgIterate_sub_mem_krylovSubspace_leftPrecond
      (posDef_ineqReducedMatrix C hH hA hD) (posDef_highDofPrecond C hH hD) b 0 1
    rw [heq, sub_zero, map_zero, sub_zero, Module.End.krylovSubspace_one,
      Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc0 := congrFun (congrArg WithLp.ofLp hc) 0
    have hc1 := congrFun (congrArg WithLp.ofLp hc) 1
    simp only [hPHinv, hKFinv, b, toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mulVec_diagonal, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hc0 hc1
    norm_num at hc0 hc1; linarith
  exact ⟨H, firstRowFin 2, C, s, nu, b, hH, hA, hs, hnu, hC,
    by simpa [degreesOfFreedom_def] using
      thm_lowDofPrecond_unit_multiplicity_eq_of_injective hH hA hD hC,
    by simpa using thm_highDofPrecond_unit_multiplicity_eq_of_injective hH hA hD hC,
    hPL_ne2, cor_pcg_lowDofPrecond_converges C hH hA hD b 0 (by simp [degreesOfFreedom_def]),
    hPH_ne1, cor_pcg_highDofPrecond_converges C hH hA hD b 0 (by simp)⟩

end ErrataAndWitnesses

end Papers.arxiv_2104_12916
