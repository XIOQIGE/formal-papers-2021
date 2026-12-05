/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagi Buchatsky and Eran Treister, "Full
   waveform inversion using extended and simultaneous sources", arXiv:2102.06014 (v2),
   https://arxiv.org/abs/2102.06014. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06014.Helmholtz
public import Papers.arxiv_2102_06014.RegularizationAndCosts

/-!
# Robust FWI with Low-Rank and Sparse Extended Sources

Formalizes the low-rank and sparse extended-sources formulation (``) of
Sagi Buchatsky and Eran Treister, *Full waveform inversion using extended and simultaneous sources*
(`arXiv:2102.06014v2`), including
the low-rank sparse extended-source objective, the transfer/residual decomposition, closed-form
global optimality for `Z₂` (with the repaired `β₂ / 2` shift), LASSO minimizer existence for `Z₁`,
repaired complex Kronecker vectorization and adjoint identities, alternating minimization (ALM)
descent, and concrete witnesses plus formalization-note counterexamples. (The IRLS smooth
surrogate and preconditioned CG normal equations for `` are formalized in
`Papers.arxiv_2102_06014.IRLS`.)

## Main declarations

1. **Objective, reductions, transfer/residual form, and rank bounds** (`Papers.arxiv_2102_06014`):
   `phiLowRankExtSrc`, `phiLowRankExtSrc_eq_frobenius`, `phiLowRankExtSrc_eq_fwiMisfit`,
   `phiLowRankExtSrc_zero_left`, `phiLowRankExtSrc_zero_right`, `phiLowRankExtSrc_zero_zero`,
   `fwiTransfer`, `fwiResidual`, `phiLowRankExtSrc_eq_transfer_residual`, `rank_mul_le_min_card`,
   `rank_mul_le_card_nEs`, `rank_mul_le_card_N`, `rank_mul_lt_card_S`.
2. **Closed-form `Z₂` global optimality (`` repaired)**
   (`Papers.arxiv_2102_06014`):
   `z2NormalMat`, `z2Rhs`, `z2ExactOpt`, `z2NormalMat_isHermitian`, `z2NormalMat_posDef`,
   `isUnit_z2NormalMat`, `z2NormalMat_real_isSymm`, `phiLowRankExtSrc_sub_eq_z2`,
   `isGlobalMin_z2_iff_eq_z2ExactOpt`.
3. **`Z₁` LASSO subproblem and minimizer existence (``)**
   (`Papers.arxiv_2102_06014`):
   `problemZ1Obj`, `phiLowRankExtSrc_eq_problemZ1Obj_add`, `continuous_problemZ1Obj`,
   `tendsto_problemZ1Obj_cocompact`, `exists_isGlobalMin_problemZ1Obj`,
   `exists_isGlobalMin_phiLowRankExtSrc_z1`.
4. **Repaired Kronecker vectorization & adjoints (``,
   ``, L367)** (`Papers.arxiv_2102_06014`):
   `vec_z1Op`, `weightedMatNormSq_eq_weightedVecNormSq_vec`, `problemZ1Obj_eq_vec`,
   `conjTranspose_transpose_kronecker`, `z1AdjointOp_vec`, `frobeniusInner_z1Op_eq_z1Adjoint`,
   `isHermitian_one_kronecker`, `posSemidef_one_kronecker`.
5. **ALM cycle monotonicity and Armijo descent (``)**
   (`Papers.arxiv_2102_06014`):
   `alm_cycle_le`, `exists_alm_cycle_armijo`.
6. **Witnesses and formalization-note counterexamples** (`Papers.arxiv_2102_06014`):
   `eqSolutionZ2_literal_counterexample_fin_one`, `z2NormalMat_not_isSymm_witness`,
   `eqProblemZ1V2_literal_counterexample_fin_one`, `line367_literal_counterexample_fin_one`,
   `lowRankExtended_fin_two_witness`, `lowRankExtended_zero_beta_not_posDef_fin_two`.

## Source correspondence

* `main.tex` (``):
  - `` (L268–272): `phiLowRankExtSrc`, reductions, rank bounds.
  - `` (L283–301): `alm_cycle_le`, `exists_alm_cycle_armijo`.
  - ``, `` (L337–343): `fwiTransfer`, `fwiResidual`,
    `z2NormalMat`, `z2ExactOpt`, `phiLowRankExtSrc_sub_eq_z2`, `isGlobalMin_z2_iff_eq_z2ExactOpt`.
  - `` (L350–352): `problemZ1Obj`, `exists_isGlobalMin_problemZ1Obj`.
  - ``, ``, L367 (L354–368): `vec_z1Op`,
    `weightedMatNormSq_eq_weightedVecNormSq_vec`, `problemZ1Obj_eq_vec`, `z1AdjointOp_vec`,
    `frobeniusInner_z1Op_eq_z1Adjoint`.

## Formalization notes

* `` (L342) writes `+\,\beta_2 \bfI` instead of `+\,\frac{\beta_2}{2}\bfI`,
  inconsistent with the factor `\frac{\beta_2}{2}` in `` (L271);
  refuted on `1 × 1` in `eqSolutionZ2_literal_counterexample_fin_one` (`5 / 9 > 1 / 2`).
* Line 340 calls `z2NormalMat` "symmetric and positive definite", whereas over `\mathbb{C}` (L266)
  it is Hermitian (`Matrix.IsHermitian`) and positive definite (`Matrix.PosDef`), and symmetric
  (`Matrix.IsSymm`) only for real matrices (`z2NormalMat_real_isSymm`); refuted over `\mathbb{C}` by
  `z2NormalMat_not_isSymm_witness`.
* `` (L355) writes `(\bfZ_2^* \otimes \bfT_j)\vecsf(\bfZ_1)` instead of
  `(\bfZ_2^\top \otimes \bfT_j)\vecsf(\bfZ_1)` and writes the weight `\Sigma_j^{-1}` instead of
  `\bfI_{n_s} \otimes \Sigma_j^{-1}`; refuted by `eqProblemZ1V2_literal_counterexample_fin_one`.
* Line 367 writes `(\bfZ_2^* \otimes \bfT_j)^*\vecsf(\bfR) = (\bfZ_2 \otimes \bfT_j^*)\vecsf(\bfR) =
  \vecsf(\bfT_j^* \bfR \bfZ_2^*)`, conflating transpose and conjugate transpose over `\mathbb{C}`;
  repaired in `conjTranspose_transpose_kronecker` and `z1AdjointOp_vec`, and refuted on `1 × 1`
  complex data in `line367_literal_counterexample_fin_one`.
-/

public section

namespace Papers.arxiv_2102_06014

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ComplexOrder Kronecker Matrix

private lemma re_ofReal_mul_complex (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma continuous_finset_sum_local {X ι A : Type*} [TopologicalSpace X]
    [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A] (s : Finset ι) {f : ι → X → A}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Low-Rank Sparse Extended-Source Objective, Transfer/Residual Form, and Rank Bounds -/

section ObjectiveAndTransfer

variable {N M S F nEs : Type*} [Fintype N] [DecidableEq N]

section FullObjective
variable [Fintype M] [Fintype S] [Fintype F] [Fintype nEs] [DecidableEq nEs]

/-- Low-rank and sparse extended-source FWI objective (``):
`∑ j, ‖Pᵀ * H(m, ω j)⁻¹ * (Q + Z₁ * Z₂) - dObs j‖²_{SigmaInv j} + β₁ ‖Z₁‖₁ +
(β₂ / 2) ‖Z₂‖_F² + α R m`. -/
def phiLowRankExtSrc (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) : ℝ :=
  (∑ j : F, weightedMatNormSq (SigmaInv j)
    ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j)) +
    β₁ * complexEntryL1Norm Z₁ + (β₂ / 2) * weightedMatNormSq 1 Z₂ + α * R m

theorem phiLowRankExtSrc_def (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ =
      (∑ j : F, weightedMatNormSq (SigmaInv j)
        ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j)) +
        β₁ * complexEntryL1Norm Z₁ + (β₂ / 2) * weightedMatNormSq 1 Z₂ + α * R m := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm form of `phiLowRankExtSrc` replacing `weightedMatNormSq 1 Z₂` by `‖Z₂‖ ^ 2`. -/
theorem phiLowRankExtSrc_eq_frobenius (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ =
      (∑ j : F, weightedMatNormSq (SigmaInv j)
        ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j)) +
        β₁ * complexEntryL1Norm Z₁ + (β₂ / 2) * ‖Z₂‖ ^ 2 + α * R m := by
  rw [phiLowRankExtSrc_def, weightedMatNormSq_one_eq_frobenius]

omit [Fintype nEs] [DecidableEq nEs] in
private lemma misfit_mat_eq_fwiMisfit (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q Z : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (m : N → ℝ) :
    ∑ j : F, weightedMatNormSq (SigmaInv j)
        ((ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z) - dObs j) =
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col Z.col (fun s j ↦ (dObs j).col s)
        m := by
  rw [fwiMisfit_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightedMatNormSq_eq_sum_cols]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fwiMisfitTerm_def, fwiState_def]; congr 1; ext i
  simp only [Matrix.col_apply, Matrix.sub_apply, Pi.sub_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.add_apply]

/-- Exact columnwise bridge between `phiLowRankExtSrc` and `fwiMisfit` for general `(Z₁, Z₂)`. -/
theorem phiLowRankExtSrc_eq_fwiMisfit (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ =
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁ * Z₂).col
        (fun s j ↦ (dObs j).col s) m +
        β₁ * complexEntryL1Norm Z₁ + (β₂ / 2) * weightedMatNormSq 1 Z₂ + α * R m := by
  rw [phiLowRankExtSrc_def, misfit_mat_eq_fwiMisfit]

/-- Reduction of `phiLowRankExtSrc` at `Z₁ = 0`. -/
@[simp, grind =]
theorem phiLowRankExtSrc_zero_left (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₂ : Matrix nEs S ℂ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m 0 Z₂ =
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col 0
        (fun s j ↦ (dObs j).col s) m + (β₂ / 2) * weightedMatNormSq 1 Z₂ + α * R m := by
  rw [phiLowRankExtSrc_eq_fwiMisfit, Matrix.zero_mul]
  have hcol : (0 : Matrix N S ℂ).col = 0 := by ext s i; simp
  rw [hcol, complexEntryL1Norm_zero, mul_zero, add_zero]

/-- Reduction of `phiLowRankExtSrc` at `Z₂ = 0`. -/
@[simp, grind =]
theorem phiLowRankExtSrc_zero_right (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ 0 =
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col 0
        (fun s j ↦ (dObs j).col s) m + β₁ * complexEntryL1Norm Z₁ + α * R m := by
  rw [phiLowRankExtSrc_eq_fwiMisfit, Matrix.mul_zero]
  have hcol : (0 : Matrix N S ℂ).col = 0 := by ext s i; simp
  rw [hcol, weightedMatNormSq_zero (1 : Matrix nEs nEs ℂ), mul_zero, add_zero]

/-- Exact reduction of `phiLowRankExtSrc` at `Z₁ = 0, Z₂ = 0` to regularized reduced FWI. -/
theorem phiLowRankExtSrc_zero_zero (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m
        (0 : Matrix N nEs ℂ) (0 : Matrix nEs S ℂ) =
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col 0
        (fun s j ↦ (dObs j).col s) m + α * R m := by
  rw [phiLowRankExtSrc_zero_left, weightedMatNormSq_zero (1 : Matrix nEs nEs ℂ), mul_zero,
    add_zero]

end FullObjective

/-- Forward receiver-transfer operator `T = Pᵀ * H(m, ω)⁻¹` (``). -/
def fwiTransfer (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (m : N → ℝ) : Matrix M N ℂ :=
  (ofRealMat P)ᵀ * (helmholtzOp L ω m)⁻¹

theorem fwiTransfer_def (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (m : N → ℝ) :
    fwiTransfer L ω P m = (ofRealMat P)ᵀ * (helmholtzOp L ω m)⁻¹ := by rfl

/-- Action of `fwiTransfer` on a source vector reproduces `(ofRealMat P)ᵀ *ᵥ fwiState`. -/
theorem fwiTransfer_mulVec (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (m : N → ℝ)
    (src : N → ℂ) : fwiTransfer L ω P m *ᵥ src = (ofRealMat P)ᵀ *ᵥ fwiState L ω m src := by
  rw [fwiTransfer_def, fwiState_def, Matrix.mulVec_mulVec]

/-- Unextended data residual `R = D_obs - Pᵀ * H(m, ω)⁻¹ * Q` (``). -/
def fwiResidual (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (Q : Matrix N S ℂ)
    (dObs : Matrix M S ℂ) (m : N → ℝ) : Matrix M S ℂ :=
  dObs - fwiTransfer L ω P m * Q

theorem fwiResidual_def (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (Q : Matrix N S ℂ)
    (dObs : Matrix M S ℂ) (m : N → ℝ) :
    fwiResidual L ω P Q dObs m = dObs - fwiTransfer L ω P m * Q := by rfl

/-- Columnwise formula for `fwiResidual` in terms of `fwiState`. -/
theorem fwiResidual_col (L : Matrix N N ℂ) (ω : ℝ) (P : Matrix N M ℝ) (Q : Matrix N S ℂ)
    (dObs : Matrix M S ℂ) (m : N → ℝ) (s : S) :
    (fwiResidual L ω P Q dObs m).col s =
      dObs.col s - (ofRealMat P)ᵀ *ᵥ fwiState L ω m (Q.col s) := by
  rw [fwiResidual_def, ← fwiTransfer_mulVec]
  ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Transfer/residual decomposition of `phiLowRankExtSrc` (``). -/
theorem phiLowRankExtSrc_eq_transfer_residual [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq nEs] (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    (SigmaInv : F → Matrix M M ℂ) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (R : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α R m Z₁ Z₂ =
      (∑ j : F, weightedMatNormSq (SigmaInv j)
        (fwiTransfer L (ω j) P m * Z₁ * Z₂ - fwiResidual L (ω j) P Q (dObs j) m)) +
        β₁ * complexEntryL1Norm Z₁ + (β₂ / 2) * weightedMatNormSq 1 Z₂ + α * R m := by
  rw [phiLowRankExtSrc_def]; congr 3; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  calc (ofRealMat P)ᵀ * (helmholtzOp L (ω j) m)⁻¹ * (Q + Z₁ * Z₂) - dObs j
      = fwiTransfer L (ω j) P m * (Q + Z₁ * Z₂) - dObs j := rfl
    _ = fwiTransfer L (ω j) P m * Z₁ * Z₂ - (dObs j - fwiTransfer L (ω j) P m * Q) := by
        rw [Matrix.mul_add, Matrix.mul_assoc]; abel

omit [Fintype N] [DecidableEq N] in
/-- Low-rank factorization bound: `rank (Z₁ * Z₂) ≤ min |nEs| |S|`. -/
theorem rank_mul_le_min_card [Fintype nEs] [Fintype S]
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    (Z₁ * Z₂).rank ≤ min (Fintype.card nEs) (Fintype.card S) :=
  (Matrix.rank_mul_le Z₁ Z₂).trans
    (le_min ((min_le_left _ _).trans Z₁.rank_le_card_width)
      ((min_le_right _ _).trans Z₂.rank_le_card_width))

omit [Fintype N] [DecidableEq N] in
/-- Low-rank factorization bound: `rank (Z₁ * Z₂) ≤ |nEs|`. -/
theorem rank_mul_le_card_nEs [Fintype nEs] [Fintype S]
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) : (Z₁ * Z₂).rank ≤ Fintype.card nEs :=
  (rank_mul_le_min_card Z₁ Z₂).trans (min_le_left _ _)

omit [DecidableEq N] in
/-- Low-rank factorization bound: `rank (Z₁ * Z₂) ≤ |N|`. -/
theorem rank_mul_le_card_N [Fintype nEs] [Fintype S]
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) : (Z₁ * Z₂).rank ≤ Fintype.card N :=
  (Z₁ * Z₂).rank_le_card_height

omit [Fintype N] [DecidableEq N] in
/-- Strict rank deficiency `rank (Z₁ * Z₂) < |S|` whenever `|nEs| < |S|`. -/
theorem rank_mul_lt_card_S [Fintype nEs] [Fintype S]
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) (hlt : Fintype.card nEs < Fintype.card S) :
    (Z₁ * Z₂).rank < Fintype.card S :=
  (rank_mul_le_card_nEs Z₁ Z₂).trans_lt hlt

end ObjectiveAndTransfer

/-! ### 2. Exact `Z₂` Subproblem, Normal Matrix, and Closed-Form Global Optimality -/

section Z2Subproblem

variable {N M S F nEs : Type*} [Fintype M] [Fintype N] [Fintype F]

/-- Normal matrix `(∑ j, (T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)) + (β₂ / 2) • 1` for the exact
`Z₂` subproblem (repaired from `` which omitted `/ 2`). -/
def z2NormalMat [DecidableEq nEs] (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ)
    (β₂ : ℝ) (Z₁ : Matrix N nEs ℂ) : Matrix nEs nEs ℂ :=
  (∑ j : F, (T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)) + ((β₂ / 2 : ℝ) : ℂ) • 1

theorem z2NormalMat_def [DecidableEq nEs] (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ)
    (β₂ : ℝ) (Z₁ : Matrix N nEs ℂ) :
    z2NormalMat T SigmaInv β₂ Z₁ =
      (∑ j : F, (T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)) + ((β₂ / 2 : ℝ) : ℂ) • 1 := by rfl

@[simp, grind =]
theorem z2NormalMat_apply [DecidableEq nEs] (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ)
    (β₂ : ℝ) (Z₁ : Matrix N nEs ℂ) (a b : nEs) :
    z2NormalMat T SigmaInv β₂ Z₁ a b =
      (∑ j : F, ((T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)) a b) +
        (if a = b then ((β₂ / 2 : ℝ) : ℂ) else 0) := by
  by_cases hab : a = b <;> simp [z2NormalMat_def, Matrix.sum_apply, hab]

/-- Right-hand side `∑ j, (T j * Z₁)ᴴ * SigmaInv j * R j` of the `Z₂` normal equations. -/
def z2Rhs (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ)
    (Z₁ : Matrix N nEs ℂ) : Matrix nEs S ℂ :=
  ∑ j : F, (T j * Z₁)ᴴ * SigmaInv j * R j

theorem z2Rhs_def (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ)
    (Z₁ : Matrix N nEs ℂ) :
    z2Rhs T SigmaInv R Z₁ = ∑ j : F, (T j * Z₁)ᴴ * SigmaInv j * R j := by rfl

/-- Closed-form global minimizer `z2NormalMat⁻¹ * z2Rhs` for `Z₂` (repaired
``). -/
def z2ExactOpt [Fintype nEs] [DecidableEq nEs] (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ) (β₂ : ℝ) (Z₁ : Matrix N nEs ℂ) :
    Matrix nEs S ℂ :=
  (z2NormalMat T SigmaInv β₂ Z₁)⁻¹ * z2Rhs T SigmaInv R Z₁

theorem z2ExactOpt_def [Fintype nEs] [DecidableEq nEs] (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ) (β₂ : ℝ) (Z₁ : Matrix N nEs ℂ) :
    z2ExactOpt T SigmaInv R β₂ Z₁ =
      (z2NormalMat T SigmaInv β₂ Z₁)⁻¹ * z2Rhs T SigmaInv R Z₁ := by rfl

/-- Normal-equation identity `z2NormalMat * z2ExactOpt = z2Rhs` whenever `z2NormalMat` is a unit.
-/
theorem z2NormalMat_mul_z2ExactOpt [Fintype nEs] [DecidableEq nEs] (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ) (β₂ : ℝ) (Z₁ : Matrix N nEs ℂ)
    (hunit : IsUnit (z2NormalMat T SigmaInv β₂ Z₁)) :
    z2NormalMat T SigmaInv β₂ Z₁ * z2ExactOpt T SigmaInv R β₂ Z₁ = z2Rhs T SigmaInv R Z₁ := by
  rw [z2ExactOpt_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mul]

/-- Hermitian symmetry of `z2NormalMat` whenever each `SigmaInv j` is Hermitian. -/
theorem z2NormalMat_isHermitian [DecidableEq nEs] (T : F → Matrix M N ℂ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian) (β₂ : ℝ)
    (Z₁ : Matrix N nEs ℂ) : (z2NormalMat T SigmaInv β₂ Z₁).IsHermitian := by
  rw [z2NormalMat_def]
  refine Matrix.IsHermitian.add (isSelfAdjoint_sum Finset.univ fun j _ ↦
    Matrix.isHermitian_conjTranspose_mul_mul (T j * Z₁) (hS j)) ?_
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) Matrix.isHermitian_one

/-- Positive definiteness of `z2NormalMat` whenever each `SigmaInv j` is PSD and `0 < β₂`. -/
theorem z2NormalMat_posDef [Finite nEs] [DecidableEq nEs] (T : F → Matrix M N ℂ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef) {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (Z₁ : Matrix N nEs ℂ) : (z2NormalMat T SigmaInv β₂ Z₁).PosDef := by
  have := Fintype.ofFinite nEs; rw [z2NormalMat_def]
  have hsum : (∑ j : F, (T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun j _ ↦ (hS j).conjTranspose_mul_mul_same (T j * Z₁)
  have hscal : (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)).PosDef := by
    simpa only [← Complex.coe_smul] using
      (Matrix.PosDef.one (n := nEs) (R := ℂ)).smul (half_pos hβ₂)
  exact Matrix.PosDef.posSemidef_add hsum hscal

/-- Invertibility of `z2NormalMat` whenever each `SigmaInv j` is PSD and `0 < β₂`. -/
theorem isUnit_z2NormalMat [Fintype nEs] [DecidableEq nEs] (T : F → Matrix M N ℂ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef) {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (Z₁ : Matrix N nEs ℂ) : IsUnit (z2NormalMat T SigmaInv β₂ Z₁) :=
  (z2NormalMat_posDef T hS hβ₂ Z₁).isUnit

/-- Real specialization of `z2NormalMat` is `ofRealMat` of the real normal matrix. -/
theorem z2NormalMat_ofReal [DecidableEq nEs] (T₀ : F → Matrix M N ℝ)
    (SigmaInv₀ : F → Matrix M M ℝ) (β₂ : ℝ) (Z₁₀ : Matrix N nEs ℝ) :
    z2NormalMat (fun j ↦ ofRealMat (T₀ j)) (fun j ↦ ofRealMat (SigmaInv₀ j)) β₂
        (ofRealMat Z₁₀) =
      ofRealMat ((∑ j : F, (T₀ j * Z₁₀)ᵀ * SigmaInv₀ j * (T₀ j * Z₁₀)) + (β₂ / 2) • 1) := by
  ext a b
  simp only [z2NormalMat_apply, ofRealMat_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofRealMat_mul, conjTranspose_ofRealMat, ofRealMat_mul, ofRealMat_mul]
    simp [ofRealMat_apply]
  · split_ifs <;> simp

/-- Real symmetry of `z2NormalMat` for real-valued symmetric `SigmaInv₀`. -/
theorem z2NormalMat_real_isSymm [DecidableEq nEs] (T₀ : F → Matrix M N ℝ)
    {SigmaInv₀ : F → Matrix M M ℝ} (hS : ∀ j, (SigmaInv₀ j).IsSymm) (β₂ : ℝ)
    (Z₁₀ : Matrix N nEs ℝ) :
    (z2NormalMat (fun j ↦ ofRealMat (T₀ j)) (fun j ↦ ofRealMat (SigmaInv₀ j)) β₂
      (ofRealMat Z₁₀)).IsSymm := by
  have hHerm : ∀ j, (ofRealMat (SigmaInv₀ j)).IsHermitian := fun j ↦ by
    rw [Matrix.IsHermitian, conjTranspose_ofRealMat, (hS j).eq]
  have hH := z2NormalMat_isHermitian (fun j ↦ ofRealMat (T₀ j)) hHerm β₂ (ofRealMat Z₁₀)
  rw [z2NormalMat_ofReal] at hH ⊢
  rw [Matrix.IsSymm]; ext a b
  simpa [Matrix.conjTranspose_apply, Complex.star_def, ofRealMat_apply] using (hH.apply b a).symm

omit [Fintype N] in
private lemma weightedMatNormSq_sum_sub_quad_eq [Fintype nEs] [DecidableEq nEs] [Fintype S]
    (A : F → Matrix M nEs ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).IsHermitian) (R : F → Matrix M S ℂ) (β₂ : ℝ)
    {M₂ : Matrix nEs nEs ℂ}
    (hM₂_eq : M₂ = (∑ j : F, (A j)ᴴ * SigmaInv j * A j) + ((β₂ / 2 : ℝ) : ℂ) • 1)
    {Z₂Star : Matrix nEs S ℂ} (hZ₂Star : M₂ * Z₂Star = ∑ j : F, (A j)ᴴ * SigmaInv j * R j)
    (Z₂ : Matrix nEs S ℂ) :
    ((∑ j : F, weightedMatNormSq (SigmaInv j) (A j * Z₂ - R j)) +
        (β₂ / 2) * weightedMatNormSq 1 Z₂) -
      ((∑ j : F, weightedMatNormSq (SigmaInv j) (A j * Z₂Star - R j)) +
        (β₂ / 2) * weightedMatNormSq 1 Z₂Star) =
      weightedMatNormSq M₂ (Z₂ - Z₂Star) := by
  let Δ := Z₂ - Z₂Star; have hZ₂ : Z₂ = Z₂Star + Δ := (add_sub_cancel Z₂Star Z₂).symm
  have hM₂Herm : M₂.IsHermitian := by
    rw [hM₂_eq]; exact Matrix.IsHermitian.add (isSelfAdjoint_sum Finset.univ fun j _ ↦
      Matrix.isHermitian_conjTranspose_mul_mul (A j) (hS j))
      (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) Matrix.isHermitian_one)
  have hterm (j : F) :
      weightedMatNormSq (SigmaInv j) (A j * Z₂ - R j) =
        weightedMatNormSq (SigmaInv j) (A j * Z₂Star - R j) +
          2 * Complex.re (((A j * Z₂Star - R j)ᴴ * SigmaInv j * (A j * Δ)).trace) +
          weightedMatNormSq ((A j)ᴴ * SigmaInv j * A j) Δ := by
    have hsplit : A j * Z₂ - R j = (A j * Z₂Star - R j) + A j * Δ := by
      rw [hZ₂, Matrix.mul_add]; abel
    rw [hsplit, weightedMatNormSq_add_eq (hS j)]
    congr 1; rw [weightedMatNormSq_def, weightedMatNormSq_def, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hreg :
      (β₂ / 2) * weightedMatNormSq (1 : Matrix nEs nEs ℂ) Z₂ =
        (β₂ / 2) * weightedMatNormSq 1 Z₂Star +
          2 * Complex.re ((Z₂Starᴴ * (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)) * Δ).trace) +
          weightedMatNormSq (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)) Δ := by
    rw [hZ₂, weightedMatNormSq_add_eq Matrix.isHermitian_one]
    have h1 : (β₂ / 2) * (2 * Complex.re ((Z₂Starᴴ * (1 : Matrix nEs nEs ℂ) * Δ).trace)) =
        2 * Complex.re ((Z₂Starᴴ * (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)) * Δ).trace) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, re_ofReal_mul_complex]
      ring
    have h2 : (β₂ / 2) * weightedMatNormSq (1 : Matrix nEs nEs ℂ) Δ =
        weightedMatNormSq (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)) Δ := by
      simp only [weightedMatNormSq_def, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, re_ofReal_mul_complex]
    linarith
  have hcross :
      (∑ j : F, Complex.re (((A j * Z₂Star - R j)ᴴ * SigmaInv j * (A j * Δ)).trace)) +
        Complex.re ((Z₂Starᴴ * (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)) * Δ).trace) = 0 := by
    have hconj_sum :
        (∑ j : F, (A j)ᴴ * SigmaInv j * R j)ᴴ = ∑ j : F, (R j)ᴴ * SigmaInv j * A j := by
      rw [Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (hS j).eq, Matrix.mul_assoc]
    have hsum_tr :
        (∑ j : F, ((A j * Z₂Star - R j)ᴴ * SigmaInv j * (A j * Δ)).trace) +
          (Z₂Starᴴ * (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)) * Δ).trace =
          ((Z₂Starᴴ * M₂ - (∑ j : F, (A j)ᴴ * SigmaInv j * R j)ᴴ) * Δ).trace := by
      rw [hM₂_eq, hconj_sum]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sum, Finset.sum_sub_distrib]
      abel
    have hzero : Z₂Starᴴ * M₂ - (∑ j : F, (A j)ᴴ * SigmaInv j * R j)ᴴ = 0 := by
      rw [← hZ₂Star, Matrix.conjTranspose_mul, hM₂Herm.eq, sub_self]
    have hre : Complex.re (((∑ j : F, ((A j * Z₂Star - R j)ᴴ * SigmaInv j * (A j * Δ)).trace) +
        (Z₂Starᴴ * (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)) * Δ).trace)) = 0 := by
      rw [hsum_tr, hzero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    simpa only [Complex.add_re, Complex.re_sum] using hre
  have hquad :
      (∑ j : F, weightedMatNormSq ((A j)ᴴ * SigmaInv j * A j) Δ) +
        weightedMatNormSq (((β₂ / 2 : ℝ) : ℂ) • (1 : Matrix nEs nEs ℂ)) Δ =
        weightedMatNormSq M₂ Δ := by
    rw [hM₂_eq, weightedMatNormSq_def]; simp_rw [weightedMatNormSq_def]
    rw [← Complex.re_sum, ← Complex.add_re]; congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_add,
      Matrix.trace_sum]
  simp_rw [hterm, Finset.sum_add_distrib]; rw [← Finset.mul_sum, hreg]; linarith

/-- Exact quadratic completion identity for `phiLowRankExtSrc` in `Z₂`. -/
theorem phiLowRankExtSrc_sub_eq_z2 [DecidableEq N] [Fintype S] [Fintype nEs] [DecidableEq nEs]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).IsHermitian) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ β₂ α : ℝ) (Reg : (N → ℝ) → ℝ) (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (hunit : IsUnit (z2NormalMat (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv β₂ Z₁)) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ -
        phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁
          (z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
            (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁) =
      weightedMatNormSq (z2NormalMat (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv β₂ Z₁)
        (Z₂ - z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁) := by
  let T := fun j ↦ fwiTransfer L (ω j) P m
  let Res := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m
  let Z₂Star := z2ExactOpt T SigmaInv Res β₂ Z₁
  rw [phiLowRankExtSrc_eq_transfer_residual, phiLowRankExtSrc_eq_transfer_residual]
  have hsub :
      (((∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z₁ * Z₂ - Res j)) +
          β₁ * complexEntryL1Norm Z₁ + (β₂ / 2) * weightedMatNormSq 1 Z₂ + α * Reg m) -
        ((∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z₁ * Z₂Star - Res j)) +
          β₁ * complexEntryL1Norm Z₁ + (β₂ / 2) * weightedMatNormSq 1 Z₂Star + α * Reg m)) =
      ((∑ j : F, weightedMatNormSq (SigmaInv j) ((T j * Z₁) * Z₂ - Res j)) +
          (β₂ / 2) * weightedMatNormSq 1 Z₂) -
        ((∑ j : F, weightedMatNormSq (SigmaInv j) ((T j * Z₁) * Z₂Star - Res j)) +
          (β₂ / 2) * weightedMatNormSq 1 Z₂Star) := by simp only [Matrix.mul_assoc]; ring
  rw [hsub]
  exact weightedMatNormSq_sum_sub_quad_eq (fun j ↦ T j * Z₁) hS Res β₂
    (z2NormalMat_def T SigmaInv β₂ Z₁) (z2NormalMat_mul_z2ExactOpt T SigmaInv Res β₂ Z₁ hunit) Z₂

/-- Closed-form unique global minimizer characterization for `Z₂` (``
repaired): `Z₂` globally minimizes `phiLowRankExtSrc` iff `Z₂ = z2ExactOpt ...`. -/
theorem isGlobalMin_z2_iff_eq_z2ExactOpt [DecidableEq N] [Fintype S] [Fintype nEs] [DecidableEq nEs]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) (Reg : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    IsMinOn (fun Z ↦ phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z) Set.univ Z₂ ↔
      Z₂ = z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁ := by
  let T := fun j ↦ fwiTransfer L (ω j) P m
  let Res := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m
  let Z₂Star := z2ExactOpt T SigmaInv Res β₂ Z₁
  have hHerm : ∀ j, (SigmaInv j).IsHermitian := fun j ↦ (hS j).isHermitian
  have hPD := z2NormalMat_posDef T hS hβ₂ Z₁
  have hunit := isUnit_z2NormalMat T hS hβ₂ Z₁
  rw [isMinOn_univ_iff]; constructor
  · intro hmin; have hle := hmin Z₂Star
    have hdiff := phiLowRankExtSrc_sub_eq_z2 L ω P hHerm Q dObs β₁ β₂ α Reg m Z₁ Z₂ hunit
    have hnn := weightedMatNormSq_nonneg hPD.posSemidef (Z₂ - Z₂Star)
    have h0 : weightedMatNormSq (z2NormalMat T SigmaInv β₂ Z₁) (Z₂ - Z₂Star) = 0 := by linarith
    exact sub_eq_zero.mp ((weightedMatNormSq_eq_zero_iff hPD (Z₂ - Z₂Star)).mp h0)
  · rintro rfl Z
    have hdiff := phiLowRankExtSrc_sub_eq_z2 L ω P hHerm Q dObs β₁ β₂ α Reg m Z₁ Z hunit
    have hnn := weightedMatNormSq_nonneg hPD.posSemidef (Z - Z₂Star); linarith

/-- Global `Z₂`-step optimality inequality `phiLowRankExtSrc ... (z2ExactOpt ...) ≤ ... Z₂`. -/
theorem phiLowRankExtSrc_z2ExactOpt_le [DecidableEq N] [Fintype S] [Fintype nEs] [DecidableEq nEs]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) (Reg : (N → ℝ) → ℝ) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁
        (z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁) ≤
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ :=
  (isMinOn_univ_iff.mp ((isGlobalMin_z2_iff_eq_z2ExactOpt L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁
    (z2ExactOpt _ SigmaInv _ β₂ Z₁)).mpr rfl)) Z₂

end Z2Subproblem

/-! ### 3. `Z₁` LASSO Subproblem, Continuity, Coercivity, and Minimizer Existence -/

section Z1Subproblem

variable {N M S F nEs : Type*} [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]

/-- `Z₁` LASSO subproblem objective (``):
`∑ j, ‖T j * Z₁ * Z₂ - R j‖²_{SigmaInv j} + β₁ ‖Z₁‖₁`. -/
def problemZ1Obj (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ)
    (β₁ : ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) : ℝ :=
  (∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z₁ * Z₂ - R j)) + β₁ * complexEntryL1Norm Z₁

theorem problemZ1Obj_def (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ)
    (R : F → Matrix M S ℂ) (β₁ : ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    problemZ1Obj T SigmaInv R β₁ Z₁ Z₂ =
      (∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z₁ * Z₂ - R j)) +
        β₁ * complexEntryL1Norm Z₁ := by rfl

/-- Exact decomposition of `phiLowRankExtSrc` into `problemZ1Obj` plus `Z₁`-independent terms. -/
theorem phiLowRankExtSrc_eq_problemZ1Obj_add [DecidableEq N] [DecidableEq nEs]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) (SigmaInv : F → Matrix M M ℂ)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (β₁ β₂ α : ℝ) (Reg : (N → ℝ) → ℝ)
    (m : N → ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ =
      problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₁ Z₁ Z₂ +
        (β₂ / 2) * weightedMatNormSq 1 Z₂ + α * Reg m := by
  rw [phiLowRankExtSrc_eq_transfer_residual, problemZ1Obj_def]

/-- Nonnegativity of `problemZ1Obj` when `∀ j, (SigmaInv j).PosSemidef` and `0 ≤ β₁`. -/
theorem problemZ1Obj_nonneg (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) : 0 ≤ problemZ1Obj T SigmaInv R β₁ Z₁ Z₂ :=
  add_nonneg (Finset.sum_nonneg fun j _ ↦ weightedMatNormSq_nonneg (hS j) _)
    (mul_nonneg hβ₁ (complexEntryL1Norm_nonneg Z₁))

/-- Continuity of `Z₁ ↦ problemZ1Obj T SigmaInv R β₁ Z₁ Z₂` on `Matrix N nEs ℂ`. -/
theorem continuous_problemZ1Obj (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ)
    (R : F → Matrix M S ℂ) (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ) :
    Continuous (fun Z₁ : Matrix N nEs ℂ ↦ problemZ1Obj T SigmaInv R β₁ Z₁ Z₂) := by
  simp_rw [problemZ1Obj_def, weightedMatNormSq_def]
  refine Continuous.add (continuous_finset_sum_local Finset.univ fun j _ ↦ ?_)
    (continuous_const.mul continuous_complexEntryL1Norm)
  have hA : Continuous (fun Z₁ : Matrix N nEs ℂ ↦ T j * Z₁ * Z₂ - R j) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).sub continuous_const
  exact Complex.continuous_re.comp
    (((hA.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hA).matrix_trace)

/-- Coercivity of `problemZ1Obj` along `Filter.cocompact (Matrix N nEs ℂ)` when
`∀ j, (SigmaInv j).PosSemidef` and `0 < β₁`. -/
theorem tendsto_problemZ1Obj_cocompact (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (Z₂ : Matrix nEs S ℂ) :
    Filter.Tendsto (fun Z₁ : Matrix N nEs ℂ ↦ problemZ1Obj T SigmaInv R β₁ Z₁ Z₂)
      (Filter.cocompact (Matrix N nEs ℂ)) Filter.atTop :=
  tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left
    (Finset.sum_nonneg fun j _ ↦ weightedMatNormSq_nonneg (hS j) _))
    (tendsto_complexEntryL1Norm_cocompact.const_mul_atTop hβ₁)

/-- Global minimizer existence for the `Z₁` LASSO subproblem (``). -/
theorem exists_isGlobalMin_problemZ1Obj (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (Z₂ : Matrix nEs S ℂ) :
    ∃ Z₁ : Matrix N nEs ℂ, IsMinOn (fun Z ↦ problemZ1Obj T SigmaInv R β₁ Z Z₂) Set.univ Z₁ := by
  open scoped Matrix.Norms.Elementwise in
  let φ : Matrix N nEs ℂ → ℝ := fun Z ↦ problemZ1Obj T SigmaInv R β₁ Z Z₂
  let radius : ℝ := φ 0 / β₁
  have hradius : 0 ≤ radius := div_nonneg (problemZ1Obj_nonneg T hS R hβ₁.le 0 Z₂) hβ₁.le
  obtain ⟨Z₁, _, hmin⟩ := (isCompact_closedBall (0 : Matrix N nEs ℂ) radius).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hradius⟩
    (continuous_problemZ1Obj T SigmaInv R β₁ Z₂).continuousOn
  refine ⟨Z₁, isMinOn_univ_iff.mpr fun Z ↦ ?_⟩
  by_cases hZ : Z ∈ Metric.closedBall (0 : Matrix N nEs ℂ) radius
  · exact hmin hZ
  · rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hradius] at hZ
    push Not at hZ; obtain ⟨i, k, hik⟩ := hZ
    have hL1 : radius < complexEntryL1Norm Z :=
      hik.trans_le (norm_apply_le_complexEntryL1Norm Z i k)
    have h0 : φ 0 < β₁ * complexEntryL1Norm Z := by
      calc φ 0 = β₁ * radius := by simp only [radius]; field_simp [hβ₁.ne']
        _ < β₁ * complexEntryL1Norm Z := mul_lt_mul_of_pos_left hL1 hβ₁
    have hφZ : β₁ * complexEntryL1Norm Z ≤ φ Z :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ weightedMatNormSq_nonneg (hS j) _)
    exact (hmin (Metric.mem_closedBall_self hradius)).trans (h0.le.trans hφZ)

/-- Global minimizer existence for `Z₁` in the full `phiLowRankExtSrc` objective. -/
theorem exists_isGlobalMin_phiLowRankExtSrc_z1 [DecidableEq N] [DecidableEq nEs]
    (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ α : ℝ) (Reg : (N → ℝ) → ℝ) (m : N → ℝ) (Z₂ : Matrix nEs S ℂ) :
    ∃ Z₁ : Matrix N nEs ℂ,
      IsMinOn (fun Z ↦ phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z Z₂)
        Set.univ Z₁ := by
  obtain ⟨Z₁, hZ₁⟩ := exists_isGlobalMin_problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) hS
    (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) hβ₁ Z₂
  refine ⟨Z₁, isMinOn_univ_iff.mpr fun Z ↦ ?_⟩
  rw [phiLowRankExtSrc_eq_problemZ1Obj_add, phiLowRankExtSrc_eq_problemZ1Obj_add]
  linarith [isMinOn_univ_iff.mp hZ₁ Z]

end Z1Subproblem

/-! ### 4. Repaired Kronecker Vectorization and Complex Adjoint Identities -/

section KroneckerVectorization

variable {N M S F nEs : Type*}

/-- Repaired `` forward Kronecker action:
`(Z₂ᵀ ⊗ₖ T) *ᵥ Z₁.vec = (T * Z₁ * Z₂).vec`. -/
theorem vec_z1Op [Fintype N] [Fintype nEs] (T : Matrix M N ℂ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    (Z₂ᵀ ⊗ₖ T) *ᵥ Z₁.vec = (T * Z₁ * Z₂).vec := by
  simpa only [Matrix.transpose_transpose] using Matrix.kronecker_mulVec_vec T Z₁ Z₂ᵀ

/-- Kronecker covariance weight identity (`` repaired weight
`1 ⊗ₖ W`): `weightedMatNormSq W A = weightedVecNormSq (1 ⊗ₖ W) A.vec`. -/
theorem weightedMatNormSq_eq_weightedVecNormSq_vec [Fintype M] [Fintype S] [DecidableEq S]
    (W : Matrix M M ℂ) (A : Matrix M S ℂ) :
    weightedMatNormSq W A = weightedVecNormSq ((1 : Matrix S S ℂ) ⊗ₖ W) A.vec := by
  rw [weightedVecNormSq_def, Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one,
    Matrix.star_vec_dotProduct_vec, ← Matrix.mul_assoc, weightedMatNormSq_def]

/-- Equivalence between `∑ p, ‖A.vec p‖` and `complexEntryL1Norm A`. -/
theorem sum_norm_vec_eq_complexEntryL1Norm [Fintype M] [Fintype S] (A : Matrix M S ℂ) :
    ∑ p : S × M, ‖A.vec p‖ = complexEntryL1Norm A := by
  rw [complexEntryL1Norm_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]; rfl

/-- Repaired vectorized form of `problemZ1Obj` (``): uses `Z₂ᵀ ⊗ₖ T j` and
weighted norm `1 ⊗ₖ SigmaInv j`. -/
theorem problemZ1Obj_eq_vec [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq S] (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ)
    (R : F → Matrix M S ℂ) (β₁ : ℝ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    problemZ1Obj T SigmaInv R β₁ Z₁ Z₂ =
      (∑ j : F, weightedVecNormSq ((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j)
        ((Z₂ᵀ ⊗ₖ T j) *ᵥ Z₁.vec - (R j).vec)) + β₁ * ∑ p : nEs × N, ‖Z₁.vec p‖ := by
  rw [problemZ1Obj_def, sum_norm_vec_eq_complexEntryL1Norm]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vec_z1Op, ← Matrix.vec_sub, weightedMatNormSq_eq_weightedVecNormSq_vec]

/-- Repaired conjugate transpose of `Z₂ᵀ ⊗ₖ T`: `(Z₂ᵀ ⊗ₖ T)ᴴ = Z₂.map star ⊗ₖ Tᴴ`. -/
theorem conjTranspose_transpose_kronecker (T : Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ) :
    (Z₂ᵀ ⊗ₖ T)ᴴ = Z₂.map star ⊗ₖ Tᴴ := by
  rw [Matrix.conjTranspose_kronecker]; rfl

/-- Repaired line 367 adjoint vectorization: `(Z₂ᵀ ⊗ₖ T)ᴴ *ᵥ R.vec = (Tᴴ * R * Z₂ᴴ).vec`. -/
theorem z1AdjointOp_vec [Fintype M] [Fintype S] (T : Matrix M N ℂ)
    (R : Matrix M S ℂ) (Z₂ : Matrix nEs S ℂ) :
    (Z₂ᵀ ⊗ₖ T)ᴴ *ᵥ R.vec = (Tᴴ * R * Z₂ᴴ).vec := by
  rw [conjTranspose_transpose_kronecker, Matrix.kronecker_mulVec_vec]; rfl

/-- Frobenius and vectorized adjoint identities (``):
`tr (Rᴴ * (T * Z₁ * Z₂)) = tr ((Tᴴ * R * Z₂ᴴ)ᴴ * Z₁)` and
`star R.vec ⬝ᵥ ((Z₂ᵀ ⊗ₖ T) *ᵥ Z₁.vec) = star (Tᴴ * R * Z₂ᴴ).vec ⬝ᵥ Z₁.vec`. -/
theorem frobeniusInner_z1Op_eq_z1Adjoint [Fintype N] [Fintype M] [Fintype S] [Fintype nEs]
    (T : Matrix M N ℂ) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) (R : Matrix M S ℂ) :
    (Rᴴ * (T * Z₁ * Z₂)).trace = ((Tᴴ * R * Z₂ᴴ)ᴴ * Z₁).trace ∧
      star R.vec ⬝ᵥ ((Z₂ᵀ ⊗ₖ T) *ᵥ Z₁.vec) = star (Tᴴ * R * Z₂ᴴ).vec ⬝ᵥ Z₁.vec := by
  have htr : (Rᴴ * (T * Z₁ * Z₂)).trace = ((Tᴴ * R * Z₂ᴴ)ᴴ * Z₁).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (Rᴴ * T * Z₁) Z₂]
    simp only [Matrix.mul_assoc]
  exact ⟨htr, by rw [vec_z1Op, Matrix.star_vec_dotProduct_vec, Matrix.star_vec_dotProduct_vec, htr]⟩

/-- Kronecker lift `1 ⊗ₖ W` preserves Hermitian symmetry. -/
theorem isHermitian_one_kronecker [DecidableEq S] {W : Matrix M M ℂ} (hW : W.IsHermitian) :
    ((1 : Matrix S S ℂ) ⊗ₖ W).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.isHermitian_one.eq, hW.eq]

/-- Kronecker lift `1 ⊗ₖ W` preserves positive semidefiniteness. -/
theorem posSemidef_one_kronecker [Finite M] [Finite S] [DecidableEq S]
    {W : Matrix M M ℂ} (hW : W.PosSemidef) : ((1 : Matrix S S ℂ) ⊗ₖ W).PosSemidef := by
  have := Fintype.ofFinite M; have := Fintype.ofFinite S
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one_kronecker hW.isHermitian)
    fun v ↦ ?_
  let A : Matrix M S ℂ := Matrix.of fun i j ↦ v (j, i)
  have hAv : A.vec = v := rfl
  rw [← hAv, Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one,
    Matrix.star_vec_dotProduct_vec, ← Matrix.mul_assoc, Matrix.trace]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  have hcol : (Aᴴ * W * A).diag s = star (A.col s) ⬝ᵥ (W *ᵥ A.col s) := by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Matrix.mulVec, Matrix.col_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      ring
  rw [hcol]; exact hW.dotProduct_mulVec_nonneg (A.col s)

end KroneckerVectorization

/-! ### 5. Alternating Minimization (ALM) Cycle Monotonicity and Armijo Descent -/

section ALMCycle

variable {N M S F nEs : Type*} [Fintype N] [DecidableEq N] [Fintype M] [Fintype S] [Fintype F]
  [Fintype nEs] [DecidableEq nEs]

/-- One-cycle monotonicity of alternating minimization (``):
Steps 1 (`Z₂₁`), 2 (`Z₁'`), 3 (`Z₂'`), and 4 (`m'`) are each non-increasing in `phiLowRankExtSrc`.
-/
theorem alm_cycle_le (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (α : ℝ) (Reg : (N → ℝ) → ℝ)
    {m m' : N → ℝ} {Z₁ Z₁' : Matrix N nEs ℂ} (Z₂ : Matrix nEs S ℂ)
    (hZ₁ : problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
      (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₁ Z₁'
      (z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁) ≤
      problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₁ Z₁
        (z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁))
    (hm : fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
        (Z₁' * z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁').col
        (fun s j ↦ (dObs j).col s) m' + α * Reg m' ≤
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
        (Z₁' * z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁').col
        (fun s j ↦ (dObs j).col s) m + α * Reg m) :
    let Z₂' := z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
      (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁'
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m' Z₁' Z₂' ≤
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ := by
  let T := fun j ↦ fwiTransfer L (ω j) P m
  let Res := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m
  let Z₂₁ := z2ExactOpt T SigmaInv Res β₂ Z₁; let Z₂' := z2ExactOpt T SigmaInv Res β₂ Z₁'
  have h1 := phiLowRankExtSrc_z2ExactOpt_le L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁ Z₂
  have h2 : phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁' Z₂₁ ≤
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂₁ := by
    rw [phiLowRankExtSrc_eq_problemZ1Obj_add, phiLowRankExtSrc_eq_problemZ1Obj_add]; linarith
  have h3 := phiLowRankExtSrc_z2ExactOpt_le L ω P hS Q dObs β₁ hβ₂ α Reg m Z₁' Z₂₁
  have h4 : phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m' Z₁' Z₂' ≤
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁' Z₂' := by
    rw [phiLowRankExtSrc_eq_fwiMisfit, phiLowRankExtSrc_eq_fwiMisfit]; linarith [hm]
  exact h4.trans (h3.trans (h2.trans h1))

/-- Full 5-step ALM cycle (``): exact `Z₂` minimization (Steps 1 & 3),
improving `Z₁` step (Step 2), Gauss–Newton Armijo strict descent in `m` (Step 4), and adaptive
`betaUpdate` (Step 5) preserving positivity and `β₂ = 100 * β₁`. -/
theorem exists_alm_cycle_armijo (L : Matrix N N ℂ) (ω : F → ℝ) (P : Matrix N M ℝ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ)
    (dObs : F → Matrix M S ℂ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ_ratio : β₂ = 100 * β₁) {α : ℝ} (hα : 0 < α) {HR : Matrix N N ℝ} (hHR : HR.PosDef)
    {Reg : (N → ℝ) → ℝ} {gR δm m : N → ℝ} {c₁ r₁ r₂ γ : ℝ} (hγ : 0 < γ)
    (hunit : ∀ j, IsUnit (helmholtzOp L (ω j) m)) (hReg : HasFDerivAt Reg (dotProductCLM gR) m)
    (Z₁ Z₁' : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (hZ₁ : problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
      (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₁ Z₁'
      (z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁) ≤
      problemZ1Obj (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₁ Z₁
        (z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁))
    (hgradNe : fwiMisfitGrad L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
        (Z₁' * z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁').col
        (fun s j ↦ (dObs j).col s) m + α • gR ≠ 0)
    (hsol : fwiGaussNewtonHessian L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
        (Z₁' * z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁').col α HR m *ᵥ δm =
      -(fwiMisfitGrad L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
        (Z₁' * z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
          (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁').col
        (fun s j ↦ (dObs j).col s) m + α • gR))
    (hc₁ : c₁ ∈ Set.Ioo 0 1) :
    let Z₂' := z2ExactOpt (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
      (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₂ Z₁'
    ∃ μ > 0,
      Optimization.SatisfiesArmijo
        (fun t ↦ phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg (m + t • δm) Z₁' Z₂')
        c₁ μ ∧
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg (m + μ • δm) Z₁' Z₂' <
        phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ ∧
      let ratio := (fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁' * Z₂').col
          (fun s j ↦ (dObs j).col s) (m + μ • δm)) /
        (fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col 0
          (fun s j ↦ (dObs j).col s) (m + μ • δm))
      0 < (betaUpdate ratio r₁ r₂ γ β₁ β₂).1 ∧
        0 < (betaUpdate ratio r₁ r₂ γ β₁ β₂).2 ∧
        (betaUpdate ratio r₁ r₂ γ β₁ β₂).2 = 100 * (betaUpdate ratio r₁ r₂ γ β₁ β₂).1 := by
  intro Z₂'
  obtain ⟨μ, hμ, harm, hlt⟩ := exists_armijo_fwi_gaussNewton L ω (fun _ ↦ P) (fun _ j ↦ hS j)
    Q.col (Z₁' * Z₂').col (fun s j ↦ (dObs j).col s) hα hHR hunit hReg hgradNe hsol hc₁
  have hle_m := alm_cycle_le L ω P hS Q dObs β₁ hβ₂ α Reg Z₂ hZ₁ le_rfl
  have harm_phi : Optimization.SatisfiesArmijo
      (fun t ↦ phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg (m + t • δm) Z₁' Z₂')
      c₁ μ := by
    let cst := β₁ * complexEntryL1Norm Z₁' + (β₂ / 2) * weightedMatNormSq 1 Z₂'
    have hfun : (fun t : ℝ ↦ phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg
        (m + t • δm) Z₁' Z₂') =
        fun t : ℝ ↦ (fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁' * Z₂').col
          (fun s j ↦ (dObs j).col s) (m + t • δm) + α * Reg (m + t • δm)) + cst := by
      ext t; rw [phiLowRankExtSrc_eq_fwiMisfit]; simp only [cst]; ring
    rw [hfun]
    have hderiv : deriv (fun t : ℝ ↦ (fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
        (Z₁' * Z₂').col (fun s j ↦ (dObs j).col s) (m + t • δm) + α * Reg (m + t • δm)) + cst) 0 =
        deriv (fun t : ℝ ↦ fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁' * Z₂').col
          (fun s j ↦ (dObs j).col s) (m + t • δm) + α * Reg (m + t • δm)) 0 :=
      deriv_add_const cst
    rw [Optimization.satisfiesArmijo_iff] at harm ⊢; refine ⟨harm.1, ?_⟩
    rw [hderiv, zero_smul, add_zero]
    have h0 : (0 : ℝ) • δm = 0 := zero_smul ℝ δm
    linarith [harm.2, show fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁' * Z₂').col
        (fun s j ↦ (dObs j).col s) (m + (0 : ℝ) • δm) + α * Reg (m + (0 : ℝ) • δm) =
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁' * Z₂').col
        (fun s j ↦ (dObs j).col s) m + α * Reg m by rw [h0, add_zero]]
  have hlt_phi : phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg (m + μ • δm) Z₁' Z₂' <
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ := by
    have hlt_step : phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg (m + μ • δm) Z₁' Z₂' <
        phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁' Z₂' := by
      rw [phiLowRankExtSrc_eq_fwiMisfit, phiLowRankExtSrc_eq_fwiMisfit]; linarith
    exact hlt_step.trans_le hle_m
  let ratio := (fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁' * Z₂').col
      (fun s j ↦ (dObs j).col s) (m + μ • δm)) /
    (fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col 0
      (fun s j ↦ (dObs j).col s) (m + μ • δm))
  obtain ⟨hb1, hb2⟩ := betaUpdate_pos ratio r₁ r₂ hγ hβ₁ hβ₂
  exact ⟨μ, hμ, harm_phi, hlt_phi, hb1, hb2,
    betaUpdate_ratio_invariant ratio r₁ r₂ γ β₁ β₂ hβ_ratio⟩

end ALMCycle

/-! ### 6. Concrete Witnesses and Formalization-Note Counterexamples -/

section Witnesses

/-- Discrepancy counterexample for `` (L342): on `1 × 1` with `T = 1`,
`Σ⁻¹ = 1`, `Z₁ = 1`, `R = 1`, `β₂ = 2`, the true minimizer is `z2ExactOpt = 1/2` (value `1/2`),
whereas literal `` (`+ β₂ • 1`) gives `1/3` (value `5/9 > 1/2`). -/
theorem eqSolutionZ2_literal_counterexample_fin_one :
    let L : Matrix (Fin 1) (Fin 1) ℂ := 0; let ω : Fin 1 → ℝ := fun _ ↦ 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let SigmaInv : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Q : Matrix (Fin 1) (Fin 1) ℂ := 0; let dObs : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let m : Fin 1 → ℝ := fun _ ↦ 1; let β₁ : ℝ := 0; let β₂ : ℝ := 2; let α : ℝ := 0
    let Reg : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0; let Z₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let T := fun j ↦ fwiTransfer L (ω j) P m; let Res := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m
    let z2Opt := z2ExactOpt T SigmaInv Res β₂ Z₁
    let z2Literal := ((∑ j : Fin 1, (T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)) + (β₂ : ℂ) • 1)⁻¹ *
      z2Rhs T SigmaInv Res Z₁
    z2Opt 0 0 = (1 / 2 : ℂ) ∧ z2Literal 0 0 = (1 / 3 : ℂ) ∧
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ z2Opt = (1 / 2 : ℝ) ∧
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ z2Literal = (5 / 9 : ℝ) ∧
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ z2Opt <
        phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ z2Literal ∧
      ¬ IsMinOn (fun Z ↦ phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z)
          Set.univ z2Literal := by
  intro L ω P SigmaInv Q dObs m β₁ β₂ α Reg Z₁ T Res z2Opt z2Literal
  have hH : helmholtzOp L (ω 0) m = 1 := by ext i j; fin_cases i; fin_cases j; simp [L, ω, m]
  have hT : T 0 = 1 := by
    rw [show T 0 = (ofRealMat P)ᵀ * (helmholtzOp L (ω 0) m)⁻¹ from rfl, hH, inv_one,
      Matrix.mul_one, show P = 1 from rfl, ofRealMat_one, Matrix.transpose_one]
  have hR : Res 0 = 1 := by simp [Res, fwiResidual_def, Q, dObs]
  have hzOpt : z2Opt = Matrix.of fun _ _ ↦ (1 / 2 : ℂ) := by
    have hN : z2NormalMat T SigmaInv β₂ Z₁ = (2 : ℂ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [z2NormalMat_apply, hT, SigmaInv, Z₁, β₂]; norm_num
    have hinv : (z2NormalMat T SigmaInv β₂ Z₁)⁻¹ = (1 / 2 : ℂ) • 1 := by
      rw [hN]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num
    ext i j; fin_cases i; fin_cases j
    simp [z2Opt, z2ExactOpt_def, hinv, z2Rhs_def, hT, hR, Z₁, SigmaInv]
  have hzLit : z2Literal = Matrix.of fun _ _ ↦ (1 / 3 : ℂ) := by
    have hNL : (∑ j : Fin 1, (T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)) + (β₂ : ℂ) • 1 =
        (3 : ℂ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp [hT, SigmaInv, Z₁, β₂]; norm_num
    have hinv : ((∑ j : Fin 1, (T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)) +
        (β₂ : ℂ) • 1)⁻¹ = (1 / 3 : ℂ) • 1 := by
      rw [hNL]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num
    change ((∑ j : Fin 1, (T j * Z₁)ᴴ * SigmaInv j * (T j * Z₁)) + (β₂ : ℂ) • 1)⁻¹ *
      z2Rhs T SigmaInv Res Z₁ = Matrix.of fun _ _ ↦ (1 / 3 : ℂ)
    rw [hinv]; ext i j; fin_cases i; fin_cases j; simp [z2Rhs_def, hT, hR, Z₁, SigmaInv]
  have hvalOpt : phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ z2Opt = (1 / 2 : ℝ) := by
    have hdiff : fwiTransfer L (ω 0) P m * Z₁ * z2Opt - fwiResidual L (ω 0) P Q (dObs 0) m =
        Matrix.of fun _ _ ↦ (-1 / 2 : ℂ) := by
      change T 0 * Z₁ * z2Opt - Res 0 = _; rw [hT, hR, hzOpt, Matrix.one_mul]
      ext i j; fin_cases i; fin_cases j; simp [Z₁]; norm_num
    rw [phiLowRankExtSrc_eq_transfer_residual, Fin.sum_univ_one, hdiff, weightedMatNormSq_one,
      weightedMatNormSq_one, hzOpt]
    simp [β₁, β₂, α, Reg, Z₁, complexEntryL1Norm_eq_sum]; norm_num
  have hvalLit : phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ z2Literal =
      (5 / 9 : ℝ) := by
    have hdiff : fwiTransfer L (ω 0) P m * Z₁ * z2Literal - fwiResidual L (ω 0) P Q (dObs 0) m =
        Matrix.of fun _ _ ↦ (-2 / 3 : ℂ) := by
      change T 0 * Z₁ * z2Literal - Res 0 = _; rw [hT, hR, hzLit, Matrix.one_mul]
      ext i j; fin_cases i; fin_cases j; simp [Z₁]; norm_num
    rw [phiLowRankExtSrc_eq_transfer_residual, Fin.sum_univ_one, hdiff, weightedMatNormSq_one,
      weightedMatNormSq_one, hzLit]
    simp [β₁, β₂, α, Reg, Z₁, complexEntryL1Norm_eq_sum]; norm_num
  refine ⟨by simp [hzOpt], by simp [hzLit], hvalOpt, hvalLit, by linarith, fun hmin ↦ ?_⟩
  have hle := isMinOn_univ_iff.mp hmin z2Opt; linarith

/-- Discrepancy counterexample for line 340 ("symmetric and positive definite"): over `ℂ`,
`z2NormalMat` is `PosDef` and `IsHermitian`, yet NOT `IsSymm` (`I ≠ -I`). -/
theorem z2NormalMat_not_isSymm_witness :
    let T : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let SigmaInv : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Z₁ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else Complex.I
    (z2NormalMat T SigmaInv 2 Z₁).IsHermitian ∧ (z2NormalMat T SigmaInv 2 Z₁).PosDef ∧
      ¬ (z2NormalMat T SigmaInv 2 Z₁).IsSymm := by
  intro T SigmaInv Z₁
  refine ⟨z2NormalMat_isHermitian T (fun _ ↦ Matrix.isHermitian_one) 2 Z₁,
    z2NormalMat_posDef T (fun _ ↦ Matrix.PosSemidef.one) (by norm_num) Z₁, fun hsymm ↦ ?_⟩
  have h01 := congrFun (congrFun hsymm.eq 0) 1
  simp only [Matrix.transpose_apply, z2NormalMat_apply, Fin.sum_univ_one, T, SigmaInv,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Z₁,
    Matrix.of_apply] at h01
  norm_num [Complex.ext_iff] at h01

/-- Discrepancy counterexample for `` (L355): on `1 × 1` complex data
with `Z₂ = I`, literal `Z₂ᴴ ⊗ₖ T` yields `-I ≠ I`, whereas repaired `Z₂ᵀ ⊗ₖ T` equals
`(T * Z₁ * Z₂).vec`. -/
theorem eqProblemZ1V2_literal_counterexample_fin_one :
    let T : Matrix (Fin 1) (Fin 1) ℂ := 1; let Z₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Z₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
    (Z₂ᵀ ⊗ₖ T) *ᵥ Z₁.vec = (T * Z₁ * Z₂).vec ∧ ((Z₂ᴴ ⊗ₖ T) *ᵥ Z₁.vec) (0, 0) = -Complex.I ∧
      ((T * Z₁ * Z₂).vec) (0, 0) = Complex.I ∧ (Z₂ᴴ ⊗ₖ T) *ᵥ Z₁.vec ≠ (T * Z₁ * Z₂).vec := by
  intro T Z₁ Z₂
  refine ⟨vec_z1Op T Z₁ Z₂, ?_, ?_, fun heq ↦ ?_⟩
  · simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Z₂, T, Z₁]
  · simp [Matrix.vec, Matrix.mul_apply, T, Z₁, Z₂]
  · have h0 := congrFun heq (0, 0)
    simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.vec, Fintype.sum_prod_type, T, Z₁, Z₂, Complex.ext_iff] at h0
    norm_num at h0

/-- Discrepancy counterexample for line 367: on `1 × 1` complex data with `Z₂ = I`, literal
`(Z₂ ⊗ₖ Tᴴ) *ᵥ R.vec` yields `I ≠ -I`, whereas repaired `(Z₂ᵀ ⊗ₖ T)ᴴ *ᵥ R.vec =
(Tᴴ * R * Z₂ᴴ).vec`. -/
theorem line367_literal_counterexample_fin_one :
    let T : Matrix (Fin 1) (Fin 1) ℂ := 1; let R : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Z₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
    (Z₂ᵀ ⊗ₖ T)ᴴ *ᵥ R.vec = (Tᴴ * R * Z₂ᴴ).vec ∧ ((Z₂ ⊗ₖ Tᴴ) *ᵥ R.vec) (0, 0) = Complex.I ∧
      ((Tᴴ * R * Z₂ᴴ).vec) (0, 0) = -Complex.I ∧ (Z₂ ⊗ₖ Tᴴ) *ᵥ R.vec ≠ (Tᴴ * R * Z₂ᴴ).vec := by
  intro T R Z₂
  refine ⟨z1AdjointOp_vec T R Z₂, ?_, ?_, fun heq ↦ ?_⟩
  · simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Z₂, T, R]
  · simp [Matrix.vec, Matrix.mul_apply, Matrix.conjTranspose_apply, T, R, Z₂]
  · have h0 := congrFun heq (0, 0)
    simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.vec, Fintype.sum_prod_type, T, R, Z₂, Complex.ext_iff] at h0
    norm_num at h0

/-- Positive nontrivial `Fin 2` witness combining low-rank (`rank ≤ 1 < 2`), `z2NormalMat`
positive definiteness, `Z₂` closed-form optimality, and a strict-decrease 5-step ALM cycle with
`betaUpdate` (`β₂ = 100 * β₁`). -/
theorem lowRankExtended_fin_two_witness :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let ω : Fin 1 → ℝ := fun _ ↦ 1; let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SigmaInv : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1; let dObs : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := 0
    let m : Fin 2 → ℝ := fun _ ↦ 1; let β₁ : ℝ := 1; let β₂ : ℝ := 100; let α : ℝ := 1
    let Reg : (Fin 2 → ℝ) → ℝ := fun m' ↦ (1 / 2 : ℝ) * (m' ⬝ᵥ m')
    let Z₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let Z₂ : Matrix (Fin 1) (Fin 2) ℂ := 0
    let T := fun j ↦ fwiTransfer L (ω j) P m
    let Res := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m
    let Z₂₁ := z2ExactOpt T SigmaInv Res β₂ Z₁
    IsUnit (helmholtzOp L (ω 0) m) ∧ (Z₁ * Z₂₁).rank < Fintype.card (Fin 2) ∧
      (z2NormalMat T SigmaInv β₂ Z₁).PosDef ∧
      IsMinOn (fun Z ↦ phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z)
        Set.univ Z₂₁ ∧
      ∃ μ : ℝ, 0 < μ ∧
        let Z₁' : Matrix (Fin 2) (Fin 1) ℂ := 0
        let Z₂' := z2ExactOpt T SigmaInv Res β₂ Z₁'
        let δm : Fin 2 → ℝ := fun _ ↦ -(220 / 273 : ℝ)
        phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg (m + μ • δm) Z₁' Z₂' <
          phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ := by
  intro L ω P SigmaInv Q dObs m β₁ β₂ α Reg Z₁ Z₂ T Res Z₂₁
  let HR : Matrix (Fin 2) (Fin 2) ℝ := 1
  let hInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (3 / 8 : ℂ) else (1 / 8 : ℂ)
  have hmul : helmholtzOp L 1 m * hInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, m, hInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmul' : hInv * helmholtzOp L 1 m = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, m, hInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hunit : IsUnit (helmholtzOp L (ω 0) m) := ⟨⟨helmholtzOp L 1 m, hInv, hmul, hmul'⟩, rfl⟩
  have hinv_eq : (helmholtzOp L 1 m)⁻¹ = hInv := Matrix.inv_eq_right_inv hmul
  have hT0 : T 0 = hInv := by
    rw [show T 0 = (ofRealMat P)ᵀ * (helmholtzOp L 1 m)⁻¹ from rfl, hinv_eq,
      show P = 1 from rfl, ofRealMat_one, Matrix.transpose_one, Matrix.one_mul]
  have hRes0 : Res 0 = -hInv := by
    rw [show Res 0 = dObs 0 - T 0 * Q from rfl, show dObs 0 = 0 from rfl, zero_sub, hT0,
      show Q = 1 from rfl, Matrix.mul_one]
  have hZ₁_le : problemZ1Obj T SigmaInv Res β₁ 0 Z₂₁ ≤
      problemZ1Obj T SigmaInv Res β₁ Z₁ Z₂₁ := by
    have hnorm0 : ∑ j : Fin 1,
        weightedMatNormSq (SigmaInv j) (T j * (0 : Matrix (Fin 2) (Fin 1) ℂ) * Z₂₁ - Res j) =
        (5 / 16 : ℝ) := by
      have hterm0 : (∑ j : Fin 1,
            weightedMatNormSq (SigmaInv j) (T j * (0 : Matrix (Fin 2) (Fin 1) ℂ) * Z₂₁ - Res j)) =
          weightedMatNormSq (1 : Matrix (Fin 2) (Fin 2) ℂ) hInv := by
        rw [Fin.sum_univ_one]
        have hzero : T 0 * (0 : Matrix (Fin 2) (Fin 1) ℂ) * Z₂₁ - Res 0 = hInv := by
          rw [Matrix.mul_zero, Matrix.zero_mul, zero_sub, hRes0, neg_neg]
        rw [hzero]
      rw [hterm0, weightedMatNormSq_one]; simp [Fin.sum_univ_two, hInv]; norm_num
    have hL1_Z₁ : complexEntryL1Norm Z₁ = 2 := by simp [complexEntryL1Norm_eq_sum, Z₁]
    have hnn : 0 ≤ ∑ j : Fin 1, weightedMatNormSq (SigmaInv j) (T j * Z₁ * Z₂₁ - Res j) :=
      Finset.sum_nonneg fun j _ ↦ weightedMatNormSq_nonneg Matrix.PosSemidef.one _
    rw [problemZ1Obj_def, problemZ1Obj_def, hnorm0, complexEntryL1Norm_zero, mul_zero, add_zero,
      hL1_Z₁]
    linarith
  have hu0 : fwiState L 1 m (Q.col 0) = fun i ↦ if i = 0 then (3 / 8 : ℂ) else (1 / 8 : ℂ) := by
    ext i; rw [fwiState_def, hinv_eq]; fin_cases i <;>
      simp [hInv, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hu1 : fwiState L 1 m (Q.col 1) = fun i ↦ if i = 0 then (1 / 8 : ℂ) else (3 / 8 : ℂ) := by
    ext i; rw [fwiState_def, hinv_eq]; fin_cases i <;>
      simp [hInv, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hJ0 : fwiJacobian L 1 m (Q.col 0) = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (-9 / 64 : ℂ) else (-1 / 64 : ℂ))
      else (if j = 0 then (-3 / 64 : ℂ) else (-3 / 64 : ℂ)) := by
    rw [fwiJacobian_def, hinv_eq, hu0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [hInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hJ1 : fwiJacobian L 1 m (Q.col 1) = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (-3 / 64 : ℂ) else (-3 / 64 : ℂ))
      else (if j = 0 then (-1 / 64 : ℂ) else (-9 / 64 : ℂ)) := by
    rw [fwiJacobian_def, hinv_eq, hu1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [hInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hJ0_conj : (fwiJacobian L 1 m (Q.col 0))ᴴ = Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then (-9 / 64 : ℂ) else (-1 / 64 : ℂ))
      else (if i = 0 then (-3 / 64 : ℂ) else (-3 / 64 : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hJ0, Matrix.conjTranspose_apply]
  have hJ1_conj : (fwiJacobian L 1 m (Q.col 1))ᴴ = Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then (-3 / 64 : ℂ) else (-3 / 64 : ℂ))
      else (if i = 0 then (-1 / 64 : ℂ) else (-9 / 64 : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hJ1, Matrix.conjTranspose_apply]
  have hcol0 : ((0 : Matrix (Fin 2) (Fin 1) ℂ) * z2ExactOpt T SigmaInv Res β₂ 0).col = 0 := by
    ext s k; simp
  have hgrad_m : fwiMisfitGrad L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col 0
      (fun s j ↦ (dObs j).col s) m + α • m = fun _ ↦ (55 / 64 : ℝ) := by
    ext i
    have h0 : fwiMisfitGrad L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col 0
        (fun s j ↦ (dObs j).col s) m i = -(9 / 64 : ℝ) := by
      simp only [fwiMisfitGrad_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        fwiMisfitTermGrad_apply, ω, P, SigmaInv, dObs, Pi.zero_apply, ofRealMat_one,
        Matrix.transpose_one, Matrix.one_mulVec, Matrix.mul_one, add_zero]
      rw [hu0, hu1, hJ0_conj, hJ1_conj]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, α, m]; norm_num
  have hgradNe : fwiMisfitGrad L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
      ((0 : Matrix (Fin 2) (Fin 1) ℂ) * z2ExactOpt T SigmaInv Res β₂ 0).col
      (fun s j ↦ (dObs j).col s) m + α • m ≠ 0 := by
    rw [hcol0, hgrad_m]; intro h0; have h00 := congrFun h0 0; norm_num at h00
  have hH_mul_ones : fwiGaussNewtonHessian L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col 0 α HR m
      *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ (273 / 256 : ℝ) := by
    ext i
    simp only [fwiGaussNewtonHessian_apply, Fin.sum_univ_two, ω, P, SigmaInv, HR, Pi.zero_apply,
      add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_one, ofRealMat_one, Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_apply]
    rw [hJ0_conj, hJ1_conj, hJ0, hJ1]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hRegDeriv : HasFDerivAt Reg (dotProductCLM m) m := by
    have hq : Reg = fun x : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) • quadSmoothReg (1 : Matrix (Fin 2) (Fin 2) ℝ) x 0 := by
      ext x; simp [Reg, quadSmoothReg_eq_dotProduct]
    rw [hq]
    refine ((hasFDerivAt_quadSmoothReg (1 : Matrix (Fin 2) (Fin 2) ℝ) m 0).const_smul
      (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp [quadSmoothRegGrad_def, dotProductCLM_apply]
  let δm : Fin 2 → ℝ := fun _ ↦ -(220 / 273 : ℝ)
  have hsol : fwiGaussNewtonHessian L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
      ((0 : Matrix (Fin 2) (Fin 1) ℂ) * z2ExactOpt T SigmaInv Res β₂ 0).col α HR m *ᵥ δm =
      -(fwiMisfitGrad L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col
        ((0 : Matrix (Fin 2) (Fin 1) ℂ) * z2ExactOpt T SigmaInv Res β₂ 0).col
        (fun s j ↦ (dObs j).col s) m + α • m) := by
    rw [hcol0, hgrad_m,
      show δm = (-(220 / 273 : ℝ)) • (fun _ : Fin 2 ↦ (1 : ℝ)) from by ext; simp [δm],
      Matrix.mulVec_smul, hH_mul_ones]
    ext i; simp; norm_num
  obtain ⟨μ, hμ, _, hlt_alm, _⟩ := exists_alm_cycle_armijo L ω P (fun _ ↦ Matrix.PosSemidef.one)
    Q dObs (by norm_num : (0 : ℝ) < β₁) (by norm_num : (0 : ℝ) < β₂) (by norm_num : β₂ = 100 * β₁)
    (by norm_num : (0 : ℝ) < α) Matrix.PosDef.one (by norm_num : (0 : ℝ) < 1.5) (fun _ ↦ hunit)
    hRegDeriv Z₁ 0 Z₂ hZ₁_le hgradNe hsol (c₁ := (1 / 2 : ℝ)) (r₁ := 0.3) (r₂ := 0.5)
    ⟨by norm_num, by norm_num⟩
  refine ⟨hunit, rank_mul_lt_card_S Z₁ Z₂₁ (by simp),
    z2NormalMat_posDef T (fun _ ↦ Matrix.PosSemidef.one) (by norm_num) Z₁,
    (isGlobalMin_z2_iff_eq_z2ExactOpt L ω P (fun _ ↦ Matrix.PosSemidef.one) Q dObs β₁
      (by norm_num) α Reg m Z₁ Z₂₁).mpr rfl,
    μ, hμ, hlt_alm⟩

/-- Negative / non-tautology witness: when `β₂ = 0` (with zero transfer), `z2NormalMat` is not
positive definite. -/
theorem lowRankExtended_zero_beta_not_posDef_fin_two :
    let T : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := 0
    let SigmaInv : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Z₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    ¬ (z2NormalMat T SigmaInv 0 Z₁).PosDef := by
  intro T SigmaInv Z₁ hpd
  have h1 : z2NormalMat T SigmaInv 0 Z₁ = 0 := by ext i j; simp [z2NormalMat_apply, T]
  rw [h1] at hpd; have hd := hpd.diag_pos (i := (0 : Fin 1)); simp at hd

end Witnesses

end

end Papers.arxiv_2102_06014
